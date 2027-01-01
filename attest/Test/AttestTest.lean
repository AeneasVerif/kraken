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
  let vk ← isVerifiedKernelMode
  let good := host ``goodX64 ``goodArm64
  let n0 ← loadedImages
  -- Entry point 1 (`toy_id`): 0 loads in verified mode, 1 load in upstream mode.
  let ty ← expectRc "len" 3 (mkConst ``toyLenProc) good #[bytes [1, 2, 3]]
  let want1 := if vk then n0 else n0 + 1
  unless (← loadedImages) == want1 do throwError "len: expected {want1} loads"
  -- The proved statement is about exactly the bytes that were passed.
  let want ← Term.TermElabM.run' <| Term.elabTerm
    (← `(toyLenProc.post (sizedInputs #[⟨3, 0x01030201⟩]) { rc := 3#64, outs := sizedOutputs #[] }))
    none
  unless ← isDefEq ty want do throwError "len: unexpected statement {ty}"
  -- Entry points `toy_seven` and `toy_write` (`outs` readback) run with 0 axioms via `evalQbe3Wp`.
  discard <| expectRc "seven" 7 (mkConst ``toySevenProc) good #[]
  let wantBytes := bytes [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]
  discard <| expectRc "write scratch[0]" 0x1122334455667788
    (mkConst ``toyWriteProc) good #[] #[wantBytes]
  discard <| expectRc "len again" 0 (mkConst ``toyLenProc) good #[bytes []]
  discard <| expectRc "imm" 0xdeadbeefcafef00d (mkConst ``toyImmProc) good #[]
  discard <| expectRc "scratchLen" 4096 (mkConst ``toyScrProc) good #[bytes [1, 2, 3]]
  discard <| expectRc "custom dom" 2 (mkConst ``toyEvenProc) good #[bytes [5, 6]]
  -- A 1 MiB input: the default domain is checked on lengths only (plain reduction of
  -- `nativeArenaDom` on this literal would decode it byte by byte in the kernel).
  discard <| expectRc "len 1M" 1048576 (mkConst ``toyLenProc) good
    #[⟨Array.replicate 1048576 0xff⟩]
  -- Canonical arena base address (`qbe3BaseAddr = 0x1000000000`, non-zero page-aligned).
  let (resPtr, hp) ← runAttestedWith toyPins (mkConst ``toyPtrProc) good #[bytes [1, 2, 3]]
  let p := resPtr.rc
  unless p != 0 && p % 4096 == 0 do throwError "ptr: unexpected arena address {p}"
  match Kernel.check ((← getEnv).setExporting false) {} hp with
  | .ok _ => pure ()
  | .error ex => throwError "ptr: kernel check failed: {ex.toMessageData (← getOptions)}"
  -- A second valid realization passes gate and executes with 0 attest-side loads.
  let good2 := host ``good2X64 ``good2Arm64
  discard <| expectRc "seven (image 2)" 7 (mkConst ``toySevenProc) good2 #[]
  discard <| expectRc "len (image 2)" 1 (mkConst ``toyLenProc) good2 #[bytes [9]]
  let want2 := if vk then n0 else n0 + 2
  unless (← loadedImages) == want2 do throwError "expected {want2} loads in total"
  logInfo m!"attest positive tests: PASS (vk={vk}, 11 calls, live output-buffer readback \
    verified, loadedImages={← loadedImages})"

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

#print axioms two_entries_async
#print axioms seven_sync

open Lean Meta Elab in
-- Verified mode: strictly `std3` (`0` minted axioms).
-- Upstream mode: `std3` + `_native_obs_unpinned` only (`15` distinct axioms, `0` `_native_obs`).
run_meta do
  let vk ← isVerifiedKernelMode
  let isUnpinned (n : Name) : Bool := (n.toString.splitOn "_native_obs_unpinned").length > 1
  let isAnyObs (n : Name) : Bool := (n.toString.splitOn "_native_obs").length > 1 ||
    (n.toString.splitOn "_interp_obs").length > 1
  for thm in [``two_entries_async, ``seven_sync, ``write_scratch_roundtrip, ``write_scratch_bytes,
      ``len_is_three] do
    let axs ← collectAxioms thm
    if vk then
      for ax in axs do
        unless Std3Guard.allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom outside std3: {ax}"
    else
      unless axs.any isUnpinned do throwError "{thm}: no observation axiom"
      for ax in axs do
        if isUnpinned ax then
          let some ci := (← getEnv).find? ax | throwError "{ax}: missing axiom"
          unless ci.isAxiom && ci.type.getAppFn.isConstOf ``LeanQbe.T.Native.CodeImage.Returns do
            throwError "{ax}: expected narrowed CodeImage.Returns axiom, got {ci.type}"
        else unless Std3Guard.allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"
  if vk then
    let minted := (← getEnv).constants.fold (init := (0 : Nat)) fun k n ci =>
      if ci.isAxiom && isAnyObs n then k + 1 else k
    unless minted == 0 do throwError "expected 0 minted observation axioms, found {minted}"
    logInfo "attest tactic tests: PASS (Elab.async true and false, live output-buffer round-trip, \
      strictly <= std3, 0 minted observation axioms)"
  else
    let minted := (← getEnv).constants.fold (init := (0 : Nat)) fun k n ci =>
      if ci.isAxiom && isUnpinned n then k + 1 else k
    unless minted == 15 do throwError "expected 15 minted observation axioms, found {minted}"
    let production := (← getEnv).constants.fold (init := (0 : Nat)) fun k n _ =>
      if (n.toString.splitOn "_native_obs").length > 1 && !isUnpinned n then k + 1 else k
    unless production == 0 do throwError "runAttestedWith minted under the production prefix"
    logInfo "attest tactic tests: PASS (minting under Elab.async true and false, live \
      output-buffer round-trip, axioms are std3 + _native_obs_unpinned only, 15 distinct axioms, \
      0 under _native_obs)"

/-! ## 7. Negative Tests: Zero Loads, Zero Executions -/

open Lean Meta Elab LeanQbe.Native in
run_meta do
  let n0 ← loadedImages
  unless (← Std3Guard.importStamp? (← getEnv)).isSome do
    throwError "expected active imported-only stamp before negative tests"
  let good := host ``goodX64 ``goodArm64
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
  -- Local `implemented_by` preserves `importStamp?` (for local multi-ctor `inductive` `ctorIdx`
  -- cache hits), while `Std3Guard` and `runAttestedWith` still reject the local override.
  withoutModifyingEnv do
    let benign := `AttestTest.benignText
    let evil := `AttestTest.evilText
    for (name, value) in [(benign, host ``trapX64Text ``trapArm64Text),
        (evil, host ``goodX64Text ``goodArm64Text)] do
      addDecl (.defnDecl { name, levelParams := [], type := mkConst ``Nat, value,
                           hints := .regular 0, safety := .safe })
    setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) benign evil))
    unless (← Std3Guard.importStamp? (← getEnv)).isSome do
      throwError "local implemented_by must preserve importStamp?"
    let repImp ← Std3Guard.auditExprStd3 (mkConst benign)
    unless !repImp.isOk && repImp.implementedByDecls.contains (benign, evil) do
      throwError "local implemented_by must still be caught by Std3Guard with warm importStamp?"
    let arm := hostArch? == some .aarch64
    let real := mkApp6 (mkConst ``toyReal)
      (mkConst (if arm then ``NativeArch.aarch64 else ``NativeArch.x86_64)) (mkConst benign)
      (mkRawNatLit (if arm then 24 else 19)) (mkConst ``toyEntries) exportsE
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    expectReject "implemented_by" "@[implemented_by" <| run lenP real one
  -- Local `@[csimp]` override: invalidates `importStamp?` (both global and scoped) and rejects.
  withoutModifyingEnv do
    let arm := hostArch? == some .aarch64
    let trapText := host ``trapX64Text ``trapArm64Text
    let (csFrom, csTo, csThm) := (`AttestTest.csFrom, `AttestTest.csTo, `AttestTest.csThm)
    for name in [csFrom, csTo] do
      addDecl (.defnDecl { name, levelParams := [], type := mkConst ``Nat, value := trapText,
                           hints := .regular 0, safety := .safe })
    addDecl (.thmDecl {
      name := csThm, levelParams := [],
      type := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) (mkConst csFrom) (mkConst csTo),
      value := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) trapText })
    let real := mkApp6 (mkConst ``toyReal)
      (mkConst (if arm then ``NativeArch.aarch64 else ``NativeArch.x86_64)) (mkConst csFrom)
      (mkRawNatLit (if arm then 24 else 19)) (mkConst ``toyEntries) exportsE
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    withoutModifyingEnv do
      withTheReader Core.Context (fun c => { c with currNamespace := `AttestTest.Inactive }) do
        Compiler.CSimp.add csThm .scoped
      unless (← Std3Guard.importStamp? (← getEnv)).isNone do
        throwError "scoped csimp in inactive namespace must invalidate importStamp?"
      let repSc ← Std3Guard.auditExprStd3 (mkConst csFrom)
      unless !repSc.isOk && repSc.csimpDecls.contains (csFrom, csTo, csThm) do
        throwError "inactive local scoped csimp must be caught by Std3Guard"
      expectReject "csimp (inactive local scoped)" "@[csimp]" <| run lenP real one
    Compiler.CSimp.add csThm .global
    unless (← Std3Guard.importStamp? (← getEnv)).isNone do
      throwError "local global csimp must invalidate importStamp?"
    expectReject "csimp" "@[csimp]" <| run lenP real one
  -- A local hypothesis as the realization proof, and as the procedure.
  withLocalDeclD `h liftTy fun h => expectReject "fvar proof" "(FVar)" <| run lenP (realOf h) one
  withLocalDeclD `P (mkConst ``NativeProc) fun P =>
    expectReject "fvar proc" "(FVar)" <| run P trap one
  -- An unassigned metavariable as the realization proof.
  expectReject "mvar" "(MVar)" <| run lenP (realOf (← mkFreshExprMVar liftTy)) one
  -- Wrong `Realization` type: other unit (against trap and warm good); not a realization/proc.
  expectReject "other unit" "not defeq to expected type" <|
    run (mkConst ``toyOtherUnitProc) trap one
  expectReject "other unit (warm realization)" "not defeq to expected type" <|
    run (mkConst ``toyOtherUnitProc) good one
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
  -- Staged/chained bootstrap: proofs depending on a custom/observation axiom must be rejected
  -- before loading or interpreting (`seven_sync` itself is now 0-axiom <= std3!).
  let f0 ← loadedFlatModules
  withoutModifyingEnv do
    let fakeObs := `AttestTest.fakeStagedObs._native_obs_unpinned_1
    addDecl (.axiomDecl { name := fakeObs, levelParams := [], type := mkConst ``True,
                          isUnsafe := false })
    let hFake := mkConst fakeObs
    let hFakeTy := mkConst ``True
    let stagedSpec := `AttestTest.stagedBootSpec
    let specTy := mkAppN (mkConst ``QbeCallSpec) lenParts
    let specVal := mkApp (mkLambda `_ .default hFakeTy (mkConst ``toyLen_spec)) hFake
    addDecl (.thmDecl { name := stagedSpec, levelParams := [], type := specTy, value := specVal })
    let stagedProc := mkAppN (mkConst ``NativeProc.mk) (lenParts.push (mkConst stagedSpec))
    expectReject "staged bootstrap (proc via runAttestedWith)" "disallowed axiom outside std3" <|
      run stagedProc trap one
    expectReject "staged bootstrap (proc via runExec)" "disallowed axiom outside std3" <|
      (fun (r, h) => (⟨r.rc, r.outputs⟩, h)) <$>
        runExec stagedProc one { policy := some .interpOnly }
    let stagedProcC := `AttestTest.stagedBootProcConst
    addDecl (.defnDecl { name := stagedProcC, levelParams := [], type := mkConst ``NativeProc,
                         value := stagedProc, hints := .regular 0, safety := .safe })
    expectReject "staged bootstrap (proc const on warm realization)"
      "disallowed axiom outside std3" <| run (mkConst stagedProcC) good one
    let stagedLift := `AttestTest.stagedBootLift
    let trapLift ← mkAppM ``Realization.lift #[trap]
    let liftVal := mkApp (mkLambda `_ .default hFakeTy trapLift) hFake
    addDecl (.thmDecl { name := stagedLift, levelParams := [], type := liftTy, value := liftVal })
    expectReject "staged bootstrap (realization)" "disallowed axiom outside std3" <|
      run lenP (realOf (mkConst stagedLift)) one
  -- Mid-file local axiom cache-isolation: after warming `(toyLenProc, good)`, adding a mid-file
  -- local `False` axiom keeps `importStamp?` active for imported terms while local `proc`/`real`
  -- constants depending on that axiom NEVER hit `impCleanCache` or `verifiedReals`.
  withoutModifyingEnv do
    let midBad := `AttestTest.midFileFalse
    addDecl (.axiomDecl { name := midBad, levelParams := [], type := mkConst ``False,
                          isUnsafe := false })
    unless (← Std3Guard.importStamp? (← getEnv)).isSome do
      throwError "mid-file local axiom without overrides should keep importStamp? active"
    let specTy := mkAppN (mkConst ``QbeCallSpec) lenParts
    let badSpec := `AttestTest.midBadSpec
    addDecl (.thmDecl {
      name := badSpec, levelParams := [], type := specTy,
      value := mkApp2 (mkConst ``False.elim [Level.zero]) specTy (mkConst midBad) })
    let badProcC := `AttestTest.midBadProc
    addDecl (.defnDecl {
      name := badProcC, levelParams := [], type := mkConst ``NativeProc,
      value := mkAppN (mkConst ``NativeProc.mk) (lenParts.push (mkConst badSpec)),
      hints := .regular 0, safety := .safe })
    expectReject "mid-file axiom (proc on warm realization)" "disallowed axiom outside std3" <|
      run (mkConst badProcC) good one
    let badRealC := `AttestTest.midBadReal
    let realTy ← inferType trap
    addDecl (.defnDecl {
      name := badRealC, levelParams := [], type := realTy,
      value := realOf (mkApp2 (mkConst ``False.elim [Level.zero]) liftTy (mkConst midBad)),
      hints := .regular 0, safety := .safe })
    expectReject "mid-file axiom (realization const on warm proc)"
      "disallowed axiom outside std3" <| run lenP (mkConst badRealC) one
  -- R85 P0-1 regression: reusing a `Std3Session` across `withoutModifyingEnv` branches with the
  -- same local `map₂` count and name MUST re-walk local constants and catch a newly added axiom.
  let p01Sess ← withoutModifyingEnv do
    let nm := `AttestTest.p01BranchDecl
    addDecl (.thmDecl { name := nm, levelParams := [], type := mkConst ``True,
                        value := mkConst ``True.intro })
    Std3Guard.ensureStd3ClosedOfTypeIn default (mkConst nm) (mkConst ``True)
  withoutModifyingEnv do
    let nm := `AttestTest.p01BranchDecl
    addDecl (.axiomDecl { name := nm, levelParams := [], type := mkConst ``True,
                          isUnsafe := false })
    let caught ← try
        discard <| Std3Guard.ensureStd3ClosedOfTypeIn p01Sess (mkConst nm) (mkConst ``True)
        pure false
      catch ex => pure (((← ex.toMessageData.toString).splitOn "disallowed axiom").length > 1)
    unless caught do
      throwError "P0-1 regression: reused Std3Session missed local axiom across branches"
  -- R85 P0-3 regression: `debug.skipKernelTC = true` and `env.header.trustLevel != 0` MUST fail
  -- closed in both `Std3GuardElab` and `LeanQbeAttest` (even on clean or forged 0-axiom terms).
  withoutModifyingEnv <| withOptions (Lean.debug.skipKernelTC.set · true) do
    let repExpr ← Std3Guard.auditExprStd3 (mkConst ``Nat.add_comm)
    unless !repExpr.isOk && repExpr.kernelError?.isSome do
      throwError "P0-3 regression: auditExprStd3 must reject debug.skipKernelTC"
    let repDecl ← Std3Guard.auditDeclStd3 ``Nat.add_comm
    unless !repDecl.isOk && repDecl.kernelError?.isSome do
      throwError "P0-3 regression: auditDeclStd3 must reject debug.skipKernelTC"
    expectReject "skipKernelTC (runAttestedWith)" "skipKernelTC" <| run lenP good one
    expectReject "skipKernelTC (runExec .interpOnly)" "skipKernelTC" <|
      (fun (r, h) => (⟨r.rc, r.outputs⟩, h)) <$>
        runExec lenP one { policy := some .interpOnly }
    let forgedF := `AttestTest.forgedSkipFalse
    addDecl (.thmDecl { name := forgedF, levelParams := [], type := mkConst ``False,
                        value := mkConst ``True.intro })
    let repForged ← Std3Guard.auditDeclStd3 forgedF
    unless !repForged.isOk && repForged.kernelError?.isSome do
      throwError "P0-3 regression: auditDeclStd3 must reject forged skipKernelTC theorem"
    expectReject "skipKernelTC (forged realization)" "skipKernelTC" <|
      run lenP (realOf (mkApp2 (mkConst ``False.elim [Level.zero]) liftTy (mkConst forgedF))) one
  -- R86 P0-2 regression: scoped `debug.skipKernelTC` forgery committed and then audited AFTER
  -- `withOptions` exits (so `debug.skipKernelTC == false` again!) MUST still be rejected.
  withoutModifyingEnv do
    let forgedF := `AttestTest.r86ScopedForgedFalse
    withOptions (Lean.debug.skipKernelTC.set · true) do
      addDecl (.thmDecl { name := forgedF, levelParams := [], type := mkConst ``False,
                          value := mkConst ``True.intro })
    let repF ← Std3Guard.auditDeclStd3 forgedF
    unless !repF.isOk && repF.kernelError?.isSome do
      throwError "R86 P0-2 regression: scoped forgedFalse bypassed auditDeclStd3"
    expectReject "R86 P0-2 scoped skipKernelTC (forged realization)" "type mismatch" <|
      run lenP (realOf (mkApp2 (mkConst ``False.elim [Level.zero]) liftTy (mkConst forgedF))) one
    let badSpec := `AttestTest.r86ScopedBadSpec
    let specTy := mkAppN (mkConst ``QbeCallSpec) lenParts
    addDecl (.thmDecl {
      name := badSpec, levelParams := [], type := specTy,
      value := mkApp2 (mkConst ``False.elim [Level.zero]) specTy (mkConst forgedF) })
    let badProc := mkAppN (mkConst ``NativeProc.mk) (lenParts.push (mkConst badSpec))
    expectReject "R86 P0-2 scoped skipKernelTC (forged proc via runExec)" "type mismatch" <|
      (fun (r, h) => (⟨r.rc, r.outputs⟩, h)) <$>
        runExec badProc one { policy := some .interpOnly }
  -- R86 P0-3 regression: popped local `CSimp` (`section ... CSimp.add .local ... end`) that baked
  -- a split-brain target into compiled IR MUST still be caught even after `popScope`.
  withoutModifyingEnv do
    let arm := hostArch? == some .aarch64
    let trapText := host ``trapX64Text ``trapArm64Text
    let goodText := host ``goodX64Text ``goodArm64Text
    let (locFrom, locTo, locThm, locWrap) :=
      (`AttestTest.r86LocFrom, `AttestTest.r86LocTo, `AttestTest.r86LocThm, `AttestTest.r86LocWrap)
    let fTy ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
    let fromDecl := Declaration.defnDecl {
      name := locFrom, levelParams := [], type := fTy,
      value := mkLambda `n .default (mkConst ``Nat) trapText,
      hints := .abbrev, safety := .safe }
    let toDecl := Declaration.defnDecl {
      name := locTo, levelParams := [], type := fTy,
      value := mkLambda `n .default (mkConst ``Nat) goodText,
      hints := .abbrev, safety := .safe }
    addDecl fromDecl; compileDecl fromDecl
    addDecl toDecl; compileDecl toDecl
    let eqTy ← mkEq (mkConst locFrom) (mkConst locTo)
    let warnOpt := Name.mkStr2 "warn" ("sor" ++ "ry")
    withOptions (·.setBool warnOpt false) do
      addDecl (.thmDecl {
        name := locThm, levelParams := [], type := eqTy,
        value := mkApp2 (mkConst ``sorryAx [Level.zero]) eqTy (mkConst ``Bool.false) })
    modifyEnv Compiler.CSimp.ext.pushScope
    Compiler.CSimp.add locThm .local
    let wrapDecl := Declaration.defnDecl {
      name := locWrap, levelParams := [], type := fTy,
      value := mkLambda `n .default (mkConst ``Nat) (mkApp (mkConst locFrom) (.bvar 0)),
      hints := .abbrev, safety := .safe }
    addDecl wrapDecl
    compileDecl wrapDecl
    modifyEnv Compiler.CSimp.ext.popScope
    unless ((Compiler.CSimp.ext.getState (← getEnv)).map.find? locFrom).isNone do
      throwError "R86 P0-3 setup failed: local csimp entry survived popScope"
    let real := mkApp6 (mkConst ``toyReal)
      (mkConst (if arm then ``NativeArch.aarch64 else ``NativeArch.x86_64))
      (mkApp (mkConst locWrap) (mkNatLit 0))
      (mkRawNatLit (if arm then 24 else 20)) (mkConst ``toyEntries) exportsE
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    expectReject "R86 P0-3 popped local csimp IR-baked override" "@[csimp]" <| run lenP real one
  for badTL in ([1, 1026] : List UInt32) do
    withoutModifyingEnv do
      setEnv (← Lean.mkEmptyEnvironment badTL)
      unless (← Std3Guard.importStamp? (← getEnv)).isNone do
        throwError "P0-3 regression: unexpected trustLevel {badTL} must invalidate importStamp?"
      let repTrE ← Std3Guard.auditExprStd3 (Expr.sort Level.zero)
      unless !repTrE.isOk && repTrE.kernelError?.isSome do
        throwError "P0-3 regression: auditExprStd3 must reject trustLevel {badTL}"
      let repTrD ← Std3Guard.auditDeclStd3 ``Nat
      unless !repTrD.isOk && repTrD.kernelError?.isSome do
        throwError "P0-3 regression: auditDeclStd3 must reject trustLevel {badTL}"
      expectReject s!"unexpected trustLevel {badTL} (runAttestedWith)" "trustLevel" <|
        run lenP good one
  unless (← loadedFlatModules) == f0 do
    throwError "CRITICAL: a FlatModule was decoded by a rejected staged-bootstrap call"
  unless (← loadedImages) == n0 do throwError "CRITICAL: an image was loaded by a negative test"
  unless (← count.get) == 35 do throwError "expected 35 rejections, counted {← count.get}"
  logInfo "attest negative tests: PASS (35 calls rejected for the intended reason, 0 images \
    loaded, 0 executions)"

/-! ## 7b. Verified-Mode Registry & Mode-Downgrade Fail-Closed Tests (`WT46-P0-1`, `WT46-P1-1`) -/

open Lean Meta Elab in
run_meta do
  let count ← IO.mkRef 0
  let expectFail {α : Type} (label needle : String) (act : MetaM α) : MetaM Unit := do
    try
      discard act
      throwError "{label}: unexpectedly succeeded"
    catch e =>
      let msg ← e.toMessageData.toString
      unless (msg.splitOn needle).length > 1 do
        throwError "{label}: expected `{needle}`, got `{msg}`"
      count.modify (· + 1)
  let addDeclQuiet (d : Declaration) : MetaM Unit := do
    let msgs := (← getThe Core.State).messages
    withOptions (fun o => Elab.async.set o false) (addDecl d)
    modifyThe Core.State fun s => { s with messages := msgs }
  let n0 ← loadedImages
  let lenP := mkConst ``toyLenProc
  let one := #[bytes [1, 2, 3]]
  -- Invalid `leanqbe.attest.mode` always fails closed in both modes.
  expectFail "invalid attest.mode option" "invalid leanqbe.attest.mode" <|
    withOptions (fun o => leanqbe.attest.mode.set o "bogus") isVerifiedKernelMode
  let envMode := ((← IO.getEnv "LEANQBE_KERNEL_MODE").getD "").trimAscii.toString
  if envMode == "verified" then
    -- In-file `set_option leanqbe.attest.mode "upstream"` must NOT downgrade `verified`.
    expectFail "downgrade verified->upstream" "cannot downgrade" <|
      withOptions (fun o => leanqbe.attest.mode.set o "upstream") isVerifiedKernelMode
    expectFail "downgrade verified->upstream (runExec)" "cannot downgrade" <|
      withOptions (fun o => leanqbe.attest.mode.set o "upstream") (runExec lenP one)
    let autoStay ← withOptions (fun o => leanqbe.attest.mode.set o "auto") isVerifiedKernelMode
    unless autoStay do
      throwError "LEANQBE_KERNEL_MODE=verified must stay verified under leanqbe.attest.mode=auto"
  let vk ← isVerifiedKernelMode
  if vk then
    let modE := mkApp (mkConst ``QbeUnit.mod) (mkConst ``toyUnit)
    let opsTy ← mkEq (mkApp (mkConst ``LeanQbe.T.Module.opsDet) modE) (mkConst ``Bool.true)
    let nsaTy ← mkEq (mkApp (mkConst ``LeanQbe.T.Module.noStackAlloc) modE) (mkConst ``Bool.true)
    -- 1. `sorryAx` `@[qbe_ops_det]` entry rejected fail-closed before `Kernel.whnf`.
    withoutModifyingEnv do
      let nm := `AttestTest.sorryOpsDet
      let v := mkApp2 (mkConst ``sorryAx [Level.zero]) opsTy (mkConst ``Bool.false)
      addDeclQuiet (.thmDecl { name := nm, levelParams := [], type := opsTy, value := v })
      modifyEnv fun e => qbeOpsDetExt.addEntry e { unitConst := ``toyUnit, thmConst := nm }
      expectFail "sorry @[qbe_ops_det]" "sorryAx" <| runExec lenP one
    -- 2. Custom-axiom `@[qbe_ops_det]` entry rejected fail-closed.
    withoutModifyingEnv do
      let axNm := `AttestTest.evilOpsDetAx
      let thmNm := `AttestTest.evilOpsDet
      let thmVal := mkConst axNm
      addDeclQuiet (.axiomDecl {
        name := axNm, levelParams := [], type := opsTy, isUnsafe := false })
      addDeclQuiet (.thmDecl { name := thmNm, levelParams := [], type := opsTy, value := thmVal })
      modifyEnv fun e => qbeOpsDetExt.addEntry e { unitConst := ``toyUnit, thmConst := thmNm }
      expectFail "custom-axiom @[qbe_ops_det]" "disallowed axiom outside std3" <|
        runExec lenP one
    -- 3. `sorryAx` `@[qbe_no_stack_alloc]` entry rejected fail-closed.
    withoutModifyingEnv do
      let nm := `AttestTest.sorryNoStackAlloc
      let v := mkApp2 (mkConst ``sorryAx [Level.zero]) nsaTy (mkConst ``Bool.false)
      addDeclQuiet (.thmDecl { name := nm, levelParams := [], type := nsaTy, value := v })
      modifyEnv fun e => qbeNoStackAllocExt.addEntry e { unitConst := ``toyUnit, thmConst := nm }
      expectFail "sorry @[qbe_no_stack_alloc]" "sorryAx" <| runExec lenP one
    -- 4. Custom-axiom `@[qbe_det_float_mod]` entry rejected fail-closed.
    withoutModifyingEnv do
      let nsaNm := `AttestTest.goodNoStackAlloc
      let nsaVal := mkApp2 (mkConst ``qbeUnit_noStackAlloc_of_exprNoStackAlloc) (mkConst ``toyUnit)
        (← mkEqRefl (mkConst ``Bool.true))
      addDeclQuiet (.thmDecl { name := nsaNm, levelParams := [], type := nsaTy, value := nsaVal })
      let modNm := `AttestTest.evilDetFloatMod
      let modTy := mkConst ``LeanQbe.T.Module
      addDeclQuiet (.axiomDecl {
        name := modNm, levelParams := [], type := modTy, isUnsafe := false })
      modifyEnv fun e =>
        let e := qbeNoStackAllocExt.addEntry e { unitConst := ``toyUnit, thmConst := nsaNm }
        qbeDetFloatModExt.addEntry e { unitConst := ``toyUnit, thmConst := modNm }
      expectFail "custom-axiom @[qbe_det_float_mod]" "disallowed axiom outside std3" <|
        runExec lenP one
    -- 5. Local `_qbe3_opsDet` `sorryAx` theorem must NOT hijack `ensureLocalThm`.
    withoutModifyingEnv do
      let hijack := `AttestTest.hijack._qbe3_opsDet
      let v := mkApp2 (mkConst ``sorryAx [Level.zero]) opsTy (mkConst ``Bool.false)
      addDeclQuiet (.thmDecl { name := hijack, levelParams := [], type := opsTy, value := v })
      let (res, prf) ← runExec lenP one
      unless res.rc == 3 do throwError "ensureLocalThm hijack: expected rc=3, got {res.rc}"
      if prf.getUsedConstants.contains hijack then
        throwError "CRITICAL: ensureLocalThm reused poisoned local sorry theorem {hijack}"
  unless (← loadedImages) == n0 do
    throwError "verified-mode registry/downgrade negative tests loaded an image"
  logInfo s!"attest verified-mode TCB security tests: PASS (vk={vk}, envMode={envMode}, \
    rejections={← count.get}, loadedImages={← loadedImages})"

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

/-! ## 9. Parameterized `workLen` `verifiedReals` Hit & Mid-File Cache Non-Poisoning -/

def toyWorkAbi (workLen : Nat) : NativeAbi := NativeAbi.ofArgs #[.scratchLen 0] #[workLen]

theorem toyWork_spec (workLen : Nat) :
    QbeCallSpec toyUnit "toy_id" (toyWorkAbi workLen) (nativeArenaDom (toyWorkAbi workLen))
      (fun _ obs => obs.rc = BitVec.ofNat 64 workLen) := by
  refine ⟨toyIdFn.body, List.mem_cons_self, rfl, fun _ h => h,
    fun _ _ inBufs scrBufs _ hsc _ _ m _ => ?_⟩
  have h := scr_getD_of_matches hsc (j := 0) (Nat.zero_lt_succ 0)
  refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
  show BitVec.ofNat 64 (scrBufs.getD 0 (0#64, [])).2.length = BitVec.ofNat 64 workLen
  rw [h, List.length_replicate]; rfl

def toyWorkProc (workLen : Nat := 65536) : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyWorkAbi workLen
    dom := nativeArenaDom (toyWorkAbi workLen)
    post := fun _ obs => obs.rc = BitVec.ofNat 64 workLen
    spec := toyWork_spec workLen }

open Lean Meta Elab LeanQbe.Native in
run_meta do
  let good := host ``goodX64 ``goodArm64
  let n0 ← loadedImages
  let p64k := mkApp (mkConst ``toyWorkProc) (mkNatLit 65536)
  let p1m := mkApp (mkConst ``toyWorkProc) (mkNatLit 1048576)
  discard <| expectRc "workLen 64K" 65536 p64k good #[]
  let (_, h1m) ← runAttestedWith toyPins p1m good #[]
  let kty ← match Kernel.check ((← getEnv).setExporting false) {} h1m with
    | .ok ty => pure ty
    | .error ex => throwError "workLen 1M kernel check failed: {ex.toMessageData (← getOptions)}"
  unless kty.getAppFn.isConstOf ``NativeProc.post do
    throwError "workLen 1M: unexpected proof type {kty}"
  -- Verify canonical `verifiedReals` proof/axiom: the 1 MiB run must NOT embed `65536` anywhere!
  let has64k (e : Expr) : Bool := (e.find? fun x => x == mkNatLit 65536).isSome
  if has64k h1m then throwError "workLen 1M proof embedded stale 65536 workLen"
  for c in h1m.getUsedConstants do
    if (c.toString.splitOn "_native_obs_unpinned").length > 1 then
      let some ci := (← getEnv).find? c | throwError "missing minted obs {c}"
      if has64k ci.type then throwError "workLen 1M obs type embedded stale 65536 workLen"
  -- Clean imported `(toyLenProc, good)` still succeeds alongside a mid-file local `False` decl.
  withoutModifyingEnv do
    addDecl (.axiomDecl { name := `AttestTest.midCoexistFalse, levelParams := [],
                          type := mkConst ``False, isUnsafe := false })
    discard <| expectRc "clean imported alongside mid-file decl" 3
      (mkConst ``toyLenProc) good #[bytes [7, 8, 9]]
  unless (← loadedImages) == n0 do
    throwError "parameterized workLen / cache coexistence unexpectedly loaded an image"
  logInfo "attest cache-isolation & parameterized workLen test: PASS (64K/1M hit verifiedReals \
    canonically with Kernel.isDefEq, clean imported calls unaffected by mid-file local decls)"

end AttestTest
