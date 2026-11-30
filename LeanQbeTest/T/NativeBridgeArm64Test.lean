module

import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Arena
import LeanQbe.T.Native.VerifiedImage
import LeanQbe.T.Native.VerifiedImageElab
import LeanQbe.T.Arm64.NativeBridge
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertElab
import LeanQbe.T.Examples.LratBytes
import LeanQbeTest.T.Common.Fixtures
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.NativeBridge
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 `NativeBridge` & `verified_image` Verification Tests (`NativeBridgeArm64Test`)

End-to-end verification of the Portable Native Execution P2/P4 AArch64 stack (`<= std3`,
`0` `@[extern]`, `0` `unsafe`, `0` custom axioms, `0` x86-64 leakage):
1. Pure-meta `verified_image` and `verified_image_proven` command elaborators on AArch64 images.
2. Concrete `VerifiedProc` (`armScaleProc`) built from a real 6-function AArch64 `LinkedCert`
   (`armNativeCert` on `certMod`) via `ofArm64CodeImage` and generic `arm64_hostSpec_of_fnSpec`,
   with `armScaleProc_nonVacuous` and `armScaleProc_domOk_consistent`.
3. Real verified LeanQbe workload (`LratBytes` `lrat_check_bytes`): `lratArm64Proc`,
   domain-gated `VerifiedProc.post_of_returns` deriving
   `∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat`, rejecting witness (`X0 = 0`),
   per-input consistency (`domOk_consistent`), totality (`exists_returns_of_domOk`),
   host-free operational `Returns` lift (`arm64HostNativeSem_returns_to_arm64NativeSem`),
   `lratArm64Proc_nonVacuous`, and decoder narrowing.
4. Live `MetaM` byte-for-byte FNV-1a-64 + entry-offset parity with
   `native/Test/VerifiedKernelTest.lean`, `checkAllowedAxioms`, and `checkNoForbiddenMods`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeBridgeArm64Test

open Lean Lean.Meta
open Std Std.ExtHashMap Std.Sat
open Kraken Kraken.AArch64
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Asm LeanQbe.T.Arm64.NativeBridge
open LeanQbe.T.Examples.LratBytes
open LeanQbeTest.T.Common.Fixtures
open LeanQbeTest.T.Common.AxiomAudit

open scoped LeanQbe.T.Native

/-! ## 1. AArch64 `verified_image` Elaborator Checks -/

private def sampleArmRawImg : CodeImage :=
  { arch := .aarch64
    text := ByteArray.mk #[0xc0, 0x03, 0x5f, 0xd6] -- RET X30
    entries := [("ret_fn", 0)] }

verified_image sampleArmImg := sampleArmRawImg
verified_image_proven sampleArmImgEq := sampleArmRawImg
verified_image_proven sampleArmOk := (Except.ok sampleArmRawImg : Except String CodeImage)

#guard sampleArmImg.arch == .aarch64
#guard sampleArmImg.text == sampleArmRawImg.text
#guard sampleArmImg.entry? "ret_fn" == some 0
#guard (sampleArmImg.checkValid ["ret_fn"]).isOk

theorem sampleArmImgEq_sound : sampleArmRawImg = sampleArmImgEq := sampleArmImgEq.eq
theorem sampleArmOk_sound :
    (Except.ok sampleArmRawImg : Except String CodeImage) = Except.ok sampleArmOk :=
  sampleArmOk.eq

/-! ## 2. Concrete AArch64 `LinkedCert` -> `VerifiedProc` (`scale`) -/

theorem certMod_legalSig_arm64 : LegalSigAll armLegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

compile_linked_chunks! armNativeCert
  armTarget armLayout armLegalTarget armLabelClean certMod 2 (compile := true)

private theorem fnScale_mem_certMod_arm : fnScale ∈ certMod.fns :=
  List.Mem.tail _ (List.Mem.head _)

private theorem armScale_bound_le : armNativeCert.bound "scale" ≤ maxNativeStack := by
  decide

private noncomputable def armScaleLm (img : CodeImage)
    (himg : ofArm64CodeImage ["scale"] armNativeCert.code false = .ok img) : LoweredModule :=
  arm64LmOfBuild ["scale"] armNativeCert.code false img himg

@[instance_reducible] private noncomputable def armScaleHostOf (img : CodeImage)
    (himg : ofArm64CodeImage ["scale"] armNativeCert.code false = .ok img)
    (baseAddr : Int64) : _root_.Host :=
  arm64HostOfBuild ["scale"] armNativeCert.code false img himg baseAddr

/-- Concrete domain-gated AAPCS64 machine-level `CodeImage.Spec` for `armNativeCert`
(`scale(k) = k + k`), lifted directly via `arm64_hostSpec_of_fnSpec` (`<= std3`). -/
theorem armScaleImg_spec {img : CodeImage}
    (himg : ofArm64CodeImage ["scale"] armNativeCert.code false = .ok img)
    (k : UInt64) :
    img.Spec (arm64HostNativeSem Arm64DecodeRel (armScaleLm img himg) (armScaleHostOf img himg))
      (nativeArenaDom (NativeAbi.ofArgs #[.imm k]))
      "scale" (NativeAbi.ofArgs #[.imm k])
      (fun _ rc => rc = k.toBitVec + k.toBitVec) := by
  obtain ⟨_, _, _, _, _, _, harch, _, hsz63, hcov⟩ :=
    ofArm64CodeImage_spec ["scale"] armNativeCert.code false img himg
  have hent := hcov "scale" (by simp)
  have hwf : img.WellFormed
      (arm64HostNativeSem Arm64DecodeRel (armScaleLm img himg) (armScaleHostOf img himg))
      "scale" (NativeAbi.ofArgs #[.imm k]) :=
    ⟨harch, hent, by simp [NativeAbi.scratchWellFormed, NativeAbi.ofArgs]⟩
  refine arm64_hostSpec_of_fnSpec (as := [i64]) (spec := scaleSpec) (nX := 0)
    hwf (fun _ hdom => NativeAbi.wellFormed_of_guardDom hdom)
    armScale_bound_le (by decide)
    (fun ins hdom => arm64_conformingCall_of_dom hsz63 hent (Nat.le_refl _) hdom)
    (fun baseAddr hfit => ?_) ?_
  · obtain ⟨hstart, hprog, hload⟩ :=
      arm64HostOfBuild_loaded ["scale"] armNativeCert.code false img himg baseAddr hfit
    refine ⟨hstart, hload, ?_⟩
    have hc : armNativeCert.code.IsInfixAt (armScaleHostOf img himg baseAddr).prog 0 := by
      refine ⟨poolTailDirectives (armScaleLm img himg), ?_⟩
      change armNativeCert.code ++ poolTailDirectives (armScaleLm img himg) =
        (armScaleHostOf img himg baseAddr).prog
      dsimp only [armScaleHostOf, armScaleLm]
      rw [hprog, assembledProg, alignDirs_false]
    have hfn := (armNativeCert.fnSpec (armScaleHostOf img himg baseAddr) certΓ 0 hc
      hload.labels_unique certMod_acyclic certMod_wf certMod_wp
      (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      (fun _ hx => nomatch hx) fnScale_mem_certMod_arm).2
    have ⟨has, hrs⟩ := certMod_legalSig_arm64 fnScale fnScale_mem_certMod_arm
    exact fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
      (List.mem_append_left _ (List.mem_map_of_mem fnScale_mem_certMod_arm))
      (certΓ_noExit "scale" [i64] [i64]) hfn
  · intro baseAddr ins _ inBufs scrBufs s ra R hconf m _
    have hx0 : (s.regs.getXReg .X0).toBitVec = k.toBitVec := by
      simpa [arm64AbiReg, evalNativeArg, NativeAbi.ofArgs] using
        hconf.args_in 0 (by simp [NativeAbi.ofArgs]) (by decide)
    have hargs : armTarget.ArgsIn (as := [i64]) (k.toBitVec, ()) s :=
      ⟨_, rfl, .cons ⟨by decide, by simpa [get_reg] using hx0⟩ .nil⟩
    exact ⟨(k.toBitVec, ()), hargs, ⟨k.toBitVec + k.toBitVec, rfl, rfl⟩⟩

/-- Concrete AArch64 `VerifiedProc` wrapping `armNativeCert` (`scale(k) = k + k`). -/
noncomputable def armScaleProc (img : CodeImage)
    (himg : ofArm64CodeImage ["scale"] armNativeCert.code false = .ok img)
    (k : UInt64) : VerifiedProc where
  sem := arm64HostNativeSem Arm64DecodeRel (armScaleLm img himg) (armScaleHostOf img himg)
  image := img
  domOk := nativeArenaDom (NativeAbi.ofArgs #[.imm k])
  entry := "scale"
  abi := NativeAbi.ofArgs #[.imm k]
  post := fun _ rc => rc = k.toBitVec + k.toBitVec
  sound := armScaleImg_spec himg k

private theorem armScaleProc_domOk_empty (img : CodeImage)
    (himg : ofArm64CodeImage ["scale"] armNativeCert.code false = .ok img) (k : UInt64) :
    (armScaleProc img himg k).domOk #[] = true := by
  simp [armScaleProc, nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed,
    NativeAbi.ofArgs, maxNativeArenaBytes]

/-- Machine-level non-vacuity and per-input consistency for `armScaleProc`. -/
theorem armScaleProc_nonVacuous (img : CodeImage)
    (himg : ofArm64CodeImage ["scale"] armNativeCert.code false = .ok img)
    (k : UInt64) : (armScaleProc img himg k).NonVacuous :=
  (armScaleProc img himg k).nonVacuous_of_domOk (armScaleProc_domOk_empty img himg k)

theorem armScaleProc_domOk_consistent (img : CodeImage)
    (himg : ofArm64CodeImage ["scale"] armNativeCert.code false = .ok img)
    (k : UInt64) :
    ¬ (armScaleProc img himg k).image.Spec (armScaleProc img himg k).sem
        (armScaleProc img himg k).domOk (armScaleProc img himg k).entry
        (armScaleProc img himg k).abi (fun ins' _ => ins' ≠ #[]) :=
  (armScaleProc img himg k).domOk_consistent (armScaleProc_domOk_empty img himg k)

/-! ## 3. Real LeanQbe `LratBytes` AArch64 Bridge, Soundness, Consistency, & Decoder Narrowing -/

/-- Applying `VerifiedProc.post_of_returns` to `lratDom_nvAccept` and `lratArm64_returns_accept`
derives UNSAT directly from the AArch64 machine-level `VerifiedProc` (`<= std3`, `0` axioms). -/
theorem lratArm64_unsat_from_returns (img : CodeImage) (hbuild : lratBuildArm64 = .ok img) :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  have hpost : lratPost #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
    (lratArm64Proc img hbuild).post_of_returns lratDom_nvAccept
      (lratArm64_returns_accept img hbuild)
  exact hpost.2 rfl (by simp)

/-- Rejecting run returns `0#64` and satisfies `lratPost`. -/
theorem lratArm64_reject_post (img : CodeImage) (hbuild : lratBuildArm64 = .ok img) :
    lratPost #[nvDimacsBytes, nvLratRejectBytes] 0#64 :=
  (lratArm64Proc img hbuild).post_of_returns lratDom_nvReject (lratArm64_returns_reject img hbuild)

/-- Per-input consistency & operational totality on `lratDom_nvAccept` (closes per-input
`False`-equivalence). -/
theorem lratArm64_domOk_consistent_and_total (img : CodeImage) (hbuild : lratBuildArm64 = .ok img) :
    (¬ (lratArm64Proc img hbuild).image.Spec (lratArm64Proc img hbuild).sem
        (lratArm64Proc img hbuild).domOk (lratArm64Proc img hbuild).entry
        (lratArm64Proc img hbuild).abi
        (fun ins' _ => ins' ≠ #[nvDimacsBytes, nvLratAcceptBytes])) ∧
    (∃ rc, (lratArm64Proc img hbuild).image.Returns (lratArm64Proc img hbuild).sem
        "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] rc ∧
      lratPost #[nvDimacsBytes, nvLratAcceptBytes] rc) :=
  ⟨(lratArm64Proc img hbuild).domOk_consistent lratDom_nvAccept,
   (lratArm64Proc img hbuild).exists_returns_of_domOk lratDom_nvAccept⟩

/-- Decoder-narrowing demonstration on AArch64: any decoder `DecodeRel` implied by
`Arm64DecodeRel` inherits `lratBuildArm64_sound`, operational `Returns`, and host-free
`arm64NativeSem` operational `Returns`. -/
theorem lratArm64_narrow_decode (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (himpl : ∀ w ri, Arm64DecodeRel w ri → DecodeRel w ri)
    (img : CodeImage) (hbuild : lratBuildArm64 = .ok img) :
    img.Spec (arm64HostNativeSem DecodeRel (lratArm64Lm img hbuild) (lratArm64HostOf img hbuild))
      (lratDom 512) "lrat_check_bytes" (lratAbi 512) lratPost ∧
    img.Returns (arm64HostNativeSem DecodeRel (lratArm64Lm img hbuild) (lratArm64HostOf img hbuild))
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 ∧
    img.Returns (arm64NativeSem DecodeRel)
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 := by
  have hretHost : img.Returns
      (arm64HostNativeSem DecodeRel (lratArm64Lm img hbuild) (lratArm64HostOf img hbuild))
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
    arm64HostNativeSem_returns_mono_decode (lratArm64_returns_accept img hbuild)
  have hretFree : img.Returns (arm64NativeSem DecodeRel)
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
    arm64NativeSem_returns_mono_decode himpl
      (arm64HostNativeSem_returns_to_arm64NativeSem
        (lratArm64HostOf_loaded img hbuild)
        (lratArm64_returns_accept img hbuild))
  exact ⟨arm64HostNativeSem_mono_decode himpl (lratArm64Proc img hbuild).sound, hretHost, hretFree⟩

/-- Non-vacuity and impossibility of `Spec ... False` for `lratArm64Proc`. -/
theorem lratArm64_nonVacuous_and_not_false (img : CodeImage) (hbuild : lratBuildArm64 = .ok img) :
    (lratArm64Proc img hbuild).NonVacuous ∧
    ¬ (lratArm64Proc img hbuild).image.Spec (lratArm64Proc img hbuild).sem
        (lratArm64Proc img hbuild).domOk (lratArm64Proc img hbuild).entry
        (lratArm64Proc img hbuild).abi (fun _ _ => False) :=
  ⟨lratArm64Proc_nonVacuous img hbuild,
   VerifiedProc.not_vacuous_of_nonVacuous (lratArm64Proc_nonVacuous img hbuild)⟩

/-! ## 4. Live `MetaM` Parity with `native/Test/VerifiedKernelTest.lean` & Axiom Audits -/

private meta def fnv1a64 (bs : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [:bs.size] do
    h := h ^^^ (bs.get! i).toUInt64
    h := h * 0x100000001b3
  return h

run_meta do
  -- Verify live AArch64 compilation of lratBytesModule matches native/Test/VerifiedKernelTest.lean
  let lratDirs ← match Driver.compileFns armIsa armLegalTarget lratBytesModule.fns with
    | .ok ds => pure ds
    | .error e => throwError "lratBytes arm64 compileFns failed: {e}"
  let img ← match ofArm64CodeImage ["lrat_check_bytes"] lratDirs false with
    | .ok i => pure i
    | .error e => throwError "ofArm64CodeImage failed: {e}"
  if img.arch != .aarch64 then
    throwError "expected .aarch64 arch"
  if img.text.size != 2988 then
    throwError "arm64 lrat text.size drift: got {img.text.size}, expected 2988"
  let ent := img.entry? "lrat_check_bytes"
  if ent != some 2436 then
    throwError "arm64 lrat entry offset drift: got {repr ent}"
  let h := fnv1a64 img.text
  if h != 0x59142c21877eabc4 then
    throwError "arm64 lrat FNV-1a-64 drift vs VerifiedKernelTest: got {h}"
  if (img.checkValid ["lrat_check_bytes"]).isOk != true then
    throwError "arm64 lrat checkValid failed"
  if CodeImage.ofHex .aarch64 img.toHex img.entries != img then
    throwError "arm64 lrat ofHex/toHex roundtrip mismatch"

  checkAllowedAxioms
    [ ``LeanQbe.T.Native.hexDecode?_hexEncode
    , ``LeanQbe.T.Native.hexDecode_hexEncode
    , ``LeanQbe.T.Native.CodeImage.ofHex_toHex
    , ``LeanQbe.T.Native.CodeImage.checkValid_spec
    , ``LeanQbe.T.Native.region_split_bound
    , ``LeanQbe.T.Native.layoutBufs_arenaMem
    , ``LeanQbe.T.Arm64.NativeBridge.ofLoweredArm64CodeImage_spec
    , ``LeanQbe.T.Arm64.NativeBridge.ofArm64CodeImage_spec
    , ``LeanQbe.T.Arm64.NativeBridge.arm64_eventually_exists_steps
    , ``LeanQbe.T.Arm64.NativeBridge.arm64_eventually_sound_at_ra
    , ``LeanQbe.T.Arm64.NativeBridge.arm64_conformingCall_of_dom
    , ``LeanQbe.T.Arm64.NativeBridge.arm64HostNativeSem_returns_to_arm64NativeSem
    , ``LeanQbe.T.Arm64.NativeBridge.arm64NativeSem_refines_arm64HostNativeSem
    , ``LeanQbe.T.Arm64.NativeBridge.arm64HostNativeSem_mono_decode
    , ``LeanQbe.T.Arm64.NativeBridge.arm64_hostSpec_of_fnSpec
    , ``LeanQbe.T.Arm64.NativeBridge.arm64_returns_of_eventually
    , ``LeanQbe.T.Arm64.NativeBridge.lratBuildArm64_sound
    , ``LeanQbe.T.Arm64.NativeBridge.lratArm64_returns_accept
    , ``LeanQbe.T.Arm64.NativeBridge.lratArm64_returns_reject
    , ``LeanQbe.T.Arm64.NativeBridge.lratArm64Proc_nonVacuous
    , ``LeanQbeTest.T.NativeBridgeArm64Test.armScaleImg_spec
    , ``LeanQbeTest.T.NativeBridgeArm64Test.armScaleProc_nonVacuous
    , ``LeanQbeTest.T.NativeBridgeArm64Test.armScaleProc_domOk_consistent
    , ``LeanQbeTest.T.NativeBridgeArm64Test.lratArm64_unsat_from_returns
    , ``LeanQbeTest.T.NativeBridgeArm64Test.lratArm64_reject_post
    , ``LeanQbeTest.T.NativeBridgeArm64Test.lratArm64_domOk_consistent_and_total
    , ``LeanQbeTest.T.NativeBridgeArm64Test.lratArm64_narrow_decode
    , ``LeanQbeTest.T.NativeBridgeArm64Test.lratArm64_nonVacuous_and_not_false
    ]
  let env ← getEnv
  checkNoForbiddenMods "NativeBridgeArm64Test" env.header.moduleNames
    (fun m => isForbiddenX64Mod m || isForbiddenVecMod m || isForbiddenVllMod m)
  IO.println ("OK (NativeBridgeArm64Test): verified_image, armScaleProc, lratArm64Proc, " ++
    "nonVacuous, domOk_consistent, hex parity, axioms PASS")

#print axioms armScaleImg_spec
#print axioms armScaleProc_nonVacuous
#print axioms lratBuildArm64_sound
#print axioms lratArm64_unsat_from_returns
#print axioms lratArm64Proc_nonVacuous
#print axioms lratArm64_domOk_consistent_and_total

end LeanQbeTest.T.NativeBridgeArm64Test
