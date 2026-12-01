module

import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Arena
import LeanQbe.T.Native.VerifiedImage
import LeanQbe.T.Native.VerifiedImageElab
import LeanQbe.T.Amd64.NativeBridge
import LeanQbe.T.Amd64.Asm.LayoutElab
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.MainCertProof
import LeanQbe.T.Examples.LratBytes
import LeanQbeTest.T.Common.Fixtures
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.MainCertElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.NativeBridge
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 `NativeBridge` & `verified_image` Verification Tests (`NativeBridgeX64Test`)

End-to-end verification of the Portable Native Execution P2/P4 x86-64 stack (`<= std3`,
`0` `@[extern]`, `0` `unsafe`, `0` custom axioms, `0` Arm64 leakage):
1. Pure hex codec (`hexEncode`, `hexDecode?`, `hexDecode`, `CodeImage.ofHex`, `checkValid`).
2. Pure-meta `verified_image` and `verified_image_proven` command elaborators on both `CodeImage`
   and `Except String CodeImage`.
3. Unconditional concrete `VerifiedProc` (`x64ScaleProc`) built directly from a real multi-function
   LeanQbe `LinkedCert` (`x64NativeCert`) -> `assemble_lit!` -> `verified_image_proven x64ScaleImg`
   with kernel-checked `x64ScaleImg.eq` (`Eq.refl`, `0` axioms), generic `x64_hostSpec_of_fnSpec`,
   `x64ScaleProc_nonVacuous`, and `x64ScaleProc_domOk_consistent`.
4. Real verified LeanQbe workload (`LratBytes` `lrat_check_bytes`): `lratX64Proc`,
   domain-gated `VerifiedProc.post_of_returns` deriving
   `∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat`, rejecting witness (`rc = 0`),
   per-input consistency (`domOk_consistent`), totality (`exists_returns_of_domOk`),
   host-free operational `Returns` lift (`x64HostNativeSem_returns_to_x64NativeSem`),
   `lratX64Proc_nonVacuous`, and decoder narrowing.
5. Live `MetaM` byte-for-byte FNV-1a-64 + entry-offset parity with
   `native/Test/VerifiedKernelTest.lean`, `checkAllowedAxioms`, and `checkNoForbiddenMods`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeBridgeX64Test

open Lean Lean.Meta
open Std Std.ExtHashMap Std.Sat
open Kraken Kraken.X64
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm LeanQbe.T.Amd64.NativeBridge
open LeanQbe.T.Examples.LratBytes
open LeanQbeTest.T.Common.Fixtures
open LeanQbeTest.T.Common.AxiomAudit

open scoped LeanQbe.T.Native

/-! ## 1. Hex Codec & `verified_image` Elaborator Checks -/

#guard hexEncode (ByteArray.mk #[0x00, 0x0f, 0xa5, 0xff]) == "000fa5ff"
#guard hexDecode? "000fa5ff" == some (ByteArray.mk #[0x00, 0x0f, 0xa5, 0xff])
#guard hexDecode? "DEADBEEF" == some (ByteArray.mk #[0xde, 0xad, 0xbe, 0xef])
#guard (hexDecode? "abc").isNone
#guard (hexDecode? "0g").isNone
#guard hexDecode (hexEncode (ByteArray.mk #[0x48, 0x89, 0xf8, 0xc3])) ==
  ByteArray.mk #[0x48, 0x89, 0xf8, 0xc3]

private def sampleRawImg : CodeImage :=
  { arch := .x86_64
    text := ByteArray.mk #[0x48, 0x89, 0xf8, 0xc3]
    entries := [("id_fn", 0)] }

verified_image sampleElabImg := sampleRawImg
verified_image_proven sampleElabImgEq := sampleRawImg
verified_image_proven sampleElabOk := (Except.ok sampleRawImg : Except String CodeImage)

#guard sampleElabImg.arch == .x86_64
#guard sampleElabImg.text == sampleRawImg.text
#guard sampleElabImg.entry? "id_fn" == some 0
#guard (sampleElabImg.checkValid ["id_fn"]).isOk

theorem sampleElabImgEq_sound : sampleRawImg = sampleElabImgEq := sampleElabImgEq.eq
theorem sampleElabOk_sound :
    (Except.ok sampleRawImg : Except String CodeImage) = Except.ok sampleElabOk :=
  sampleElabOk.eq

/-! ## 2. Unconditional Concrete `verified_image_proven` + `VerifiedProc` (`scale`) -/

theorem certMod_legalSig_x64 : LegalSigAll x64LegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

compile_linked_chunks! x64NativeCert
  x64Target x64Layout x64LegalTarget x64LabelClean certMod 2 (compile := true)

assemble_lit! x64NativeLmRaw x64NativeCert.code

/-- Export `"scale"` as a global symbol in the literal lowered module. -/
def x64ScaleLm : LoweredModule :=
  { x64NativeLmRaw with
    globals := ["scale"]
    labels := x64NativeLmRaw.labels.map fun l =>
      if l.name == "scale" then { l with isGlobal := true } else l }

theorem x64ScaleLm_lit_check : checkLoweredLit x64NativeCert.code x64ScaleLm = true := by
  t_kernel_rfl

theorem x64ScaleLm_labels_check : checkLabelsMatchProg x64NativeCert.code x64ScaleLm = true := by
  t_kernel_rfl

verified_image_proven x64ScaleImg := ofLoweredAmd64CodeImage x64ScaleLm

#guard x64ScaleImg.arch == .x86_64
#guard (x64ScaleImg.entry? "scale").isSome

private theorem fnScale_mem_certMod : fnScale ∈ certMod.fns :=
  List.Mem.tail _ (List.Mem.head _)

private theorem x64Scale_bound_le : x64NativeCert.bound "scale" ≤ maxNativeStack := by
  decide

@[instance_reducible] private noncomputable def x64ScaleHostOf (baseAddr : Int64) : _root_.Host :=
  x64HostOfLowered x64NativeCert.code x64ScaleLm x64ScaleImg
    x64ScaleLm_lit_check x64ScaleLm_labels_check x64ScaleImg.eq baseAddr

/-- Unconditional domain-gated machine-level `CodeImage.Spec` for `x64ScaleImg` (`scale(k) =
k + k`), lifted directly via `x64_hostSpec_of_fnSpec` with zero build hypotheses (`<= std3`). -/
theorem x64ScaleImg_spec (k : UInt64) :
    x64ScaleImg.Spec (x64HostNativeSem M0DecodeRel x64ScaleHostOf)
      (nativeArenaDom (NativeAbi.ofArgs #[.imm k]))
      "scale" (NativeAbi.ofArgs #[.imm k])
      (fun _ rc => rc = k.toBitVec + k.toBitVec) := by
  obtain ⟨_, _, _, _, harch, _, hsz63, hcov⟩ :=
    ofLoweredAmd64CodeImage_spec x64ScaleLm x64ScaleImg x64ScaleImg.eq
  have hent := hcov "scale" (by simp [x64ScaleLm])
  have hwf : x64ScaleImg.WellFormed (x64HostNativeSem M0DecodeRel x64ScaleHostOf)
      "scale" (NativeAbi.ofArgs #[.imm k]) :=
    ⟨harch, hent, by simp [NativeAbi.scratchWellFormed, NativeAbi.ofArgs]⟩
  refine x64_hostSpec_of_fnSpec (as := [i64]) (spec := scaleSpec) (nX := 0)
    hwf (fun _ hdom => NativeAbi.wellFormed_of_guardDom hdom)
    x64Scale_bound_le (by decide)
    (fun ins hdom => x64_conformingCall_of_dom hsz63 hent (Nat.le_refl _) hdom)
    (fun baseAddr hfit => ?_) ?_
  · obtain ⟨hprog, hload⟩ := x64HostOfLowered_loaded x64NativeCert.code x64ScaleLm x64ScaleImg
      x64ScaleLm_lit_check x64ScaleLm_labels_check x64ScaleImg.eq baseAddr hfit
    refine ⟨hload, ?_⟩
    have hc : x64NativeCert.code.IsInfixAt (x64ScaleHostOf baseAddr).prog 0 :=
      hprog ▸ List.prefix_refl _
    have hfn := (x64NativeCert.fnSpec (x64ScaleHostOf baseAddr) certΓ 0 hc
      hload.labels_unique certMod_acyclic certMod_wf certMod_wp
      (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      (fun _ hx => nomatch hx) fnScale_mem_certMod).2
    have ⟨has, hrs⟩ := certMod_legalSig_x64 fnScale fnScale_mem_certMod
    exact fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
      (List.mem_append_left _ (List.mem_map_of_mem fnScale_mem_certMod))
      (certΓ_noExit "scale" [i64] [i64]) hfn
  · intro baseAddr ins _ inBufs scrBufs s ra R hconf m _
    have hrdi : s.regs.get64 .rdi = k.toBitVec := by
      simpa [x64AbiReg, evalNativeArg, NativeAbi.ofArgs] using
        hconf.args_in 0 (by simp [NativeAbi.ofArgs]) (by decide)
    have hargs : x64Target.ArgsIn (as := [i64]) (k.toBitVec, ()) s :=
      ⟨_, rfl, .cons ⟨by decide, by simpa using hrdi⟩ .nil⟩
    exact ⟨(k.toBitVec, ()), hargs, ⟨k.toBitVec + k.toBitVec, rfl, rfl⟩⟩

/-- Unconditional concrete `VerifiedProc` wrapping `verified_image_proven x64ScaleImg`. -/
noncomputable def x64ScaleProc (k : UInt64) : VerifiedProc where
  sem := x64HostNativeSem M0DecodeRel x64ScaleHostOf
  image := x64ScaleImg
  domOk := nativeArenaDom (NativeAbi.ofArgs #[.imm k])
  entry := "scale"
  abi := NativeAbi.ofArgs #[.imm k]
  post := fun _ rc => rc = k.toBitVec + k.toBitVec
  sound := x64ScaleImg_spec k

private theorem x64ScaleProc_domOk_empty (k : UInt64) :
    (x64ScaleProc k).domOk #[] = true := by
  simp [x64ScaleProc, nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed,
    NativeAbi.ofArgs, maxNativeArenaBytes]

/-- Unconditional machine-level non-vacuity and per-input consistency for `x64ScaleProc`. -/
theorem x64ScaleProc_nonVacuous (k : UInt64) : (x64ScaleProc k).NonVacuous :=
  (x64ScaleProc k).nonVacuous_of_domOk (x64ScaleProc_domOk_empty k)

theorem x64ScaleProc_domOk_consistent (k : UInt64) :
    ¬ (x64ScaleProc k).image.Spec (x64ScaleProc k).sem (x64ScaleProc k).domOk
        (x64ScaleProc k).entry (x64ScaleProc k).abi (fun ins' _ => ins' ≠ #[]) :=
  (x64ScaleProc k).domOk_consistent (x64ScaleProc_domOk_empty k)

/-! ## 3. Real LeanQbe `LratBytes` X64 Bridge, Soundness, Consistency, & Decoder Narrowing -/

/-- Applying `VerifiedProc.post_of_returns` to `lratDom_nvAccept` and `lratX64_returns_accept`
derives UNSAT directly from the machine-level `VerifiedProc` (`<= std3`, `0` custom axioms). -/
theorem lratX64_unsat_from_returns (img : CodeImage) (hbuild : lratBuildX64 = .ok img) :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  have hpost : lratPost #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
    (lratX64Proc img hbuild).post_of_returns lratDom_nvAccept (lratX64_returns_accept img hbuild)
  exact hpost.2 rfl (by simp)

/-- Rejecting run returns `0#64` and satisfies `lratPost`. -/
theorem lratX64_reject_post (img : CodeImage) (hbuild : lratBuildX64 = .ok img) :
    lratPost #[nvDimacsBytes, nvLratRejectBytes] 0#64 :=
  (lratX64Proc img hbuild).post_of_returns lratDom_nvReject (lratX64_returns_reject img hbuild)

/-- Per-input consistency & operational totality on `lratDom_nvAccept` (closes per-input
`False`-equivalence). -/
theorem lratX64_domOk_consistent_and_total (img : CodeImage) (hbuild : lratBuildX64 = .ok img) :
    (¬ (lratX64Proc img hbuild).image.Spec (lratX64Proc img hbuild).sem
        (lratX64Proc img hbuild).domOk (lratX64Proc img hbuild).entry
        (lratX64Proc img hbuild).abi (fun ins' _ => ins' ≠ #[nvDimacsBytes, nvLratAcceptBytes])) ∧
    (∃ rc, (lratX64Proc img hbuild).image.Returns (lratX64Proc img hbuild).sem
        "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] rc ∧
      lratPost #[nvDimacsBytes, nvLratAcceptBytes] rc) :=
  ⟨(lratX64Proc img hbuild).domOk_consistent lratDom_nvAccept,
   (lratX64Proc img hbuild).exists_returns_of_domOk lratDom_nvAccept⟩

/-- Decoder-narrowing demonstration: any decoder `DecodeRel` implied by `M0DecodeRel` inherits
`lratBuildX64_sound`, operational `Returns`, and host-free `x64NativeSem` operational `Returns`. -/
theorem lratX64_narrow_decode (DecodeRel : DecodeRelType)
    (himpl : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    (img : CodeImage) (hbuild : lratBuildX64 = .ok img) :
    img.Spec (x64HostNativeSem DecodeRel (lratX64HostOf img hbuild))
      (lratDom 512) "lrat_check_bytes" (lratAbi 512) lratPost ∧
    img.Returns (x64HostNativeSem DecodeRel (lratX64HostOf img hbuild))
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 ∧
    img.Returns (x64NativeSem DecodeRel)
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 := by
  have hretHost : img.Returns (x64HostNativeSem DecodeRel (lratX64HostOf img hbuild))
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
    x64HostNativeSem_returns_mono_decode (lratX64_returns_accept img hbuild)
  have hretFree : img.Returns (x64NativeSem DecodeRel)
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
    x64NativeSem_returns_mono_decode himpl
      (x64HostNativeSem_returns_to_x64NativeSem
        (lratX64HostOf_loaded img hbuild)
        (lratX64_returns_accept img hbuild))
  exact ⟨x64HostNativeSem_mono_decode himpl (lratX64Proc img hbuild).sound, hretHost, hretFree⟩

/-- Non-vacuity and impossibility of `Spec ... False` for `lratX64Proc`. -/
theorem lratX64_nonVacuous_and_not_false (img : CodeImage) (hbuild : lratBuildX64 = .ok img) :
    (lratX64Proc img hbuild).NonVacuous ∧
    ¬ (lratX64Proc img hbuild).image.Spec (lratX64Proc img hbuild).sem
        (lratX64Proc img hbuild).domOk (lratX64Proc img hbuild).entry
        (lratX64Proc img hbuild).abi (fun _ _ => False) :=
  ⟨lratX64Proc_nonVacuous img hbuild,
   VerifiedProc.not_vacuous_of_nonVacuous (lratX64Proc_nonVacuous img hbuild)⟩

/-! ## 4. Live `MetaM` Parity with `native/Test/VerifiedKernelTest.lean` & Axiom Audits -/

private meta def fnv1a64 (bs : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [:bs.size] do
    h := h ^^^ (bs.get! i).toUInt64
    h := h * 0x100000001b3
  return h

run_meta do
  -- Verify live x86-64 compilation of lratBytesModule matches native/Test/VerifiedKernelTest.lean
  let lratDirs ← match Driver.compileFns x64Isa x64LegalTarget lratBytesModule.fns with
    | .ok ds => pure ds
    | .error e => throwError "lratBytes x64 compileFns failed: {e}"
  let img ← match ofAmd64ValidatedCodeImage ["lrat_check_bytes"] lratDirs with
    | .ok i => pure i
    | .error e => throwError "ofAmd64ValidatedCodeImage failed: {e}"
  if img.arch != .x86_64 then
    throwError "expected .x86_64 arch"
  if img.text.size != 3068 then
    throwError "x64 lrat text.size drift: got {img.text.size}, expected 3068"
  let ent := img.entry? "lrat_check_bytes"
  if ent != some 2512 then
    throwError "x64 lrat entry offset drift: got {repr ent}"
  let h := fnv1a64 img.text
  if h != 0x689b5b864829e42e then
    throwError "x64 lrat FNV-1a-64 drift vs VerifiedKernelTest: got {h}"
  if (img.checkValid ["lrat_check_bytes"]).isOk != true then
    throwError "x64 lrat checkValid failed"
  if CodeImage.ofHex .x86_64 img.toHex img.entries != img then
    throwError "x64 lrat ofHex/toHex roundtrip mismatch"

  checkAllowedAxioms
    [ ``LeanQbe.T.Native.hexDecode?_hexEncode
    , ``LeanQbe.T.Native.hexDecode_hexEncode
    , ``LeanQbe.T.Native.CodeImage.ofHex_toHex
    , ``LeanQbe.T.Native.CodeImage.checkValid_spec
    , ``LeanQbe.T.Native.region_split_bound
    , ``LeanQbe.T.Native.layoutBufs_arenaMem
    , ``LeanQbe.T.Amd64.NativeBridge.ofLoweredAmd64CodeImage_spec
    , ``LeanQbe.T.Amd64.NativeBridge.ofAmd64ValidatedCodeImage_spec
    , ``LeanQbe.T.Amd64.NativeBridge.x64_eventually_exists_steps
    , ``LeanQbe.T.Amd64.NativeBridge.x64_eventually_sound_at_ra
    , ``LeanQbe.T.Amd64.NativeBridge.x64_conformingCall_of_dom
    , ``LeanQbe.T.Amd64.NativeBridge.x64HostNativeSem_returns_to_x64NativeSem
    , ``LeanQbe.T.Amd64.NativeBridge.x64NativeSem_refines_x64HostNativeSem
    , ``LeanQbe.T.Amd64.NativeBridge.x64HostNativeSem_mono_decode
    , ``LeanQbe.T.Amd64.NativeBridge.x64_hostSpec_of_fnSpec
    , ``LeanQbe.T.Amd64.NativeBridge.x64_returns_of_eventually
    , ``LeanQbe.T.Amd64.NativeBridge.lratBuildX64_sound
    , ``LeanQbe.T.Amd64.NativeBridge.lratX64_returns_accept
    , ``LeanQbe.T.Amd64.NativeBridge.lratX64_returns_reject
    , ``LeanQbe.T.Amd64.NativeBridge.lratX64Proc_nonVacuous
    , ``LeanQbeTest.T.NativeBridgeX64Test.x64ScaleImg.eq
    , ``LeanQbeTest.T.NativeBridgeX64Test.x64ScaleImg_spec
    , ``LeanQbeTest.T.NativeBridgeX64Test.x64ScaleProc_nonVacuous
    , ``LeanQbeTest.T.NativeBridgeX64Test.x64ScaleProc_domOk_consistent
    , ``LeanQbeTest.T.NativeBridgeX64Test.lratX64_unsat_from_returns
    , ``LeanQbeTest.T.NativeBridgeX64Test.lratX64_reject_post
    , ``LeanQbeTest.T.NativeBridgeX64Test.lratX64_domOk_consistent_and_total
    , ``LeanQbeTest.T.NativeBridgeX64Test.lratX64_narrow_decode
    , ``LeanQbeTest.T.NativeBridgeX64Test.lratX64_nonVacuous_and_not_false
    ]
  let env ← getEnv
  checkNoForbiddenMods "NativeBridgeX64Test" env.header.moduleNames
    (fun m => isForbiddenArmMod m || isForbiddenVllMod m)
  IO.println ("OK (NativeBridgeX64Test): verified_image, x64ScaleProc, lratX64Proc, " ++
    "nonVacuous, domOk_consistent, hex parity, axioms PASS")

#print axioms x64ScaleImg.eq
#print axioms x64ScaleImg_spec
#print axioms x64ScaleProc_nonVacuous
#print axioms lratBuildX64_sound
#print axioms lratX64_unsat_from_returns
#print axioms lratX64Proc_nonVacuous
#print axioms lratX64_domOk_consistent_and_total

end LeanQbeTest.T.NativeBridgeX64Test
