/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Top-Level SingleFile Native WP Bridge (`SingleFile/FullWpTop`)

100% architecture-free (`0` ISA imports, `0` `Core.Cert` imports, `0` `sorry`, `0` custom axioms,
`0` `maxHeartbeats`, `<= std3`, `#assert_std3`) top-level semantic bridge connecting:
- `SingleFile/FullWpCanon.lean` (`sfCanonΓplain`, `sfCanonΓ`, `Sf5StageCanonDeps`,
  `sf5StageCanonOk_of_deps`, `foldFnEnv_rtLive_le_swar`),
- `SingleFile/FullWpDefP0.lean` (end-to-end 5-stage positive acceptance of `sfStreamDefP0`:
  `def P0 : Sort 1 := Sort 0` returning exact `rc = 0#64` with `live_objs = 0` on every non-null
  call site),
- `SingleFile/FullWpBadHdr.lean` (infinite malformed-header family `sfIsBadLksfHeader` returning
  `rc ≠ 0#64`, `rc = 13#64` on non-null slab, across BOTH Plain & Mode-V ABIs),
- `SingleFile/ByteSemBridge.lean` (`lkSfArenaAbi`, `lkSfArenaAbiModeV`, `LkSingleFileNativePostB8`,
  `LkSingleFileNativePostStd3`, `LkSfArenaModeVDom`),

directly into the exact `hbodySpec` shape required by the dual-arch real `byteSemRoRel` lifters
(`lkSfX64_spec_of_entries_{plain,modeV}` and `lkSfArm64_spec_of_entries_{plain,modeV}`)!

## Candid Scope
- **Plain ABI (`lkSfArenaAbi sfSlabLen`, `trusted_mv_ptr = 0`, `sfPlainLiveDom`)**:
  - Admits concrete positive witness `#[sfStreamDefP0]` (71 B `LKSF` encoding `def P0 : Sort 1 :=
  Sort 0`)
    AND the infinite malformed-header family `#[bs]` (`sfIsBadLksfHeader bs = true`).
  - Proves `LkSingleFileNativePostB8 sfPlainDeclsOf`, `LkSingleFileNativePostStd3 sfPlainDeclsOf`,
    universal `obs.rc ≠ 0#64` on all malformed headers, AND exact `rets.1 = 0#64` on every non-null
    conforming call site (`sfDefP0_hbodySpec_nonNull`) for `#[sfStreamDefP0]`!
  - Works uniformly for BOTH `modeV = false` (Plain 5-stage realization) AND `modeV = true`
    (Mode-V 5-stage realization) and BOTH standard X64 (`lkSfRtLiveMod`) AND SWAR Arm64
    (`lkSfRtLiveSwarMod`).
- **Mode-V ABI (`lkSfArenaAbiModeV sfSlabLen`, `trusted_mv_ptr = .ptr 1`, `out_hits_ptr =
.scratchPtr 1`,
  `sfModeVBadHdrDom`)**:
  - Enforces strict trusted-pin separation (`LkSfArenaModeVDom sfSlabLen sfModeVTrustedBlob32 ...`).
  - Proves `LkSingleFileNativePostB8`, `LkSingleFileNativePostStd3`, `obs.rc ≠ 0#64`, and exact
    machine-observed `decodeModeVHits obs = 0` across the infinite malformed-header family.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Decidable Domains, Declarative Sequences, & Native Postconditions -/

/-- Decidable extra domain guard for live Plain SingleFile checking (admits concrete positive
witness `sfStreamDefP0` and the infinite malformed-header family `sfIsBadLksfHeader`). -/
@[expose] def sfPlainLiveExtraDom : NativeDom :=
  fun ins =>
    decide (ins.size = 1) &&
      (decide (ins[0]! = sfStreamDefP0) || sfIsBadLksfHeader ins[0]!)

/-- Full decidable Plain arena domain (`lkSfArenaDom (lkSfArenaAbi sfSlabLen) sfSlabLen`). -/
@[expose] def sfPlainLiveDom : NativeDom :=
  lkSfArenaDom (lkSfArenaAbi sfSlabLen) sfSlabLen sfPlainLiveExtraDom

/-- Concrete 32-byte caller-owned trusted `LKMV` header (`total_len = 32`, magic `"LKMV"`). -/
@[expose] def sfModeVTrustedBlob32 : List UInt8 :=
  encodeU64LE 32 ++ sfU32LE 0x564D4B4C ++ List.replicate 20 0

/-- Full decidable Mode-V arena domain with strict trusted-pin input separation
(`LkSfArenaModeVDom`)
covering the infinite malformed-header family on `ins[0]` paired with `sfModeVTrustedBlob32` on
`ins[1]`. -/
@[expose] def sfModeVBadHdrDom : NativeDom :=
  LkSfArenaModeVDom sfSlabLen sfModeVTrustedBlob32 fun ins => sfIsBadLksfHeader ins[0]!

/-- Strengthened Plain native postcondition combining `LkSingleFileNativePostB8`,
`LkSingleFileNativePostStd3`, return-code classification on `sfStreamDefP0`, and unconditional
non-zero rejection on all malformed headers. -/
@[expose] def sfPlainLivePost : NativePost :=
  fun ins obs =>
    LkSingleFileNativePostB8 sfPlainDeclsOf ins obs ∧
    LkSingleFileNativePostStd3 sfPlainDeclsOf ins obs ∧
    (ins = #[sfStreamDefP0] → obs.rc = 0#64 ∨ obs.rc = 13#64 ∨ obs.rc = 15#64) ∧
    (ins.size = 1 → sfIsBadLksfHeader ins[0]! = true → obs.rc ≠ 0#64)

/-- Strengthened Mode-V native postcondition on `sfModeVBadHdrDom`: bounded & unbounded soundness,
unconditional non-zero rejection (`obs.rc ≠ 0#64`), and exact zero Mode-V hit count read from
`scratch[1]`. -/
@[expose] def sfModeVBadHdrPost : NativePost :=
  fun ins obs =>
    LkSingleFileNativePostB8 (fun _ => []) ins obs ∧
    LkSingleFileNativePostStd3 (fun _ => []) ins obs ∧
    obs.rc ≠ 0#64 ∧
    decodeModeVHits obs = 0

theorem sfPlainLiveDom_defP0 : sfPlainLiveDom #[sfStreamDefP0] = true := by decide

theorem sfPlainLiveDom_empty : sfPlainLiveDom #[[]] = true := by decide

theorem sfPlainLiveDom_badHdr {bs : List UInt8} (hbad : sfIsBadLksfHeader bs = true)
    (hlen : bs.length + sfSlabLen ≤ maxNativeArenaBytes) :
    sfPlainLiveDom #[bs] = true := by
  unfold sfPlainLiveDom lkSfArenaDom sfPlainLiveExtraDom nativeArenaDom NativeAbi.guardDom
    lkSfArenaAbi NativeAbi.ofArgs
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨lkSfArenaAbi_wellFormed_one sfSlabLen, ?_⟩, by decide⟩, rfl, Or.inr ?_⟩
  · simpa using hlen
  · simpa using hbad

theorem sfPlainLiveDom_implies_arenaDom (ins : NativeInputs) (h : sfPlainLiveDom ins = true) :
    nativeArenaDom (lkSfArenaAbi sfSlabLen) maxNativeArenaBytes ins = true :=
  (lkSfArenaDom_implies_arenaDom h).1

theorem sfModeVTrustedBlob32_len : sfModeVTrustedBlob32.length = 32 := by decide

theorem sfModeVTrustedBlob32_hdr : decodeU64LE sfModeVTrustedBlob32 = 32 := by decide

theorem sfModeVBadHdrDom_empty : sfModeVBadHdrDom #[[], sfModeVTrustedBlob32] = true := by decide

theorem sfModeVBadHdrDom_badHdr {bs : List UInt8} (hbad : sfIsBadLksfHeader bs = true)
    (hlen : bs.length + 32 + sfSlabLen + 8 ≤ maxNativeArenaBytes) :
    sfModeVBadHdrDom #[bs, sfModeVTrustedBlob32] = true := by
  unfold sfModeVBadHdrDom LkSfArenaModeVDom lkSfArenaDom nativeArenaDom NativeAbi.guardDom
    lkSfArenaAbiModeV NativeAbi.ofArgs
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨lkSfArenaAbiModeV_wellFormed_two sfSlabLen, ?_⟩, by decide⟩, ⟨rfl, rfl,
    by rw [sfModeVTrustedBlob32_len]; decide,
    by rw [sfModeVTrustedBlob32_len]; decide,
    by rw [sfModeVTrustedBlob32_hdr, sfModeVTrustedBlob32_len]⟩, ?_⟩
  · simpa [sfModeVTrustedBlob32_len, Nat.add_assoc] using hlen
  · simpa using hbad

theorem sfModeVBadHdrDom_implies_arenaDom (ins : NativeInputs) (h : sfModeVBadHdrDom ins = true) :
    nativeArenaDom (lkSfArenaAbiModeV sfSlabLen) maxNativeArenaBytes ins = true :=
  (lkSfArenaModeVDom_implies_trustedPin h).1

/-- Pure CIC bounded `Sort 0..8` (`0` hyps beyond `std3`) single-file declaration sequence for
`[sfDeclDefP0]` (`def P0 : Sort 1 := Sort 0`). -/
theorem sfDeclDefP0_seqB8 :
    LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
      [sfDeclDefP0] VBudget.empty sfLkEnvDefP0 sfVEnvDefP0 :=
  .cons ⟨sfDeclDefP0_addLkDecl, sfDeclDefP0_trEnv', Or.inr ⟨sfVDeclDefP0, sfDeclDefP0_addDeclB8⟩⟩
    .nil

/-- Pure CIC unbounded (`WFStd3StdHooks`) single-file declaration sequence for `[sfDeclDefP0]`. -/
theorem sfDeclDefP0_seqStd3 :
    LkSingleFileSeqStd3 {} Spec.VEnv.empty [sfDeclDefP0] sfLkEnvDefP0 sfVEnvDefP0 :=
  .cons ⟨sfDeclDefP0_addLkDecl, sfDeclDefP0_trEnv',
    Or.inr ⟨sfVDeclDefP0, trivial, sfDeclDefP0_std3_step.2.2.2.1, sfDeclDefP0_vAddDecl⟩⟩ .nil

theorem sfPlain_postB8_defP0 (obs : NativeObs) :
    LkSingleFileNativePostB8 sfPlainDeclsOf #[sfStreamDefP0] obs :=
  lkSingleFileNativePostB8_of_seq fun _ =>
    ⟨VBudget.empty, sfLkEnvDefP0, sfVEnvDefP0, sfPlainDeclsOf_defP0 ▸ sfDeclDefP0_seqB8⟩

theorem sfPlain_postStd3_defP0 (obs : NativeObs) :
    LkSingleFileNativePostStd3 sfPlainDeclsOf #[sfStreamDefP0] obs :=
  lkSingleFileNativePostStd3_of_seq fun _ =>
    ⟨sfLkEnvDefP0, sfVEnvDefP0, sfPlainDeclsOf_defP0 ▸ sfDeclDefP0_seqStd3⟩

theorem sf_postB8_of_rc_ne_zero {declsOf : NativeInputs → List LkDecl}
    {ins : NativeInputs} {obs : NativeObs} (hne : obs.rc ≠ 0#64) :
    LkSingleFileNativePostB8 declsOf ins obs :=
  fun hrc => absurd hrc hne

theorem sf_postStd3_of_rc_ne_zero {declsOf : NativeInputs → List LkDecl}
    {ins : NativeInputs} {obs : NativeObs} (hne : obs.rc ≠ 0#64) :
    LkSingleFileNativePostStd3 declsOf ins obs :=
  fun hrc => absurd hrc hne

/-! ## 2. Arena Decomposition Helpers -/

private theorem sf_arenaMem_plain {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {ins : NativeInputs} {m : Mem 64}
    (hsz : ins.size = 1)
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ (filePtr slabPtr : BitVec 64),
      inBufs = [(filePtr, ins[0]!)] ∧
      scrBufs = [(slabPtr, List.replicate sfSlabLen 0)] ∧
      filePtr.toNat + ins[0]!.length < 2 ^ 64 ∧
      slabPtr.toNat + sfSlabLen < 2 ^ 64 ∧
      (region slabPtr sfSlabLen ⋆ bytes filePtr ins[0]! ⋆ emp) m := by
  rcases hin with ⟨hli, hgi⟩
  rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  have hls1 : scrBufs.length = 1 := hls
  cases inBufs with
  | nil => cases hli1
  | cons p0 restI =>
    cases restI with
    | cons _ _ => cases hli1
    | nil =>
      cases scrBufs with
      | nil => cases hls1
      | cons s0 restS =>
        cases restS with
        | cons _ _ => cases hls1
        | nil =>
          rcases p0 with ⟨fp, fb⟩
          rcases s0 with ⟨sp, sb⟩
          have hfb : fb = ins[0]! := by
            have h0 := hgi 0 (by omega)
            have hi0 : ins[0]'(by omega) = ins[0]! := by
              rw [getElem!_pos ins 0 (by omega)]
            exact h0.trans hi0
          have hsb : sb = List.replicate sfSlabLen 0 := hgs 0 (by decide)
          subst hfb; subst hsb
          have hnwF : fp.toNat + ins[0]!.length < 2 ^ 64 := hnwi (fp, ins[0]!) (by simp)
          have hnwS : sp.toNat + sfSlabLen < 2 ^ 64 := by
            have h := hnws (sp, List.replicate sfSlabLen 0) (by simp)
            simpa [List.length_replicate] using h
          refine ⟨fp, sp, rfl, rfl, hnwF, hnwS, ?_⟩
          dsimp only [arenaMem] at hm
          rw [Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_emp] at hm
          have h1 : (Eq ((List.replicate sfSlabLen (0 : UInt8)).At sp) ⋆ Eq (ins[0]!.At fp)) m :=
            by fperm hm
          have h2 : (region sp sfSlabLen ⋆ bytes fp ins[0]!) m :=
            sep_mono (fun _ hr => ⟨List.replicate sfSlabLen 0, List.length_replicate, hr.symm⟩) h1
          rwa [Std.ExtHashMap.sep_emp]

private theorem sf_arenaMem_modeV {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {ins : NativeInputs} {m : Mem 64}
    (hsz : ins.size = 2)
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ (filePtr mvPtr slabPtr hitsPtr : BitVec 64),
      inBufs = [(filePtr, ins[0]!), (mvPtr, ins[1]!)] ∧
      scrBufs = [(slabPtr, List.replicate sfSlabLen 0), (hitsPtr, List.replicate 8 0)] ∧
      filePtr.toNat + ins[0]!.length < 2 ^ 64 ∧
      slabPtr.toNat + sfSlabLen < 2 ^ 64 ∧
      (cell64 hitsPtr 0#64 ⋆
        (region slabPtr sfSlabLen ⋆ bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]!)) m := by
  rcases hin with ⟨hli, hgi⟩
  rcases hscr with ⟨hls, hgs⟩
  have hli2 : inBufs.length = 2 := hli.trans hsz
  have hls2 : scrBufs.length = 2 := hls
  cases inBufs with
  | nil => cases hli2
  | cons p0 restI1 =>
    cases restI1 with
    | nil => cases hli2
    | cons p1 restI2 =>
      cases restI2 with
      | cons _ _ => cases hli2
      | nil =>
        cases scrBufs with
        | nil => cases hls2
        | cons s0 restS1 =>
          cases restS1 with
          | nil => cases hls2
          | cons s1 restS2 =>
            cases restS2 with
            | cons _ _ => cases hls2
            | nil =>
              rcases p0 with ⟨fp, fb⟩
              rcases p1 with ⟨mp, mb⟩
              rcases s0 with ⟨sp, sb⟩
              rcases s1 with ⟨hp, hb⟩
              have hfb : fb = ins[0]! := by
                have h0 := hgi 0 (by omega)
                rw [getElem!_pos ins 0 (by omega)]; exact h0
              have hmb : mb = ins[1]! := by
                have h1 := hgi 1 (by omega)
                rw [getElem!_pos ins 1 (by omega)]; exact h1
              have hsb : sb = List.replicate sfSlabLen 0 := hgs 0 (by decide)
              have hhb : hb = List.replicate 8 0 := hgs 1 (by decide)
              subst hfb; subst hmb; subst hsb; subst hhb
              have hnwF : fp.toNat + ins[0]!.length < 2 ^ 64 := hnwi (fp, ins[0]!) (by simp)
              have hnwS : sp.toNat + sfSlabLen < 2 ^ 64 := by
                have h := hnws (sp, List.replicate sfSlabLen 0) (by simp)
                simpa [List.length_replicate] using h
              refine ⟨fp, mp, sp, hp, rfl, rfl, hnwF, hnwS, ?_⟩
              dsimp only [arenaMem] at hm
              rw [Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_emp] at hm
              have hcell0 : Eq ((List.replicate 8 (0 : UInt8)).At hp) = cell64 hp 0#64 := by
                change Eq ((List.replicate 8 (0 : UInt8)).At hp) =
                  Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hp)
                have hrep : List.replicate 8 (0 : UInt8) =
                  Int.toBytes 8 (0#64 : BitVec 64).toInt := by
                  decide
                rw [hrep]
              rw [hcell0] at hm
              have hreg : ∀ m', Eq ((List.replicate sfSlabLen (0 : UInt8)).At sp) m' →
                  region sp sfSlabLen m' := fun _ hr =>
                ⟨List.replicate sfSlabLen 0, List.length_replicate, hr.symm⟩
              have hm1 : ((Eq (ins[0]!.At fp) ⋆ Eq (ins[1]!.At mp)) ⋆
                  (region sp sfSlabLen ⋆ cell64 hp 0#64)) m := by
                rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
                rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
                exact sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA,
                  sep_iff.mpr ⟨mB1, mB2, hu2, hd2, hreg _ hmB1, hmB2⟩⟩
              unfold bytes; fperm hm1

private theorem sf_cell64_zero_readOuts {hitsPtr slabPtr : BitVec 64} {m' : Mem 64}
    {R : Mem 64 → Prop}
    (hm' : (cell64 hitsPtr 0#64 ⋆ R) m') :
    ArenaReadsOuts m' [(slabPtr, List.replicate sfSlabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV sfSlabLen).outs #[encodeU64LE 0] := by
  have hrep : Int.toBytes 8 (0#64 : BitVec 64).toInt = encodeU64LE 0 := by decide
  have hmAt : (Eq ((encodeU64LE 0).At hitsPtr) ⋆ R) m' := by
    rw [← hrep]; exact hm'
  have hld : m'.loadBytes hitsPtr 8 = some (encodeU64LE 0) :=
    loadBytes_sep_At (a := hitsPtr) (bs := encodeU64LE 0) (by decide) hmAt
  exact ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := encodeU64LE 0) (by simpa using hld)

private theorem sf_nativeArgs_plain (filePtr slabPtr : BitVec 64) (bs : List UInt8) :
    nativeArgs [(filePtr, bs)] [(slabPtr, List.replicate sfSlabLen 0)]
      (lkSfArenaAbi sfSlabLen).args.toList =
    (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, 0#64, ()) := by
  simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl

private theorem sf_nativeArgs_modeV (filePtr mvPtr slabPtr hitsPtr : BitVec 64)
    (bs mvBs : List UInt8) :
    nativeArgs [(filePtr, bs), (mvPtr, mvBs)]
      [(slabPtr, List.replicate sfSlabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV sfSlabLen).args.toList =
    (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, hitsPtr,
      ()) := by
  simp [nativeArgs, evalNativeArg, lkSfArenaAbiModeV, NativeAbi.ofArgs, List.length_replicate]; rfl

private theorem sf_array_eq_singleton {α : Type _} [Inhabited α] {a : Array α} {x : α}
    (hsz : a.size = 1) (h0 : a[0]! = x) : a = #[x] := by
  cases a with
  | mk l =>
    cases l with
    | nil => cases hsz
    | cons y rest =>
      cases rest with
      | cons _ _ => cases hsz
      | nil =>
        have hy : y = x := by simpa using h0
        subst hy; rfl

/-! ## 3. Master Arch-Free `hbodySpec` Theorems (`Plain` + `Non-Null rc=0` + `Mode-V`) -/

/-- **Master Arch-Free Plain `hbodySpec` (`0` ISA imports, `<= std3`):**
discharges the EXACT `hbodySpec` obligation of `lkSfX64_spec_of_entries_{plain,modeV}` and
`lkSfArm64_spec_of_entries_{plain,modeV}` for `sfPlainLiveDom` and `sfPlainLivePost`! -/
theorem sfPlainLive_hbodySpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Ref : ∀ ro, Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    (modeV : Bool) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
    ∀ ro, RoConformsAt lkSfAdLayerMod ro →
      (∀ s ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
        "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive"],
        ∃ p : BitVec 64, ro.codeAddr s = some p ∧ p ≠ 0#64) →
      ∀ ins, sfPlainLiveDom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs (lkSfArenaAbi sfSlabLen).scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Func.wpRoInd ro (Γ ro) (sfAdCodeSpec Γplain Γ ro) lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbi sfSlabLen).args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs (lkSfArenaAbi sfSlabLen).outs outs ∧
              sfPlainLivePost ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False) := by
  intro Γplain Γ ro _ hAddrs ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _
  have hEx := (lkSfArenaDom_implies_arenaDom hdom).2.2
  unfold sfPlainLiveExtraDom at hEx
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hEx
  rcases hEx with ⟨hsz, hDef | hBad⟩
  · obtain ⟨fp, sp, rfl, rfl, hnwF, hnwS, hm0⟩ := sf_arenaMem_plain hsz hin hscr hnwi hnws hm
    have hinsEq : ins = #[sfStreamDefP0] := sf_array_eq_singleton hsz hDef
    rw [sf_nativeArgs_plain, hDef]
    have hwp := sfCanonΓ_check_arena_native_defP0 deps api hL2Sub modeV ro (hL1Ref ro)
      hndRt hfl hsc hAddrs hnwS (hDef ▸ hnwF) (hDef ▸ hm0)
    refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
      (fun _ _ _ _ _ _ _ h => h) (fun ⟨rc, ⟨⟩⟩ m' ⟨h0, h15, h13, _⟩ => ?_)
      (fun _ _ _ _ hx => hx) _ m hwp
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    rw [hinsEq]
    refine ⟨sfPlain_postB8_defP0 _, sfPlain_postStd3_defP0 _, fun _ => ?_, fun _ hbad => ?_⟩
    · by_cases hsp : sp = 0#64
      · exact Or.inr (Or.inr (h15 hsp))
      · by_cases hfp : fp = 0#64
        · exact Or.inr (Or.inl (h13 hsp hfp))
        · exact Or.inl (h0 hsp hfp)
    · simp [sfStreamDefP0_not_bad] at hbad
  · obtain ⟨fp, sp, rfl, rfl, hnwF, hnwS, hm0⟩ := sf_arenaMem_plain hsz hin hscr hnwi hnws hm
    rw [sf_nativeArgs_plain]
    have hwp := lk_sf_check_arena_native_badHdr_core deps hndRt hL1Ref modeV ro
      (slabPtr := sp) (filePtr := fp) (mvPtr := 0#64) (hitsPtr := 0#64) (bs := ins[0]!)
      (R := emp) hnwS hnwF hBad (Or.inl rfl) (fun _ => hm0)
    refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
      (fun _ _ _ _ _ _ _ h => h) (fun ⟨rc, ⟨⟩⟩ m' ⟨hne, _, _⟩ => ?_)
      (fun _ _ _ _ hx => hx) _ m hwp
    refine ⟨#[], ArenaReadsOuts.empty,
      sf_postB8_of_rc_ne_zero hne, sf_postStd3_of_rc_ne_zero hne, fun heq => ?_, fun _ _ => hne⟩
    rw [heq] at hBad; simp [sfStreamDefP0_not_bad] at hBad

/-- **Exact Non-Null Acceptance `hbodySpec` for `sfStreamDefP0` (`rets.1 = 0#64`, `0` ISA
imports):**
whenever both the input buffer pointer (`inBufs[0].1`) and scratch slab pointer (`scrBufs[0].1`)
are non-null (as in `conformingCallRoRel_of_dom_core` at `M.arenaBase = 0x200000#64`),
`lk_sf_check_arena_native` provably returns **EXACT `rets.1 = 0#64`**! -/
theorem sfDefP0_hbodySpec_nonNull {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Ref : ∀ ro, Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    (modeV : Bool) (ro : RoState)
    (hAddrs : ∀ s ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
      "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive"],
      ∃ p : BitVec 64, ro.codeAddr s = some p ∧ p ≠ 0#64)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m : Mem 64}
    (hin : ArenaMatchesInputs inBufs #[sfStreamDefP0])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    (hfpNe : (inBufs.getD 0 (0#64, [])).1 ≠ 0#64)
    (hspNe : (scrBufs.getD 0 (0#64, [])).1 ≠ 0#64)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
    Func.wpRoInd ro (Γ ro) (sfAdCodeSpec Γplain Γ ro) lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi sfSlabLen).args.toList) m
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs (lkSfArenaAbi sfSlabLen).outs outs ∧
        rets.1 = 0#64 ∧ sfPlainLivePost #[sfStreamDefP0] ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  intro Γplain Γ
  obtain ⟨fp, sp, rfl, rfl, hnwF, hnwS, hm0⟩ := sf_arenaMem_plain rfl hin hscr hnwi hnws hm
  dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hfpNe hspNe
  rw [sf_nativeArgs_plain]
  have hwp := sfCanonΓ_check_arena_native_defP0 deps api hL2Sub modeV ro (hL1Ref ro)
    hndRt hfl hsc hAddrs hnwS (by simpa using hnwF) (by simpa using hm0)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ h => h) (fun ⟨rc, ⟨⟩⟩ m' ⟨h0, _, _, _⟩ => ?_)
    (fun _ _ _ _ hx => hx) _ m hwp
  have hrc0 : rc = 0#64 := h0 hspNe hfpNe
  refine ⟨#[], ArenaReadsOuts.empty, hrc0, sfPlain_postB8_defP0 _, sfPlain_postStd3_defP0 _,
    fun _ => Or.inl hrc0, fun _ hbad => by simp [sfStreamDefP0_not_bad] at hbad⟩

/-- **Master Arch-Free Mode-V `hbodySpec` (`lkSfArenaAbiModeV`, `0` ISA imports, `<= std3`):**
discharges the EXACT `hbodySpec` obligation of `lkSfX64_spec_of_entries_modeV` and
`lkSfArm64_spec_of_entries_modeV` over `sfModeVBadHdrDom` (`trusted_mv_ptr = .ptr 1`,
`out_hits_ptr = .scratchPtr 1`, `outs = #[(1, 8)]`), proving `obs.rc ≠ 0#64` and exact machine-
observed `decodeModeVHits obs = 0`! -/
theorem sfModeVBadHdr_hbodySpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hL1Ref : ∀ ro, Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (modeV : Bool) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
    ∀ ro, RoConformsAt lkSfAdLayerMod ro →
      ∀ ins, sfModeVBadHdrDom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Func.wpRoInd ro (Γ ro) (sfAdCodeSpec Γplain Γ ro) lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
              sfModeVBadHdrPost ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False) := by
  intro Γplain Γ ro _ ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _
  obtain ⟨_, hsz, _, _, _, _, hBad⟩ := lkSfArenaModeVDom_implies_trustedPin hdom
  obtain ⟨fp, mp, sp, hp, rfl, rfl, hnwF, hnwS, hm0⟩ :=
    sf_arenaMem_modeV hsz hin hscr hnwi hnws hm
  rw [sf_nativeArgs_modeV]
  have hwp := lk_sf_check_arena_native_badHdr_core deps hndRt hL1Ref modeV ro
    (slabPtr := sp) (filePtr := fp) (mvPtr := mp) (hitsPtr := hp) (bs := ins[0]!)
    (R := cell64 hp 0#64 ⋆ bytes mp ins[1]!) hnwS hnwF hBad
    (Or.inr ⟨0#64, region sp sfSlabLen ⋆ bytes fp ins[0]! ⋆ bytes mp ins[1]!, hm0,
      fun _ hm0' => by fperm hm0'⟩)
    (fun _ => by fperm hm0)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ h => h) (fun ⟨rc, ⟨⟩⟩ m' ⟨hne, _, R', hm'⟩ => ?_)
    (fun _ _ _ _ hx => hx) _ m hwp
  refine ⟨#[encodeU64LE 0], sf_cell64_zero_readOuts (sep_cast hm' (sep_assoc _ _ _)),
    sf_postB8_of_rc_ne_zero hne, sf_postStd3_of_rc_ne_zero hne, hne, rfl⟩

end

private theorem lkSfFullWpTop_std3_bundle : True := by
  let _ := @sfPlainLiveDom_defP0
  let _ := @sfPlainLiveDom_badHdr
  let _ := @sfModeVBadHdrDom_badHdr
  let _ := @sfDeclDefP0_seqB8
  let _ := @sfDeclDefP0_seqStd3
  let _ := @sfPlainLive_hbodySpec
  let _ := @sfDefP0_hbodySpec_nonNull
  let _ := @sfModeVBadHdr_hbodySpec
  trivial

#assert_std3 lkSfFullWpTop_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
