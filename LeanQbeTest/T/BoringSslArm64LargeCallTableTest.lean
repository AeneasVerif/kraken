/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.Native.ByteSemRo
import LeanQbe.T.Arm64.FrameLemmas
import LeanQbe.T.Arm64.IselPairLemmas5
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.RegaFlat
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.IselPair
meta import LeanQbe.T.Arm64.IselPairLemmas5
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.Arm64.Frame
meta import LeanQbe.T.Native.Std3Guard

/-!
# AAPCS64 AArch64 Large-Code-Model (`ADRP + ADD :lo12:`) & SFI `callTable` Suite (`IC-4d`/`IC-4e`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`, `0` `sorry`, `0` `unsafe`):
1. `armFrameLarge` config (`ADRP + ADD :lo12: + ADD_s + BLR`, `abiClean = true`,
   `noLitAddrProgRo = true`, Pitfall 5 empty-table `effFrame = 16`).
2. Closed BoringSSL-style dispatch module (`fn_sha256_tag`, `fn_sha384_tag`, `bssl_md_dispatch`)
   lowered through `armIsaLarge` + `pairDirs`, assembled via `assembleArm64RoCodeImage`, and
   verified via `lowerFn_pair_large_tables_ro_correct` + `arm64_tablesOk_of_v2Layout` +
   `spec_byteSemRo_of_fnSpecRo` to closed host-free `Arm64.Native.byteSemRo` (`base % 4096 = 0`)
   `Returns` witnesses for every slot.
3. Direct `checkPageImage` 4 KiB page-aligned (`base % 4096 = 0`) kernel validation on
   `ADRP + ADD :lo12:` large-model `callTable` directives (`Arm64V2PageCodeLoaded`) +
   `arm64_tablesOk_of_pageCodeImage` + `lowerFn_pair_large_tables_correct`, plus `P0-18`
   regressions proving unaligned `checkImage` and unaligned `base = 0x1004` are rejected.
4. `> 1.1 MiB` `.text` scale test (`#eval`): verifies small-model `ADR` (`armCallTable`) fails
   encoding past `±1 MiB`, while `armCallTableLarge` (`ADRP + ADD :lo12:`) succeeds in both
   `assembleArm64Ro` and `ElfLower.lowerDirectives` + `emitElf64` with `readelf -rW` confirming
   `R_AARCH64_ADR_PREL_PG_HI21` and `R_AARCH64_ADD_ABS_LO12_NC` relocations targeting the `.text`
   trampoline table label.
5. `IC-4e` SFI bounds-clamped hardening (`armCallTableLargeSfi`): verifies `abiClean = true`,
   `noLitAddrProgRo = true`, `armCallTableLargeSfi_inBounds_spec`,
   `armCallTableLargeSfi_oob_clamped_spec`, `arm64_image_check`, and closed host-free `byteSemRo`
   `Returns` witnesses for in-bounds `idx = 0, 1` AND out-of-bounds corrupted `idx = 999` (safely
   clamped to slot `0`).
6. `#assert_std3` audit on all new theorems + exported root witness.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslArm64LargeCallTableTest

open Kraken.AArch64
open Std Std.ExtHashMap
open Kraken
open LeanQbe.T LeanQbe.T.Notation LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "BoringSslArm64LargeCallTableTest leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `armFrameLarge` Config, `abiClean`, `noLitAddrProgRo`, & Pitfall 5 -/

def bsslMdTbl : CallTable := ⟨"bssl_md_tbl", ["fn_sha256_tag", "fn_sha384_tag"]⟩
def emptyTbl : CallTable := ⟨"empty_tbl", []⟩

theorem armFrameLarge_config :
    armFrameLarge.callIdxReg? = some (.reg .X9) ∧
    armFrameLarge.tableStride = 4 ∧
    (armFrameLarge.callTable "bssl_md_tbl" (.reg .X9)).length = 4 ∧
    abiClean (armFrameLarge.callTable "bssl_md_tbl" (.reg .X9)) = true ∧
    abiClean (armFrameLarge.emitTable bsslMdTbl) = true ∧
    noLitAddrProgRo (armFrameLarge.callTable "bssl_md_tbl" (.reg .X9)) = true ∧
    noLitAddrProgRo (armFrameLarge.emitTable bsslMdTbl) = true ∧
    noLitAddrProg (armFrameLarge.callTable "bssl_md_tbl" (.reg .X9)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pitfall 5 on `armIsaLarge`: even when `E.callees = []` and `emptyTbl.targets = []`,
`isZeroLeaf = false` and `effFrame = 16` so `BLR x16` never clobbers caller `X30` (`LR`). -/
theorem armIsaLarge_pitfall5_empty_table :
    let hArm : armIsaLarge.Hints := {}
    let E : Rega.Ext := { callees := [], exits := [] }
    Rega.isZeroLeaf armIsaLarge hArm E [] = true ∧
    Rega.effFrame armIsaLarge hArm E [] = 0 ∧
    Rega.isZeroLeaf armIsaLarge hArm E [emptyTbl] = false ∧
    Rega.effFrame armIsaLarge hArm E [emptyTbl] = 16 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Closed BoringSSL MD Dispatch Module (`armIsaLarge` + `pairDirs` + `byteSemRo`) -/

def sha256Flat : TFlatFn :=
  { name := "fn_sha256_tag", as := [i64], rs := [i64]
    body := .let_ ⟨.add i64, (.var 0, .imm 0x256#64, ())⟩ (.ret (.var 0, ())) }

def sha384Flat : TFlatFn :=
  { name := "fn_sha384_tag", as := [i64], rs := [i64]
    body := .let_ ⟨.add i64, (.var 0, .imm 0x384#64, ())⟩ (.ret (.var 0, ())) }

def bsslMdDispatchFlat : TFlatFn :=
  { name := "bssl_md_dispatch", as := [i64, i64], rs := [i64]
    body := .let_ ⟨.trunc 64 32, (.var 1, ())⟩
      (.callTable bsslMdTbl (as := [i64]) [i64] (.var 0) (.var 1, ()) (.ret (.var 0, ()))) }

abbrev sha256Fn : Fn := sha256Flat.toFn
abbrev sha384Fn : Fn := sha384Flat.toFn
abbrev bsslMdDispatchFn : Fn := bsslMdDispatchFlat.toFn

theorem sha256Flat_wf : sha256Flat.body.wfCheck (pushTypes sha256Flat.as []) [] = true := rfl
theorem sha384Flat_wf : sha384Flat.body.wfCheck (pushTypes sha384Flat.as []) [] = true := rfl
theorem bsslMdDispatchFlat_wf :
    bsslMdDispatchFlat.body.wfCheck (pushTypes bsslMdDispatchFlat.as []) [] = true := rfl

theorem sha256Fn_wf : sha256Fn.Wf := by t_wf_reify
theorem sha384Fn_wf : sha384Fn.Wf := by t_wf_reify
theorem bsslMdDispatchFn_wf : bsslMdDispatchFn.Wf := by t_wf_reify

def bsslMdEnv : Env
  | "fn_sha256_tag", [.bits 64], [.bits 64] => fun (x, ()) m Q _ => Q (x + 0x256#64, ()) m
  | "fn_sha384_tag", [.bits 64], [.bits 64] => fun (x, ()) m Q _ => Q (x + 0x384#64, ()) m
  | "bssl_md_dispatch", [.bits 64, .bits 64], [.bits 64] => fun (tag, x, ()) m Q _ =>
      ((tag.setWidth 32 = 0#32 ∧ Q (x + 0x256#64, ()) m) ∨
       (tag.setWidth 32 = 1#32 ∧ Q (x + 0x384#64, ()) m))
  | _, _, _ => fun _ _ _ _ => False

theorem sha256Fn_wpRo (ro : RoState) : ∀ xs m Q X,
    bsslMdEnv "fn_sha256_tag" [i64] [i64] xs m Q X →
      Func.wpRo ro bsslMdEnv sha256Fn.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ; exact hQ

theorem sha384Fn_wpRo (ro : RoState) : ∀ xs m Q X,
    bsslMdEnv "fn_sha384_tag" [i64] [i64] xs m Q X →
      Func.wpRo ro bsslMdEnv sha384Fn.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ; exact hQ

theorem bsslMdDispatchFn_wpRo (ro : RoState) : ∀ xs m Q X,
    bsslMdEnv "bssl_md_dispatch" [i64, i64] [i64] xs m Q X →
      Func.wpRo ro bsslMdEnv bsslMdDispatchFn.body xs m Q X := by
  rintro ⟨tag, x, ⟨⟩⟩ m Q X (⟨ht0, hQ⟩ | ⟨ht1, hQ⟩)
  · refine ⟨"fn_sha256_tag",
      by change ["fn_sha256_tag", "fn_sha384_tag"][(tag.setWidth 32).toNat]? = some "fn_sha256_tag"
         rw [ht0]; rfl,
      (fun r m' => r = (x + 0x256#64, ()) ∧ m' = m), (fun _ _ _ _ => False), ⟨rfl, rfl⟩, ?_,
      fun _ _ _ _ hf => hf.elim⟩
    rintro ⟨r, ⟨⟩⟩ m' ⟨heq, rfl⟩
    have hr : r = x + 0x256#64 := congrArg Prod.fst heq
    subst hr; exact hQ
  · refine ⟨"fn_sha384_tag",
      by change ["fn_sha256_tag", "fn_sha384_tag"][(tag.setWidth 32).toNat]? = some "fn_sha384_tag"
         rw [ht1]; rfl,
      (fun r m' => r = (x + 0x384#64, ()) ∧ m' = m), (fun _ _ _ _ => False), ⟨rfl, rfl⟩, ?_,
      fun _ _ _ _ hf => hf.elim⟩
    rintro ⟨r, ⟨⟩⟩ m' ⟨heq, rfl⟩
    have hr : r = x + 0x384#64 := congrArg Prod.fst heq
    subst hr; exact hQ

def leafExt : Rega.Ext := { callees := [], exits := [] }
def bsslMdExt : Rega.Ext :=
  { callees := [("fn_sha256_tag", [i64], [i64]), ("fn_sha384_tag", [i64], [i64])], exits := [] }

def sha256Hints : armIsaLarge.Hints := { dest := .insert .empty 1 (.gpr (.reg .X0)) }
def sha384Hints : armIsaLarge.Hints := { dest := .insert .empty 1 (.gpr (.reg .X0)) }
def bsslMdHints : armIsaLarge.Hints := { dest := .insert .empty 2 (.gpr (.reg .X9)) }

def sha256Raw : List Directive :=
  (Rega.lowerFlatFnTables armIsaLarge sha256Hints leafExt sha256Flat []).toOption.getD []
def sha384Raw : List Directive :=
  (Rega.lowerFlatFnTables armIsaLarge sha384Hints leafExt sha384Flat []).toOption.getD []
def bsslMdRaw : List Directive :=
  (Rega.lowerFlatFnTables armIsaLarge bsslMdHints bsslMdExt bsslMdDispatchFlat
    [bsslMdTbl]).toOption.getD []

def sha256Dirs : List Directive := pairDirs sha256Raw
def sha384Dirs : List Directive := pairDirs sha384Raw
def bsslMdDirs : List Directive := pairDirs bsslMdRaw
def bsslTblDirs : List Directive := armFrameLarge.emitTable bsslMdTbl

def bsslLargeProg : Kraken.AArch64.Program :=
  sha256Dirs ++ sha384Dirs ++ bsslMdDirs ++ bsslTblDirs

theorem lower_sha256_ok :
    Rega.lowerFn armIsaLarge sha256Hints leafExt sha256Fn [] = .ok sha256Raw := by
  rw [← Rega.lowerFlatFnTables_eq_lowerFn armIsaLarge sha256Hints leafExt sha256Flat []
    sha256Flat_wf]
  rfl

theorem lower_sha384_ok :
    Rega.lowerFn armIsaLarge sha384Hints leafExt sha384Fn [] = .ok sha384Raw := by
  rw [← Rega.lowerFlatFnTables_eq_lowerFn armIsaLarge sha384Hints leafExt sha384Flat []
    sha384Flat_wf]
  rfl

theorem lower_bsslMdDispatch_ok :
    Rega.lowerFn armIsaLarge bsslMdHints bsslMdExt bsslMdDispatchFn [bsslMdTbl] =
      .ok bsslMdRaw := by
  rw [← Rega.lowerFlatFnTables_eq_lowerFn armIsaLarge bsslMdHints bsslMdExt bsslMdDispatchFlat
    [bsslMdTbl] bsslMdDispatchFlat_wf]
  rfl

theorem bsslLargeProg_abiClean : abiClean bsslLargeProg = true := rfl
theorem bsslLargeProg_noLitAddrRo : noLitAddrProgRo bsslLargeProg = true := rfl

private theorem infix_of_sub_prefix {α : Type} {a b c : List α} {j k : Nat}
    (h1 : a.IsInfixAt b j) (h2 : b.IsInfixAt c k) (hj : j ≤ b.length := by decide) :
    a.IsInfixAt c (k + j) := by
  rcases h1 with ⟨r1, hr1⟩; rcases h2 with ⟨r2, hr2⟩
  refine ⟨r1 ++ r2, ?_⟩
  rw [← List.drop_drop, ← hr2, List.drop_append_of_le_length hj, ← hr1, List.append_assoc]

private theorem sha256Dirs_infix : sha256Dirs.IsInfixAt bsslLargeProg 0 :=
  ⟨sha384Dirs ++ bsslMdDirs ++ bsslTblDirs, by simp [bsslLargeProg, List.append_assoc]⟩

private theorem sha384Dirs_infix : sha384Dirs.IsInfixAt bsslLargeProg sha256Dirs.length :=
  ⟨bsslMdDirs ++ bsslTblDirs, by simp [bsslLargeProg, List.append_assoc]⟩

private theorem bsslMdDirs_infix :
    bsslMdDirs.IsInfixAt bsslLargeProg (sha256Dirs.length + sha384Dirs.length) :=
  ⟨bsslTblDirs, by
    dsimp only [bsslLargeProg]
    rw [List.append_assoc (sha256Dirs ++ sha384Dirs) bsslMdDirs bsslTblDirs,
      ← List.length_append, List.drop_left]⟩

private theorem bsslTblDirs_infix :
    bsslTblDirs.IsInfixAt bsslLargeProg
      (sha256Dirs.length + sha384Dirs.length + bsslMdDirs.length) :=
  ⟨[], by
    dsimp only [bsslLargeProg]
    rw [List.append_nil,
      show sha256Dirs.length + sha384Dirs.length + bsslMdDirs.length =
        (sha256Dirs ++ sha384Dirs ++ bsslMdDirs).length by simp [Nat.add_assoc],
      List.drop_left]⟩

def bsslLargeGlobals : List String := ["bssl_md_dispatch", "fn_sha256_tag", "fn_sha384_tag"]

/-- Build predicate: `img` is assembled from `bsslLargeProg` via `assembleArm64RoCodeImage`. -/
def bsslLargeRoBuilt (img : RoCodeImage) : Prop :=
  ∃ ablob, assembleArm64RoCodeImage bsslLargeGlobals bsslLargeProg [] = .ok (img, ablob)

/-- Runtime satisfiability guard: `assembleArm64RoCodeImage` succeeds and passes `nxValid`. -/
private def bsslLargeRoBuildOk : Bool :=
  match assembleArm64RoCodeImage bsslLargeGlobals bsslLargeProg [] with
  | .ok (img, _) => img.nxValid bsslLargeGlobals
  | .error _ => false

#guard bsslLargeRoBuildOk

private theorem fnSpecRo_mono {T : Target} {h : T.mach.Host} {ro : RoState} {sym : Sym}
    {as bs : List Ty} {s1 s2 : Spec as bs} {n nX : Nat}
    (hf : T.FnSpecRo h ro sym s1 n nX)
    (himp : ∀ xs m Q X, s2 xs m Q X → s1 xs m Q X) :
    T.FnSpecRo h ro sym s2 n nX :=
  fun xs m Q X hs => hf xs m Q X (himp xs m Q X hs)

private theorem bsslLargeProg_fnSpecsRo (h : armMach.Host) (ro : RoState)
    (hinf : bsslLargeProg.IsInfixAt h.prog 0)
    (hu : armTargetLarge.LabelsUnique h)
    (htables : armTargetLarge.TablesOk h [bsslMdTbl])
    (hro : armTargetLarge.RoAddrOk h ro) :
    armTargetLarge.FnSpecRo h ro "fn_sha256_tag" (Func.specRo ro bsslMdEnv sha256Fn.body) 0 0 ∧
    armTargetLarge.FnSpecRo h ro "fn_sha384_tag" (Func.specRo ro bsslMdEnv sha384Fn.body) 0 0 ∧
    armTargetLarge.FnSpecRo h ro "bssl_md_dispatch"
      (Func.specRo ro bsslMdEnv bsslMdDispatchFn.body) 16 0 := by
  have h256 : armTargetLarge.FnSpecRo h ro "fn_sha256_tag"
      (Func.specRo ro bsslMdEnv sha256Fn.body) 0 0 :=
    lowerFn_pair_large_tables_ro_correct h sha256Hints leafExt [] ro sha256Fn bsslMdEnv 0 0
      (fun _ => 0) sha256Fn_wf lower_sha256_ok (infix_of_sub_prefix sha256Dirs_infix hinf) hu
      (by decide) (by decide) (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (armTargetLarge.TablesOk_nil h) hro
  have h384 : armTargetLarge.FnSpecRo h ro "fn_sha384_tag"
      (Func.specRo ro bsslMdEnv sha384Fn.body) 0 0 :=
    lowerFn_pair_large_tables_ro_correct h sha384Hints leafExt [] ro sha384Fn bsslMdEnv 0 0
      (fun _ => 0) sha384Fn_wf lower_sha384_ok (infix_of_sub_prefix sha384Dirs_infix hinf) hu
      (by decide) (by decide) (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (armTargetLarge.TablesOk_nil h) hro
  have h256Env : armTargetLarge.FnSpecRo h ro "fn_sha256_tag"
      (bsslMdEnv "fn_sha256_tag" [i64] [i64]) 0 0 :=
    fnSpecRo_mono h256 (sha256Fn_wpRo ro)
  have h384Env : armTargetLarge.FnSpecRo h ro "fn_sha384_tag"
      (bsslMdEnv "fn_sha384_tag" [i64] [i64]) 0 0 :=
    fnSpecRo_mono h384 (sha384Fn_wpRo ro)
  have hdisp : armTargetLarge.FnSpecRo h ro "bssl_md_dispatch"
      (Func.specRo ro bsslMdEnv bsslMdDispatchFn.body) 16 0 :=
    lowerFn_pair_large_tables_ro_correct h bsslMdHints bsslMdExt [bsslMdTbl] ro bsslMdDispatchFn
      bsslMdEnv 16 0 (fun _ => 0) bsslMdDispatchFn_wf lower_bsslMdDispatch_ok
      (infix_of_sub_prefix bsslMdDirs_infix hinf) hu (by decide) (by decide)
      (fun g as bs hm => by
        rcases List.mem_cons.mp hm with h1 | hm2
        · cases h1; exact ⟨h256Env, by decide⟩
        · rcases List.mem_cons.mp hm2 with h2 | hm3
          · cases h2; exact ⟨h384Env, by decide⟩
          · nomatch hm3)
      (fun _ hm => nomatch hm) htables hro
  exact ⟨h256, h384, hdisp⟩

def bsslMd0Abi : NativeAbi := NativeAbi.ofArgs #[.imm 0, .imm 10]
def bsslMd1Abi : NativeAbi := NativeAbi.ofArgs #[.imm 1, .imm 10]

private theorem bsslLargeRo_slot_spec {img : RoCodeImage} (hbuilt : bsslLargeRoBuilt img)
    (tag : UInt64) (want : BitVec 64)
    (htag : (BitVec.ofNat 64 tag.toNat).setWidth 32 = 0#32 ∧ want = 10#64 + 0x256#64 ∨
            (BitVec.ofNat 64 tag.toNat).setWidth 32 = 1#32 ∧ want = 10#64 + 0x384#64) :
    let abi := NativeAbi.ofArgs #[.imm tag, .imm 10]
    img.Spec byteSemRo (nativeArenaDom abi) "bssl_md_dispatch" abi
      (fun _ obs => obs.rc = want) := by
  intro abi
  rcases hbuilt with ⟨ablob, hbuild⟩
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    assembleArm64RoCodeImage_spec bsslLargeGlobals bsslLargeProg [] img ablob hbuild
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? "bssl_md_dispatch" = some off ∧ off < img.codeSize :=
    hok.entry_ok "bssl_md_dispatch" (by simp [bsslLargeGlobals])
  have hconfEx := arm64_conformingCallRo_of_dom (abi := abi) (maxBytes := maxNativeArenaBytes)
    hcr hrt hsz63 hentEx (Nat.le_refl _)
  have hdo : isDataOnlyArmProg (arm64RoTailDirs ablob) = true :=
    (arm64RoHostOfBuild_loaded bsslLargeGlobals bsslLargeProg [] img ablob hbuild 0 (by decide)
      (by change 0 + img.text.size < 2 ^ 64; omega)).2.2.1
  have hscrWf : abi.scratchWellFormed = true := rfl
  refine spec_byteSemRo_of_fnSpecRo (bound := 16) (nX := 0) (code := bsslLargeProg)
    (tail := arm64RoTailDirs ablob)
    (hostOf := arm64RoHostOfBuild bsslLargeGlobals bsslLargeProg [] img ablob hbuild)
    harch hcr hrt hsz63 (by unfold maxNativeStack; decide) hscrWf
    bsslLargeProg_noLitAddrRo hdo hconfEx ?_
  intro baseAddr halign hfit
  obtain ⟨hprog, hlay, _, hcodeEnd, hload, hroOk⟩ :=
    arm64RoHostOfBuild_loaded bsslLargeGlobals bsslLargeProg [] img ablob hbuild baseAddr halign
      hfit
  have hinf : bsslLargeProg.IsInfixAt
      (arm64RoHostOfBuild bsslLargeGlobals bsslLargeProg [] img ablob hbuild baseAddr).prog 0 :=
    ⟨arm64RoTailDirs ablob, by rw [List.drop_zero]; exact hprog.symm⟩
  have htables : armTargetLarge.TablesOk
      (arm64RoHostOfBuild bsslLargeGlobals bsslLargeProg [] img ablob hbuild baseAddr)
      [bsslMdTbl] := by
    refine armTargetLarge_tablesOk_iff.mpr (arm64_tablesOk_of_v2Layout hload.labels_unique hlay ?_)
    intro tbl hmem; simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨_, infix_of_sub_prefix bsslTblDirs_infix hinf⟩
  have hdisp := (bsslLargeProg_fnSpecsRo _ (img.roStateAt baseAddr) hinf
    hload.labels_unique htables (armTargetLarge_roAddrOk_iff.mpr hroOk)).2.2
  refine ⟨hprog, hlay, hcodeEnd, hload,
    Func.specRo (img.roStateAt baseAddr) bsslMdEnv bsslMdDispatchFn.body,
    armTargetLarge_fnSpecRo_iff.mp hdisp, ?_⟩
  intro ins _ inBufs scrBufs _ _ m _ _
  refine bsslMdDispatchFn_wpRo (img.roStateAt baseAddr)
    (nativeArgs inBufs scrBufs abi.args.toList) m _ _ ?_
  rcases htag with ⟨ht0, rfl⟩ | ⟨ht1, rfl⟩
  · exact Or.inl ⟨by simpa [abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg] using ht0,
      #[], ArenaReadsOuts.empty, rfl⟩
  · exact Or.inr ⟨by simpa [abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg] using ht1,
      #[], ArenaReadsOuts.empty, rfl⟩

/-- Closed host-free `Arm64.Native.byteSemRo` (`base % 4096 = 0`) `Returns` witnesses for BOTH
slots of `bssl_md_dispatch` (`0 -> 0x260`, `1 -> 0x38e`) over large-model `ADRP + ADD :lo12:`. -/
theorem bsslLarge_both_slots_returns_byteSemRo {img : RoCodeImage} (hbuilt : bsslLargeRoBuilt img) :
    (∃ obs, img.Returns byteSemRo "bssl_md_dispatch" bsslMd0Abi #[] obs ∧
      obs.rc = 10#64 + 0x256#64) ∧
    (∃ obs, img.Returns byteSemRo "bssl_md_dispatch" bsslMd1Abi #[] obs ∧
      obs.rc = 10#64 + 0x384#64) :=
  ⟨RoCodeImage.total_of_spec
      (bsslLargeRo_slot_spec hbuilt 0 (10#64 + 0x256#64) (Or.inl ⟨rfl, rfl⟩)) (by decide),
   RoCodeImage.total_of_spec
      (bsslLargeRo_slot_spec hbuilt 1 (10#64 + 0x384#64) (Or.inr ⟨rfl, rfl⟩)) (by decide)⟩

/-! ## 3. Direct 4 KiB Page-Aligned `checkPageImage` on `ADRP + ADD :lo12:` (`P0-18`) -/

def bsslLargeImg : ImageLit := buildPageImageLit bsslLargeProg bsslLargeGlobals

theorem bsslLargeImg_checked :
    checkPageImage bsslLargeProg bsslLargeImg bsslLargeGlobals = true := rfl

theorem bsslLargeImg_core :
    checkPageImageCore bsslLargeProg bsslLargeImg bsslLargeGlobals = true :=
  checkPageImage_core bsslLargeImg_checked

/-- `P0-18` soundness regression: unaligned `checkImage` rejects `ADRP + ADD :lo12:` images. -/
theorem bsslLargeImg_rejected_by_unaligned_checkImage :
    checkImage bsslLargeProg bsslLargeImg bsslLargeGlobals = false := rfl

/-- `P0-18` soundness regression: `Arm64V2PageCodeLoaded` requires `base % 4096 = 0`, rejecting
unaligned load addresses such as `base = 0x1004`. -/
theorem bsslLargeImg_unaligned_0x1004_rejected :
    ¬ Arm64V2PageCodeLoaded bsslLargeImg.image 0x1004
        (pageImageHostOf bsslLargeImg_core 0x1004) := fun h =>
  absurd h.base_aligned_4096 (by decide)

theorem bsslLargeImg_loaded (base : Int64)
    (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + bsslLargeImg.image.text.size < 2 ^ 64) :
    Arm64V2PageCodeLoaded bsslLargeImg.image base (pageImageHostOf bsslLargeImg_core base) :=
  checkPageImage_loaded bsslLargeImg_checked base hbase4096 hfit

theorem bsslLargeImg_loaded_0x1000 :
    Arm64V2PageCodeLoaded bsslLargeImg.image 0x1000
      (pageImageHostOf bsslLargeImg_core 0x1000) :=
  bsslLargeImg_loaded 0x1000 (by decide) (by
    rw [checkPageImageCore_textSize bsslLargeImg_core]; decide)

theorem bsslLargeImg_hosts (base : Int64)
    (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + bsslLargeImg.image.text.size < 2 ^ 64) :
    bsslLargeProg.IsInfixAt (@_root_.Host.prog (pageImageHostOf bsslLargeImg_core base)) 0 ∧
      Arm64V2PageCodeLoaded bsslLargeImg.image base (pageImageHostOf bsslLargeImg_core base) :=
  checkPageImage_hosts bsslLargeImg_checked base hbase4096 hfit

theorem bsslLargeImg_tablesOk (base : Int64)
    (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + bsslLargeImg.image.text.size < 2 ^ 64) :
    armTargetLarge.TablesOk (pageImageHostOf bsslLargeImg_core base) [bsslMdTbl] := by
  obtain ⟨hinf, hload⟩ := bsslLargeImg_hosts base hbase4096 hfit
  refine armTargetLarge_tablesOk_iff.mpr (arm64_tablesOk_of_pageCodeImage hload fun tbl hmem => ?_)
  simp only [List.mem_singleton] at hmem; subst hmem
  exact ⟨_, infix_of_sub_prefix bsslTblDirs_infix hinf⟩

theorem bsslLargeImg_fnSpecs (base : Int64)
    (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + bsslLargeImg.image.text.size < 2 ^ 64) :
    let h := pageImageHostOf bsslLargeImg_core base
    armTargetLarge.FnSpec h "fn_sha256_tag" (Func.spec bsslMdEnv sha256Fn.body) 0 0 ∧
    armTargetLarge.FnSpec h "fn_sha384_tag" (Func.spec bsslMdEnv sha384Fn.body) 0 0 ∧
    armTargetLarge.FnSpec h "bssl_md_dispatch"
      (Func.spec bsslMdEnv bsslMdDispatchFn.body) 16 0 := by
  obtain ⟨hinf, hload⟩ := bsslLargeImg_hosts base hbase4096 hfit
  let h := pageImageHostOf bsslLargeImg_core base
  have hu : armTargetLarge.LabelsUnique h := fun i j l hi hj => hload.labels_unique i j l hi hj
  have h256 : armTargetLarge.FnSpec h "fn_sha256_tag" (Func.spec bsslMdEnv sha256Fn.body) 0 0 :=
    lowerFn_pair_large_tables_correct h sha256Hints leafExt [] sha256Fn bsslMdEnv 0 0 (fun _ => 0)
      sha256Fn_wf lower_sha256_ok (infix_of_sub_prefix sha256Dirs_infix hinf) hu (by decide)
      (by decide) (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (armTargetLarge.TablesOk_nil h)
  have h384 : armTargetLarge.FnSpec h "fn_sha384_tag" (Func.spec bsslMdEnv sha384Fn.body) 0 0 :=
    lowerFn_pair_large_tables_correct h sha384Hints leafExt [] sha384Fn bsslMdEnv 0 0 (fun _ => 0)
      sha384Fn_wf lower_sha384_ok (infix_of_sub_prefix sha384Dirs_infix hinf) hu (by decide)
      (by decide) (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (armTargetLarge.TablesOk_nil h)
  have h256Env : armTargetLarge.FnSpec h "fn_sha256_tag"
      (bsslMdEnv "fn_sha256_tag" [i64] [i64]) 0 0 :=
    Target.FnSpec.of_spec armTargetLarge h256 fun xs m Q X hQ => by rcases xs with ⟨x, ⟨⟩⟩; exact hQ
  have h384Env : armTargetLarge.FnSpec h "fn_sha384_tag"
      (bsslMdEnv "fn_sha384_tag" [i64] [i64]) 0 0 :=
    Target.FnSpec.of_spec armTargetLarge h384 fun xs m Q X hQ => by rcases xs with ⟨x, ⟨⟩⟩; exact hQ
  have hdisp : armTargetLarge.FnSpec h "bssl_md_dispatch"
      (Func.spec bsslMdEnv bsslMdDispatchFn.body) 16 0 :=
    lowerFn_pair_large_tables_correct h bsslMdHints bsslMdExt [bsslMdTbl] bsslMdDispatchFn bsslMdEnv
      16 0 (fun _ => 0) bsslMdDispatchFn_wf lower_bsslMdDispatch_ok
      (infix_of_sub_prefix bsslMdDirs_infix hinf) hu (by decide) (by decide)
      (fun g as bs hm => by
        rcases List.mem_cons.mp hm with h1 | hm2
        · cases h1; exact ⟨h256Env, by decide⟩
        · rcases List.mem_cons.mp hm2 with h2 | hm3
          · cases h2; exact ⟨h384Env, by decide⟩
          · nomatch hm3)
      (fun _ hm => nomatch hm) (bsslLargeImg_tablesOk base hbase4096 hfit)
  exact ⟨h256, h384, hdisp⟩

/-! ## 4. `> 1.1 MiB` `.text` Scale Test (`ADR` Fails vs `ADRP + ADD :lo12:` Succeeds + ELF) -/

private meta def hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1

#eval show Lean.MetaM Unit from do
  -- 290,000 NOPs = 1,160,000 bytes (> 1.1 MiB > 2^20 = 1,048,576 byte ADR range).
  let nopSled : List Directive := List.replicate 290000 (.instr ⟨.W64, .NOP⟩)
  let mkScaleProg (callSeq : List Directive) : List Directive :=
    [ .label "big_dispatch" ] ++
    (armFrame.prologue 0).1 ++
    callSeq ++
    (armFrame.epilogue 0).1 ++
    armFrame.ret ++
    nopSled ++
    [ .label "fn_a", .instr armRetI, .label "fn_b", .instr armRetI ] ++
    armFrame.emitTable ⟨"big_md_tbl", ["fn_a", "fn_b"]⟩
  let smallProg := mkScaleProg (armCallTable "big_md_tbl" (.reg .X9))
  let largeProg := mkScaleProg (armCallTableLarge "big_md_tbl" (.reg .X9))
  match assembleArm64 smallProg {} with
  | .ok _ => throwError "expected small-model ADR to FAIL past ±1 MiB range!"
  | .error _ => pure ()
  match assembleArm64Ro smallProg [] {} with
  | .ok _ => throwError "expected small-model ADR to FAIL in assembleArm64Ro past ±1 MiB range!"
  | .error _ => pure ()
  let roBlob ← match assembleArm64Ro largeProg [] {} with
    | .ok b => pure b
    | .error e => throwError "expected large-model ADRP+ADD to succeed past 1.1 MiB: {e}"
  if roBlob.codeEnd ≤ 1150000 then
    throwError "expected > 1.1 MiB codeEnd, got {roBlob.codeEnd}"
  let lm ← match lowerDirectives ["big_dispatch", "fn_a", "fn_b"] largeProg false true with
    | .ok m => pure m
    | .error e => throwError "ElfLower failed on >1.1 MiB large-model callTable: {e}"
  let elfBytes ← match emitElf64 lm (some ["big_dispatch"]) with
    | .ok bs => pure bs
    | .error e => throwError "emitElf64 failed on >1.1 MiB large-model callTable: {e}"
  IO.FS.withTempDir fun dir => do
    let objPath := dir / "bssl_large_calltable_arm64.o"
    IO.FS.writeBinFile objPath elfBytes
    let relOut ← IO.Process.output { cmd := "readelf", args := #["-rW", objPath.toString] }
    if relOut.exitCode != 0 ||
       !hasSubstr relOut.stdout "R_AARCH64_ADR_PREL_PG_HI21" ||
       !hasSubstr relOut.stdout "R_AARCH64_ADD_ABS_LO12_NC" ||
       !hasSubstr relOut.stdout "big_md_tbl" then
      throwError "expected ADRP/LO12 ELF relocs targeting big_md_tbl:\n{relOut.stdout}"

/-! ## 5. `IC-4e` SFI Bounds-Clamped Hardening (`armCallTableLargeSfi` + `byteSemRo`) -/

theorem armCallTableLargeSfi_config :
    (armCallTableLargeSfi "bssl_md_tbl" 2 (.reg .X9)).length = 6 ∧
    abiClean (armCallTableLargeSfi "bssl_md_tbl" 2 (.reg .X9)) = true ∧
    noLitAddrProgRo (armCallTableLargeSfi "bssl_md_tbl" 2 (.reg .X9)) = true :=
  ⟨rfl, rfl, rfl⟩

def bsslSfiDispatchDirs : List Directive :=
  [ .label "bssl_sfi_dispatch" ] ++
  (armFrameLarge.prologue 0).1 ++
  [ ins (.ORR_s (zr .X9 .W32) (xzr .W32) (sh .X0)),
    armMovToX .X0 (.reg .X1) ] ++
  armCallTableLargeSfi "bssl_md_tbl" 2 (.reg .X9) ++
  (armFrameLarge.epilogue 0).1 ++
  armFrameLarge.ret

def bsslSfiProg : Kraken.AArch64.Program :=
  sha256Dirs ++ sha384Dirs ++ bsslSfiDispatchDirs ++ bsslTblDirs

theorem bsslSfiProg_abiClean : abiClean bsslSfiProg = true := rfl
theorem bsslSfiProg_noLitAddrRo : noLitAddrProgRo bsslSfiProg = true := rfl

def bsslSfiGlobals : List String := ["bssl_sfi_dispatch", "fn_sha256_tag", "fn_sha384_tag"]

def bsslSfiImg : ImageLit := buildPageImageLit bsslSfiProg bsslSfiGlobals

theorem bsslSfiImg_checked :
    checkPageImage bsslSfiProg bsslSfiImg bsslSfiGlobals = true := rfl

theorem bsslSfiImg_core :
    checkPageImageCore bsslSfiProg bsslSfiImg bsslSfiGlobals = true :=
  checkPageImage_core bsslSfiImg_checked

theorem bsslSfiImg_rejected_by_unaligned_checkImage :
    checkImage bsslSfiProg bsslSfiImg bsslSfiGlobals = false := rfl

theorem bsslSfiImg_loaded (base : Int64)
    (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + bsslSfiImg.image.text.size < 2 ^ 64) :
    Arm64V2PageCodeLoaded bsslSfiImg.image base (pageImageHostOf bsslSfiImg_core base) :=
  checkPageImage_loaded bsslSfiImg_checked base hbase4096 hfit

/-- Build predicate: `img` is assembled from `bsslSfiProg` via `assembleArm64RoCodeImage`. -/
def bsslSfiRoBuilt (img : RoCodeImage) : Prop :=
  ∃ ablob, assembleArm64RoCodeImage bsslSfiGlobals bsslSfiProg [] = .ok (img, ablob)

private def bsslSfiRoBuildOk : Bool :=
  match assembleArm64RoCodeImage bsslSfiGlobals bsslSfiProg [] with
  | .ok (img, _) => img.nxValid bsslSfiGlobals
  | .error _ => false

#guard bsslSfiRoBuildOk

private theorem sfi_sha256_infix : sha256Dirs.IsInfixAt bsslSfiProg 0 :=
  ⟨sha384Dirs ++ bsslSfiDispatchDirs ++ bsslTblDirs, by simp [bsslSfiProg, List.append_assoc]⟩

private theorem sfi_sha384_infix : sha384Dirs.IsInfixAt bsslSfiProg sha256Dirs.length :=
  ⟨bsslSfiDispatchDirs ++ bsslTblDirs, by simp [bsslSfiProg, List.append_assoc]⟩

private theorem sfi_disp_infix :
    bsslSfiDispatchDirs.IsInfixAt bsslSfiProg (sha256Dirs.length + sha384Dirs.length) :=
  ⟨bsslTblDirs, by
    dsimp only [bsslSfiProg]
    rw [List.append_assoc (sha256Dirs ++ sha384Dirs) bsslSfiDispatchDirs bsslTblDirs,
      ← List.length_append, List.drop_left]⟩

private theorem sfi_tbl_infix :
    bsslTblDirs.IsInfixAt bsslSfiProg
      (sha256Dirs.length + sha384Dirs.length + bsslSfiDispatchDirs.length) :=
  ⟨[], by
    dsimp only [bsslSfiProg]
    rw [List.append_nil,
      show sha256Dirs.length + sha384Dirs.length + bsslSfiDispatchDirs.length =
        (sha256Dirs ++ sha384Dirs ++ bsslSfiDispatchDirs).length by simp [Nat.add_assoc],
      List.drop_left]⟩

/-- Machine-level SFI clamped specification: for ANY 64-bit `tag` (including corrupted out-of-bounds
indices like `999`), returns `x + 0x384` if `tag.setWidth 32 = 1` and safely clamps to slot `0`
(`x + 0x256`) otherwise! -/
def bsslSfiSpec : Spec [i64, i64] [i64] :=
  fun (tag, x, ()) m Q _ =>
    Q (x + (if (tag.setWidth 32).toNat = 1 then 0x384#64 else 0x256#64), ()) m

private theorem bsslSfiDispatch_fnSpecRo (h : armMach.Host) (ro : RoState)
    (hinf : bsslSfiProg.IsInfixAt h.prog 0)
    (hu : armTargetLarge.LabelsUnique h)
    (htables : armTarget.TablesOk h [bsslMdTbl])
    (hro : armTargetLarge.RoAddrOk h ro) :
    armTarget.FnSpecRo h ro "bssl_sfi_dispatch" bsslSfiSpec 16 0 := by
  letI := h
  have h256 : armTarget.FnSpecRo h ro "fn_sha256_tag"
      (bsslMdEnv "fn_sha256_tag" [i64] [i64]) 0 0 :=
    armTargetLarge_fnSpecRo_iff.mp <|
      fnSpecRo_mono
        (lowerFn_pair_large_tables_ro_correct h sha256Hints leafExt [] ro sha256Fn bsslMdEnv 0 0
          (fun _ => 0) sha256Fn_wf lower_sha256_ok (infix_of_sub_prefix sfi_sha256_infix hinf) hu
          (by decide) (by decide) (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
          (armTargetLarge.TablesOk_nil h) hro)
        (sha256Fn_wpRo ro)
  have h384 : armTarget.FnSpecRo h ro "fn_sha384_tag"
      (bsslMdEnv "fn_sha384_tag" [i64] [i64]) 0 0 :=
    armTargetLarge_fnSpecRo_iff.mp <|
      fnSpecRo_mono
        (lowerFn_pair_large_tables_ro_correct h sha384Hints leafExt [] ro sha384Fn bsslMdEnv 0 0
          (fun _ => 0) sha384Fn_wf lower_sha384_ok (infix_of_sub_prefix sfi_sha384_infix hinf) hu
          (by decide) (by decide) (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
          (armTargetLarge.TablesOk_nil h) hro)
        (sha384Fn_wpRo ro)
  let k0 := sha256Dirs.length + sha384Dirs.length
  have hdInf : bsslSfiDispatchDirs.IsInfixAt Host.prog k0 := by
    simpa [k0] using infix_of_sub_prefix sfi_disp_infix hinf
  have hdGet : ∀ (i : Nat) (hi : i < bsslSfiDispatchDirs.length),
      Host.prog[k0 + i]? = some (bsslSfiDispatchDirs[i]'hi) :=
    fun i hi => List.isInfixAt_iff_getElem?.mp hdInf i hi
  have hlab : Host.prog[k0]? = some (.label "bssl_sfi_dispatch") := by
    simpa [bsslSfiDispatchDirs] using hdGet 0 (by decide)
  have hpro : (armFrame.prologue 0).1.IsInfixAt Host.prog (k0 + 1) :=
    List.isInfixAt_singleton.mpr (hdGet 1 (by decide))
  have horr : Host.prog[k0 + 2]? = some (ins (.ORR_s (zr .X9 .W32) (xzr .W32) (sh .X0))) :=
    hdGet 2 (by decide)
  have hmov : Host.prog[k0 + 3]? = some (armMovToX .X0 (.reg .X1)) :=
    hdGet 3 (by decide)
  have hsfi : (armCallTableLargeSfi "bssl_md_tbl" 2 (.reg .X9)).IsInfixAt Host.prog (k0 + 4) := by
    have hsplit : bsslSfiDispatchDirs =
        ([.label "bssl_sfi_dispatch"] ++ (armFrameLarge.prologue 0).1 ++
          [ins (.ORR_s (zr .X9 .W32) (xzr .W32) (sh .X0)), armMovToX .X0 (.reg .X1)]) ++
        (armCallTableLargeSfi "bssl_md_tbl" 2 (.reg .X9) ++
          ((armFrameLarge.epilogue 0).1 ++ armFrameLarge.ret)) := rfl
    obtain ⟨_, hr1⟩ := (hsplit ▸ hdInf).append
    obtain ⟨hs, _⟩ := hr1.append
    exact hs
  have hepi : (armFrame.epilogue 0).1.IsInfixAt Host.prog (k0 + 10) :=
    List.isInfixAt_singleton.mpr (hdGet 10 (by decide))
  have hret : armFrame.ret.IsInfixAt Host.prog (k0 + 11) :=
    List.isInfixAt_singleton.mpr (hdGet 11 (by decide))
  rintro ⟨tag, x, ⟨⟩⟩ m Q X hQ s ra R hargs hra hspE hmem
  rcases hargs with ⟨locs, hlocEq, hrel⟩
  have hlocs : locs = (.gpr (.reg .X0), .gpr (.reg .X1), ()) := by
    have hEq : some (.gpr (.reg .X0), .gpr (.reg .X1), ()) = some locs := hlocEq
    exact (Option.some.inj hEq).symm
  subst hlocs
  cases hrel with
  | cons hx0 hrel1 =>
    cases hrel1 with
    | cons hx1 _ =>
      have htag0 : get s (.reg .X0) = tag := by
        simpa [AbiGprHolds, Machine.AbiHolds, armMach] using hx0.2
      have hx1_eq : get s (.reg .X1) = x := by
        simpa [AbiGprHolds, Machine.AbiHolds, armMach] using hx1.2
      have hlblEq : armMach.labelAddr h "bssl_sfi_dispatch" = armMach.addrOf h k0 :=
        Host.label!_eq_addrOf_of_unique (fun i j l hi hj => hu i j l hi hj) hlab
      change Eventually (step1 Host.exe) _ ⟨s, armMach.labelAddr h "bssl_sfi_dispatch"⟩
      rw [hlblEq]
      refine armTarget.frameSpec.spec.label_spec hlab ?_
      have hmemPro : s.dmem =⋆ armFramePreds.RetAddr (get s .SP) ra ⋆
          region (get s .SP - BitVec.ofNat 64 (armFrame.frameSize 0)) (armFrame.frameSize 0) ⋆
          (Eq m ⋆ (Eq ro.mem ⋆ R)) := by
        dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds, armFrame,
          armFrameSize] at hmem ⊢
        exact sep_cast hmem (by ac_rfl)
      refine armTarget.frameSpec.spec.prologue_spec (ns := 0) hra hspE (by decide) hmemPro hpro
        fun s1 ⟨hsp1, hmem1⟩ hfr1 => ?_
      have hx0_1 : (s1.regs.getXReg .X0).toBitVec = tag := by
        have hkeep : get s1 (.reg .X0) = get s (.reg .X0) :=
          hfr1.1 (.reg .X0) (by simp [armTarget, armScratch])
        rw [← get_reg, hkeep, htag0]
      have hx1_1 : get s1 (.reg .X1) = x := by
        have hkeep : get s1 (.reg .X1) = get s (.reg .X1) :=
          hfr1.1 (.reg .X1) (by simp [armTarget, armScratch])
        exact hkeep.trans hx1_eq
      refine Host.eventually_of_interp_cps horr ?_
      simp only [t_step_simp, sh, Int64.toInt_zero, RegWidth.bits, Int.toNat_zero,
        BitVec.shiftLeft_zero, hx0_1, BitVec.zero_or]
      let idx32 : BitVec 32 := tag.setWidth 32
      let s2 := wr s1 .X9 (idx32.setWidth 64)
      refine Host.eventually_of_interp_cps hmov ?_
      simp only [t_step_simp, imm0, Reg64s.getRegOrSp_reg64, Reg64s.setRegOrSp_reg64, RegWidth.bits,
        Int64.toInt_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hx1_2 : (s2.regs.getXReg .X1).toBitVec = x := by
        rw [← get_reg, get_wr_of_ne s1 .X9 _ (.reg .X1) (by decide), hx1_1]
      rw [hx1_2]
      let s3 := wr s2 .X0 x
      have hsp3 : get s3 .SP = get s .SP - 16#64 := by
        have h1 : get s3 .SP = get s2 .SP := get_wr_of_ne s2 .X0 _ .SP (by decide)
        have h2 : get s2 .SP = get s1 .SP := get_wr_of_ne s1 .X9 _ .SP (by decide)
        rw [h1, h2]; exact hsp1
      have hidx3 : AbiGprHolds (get s3 (.reg .X9)) i32 idx32 :=
        ⟨by decide, by
          rw [get_wr_of_ne s2 .X0 _ (.reg .X9) (by decide), get_wr_same]⟩
      have hmem3 : s3.dmem =⋆ region (get s3 .SP - 0#64) 0 ⋆
          (armFramePreds.Saved (get s .SP) ra 0 ⋆ (Eq m ⋆ (Eq ro.mem ⋆ R))) := by
        have h1 : (armFramePreds.Saved (get s .SP) ra 0 ⋆
            region (get s .SP - BitVec.ofNat 64 (armFrame.frameSize 0)) 0 ⋆
            (Eq m ⋆ (Eq ro.mem ⋆ R))) s1.dmem := hmem1
        rw [region_zero, sep_emp] at h1
        simpa only [s3, s2, dmem_wr, region_zero, emp_sep] using h1
      have finishCall : ∀ (tgt : Sym) (slot : Nat) (hget : bsslMdTbl.targets[slot]? = some tgt)
          (hspecT : armTarget.FnSpecRo h ro tgt
            (show Spec [i64] [i64] from fun (a, ()) m' Q' _ =>
              Q' (a + (if idx32.toNat = 1 then 0x384#64 else 0x256#64), ()) m')
            0 0),
          ∀ s4 : MachineData, get s4 .SP = get s3 .SP - 0#64 →
            armMach.Frame armCondReads s3 s4 (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
            get s4 (.reg .X30) =
              (Host.addrOf
                (k0 + 4 + (armCallTableLargeSfi "bssl_md_tbl" 2 (.reg .X9)).length)).toBitVec →
            (s4.dmem =⋆ region (get s4 .SP) 0 ⋆
              (armFramePreds.Saved (get s .SP) ra 0 ⋆ (Eq m ⋆ (Eq ro.mem ⋆ R)))) →
            Eventually (step1 Host.exe)
              (fun st : Kraken.MachineState MachineData => st.pc = ra ∧
                ∃ (rets : Tup Val [i64]) (m' : Mem 64),
                  Q rets m' ∧ armTarget.RetsIn rets st.data ∧ armTarget.Restored s st.data ∧
                  (st.data.dmem =⋆ Eq m' ⋆ armTarget.Exit (get s .SP) 16 ⋆ (Eq ro.mem ⋆ R)))
              ⟨s4, Int64.ofBitVec ((hostLabel h "bssl_md_tbl").toBitVec +
                BitVec.ofNat 64 (4 * slot))⟩ := by
        intro tgt slot hget hspecT s4 hsp4 hfr4 hra4 hmem4
        refine eventually_trans _ _ _ _ (htables bsslMdTbl List.mem_cons_self slot tgt hget s4) ?_
        rintro ⟨s5, pc5⟩ ⟨hpc5, hfr5, hdm5⟩
        dsimp only [armMach] at hpc5 hdm5
        rw [hpc5]
        have hsp5 : get s5 .SP = get s .SP - 16#64 := by
          have hkeep : get s5 .SP = get s4 .SP := hfr5.1 .SP (by simp [armScratch])
          rw [hkeep, hsp4, BitVec.sub_zero, hsp3]
        have hx0_5 : get s5 (.reg .X0) = x := by
          have hk5 : get s5 (.reg .X0) = get s4 (.reg .X0) :=
            hfr5.1 (.reg .X0) (by simp [armScratch])
          have hk4 : get s4 (.reg .X0) = get s3 (.reg .X0) :=
            hfr4.1 (.reg .X0) (by simp [armScratch])
          rw [hk5, hk4, get_wr_same]
        have hra5 : get s5 (.reg .X30) = (Host.addrOf (k0 + 10)).toBitVec := by
          have hk5 : get s5 (.reg .X30) = get s4 (.reg .X30) :=
            hfr5.1 (.reg .X30) (by simp [armScratch])
          rw [hk5, hra4]; rfl
        have hargs5 : armTarget.ArgsIn (as := [i64]) (x, PUnit.unit) s5 := by
          refine ⟨(AbiReg.gpr (XRegOrSp.reg .X0), PUnit.unit), rfl,
            TRel.cons ⟨by decide, ?_⟩ TRel.nil⟩
          simpa [armMach] using hx0_5
        have hmem5 : s5.dmem =⋆ Eq m ⋆ armTarget.Entry (get s5 .SP) (Host.addrOf (k0 + 10)) 0 ⋆
            (Eq ro.mem ⋆ (armFramePreds.Saved (get s .SP) ra 0 ⋆ R)) := by
          rw [hdm5]
          dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds] at hmem4 ⊢
          simp only [region_zero, emp_sep] at hmem4 ⊢
          exact sep_cast hmem4 (by ac_rfl)
        have hcal := hspecT (x, ()) m
          (fun rets m' =>
            rets = (x + (if idx32.toNat = 1 then 0x384#64 else 0x256#64), ()) ∧ m' = m)
          (fun _ _ _ _ => False) ⟨rfl, rfl⟩ s5 (Host.addrOf (k0 + 10))
          (armFramePreds.Saved (get s .SP) ra 0 ⋆ R) hargs5 hra5
          (by change (get s5 .SP).toNat % 16 = 0
              rw [hsp5]; exact armSpFrame_aligned (get s .SP) 0 hspE) hmem5
        refine eventually_trans _ _ _ _ hcal ?_
        rintro ⟨s6, pc6⟩ (⟨hpc6, rets, m', ⟨hretsEq, hmEq⟩, hrets6, hrest6, hmem6⟩ |
            ⟨_, _, _, _, hf, _⟩)
        · subst hretsEq; rw [hmEq] at hmem6
          dsimp only [armMach] at hpc6 hrets6 hrest6 hmem6
          rw [hpc6]
          have hsp6 : get s6 .SP = get s .SP - 16#64 := by
            have h' : get s6 .SP = get s5 .SP + 0#64 := hrest6.2
            rw [h', BitVec.add_zero, hsp5]
          have hmemEpi : s6.dmem =⋆
              armFramePreds.Saved (get s6 .SP + BitVec.ofNat 64 (armFrame.frameSize 0)) ra 0 ⋆
              (Eq m ⋆ (Eq ro.mem ⋆ R)) := by
            rw [hsp6, show armFrame.frameSize 0 = 16 from rfl, BitVec.sub_add_cancel]
            have h6 : (Eq m ⋆ region (get s5 .SP - 0#64) 0 ⋆
                (Eq ro.mem ⋆ (armFramePreds.Saved (get s .SP) ra 0 ⋆ R))) s6.dmem := hmem6
            rw [region_zero, sep_emp] at h6
            exact sep_cast h6 (by ac_rfl)
          refine armTarget.frameSpec.spec.epilogue_spec (ns := 0)
            (by change (get s6 .SP).toNat % 16 = 0
                rw [hsp6]; exact armSpFrame_aligned (get s .SP) 0 hspE) (by decide) hmemEpi hepi
            fun s7 ⟨hsp7, hra7, hmem7⟩ hfr7 => ?_
          have hsp7Eq : get s7 .SP = get s6 .SP + BitVec.ofNat 64 (armFrame.frameSize 0) := hsp7
          have hsp7' : get s7 .SP = get s .SP := by
            rw [hsp7Eq, hsp6, show armFrame.frameSize 0 = 16 from rfl, BitVec.sub_add_cancel]
          refine armTarget.frameSpec.spec.ret_spec hret hra7 (by
            change (armFramePreds.RetAddr (get s7 .SP) ra ⋆
              (region (get s6 .SP + BitVec.ofNat 64 (8 * 0)) (armFrame.frameSize 0 - 8 * 0) ⋆
                (Eq m ⋆ (Eq ro.mem ⋆ R)))) s7.dmem
            rw [hsp7Eq]; exact sep_cast hmem7 (by ac_rfl)) fun s8 hkg8 _ hsp8 hdm8 => ?_
          refine Eventually.done _ ⟨rfl, _, m, hQ, ?_, ?_, ?_⟩
          · rcases hrets6 with ⟨rlocs, hrl, hrrel⟩
            have hrl' : rlocs = (.gpr (.reg .X0), ()) := by
              have hEq : some (.gpr (.reg .X0), ()) = some rlocs := hrl
              exact (Option.some.inj hEq).symm
            subst hrl'
            cases hrrel with
            | cons hx0_6 _ =>
              refine ⟨(AbiReg.gpr (XRegOrSp.reg .X0), PUnit.unit), rfl, TRel.cons ?_ TRel.nil⟩
              have hk8 : get s8 (.reg .X0) = get s7 (.reg .X0) :=
                hkg8 (.reg .X0) (by simp [armTarget, armScratch])
              have hk7 : get s7 (.reg .X0) = get s6 (.reg .X0) :=
                hfr7.1 (.reg .X0) (by simp [armTarget, armScratch])
              simpa only [Machine.AbiHolds, armMach, hk8, hk7] using hx0_6
          · refine ⟨fun r hr => ?_, by
              change get s8 .SP = get s .SP + 0#64
              have h8 : get s8 .SP = get s7 .SP + 0#64 := hsp8
              rw [h8, hsp7']⟩
            have hrNot : r ∉ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) := fun hm => by
              simp only [armScratch, List.mem_cons, List.mem_append, List.not_mem_nil,
                or_false] at hr hm
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp at hm
            have hrSpScr : r ∉ (armFrame.sp :: armFrame.scratch) := fun hm =>
              hrNot (by
                simp only [List.mem_cons, List.mem_append] at hm ⊢
                exact hm.elim (fun h' => Or.inl (Or.inl h')) Or.inr)
            have hrScr : r ∉ armFrame.scratch := fun hm =>
              hrNot (List.mem_append_right _ hm)
            have hrNot9 : r ≠ .reg .X9 := fun e => by subst e; simp at hr
            have hrNot0 : r ≠ .reg .X0 := fun e => by subst e; simp at hr
            have hk8 : get s8 r = get s7 r := hkg8 r hrSpScr
            have hk7 : get s7 r = get s6 r := hfr7.1 r hrNot
            have hk6 : get s6 r = get s5 r := hrest6.1 r hr
            have hk5 : get s5 r = get s4 r := hfr5.1 r hrScr
            have hk4 : get s4 r = get s3 r := hfr4.1 r hrNot
            have hk1 : get s1 r = get s r := hfr1.1 r hrNot
            change get s8 r = get s r
            rw [hk8, hk7, hk6, hk5, hk4, get_wr_of_ne s2 .X0 _ r hrNot0,
              get_wr_of_ne s1 .X9 _ r hrNot9, hk1]
          · have hdm8' : s8.dmem = s7.dmem := hdm8
            rw [hdm8']
            have h7 : (region (get s6 .SP + 16#64) 0 ⋆
                region (get s6 .SP + 0#64) 16 ⋆ (Eq m ⋆ (Eq ro.mem ⋆ R))) s7.dmem := hmem7
            rw [region_zero, emp_sep, BitVec.add_zero, hsp6] at h7
            change (Eq m ⋆ region (get s .SP - 16#64) 16 ⋆ (Eq ro.mem ⋆ R)) s7.dmem
            exact sep_cast h7 (by ac_rfl)
        · exact False.elim hf
      by_cases hlt : idx32.toNat < 2
      · refine armCallTableLargeSfi_inBounds_spec ⟨by decide, by simp [armScratch]⟩ (by decide) hlt
          hsfi hidx3 hmem3 fun s4 hsp4 hfr4 hra4 hmem4 => ?_
        have hcases : idx32.toNat = 0 ∨ idx32.toNat = 1 := by omega
        rcases hcases with h0 | h1
        · rw [h0]
          exact eventually_trans _ _ _ _
            (finishCall "fn_sha256_tag" 0 rfl
              (fnSpecRo_mono h256 (fun ⟨a, ⟨⟩⟩ m' Q' _ hq => by simpa [bsslMdEnv, h0] using hq))
              s4 hsp4 hfr4 hra4 hmem4)
            (fun _ hres => Eventually.done _ (Or.inl hres))
        · rw [h1]
          exact eventually_trans _ _ _ _
            (finishCall "fn_sha384_tag" 1 rfl
              (fnSpecRo_mono h384 (fun ⟨a, ⟨⟩⟩ m' Q' _ hq => by simpa [bsslMdEnv, h1] using hq))
              s4 hsp4 hfr4 hra4 hmem4)
            (fun _ hres => Eventually.done _ (Or.inl hres))
      · have hoob : 2 ≤ idx32.toNat := by omega
        refine armCallTableLargeSfi_oob_clamped_spec ⟨by decide, by simp [armScratch]⟩ (by decide)
          (by decide) hoob hsfi hidx3 hmem3 fun s4 hsp4 hfr4 hra4 hmem4 => ?_
        have hne1 : idx32.toNat ≠ 1 := by omega
        exact eventually_trans _ _ _ _
          (finishCall "fn_sha256_tag" 0 rfl
            (fnSpecRo_mono h256 (fun ⟨a, ⟨⟩⟩ m' Q' _ hq => by simpa [bsslMdEnv, hne1] using hq))
            s4 hsp4 hfr4 hra4 hmem4)
          (fun _ hres => Eventually.done _ (Or.inl hres))

def bsslSfi0Abi : NativeAbi := NativeAbi.ofArgs #[.imm 0, .imm 10]
def bsslSfi1Abi : NativeAbi := NativeAbi.ofArgs #[.imm 1, .imm 10]
def bsslSfiOobAbi : NativeAbi := NativeAbi.ofArgs #[.imm 999, .imm 10]

private theorem bsslSfiRo_spec {img : RoCodeImage} (hbuilt : bsslSfiRoBuilt img) (tag : UInt64) :
    let abi := NativeAbi.ofArgs #[.imm tag, .imm 10]
    let want : BitVec 64 :=
      10#64 + (if ((BitVec.ofNat 64 tag.toNat).setWidth 32).toNat = 1 then 0x384#64 else 0x256#64)
    img.Spec byteSemRo (nativeArenaDom abi) "bssl_sfi_dispatch" abi
      (fun _ obs => obs.rc = want) := by
  intro abi want
  rcases hbuilt with ⟨ablob, hbuild⟩
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    assembleArm64RoCodeImage_spec bsslSfiGlobals bsslSfiProg [] img ablob hbuild
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? "bssl_sfi_dispatch" = some off ∧ off < img.codeSize :=
    hok.entry_ok "bssl_sfi_dispatch" (by simp [bsslSfiGlobals])
  have hconfEx := arm64_conformingCallRo_of_dom (abi := abi) (maxBytes := maxNativeArenaBytes)
    hcr hrt hsz63 hentEx (Nat.le_refl _)
  have hdo : isDataOnlyArmProg (arm64RoTailDirs ablob) = true :=
    (arm64RoHostOfBuild_loaded bsslSfiGlobals bsslSfiProg [] img ablob hbuild 0 (by decide)
      (by change 0 + img.text.size < 2 ^ 64; omega)).2.2.1
  have hscrWf : abi.scratchWellFormed = true := rfl
  refine spec_byteSemRo_of_fnSpecRo (bound := 16) (nX := 0) (code := bsslSfiProg)
    (tail := arm64RoTailDirs ablob)
    (hostOf := arm64RoHostOfBuild bsslSfiGlobals bsslSfiProg [] img ablob hbuild)
    harch hcr hrt hsz63 (by unfold maxNativeStack; decide) hscrWf
    bsslSfiProg_noLitAddrRo hdo hconfEx ?_
  intro baseAddr halign hfit
  obtain ⟨hprog, hlay, _, hcodeEnd, hload, hroOk⟩ :=
    arm64RoHostOfBuild_loaded bsslSfiGlobals bsslSfiProg [] img ablob hbuild baseAddr halign hfit
  have hinf : bsslSfiProg.IsInfixAt
      (arm64RoHostOfBuild bsslSfiGlobals bsslSfiProg [] img ablob hbuild baseAddr).prog 0 :=
    ⟨arm64RoTailDirs ablob, by rw [List.drop_zero]; exact hprog.symm⟩
  have htables : armTarget.TablesOk
      (arm64RoHostOfBuild bsslSfiGlobals bsslSfiProg [] img ablob hbuild baseAddr) [bsslMdTbl] := by
    refine arm64_tablesOk_of_v2Layout hload.labels_unique hlay fun tbl hmem => ?_
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨_, infix_of_sub_prefix sfi_tbl_infix hinf⟩
  refine ⟨hprog, hlay, hcodeEnd, hload, bsslSfiSpec,
    bsslSfiDispatch_fnSpecRo _ (img.roStateAt baseAddr) hinf hload.labels_unique
      htables (armTargetLarge_roAddrOk_iff.mpr hroOk), ?_⟩
  intro ins _ inBufs scrBufs _ _ m _ _
  refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
  simp [want, evalNativeArg]

/-- **Closed Host-Free `Arm64.Native.byteSemRo` SFI Clamping Theorem (`IC-4e`):**
executes the assembled SFI-hardened AArch64 machine code directly under `byteSemRo` for:
- in-bounds `idx = 0` (`fn_sha256_tag` -> `10 + 0x256`),
- in-bounds `idx = 1` (`fn_sha384_tag` -> `10 + 0x384`), AND
- out-of-bounds corrupted `idx = 999` (safely clamped to slot `0` -> `10 + 0x256`)! -/
theorem bsslSfi_inBounds_and_oob_clamped_byteSemRo {img : RoCodeImage}
    (hbuilt : bsslSfiRoBuilt img) :
    (∃ obs, img.Returns byteSemRo "bssl_sfi_dispatch" bsslSfi0Abi #[] obs ∧
      obs.rc = 10#64 + 0x256#64) ∧
    (∃ obs, img.Returns byteSemRo "bssl_sfi_dispatch" bsslSfi1Abi #[] obs ∧
      obs.rc = 10#64 + 0x384#64) ∧
    (∃ obs, img.Returns byteSemRo "bssl_sfi_dispatch" bsslSfiOobAbi #[] obs ∧
      obs.rc = 10#64 + 0x256#64) :=
  ⟨RoCodeImage.total_of_spec (bsslSfiRo_spec hbuilt 0) (by decide),
   RoCodeImage.total_of_spec (bsslSfiRo_spec hbuilt 1) (by decide),
   RoCodeImage.total_of_spec (bsslSfiRo_spec hbuilt 999) (by decide)⟩

/-! ## 6. Strict `<= std3` Axiom Audit & Public Headline Witness -/

#assert_std3 LeanQbe.T.Arm64.armCallTableLarge_spec
#assert_std3 LeanQbe.T.Arm64.armFrameLargeSpec_spec
#assert_std3 LeanQbe.T.Arm64.armCallTableLarge_noLab
#assert_std3 LeanQbe.T.Arm64.armCallTableLarge_nonpair
#assert_std3 LeanQbe.T.Arm64.armCallTableLargeSfi_spec
#assert_std3 LeanQbe.T.Arm64.armCallTableLargeSfi_inBounds_spec
#assert_std3 LeanQbe.T.Arm64.armCallTableLargeSfi_oob_clamped_spec
#assert_std3 LeanQbe.T.Arm64.armCallTableLargeSfi_noLab
#assert_std3 LeanQbe.T.Arm64.armCallTableLargeSfi_nonpair
#assert_std3 LeanQbe.T.Arm64.arm_frameLargeSpec
#assert_std3 LeanQbe.T.Arm64.pairFrameLargeSpec
#assert_std3 LeanQbe.T.Arm64.armTargetLarge_tablesOk_iff
#assert_std3 LeanQbe.T.Arm64.armTargetLarge_roAddrOk_iff
#assert_std3 LeanQbe.T.Arm64.armTargetLarge_fnSpec_iff
#assert_std3 LeanQbe.T.Arm64.armTargetLarge_fnSpecRo_iff
#assert_std3 LeanQbe.T.Arm64.pair_tablesOk_large_of_arm
#assert_std3 LeanQbe.T.Arm64.lowerFn_pair_large_tables_correct
#assert_std3 LeanQbe.T.Arm64.lowerFn_pair_large_tables_ro_correct
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_refines
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_v2Layout
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_v2Layout_flatMap
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.noPageRelInstr_of_encodeInstr_none
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_pageCodeImage
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_noPageRel
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_loaded_noPage
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkPageImage_loaded
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.armFrameLarge_config
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.armIsaLarge_pitfall5_empty_table
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslLarge_both_slots_returns_byteSemRo
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslLargeImg_checked
#assert_std3 bsslLargeImg_rejected_by_unaligned_checkImage
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslLargeImg_unaligned_0x1004_rejected
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslLargeImg_loaded
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslLargeImg_loaded_0x1000
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslLargeImg_tablesOk
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslLargeImg_fnSpecs
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslSfiImg_checked
#assert_std3 bsslSfiImg_rejected_by_unaligned_checkImage
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bsslSfiImg_loaded
#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.armCallTableLargeSfi_config
#assert_std3 bsslSfi_inBounds_and_oob_clamped_byteSemRo

/-- Exported root witness referencing all private `BoringSslArm64LargeCallTableTest` theorems so
`audit_axioms` verifies their transitive proof DAG at `.exported` level while keeping leaf-test
imports strictly private (`[M6]`). -/
public theorem bssl_arm64_large_calltable_suite_std3 : True :=
  let _ := @armFrameLarge_config
  let _ := @armIsaLarge_pitfall5_empty_table
  let _ := @bsslLargeProg_abiClean
  let _ := @bsslLargeProg_noLitAddrRo
  let _ := @bsslLarge_both_slots_returns_byteSemRo
  let _ := @bsslLargeImg_checked
  let _ := @bsslLargeImg_rejected_by_unaligned_checkImage
  let _ := @bsslLargeImg_unaligned_0x1004_rejected
  let _ := @bsslLargeImg_loaded
  let _ := @bsslLargeImg_loaded_0x1000
  let _ := @bsslLargeImg_tablesOk
  let _ := @bsslLargeImg_fnSpecs
  let _ := @bsslSfiImg_checked
  let _ := @bsslSfiImg_rejected_by_unaligned_checkImage
  let _ := @bsslSfiImg_loaded
  let _ := @armCallTableLargeSfi_config
  let _ := @bsslSfiProg_abiClean
  let _ := @bsslSfiProg_noLitAddrRo
  let _ := @bsslSfi_inBounds_and_oob_clamped_byteSemRo
  trivial

#assert_std3 LeanQbeTest.T.BoringSslArm64LargeCallTableTest.bssl_arm64_large_calltable_suite_std3

end LeanQbeTest.T.BoringSslArm64LargeCallTableTest
