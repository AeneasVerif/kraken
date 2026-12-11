/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.RodataC0LcnfRo3Common
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Spill
import LeanQbe.T.Rega
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.Native.ByteSemRo
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.RodataC0LcnfRo3Common
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Rega
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Native.ByteSemRo

/-!
# Arch-Isolated AArch64 `RO-3` Lowering, NX `byteSemRo`, & ELF64 Verification (C0 + LeanLCNF)

Private-imports `LeanQbe.T.Arm64.*` only; exports arch-free `armByteSemRo : RoNativeSem`,
build predicates, closed NX `RoCodeImage` `byteSemRo` proofs, and `Elf64Sound` witnesses for:
1. C0 `static const` byte/word `.rodata` function `c0_ro_mix`
2. LeanLCNF `Lower1.lowerModuleRo` persistent `m_rc = 0` `.rodata` functions `l_lcnf_ro_probe`
   (closed `byteSemRo` + ELF64) and `l_lcnf_ro_rc_probe` (`inc` + `dec` ELF64).
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Native

namespace LeanQbeTest.T.RodataC0LcnfRo3.Arm64

private def hasArmAdrp (sym : String) (ds : List _root_.Directive) : Bool :=
  ds.any fun
    | .instr ⟨_, .ADRP _ (.label l)⟩ => l == sym
    | _ => false

private def hasArmAddLo12 (sym : String) (ds : List _root_.Directive) : Bool :=
  ds.any fun
    | .instr ⟨_, .ADD_e _ _ (.imm ⟨.lo12 (.label l), .S0⟩)⟩ => l == sym
    | _ => false

/-- Arch-free handle to `Arm64.Native.byteSemRo`. -/
public def armByteSemRo : RoNativeSem := Arm64.Native.byteSemRo

/-! ## 1. C0 `static const` `.rodata` (`c0_ro_mix`) on AArch64 -/

private def c0ArmHints : Arm64.armIsa.Hints :=
  by_elab return Lean.toExpr (Spill.hints Arm64.armIsa c0_ro_mix [])

private def c0ArmOrigCode : List _root_.Directive :=
  match Rega.lowerFn Arm64.armIsa c0ArmHints {} c0_ro_mix [] with
  | .ok ds => ds
  | .error _ => []

private def c0ArmCode : List _root_.Directive :=
  Arm64.armIsa.postPair c0ArmOrigCode

private theorem c0Arm_lower_ok :
    Rega.lowerFn Arm64.armIsa c0ArmHints {} c0_ro_mix [] = .ok c0ArmOrigCode := rfl

#guard hasArmAdrp "K_BYTE_SBOX" c0ArmCode
#guard hasArmAddLo12 "K_BYTE_SBOX" c0ArmCode
#guard hasArmAdrp "K_WORD_SHA" c0ArmCode
#guard hasArmAddLo12 "K_WORD_SHA" c0ArmCode

public def c0ArmBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, Arm64.Native.assembleArm64RoCodeImage ["c0_ro_mix"] c0ArmCode c0Ro3_rodata =
    .ok (img, ablob)) ∧
  C0RoImgMatchesLayout img

private def c0ArmBuildOk : Bool :=
  match Arm64.Native.assembleArm64RoCodeImage ["c0_ro_mix"] c0ArmCode c0Ro3_rodata with
  | .ok (img, _) => img.nxValid ["c0_ro_mix"] && checkC0RoImgLayout img
  | .error _ => false

#guard c0ArmBuildOk

/-- **Closed, host-free AArch64 NX `RoCodeImage` `byteSemRo` proof for C0 `c0_ro_mix`
(`<= std3`).** -/
public theorem c0_armRoImg_byteSemRo_spec {img : RoCodeImage} (hbuilt : c0ArmBuilt img) :
    img.Spec armByteSemRo c0RoDom "c0_ro_mix" ro3Abi c0RoPost := by
  rcases hbuilt with ⟨⟨ablob, hbuild⟩, hbytes, he1, he2⟩
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    Arm64.Native.assembleArm64RoCodeImage_spec ["c0_ro_mix"] c0ArmCode c0Ro3_rodata img ablob hbuild
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? "c0_ro_mix" = some off ∧ off < img.codeSize :=
    hok.entry_ok "c0_ro_mix" (by simp)
  have hconfBase := Arm64.Native.arm64_conformingCallRo_of_dom (abi := ro3Abi) (maxBytes := 64)
    hcr hrt hsz63 hentEx (by unfold maxNativeArenaBytes; decide)
  have hconfEx : Arm64.Native.Arm64HostConfExRo img "c0_ro_mix" ro3Abi c0RoDom maxNativeStack :=
    fun ins hdom =>
      hconfBase ins ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1
  have hdo : Arm64.Native.isDataOnlyArmProg (Arm64.Native.arm64RoTailDirs ablob) = true := by
    have hloaded := Arm64.Native.arm64RoHostOfBuild_loaded ["c0_ro_mix"] c0ArmCode c0Ro3_rodata
      img ablob hbuild 0 (by decide) (by change 0 + img.text.size < 2 ^ 64; omega)
    exact hloaded.2.2.1
  change img.Spec Arm64.Native.byteSemRo c0RoDom "c0_ro_mix" ro3Abi c0RoPost
  refine Arm64.Native.spec_byteSemRo_of_fnSpecRo
    (bound := Rega.effFrame Arm64.armTarget.toIsa c0ArmHints {} []) (nX := 0)
    (code := c0ArmCode) (tail := Arm64.Native.arm64RoTailDirs ablob)
    (hostOf := Arm64.Native.arm64RoHostOfBuild ["c0_ro_mix"] c0ArmCode c0Ro3_rodata
      img ablob hbuild)
    harch hcr hrt hsz63 (by unfold maxNativeStack; decide) (by decide) (by decide) hdo hconfEx ?_
  intro baseAddr halign hfit
  obtain ⟨hprog, hlay, _, hcodeEnd, hload, hroOk⟩ :=
    Arm64.Native.arm64RoHostOfBuild_loaded ["c0_ro_mix"] c0ArmCode c0Ro3_rodata img ablob hbuild
      baseAddr halign hfit
  refine ⟨hprog, hlay, hcodeEnd, hload,
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) c0_ro_mix_body, ?_, ?_⟩
  · refine Arm64.armPostPair_lowerFn_tables_ro_correct (k₀ := 0)
      (Arm64.Native.arm64RoHostOfBuild ["c0_ro_mix"] c0ArmCode c0Ro3_rodata img ablob hbuild
        baseAddr)
      c0ArmHints {} [] (img.roStateAt baseAddr) c0_ro_mix
      (fun _ _ _ _ _ _ _ => False)
      (Rega.effFrame Arm64.armTarget.toIsa c0ArmHints {} []) 0 (fun _ => 0)
      c0_ro_mix_wf c0Arm_lower_ok
      ⟨Arm64.Native.arm64RoTailDirs ablob, by
        change c0ArmCode ++ Arm64.Native.arm64RoTailDirs ablob = List.drop 0 _
        rw [List.drop_zero]
        exact hprog.symm⟩
      hload.labels_unique (Nat.le_refl _) (by decide)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (fun _ hm => nomatch hm) hroOk
  · exact c0_ro_mix_spec_of_roImg hbytes he1 he2

public def c0ArmElfInput : Asm.Elf64Input :=
  match packRodataImage c0Ro3_rodata, Arm64.AsmV2.lowerDirectives ["c0_ro_mix"] c0ArmCode false with
  | .ok packed, .ok lm => Arm64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

public def c0ArmElfBytes : ByteArray :=
  match Asm.serializeElf64 c0ArmElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Asm.serializeElf64 c0ArmElfInput).isOk

public theorem c0_armElf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 c0ArmElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness c0ArmElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound c0ArmElfInput bs hser

/-! ## 2. LeanLCNF `Lower1.lowerModuleRo` Persistent `m_rc = 0` `.rodata` on AArch64 -/

private def lcnfArmHints : Arm64.armIsa.Hints :=
  by_elab return Lean.toExpr (Spill.hints Arm64.armIsa lcnfRoProbeFn [])

private def lcnfArmOrigCode : List _root_.Directive :=
  match Rega.lowerFn Arm64.armIsa lcnfArmHints {} lcnfRoProbeFn [] with
  | .ok ds => ds
  | .error _ => []

private def lcnfArmCode : List _root_.Directive :=
  Arm64.armIsa.postPair lcnfArmOrigCode

private theorem lcnfArm_lower_ok :
    Rega.lowerFn Arm64.armIsa lcnfArmHints {} lcnfRoProbeFn [] = .ok lcnfArmOrigCode := rfl

#guard hasArmAdrp "lcnf_ro_str_0" lcnfArmCode
#guard hasArmAddLo12 "lcnf_ro_str_0" lcnfArmCode
#guard hasArmAdrp "lcnf_ro_str_1" lcnfArmCode
#guard hasArmAddLo12 "lcnf_ro_str_1" lcnfArmCode
#guard hasArmAdrp "lcnf_ro_closed_l__closed_box64" lcnfArmCode
#guard hasArmAddLo12 "lcnf_ro_closed_l__closed_box64" lcnfArmCode
#guard hasArmAdrp "lcnf_ro_closed_l__closed_pair" lcnfArmCode
#guard hasArmAddLo12 "lcnf_ro_closed_l__closed_pair" lcnfArmCode

public def lcnfArmBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, Arm64.Native.assembleArm64RoCodeImage ["l_lcnf_ro_probe"] lcnfArmCode lcnfRoDefs =
    .ok (img, ablob)) ∧
  LcnfRoImgMatchesLayout img

private def lcnfArmBuildOk : Bool :=
  match Arm64.Native.assembleArm64RoCodeImage ["l_lcnf_ro_probe"] lcnfArmCode lcnfRoDefs with
  | .ok (img, _) => img.nxValid ["l_lcnf_ro_probe"] && checkLcnfRoImgLayout img
  | .error _ => false

#guard lcnfArmBuildOk

/-- **Closed, host-free AArch64 NX `RoCodeImage` `byteSemRo` proof for LeanLCNF
`l_lcnf_ro_probe` (`<= std3`).** -/
public theorem lcnf_armRoImg_byteSemRo_spec {img : RoCodeImage} (hbuilt : lcnfArmBuilt img) :
    img.Spec armByteSemRo lcnfRoDom "l_lcnf_ro_probe" ro3Abi lcnfRoPost := by
  rcases hbuilt with ⟨⟨ablob, hbuild⟩, hbytes, he0, he1, he2, he3⟩
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    Arm64.Native.assembleArm64RoCodeImage_spec ["l_lcnf_ro_probe"] lcnfArmCode lcnfRoDefs
      img ablob hbuild
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? "l_lcnf_ro_probe" = some off ∧ off < img.codeSize :=
    hok.entry_ok "l_lcnf_ro_probe" (by simp)
  have hconfBase := Arm64.Native.arm64_conformingCallRo_of_dom (abi := ro3Abi) (maxBytes := 64)
    hcr hrt hsz63 hentEx (by unfold maxNativeArenaBytes; decide)
  have hconfEx : Arm64.Native.Arm64HostConfExRo img "l_lcnf_ro_probe" ro3Abi lcnfRoDom
      maxNativeStack := fun ins hdom => hconfBase ins ((Bool.and_eq_true _ _).mp hdom).1
  have hdo : Arm64.Native.isDataOnlyArmProg (Arm64.Native.arm64RoTailDirs ablob) = true := by
    have hloaded := Arm64.Native.arm64RoHostOfBuild_loaded ["l_lcnf_ro_probe"] lcnfArmCode
      lcnfRoDefs img ablob hbuild 0 (by decide) (by change 0 + img.text.size < 2 ^ 64; omega)
    exact hloaded.2.2.1
  change img.Spec Arm64.Native.byteSemRo lcnfRoDom "l_lcnf_ro_probe" ro3Abi lcnfRoPost
  refine Arm64.Native.spec_byteSemRo_of_fnSpecRo
    (bound := Rega.effFrame Arm64.armTarget.toIsa lcnfArmHints {} []) (nX := 0)
    (code := lcnfArmCode) (tail := Arm64.Native.arm64RoTailDirs ablob)
    (hostOf := Arm64.Native.arm64RoHostOfBuild ["l_lcnf_ro_probe"] lcnfArmCode lcnfRoDefs
      img ablob hbuild)
    harch hcr hrt hsz63 (by unfold maxNativeStack; decide) (by decide) (by decide) hdo hconfEx ?_
  intro baseAddr halign hfit
  obtain ⟨hprog, hlay, _, hcodeEnd, hload, hroOk⟩ :=
    Arm64.Native.arm64RoHostOfBuild_loaded ["l_lcnf_ro_probe"] lcnfArmCode lcnfRoDefs
      img ablob hbuild baseAddr halign hfit
  refine ⟨hprog, hlay, hcodeEnd, hload,
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) lcnfRoProbeFn.body, ?_, ?_⟩
  · refine Arm64.armPostPair_lowerFn_tables_ro_correct (k₀ := 0)
      (Arm64.Native.arm64RoHostOfBuild ["l_lcnf_ro_probe"] lcnfArmCode lcnfRoDefs
        img ablob hbuild baseAddr)
      lcnfArmHints {} [] (img.roStateAt baseAddr) lcnfRoProbeFn
      (fun _ _ _ _ _ _ _ => False)
      (Rega.effFrame Arm64.armTarget.toIsa lcnfArmHints {} []) 0 (fun _ => 0)
      lcnfRoProbe_wf lcnfArm_lower_ok
      ⟨Arm64.Native.arm64RoTailDirs ablob, by
        change lcnfArmCode ++ Arm64.Native.arm64RoTailDirs ablob = List.drop 0 _
        rw [List.drop_zero]
        exact hprog.symm⟩
      hload.labels_unique (Nat.le_refl _) (by decide)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (fun _ hm => nomatch hm) hroOk
  · exact lcnfRoProbe_spec_of_roImg hbytes he0 he1 he2 he3

/-! ## 3. LeanLCNF ELF64 `.o`s (`l_lcnf_ro_probe` and `l_lcnf_ro_rc_probe` with `inc` + `dec`) -/

public def lcnfArmElfInput : Asm.Elf64Input :=
  match packRodataImage lcnfRoDefs,
      Arm64.AsmV2.lowerDirectives ["l_lcnf_ro_probe"] lcnfArmCode false with
  | .ok packed, .ok lm => Arm64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

public def lcnfArmElfBytes : ByteArray :=
  match Asm.serializeElf64 lcnfArmElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Arm64.AsmV2.lowerDirectives ["l_lcnf_ro_probe"] lcnfArmCode false).isOk
#guard (Asm.serializeElf64 lcnfArmElfInput).isOk

public theorem lcnf_armElf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 lcnfArmElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness lcnfArmElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound lcnfArmElfInput bs hser

private def lcnfRcArmHints : Arm64.armIsa.Hints :=
  by_elab return Lean.toExpr (Spill.hints Arm64.armIsa lcnfRoRcProbeFn [])

private def lcnfRcArmCode : List _root_.Directive :=
  let ext : Rega.Ext := { callees := [("lcnf_dec_ref_cold", [i64, i64], [])] }
  match Rega.lowerFn Arm64.armIsa lcnfRcArmHints ext lcnfRoRcProbeFn [] with
  | .ok ds => Arm64.armIsa.postPair ds
  | .error _ => []

public def lcnfRcArmElfInput : Asm.Elf64Input :=
  match packRodataImage lcnfRoDefs,
      Arm64.AsmV2.lowerDirectives ["l_lcnf_ro_rc_probe"] lcnfRcArmCode false with
  | .ok packed, .ok lm => Arm64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

public def lcnfRcArmElfBytes : ByteArray :=
  match Asm.serializeElf64 lcnfRcArmElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Arm64.AsmV2.lowerDirectives ["l_lcnf_ro_rc_probe"] lcnfRcArmCode false).isOk
#guard (Asm.serializeElf64 lcnfRcArmElfInput).isOk

public theorem lcnfRc_armElf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 lcnfRcArmElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness lcnfRcArmElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound lcnfRcArmElfInput bs hser

#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.c0_armRoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.c0_armElf_sound
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.lcnf_armRoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.lcnf_armElf_sound
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.lcnfRc_armElf_sound

end LeanQbeTest.T.RodataC0LcnfRo3.Arm64
