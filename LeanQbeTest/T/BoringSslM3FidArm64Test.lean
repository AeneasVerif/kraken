/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertGen
import LeanQbe.T.Native.RoPortable
import LeanQbe.T.Arm64.Native.RealizeRo
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.BoringSsl.Cert
import LeanQbeTest.T.BoringSslStages.Common
import LeanQbeTest.T.BoringSslStages.Arm64S0
import LeanQbeTest.T.BoringSslStages.Arm64S1
import LeanQbeTest.T.BoringSslStages.Arm64S2
import LeanQbeTest.T.BoringSslStages.Arm64S3
import LeanQbeTest.T.BoringSslStages.Arm64S4
import LeanQbeTest.T.BoringSslStages.Arm64S5
import LeanQbeTest.T.BoringSslStages.Arm64S6
import LeanQbeTest.T.BoringSslStages.Arm64S7
import LeanQbeTest.T.BoringSslStages.Arm64S8
import LeanQbeTest.T.BoringSslStages.Arm64S8b
import LeanQbeTest.T.BoringSslStages.Arm64S8c
import LeanQbeTest.T.BoringSslStages.Arm64S9
import LeanQbeTest.T.BoringSslStages.Arm64S10
import LeanQbeTest.T.BoringSslStages.Arm64S11
import LeanQbeTest.T.BoringSslStages.Arm64S12
import LeanQbeTest.T.BoringSslStages.Arm64S12b
import LeanQbeTest.T.BoringSslStages.Arm64S13
import LeanQbeTest.T.BoringSslStages.Arm64S14
import LeanQbeTest.T.BoringSslStages.Arm64S15
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.FullMod
meta import LeanQbe.T.Examples.BoringSsl.Cert
meta import LeanQbeTest.T.BoringSslStages.Common
meta import LeanQbeTest.T.BoringSslStages.Arm64S0
meta import LeanQbeTest.T.BoringSslStages.Arm64S1
meta import LeanQbeTest.T.BoringSslStages.Arm64S2
meta import LeanQbeTest.T.BoringSslStages.Arm64S3
meta import LeanQbeTest.T.BoringSslStages.Arm64S4
meta import LeanQbeTest.T.BoringSslStages.Arm64S5
meta import LeanQbeTest.T.BoringSslStages.Arm64S6
meta import LeanQbeTest.T.BoringSslStages.Arm64S7
meta import LeanQbeTest.T.BoringSslStages.Arm64S8
meta import LeanQbeTest.T.BoringSslStages.Arm64S8b
meta import LeanQbeTest.T.BoringSslStages.Arm64S8c
meta import LeanQbeTest.T.BoringSslStages.Arm64S9
meta import LeanQbeTest.T.BoringSslStages.Arm64S10
meta import LeanQbeTest.T.BoringSslStages.Arm64S11
meta import LeanQbeTest.T.BoringSslStages.Arm64S12
meta import LeanQbeTest.T.BoringSslStages.Arm64S12b
meta import LeanQbeTest.T.BoringSslStages.Arm64S13
meta import LeanQbeTest.T.BoringSslStages.Arm64S14
meta import LeanQbeTest.T.BoringSslStages.Arm64S15
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL TLS 1.3 End-to-End AArch64 `byteSemRoRel` Realization & ELF64 Suite

Strict Strategy A arch-isolated AArch64 leaf test (`0` Amd64/X64 imports, `<= std3`):
1. `checkEnvNoX64OrVll` compile-time arch-isolation gate.
2. **Full `bsslTls13NativeMod` (`193` fns, real `.data.rel.ro`):**
   - Lowers all `193` functions under `armIsa` (`aes_encrypt_4blocks_rounds` using `.legacy` Spill
     hints), emits ELF64 `.rodata` + `.data.rel.ro` (`R_AARCH64_ABS64` on `bssl_tls13_expect_flight`
     and `bssl_tls13_client_step`), proves `arm64_bssl_elf64_ready`, and verifies sections and
     relocations with `readelf -SW` / `readelf -rW`.
3. **Relocation-free `bsslTls13ArmPureMod` (`191` fns, `0` relocs):**
   - `DirectCertGen armTarget bsslArmPureCtx bsslTls13ArmPureMod [] [] 0 32768`,
     `assembleArm64RoCodeImage`, and `RoImgConformsAt.of_check`.
   - Closed host-free `Arm64.Native.realizeGenStratified` onto `Arm64.Native.byteSemRoRel` lifting
     `bssl_ct_memeq` and `bssl_native_expect_flight`, plus `hbuildOk.lift_roRel` lifting
     `bssl_native_expect_flight_fnaddr` (`Expr.fnAddr` + `Expr.callInd`) via
     `bsslExpectFlightFnAddr_armPure_wp`.
4. Native AArch64 CT indirect-call verification (`Arm64.Native.ctCheckProgInd` on `BLR`).
5. `#assert_std3` on all headline theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslM3FidArm64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Cert
open LeanQbeTest.T.BoringSslStages.Common
open LeanQbeTest.T.BoringSslStages

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoX64OrVll "BoringSslM3FidArm64Test"
end

/-! ## 2. Full `bsslTls13NativeMod` AArch64 Lowering & ELF64 `.data.rel.ro` (`R_AARCH64_ABS64`) -/

private def armNatTailFns : List Fn :=
  [nat_s9, nat_s10, nat_s11, nat_s12, nat_s12b, nat_s13, nat_s14, nat_s15, nat_s16,
   nat_s17].flatten

set_option maxRecDepth 32768 in
private def armBsslTailHints : List armIsa.Hints :=
  by_elab
    let hs := armNatTailFns.map fun f => Spill.hints armIsa f []
    return Lean.toExpr hs

set_option maxRecDepth 262144 in
private def armBsslTailCode : List _root_.Directive :=
  by_elab
    match compileModuleGenDirectAux bsslNativeCtx armIsa armIsa.frame.raBytes armExt8c [] 0
        armNatTailFns armBsslTailHints with
    | .ok p => return Lean.toExpr p.1
    | .error e => throwError "armBsslTailCode compile failed: {e}"

private def armBsslFullCode : List _root_.Directive :=
  [ Arm64S0.code, Arm64S1.code, Arm64S2.code, Arm64S3.code, Arm64S4.code
  , Arm64S5.code, Arm64S6.code, Arm64S7.code, Arm64S8.code, Arm64S8b.code
  , Arm64S8c.code, armBsslTailCode ].flatten

private def armFullExports : List Sym :=
  bsslTls13NativeMod.fns.map Fn.name

private def armBsslElfInput? : Except String Elf64Input := do
  let lm ← Arm64.AsmV2.lowerDirectives armFullExports armBsslFullCode false false
  mkElf64InputPartitionedRodata .aarch64 lm.blob.bytes 16 lm.blob.codeEnd lm.labels lm.relocs
    bsslTls13NativeMod.rodata [{ name := "$x", textOff := 0 }] none

private def armBsslElfInput : Elf64Input :=
  match armBsslElfInput? with
  | .ok inp => inp
  | .error _ => { mach := .aarch64, text := ByteArray.empty, syms := [] }

private def armBsslElfReadyBool : Bool :=
  armBsslElfInput?.isOk &&
  armBsslElfInput.mach == .aarch64 &&
  armBsslElfInput.dataRelRoRelocs.any (fun r =>
    r.sym == "bssl_tls13_expect_flight" && r.kind == .aarch64Abs64) &&
  armBsslElfInput.dataRelRoRelocs.any (fun r =>
    r.sym == "bssl_tls13_client_step" && r.kind == .aarch64Abs64) &&
  armBsslElfInput.dataRelRoRelocs.any (fun r =>
    r.sym == "bssl_tls13_server_fin_step" && r.kind == .aarch64Abs64) &&
  (serializeElf64 armBsslElfInput).isOk

#guard armBsslElfReadyBool

theorem arm64_bssl_relro_props :
    let rels := bsslTls13NativeMod.rodata.flatMap RodataDef.relocs
    rels.any (fun r => r.target == "bssl_tls13_expect_flight") &&
    rels.any (fun r => r.target == "bssl_tls13_client_step") &&
    rels.any (fun r => r.target == "bssl_tls13_server_fin_step") &&
    rels.any (fun r => r.target == "bssl_x509_verify_peer_cert") = true := by
  decide

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed (rc={out.exitCode}):\n{out.stderr}\n{out.stdout}"
  return out.stdout

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

#eval show IO Unit from do
  let elf ← match serializeElf64 armBsslElfInput with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"serializeElf64 failed: {e}"
  IO.FS.withTempDir fun dir => do
    let objP := dir / "bssl_arm64.o"
    IO.FS.writeBinFile objP elf
    let secOut ← runCmdChecked "readelf -SW" "readelf" #["-SW", objP.toString]
    for pat in [".rodata", ".data.rel.ro", ".rela.data.rel.ro"] do
      if !hasSub secOut pat then
        throw <| IO.userError s!"readelf -SW missing '{pat}':\n{secOut}"
    let relOut ← runCmdChecked "readelf -rW" "readelf" #["-rW", objP.toString]
    for pat in [".rela.data.rel.ro", "R_AARCH64_ABS64", "bssl_tls13_expect_flight",
        "bssl_tls13_client_step", "bssl_tls13_server_fin_step",
        "k_bssl_tls13_method__ro_bytes", "k_bssl_tls13_server_method__ro_bytes"] do
      if !hasSub relOut pat then
        throw <| IO.userError s!"readelf -rW missing '{pat}':\n{relOut}"

/-! ## 3. Closed `bsslTls13ArmPureMod` `DirectCertGen` & `byteSemRoRel` Realization (`<= std3`) -/

private noncomputable def armPureChunks : List (CompiledChunkGen armTarget bsslArmPureCtx [] 0) :=
  [ Arm64S0.chunk, Arm64S1.chunk, Arm64S2.chunk, Arm64S3.chunk, Arm64S4.chunk
  , Arm64S5.chunk, Arm64S6.chunk, Arm64S7.chunk, Arm64S8.chunk, Arm64S8b.chunk
  , Arm64S8c.chunk, Arm64S9.chunk, Arm64S10.chunk, Arm64S11.chunk, Arm64S12.chunk
  , Arm64S12b.chunk, Arm64S13.chunk, Arm64S14.chunk, Arm64S15.chunk ]

private theorem armBsslPure_linkOk : checkLinkListGenAux [] armPureChunks = true := by
  t_kernel_rfl

private theorem armBsslPure_maxBnd :
    armPureChunks.foldl (fun acc c => Nat.max acc c.maxBound) 0 ≤ 32768 := by
  simp only [armPureChunks, List.foldl_cons, List.foldl_nil]
  decide

private noncomputable def armBsslPureCert :
    DirectCertGen armTarget bsslArmPureCtx bsslTls13ArmPureMod [] [] 0 32768 :=
  DirectCertGen.mk armPureChunks armBsslPure_linkOk armPureMod_fns_split armBsslPure_maxBnd

private def armBsslPureCode : List _root_.Directive :=
  [ Arm64S0.code, Arm64S1.code, Arm64S2.code, Arm64S3.code, Arm64S4.code
  , Arm64S5.code, Arm64S6.code, Arm64S7.code, Arm64S8.code, Arm64S8b.code
  , Arm64S8c.code, Arm64S9.code, Arm64S10.code, Arm64S11.code, Arm64S12.code
  , Arm64S12b.code, Arm64S13.code, Arm64S14.code, Arm64S15.code ].flatten

private theorem linkList_fnCode_all {T : Target} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} (P : List T.Directive → Bool)
    (hnil : P [] = true) (happ : ∀ a b, P (a ++ b) = (P a && P b)) :
    ∀ {ext₀ : List (SigEntry × Nat)} {chunks : List (CompiledChunkGen T ctx exits nX)}
      (hc : checkLinkListGenAux ext₀ chunks = true),
      (∀ c ∈ chunks, P c.compiled.fnCode = true) →
      P (linkCompiledListGen ext₀ chunks hc).fnCode = true
  | _, [], _, _ => hnil
  | _, c :: rest, hc, hch => by
    dsimp only [linkCompiledListGen]
    rw [happ, hch c List.mem_cons_self,
      linkList_fnCode_all P hnil happ _ fun d hd => hch d (List.mem_cons_of_mem _ hd)]
    rfl

private theorem linkList_bounds_all {T : Target} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} (Q : List (Sym × Nat) → Bool)
    (hnil : Q [] = true) (happ : ∀ a b, Q (a ++ b) = (Q a && Q b)) :
    ∀ {ext₀ : List (SigEntry × Nat)} {chunks : List (CompiledChunkGen T ctx exits nX)}
      (hc : checkLinkListGenAux ext₀ chunks = true),
      (∀ c ∈ chunks, Q c.compiled.bounds = true) →
      Q (linkCompiledListGen ext₀ chunks hc).bounds = true
  | _, [], _, _ => hnil
  | _, c :: rest, hc, hch => by
    dsimp only [linkCompiledListGen]
    rw [happ, hch c List.mem_cons_self,
      linkList_bounds_all Q hnil happ _ fun d hd => hch d (List.mem_cons_of_mem _ hd)]
    rfl

private theorem armBsslPure_bounds_names :
    armBsslPureCert.bounds.map Prod.fst = bsslTls13ArmPureMod.fns.map Fn.name :=
  armBsslPureCert.bounds_names

private theorem armBsslPure_bounds_len :
    armBsslPureCert.bounds.length = bsslTls13ArmPureMod.fns.length := by
  have h := congrArg List.length armBsslPure_bounds_names
  simp only [List.length_map] at h
  exact h

private theorem armBsslPure_bounds_ef :
    bsslTargetsBounded ["bssl_tls13_expect_flight"]
      bsslIndBudget armBsslPureCert.bounds = true := by
  refine linkList_bounds_all
    (bsslTargetsBounded ["bssl_tls13_expect_flight"] bsslIndBudget)
    rfl (fun _ _ => List.all_append) armBsslPure_linkOk fun c hc => ?_
  dsimp only [armPureChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Arm64S0.bounds_targets_ok
  · exact Arm64S1.bounds_targets_ok
  · exact Arm64S2.bounds_targets_ok
  · exact Arm64S3.bounds_targets_ok
  · exact Arm64S4.bounds_targets_ok
  · exact Arm64S5.bounds_targets_ok
  · exact Arm64S6.bounds_targets_ok
  · exact Arm64S7.bounds_targets_ok
  · exact Arm64S8.bounds_targets_ok
  · exact Arm64S8b.bounds_targets_ok
  · exact Arm64S8c.bounds_targets_ok
  · exact Arm64S9.bounds_targets_ok
  · exact Arm64S10.bounds_targets_ok
  · exact Arm64S11.bounds_targets_ok
  · exact Arm64S12.bounds_targets_ok
  · exact Arm64S12b.bounds_targets_ok
  · exact Arm64S13.bounds_targets_ok
  · exact Arm64S14.bounds_targets_ok
  · exact Arm64S15.bounds_targets_ok

private theorem armBsslPure_abiClean : abiClean armBsslPureCert.code = true := by
  show abiClean armBsslPureCert.compiled.fnCode = true
  refine linkList_fnCode_all abiClean rfl abiClean_append armBsslPure_linkOk fun c hc => ?_
  dsimp only [armPureChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Arm64S0.abiClean_ok
  · exact Arm64S1.abiClean_ok
  · exact Arm64S2.abiClean_ok
  · exact Arm64S3.abiClean_ok
  · exact Arm64S4.abiClean_ok
  · exact Arm64S5.abiClean_ok
  · exact Arm64S6.abiClean_ok
  · exact Arm64S7.abiClean_ok
  · exact Arm64S8.abiClean_ok
  · exact Arm64S8b.abiClean_ok
  · exact Arm64S8c.abiClean_ok
  · exact Arm64S9.abiClean_ok
  · exact Arm64S10.abiClean_ok
  · exact Arm64S11.abiClean_ok
  · exact Arm64S12.abiClean_ok
  · exact Arm64S12b.abiClean_ok
  · exact Arm64S13.abiClean_ok
  · exact Arm64S14.abiClean_ok
  · exact Arm64S15.abiClean_ok

private theorem armBsslPure_noLit : noLitAddrProgRo armBsslPureCert.code = true := by
  show noLitAddrProgRo armBsslPureCert.compiled.fnCode = true
  refine linkList_fnCode_all noLitAddrProgRo rfl (fun _ _ => List.all_append)
    armBsslPure_linkOk fun c hc => ?_
  dsimp only [armPureChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Arm64S0.noLit_ok
  · exact Arm64S1.noLit_ok
  · exact Arm64S2.noLit_ok
  · exact Arm64S3.noLit_ok
  · exact Arm64S4.noLit_ok
  · exact Arm64S5.noLit_ok
  · exact Arm64S6.noLit_ok
  · exact Arm64S7.noLit_ok
  · exact Arm64S8.noLit_ok
  · exact Arm64S8b.noLit_ok
  · exact Arm64S8c.noLit_ok
  · exact Arm64S9.noLit_ok
  · exact Arm64S10.noLit_ok
  · exact Arm64S11.noLit_ok
  · exact Arm64S12.noLit_ok
  · exact Arm64S12b.noLit_ok
  · exact Arm64S13.noLit_ok
  · exact Arm64S14.noLit_ok
  · exact Arm64S15.noLit_ok

private def armPureExports : List Sym :=
  bsslTls13ArmPureMod.fns.map Fn.name

private def armBsslPureBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage armPureExports armBsslPureCert.code
      bsslTls13ArmPureMod.rodata = .ok (img, ablob)) ∧
  checkRoImgConformsAt img bsslTls13ArmPureMod.rodata = true

private def armBsslPureBuiltCheck : Bool :=
  match assembleArm64RoCodeImage armPureExports armBsslPureCode bsslTls13ArmPureMod.rodata with
  | .ok (img, _) => checkRoImgConformsAt img bsslTls13ArmPureMod.rodata
  | .error _ => false

#guard armBsslPureBuiltCheck

private noncomputable def armBsslPureRealization {img : RoCodeImage}
    (hbuilt : armBsslPureBuilt img) :
    RealizationRoAt Arm64.Native.byteSemRoRel bsslTls13ArmPureMod
      (bsslStratEnv bsslTls13ArmPureMod bsslIndBudget armBsslPureCert.bounds)
      (stratifiedCodeSpec bsslTls13ArmPureMod
        (bsslStratEnv bsslTls13ArmPureMod bsslIndBudget armBsslPureCert.bounds)
        bsslIndBudget armBsslPureCert.bounds) :=
  Arm64.Native.realizeGenStratified bsslTls13ArmPureMod
    (bsslStratEnv bsslTls13ArmPureMod bsslIndBudget armBsslPureCert.bounds)
    armBsslPureCert
    (by unfold maxNativeStack; decide)
    (by decide)
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13ArmPureMod_allNamesNodup).1).1
    armPureExports img hbuilt.1.choose hbuilt.1.choose_spec
    (RoImgConformsAt.of_check hbuilt.2)
    armBsslPure_abiClean armBsslPure_noLit
    (bsslTls13ArmPureMod_strat_ok bsslIndBudget armBsslPureCert.bounds armBsslPure_bounds_len).1
    (bsslTls13ArmPureMod_strat_ok bsslIndBudget armBsslPureCert.bounds armBsslPure_bounds_len).2

private theorem mem_arm_ctMemeq : bsslCtMemeqFn ∈ bsslTls13ArmPureMod.fns := by
  simp only [bsslTls13ArmPureMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
    List.mem_append, List.mem_filter]
  left; refine ⟨?_, by decide⟩
  right; left; left; left; left; left; left; left; left; left; left
  simp [bssl_lc_core_fns, bsslCtMemeqFn]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem mem_arm_expect : bsslNativeExpectFlightFn ∈ bsslTls13ArmPureMod.fns := by
  dsimp only [bsslTls13ArmPureMod]; exact List.mem_append_right _ List.mem_cons_self

private theorem mem_arm_fnAddr : bsslNativeExpectFnAddrFn ∈ bsslTls13ArmPureMod.fns := by
  dsimp only [bsslTls13ArmPureMod]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem mem_arm_expect_callee : bsslExpectFlightFn ∈ bsslTls13ArmPureMod.fns := by
  simp only [bsslTls13ArmPureMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
    List.mem_append, List.mem_filter]
  left; refine ⟨?_, by decide⟩
  right; left; left; left; left; right
  dsimp only [bsslExpectFlightFn, bssl_hs_fsm_fns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

theorem arm64_bssl_ct_memeq_spec {img : RoCodeImage} (hbuilt : armBsslPureBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslCtMemeqDom "bssl_ct_memeq"
      bsslCtMemeqAbi bsslCtMemeqPost :=
  (armBsslPureRealization hbuilt).lift (List.mem_map_of_mem mem_arm_ctMemeq)
    (bsslCtMemeq_armPure_callSpec bsslIndBudget armBsslPureCert.bounds)

theorem arm64_bssl_expect_flight_spec {img : RoCodeImage} (hbuilt : armBsslPureBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslExpectFlightDom "bssl_native_expect_flight"
      bsslExpectFlightAbi bsslExpectFlightPost :=
  (armBsslPureRealization hbuilt).lift (List.mem_map_of_mem mem_arm_expect)
    (bsslExpectFlight_armPure_callSpec bsslIndBudget armBsslPureCert.bounds armBsslPure_bounds_len)

theorem arm64_bssl_expect_flight_fnaddr_spec {img : RoCodeImage}
    (hbuilt : armBsslPureBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslExpectFlightDom "bssl_native_expect_flight_fnaddr"
      bsslExpectFlightAbi bsslExpectFlightPost := by
  have hbuildOk := arm64_roHostBuildOk armPureExports armBsslPureCert.code
    bsslTls13ArmPureMod.rodata img hbuilt.1.choose hbuilt.1.choose_spec armBsslPure_noLit
  have hok := RoImageOk.of_nxValid hbuildOk.nxValid
  have hfnExp : ("bssl_native_expect_flight_fnaddr" : Sym) ∈ armPureExports :=
    List.mem_map.mpr ⟨bsslNativeExpectFnAddrFn, mem_arm_fnAddr, rfl⟩
  have hfnCal : ("bssl_tls13_expect_flight" : Sym) ∈ armPureExports :=
    List.mem_map.mpr ⟨bsslExpectFlightFn, mem_arm_expect_callee, rfl⟩
  have hconfBase := conformingCallRoRel_of_dom_core arm64Machine rfl arm64LowInitOk
    (extAddr := fun _ => none) (abi := bsslExpectFlightAbi) (maxBytes := maxNativeArenaBytes)
    hok.code_le_ro hok.ro_le_size hok.size_lt
    (hok.entry_ok "bssl_native_expect_flight_fnaddr" hfnExp) (Nat.le_refl _)
  have hconfEx : HostConfExRoRel arm64Machine img (fun _ => none)
      "bssl_native_expect_flight_fnaddr" bsslExpectFlightAbi
      bsslExpectFlightDom maxNativeStack := by
    intro ins hdom
    have h1 := (Bool.and_eq_true _ _).mp hdom
    have h0 := (Bool.and_eq_true _ _).mp h1.1
    refine hconfBase ins ?_
    unfold nativeArenaDom NativeAbi.guardDom at h0 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
    exact ⟨h0.1.1, Nat.le_trans h0.1.2 (by unfold maxNativeArenaBytes; decide)⟩
  refine hbuildOk.lift_roRel (bound := armBsslPureCert.bound "bssl_native_expect_flight_fnaddr")
    (nX := 0)
    (Nat.le_trans (armBsslPureCert.bound_le_max "bssl_native_expect_flight_fnaddr")
      (by unfold maxNativeStack; decide))
    (by decide) hconfEx fun baseAddr halign hfit => ?_
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  have hinfHost : armBsslPureCert.code.IsInfixAt (armTarget.mach.prog
      (arm64RoHostOfBuild armPureExports armBsslPureCert.code bsslTls13ArmPureMod.rodata
        img hbuilt.1.choose hbuilt.1.choose_spec baseAddr)) 0 :=
    ⟨tail, by rw [List.drop_zero]; exact hprog.symm⟩
  have hconfRo := (RoImgConformsAt.of_check hbuilt.2) baseAddr halign hfit
  have hndFns := (List.nodup_append.mp (List.nodup_append.mp bsslTls13ArmPureMod_allNamesNodup).1).1
  have hstrat := bsslTls13ArmPureMod_strat_ok bsslIndBudget armBsslPureCert.bounds
    armBsslPure_bounds_len
  have hfnSpec := (armBsslPureCert.fnSpecGen_of_stratified (ro := ro)
    (Γ := bsslStratEnv bsslTls13ArmPureMod bsslIndBudget armBsslPureCert.bounds ro)
    (Ψ_ext := fun _ _ _ _ _ _ _ => False) (by decide) hinfHost hlblUniq hndFns
    (fun _ hx => nomatch hx)
    (arm64_tablesOk_of_roBuild armPureExports armBsslPureCert.code bsslTls13ArmPureMod.rodata
      img hbuilt.1.choose hbuilt.1.choose_spec baseAddr halign hfit
      (armBsslPureCert.tables_infix (k₀ := 0) ⟨[], List.append_nil _⟩))
    hroOk hcaOk (fun _ _ _ _ _ _ _ hf => False.elim hf)
    (fun pre f post hsp => by
      dsimp only [bsslArmPureCtx, CompileCtx.roInd]
      rw [List.append_nil]
      exact hstrat.1 ro hconfRo pre f post hsp)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) mem_arm_fnAddr).2
  have hfpEx : ∃ fp, ro.codeAddr "bssl_tls13_expect_flight" = some fp := by
    obtain ⟨off, hoff, _⟩ := hok.entry_ok "bssl_tls13_expect_flight" hfnCal
    exact ⟨baseAddr.toBitVec + BitVec.ofNat 64 off, by
      dsimp only [ro, RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt]; rw [hoff]⟩
  refine ⟨_, hfnSpec, fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj => ?_⟩
  exact hstrat.2 mem_arm_fnAddr ro hconfRo _ m _
    (bsslExpectFlightFnAddr_armPure_wp bsslIndBudget armBsslPureCert.bounds armBsslPure_bounds_len
      armBsslPure_bounds_names armBsslPure_bounds_ef
      ro hconfRo hfpEx ins hdom inB scrB hin hscr m hm)

/-! ## 4. Native AArch64 Constant-Time `ctCheckProgInd` Verification (`BLR`) -/

cpp0_rodata! (wf := true, real_fnptr := true) bsslarmct "
#include <stdint.h>
using ExpectFn = uint64_t (*)(uint64_t);
extern \"C\" uint64_t bssl_ct_expect_leaf_arm(uint64_t secret_dead) {
  return secret_dead ^ 1ULL;
}
extern \"C\" uint64_t bssl_ct_expect_dispatch_arm(uint64_t secret_dead, ExpectFn pub_fn) {
  return pub_fn(secret_dead);
}
"

private def ctCtx : CompileCtx := CompileCtx.roInd [] [] ["bssl_ct_expect_leaf_arm"] 256

private def armCtHints : List armIsa.Hints :=
  by_elab
    let hs := bsslarmct_module.fns.map fun f => Spill.hints armIsa f []
    return Lean.toExpr hs

private def armCtCode : List _root_.Directive :=
  by_elab
    match compileModuleGenDirectAux ctCtx armIsa armIsa.frame.raBytes [] [] 0
        bsslarmct_module.fns armCtHints with
    | .ok p => return Lean.toExpr p.1
    | .error e => throwError "armCtCode failed: {e}"

private noncomputable def entrySecX0PubX1 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .pub | .X30 => .retAddr | _ => .pub
    sp := .spRel 0, flags := .sec, slots := [] }

private noncomputable def entrySecAllCallee : CtEnv :=
  { gpr := fun
      | .X19 | .X20 | .X21 | .X22 | .X23 | .X24 | .X25 | .X26 | .X27 | .X28 | .X29 => .pub
      | .X30 => .retAddr
      | _ => .sec
    sp := .spRel 0, flags := .sec, slots := [] }

private noncomputable def entrySecX0SecX1 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .sec | .X30 => .retAddr | _ => .pub
    sp := .spRel 0, flags := .sec, slots := [] }

private noncomputable def ctLeafSpecArm : CtFnSpec :=
  { name := "bssl_ct_expect_leaf_arm", entryEnv := entrySecAllCallee,
    postEnv := CtEnv.aapcsPostEnv, inv := [], frameBound := 16, indTargets := [] }

private noncomputable def ctDispSpecArm : CtFnSpec :=
  { name := "bssl_ct_expect_dispatch_arm", entryEnv := entrySecX0PubX1,
    postEnv := CtEnv.aapcsPostEnv, inv := [], frameBound := 64,
    indTargets := ["bssl_ct_expect_leaf_arm"] }

private noncomputable def ctDispSecSpecArm : CtFnSpec :=
  { ctDispSpecArm with entryEnv := entrySecX0SecX1 }

theorem arm64_bssl_ct_blr_accepted :
    ctCheckProgInd [] [ctLeafSpecArm, ctDispSpecArm] armCtCode = true := by
  t_kernel_rfl

theorem arm64_bssl_ct_sec_blr_rejected :
    ctCheckProgInd [] [ctLeafSpecArm, ctDispSecSpecArm] armCtCode = false := by
  t_kernel_rfl

#assert_std3 arm64_bssl_relro_props
#assert_std3 armBsslPure_abiClean
#assert_std3 armBsslPure_noLit
#assert_std3 arm64_bssl_ct_memeq_spec
#assert_std3 arm64_bssl_expect_flight_spec
#assert_std3 arm64_bssl_expect_flight_fnaddr_spec
#assert_std3 arm64_bssl_ct_blr_accepted
#assert_std3 arm64_bssl_ct_sec_blr_rejected

end LeanQbeTest.T.BoringSslM3FidArm64Test
