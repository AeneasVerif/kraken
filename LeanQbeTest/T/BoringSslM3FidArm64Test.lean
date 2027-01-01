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
import LeanQbe.T.Examples.BoringSsl.CertNative
import LeanQbe.T.Examples.BoringSsl.CertProtocol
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
import LeanQbeTest.T.BoringSslStages.Arm64S8d
import LeanQbeTest.T.BoringSslStages.Arm64S9
import LeanQbeTest.T.BoringSslStages.Arm64S10
import LeanQbeTest.T.BoringSslStages.Arm64S11
import LeanQbeTest.T.BoringSslStages.Arm64S12
import LeanQbeTest.T.BoringSslStages.Arm64S12b
import LeanQbeTest.T.BoringSslStages.Arm64S12c
import LeanQbeTest.T.BoringSslStages.Arm64S12d
import LeanQbeTest.T.BoringSslStages.Arm64S13
import LeanQbeTest.T.BoringSslStages.Arm64S14
import LeanQbeTest.T.BoringSslStages.Arm64S15
import LeanQbeTest.T.BoringSslStages.Arm64S15b
import LeanQbeTest.T.BoringSslStages.Arm64S16
import LeanQbeTest.T.BoringSslStages.Arm64S17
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
meta import LeanQbe.T.Examples.BoringSsl.Src.Full
meta import LeanQbe.T.Examples.BoringSsl.Cert
meta import LeanQbe.T.Examples.BoringSsl.CertNative
meta import LeanQbe.T.Examples.BoringSsl.CertProtocol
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
meta import LeanQbeTest.T.BoringSslStages.Arm64S8d
meta import LeanQbeTest.T.BoringSslStages.Arm64S9
meta import LeanQbeTest.T.BoringSslStages.Arm64S10
meta import LeanQbeTest.T.BoringSslStages.Arm64S11
meta import LeanQbeTest.T.BoringSslStages.Arm64S12
meta import LeanQbeTest.T.BoringSslStages.Arm64S12b
meta import LeanQbeTest.T.BoringSslStages.Arm64S12c
meta import LeanQbeTest.T.BoringSslStages.Arm64S12d
meta import LeanQbeTest.T.BoringSslStages.Arm64S13
meta import LeanQbeTest.T.BoringSslStages.Arm64S14
meta import LeanQbeTest.T.BoringSslStages.Arm64S15
meta import LeanQbeTest.T.BoringSslStages.Arm64S15b
meta import LeanQbeTest.T.BoringSslStages.Arm64S16
meta import LeanQbeTest.T.BoringSslStages.Arm64S17
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL TLS 1.3 End-to-End AArch64 Closed `byteSemRoRel` Realization & ELF64 Suite

Strict Strategy A arch-isolated AArch64 leaf test (`0` Amd64/X64 imports, `<= std3`) with full
1:1 parity with `BoringSslM3FidX64Test`:
1. `checkEnvNoX64OrVll` compile-time arch-isolation gate.
2. Closed `DirectCertGen armTarget bsslDirectCtx bsslTls13NativeMod [] [] 0 32768` across all
   `21` shards (`Arm64S0..Arm64S17`), `assembleArm64RoCodeImage` with full `.data.rel.ro`,
   and `checkRoImgConformsAt img bsslTls13NativeMod.rodata`.
3. Closed host-free `Arm64.Native.realizeGenStratifiedTargets` onto `Arm64.Native.byteSemRoRel`
   lifting ALL 5 `Cert`/`CertNative` contracts (`bssl_ct_memeq`, `bssl_native_expect_flight`,
   `bssl_native_expect_flight_fnaddr`, `bssl_native_expect_flight_ind`, and 2-stage
   `.data.rel.ro` + `2x .callInd` `bssl_native_hs_probe`), plus non-vacuous concrete witnesses.
4. ELF64 `.rodata` + `.data.rel.ro` (`R_AARCH64_ABS64`) emission and `readelf -SW`/`-rW` checks.
5. Native AArch64 CT indirect-call verification (`Arm64.Native.ctCheckProgInd` on `BLR`).
6. `#assert_std3` on all headline theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslM3FidArm64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Cert
open LeanQbe.T.Examples.BoringSsl.CertNative
open LeanQbe.T.Examples.BoringSsl.CertProtocol
open LeanQbeTest.T.BoringSslStages.Common
open LeanQbeTest.T.BoringSslStages

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoX64OrVll "BoringSslM3FidArm64Test"
end

/-! ## 2. Closed `DirectCertGen` Compilation & Full AArch64 `.data.rel.ro` `RoCodeImage` -/

private noncomputable def armChunks : List (CompiledChunkGen armTarget bsslDirectCtx [] 0) :=
  [ Arm64S0.chunk, Arm64S1.chunk, Arm64S2.chunk, Arm64S3.chunk, Arm64S4.chunk
  , Arm64S5.chunk, Arm64S6.chunk, Arm64S7.chunk, Arm64S8.chunk, Arm64S8b.chunk
  , Arm64S8c.chunk, Arm64S8d.chunk, Arm64S9.chunk, Arm64S10.chunk, Arm64S11.chunk
  , Arm64S12.chunk, Arm64S12b.chunk, Arm64S12c.chunk, Arm64S12d.chunk, Arm64S13.chunk
  , Arm64S14.chunk, Arm64S15.chunk, Arm64S15b.chunk, Arm64S16.chunk, Arm64S17.chunk ]

private theorem armBssl_linkOk : checkLinkListGenAux [] armChunks = true := by
  t_kernel_rfl

private theorem armBssl_maxBnd :
    armChunks.foldl (fun acc c => Nat.max acc c.maxBound) 0 ≤ 32768 := by
  simp only [armChunks, List.foldl_cons, List.foldl_nil]
  decide

private noncomputable def armBsslCert :
    DirectCertGen armTarget bsslDirectCtx bsslTls13NativeMod [] [] 0 32768 :=
  DirectCertGen.mk armChunks armBssl_linkOk natMod_fns_split armBssl_maxBnd

private def armBsslCode : List Kraken.AArch64.Directive :=
  [ Arm64S0.code, Arm64S1.code, Arm64S2.code, Arm64S3.code, Arm64S4.code
  , Arm64S5.code, Arm64S6.code, Arm64S7.code, Arm64S8.code, Arm64S8b.code
  , Arm64S8c.code, Arm64S8d.code, Arm64S9.code, Arm64S10.code, Arm64S11.code
  , Arm64S12.code, Arm64S12b.code, Arm64S12c.code, Arm64S12d.code, Arm64S13.code
  , Arm64S14.code, Arm64S15.code, Arm64S15b.code, Arm64S16.code, Arm64S17.code ].flatten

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

private theorem armBssl_bounds_names :
    armBsslCert.bounds.map Prod.fst = bsslTls13NativeMod.fns.map Fn.name :=
  armBsslCert.bounds_names

private theorem armBssl_bounds_len :
    armBsslCert.bounds.length = bsslTls13NativeMod.fns.length := by
  have h := congrArg List.length armBssl_bounds_names
  simp only [List.length_map] at h
  exact h

private theorem armBssl_bounds_targets :
    bsslTargetsBounded ["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"]
      bsslIndBudget armBsslCert.bounds = true := by
  refine linkList_bounds_all
    (bsslTargetsBounded ["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"]
      bsslIndBudget) rfl (fun _ _ => List.all_append) armBssl_linkOk fun c hc => ?_
  dsimp only [armChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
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
  · exact Arm64S8d.bounds_targets_ok
  · exact Arm64S9.bounds_targets_ok
  · exact Arm64S10.bounds_targets_ok
  · exact Arm64S11.bounds_targets_ok
  · exact Arm64S12.bounds_targets_ok
  · exact Arm64S12b.bounds_targets_ok
  · exact Arm64S12c.bounds_targets_ok
  · exact Arm64S12d.bounds_targets_ok
  · exact Arm64S13.bounds_targets_ok
  · exact Arm64S14.bounds_targets_ok
  · exact Arm64S15.bounds_targets_ok
  · exact Arm64S15b.bounds_targets_ok
  · exact Arm64S16.bounds_targets_ok
  · exact Arm64S17.bounds_targets_ok

private theorem armBssl_bounds_ef :
    bsslTargetsBounded ["bssl_tls13_expect_flight"]
      bsslIndBudget armBsslCert.bounds = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have h := List.all_eq_true.mp armBssl_bounds_targets p hp
  change (!["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"].contains p.1 ||
    Nat.ble p.2 bsslIndBudget) = true at h
  change (!["bssl_tls13_expect_flight"].contains p.1 || Nat.ble p.2 bsslIndBudget) = true
  by_cases h1 : p.1 = "bssl_tls13_expect_flight"
  · rw [h1] at h ⊢
    exact h
  · have hne : ["bssl_tls13_expect_flight"].contains p.1 = false := by
      simp [h1]
    rw [hne]; rfl

private theorem armBssl_abiClean : abiClean armBsslCert.code = true := by
  show abiClean armBsslCert.compiled.fnCode = true
  refine linkList_fnCode_all abiClean rfl abiClean_append armBssl_linkOk fun c hc => ?_
  dsimp only [armChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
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
  · exact Arm64S8d.abiClean_ok
  · exact Arm64S9.abiClean_ok
  · exact Arm64S10.abiClean_ok
  · exact Arm64S11.abiClean_ok
  · exact Arm64S12.abiClean_ok
  · exact Arm64S12b.abiClean_ok
  · exact Arm64S12c.abiClean_ok
  · exact Arm64S12d.abiClean_ok
  · exact Arm64S13.abiClean_ok
  · exact Arm64S14.abiClean_ok
  · exact Arm64S15.abiClean_ok
  · exact Arm64S15b.abiClean_ok
  · exact Arm64S16.abiClean_ok
  · exact Arm64S17.abiClean_ok

private theorem armBssl_noLit : noLitAddrProgRo armBsslCert.code = true := by
  show noLitAddrProgRo armBsslCert.compiled.fnCode = true
  refine linkList_fnCode_all noLitAddrProgRo rfl (fun _ _ => List.all_append)
    armBssl_linkOk fun c hc => ?_
  dsimp only [armChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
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
  · exact Arm64S8d.noLit_ok
  · exact Arm64S9.noLit_ok
  · exact Arm64S10.noLit_ok
  · exact Arm64S11.noLit_ok
  · exact Arm64S12.noLit_ok
  · exact Arm64S12b.noLit_ok
  · exact Arm64S12c.noLit_ok
  · exact Arm64S12d.noLit_ok
  · exact Arm64S13.noLit_ok
  · exact Arm64S14.noLit_ok
  · exact Arm64S15.noLit_ok
  · exact Arm64S15b.noLit_ok
  · exact Arm64S16.noLit_ok
  · exact Arm64S17.noLit_ok

private def armFullExports : List Sym :=
  bsslTls13NativeMod.fns.map Fn.name

private def armBsslBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage armFullExports armBsslCert.code
      bsslTls13NativeMod.rodata = .ok (img, ablob)) ∧
  checkRoImgConformsAt img bsslTls13NativeMod.rodata = true

private def armBsslBuiltCheck : Bool :=
  match assembleArm64RoCodeImage armFullExports armBsslCode bsslTls13NativeMod.rodata with
  | .ok (img, _) => checkRoImgConformsAt img bsslTls13NativeMod.rodata
  | .error _ => false

#guard armBsslBuiltCheck

theorem arm64_bssl_relro_props :
    let rels := bsslTls13NativeMod.rodata.flatMap RodataDef.relocs
    rels.any (fun r => r.target == "bssl_tls13_expect_flight") &&
    rels.any (fun r => r.target == "bssl_tls13_client_step") &&
    rels.any (fun r => r.target == "bssl_tls13_server_fin_step") &&
    rels.any (fun r => r.target == "bssl_x509_verify_peer_cert") = true := by
  decide

/-! ## 3. Closed AArch64 `byteSemRoRel` Realization & Non-Vacuous Witnesses (`<= std3`) -/

private noncomputable def armBsslRealization {img : RoCodeImage}
    (hbuilt : armBsslBuilt img) :
    RealizationRoAt Arm64.Native.byteSemRoRel bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod bsslIndBudget armBsslCert.bounds)
      (stratifiedCodeSpecTargets bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod bsslIndBudget armBsslCert.bounds)
        (addrTakenSyms bsslTls13NativeMod) bsslIndBudget armBsslCert.bounds) :=
  Arm64.Native.realizeGenStratifiedTargets bsslTls13NativeMod
    (bsslStratEnv bsslTls13NativeMod bsslIndBudget armBsslCert.bounds)
    (addrTakenSyms bsslTls13NativeMod)
    armBsslCert
    (by unfold maxNativeStack; decide)
    (by decide)
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13NativeMod_allNamesNodup).1).1
    armFullExports img hbuilt.1.choose hbuilt.1.choose_spec
    (RoImgConformsAt.of_check hbuilt.2)
    armBssl_abiClean armBssl_noLit
    (bsslTls13NativeMod_strat_ok bsslIndBudget armBsslCert.bounds armBssl_bounds_len).1
    (bsslTls13NativeMod_strat_ok bsslIndBudget armBsslCert.bounds armBssl_bounds_len).2

private theorem mem_nat_ctMemeq : bsslCtMemeqFn ∈ bsslTls13NativeMod.fns := by
  simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
    bssl_lc_core_fns, List.mem_append]
  left; right; left; left; left; left; left; left; left; left; left; left; left; left
  dsimp only [bssl_mem_fns, bsslCtMemeqFn]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem mem_nat_wrapper (f : Fn) (hf : f ∈ bsslNativeWrapperFns) :
    f ∈ bsslTls13NativeMod.fns :=
  List.mem_append_right _ hf

private theorem mem_nat_expect : bsslNativeExpectFlightFn ∈ bsslTls13NativeMod.fns :=
  mem_nat_wrapper _ (by dsimp only [bsslNativeWrapperFns]; exact List.mem_cons_self)

private theorem mem_nat_expectInd : bsslNativeExpectFlightIndFn ∈ bsslTls13NativeMod.fns :=
  mem_nat_wrapper _ (by
    dsimp only [bsslNativeWrapperFns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem mem_nat_fnAddr : bsslNativeExpectFnAddrFn ∈ bsslTls13NativeMod.fns :=
  mem_nat_wrapper _ (by
    dsimp only [bsslNativeWrapperFns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem mem_nat_hsProbe : bsslNativeHsProbeFn ∈ bsslTls13NativeMod.fns :=
  mem_nat_wrapper _ (by
    dsimp only [bsslNativeWrapperFns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem mem_nat_memzero : bsslNativeMemzeroU8Fn ∈ bsslTls13NativeMod.fns :=
  mem_nat_wrapper _ (by
    dsimp only [bsslNativeWrapperFns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem mem_nat_ctZeroMask : bsslNativeCtZeroMaskFn ∈ bsslTls13NativeMod.fns :=
  mem_nat_wrapper _ (by
    dsimp only [bsslNativeWrapperFns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem mem_nat_recNonce : bsslNativeRecBuildNonceFn ∈ bsslTls13NativeMod.fns :=
  mem_nat_wrapper _ (by
    dsimp only [bsslNativeWrapperFns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem mem_nat_ksValid : bsslNativeKsValidCipherFn ∈ bsslTls13NativeMod.fns :=
  mem_nat_wrapper _ (by
    dsimp only [bsslNativeWrapperFns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem mem_nat_hkdf256 :
    HmacHkdf.hkdfExtractBsslOutlenFn ∈ bsslTls13NativeMod.fns := by
  simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslCryptoBaseFns,
    List.mem_append]
  left; left; left; left; left; left; left; left; left
  dsimp only [HmacHkdf.bsslHmacHkdfFns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem mem_nat_tlsSeal : bssl_tls_seal_record ∈ bsslTls13NativeMod.fns := by
  simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
    bssl_rec_fns, List.mem_append]
  left; right; left; left; left; left; left; left; left; left; right; right
  dsimp only [bssl_tls_record_fns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem mem_nat_tlsOpen : bssl_tls_open_record ∈ bsslTls13NativeMod.fns := by
  simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
    bssl_rec_fns, List.mem_append]
  left; right; left; left; left; left; left; left; left; left; right; right
  dsimp only [bssl_tls_record_fns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

theorem arm64_bssl_ct_memeq_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslCtMemeqDom "bssl_ct_memeq"
      bsslCtMemeqAbi bsslCtMemeqPost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_ctMemeq)
    (bsslCtMemeq_native_callSpec bsslIndBudget armBsslCert.bounds)

theorem arm64_bssl_expect_flight_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslExpectFlightDom "bssl_native_expect_flight"
      bsslExpectFlightAbi bsslExpectFlightPost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_expect)
    (bsslExpectFlight_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)

theorem arm64_bssl_expect_flight_fnaddr_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslExpectFlightDom "bssl_native_expect_flight_fnaddr"
      bsslExpectFlightAbi bsslExpectFlightPost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_fnAddr)
    (bsslExpectFlightFnAddr_native_callSpec bsslIndBudget armBsslCert.bounds
      armBssl_bounds_len armBssl_bounds_names armBssl_bounds_ef)

theorem arm64_bssl_expect_flight_ind_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslExpectFlightDom "bssl_native_expect_flight_ind"
      bsslExpectFlightIndAbi bsslExpectFlightPost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_expectInd)
    (bsslExpectFlightInd_native_callSpec bsslIndBudget armBsslCert.bounds
      armBssl_bounds_len armBssl_bounds_names armBssl_bounds_ef)

theorem arm64_bssl_hs_probe_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslHsProbeDom "bssl_native_hs_probe"
      bsslHsProbeAbi bsslHsProbePost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_hsProbe)
    (bsslHsProbe_native_callSpec bsslIndBudget armBsslCert.bounds
      armBssl_bounds_len armBssl_bounds_names armBssl_bounds_targets)

/-- Concrete witness: `bssl_native_hs_probe #[0, 14]` (`dead = 0`, `BSSL_STATE_DONE = 14`)
dispatches both `.data.rel.ro` pointers on AArch64 and returns `1#64`. -/
theorem arm64_bssl_hs_probe_live_done {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_native_hs_probe"
      bsslHsProbeAbi #[[0, 14]] obs ∧ obs.rc = 1#64 ∧ obs.outs = #[] :=
  (armBsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_hsProbe)
    (bsslHsProbe_native_callSpec bsslIndBudget armBsslCert.bounds
      armBssl_bounds_len armBssl_bounds_names armBssl_bounds_targets)
    (ins := #[[0, 14]]) (by decide)

/-- Concrete witness: `bssl_native_hs_probe #[1, 0]` (`dead = 1`) fails closed `-80`
(`-BSSL_AD_INTERNAL_ERROR`) on AArch64. -/
theorem arm64_bssl_hs_probe_dead_absorbs {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_native_hs_probe"
      bsslHsProbeAbi #[[1, 0]] obs ∧
      obs.rc = BitVec.ofInt 64 (-80) ∧ obs.outs = #[] :=
  (armBsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_hsProbe)
    (bsslHsProbe_native_callSpec bsslIndBudget armBsslCert.bounds
      armBssl_bounds_len armBssl_bounds_names armBssl_bounds_targets)
    (ins := #[[1, 0]]) (by decide)

/-! ### `CertProtocol` Functional Protocol Specs Lifted onto `Arm64.Native.byteSemRoRel` -/

theorem arm64_bssl_memzero_u8_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslMemzeroU8Dom "bssl_native_memzero_u8"
      bsslMemzeroU8Abi bsslMemzeroU8Post :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_memzero)
    (bsslMemzeroU8_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)

theorem arm64_bssl_ct_zero_mask_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslCtZeroMaskDom "bssl_native_ct_zero_mask"
      bsslCtZeroMaskAbi bsslCtZeroMaskPost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_ctZeroMask)
    (bsslCtZeroMask_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)

theorem arm64_bssl_rec_build_nonce_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslRecBuildNonceDom "bssl_native_rec_build_nonce"
      bsslRecBuildNonceAbi bsslRecBuildNoncePost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_recNonce)
    (bsslRecBuildNonce_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)

theorem arm64_bssl_ks_valid_cipher_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslKsValidCipherDom "bssl_native_ks_valid_cipher"
      bsslKsValidCipherAbi bsslKsValidCipherPost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_ksValid)
    (bsslKsValidCipher_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)

theorem arm64_bssl_hkdf_extract_sha256_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslHkdfExtract256Dom "hkdf_extract_sha256_bssl_outlen"
      bsslHkdfExtract256Abi bsslHkdfExtract256Post :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_hkdf256)
    (bsslHkdfExtract256_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)

theorem arm64_bssl_tls_seal_record_err_spec (ctypeAndPad ptLen : UInt64)
    {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel (bsslTlsSealErrDom ctypeAndPad ptLen)
      "bssl_tls_seal_record" (bsslTlsSealErrAbi ctypeAndPad ptLen)
      (bsslTlsSealErrPost ctypeAndPad ptLen) :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_tlsSeal)
    (bsslTlsSealRecordErr_native_callSpec ctypeAndPad ptLen bsslIndBudget armBsslCert.bounds)

theorem arm64_bssl_tls_open_decode_err_spec {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel bsslTlsOpenDecodeErrDom "bssl_tls_open_record"
      bsslTlsOpenDecodeErrAbi bsslTlsOpenDecodeErrPost :=
  (armBsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_tlsOpen)
    (bsslTlsOpenDecodeErr_native_callSpec bsslIndBudget armBsslCert.bounds)

theorem arm64_bssl_memzero_u8_witness {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_native_memzero_u8"
      bsslMemzeroU8Abi #[List.replicate 32 0xA5] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[List.replicate 32 0] :=
  (armBsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_memzero)
    (bsslMemzeroU8_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)
    (ins := #[List.replicate 32 0xA5]) (by decide)

theorem arm64_bssl_ct_zero_mask_witnesses {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    (∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_native_ct_zero_mask"
        bsslCtZeroMaskAbi #[List.replicate 32 0x5A, [0]] obs ∧
        obs.rc = 0#64 ∧ obs.outs = #[List.replicate 32 0]) ∧
    (∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_native_ct_zero_mask"
        bsslCtZeroMaskAbi #[List.replicate 32 0x5A, [1]] obs ∧
        obs.rc = 1#64 ∧ obs.outs = #[List.replicate 32 0x5A]) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨obs, hret, hrc, houts⟩ := (armBsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_ctZeroMask)
      (bsslCtZeroMask_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)
      (ins := #[List.replicate 32 0x5A, [0]]) (by decide)
    exact ⟨obs, hret, by simpa using hrc, by simpa using houts⟩
  · obtain ⟨obs, hret, hrc, houts⟩ := (armBsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_ctZeroMask)
      (bsslCtZeroMask_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)
      (ins := #[List.replicate 32 0x5A, [1]]) (by decide)
    exact ⟨obs, hret, by simpa using hrc, by simpa using houts⟩

theorem arm64_bssl_rec_build_nonce_witness {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_native_rec_build_nonce"
      bsslRecBuildNonceAbi #[List.replicate 12 0x22, [1, 0, 0, 0, 0, 0, 0, 0]] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[Tls13.tls13RecordNonce (List.replicate 12 0x22) 1] := by
  obtain ⟨obs, hret, hrc, houts⟩ := (armBsslRealization hbuilt).exists_returns
    (List.mem_map_of_mem mem_nat_recNonce)
    (bsslRecBuildNonce_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)
    (ins := #[List.replicate 12 0x22, [1, 0, 0, 0, 0, 0, 0, 0]]) (by decide)
  have hseq : UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes [1, 0, 0, 0, 0, 0, 0, 0])) = 1 :=
    by decide
  refine ⟨obs, hret, hrc, ?_⟩
  simpa [bsslRecBuildNoncePost, hseq] using houts

theorem arm64_bssl_ks_valid_cipher_witnesses {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    (∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_native_ks_valid_cipher"
        bsslKsValidCipherAbi #[[0x01, 0x13]] obs ∧ obs.rc = 1#64 ∧ obs.outs = #[]) ∧
    (∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_native_ks_valid_cipher"
        bsslKsValidCipherAbi #[[0x04, 0x13]] obs ∧ obs.rc = 0#64 ∧ obs.outs = #[]) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨obs, hret, hrc, houts⟩ := (armBsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_ksValid)
      (bsslKsValidCipher_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)
      (ins := #[[0x01, 0x13]]) (by decide)
    exact ⟨obs, hret, hrc.trans (by decide), houts⟩
  · obtain ⟨obs, hret, hrc, houts⟩ := (armBsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_ksValid)
      (bsslKsValidCipher_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)
      (ins := #[[0x04, 0x13]]) (by decide)
    exact ⟨obs, hret, hrc.trans (by decide), houts⟩

theorem arm64_bssl_hkdf_extract_sha256_witness {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "hkdf_extract_sha256_bssl_outlen"
      bsslHkdfExtract256Abi #[List.replicate 32 0, List.replicate 32 0] obs ∧
      obs.rc = 1#64 ∧
      obs.outs = #[Tls13Hash.sha256.hkdfExtract (List.replicate 32 0) (List.replicate 32 0)] :=
  (armBsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_hkdf256)
    (bsslHkdfExtract256_native_callSpec bsslIndBudget armBsslCert.bounds armBssl_bounds_len)
    (ins := #[List.replicate 32 0, List.replicate 32 0]) (by decide)

theorem arm64_bssl_tls_seal_open_err_witnesses {img : RoCodeImage} (hbuilt : armBsslBuilt img) :
    (∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_tls_seal_record"
        (bsslTlsSealErrAbi 0x17 2) #[List.replicate SSL_AEAD_CTX.sizeof 0] obs ∧
        obs.rc = -(BitVec.ofNat 64 Examples.BoringSsl.Spec.sslAdInternalError.toNat) ∧
        obs.outs = #[]) ∧
    (∃ obs, img.Returns Arm64.Native.byteSemRoRel "bssl_tls_open_record"
        bsslTlsOpenDecodeErrAbi #[[0x17, 0x03, 0x03]] obs ∧
        obs.rc = -(BitVec.ofNat 64 Examples.BoringSsl.Spec.sslAdDecodeError.toNat) ∧
        obs.outs = #[]) := by
  refine ⟨?_, ?_⟩
  · let actx : List UInt8 := List.replicate SSL_AEAD_CTX.sizeof 0
    have hlen : actx.length = SSL_AEAD_CTX.sizeof := List.length_replicate
    have h0 : readU64LeAt actx 16 = 0#64 := by
      dsimp only [actx, readU64LeAt]; rw [List.drop_replicate, List.take_replicate]; decide
    have hdom : bsslTlsSealErrDom 0x17 2 #[actx] = true := by
      dsimp only [bsslTlsSealErrDom, nativeArenaDom, NativeAbi.guardDom]
      rw [show (#[actx])[0]? = some actx from rfl, show (#[actx]).size = 1 from rfl]
      simp only [List.map_cons, List.map_nil, hlen, List.sum_cons, List.sum_nil,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by decide, by decide⟩, trivial⟩, ⟨trivial, Or.inl (Or.inr (Or.inr h0))⟩⟩
    obtain ⟨obs, hret, hpost⟩ := (armBsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_tlsSeal)
      (bsslTlsSealRecordErr_native_callSpec 0x17 2 bsslIndBudget armBsslCert.bounds)
      (ins := #[actx]) hdom
    have hpost' :
        (if readU64LeAt actx 8 = 0xffffffffffffffff#64 ∨
            BitVec.setWidth 8 ((0x17 : UInt64).toBitVec &&& 0xff#64) = 0#8 ∨
            readU64LeAt actx 16 = 0#64
         then obs.rc = -(BitVec.ofNat 64 Examples.BoringSsl.Spec.sslAdInternalError.toNat)
         else obs.rc = -(BitVec.ofNat 64 Examples.BoringSsl.Spec.sslAdRecordOverflow.toNat) ∨
              obs.rc = -(BitVec.ofNat 64 Examples.BoringSsl.Spec.sslAdInternalError.toNat)) ∧
        obs.outs = #[] := hpost
    refine ⟨obs, hret, ?_, hpost'.2⟩
    have hrc := hpost'.1
    split at hrc
    · exact hrc
    · exact absurd (Or.inr (Or.inr h0)) ‹_›
  · exact (armBsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_tlsOpen)
      (bsslTlsOpenDecodeErr_native_callSpec bsslIndBudget armBsslCert.bounds)
      (ins := #[[0x17, 0x03, 0x03]]) (by decide)

/-! ## 4. Full `bsslTls13NativeMod` AArch64 ELF64 `.data.rel.ro` (`R_AARCH64_ABS64`) -/

private def armBsslElfInput? : Except String Elf64Input := do
  let lm ← Arm64.AsmV2.lowerDirectives armFullExports armBsslCode false false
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

/-! ## 5. Native AArch64 Constant-Time `ctCheckProgInd` Verification (`BLR`) -/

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

private def armCtCode : List Kraken.AArch64.Directive :=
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
#assert_std3 armBssl_abiClean
#assert_std3 armBssl_noLit
#assert_std3 arm64_bssl_ct_memeq_spec
#assert_std3 arm64_bssl_expect_flight_spec
#assert_std3 arm64_bssl_expect_flight_fnaddr_spec
#assert_std3 arm64_bssl_expect_flight_ind_spec
#assert_std3 arm64_bssl_hs_probe_spec
#assert_std3 arm64_bssl_hs_probe_live_done
#assert_std3 arm64_bssl_hs_probe_dead_absorbs
#assert_std3 arm64_bssl_memzero_u8_spec
#assert_std3 arm64_bssl_ct_zero_mask_spec
#assert_std3 arm64_bssl_rec_build_nonce_spec
#assert_std3 arm64_bssl_ks_valid_cipher_spec
#assert_std3 arm64_bssl_hkdf_extract_sha256_spec
#assert_std3 arm64_bssl_tls_seal_record_err_spec
#assert_std3 arm64_bssl_tls_open_decode_err_spec
#assert_std3 arm64_bssl_memzero_u8_witness
#assert_std3 arm64_bssl_ct_zero_mask_witnesses
#assert_std3 arm64_bssl_rec_build_nonce_witness
#assert_std3 arm64_bssl_ks_valid_cipher_witnesses
#assert_std3 arm64_bssl_hkdf_extract_sha256_witness
#assert_std3 arm64_bssl_tls_seal_open_err_witnesses
#assert_std3 arm64_bssl_ct_blr_accepted
#assert_std3 arm64_bssl_ct_sec_blr_rejected

end LeanQbeTest.T.BoringSslM3FidArm64Test
