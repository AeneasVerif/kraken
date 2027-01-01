/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertGen
import LeanQbe.T.Native.RoPortable
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.AsmV2.ElfLower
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
import LeanQbeTest.T.BoringSslStages.X64S0
import LeanQbeTest.T.BoringSslStages.X64S1
import LeanQbeTest.T.BoringSslStages.X64S2
import LeanQbeTest.T.BoringSslStages.X64S3
import LeanQbeTest.T.BoringSslStages.X64S4
import LeanQbeTest.T.BoringSslStages.X64S5
import LeanQbeTest.T.BoringSslStages.X64S6
import LeanQbeTest.T.BoringSslStages.X64S7
import LeanQbeTest.T.BoringSslStages.X64S8
import LeanQbeTest.T.BoringSslStages.X64S8b
import LeanQbeTest.T.BoringSslStages.X64S8c
import LeanQbeTest.T.BoringSslStages.X64S8d
import LeanQbeTest.T.BoringSslStages.X64S9
import LeanQbeTest.T.BoringSslStages.X64S10
import LeanQbeTest.T.BoringSslStages.X64S11
import LeanQbeTest.T.BoringSslStages.X64S12
import LeanQbeTest.T.BoringSslStages.X64S12b
import LeanQbeTest.T.BoringSslStages.X64S12c
import LeanQbeTest.T.BoringSslStages.X64S12d
import LeanQbeTest.T.BoringSslStages.X64S13
import LeanQbeTest.T.BoringSslStages.X64S14
import LeanQbeTest.T.BoringSslStages.X64S15
import LeanQbeTest.T.BoringSslStages.X64S15b
import LeanQbeTest.T.BoringSslStages.X64S16
import LeanQbeTest.T.BoringSslStages.X64S17
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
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
meta import LeanQbeTest.T.BoringSslStages.X64S0
meta import LeanQbeTest.T.BoringSslStages.X64S1
meta import LeanQbeTest.T.BoringSslStages.X64S2
meta import LeanQbeTest.T.BoringSslStages.X64S3
meta import LeanQbeTest.T.BoringSslStages.X64S4
meta import LeanQbeTest.T.BoringSslStages.X64S5
meta import LeanQbeTest.T.BoringSslStages.X64S6
meta import LeanQbeTest.T.BoringSslStages.X64S7
meta import LeanQbeTest.T.BoringSslStages.X64S8
meta import LeanQbeTest.T.BoringSslStages.X64S8b
meta import LeanQbeTest.T.BoringSslStages.X64S8c
meta import LeanQbeTest.T.BoringSslStages.X64S8d
meta import LeanQbeTest.T.BoringSslStages.X64S9
meta import LeanQbeTest.T.BoringSslStages.X64S10
meta import LeanQbeTest.T.BoringSslStages.X64S11
meta import LeanQbeTest.T.BoringSslStages.X64S12
meta import LeanQbeTest.T.BoringSslStages.X64S12b
meta import LeanQbeTest.T.BoringSslStages.X64S12c
meta import LeanQbeTest.T.BoringSslStages.X64S12d
meta import LeanQbeTest.T.BoringSslStages.X64S13
meta import LeanQbeTest.T.BoringSslStages.X64S14
meta import LeanQbeTest.T.BoringSslStages.X64S15
meta import LeanQbeTest.T.BoringSslStages.X64S15b
meta import LeanQbeTest.T.BoringSslStages.X64S16
meta import LeanQbeTest.T.BoringSslStages.X64S17
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL TLS 1.3 End-to-End x86-64 Closed `byteSemRoRel` Realization (`BoringSslM3FidX64Test`)

Strict Strategy A arch-isolated x86-64 leaf test (`0` Arm64 imports, `<= std3`):
1. `checkEnvNoArmOrVll` compile-time arch-isolation gate.
2. Closed `DirectCertGen x64Target bsslNativeCtx bsslTls13NativeMod [] [] 0 32768` compilation,
   `assembleX64RoCodeImage`, and `RoImgConformsAt.of_check`.
3. Closed host-free `Amd64.Native.realizeGenStratified` realization onto `Amd64.Native.byteSemRoRel`
   across ALL 5 native TLS 1.3 / LibCrypto contracts (`bssl_ct_memeq`, `bssl_native_expect_flight`,
   `bssl_native_expect_flight_fnaddr`, `bssl_native_expect_flight_ind`, and 2-stage
   `.data.rel.ro` + `2x .callInd` `bssl_native_hs_probe`), plus non-vacuous concrete witnesses.
4. ELF64 `.rodata` + `.data.rel.ro` (`R_X86_64_64`) `readelf` + live `-no-pie` & `-fPIE -pie`
   linking & native execution (checking 0 `TEXTREL`, 0 `RWE` stack).
5. Native x86-64 CT `.callInd` check (`Amd64.Native.ctCheckProgInd`) accepted vs rejected.
6. `#assert_std3` on all headline theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslM3FidX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.AsmV2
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

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslM3FidX64Test"
end

/-! ## 2. Closed `DirectCertGen` Compilation & x86-64 `RoCodeImage` Assembly -/

private noncomputable def x64Chunks : List (CompiledChunkGen x64Target bsslDirectCtx [] 0) :=
  [ X64S0.chunk, X64S1.chunk, X64S2.chunk, X64S3.chunk, X64S4.chunk
  , X64S5.chunk, X64S6.chunk, X64S7.chunk, X64S8.chunk, X64S8b.chunk
  , X64S8c.chunk, X64S8d.chunk, X64S9.chunk, X64S10.chunk, X64S11.chunk
  , X64S12.chunk, X64S12b.chunk, X64S12c.chunk, X64S12d.chunk, X64S13.chunk
  , X64S14.chunk, X64S15.chunk, X64S15b.chunk, X64S16.chunk, X64S17.chunk ]

private theorem x64Bssl_linkOk : checkLinkListGenAux [] x64Chunks = true := by
  t_kernel_rfl

private theorem x64Bssl_maxBnd :
    x64Chunks.foldl (fun acc c => Nat.max acc c.maxBound) 0 ≤ 32768 := by
  simp only [x64Chunks, List.foldl_cons, List.foldl_nil]
  decide

private noncomputable def x64BsslCert :
    DirectCertGen x64Target bsslDirectCtx bsslTls13NativeMod [] [] 0 32768 :=
  DirectCertGen.mk x64Chunks x64Bssl_linkOk natMod_fns_split x64Bssl_maxBnd

private def x64BsslCode : List Kraken.X64.Directive :=
  [ X64S0.code, X64S1.code, X64S2.code, X64S3.code, X64S4.code
  , X64S5.code, X64S6.code, X64S7.code, X64S8.code, X64S8b.code
  , X64S8c.code, X64S8d.code, X64S9.code, X64S10.code, X64S11.code
  , X64S12.code, X64S12b.code, X64S12c.code, X64S12d.code, X64S13.code
  , X64S14.code, X64S15.code, X64S15b.code, X64S16.code, X64S17.code ].flatten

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

private theorem x64Bssl_bounds_names :
    x64BsslCert.bounds.map Prod.fst = bsslTls13NativeMod.fns.map Fn.name :=
  x64BsslCert.bounds_names

private theorem x64Bssl_bounds_len :
    x64BsslCert.bounds.length = bsslTls13NativeMod.fns.length := by
  have h := congrArg List.length x64Bssl_bounds_names
  simp only [List.length_map] at h
  exact h

private theorem x64Bssl_bounds_targets :
    bsslTargetsBounded ["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"]
      bsslIndBudget x64BsslCert.bounds = true := by
  refine linkList_bounds_all
    (bsslTargetsBounded ["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"]
      bsslIndBudget) rfl (fun _ _ => List.all_append) x64Bssl_linkOk fun c hc => ?_
  dsimp only [x64Chunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact X64S0.bounds_targets_ok
  · exact X64S1.bounds_targets_ok
  · exact X64S2.bounds_targets_ok
  · exact X64S3.bounds_targets_ok
  · exact X64S4.bounds_targets_ok
  · exact X64S5.bounds_targets_ok
  · exact X64S6.bounds_targets_ok
  · exact X64S7.bounds_targets_ok
  · exact X64S8.bounds_targets_ok
  · exact X64S8b.bounds_targets_ok
  · exact X64S8c.bounds_targets_ok
  · exact X64S8d.bounds_targets_ok
  · exact X64S9.bounds_targets_ok
  · exact X64S10.bounds_targets_ok
  · exact X64S11.bounds_targets_ok
  · exact X64S12.bounds_targets_ok
  · exact X64S12b.bounds_targets_ok
  · exact X64S12c.bounds_targets_ok
  · exact X64S12d.bounds_targets_ok
  · exact X64S13.bounds_targets_ok
  · exact X64S14.bounds_targets_ok
  · exact X64S15.bounds_targets_ok
  · exact X64S15b.bounds_targets_ok
  · exact X64S16.bounds_targets_ok
  · exact X64S17.bounds_targets_ok

private theorem x64Bssl_bounds_ef :
    bsslTargetsBounded ["bssl_tls13_expect_flight"]
      bsslIndBudget x64BsslCert.bounds = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have h := List.all_eq_true.mp x64Bssl_bounds_targets p hp
  change (!["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"].contains p.1 ||
    Nat.ble p.2 bsslIndBudget) = true at h
  change (!["bssl_tls13_expect_flight"].contains p.1 || Nat.ble p.2 bsslIndBudget) = true
  by_cases h1 : p.1 = "bssl_tls13_expect_flight"
  · rw [h1] at h ⊢
    exact h
  · have hne : ["bssl_tls13_expect_flight"].contains p.1 = false := by
      simp [h1]
    rw [hne]; rfl

private theorem x64Bssl_abiClean : abiClean x64BsslCert.code = true := by
  show abiClean x64BsslCert.compiled.fnCode = true
  refine linkList_fnCode_all abiClean rfl abiClean_append x64Bssl_linkOk fun c hc => ?_
  dsimp only [x64Chunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact X64S0.abiClean_ok
  · exact X64S1.abiClean_ok
  · exact X64S2.abiClean_ok
  · exact X64S3.abiClean_ok
  · exact X64S4.abiClean_ok
  · exact X64S5.abiClean_ok
  · exact X64S6.abiClean_ok
  · exact X64S7.abiClean_ok
  · exact X64S8.abiClean_ok
  · exact X64S8b.abiClean_ok
  · exact X64S8c.abiClean_ok
  · exact X64S8d.abiClean_ok
  · exact X64S9.abiClean_ok
  · exact X64S10.abiClean_ok
  · exact X64S11.abiClean_ok
  · exact X64S12.abiClean_ok
  · exact X64S12b.abiClean_ok
  · exact X64S12c.abiClean_ok
  · exact X64S12d.abiClean_ok
  · exact X64S13.abiClean_ok
  · exact X64S14.abiClean_ok
  · exact X64S15.abiClean_ok
  · exact X64S15b.abiClean_ok
  · exact X64S16.abiClean_ok
  · exact X64S17.abiClean_ok

private theorem x64Bssl_noBareRel : noBareRelLabelProg x64BsslCert.code = true := by
  show noBareRelLabelProg x64BsslCert.compiled.fnCode = true
  refine linkList_fnCode_all noBareRelLabelProg rfl noBareRelLabelProg_append
    x64Bssl_linkOk fun c hc => ?_
  dsimp only [x64Chunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact X64S0.relClean_ok
  · exact X64S1.relClean_ok
  · exact X64S2.relClean_ok
  · exact X64S3.relClean_ok
  · exact X64S4.relClean_ok
  · exact X64S5.relClean_ok
  · exact X64S6.relClean_ok
  · exact X64S7.relClean_ok
  · exact X64S8.relClean_ok
  · exact X64S8b.relClean_ok
  · exact X64S8c.relClean_ok
  · exact X64S8d.relClean_ok
  · exact X64S9.relClean_ok
  · exact X64S10.relClean_ok
  · exact X64S11.relClean_ok
  · exact X64S12.relClean_ok
  · exact X64S12b.relClean_ok
  · exact X64S12c.relClean_ok
  · exact X64S12d.relClean_ok
  · exact X64S13.relClean_ok
  · exact X64S14.relClean_ok
  · exact X64S15.relClean_ok
  · exact X64S15b.relClean_ok
  · exact X64S16.relClean_ok
  · exact X64S17.relClean_ok

private def x64Exports : List Sym :=
  bsslTls13NativeMod.fns.map Fn.name

private def x64BsslBuilt (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} x64Exports x64BsslCert.code bsslTls13NativeMod.rodata = .ok img ∧
  checkRoImgConformsAt img bsslTls13NativeMod.rodata = true

private def x64BsslBuiltCheck : Bool :=
  match assembleX64RoCodeImage {} x64Exports x64BsslCode bsslTls13NativeMod.rodata with
  | .ok img => checkRoImgConformsAt img bsslTls13NativeMod.rodata
  | .error _ => false

#guard x64BsslBuiltCheck

theorem x64_bssl_relro_props :
    let rels := bsslTls13NativeMod.rodata.flatMap RodataDef.relocs
    rels.any (fun r => r.target == "bssl_tls13_expect_flight") &&
    rels.any (fun r => r.target == "bssl_tls13_client_step") &&
    rels.any (fun r => r.target == "bssl_tls13_server_fin_step") &&
    rels.any (fun r => r.target == "bssl_x509_verify_peer_cert") = true := by
  decide

/-! ## 3. Closed x86-64 `byteSemRoRel` Realization & Non-Vacuous Witnesses (`<= std3`) -/

private noncomputable def x64BsslRealization {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    RealizationRoAt Amd64.Native.byteSemRoRel bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod bsslIndBudget x64BsslCert.bounds)
      (stratifiedCodeSpecTargets bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod bsslIndBudget x64BsslCert.bounds)
        (addrTakenSyms bsslTls13NativeMod) bsslIndBudget x64BsslCert.bounds) :=
  Amd64.Native.realizeGenStratifiedTargets bsslTls13NativeMod
    (bsslStratEnv bsslTls13NativeMod bsslIndBudget x64BsslCert.bounds)
    (addrTakenSyms bsslTls13NativeMod)
    x64BsslCert
    (by unfold maxNativeStack; decide)
    (by decide)
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13NativeMod_allNamesNodup).1).1
    x64Exports img hbuilt.1 (RoImgConformsAt.of_check hbuilt.2)
    x64Bssl_abiClean x64Bssl_noBareRel (fun _ ht => nomatch ht)
    (bsslTls13NativeMod_strat_ok bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len).1
    (bsslTls13NativeMod_strat_ok bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len).2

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

theorem x64_bssl_ct_memeq_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslCtMemeqDom "bssl_ct_memeq"
      bsslCtMemeqAbi bsslCtMemeqPost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_ctMemeq)
    (bsslCtMemeq_native_callSpec bsslIndBudget x64BsslCert.bounds)

theorem x64_bssl_expect_flight_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslExpectFlightDom "bssl_native_expect_flight"
      bsslExpectFlightAbi bsslExpectFlightPost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_expect)
    (bsslExpectFlight_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)

theorem x64_bssl_expect_flight_fnaddr_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslExpectFlightDom "bssl_native_expect_flight_fnaddr"
      bsslExpectFlightAbi bsslExpectFlightPost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_fnAddr)
    (bsslExpectFlightFnAddr_native_callSpec bsslIndBudget x64BsslCert.bounds
      x64Bssl_bounds_len x64Bssl_bounds_names x64Bssl_bounds_ef)

theorem x64_bssl_expect_flight_ind_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslExpectFlightDom "bssl_native_expect_flight_ind"
      bsslExpectFlightIndAbi bsslExpectFlightPost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_expectInd)
    (bsslExpectFlightInd_native_callSpec bsslIndBudget x64BsslCert.bounds
      x64Bssl_bounds_len x64Bssl_bounds_names x64Bssl_bounds_ef)

theorem x64_bssl_hs_probe_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslHsProbeDom "bssl_native_hs_probe"
      bsslHsProbeAbi bsslHsProbePost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_hsProbe)
    (bsslHsProbe_native_callSpec bsslIndBudget x64BsslCert.bounds
      x64Bssl_bounds_len x64Bssl_bounds_names x64Bssl_bounds_targets)

/-- Concrete witness: `bssl_native_hs_probe #[0, 14]` (`dead = 0`, `BSSL_STATE_DONE = 14`)
dispatches both `.data.rel.ro` pointers and returns `1#64`. -/
theorem x64_bssl_hs_probe_live_done {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_native_hs_probe"
      bsslHsProbeAbi #[[0, 14]] obs ∧ obs.rc = 1#64 ∧ obs.outs = #[] :=
  (x64BsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_hsProbe)
    (bsslHsProbe_native_callSpec bsslIndBudget x64BsslCert.bounds
      x64Bssl_bounds_len x64Bssl_bounds_names x64Bssl_bounds_targets)
    (ins := #[[0, 14]]) (by decide)

/-- Concrete witness: `bssl_native_hs_probe #[1, 0]` (`dead = 1`) fails closed `-80`
(`-BSSL_AD_INTERNAL_ERROR`). -/
theorem x64_bssl_hs_probe_dead_absorbs {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_native_hs_probe"
      bsslHsProbeAbi #[[1, 0]] obs ∧
      obs.rc = BitVec.ofInt 64 (-80) ∧ obs.outs = #[] :=
  (x64BsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_hsProbe)
    (bsslHsProbe_native_callSpec bsslIndBudget x64BsslCert.bounds
      x64Bssl_bounds_len x64Bssl_bounds_names x64Bssl_bounds_targets)
    (ins := #[[1, 0]]) (by decide)

/-! ### `CertProtocol` Functional Protocol Specs Lifted onto `Amd64.Native.byteSemRoRel` -/

theorem x64_bssl_memzero_u8_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslMemzeroU8Dom "bssl_native_memzero_u8"
      bsslMemzeroU8Abi bsslMemzeroU8Post :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_memzero)
    (bsslMemzeroU8_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)

theorem x64_bssl_ct_zero_mask_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslCtZeroMaskDom "bssl_native_ct_zero_mask"
      bsslCtZeroMaskAbi bsslCtZeroMaskPost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_ctZeroMask)
    (bsslCtZeroMask_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)

theorem x64_bssl_rec_build_nonce_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslRecBuildNonceDom "bssl_native_rec_build_nonce"
      bsslRecBuildNonceAbi bsslRecBuildNoncePost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_recNonce)
    (bsslRecBuildNonce_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)

theorem x64_bssl_ks_valid_cipher_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslKsValidCipherDom "bssl_native_ks_valid_cipher"
      bsslKsValidCipherAbi bsslKsValidCipherPost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_ksValid)
    (bsslKsValidCipher_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)

theorem x64_bssl_hkdf_extract_sha256_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslHkdfExtract256Dom "hkdf_extract_sha256_bssl_outlen"
      bsslHkdfExtract256Abi bsslHkdfExtract256Post :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_hkdf256)
    (bsslHkdfExtract256_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)

theorem x64_bssl_tls_seal_record_err_spec (ctypeAndPad ptLen : UInt64)
    {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel (bsslTlsSealErrDom ctypeAndPad ptLen) "bssl_tls_seal_record"
      (bsslTlsSealErrAbi ctypeAndPad ptLen) (bsslTlsSealErrPost ctypeAndPad ptLen) :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_tlsSeal)
    (bsslTlsSealRecordErr_native_callSpec ctypeAndPad ptLen bsslIndBudget x64BsslCert.bounds)

theorem x64_bssl_tls_open_decode_err_spec {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel bsslTlsOpenDecodeErrDom "bssl_tls_open_record"
      bsslTlsOpenDecodeErrAbi bsslTlsOpenDecodeErrPost :=
  (x64BsslRealization hbuilt).lift (List.mem_map_of_mem mem_nat_tlsOpen)
    (bsslTlsOpenDecodeErr_native_callSpec bsslIndBudget x64BsslCert.bounds)

theorem x64_bssl_memzero_u8_witness {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_native_memzero_u8"
      bsslMemzeroU8Abi #[List.replicate 32 0xA5] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[List.replicate 32 0] :=
  (x64BsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_memzero)
    (bsslMemzeroU8_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)
    (ins := #[List.replicate 32 0xA5]) (by decide)

theorem x64_bssl_ct_zero_mask_witnesses {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    (∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_native_ct_zero_mask"
        bsslCtZeroMaskAbi #[List.replicate 32 0x5A, [0]] obs ∧
        obs.rc = 0#64 ∧ obs.outs = #[List.replicate 32 0]) ∧
    (∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_native_ct_zero_mask"
        bsslCtZeroMaskAbi #[List.replicate 32 0x5A, [1]] obs ∧
        obs.rc = 1#64 ∧ obs.outs = #[List.replicate 32 0x5A]) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨obs, hret, hrc, houts⟩ := (x64BsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_ctZeroMask)
      (bsslCtZeroMask_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)
      (ins := #[List.replicate 32 0x5A, [0]]) (by decide)
    exact ⟨obs, hret, by simpa using hrc, by simpa using houts⟩
  · obtain ⟨obs, hret, hrc, houts⟩ := (x64BsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_ctZeroMask)
      (bsslCtZeroMask_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)
      (ins := #[List.replicate 32 0x5A, [1]]) (by decide)
    exact ⟨obs, hret, by simpa using hrc, by simpa using houts⟩

theorem x64_bssl_rec_build_nonce_witness {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_native_rec_build_nonce"
      bsslRecBuildNonceAbi #[List.replicate 12 0x22, [1, 0, 0, 0, 0, 0, 0, 0]] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[Tls13.tls13RecordNonce (List.replicate 12 0x22) 1] := by
  obtain ⟨obs, hret, hrc, houts⟩ := (x64BsslRealization hbuilt).exists_returns
    (List.mem_map_of_mem mem_nat_recNonce)
    (bsslRecBuildNonce_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)
    (ins := #[List.replicate 12 0x22, [1, 0, 0, 0, 0, 0, 0, 0]]) (by decide)
  have hseq : UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes [1, 0, 0, 0, 0, 0, 0, 0])) = 1 :=
    by decide
  refine ⟨obs, hret, hrc, ?_⟩
  simpa [bsslRecBuildNoncePost, hseq] using houts

theorem x64_bssl_ks_valid_cipher_witnesses {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    (∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_native_ks_valid_cipher"
        bsslKsValidCipherAbi #[[0x01, 0x13]] obs ∧ obs.rc = 1#64 ∧ obs.outs = #[]) ∧
    (∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_native_ks_valid_cipher"
        bsslKsValidCipherAbi #[[0x04, 0x13]] obs ∧ obs.rc = 0#64 ∧ obs.outs = #[]) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨obs, hret, hrc, houts⟩ := (x64BsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_ksValid)
      (bsslKsValidCipher_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)
      (ins := #[[0x01, 0x13]]) (by decide)
    exact ⟨obs, hret, hrc.trans (by decide), houts⟩
  · obtain ⟨obs, hret, hrc, houts⟩ := (x64BsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_ksValid)
      (bsslKsValidCipher_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)
      (ins := #[[0x04, 0x13]]) (by decide)
    exact ⟨obs, hret, hrc.trans (by decide), houts⟩

theorem x64_bssl_hkdf_extract_sha256_witness {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "hkdf_extract_sha256_bssl_outlen"
      bsslHkdfExtract256Abi #[List.replicate 32 0, List.replicate 32 0] obs ∧
      obs.rc = 1#64 ∧
      obs.outs = #[Tls13Hash.sha256.hkdfExtract (List.replicate 32 0) (List.replicate 32 0)] :=
  (x64BsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_hkdf256)
    (bsslHkdfExtract256_native_callSpec bsslIndBudget x64BsslCert.bounds x64Bssl_bounds_len)
    (ins := #[List.replicate 32 0, List.replicate 32 0]) (by decide)

theorem x64_bssl_tls_seal_open_err_witnesses {img : RoCodeImage} (hbuilt : x64BsslBuilt img) :
    (∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_tls_seal_record"
        (bsslTlsSealErrAbi 0x17 2) #[List.replicate SSL_AEAD_CTX.sizeof 0] obs ∧
        obs.rc = -(BitVec.ofNat 64 Examples.BoringSsl.Spec.sslAdInternalError.toNat) ∧
        obs.outs = #[]) ∧
    (∃ obs, img.Returns Amd64.Native.byteSemRoRel "bssl_tls_open_record"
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
    obtain ⟨obs, hret, hpost⟩ := (x64BsslRealization hbuilt).exists_returns
      (List.mem_map_of_mem mem_nat_tlsSeal)
      (bsslTlsSealRecordErr_native_callSpec 0x17 2 bsslIndBudget x64BsslCert.bounds)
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
  · exact (x64BsslRealization hbuilt).exists_returns (List.mem_map_of_mem mem_nat_tlsOpen)
      (bsslTlsOpenDecodeErr_native_callSpec bsslIndBudget x64BsslCert.bounds)
      (ins := #[[0x17, 0x03, 0x03]]) (by decide)

/-! ## 4. ELF64 `.data.rel.ro` (`R_X86_64_64`) Emission, `readelf`, & Live Link/Exec -/

private def x64BsslElfInput? : Except String Elf64Input := do
  let lm ← Amd64.AsmV2.lowerDirectives x64Exports x64BsslCode false false
  rodataDefsToElf64Input bsslTls13NativeMod.rodata .x86_64 lm.bytes lm.labels lm.relocs [] 16 none

private def x64BsslElfInput : Elf64Input :=
  match x64BsslElfInput? with
  | .ok inp => inp
  | .error _ => { mach := .x86_64, text := ByteArray.empty, syms := [] }

private def x64BsslElfReadyBool : Bool :=
  x64BsslElfInput?.isOk &&
  x64BsslElfInput.mach == .x86_64 &&
  x64BsslElfInput.dataRelRoRelocs.any (fun r =>
    r.sym == "bssl_tls13_expect_flight" && r.kind == .x86_64Abs64) &&
  x64BsslElfInput.dataRelRoRelocs.any (fun r =>
    r.sym == "bssl_tls13_client_step" && r.kind == .x86_64Abs64) &&
  x64BsslElfInput.dataRelRoRelocs.any (fun r =>
    r.sym == "bssl_tls13_server_fin_step" && r.kind == .x86_64Abs64) &&
  (serializeElf64 x64BsslElfInput).isOk

#guard x64BsslElfReadyBool

private def findTool (envVar : String) (cands : List String) : IO (Option String) := do
  if let some fromEnv ← IO.getEnv envVar then
    let t := fromEnv.trimAscii.toString
    if !t.isEmpty then return some t
  for c in cands do
    let out ← IO.Process.output { cmd := "which", args := #[c] }
    if out.exitCode == 0 then
      return some out.stdout.trimAscii.toString
  return none

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed (rc={out.exitCode}):\n{out.stderr}\n{out.stdout}"
  return out.stdout

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def x64OsslInteropDeclsC : String := "
#include <stdint.h>
#include <string.h>
#include <openssl/ssl.h>
#include <openssl/evp.h>
#include <openssl/x509.h>
#include <openssl/rand.h>
extern uint64_t bssl_ct_memeq(const uint8_t *, const uint8_t *, uint64_t);
extern uint64_t bssl_native_expect_flight(uint8_t *);
extern uint64_t bssl_native_expect_flight_fnaddr(uint8_t *);
extern uint64_t bssl_native_expect_flight_ind(uint8_t *, uint8_t *);
extern int64_t bssl_native_hs_probe(const uint8_t *, uint8_t *, uint64_t *);
extern int32_t bssl_x509_verify_ed25519_der(const uint8_t *, size_t, const uint8_t *, uint8_t *);
extern int32_t bssl_ssl_handshake_init(uint8_t *, uint16_t, uint8_t *, size_t,
                                       const uint8_t *, size_t);
extern int32_t bssl_ssl_set_trusted_root(uint8_t *, const uint8_t *);
extern int32_t bssl_tls13_build_client_hello_rec(uint8_t *, const uint8_t *, size_t,
                                                 uint8_t *, size_t *, size_t);
extern int32_t bssl_tls13_client_recv_record(uint8_t *, const uint8_t *, size_t,
                                             uint8_t *, size_t *);
extern int32_t bssl_tls13_app_send_record(uint8_t *, const uint8_t *, size_t,
                                          uint8_t *, size_t *);
extern int32_t bssl_tls13_send_key_update(uint8_t *, uint8_t, uint8_t *, size_t *);
extern int32_t bssl_tls13_app_recv_record(uint8_t *, const uint8_t *, size_t,
                                          uint8_t *, size_t *);
extern int32_t bssl_tls13_server_init(uint8_t *, uint8_t *, size_t,
                                      uint8_t *, size_t, const uint8_t *);
extern int32_t bssl_tls13_server_step(uint8_t *, const uint8_t *, size_t,
                                      uint8_t *, size_t *);
static void wr_ptr(uint8_t *p, const void *v) { memcpy(p, &v, 8); }
static uint32_t rd_u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static void wr_u64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static size_t drain_bio(BIO *b, uint8_t *out, size_t cap) {
  size_t tot = 0;
  for (;;) {
    int p = BIO_pending(b);
    if (p <= 0) break;
    if (tot + (size_t)p > cap) return (size_t)-1;
    int r = BIO_read(b, out + tot, p);
    if (r <= 0) break;
    tot += (size_t)r;
  }
  return tot;
}
static int mk_ed25519_cert(EVP_PKEY **opk, X509 **ox, uint8_t *der, size_t *dl,
                           uint8_t seed[32], uint8_t pub[32]) {
  if (RAND_bytes(seed, 32) != 1) return 0;
  EVP_PKEY *pk = EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, NULL, seed, 32);
  size_t pl = 32;
  if (!pk || EVP_PKEY_get_raw_public_key(pk, pub, &pl) != 1 || pl != 32) return 0;
  X509 *x = X509_new();
  if (!x) return 0;
  X509_set_version(x, 2);
  ASN1_INTEGER_set(X509_get_serialNumber(x), 1);
  X509_gmtime_adj(X509_getm_notBefore(x), -60);
  X509_gmtime_adj(X509_getm_notAfter(x), 86400);
  X509_set_pubkey(x, pk);
  X509_NAME *nm = X509_get_subject_name(x);
  const unsigned char *cn = (const unsigned char *)\"bssl.test\";
  X509_NAME_add_entry_by_txt(nm, \"CN\", MBSTRING_ASC, cn, -1, -1, 0);
  X509_set_issuer_name(x, nm);
  if (X509_sign(x, pk, NULL) <= 0) return 0;
  int n = i2d_X509(x, NULL);
  if (n <= 0 || (size_t)n > 1024) return 0;
  unsigned char *dp = der;
  if (i2d_X509(x, &dp) != n) return 0;
  *dl = (size_t)n;
  uint8_t epub[32];
  if (bssl_x509_verify_ed25519_der(der, *dl, NULL, epub) != 0) return 0;
  if (bssl_x509_verify_ed25519_der(der, *dl, pub, epub) != 1) return 0;
  if (memcmp(epub, pub, 32) != 0) return 0;
  *opk = pk; *ox = x;
  return 1;
}
"

private def x64OsslInteropTestsC : String := "
static int test_qbe_cli_ossl_srv(EVP_PKEY *pk, X509 *x, const uint8_t pub[32],
                                 const char *suite, int tickets) {
  SSL_CTX *ctx = SSL_CTX_new(TLS_server_method());
  if (!ctx) return 10;
  SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION);
  SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION);
  if (SSL_CTX_set1_groups_list(ctx, \"X25519\") != 1) return 11;
  if (SSL_CTX_set_ciphersuites(ctx, suite) != 1) return 12;
  if (SSL_CTX_use_certificate(ctx, x) != 1 || SSL_CTX_use_PrivateKey(ctx, pk) != 1) return 13;
  SSL_CTX_set_num_tickets(ctx, (size_t)tickets);
  SSL *s = SSL_new(ctx);
  BIO *rb = BIO_new(BIO_s_mem()), *wb = BIO_new(BIO_s_mem());
  SSL_set_bio(s, rb, wb);
  uint8_t hs[2752], tr[4096], wk[4096], ch[1024], wire[16384], cfin[512], app[1024], pt[1024];
  memset(hs, 0, sizeof(hs));
  if (bssl_ssl_handshake_init(hs, 0x1302u, tr, sizeof(tr), NULL, 0) != 1) return 14;
  if (bssl_ssl_set_trusted_root(hs, pub) != 1) return 14;
  wr_ptr(hs + 2232, wk); wr_u64(hs + 2240, sizeof(wk));
  if (RAND_bytes(hs + 2104, 32) != 1 || RAND_bytes(hs + 2040, 32) != 1) return 15;
  size_t ch_len = 0, cfin_len = 0;
  if (bssl_tls13_build_client_hello_rec(hs, NULL, 0, ch, &ch_len, sizeof(ch)) != 1) return 16;
  BIO_write(rb, ch, (int)ch_len);
  if (SSL_accept(s) > 0) return 17;
  size_t wlen = drain_bio(wb, wire, sizeof(wire)), pos = 0;
  while (pos < wlen) {
    size_t rl = 5 + (((size_t)wire[pos + 3] << 8) | wire[pos + 4]), ol = 0;
    if (bssl_tls13_client_recv_record(hs, wire + pos, rl, cfin, &ol) < 0) return 18;
    if (ol > 0) cfin_len = ol;
    pos += rl;
  }
  if (rd_u32(hs) != 14u || cfin_len == 0) return 19;
  BIO_write(rb, cfin, (int)cfin_len);
  if (SSL_accept(s) != 1) return 20;
  wlen = drain_bio(wb, wire, sizeof(wire)); pos = 0;
  while (pos < wlen) {
    size_t rl = 5 + (((size_t)wire[pos + 3] << 8) | wire[pos + 4]), ol = 0;
    if (bssl_tls13_app_recv_record(hs, wire + pos, rl, pt, &ol) < 0) return 21;
    pos += rl;
  }
  const uint8_t m1[] = \"qbe-cli-to-ossl365\"; size_t rl = 0, pl = 0;
  if (bssl_tls13_app_send_record(hs, m1, sizeof(m1) - 1, app, &rl) != 1) return 22;
  BIO_write(rb, app, (int)rl);
  if (SSL_read(s, pt, sizeof(pt)) != (int)(sizeof(m1) - 1) ||
      memcmp(pt, m1, sizeof(m1) - 1) != 0) return 23;
  const uint8_t m2[] = \"ossl365-to-qbe-cli\";
  if (SSL_write(s, m2, (int)(sizeof(m2) - 1)) != (int)(sizeof(m2) - 1)) return 24;
  wlen = drain_bio(wb, wire, sizeof(wire));
  if (bssl_tls13_app_recv_record(hs, wire, wlen, pt, &pl) != 1 ||
      pl != sizeof(m2) - 1 || memcmp(pt, m2, pl) != 0) return 25;
  if (SSL_key_update(s, SSL_KEY_UPDATE_REQUESTED) != 1 || SSL_do_handshake(s) != 1) return 26;
  wlen = drain_bio(wb, wire, sizeof(wire)); pos = 0;
  while (pos < wlen) {
    size_t krl = 5 + (((size_t)wire[pos + 3] << 8) | wire[pos + 4]), ol = 0;
    int arc = bssl_tls13_app_recv_record(hs, wire + pos, krl, app, &ol);
    if (arc < 0) return 27;
    if (arc == 2 && ol > 0) BIO_write(rb, app, (int)ol);
    pos += krl;
  }
  const uint8_t m3[] = \"post-ku-ossl\";
  if (bssl_tls13_app_send_record(hs, m3, sizeof(m3) - 1, app, &rl) != 1) return 28;
  BIO_write(rb, app, (int)rl);
  if (SSL_read(s, pt, sizeof(pt)) != (int)(sizeof(m3) - 1) ||
      memcmp(pt, m3, sizeof(m3) - 1) != 0) return 29;
  if (SSL_write(s, m3, (int)(sizeof(m3) - 1)) != (int)(sizeof(m3) - 1)) return 30;
  wlen = drain_bio(wb, wire, sizeof(wire));
  uint8_t bad[1024]; memcpy(bad, wire, wlen); bad[wlen - 3] ^= 0x55u;
  if (bssl_tls13_app_recv_record(hs, wire, wlen, pt, &pl) != 1 ||
      pl != sizeof(m3) - 1 || memcmp(pt, m3, pl) != 0) return 31;
  if (bssl_tls13_app_recv_record(hs, bad, wlen, pt, &pl) != -20 || hs[23] != 1u) return 32;
  SSL_free(s); SSL_CTX_free(ctx);
  return 0;
}
static int test_ossl_cli_qbe_srv(X509 *x, const uint8_t *der, size_t dl,
                                 const uint8_t seed[32], const uint8_t pub[32],
                                 const char *suite, const char *grps) {
  SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
  if (!ctx) return 40;
  SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION);
  SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION);
  if (SSL_CTX_set1_groups_list(ctx, grps) != 1) return 41;
  if (SSL_CTX_set_ciphersuites(ctx, suite) != 1) return 42;
  X509_STORE_add_cert(SSL_CTX_get_cert_store(ctx), x);
  SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
  SSL *c = SSL_new(ctx);
  BIO *rb = BIO_new(BIO_s_mem()), *wb = BIO_new(BIO_s_mem());
  SSL_set_bio(c, rb, wb);
  uint8_t srv[2880], cred[80], tr[4096], wk[4096], wire[16384], out[16384], pt[1024];
  memset(cred, 0, sizeof(cred));
  wr_ptr(cred, der); wr_u64(cred + 8, (uint64_t)dl);
  memcpy(cred + 16, seed, 32); memcpy(cred + 48, pub, 32);
  if (bssl_tls13_server_init(srv, tr, sizeof(tr), wk, sizeof(wk), cred) != 1) return 43;
  if (RAND_bytes(srv + 2104, 32) != 1 || RAND_bytes(srv + 2072, 32) != 1) return 44;
  for (int rnd = 0; rnd < 4 && rd_u32(srv + 2848) != 5u; rnd++) {
    int crc = SSL_connect(c);
    size_t wlen = drain_bio(wb, wire, sizeof(wire)), pos = 0;
    while (pos < wlen) {
      size_t rl = 5 + (((size_t)wire[pos + 3] << 8) | wire[pos + 4]), ol = 0;
      int src = bssl_tls13_server_step(srv, wire + pos, rl, out, &ol);
      if (src < 0) return 45 + rnd;
      if (ol > 0) BIO_write(rb, out, (int)ol);
      pos += rl;
    }
    if (crc == 1 && rd_u32(srv + 2848) == 5u) break;
  }
  if (SSL_is_init_finished(c) != 1 || rd_u32(srv + 2848) != 5u) return 50;
  const uint8_t m1[] = \"ossl365-cli-to-qbe-srv\"; size_t rl = 0, pl = 0;
  if (SSL_write(c, m1, (int)(sizeof(m1) - 1)) != (int)(sizeof(m1) - 1)) return 51;
  size_t wlen = drain_bio(wb, wire, sizeof(wire));
  if (bssl_tls13_app_recv_record(srv, wire, wlen, pt, &pl) != 1 ||
      pl != sizeof(m1) - 1 || memcmp(pt, m1, pl) != 0) return 52;
  const uint8_t m2[] = \"qbe-srv-to-ossl365-cli\";
  if (bssl_tls13_app_send_record(srv, m2, sizeof(m2) - 1, out, &rl) != 1) return 53;
  BIO_write(rb, out, (int)rl);
  if (SSL_read(c, pt, sizeof(pt)) != (int)(sizeof(m2) - 1) ||
      memcmp(pt, m2, sizeof(m2) - 1) != 0) return 54;
  if (bssl_tls13_send_key_update(srv, 1u, out, &rl) != 1) return 55;
  BIO_write(rb, out, (int)rl);
  if (SSL_write(c, m1, (int)(sizeof(m1) - 1)) != (int)(sizeof(m1) - 1)) return 56;
  wlen = drain_bio(wb, wire, sizeof(wire));
  for (size_t p = 0; p < wlen; ) {
    size_t krl = 5 + (((size_t)wire[p + 3] << 8) | wire[p + 4]); pl = 0;
    int arc = bssl_tls13_app_recv_record(srv, wire + p, krl, pt, &pl);
    if (arc < 0) return 57;
    if (arc == 1 && (pl != sizeof(m1) - 1 || memcmp(pt, m1, pl) != 0)) return 58;
    p += krl;
  }
  uint8_t bad[1024]; memcpy(bad, out, rl); bad[rl - 3] ^= 0x33u;
  BIO_write(rb, bad, (int)rl);
  if (SSL_read(c, pt, sizeof(pt)) > 0) return 59;
  SSL_free(c); SSL_CTX_free(ctx);
  return 0;
}
"

#eval show IO Unit from do
  let elf ← match serializeElf64 x64BsslElfInput with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"serializeElf64 failed: {e}"
  let some cc ← findTool "CC" ["gcc", "clang", "cc"]
    | throw <| IO.userError "No C compiler found"
  IO.FS.withTempDir fun dir => do
    let objP := dir / "bssl_x64.o"
    IO.FS.writeBinFile objP elf
    let secOut ← runCmdChecked "readelf -SW" "readelf" #["-SW", objP.toString]
    for pat in [".rodata", ".data.rel.ro", ".rela.data.rel.ro"] do
      if !hasSub secOut pat then
        throw <| IO.userError s!"readelf -SW missing '{pat}':\n{secOut}"
    let relOut ← runCmdChecked "readelf -rW" "readelf" #["-rW", objP.toString]
    for pat in [".rela.data.rel.ro", "R_X86_64_64", "bssl_tls13_expect_flight",
        "bssl_tls13_client_step", "bssl_tls13_server_fin_step",
        "k_bssl_tls13_method__ro_bytes", "k_bssl_tls13_server_method__ro_bytes"] do
      if !hasSub relOut pat then
        throw <| IO.userError s!"readelf -rW missing '{pat}':\n{relOut}"
    let cMain :=
      "int main(void) {\n" ++
      "  uint8_t a[4] = {1,2,3,4}, b[4] = {1,2,3,4}, c[4] = {1,2,9,4};\n" ++
      "  if (bssl_ct_memeq(a, b, 4) != 1ULL) return 1;\n" ++
      "  if (bssl_ct_memeq(a, c, 4) != 0ULL) return 2;\n" ++
      "  uint8_t hs[2752], scr[2752];\n" ++
      "  memset(hs, 0, sizeof(hs)); memset(scr, 0, sizeof(scr));\n" ++
      "  if (bssl_native_expect_flight(hs) != 1ULL) return 3;\n" ++
      "  if (bssl_native_expect_flight_fnaddr(hs) != 1ULL) return 4;\n" ++
      "  if (bssl_native_expect_flight_ind(hs, scr) != 1ULL) return 5;\n" ++
      "  hs[23] = 1;\n" ++
      "  if (bssl_native_expect_flight_ind(hs, scr) != 0ULL) return 6;\n" ++
      "  uint64_t out_len = 0;\n" ++
      "  uint8_t cfg_ok[2] = {0, 14}, cfg_dead[2] = {1, 0};\n" ++
      "  memset(scr, 0, sizeof(scr));\n" ++
      "  if (bssl_native_hs_probe(cfg_ok, scr, &out_len) != 1) return 7;\n" ++
      "  memset(scr, 0, sizeof(scr));\n" ++
      "  if (bssl_native_hs_probe(cfg_dead, scr, &out_len) != -80) return 8;\n" ++
      "  EVP_PKEY *pk = NULL; X509 *x = NULL;\n" ++
      "  uint8_t der[1024], seed[32], pub[32]; size_t dl = 0;\n" ++
      "  if (!mk_ed25519_cert(&pk, &x, der, &dl, seed, pub)) return 9;\n" ++
      "  int r = test_qbe_cli_ossl_srv(pk, x, pub, \"TLS_AES_256_GCM_SHA384\", 1);\n" ++
      "  if (r != 0) return r;\n" ++
      "  r = test_qbe_cli_ossl_srv(pk, x, pub, \"TLS_AES_128_GCM_SHA256\", 0);\n" ++
      "  if (r != 0) return r;\n" ++
      "  r = test_qbe_cli_ossl_srv(pk, x, pub, \"TLS_CHACHA20_POLY1305_SHA256\", 0);\n" ++
      "  if (r != 0) return r;\n" ++
      "  r = test_ossl_cli_qbe_srv(x, der, dl, seed, pub,\n" ++
      "      \"TLS_AES_256_GCM_SHA384\", \"X25519\");\n" ++
      "  if (r != 0) return r;\n" ++
      "  r = test_ossl_cli_qbe_srv(x, der, dl, seed, pub,\n" ++
      "      \"TLS_AES_128_GCM_SHA256\", \"P-256:X25519\");\n" ++
      "  if (r != 0) return r;\n" ++
      "  r = test_ossl_cli_qbe_srv(x, der, dl, seed, pub,\n" ++
      "      \"TLS_CHACHA20_POLY1305_SHA256\", \"X25519\");\n" ++
      "  if (r != 0) return r;\n" ++
      "  X509_free(x); EVP_PKEY_free(pk);\n" ++
      "  return 0;\n" ++
      "}\n"
    let cP := dir / "bssl_drv.c"
    IO.FS.writeFile cP (x64OsslInteropDeclsC ++ x64OsslInteropTestsC ++ cMain)
    for (tag, pieFlags) in [("nopie", #["-no-pie"]), ("pie", #["-fPIE", "-pie"])] do
      let exeP := dir / s!"bssl_{tag}"
      let _ ← runCmdChecked s!"link ({tag})" cc
        (pieFlags ++ #["-O2", cP.toString, objP.toString, "-lssl", "-lcrypto", "-o",
          exeP.toString])
      let dynOut ← runCmdChecked s!"readelf -d ({tag})" "readelf" #["-d", exeP.toString]
      if hasSub dynOut "TEXTREL" then
        throw <| IO.userError s!"unexpected TEXTREL in {tag}:\n{dynOut}"
      let phOut ← runCmdChecked s!"readelf -lW ({tag})" "readelf" #["-lW", exeP.toString]
      if hasSub phOut "RWE" then
        throw <| IO.userError s!"unexpected RWE stack in {tag}:\n{phOut}"
      let _ ← runCmdChecked s!"exec ({tag})" exeP.toString #[]

/-! ## 5. Native x86-64 Constant-Time `ctCheckProgInd` Verification -/

cpp0_rodata! (wf := true, real_fnptr := true) bsslx64ct "
#include <stdint.h>
using ExpectFn = uint64_t (*)(uint64_t);
extern \"C\" uint64_t bssl_ct_expect_leaf(uint64_t secret_dead) {
  return secret_dead ^ 1ULL;
}
extern \"C\" uint64_t bssl_ct_expect_dispatch(uint64_t secret_dead, ExpectFn pub_fn) {
  return pub_fn(secret_dead);
}
"

private def ctCtx : CompileCtx := CompileCtx.roInd [] [] ["bssl_ct_expect_leaf"] 256

private def x64CtHints : List x64Isa.Hints :=
  by_elab
    let hs := bsslx64ct_module.fns.map fun f => Spill.hints x64Isa f []
    return Lean.toExpr hs

private def x64CtCode : List Kraken.X64.Directive :=
  by_elab
    match compileModuleGenDirectAux ctCtx x64Isa x64Isa.frame.raBytes [] [] 0
        bsslx64ct_module.fns x64CtHints with
    | .ok p => return Lean.toExpr p.1
    | .error e => throwError "x64CtCode failed: {e}"

private noncomputable def entrySecRdiPubRsi : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .pub | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec, flags := .sec, slots := [(0, .retAddr)] }

private noncomputable def entrySecAllCallee : CtEnv :=
  { gpr := fun | .rsp => .spRel 0 | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => .pub | _ => .sec
    zmm := fun _ => .sec, flags := .sec, slots := [(0, .retAddr)] }

private noncomputable def entrySecRdiSecRsi : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .sec | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec, flags := .sec, slots := [(0, .retAddr)] }

private noncomputable def ctLeafSpecX64 : CtFnSpec :=
  { name := "bssl_ct_expect_leaf", entryEnv := entrySecAllCallee, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def ctDispSpecX64 : CtFnSpec :=
  { name := "bssl_ct_expect_dispatch", entryEnv := entrySecRdiPubRsi,
    postEnv := CtEnv.sysvPostEnv, inv := [], frameBound := 64,
    indTargets := ["bssl_ct_expect_leaf"] }

private noncomputable def ctDispSecSpecX64 : CtFnSpec :=
  { ctDispSpecX64 with entryEnv := entrySecRdiSecRsi }

theorem x64_bssl_ct_callInd_accepted :
    ctCheckProgInd [] [ctLeafSpecX64, ctDispSpecX64] x64CtCode = true := by
  t_kernel_rfl

theorem x64_bssl_ct_sec_callInd_rejected :
    ctCheckProgInd [] [ctLeafSpecX64, ctDispSecSpecX64] x64CtCode = false := by
  t_kernel_rfl

#assert_std3 x64_bssl_relro_props
#assert_std3 x64Bssl_abiClean
#assert_std3 x64Bssl_noBareRel
#assert_std3 x64_bssl_ct_memeq_spec
#assert_std3 x64_bssl_expect_flight_spec
#assert_std3 x64_bssl_expect_flight_fnaddr_spec
#assert_std3 x64_bssl_expect_flight_ind_spec
#assert_std3 x64_bssl_hs_probe_spec
#assert_std3 x64_bssl_hs_probe_live_done
#assert_std3 x64_bssl_hs_probe_dead_absorbs
#assert_std3 x64_bssl_memzero_u8_spec
#assert_std3 x64_bssl_ct_zero_mask_spec
#assert_std3 x64_bssl_rec_build_nonce_spec
#assert_std3 x64_bssl_ks_valid_cipher_spec
#assert_std3 x64_bssl_hkdf_extract_sha256_spec
#assert_std3 x64_bssl_tls_seal_record_err_spec
#assert_std3 x64_bssl_tls_open_decode_err_spec
#assert_std3 x64_bssl_memzero_u8_witness
#assert_std3 x64_bssl_ct_zero_mask_witnesses
#assert_std3 x64_bssl_rec_build_nonce_witness
#assert_std3 x64_bssl_ks_valid_cipher_witnesses
#assert_std3 x64_bssl_hkdf_extract_sha256_witness
#assert_std3 x64_bssl_tls_seal_open_err_witnesses
#assert_std3 x64_bssl_ct_callInd_accepted
#assert_std3 x64_bssl_ct_sec_callInd_rejected

end LeanQbeTest.T.BoringSslM3FidX64Test
