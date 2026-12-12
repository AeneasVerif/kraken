/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbeTest.T.HareRecFixture
import LeanQbeTest.T.HareRecCertCommon
import LeanQbe.T.MainCertScc
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.HareRecFixture

/-!
# Closed Host-Free SysV x86-64 `byteSem` Certificates for Recursive `.ha` Modules

Single-architecture x86-64 helper (`0` Arm64/AArch64 imports, private `Amd64` boundary so
`HareRecDualArchTest` simultaneously composes x86-64 & AArch64 `byteSem` with zero `_root_.Host`
collision, `<= std3`, `0` sorry, `0` unsafe):
1. Self-recursive `.ha` `surfFactMod` (`fact(n)`) via `compile_linked_budget_scc!` →
   `x64_native_image` → `abiClean` → `noBareRelLabelProg` → `x64Machine.linkedCertScc_native_spec`
   → `Amd64.Native.spec_byteSem_of_pinned` → `CodeImage.Spec` & `CodeImage.Returns`.
2. Mutually recursive `.ha` `surfEvenOddMod` (`is_even(n)` / `is_odd(n)`) through the identical
   closed host-free x86-64 `byteSem` pipeline.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareRecX64Cert

open LeanQbe.T (Ty Tup TRel Sym Fn BudgetFn BudgetModule Env LinkedCertScc Chunk i64
  legalEnv budgetBound)
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Frontend.Hare
open LeanQbeTest.T.HareRecFixture
open LeanQbeTest.T.HareRecCertCommon

-- Arch-isolation guard: zero Arm64 / AArch64 imports
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arm := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arm.isEmpty then
    throwError "HareRecX64Cert leaked Arm64 imports: {arm.toList}"

/-! ## 1. Opaque Host-Free x86-64 `byteSem` Handle -/

/-- Host-free SysV x86-64 byte-fetching machine semantics (`Amd64.Native.byteSem`), kept opaque
across module boundaries so x86-64 & AArch64 compose in one downstream module. -/
public def x64ByteSem : NativeSem := byteSem

public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem
  rfl

/-! ## 2. Self-Recursive `.ha` `fact`: `compile_linked_budget_scc!` + `x64_native_image` -/

open scoped LeanQbe.T in
compile_linked_budget_scc! factX64Cert x64Target x64Layout x64LegalTarget
  x64LabelClean surfFactBudgetMod 1 (maxBound := 2048)

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image factX64Img := factX64Cert.code exports ["fact"]

/-- Public Nat-literal SysV x86-64 machine-code image for recursive `.ha` `fact`. -/
public def factX64CodeImage : CodeImage := factX64Img

private theorem factX64_abiClean : abiClean factX64Cert.code = true := by
  t_kernel_rfl

private theorem factX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + factX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (factX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck factX64Img.check base).prog = true
  rw [(checkImage_loaded factX64Img.check base hfit).1]
  t_kernel_rfl

private theorem factX64_cert_sem (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    (m : Mem 64) :
    factX64Cert.sem (fun _ _ _ _ _ _ _ => False) "fact" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = factBV n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) :=
  fact_cert_sem_generic factX64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ n hbound m

private theorem factX64_pinned_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    factX64Img.Spec (pinnedSem factX64Img.hostOf) (u64Dom1 n)
      "fact" (u64Abi1 n) (fun _ obs => obs.rc = factBV n.toNat) := by
  have himg : ImageOk factX64Img ["fact"] := ImageOk.of_checkValidNat factX64Img.valid
  have hent := himg.entry_ok "fact" List.mem_cons_self
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + factX64Img.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt; change 0x400000 + factX64Img.text.size < 2 ^ 64; omega
  have hwfImg : factX64Img.WellFormed (pinnedSem factX64Img.hostOf) "fact" (u64Abi1 n) :=
    ⟨(x64LoadedOk XedKrakenDecodeRel).arch_eq (factX64Img.loaded _ hfit0).2, hent,
      u64Abi1_scratchWellFormed n⟩
  exact u64Budget_pinned_spec (M := x64Machine) (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    factX64Cert factX64Img ["fact"] himg
    (fun base hfit => ⟨(factX64Img.loaded base hfit).2, (factX64Img.loaded base hfit).1⟩)
    surfFactBudgetMod_fns_wf (surfFactBudgetMod.toModule.fns[0]'(by decide))
    (List.getElem_mem _) List.mem_cons_self rfl rfl rfl n (factBV n.toNat) hwfImg
    (factX64_cert_sem n.toBitVec (by simpa using hbound))

/-- **Closed Host-Free SysV x86-64 `byteSem` Spec for Recursive `.ha` `fact`**
(`∀ n`, `64 + 64n ≤ 2048`). -/
public theorem fact_x64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    factX64CodeImage.Spec x64ByteSem (u64Dom1 n)
      "fact" (u64Abi1 n) (fun _ obs => obs.rc = factBV n.toNat) := by
  have himg : ImageOk factX64Img ["fact"] := ImageOk.of_checkValidNat factX64Img.valid
  exact spec_byteSem_of_pinned himg.size_lt factX64_noBareRelLabel (factX64_pinned_spec n hbound)

/-- **Closed Host-Free SysV x86-64 `byteSem` Return Witness for Recursive `.ha`
`fact(6) = 720`**. -/
public theorem fact6_x64_byteSem_returns :
    ∃ obs, factX64CodeImage.Returns x64ByteSem "fact" (u64Abi1 6) #[] obs ∧
      obs.rc = 720#64 := by
  obtain ⟨obs, hret, hrc⟩ :=
    CodeImage.exists_returns_of_spec (fact_x64_byteSem_spec 6 (by decide)) (u64Dom1_empty 6)
  exact ⟨obs, hret, hrc⟩

/-! ## 3. Mutually Recursive `.ha` `is_even`/`is_odd`: Budget SCC + `x64_native_image` -/

open scoped LeanQbe.T in
compile_linked_budget_scc! evenOddX64Cert x64Target x64Layout x64LegalTarget
  x64LabelClean surfEvenOddBudgetMod 2 (maxBound := 2048)

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image evenOddX64Img := evenOddX64Cert.code exports ["is_even", "is_odd"]

/-- Public Nat-literal SysV x86-64 machine-code image for mutually recursive `.ha`
`is_even`/`is_odd`. -/
public def evenOddX64CodeImage : CodeImage := evenOddX64Img

private theorem evenOddX64_abiClean : abiClean evenOddX64Cert.code = true := by
  t_kernel_rfl

private theorem evenOddX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + evenOddX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (evenOddX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck evenOddX64Img.check base).prog = true
  rw [(checkImage_loaded evenOddX64Img.check base hfit).1]
  t_kernel_rfl

private theorem evenOddX64_cert_sem_even (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    (m : Mem 64) :
    evenOddX64Cert.sem (fun _ _ _ _ _ _ _ => False) "is_even" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = evenU64 n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) :=
  evenOdd_cert_sem_even_generic evenOddX64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ n hbound m

private theorem evenOddX64_cert_sem_odd (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    (m : Mem 64) :
    evenOddX64Cert.sem (fun _ _ _ _ _ _ _ => False) "is_odd" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = oddU64 n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) :=
  evenOdd_cert_sem_odd_generic evenOddX64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ n hbound m

private theorem evenOddX64_pinned_spec_aux (fnT : Fn)
    (hfnMem : fnT ∈ surfEvenOddBudgetMod.toModule.fns)
    (hmemExp : fnT.name ∈ ["is_even", "is_odd"])
    (has : fnT.as = [i64]) (hrs : fnT.rs = [i64])
    (n : UInt64) (expected : BitVec 64)
    (hsem : ∀ m,
      evenOddX64Cert.sem (fun _ _ _ _ _ _ _ => False) fnT.name [i64] [i64]
        (n.toBitVec, ()) m
        (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = expected ∧ m' = m)
        (abortToXPost (fun _ _ => False))) :
    evenOddX64Img.Spec (pinnedSem evenOddX64Img.hostOf) (u64Dom1 n)
      fnT.name (u64Abi1 n) (fun _ obs => obs.rc = expected) := by
  have himg : ImageOk evenOddX64Img ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat evenOddX64Img.valid
  have hent := himg.entry_ok fnT.name hmemExp
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + evenOddX64Img.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt; change 0x400000 + evenOddX64Img.text.size < 2 ^ 64; omega
  have hwfImg : evenOddX64Img.WellFormed (pinnedSem evenOddX64Img.hostOf) fnT.name (u64Abi1 n) :=
    ⟨(x64LoadedOk XedKrakenDecodeRel).arch_eq (evenOddX64Img.loaded _ hfit0).2, hent,
      u64Abi1_scratchWellFormed n⟩
  exact u64Budget_pinned_spec (M := x64Machine) (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    evenOddX64Cert evenOddX64Img ["is_even", "is_odd"] himg
    (fun base hfit => ⟨(evenOddX64Img.loaded base hfit).2, (evenOddX64Img.loaded base hfit).1⟩)
    surfEvenOddBudgetMod_fns_wf fnT hfnMem hmemExp has hrs rfl n expected hwfImg hsem

/-- **Closed Host-Free SysV x86-64 `byteSem` Spec for Mutually Recursive `.ha` `is_even`**. -/
public theorem even_x64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddX64CodeImage.Spec x64ByteSem (u64Dom1 n)
      "is_even" (u64Abi1 n) (fun _ obs => obs.rc = evenU64 n.toNat) := by
  have himg : ImageOk evenOddX64Img ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat evenOddX64Img.valid
  exact spec_byteSem_of_pinned himg.size_lt evenOddX64_noBareRelLabel
    (evenOddX64_pinned_spec_aux (surfEvenOddBudgetMod.toModule.fns[0]'(by decide))
      (List.getElem_mem _) List.mem_cons_self rfl rfl
      n (evenU64 n.toNat) (evenOddX64_cert_sem_even n.toBitVec (by simpa using hbound)))

/-- **Closed Host-Free SysV x86-64 `byteSem` Spec for Mutually Recursive `.ha` `is_odd`**. -/
public theorem odd_x64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddX64CodeImage.Spec x64ByteSem (u64Dom1 n)
      "is_odd" (u64Abi1 n) (fun _ obs => obs.rc = oddU64 n.toNat) := by
  have himg : ImageOk evenOddX64Img ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat evenOddX64Img.valid
  exact spec_byteSem_of_pinned himg.size_lt evenOddX64_noBareRelLabel
    (evenOddX64_pinned_spec_aux (surfEvenOddBudgetMod.toModule.fns[1]'(by decide))
      (List.getElem_mem _) (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl
      n (oddU64 n.toNat) (evenOddX64_cert_sem_odd n.toBitVec (by simpa using hbound)))

public theorem even6_x64_byteSem_returns :
    ∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_even" (u64Abi1 6) #[] obs ∧
      obs.rc = 1#64 := by
  obtain ⟨obs, hret, hrc⟩ :=
    CodeImage.exists_returns_of_spec (even_x64_byteSem_spec 6 (by decide)) (u64Dom1_empty 6)
  exact ⟨obs, hret, hrc⟩

public theorem even5_x64_byteSem_returns :
    ∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_even" (u64Abi1 5) #[] obs ∧
      obs.rc = 0#64 := by
  obtain ⟨obs, hret, hrc⟩ :=
    CodeImage.exists_returns_of_spec (even_x64_byteSem_spec 5 (by decide)) (u64Dom1_empty 5)
  exact ⟨obs, hret, hrc⟩

public theorem odd5_x64_byteSem_returns :
    ∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_odd" (u64Abi1 5) #[] obs ∧
      obs.rc = 1#64 := by
  obtain ⟨obs, hret, hrc⟩ :=
    CodeImage.exists_returns_of_spec (odd_x64_byteSem_spec 5 (by decide)) (u64Dom1_empty 5)
  exact ⟨obs, hret, hrc⟩

#assert_std3 LeanQbeTest.T.HareRecX64Cert.x64ByteSem
#assert_std3 LeanQbeTest.T.HareRecX64Cert.factX64CodeImage
#assert_std3 LeanQbeTest.T.HareRecX64Cert.evenOddX64CodeImage
#assert_std3 LeanQbeTest.T.HareRecX64Cert.factX64_abiClean
#assert_std3 LeanQbeTest.T.HareRecX64Cert.factX64_noBareRelLabel
#assert_std3 LeanQbeTest.T.HareRecX64Cert.fact_x64_byteSem_spec
#assert_std3 LeanQbeTest.T.HareRecX64Cert.fact6_x64_byteSem_returns
#assert_std3 LeanQbeTest.T.HareRecX64Cert.evenOddX64_abiClean
#assert_std3 LeanQbeTest.T.HareRecX64Cert.evenOddX64_noBareRelLabel
#assert_std3 LeanQbeTest.T.HareRecX64Cert.even_x64_byteSem_spec
#assert_std3 LeanQbeTest.T.HareRecX64Cert.odd_x64_byteSem_spec
#assert_std3 LeanQbeTest.T.HareRecX64Cert.even6_x64_byteSem_returns
#assert_std3 LeanQbeTest.T.HareRecX64Cert.even5_x64_byteSem_returns
#assert_std3 LeanQbeTest.T.HareRecX64Cert.odd5_x64_byteSem_returns

end LeanQbeTest.T.HareRecX64Cert
