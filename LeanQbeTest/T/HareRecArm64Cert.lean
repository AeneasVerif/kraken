/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbeTest.T.HareRecFixture
import LeanQbeTest.T.HareRecCertCommon
import LeanQbe.T.MainCertScc
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.HareRecFixture

/-!
# Closed Host-Free AAPCS64 AArch64 `byteSem` Certificates for Recursive `.ha` Modules

Single-architecture AArch64 helper (`0` X64/Amd64 imports, private `Arm64` boundary so
`HareRecDualArchTest` simultaneously composes x86-64 & AArch64 `byteSem` with zero `_root_.Host`
collision, `<= std3`, `0` sorry, `0` unsafe):
1. Self-recursive `.ha` `surfFactMod` (`fact(n)`) via `compile_linked_budget_scc!` →
   `arm64_image_check` → `abiClean` → `noLitAddrProg` → `arm64Machine.linkedCertScc_native_spec`
   → `Arm64.Native.spec_byteSem_of_pinned` → `CodeImage.Spec` & `CodeImage.Returns`.
2. Mutually recursive `.ha` `surfEvenOddMod` (`is_even(n)` / `is_odd(n)`) through the identical
   closed host-free AArch64 `byteSem` pipeline.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareRecArm64Cert

open LeanQbe.T (Ty Tup TRel Sym Fn BudgetFn BudgetModule Env LinkedCertScc Chunk i64
  legalEnv budgetBound)
open LeanQbe.T.Native
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Frontend.Hare
open LeanQbeTest.T.HareRecFixture
open LeanQbeTest.T.HareRecCertCommon

-- Arch-isolation guard: zero X64 / Amd64 imports
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "HareRecArm64Cert leaked X64/Amd64 imports: {x64.toList}"

/-! ## 1. Opaque Host-Free AArch64 `byteSem` Handle -/

/-- Host-free AAPCS64 AArch64 byte-fetching machine semantics (`Arm64.Native.byteSem`), kept opaque
across module boundaries so x86-64 & AArch64 compose in one downstream module. -/
public def arm64ByteSem : NativeSem := byteSem

public theorem arm64ByteSem_arch : arm64ByteSem.arch = .aarch64 := by
  unfold arm64ByteSem
  rfl

/-! ## 2. Self-Recursive `.ha` `fact`: `compile_linked_budget_scc!` + `arm64_image_check` -/

open scoped LeanQbe.T in
compile_linked_budget_scc! factArm64Cert armTarget armLayout armLegalTarget
  armLabelClean surfFactBudgetMod 1 (maxBound := 2048)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check factArm64Img := factArm64Cert.code exports ["fact"]

/-- Public Nat-literal AAPCS64 AArch64 machine-code image for recursive `.ha` `fact`. -/
public def factArm64CodeImage : CodeImage := factArm64Img.image

private theorem factArm64_abiClean : abiClean factArm64Cert.code = true := by
  t_kernel_rfl

private theorem factArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + factArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf factArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private theorem factArm64_cert_sem (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    (m : Mem 64) :
    factArm64Cert.sem (fun _ _ _ _ _ _ _ => False) "fact" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = factBV n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) :=
  fact_cert_sem_generic factArm64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ n hbound m

private theorem factArm64_pinned_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    factArm64Img.image.Spec (pinnedSem (imageHostOf factArm64Img.core)) (u64Dom1 n)
      "fact" (u64Abi1 n) (fun _ obs => obs.rc = factBV n.toNat) := by
  have himg : ImageOk factArm64Img.image ["fact"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat factArm64Img.core)
  have hent := himg.entry_ok "fact" List.mem_cons_self
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + factArm64Img.image.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt; change 0x400000 + factArm64Img.image.text.size < 2 ^ 64; omega
  have hwfImg : factArm64Img.image.WellFormed
      (pinnedSem (imageHostOf factArm64Img.core)) "fact" (u64Abi1 n) :=
    ⟨(arm64LoadedOk ArmXmlKrakenDecodeRel).arch_eq (factArm64Img.hosts _ hfit0).2, hent,
      u64Abi1_scratchWellFormed n⟩
  exact u64Budget_pinned_spec (M := arm64Machine)
    (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    factArm64Cert factArm64Img.image ["fact"] himg
    (fun base hfit => ⟨(factArm64Img.hosts base hfit).2, (factArm64Img.hosts base hfit).1⟩)
    surfFactBudgetMod_fns_wf (surfFactBudgetMod.toModule.fns[0]'(by decide))
    (List.getElem_mem _) List.mem_cons_self rfl rfl rfl n (factBV n.toNat) hwfImg
    (factArm64_cert_sem n.toBitVec (by simpa using hbound))

/-- **Closed Host-Free AAPCS64 AArch64 `byteSem` Spec for Recursive `.ha` `fact`**
(`∀ n`, `64 + 64n ≤ 2048`). -/
public theorem fact_arm64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    factArm64CodeImage.Spec arm64ByteSem (u64Dom1 n)
      "fact" (u64Abi1 n) (fun _ obs => obs.rc = factBV n.toNat) := by
  have himg : ImageOk factArm64Img.image ["fact"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat factArm64Img.core)
  exact spec_byteSem_of_pinned himg.size_lt factArm64_noLitAddr (factArm64_pinned_spec n hbound)

/-- **Closed Host-Free AAPCS64 AArch64 `byteSem` Return Witness for Recursive `.ha`
`fact(6) = 720`**. -/
public theorem fact6_arm64_byteSem_returns :
    ∃ obs, factArm64CodeImage.Returns arm64ByteSem "fact" (u64Abi1 6) #[] obs ∧
      obs.rc = 720#64 := by
  obtain ⟨obs, hret, hrc⟩ :=
    CodeImage.exists_returns_of_spec (fact_arm64_byteSem_spec 6 (by decide)) (u64Dom1_empty 6)
  exact ⟨obs, hret, hrc⟩

/-! ## 3. Mutually Recursive `.ha` `is_even`/`is_odd`: Budget SCC + `arm64_image_check` -/

open scoped LeanQbe.T in
compile_linked_budget_scc! evenOddArm64Cert armTarget armLayout armLegalTarget
  armLabelClean surfEvenOddBudgetMod 2 (maxBound := 2048)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check evenOddArm64Img := evenOddArm64Cert.code exports ["is_even", "is_odd"]

/-- Public Nat-literal AAPCS64 AArch64 machine-code image for mutually recursive `.ha`
`is_even`/`is_odd`. -/
public def evenOddArm64CodeImage : CodeImage := evenOddArm64Img.image

private theorem evenOddArm64_abiClean : abiClean evenOddArm64Cert.code = true := by
  t_kernel_rfl

private theorem evenOddArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + evenOddArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf evenOddArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private theorem evenOddArm64_cert_sem_even (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    (m : Mem 64) :
    evenOddArm64Cert.sem (fun _ _ _ _ _ _ _ => False) "is_even" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = evenU64 n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) :=
  evenOdd_cert_sem_even_generic evenOddArm64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
    n hbound m

private theorem evenOddArm64_cert_sem_odd (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    (m : Mem 64) :
    evenOddArm64Cert.sem (fun _ _ _ _ _ _ _ => False) "is_odd" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = oddU64 n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) :=
  evenOdd_cert_sem_odd_generic evenOddArm64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
    n hbound m

private theorem evenOddArm64_pinned_spec_aux (fnT : Fn)
    (hfnMem : fnT ∈ surfEvenOddBudgetMod.toModule.fns)
    (hmemExp : fnT.name ∈ ["is_even", "is_odd"])
    (has : fnT.as = [i64]) (hrs : fnT.rs = [i64])
    (n : UInt64) (expected : BitVec 64)
    (hsem : ∀ m,
      evenOddArm64Cert.sem (fun _ _ _ _ _ _ _ => False) fnT.name [i64] [i64]
        (n.toBitVec, ()) m
        (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = expected ∧ m' = m)
        (abortToXPost (fun _ _ => False))) :
    evenOddArm64Img.image.Spec (pinnedSem (imageHostOf evenOddArm64Img.core)) (u64Dom1 n)
      fnT.name (u64Abi1 n) (fun _ obs => obs.rc = expected) := by
  have himg : ImageOk evenOddArm64Img.image ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat evenOddArm64Img.core)
  have hent := himg.entry_ok fnT.name hmemExp
  have hfit0 :
      (0x400000 : Int64).toUInt64.toNat + evenOddArm64Img.image.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt
    change 0x400000 + evenOddArm64Img.image.text.size < 2 ^ 64; omega
  have hwfImg : evenOddArm64Img.image.WellFormed
      (pinnedSem (imageHostOf evenOddArm64Img.core)) fnT.name (u64Abi1 n) :=
    ⟨(arm64LoadedOk ArmXmlKrakenDecodeRel).arch_eq (evenOddArm64Img.hosts _ hfit0).2, hent,
      u64Abi1_scratchWellFormed n⟩
  exact u64Budget_pinned_spec (M := arm64Machine)
    (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    evenOddArm64Cert evenOddArm64Img.image ["is_even", "is_odd"] himg
    (fun base hfit => ⟨(evenOddArm64Img.hosts base hfit).2, (evenOddArm64Img.hosts base hfit).1⟩)
    surfEvenOddBudgetMod_fns_wf fnT hfnMem hmemExp has hrs rfl n expected hwfImg hsem

/-- **Closed Host-Free AAPCS64 AArch64 `byteSem` Spec for Mutually Recursive `.ha` `is_even`**. -/
public theorem even_arm64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddArm64CodeImage.Spec arm64ByteSem (u64Dom1 n)
      "is_even" (u64Abi1 n) (fun _ obs => obs.rc = evenU64 n.toNat) := by
  have himg : ImageOk evenOddArm64Img.image ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat evenOddArm64Img.core)
  exact spec_byteSem_of_pinned himg.size_lt evenOddArm64_noLitAddr
    (evenOddArm64_pinned_spec_aux (surfEvenOddBudgetMod.toModule.fns[0]'(by decide))
      (List.getElem_mem _) List.mem_cons_self rfl rfl
      n (evenU64 n.toNat) (evenOddArm64_cert_sem_even n.toBitVec (by simpa using hbound)))

/-- **Closed Host-Free AAPCS64 AArch64 `byteSem` Spec for Mutually Recursive `.ha` `is_odd`**. -/
public theorem odd_arm64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddArm64CodeImage.Spec arm64ByteSem (u64Dom1 n)
      "is_odd" (u64Abi1 n) (fun _ obs => obs.rc = oddU64 n.toNat) := by
  have himg : ImageOk evenOddArm64Img.image ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat evenOddArm64Img.core)
  exact spec_byteSem_of_pinned himg.size_lt evenOddArm64_noLitAddr
    (evenOddArm64_pinned_spec_aux (surfEvenOddBudgetMod.toModule.fns[1]'(by decide))
      (List.getElem_mem _) (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl
      n (oddU64 n.toNat) (evenOddArm64_cert_sem_odd n.toBitVec (by simpa using hbound)))

public theorem even6_arm64_byteSem_returns :
    ∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_even" (u64Abi1 6) #[] obs ∧
      obs.rc = 1#64 := by
  obtain ⟨obs, hret, hrc⟩ :=
    CodeImage.exists_returns_of_spec (even_arm64_byteSem_spec 6 (by decide)) (u64Dom1_empty 6)
  exact ⟨obs, hret, hrc⟩

public theorem even5_arm64_byteSem_returns :
    ∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_even" (u64Abi1 5) #[] obs ∧
      obs.rc = 0#64 := by
  obtain ⟨obs, hret, hrc⟩ :=
    CodeImage.exists_returns_of_spec (even_arm64_byteSem_spec 5 (by decide)) (u64Dom1_empty 5)
  exact ⟨obs, hret, hrc⟩

public theorem odd5_arm64_byteSem_returns :
    ∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_odd" (u64Abi1 5) #[] obs ∧
      obs.rc = 1#64 := by
  obtain ⟨obs, hret, hrc⟩ :=
    CodeImage.exists_returns_of_spec (odd_arm64_byteSem_spec 5 (by decide)) (u64Dom1_empty 5)
  exact ⟨obs, hret, hrc⟩

#assert_std3 LeanQbeTest.T.HareRecArm64Cert.arm64ByteSem
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.factArm64CodeImage
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.evenOddArm64CodeImage
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.factArm64_abiClean
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.factArm64_noLitAddr
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.fact_arm64_byteSem_spec
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.fact6_arm64_byteSem_returns
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.evenOddArm64_abiClean
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.evenOddArm64_noLitAddr
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.even_arm64_byteSem_spec
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.odd_arm64_byteSem_spec
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.even6_arm64_byteSem_returns
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.even5_arm64_byteSem_returns
#assert_std3 LeanQbeTest.T.HareRecArm64Cert.odd5_arm64_byteSem_returns

end LeanQbeTest.T.HareRecArm64Cert
