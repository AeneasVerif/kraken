/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbeTest.T.HareRecFixture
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
      (abortToXPost (fun _ _ => False)) := by
  have hcr : ∃ ext bfs hints maxB expB cbr,
      factArm64Cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
      bfs = surfFactBudgetMod.fns ∧ maxB = 2048 ∧ expB = [] :=
    ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
  rcases hcr with ⟨ext, bfs, hints, maxB, expB, cbr, hchunks, hbfs, hmaxB, hexpB⟩
  dsimp only [LinkedCertScc.sem]
  rw [hchunks]
  change (Chunk.recBudgetSCC ext bfs hints maxB expB cbr).sem [] (fun _ _ _ _ _ _ _ => False)
    "fact" [i64] [i64] (n, ()) m _ _
  let bfFact : BudgetFn := surfFactBudgetMod.fns[0]'(by decide)
  have hmem : bfFact ∈ bfs := by rw [hbfs]; exact List.getElem_mem _
  have hsb : 64 + n.toNat * 64 ≤ budgetBound expB maxB bfFact.toFn.name := by
    rw [hexpB, hmaxB]; exact hbound
  refine LinkedCertScc.recBudgetChunk_sem_of_budgetSemScc cbr hmem hsb ?_
  rw [hbfs]
  have hExps := surfFactMod_toT_budgetSemScc
  rcases hExps with _ | ⟨hFactOk, _⟩
  have hrel : ValRelList [.u64] (n, ()) (n, ()) := ⟨rfl, trivial⟩
  exact hFactOk n.toNat (64 + n.toNat * 64) (by omega)
    (n, ()) (n, ()) m (fun v m' => v = factBV n.toNat ∧ m' = m) (fun _ _ => False) hrel
    ⟨Nat.le_refl _, rfl, rfl⟩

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
  let fnFact : Fn := surfFactBudgetMod.toModule.fns[0]'(by decide)
  have hfnMem : fnFact ∈ surfFactBudgetMod.toModule.fns := List.getElem_mem _
  have hboundLe : factArm64Cert.bound fnFact.name ≤ maxNativeStack :=
    Nat.le_trans (factArm64Cert.bound_le_max _) (by unfold maxNativeStack; omega)
  refine arm64Machine.linkedCertScc_native_spec (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    factArm64Cert
    (fun base hfit => ⟨(factArm64Img.hosts base hfit).2, (factArm64Img.hosts base hfit).1⟩)
    surfFactBudgetMod_fns_wf hfnMem hboundLe (by unfold maxNativeStack; omega)
    hwfImg (fun _ hdom => u64Abi1_wellFormed_of_dom n hdom)
    (fun _ hdom => conformingCall_of_dom arm64Machine himg.size_lt hent (Nat.zero_le _) hdom)
    rfl ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m _
  have hargs : armTarget.ArgsIn (as := [i64]) (n.toBitVec, ()) s := by
    simpa [u64Abi1, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg] using
      hconf.argsIn_nativeArgs (u64Abi1_scratchWellFormed n)
  refine ⟨(n.toBitVec, ()), hargs, [i64], [i64], rfl, rfl, (n.toBitVec, ()),
    fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = factBV n.toNat ∧ m' = m,
    abortToXPost (fun _ _ => False),
    rfl, ?_,
    fun _ _ _ _ ⟨_, _, _, _, _, _, _, hF⟩ => hF.elim,
    ⟨rfl, rfl, rfl, factArm64_cert_sem n.toBitVec (by simpa using hbound) m⟩⟩
  rintro ⟨rv, ⟨⟩⟩ m' ⟨⟨v, ⟨⟩⟩, h1, w, hw, hwfv, _⟩
  have hrv : rv = factBV n.toNat := by
    have h1' : v = rv := (Prod.ext_iff.mp h1).1
    have hw' : v = w := hw
    exact h1'.symm.trans (hw'.trans hwfv)
  exact ⟨rv, #[], rfl, ArenaReadsOuts.empty, hrv⟩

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
      (abortToXPost (fun _ _ => False)) := by
  have hcr : ∃ ext bfs hints maxB expB cbr,
      evenOddArm64Cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
      bfs = surfEvenOddBudgetMod.fns ∧ maxB = 2048 ∧ expB = [] :=
    ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
  rcases hcr with ⟨ext, bfs, hints, maxB, expB, cbr, hchunks, hbfs, hmaxB, hexpB⟩
  dsimp only [LinkedCertScc.sem]
  rw [hchunks]
  change (Chunk.recBudgetSCC ext bfs hints maxB expB cbr).sem [] (fun _ _ _ _ _ _ _ => False)
    "is_even" [i64] [i64] (n, ()) m _ _
  let bfEven : BudgetFn := surfEvenOddBudgetMod.fns[0]'(by decide)
  have hmem : bfEven ∈ bfs := by rw [hbfs]; exact List.getElem_mem _
  have hsb : 64 + n.toNat * 64 ≤ budgetBound expB maxB bfEven.toFn.name := by
    rw [hexpB, hmaxB]; exact hbound
  refine LinkedCertScc.recBudgetChunk_sem_of_budgetSemScc cbr hmem hsb ?_
  rw [hbfs]
  have hExps := surfEvenOddMod_toT_budgetSemScc
  rcases hExps with _ | ⟨hEvenOk, _⟩
  have hrel : ValRelList [.u64] (n, ()) (n, ()) := ⟨rfl, trivial⟩
  exact hEvenOk n.toNat (64 + n.toNat * 64) (by omega)
    (n, ()) (n, ()) m (fun v m' => v = evenU64 n.toNat ∧ m' = m) (fun _ _ => False) hrel
    ⟨Nat.le_refl _, rfl, rfl⟩

private theorem evenOddArm64_cert_sem_odd (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    (m : Mem 64) :
    evenOddArm64Cert.sem (fun _ _ _ _ _ _ _ => False) "is_odd" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = oddU64 n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) := by
  have hcr : ∃ ext bfs hints maxB expB cbr,
      evenOddArm64Cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
      bfs = surfEvenOddBudgetMod.fns ∧ maxB = 2048 ∧ expB = [] :=
    ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
  rcases hcr with ⟨ext, bfs, hints, maxB, expB, cbr, hchunks, hbfs, hmaxB, hexpB⟩
  dsimp only [LinkedCertScc.sem]
  rw [hchunks]
  change (Chunk.recBudgetSCC ext bfs hints maxB expB cbr).sem [] (fun _ _ _ _ _ _ _ => False)
    "is_odd" [i64] [i64] (n, ()) m _ _
  let bfOdd : BudgetFn := surfEvenOddBudgetMod.fns[1]'(by decide)
  have hmem : bfOdd ∈ bfs := by rw [hbfs]; exact List.getElem_mem _
  have hsb : 64 + n.toNat * 64 ≤ budgetBound expB maxB bfOdd.toFn.name := by
    rw [hexpB, hmaxB]; exact hbound
  refine LinkedCertScc.recBudgetChunk_sem_of_budgetSemScc cbr hmem hsb ?_
  rw [hbfs]
  have hExps := surfEvenOddMod_toT_budgetSemScc
  rcases hExps with _ | ⟨_, hRest⟩
  rcases hRest with _ | ⟨hOddOk, _⟩
  have hrel : ValRelList [.u64] (n, ()) (n, ()) := ⟨rfl, trivial⟩
  exact hOddOk n.toNat (64 + n.toNat * 64) (by omega)
    (n, ()) (n, ()) m (fun v m' => v = oddU64 n.toNat ∧ m' = m) (fun _ _ => False) hrel
    ⟨Nat.le_refl _, rfl, rfl⟩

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
  rcases fnT with ⟨nm, as, rs, body⟩
  dsimp only at hmemExp has hrs hsem ⊢
  subst has; subst hrs
  have himg : ImageOk evenOddArm64Img.image ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat evenOddArm64Img.core)
  have hent := himg.entry_ok nm hmemExp
  have hfit0 :
      (0x400000 : Int64).toUInt64.toNat + evenOddArm64Img.image.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt
    change 0x400000 + evenOddArm64Img.image.text.size < 2 ^ 64; omega
  have hwfImg : evenOddArm64Img.image.WellFormed
      (pinnedSem (imageHostOf evenOddArm64Img.core)) nm (u64Abi1 n) :=
    ⟨(arm64LoadedOk ArmXmlKrakenDecodeRel).arch_eq (evenOddArm64Img.hosts _ hfit0).2, hent,
      u64Abi1_scratchWellFormed n⟩
  have hboundLe : evenOddArm64Cert.bound nm ≤ maxNativeStack :=
    Nat.le_trans (evenOddArm64Cert.bound_le_max _) (by unfold maxNativeStack; omega)
  refine arm64Machine.linkedCertScc_native_spec (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    evenOddArm64Cert
    (fun base hfit => ⟨(evenOddArm64Img.hosts base hfit).2, (evenOddArm64Img.hosts base hfit).1⟩)
    surfEvenOddBudgetMod_fns_wf hfnMem hboundLe (by unfold maxNativeStack; omega)
    hwfImg (fun _ hdom => u64Abi1_wellFormed_of_dom n hdom)
    (fun _ hdom => conformingCall_of_dom arm64Machine himg.size_lt hent (Nat.zero_le _) hdom)
    rfl ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m _
  have hargs : armTarget.ArgsIn (as := [i64]) (n.toBitVec, ()) s := by
    simpa [u64Abi1, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg] using
      hconf.argsIn_nativeArgs (u64Abi1_scratchWellFormed n)
  refine ⟨(n.toBitVec, ()), hargs, [i64], [i64], rfl, rfl, (n.toBitVec, ()),
    fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = expected ∧ m' = m,
    abortToXPost (fun _ _ => False),
    rfl, ?_,
    fun _ _ _ _ ⟨_, _, _, _, _, _, _, hF⟩ => hF.elim,
    ⟨rfl, rfl, rfl, hsem m⟩⟩
  rintro ⟨rv, ⟨⟩⟩ m' ⟨⟨v, ⟨⟩⟩, h1, w, hw, hwfv, _⟩
  have hrv : rv = expected := by
    have h1' : v = rv := (Prod.ext_iff.mp h1).1
    have hw' : v = w := hw
    exact h1'.symm.trans (hw'.trans hwfv)
  exact ⟨rv, #[], rfl, ArenaReadsOuts.empty, hrv⟩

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
