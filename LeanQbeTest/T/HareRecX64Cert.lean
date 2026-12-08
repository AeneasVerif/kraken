/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbeTest.T.HareRecFixture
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
      (abortToXPost (fun _ _ => False)) := by
  have hcr : ∃ ext bfs hints maxB expB cbr,
      factX64Cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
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
  let fnFact : Fn := surfFactBudgetMod.toModule.fns[0]'(by decide)
  have hfnMem : fnFact ∈ surfFactBudgetMod.toModule.fns := List.getElem_mem _
  have hboundLe : factX64Cert.bound fnFact.name ≤ maxNativeStack :=
    Nat.le_trans (factX64Cert.bound_le_max _) (by unfold maxNativeStack; omega)
  refine x64Machine.linkedCertScc_native_spec (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    factX64Cert
    (fun base hfit => ⟨(factX64Img.loaded base hfit).2, (factX64Img.loaded base hfit).1⟩)
    surfFactBudgetMod_fns_wf hfnMem hboundLe (by unfold maxNativeStack; omega)
    hwfImg (fun _ hdom => u64Abi1_wellFormed_of_dom n hdom)
    (fun _ hdom => conformingCall_of_dom x64Machine himg.size_lt hent (Nat.zero_le _) hdom)
    rfl ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m _
  have hargs : x64Target.ArgsIn (as := [i64]) (n.toBitVec, ()) s := by
    simpa [u64Abi1, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg] using
      hconf.argsIn_nativeArgs (u64Abi1_scratchWellFormed n)
  refine ⟨(n.toBitVec, ()), hargs, [i64], [i64], rfl, rfl, (n.toBitVec, ()),
    fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = factBV n.toNat ∧ m' = m,
    abortToXPost (fun _ _ => False),
    rfl, ?_,
    fun _ _ _ _ ⟨_, _, _, _, _, _, _, hF⟩ => hF.elim,
    ⟨rfl, rfl, rfl, factX64_cert_sem n.toBitVec (by simpa using hbound) m⟩⟩
  rintro ⟨rv, ⟨⟩⟩ m' ⟨⟨v, ⟨⟩⟩, h1, w, hw, hwfv, _⟩
  have hrv : rv = factBV n.toNat := by
    have h1' : v = rv := (Prod.ext_iff.mp h1).1
    have hw' : v = w := hw
    exact h1'.symm.trans (hw'.trans hwfv)
  subst hrv
  exact ⟨factBV n.toNat, #[], rfl, ArenaReadsOuts.empty, rfl⟩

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
      (abortToXPost (fun _ _ => False)) := by
  have hcr : ∃ ext bfs hints maxB expB cbr,
      evenOddX64Cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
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

private theorem evenOddX64_cert_sem_odd (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    (m : Mem 64) :
    evenOddX64Cert.sem (fun _ _ _ _ _ _ _ => False) "is_odd" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = oddU64 n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) := by
  have hcr : ∃ ext bfs hints maxB expB cbr,
      evenOddX64Cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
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
  rcases fnT with ⟨nm, as, rs, body⟩
  dsimp only at hmemExp has hrs hsem ⊢
  subst has; subst hrs
  have himg : ImageOk evenOddX64Img ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat evenOddX64Img.valid
  have hent := himg.entry_ok nm hmemExp
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + evenOddX64Img.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt; change 0x400000 + evenOddX64Img.text.size < 2 ^ 64; omega
  have hwfImg : evenOddX64Img.WellFormed (pinnedSem evenOddX64Img.hostOf) nm (u64Abi1 n) :=
    ⟨(x64LoadedOk XedKrakenDecodeRel).arch_eq (evenOddX64Img.loaded _ hfit0).2, hent,
      u64Abi1_scratchWellFormed n⟩
  have hboundLe : evenOddX64Cert.bound nm ≤ maxNativeStack :=
    Nat.le_trans (evenOddX64Cert.bound_le_max _) (by unfold maxNativeStack; omega)
  refine x64Machine.linkedCertScc_native_spec (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    evenOddX64Cert
    (fun base hfit => ⟨(evenOddX64Img.loaded base hfit).2, (evenOddX64Img.loaded base hfit).1⟩)
    surfEvenOddBudgetMod_fns_wf hfnMem hboundLe (by unfold maxNativeStack; omega)
    hwfImg (fun _ hdom => u64Abi1_wellFormed_of_dom n hdom)
    (fun _ hdom => conformingCall_of_dom x64Machine himg.size_lt hent (Nat.zero_le _) hdom)
    rfl ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m _
  have hargs : x64Target.ArgsIn (as := [i64]) (n.toBitVec, ()) s := by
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
