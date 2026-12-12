/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertScc
public import LeanQbe.T.RegaDefs
public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Native.Spec
public import LeanQbeTest.T.HareRecFixture
import LeanQbe.T.Native.Std3Guard

/-!
# Shared Arch-Free `LinkedCertScc` + `NativeMachine` Helpers (`HareRecCertCommon`)

Architecture-neutral (`0` X64/Arm64 imports, `<= std3`) `LinkedCertScc.sem` discharge lemmas
and generic `NativeMachine.linkedCertScc_native_spec` wrapper for recursive `.ha` `u64 → u64`
functions (`surfFactBudgetMod` and `surfEvenOddBudgetMod`), shared by `HareRecX64Cert` and
`HareRecArm64Cert`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.HareRecCertCommon

open LeanQbe.T (Ty Tup TRel Sym Fn BudgetFn BudgetModule Env LinkedCertScc Chunk i64
  legalEnv budgetBound PostPairOk Target TargetLayout LegalTarget SigEntry CompiledBudgetRec)
open LeanQbe.T.Native
open LeanQbe.T.Frontend.Hare
open LeanQbeTest.T.HareRecFixture

/-- Generic `fact` semantic witness over any `LinkedCertScc` for `surfFactBudgetMod`. -/
theorem fact_cert_sem_generic {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : LeanQbe.T.Rega.LabelClean T.toIsa} {nX : Nat}
    (cert : LinkedCertScc T L lt hcl surfFactBudgetMod.toModule [] [] nX 2048 [])
    (hcr : ∃ (ext : List (SigEntry × Nat)) (bfs : List BudgetFn)
      (hints : List T.toIsa.Hints) (maxB : Nat) (expB : List (Sym × Nat))
      (cbr : CompiledBudgetRec T lt ext [] nX bfs hints maxB expB),
      cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
      bfs = surfFactBudgetMod.fns ∧ maxB = 2048 ∧ expB = [])
    (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048) (m : Mem 64) :
    cert.sem (fun _ _ _ _ _ _ _ => False) "fact" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = factBV n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) := by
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

/-- Generic `is_even` semantic witness over any `LinkedCertScc` for `surfEvenOddBudgetMod`. -/
theorem evenOdd_cert_sem_even_generic {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : LeanQbe.T.Rega.LabelClean T.toIsa} {nX : Nat}
    (cert : LinkedCertScc T L lt hcl surfEvenOddBudgetMod.toModule [] [] nX 2048 [])
    (hcr : ∃ (ext : List (SigEntry × Nat)) (bfs : List BudgetFn)
      (hints : List T.toIsa.Hints) (maxB : Nat) (expB : List (Sym × Nat))
      (cbr : CompiledBudgetRec T lt ext [] nX bfs hints maxB expB),
      cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
      bfs = surfEvenOddBudgetMod.fns ∧ maxB = 2048 ∧ expB = [])
    (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048) (m : Mem 64) :
    cert.sem (fun _ _ _ _ _ _ _ => False) "is_even" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = evenU64 n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) := by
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

/-- Generic `is_odd` semantic witness over any `LinkedCertScc` for `surfEvenOddBudgetMod`. -/
theorem evenOdd_cert_sem_odd_generic {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : LeanQbe.T.Rega.LabelClean T.toIsa} {nX : Nat}
    (cert : LinkedCertScc T L lt hcl surfEvenOddBudgetMod.toModule [] [] nX 2048 [])
    (hcr : ∃ (ext : List (SigEntry × Nat)) (bfs : List BudgetFn)
      (hints : List T.toIsa.Hints) (maxB : Nat) (expB : List (Sym × Nat))
      (cbr : CompiledBudgetRec T lt ext [] nX bfs hints maxB expB),
      cert.chunks = [Chunk.recBudgetSCC ext bfs hints maxB expB cbr] ∧
      bfs = surfEvenOddBudgetMod.fns ∧ maxB = 2048 ∧ expB = [])
    (n : BitVec 64) (hbound : 64 + n.toNat * 64 ≤ 2048) (m : Mem 64) :
    cert.sem (fun _ _ _ _ _ _ _ => False) "is_odd" [i64] [i64]
      (n, ()) m
      (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = oddU64 n.toNat ∧ m' = m)
      (abortToXPost (fun _ _ => False)) := by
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

/-- Generic `pinnedSem` specification for any `u64 → u64` function in a `LinkedCertScc` on
`M : NativeMachine`. -/
theorem u64Budget_pinned_spec {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} {hostOf : Int64 → M.abi.T.mach.Host}
    {mod : LeanQbe.T.Module} {nX : Nat}
    (cert : LinkedCertScc M.abi.T M.abi.L M.abi.lt M.abi.hcl mod [] [] nX 2048 [])
    (img : CodeImage) (exports : List Sym)
    (himg : ImageOk img exports)
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      CodeLoaded img baseAddr (hostOf baseAddr) ∧
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf baseAddr)) 0)
    (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    (fnT : Fn) (hfnMem : fnT ∈ mod.fns) (hmemExp : fnT.name ∈ exports)
    (has : fnT.as = [i64]) (hrs : fnT.rs = [i64]) (hlegRs : M.abi.lt.legalSig [i64] = [i64])
    (n : UInt64) (expected : BitVec 64)
    (hwfImg : img.WellFormed (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack)
      fnT.name (u64Abi1 n))
    (hsem : ∀ m,
      cert.sem (fun _ _ _ _ _ _ _ => False) fnT.name [i64] [i64]
        (n.toBitVec, ()) m
        (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = expected ∧ m' = m)
        (abortToXPost (fun _ _ => False))) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) (u64Dom1 n)
      fnT.name (u64Abi1 n) (fun _ obs => obs.rc = expected) := by
  rcases fnT with ⟨nm, as, rs, body⟩
  dsimp only at hmemExp has hrs hwfImg hsem ⊢
  subst has; subst hrs
  have hent := himg.entry_ok nm hmemExp
  have hboundLe : cert.bound nm ≤ maxNativeStack :=
    Nat.le_trans (cert.bound_le_max _) (by unfold maxNativeStack; omega)
  refine M.linkedCertScc_native_spec (hLoaded := hLoaded)
    cert hloadAll hwfFns hfnMem hboundLe (by unfold maxNativeStack; omega)
    hwfImg (fun _ hdom => u64Abi1_wellFormed_of_dom n hdom)
    (fun _ hdom => conformingCall_of_dom M himg.size_lt hent (Nat.zero_le _) hdom)
    hlegRs ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m _
  have hargs : M.abi.T.ArgsIn (as := [i64]) (n.toBitVec, ()) s := by
    simpa [u64Abi1, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg] using
      hconf.argsIn_nativeArgs (u64Abi1_scratchWellFormed n)
  have go : ∀ (Lty : List Ty) (hL : Lty = [i64]),
      ∃ args : Tup LeanQbe.T.Val Lty, M.abi.T.ArgsIn args s ∧
        legalEnv M.abi.lt
          (LeanQbe.T.LinkRec.Env.onlyFn { name := nm, as := [i64], rs := [i64], body := body }
            (cert.sem (fun _ _ _ _ _ _ _ => False)))
          nm Lty Lty args m
          (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
            rets = (hL ▸ (rv, ()) : Tup LeanQbe.T.Val Lty) ∧
            ArenaReadsOuts m' scrBufs (u64Abi1 n).outs outs ∧ rv = expected)
          (fun _ _ _ _ => False) := by
    intro Lty hL
    subst hL
    dsimp only
    refine ⟨(n.toBitVec, ()), hargs, [i64], [i64], hlegRs, hlegRs, (n.toBitVec, ()),
      fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = expected ∧ m' = m,
      abortToXPost (fun _ _ => False),
      (by rw [LeanQbe.T.encodeTup_eq_cast_of_legalSig_eq hlegRs, cast_cast, cast_eq]),
      ?_,
      fun _ _ _ _ ⟨_, _, _, _, _, _, _, hF⟩ => hF.elim,
      ⟨rfl, rfl, rfl, hsem m⟩⟩
    rintro rets m' ⟨⟨v, ⟨⟩⟩, h1, w, hw, hwfv, _⟩
    have hve : v = expected := by
      have hw' : v = w := hw
      exact hw'.trans hwfv
    exact ⟨v, #[], by
      rw [← h1, LeanQbe.T.encodeTup_eq_cast_of_legalSig_eq hlegRs (v, ()), cast_cast, cast_eq],
      ArenaReadsOuts.empty, hve⟩
  exact go (M.abi.lt.legalSig [i64]) hlegRs

/-- Self-contained `pinnedSem` specification deriving `WellFormed` directly from `ImageOk` +
`hloadAll` on `M : NativeMachine`, plus concrete empty-input `Returns` witness projection. -/
theorem u64Budget_pinned_spec_of_img (M : NativeMachine) [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    (hLoaded : LoadedOk M CodeLoaded) {hostOf : Int64 → M.abi.T.mach.Host}
    {mod : LeanQbe.T.Module} {nX : Nat}
    (cert : LinkedCertScc M.abi.T M.abi.L M.abi.lt M.abi.hcl mod [] [] nX 2048 [])
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      CodeLoaded img baseAddr (hostOf baseAddr) ∧
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf baseAddr)) 0)
    (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    (fnT : Fn) (hfnMem : fnT ∈ mod.fns) (hmemExp : fnT.name ∈ exports)
    (has : fnT.as = [i64]) (hrs : fnT.rs = [i64]) (hlegRs : M.abi.lt.legalSig [i64] = [i64])
    (n : UInt64) (expected : BitVec 64)
    (hsem : ∀ m,
      cert.sem (fun _ _ _ _ _ _ _ => False) fnT.name [i64] [i64]
        (n.toBitVec, ()) m
        (fun rv m' => ∃ v : Val .u64, ValRel .u64 v rv ∧ v = expected ∧ m' = m)
        (abortToXPost (fun _ _ => False))) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) (u64Dom1 n)
      fnT.name (u64Abi1 n) (fun _ obs => obs.rc = expected) := by
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt; change 0x400000 + img.text.size < 2 ^ 64; omega
  have hwfImg : img.WellFormed (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack)
      fnT.name (u64Abi1 n) :=
    ⟨hLoaded.arch_eq (hloadAll _ hfit0).1, himg.entry_ok fnT.name hmemExp,
      u64Abi1_scratchWellFormed n⟩
  exact u64Budget_pinned_spec (hLoaded := hLoaded) cert img exports himg hloadAll hwfFns
    fnT hfnMem hmemExp has hrs hlegRs n expected hwfImg hsem

theorem u64Budget_returns_of_spec {sem : NativeSem} {img : CodeImage} {fn : Sym}
    {n : UInt64} {expected : BitVec 64}
    (hspec : img.Spec sem (u64Dom1 n) fn (u64Abi1 n) (fun _ obs => obs.rc = expected)) :
    ∃ obs, img.Returns sem fn (u64Abi1 n) #[] obs ∧ obs.rc = expected :=
  let ⟨obs, hret, hrc⟩ := CodeImage.exists_returns_of_spec hspec (u64Dom1_empty n)
  ⟨obs, hret, hrc⟩

end LeanQbeTest.T.HareRecCertCommon
