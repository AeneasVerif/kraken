module

public import LeanQbe.T.MainLemmas
public import LeanQbe.T.LinkRecLemmas
public import LeanQbe.T.MainCertProof
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import Kraken.Mem
import Kraken.Separation

/-!
# Target-Generic Verification Kit (`BenchmarkCertKit`)

Arch-neutral separation-logic extraction, `LegalTarget.legalSig` helpers for `i64` signatures,
`LinkedCert` -> `Compiled` bridges, `BenchAbi` abstraction, generic `FnSpec`/`TargetInit`
combinators, and `BenchCompiledBundle` / `DualBenchCompiledBundle` (`bench_compiled_bundle!`)
shared across `Amd64` and `Arm64` certified modules (`0` `Amd64`/`Arm64`/`Kraken.X64`/
`Kraken.AArch64` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.BenchmarkCertKit

public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec

/-! ## 1. Separation-Logic, Signature, & Single-Function Helpers -/

/-- Extract the concrete heap chunk `m` satisfying `P m` from `dmem =⋆ P ⋆ F ⋆ R`. -/
theorem sep_extract_eq {dmem : Mem 64} {P F R : Mem 64 → Prop}
    (hmem : dmem =⋆ P ⋆ F ⋆ R) :
    ∃ m : Mem 64, P m ∧ (dmem =⋆ Eq m ⋆ F ⋆ R) := by
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmem
  obtain ⟨m, f, hu2, hd2, hm, hf⟩ := sep_iff.mp hmf
  exact ⟨m, hm, sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_iff.mpr ⟨m, f, hu2, hd2, rfl, hf⟩, hmR⟩⟩

theorem legalSig_singleton_i64_tys {lt : LegalTarget} (hi64 : lt.legalSig [i64] = [i64]) :
    lt.legalTys i64 = [i64] := by
  simpa only [LegalTarget.legalSig, List.append_nil] using hi64

/-- Any signature list whose elements are all `i64` is fixed by `lt.legalSig`. -/
theorem legalSig_of_all_i64 {lt : LegalTarget} (hi64 : lt.legalSig [i64] = [i64]) :
    ∀ {ts : List Ty}, (ts.all (· == i64)) = true → lt.legalSig ts = ts
  | [], _ => rfl
  | _ :: _, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hts⟩
    simp only [LegalTarget.legalSig, legalSig_singleton_i64_tys hi64, List.cons_append,
      List.nil_append, legalSig_of_all_i64 hi64 hts]

theorem legalSig_two_i64 {lt : LegalTarget} (hi64 : lt.legalSig [i64] = [i64]) :
    lt.legalSig [i64, i64] = [i64, i64] :=
  legalSig_of_all_i64 hi64 rfl

theorem legalSig_three_i64 {lt : LegalTarget} (hi64 : lt.legalSig [i64] = [i64]) :
    lt.legalSig [i64, i64, i64] = [i64, i64, i64] :=
  legalSig_of_all_i64 hi64 rfl

theorem legalSig_four_i64 {lt : LegalTarget} (hi64 : lt.legalSig [i64] = [i64]) :
    lt.legalSig [i64, i64, i64, i64] = [i64, i64, i64, i64] :=
  legalSig_of_all_i64 hi64 rfl

theorem legalSig_five_i64 {lt : LegalTarget} (hi64 : lt.legalSig [i64] = [i64]) :
    lt.legalSig [i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64] :=
  legalSig_of_all_i64 hi64 rfl

theorem legalSig_six_i64 {lt : LegalTarget} (hi64 : lt.legalSig [i64] = [i64]) :
    lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64] :=
  legalSig_of_all_i64 hi64 rfl

/-- Generic closed `FnSpec` wrapper for single-function modules `{ fns := [f] }`. -/
theorem single_fnspec_gen {T : Target} [PostPairOk T] {lt : LegalTarget} {maxBound : Nat}
    {f : Fn} {hints : List T.toIsa.Hints}
    (M : Compiled T lt [] [] 0 [f] hints maxBound)
    (hh : T.mach.Host) (Γ : Env)
    (hacyc : ({ fns := [f], externs := [], exits := [] } : Module).checkAcyclic = true)
    (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (k₀ : Nat) (hc : M.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    T.Defined hh f.name ∧ T.FnSpec hh f.name (Γ f.name f.as f.rs) (M.bound f.name) 0 :=
  M.fnSpec_noExit_id { fns := [f], externs := [], exits := [] } rfl hh Γ k₀ hc hu hacyc
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hwf)
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hsupp)
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hwp)
    List.mem_cons_self has hrs hnoex

/-- Target-generic concrete heap non-vacuous execution witness over `TargetInit.run_fnSpec`. -/
theorem run_sep_nonvacuous {T : Target} (I : TargetInit T 2048 8192)
    {lt : LegalTarget} {as : List Ty} {hints : List T.toIsa.Hints} {fns : List Fn}
    (M : Compiled T lt [] [] 0 fns hints 2048) {sym : Sym} {spec : Spec as []}
    (hfn : T.FnSpec M.host sym spec (M.bound sym) 0)
    (bytes : List UInt8) (xs : Tup Val as) (hlen : bytes.length ≤ 8192)
    (hargs : (T.toIsa.assignArgs as).isSome = true)
    {P : Mem 64 → Prop}
    (hspec : spec xs (bytes.At 0x1000#64) (fun _ m' => P m') (fun _ _ _ _ => False)) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧
        (T.mach.mem (T.mach.data st) =⋆ P ⋆ T.Exit I.sp0 (M.bound sym) ⋆ emp))
      (T.mach.mkState (I.initState (M.bound sym) bytes xs) (T.mach.labelAddr M.host sym)) := by
  refine I.run_fnSpec M hfn bytes xs hlen hargs hspec ?_
  rintro st (⟨hpc, _, m', hP, _, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, sep_mono (fun _ => sep_mono (fun _ e => e ▸ hP)) hm'⟩
  · exact hx.elim

/-! ## 2. `LinkedCert` to Literal-Backed `Compiled` Bridge -/

theorem linkedCert_compileModule {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxB) :
    compileModule T.toIsa lt T.frame.raBytes ext₀ exits nX mod.fns (chunksHints cert.chunks) =
      .ok (cert.code, cert.bounds) := by
  rw [show mod.fns = chunksFns cert.chunks from cert.fns_eq]
  exact cert.compiled.compileModule_eq

theorem linkedCert_checkLit {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] exits nX maxB) :
    checkCompileLit T.frame.label L.progSmall cert.code cert.bounds
      (mod.fns.map Fn.name) exits maxB = true := by
  have hlink := cert.linkCheck
  simp only [checkLinkList, Bool.and_eq_true] at hlink
  have hfns : mod.fns = chunksFns cert.chunks := cert.fns_eq
  have hnd : (cert.compiled.bounds.map Prod.fst).Nodup := by
    rw [compileModule_bounds_names cert.compiled.compileModule_eq]
    exact (List.nodup_append.mp (checkLinkList_parts cert.linkCheck).2.2.2.1).1
  simp only [checkCompileLit, checkCompileResult, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hfns]; exact hlink.1.1.1.2
  · exact hlink.1.1.2
  · rw [hfns]; exact hlink.1.2
  · exact hlink.2
  · refine List.all_eq_true.mpr fun p hp => Nat.ble_eq.mpr ?_
    have hlk := lookupFnBound_of_mem_nodup hnd hp
    have hle := cert.bound_le_max p.1
    simpa [LinkedCert.bound, Compiled.bound, hlk] using hle
  · rw [hfns]
    refine List.all_eq_true.mpr fun nm hnm => ?_
    cases hlk : lookupFnBound cert.bounds nm with
    | some _ => rfl
    | none =>
      simp only [lookupFnBound, Option.map_eq_none_iff, List.find?_eq_none] at hlk
      exact absurd (beq_self_eq_true nm) (hlk _ (cert.compiled.bound_mem hnm))

theorem linkedCert_checkCompile {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] exits nX maxB) :
    checkCompile T L lt [] exits nX mod.fns (chunksHints cert.chunks) maxB = true := by
  unfold checkCompile
  rw [linkedCert_compileModule cert]
  exact linkedCert_checkLit cert

/-- Convert a zero-extern `LinkedCert` to a literal-backed `Compiled` bundle with zero
recompilation (using `chunksCode` / `chunksBounds` so `compile := true` certs stay computable). -/
@[expose] def linkedCert_to_compiled {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] exits nX maxB) :
    Compiled T lt [] exits nX mod.fns (chunksHints cert.chunks) maxB :=
  compileCheckedLit T L lt hcl [] exits nX mod.fns (chunksHints cert.chunks) maxB
    (chunksCode cert.chunks) (chunksBounds cert.chunks)
    (linkedCert_compileModule cert) (linkedCert_checkLit cert)

/-! ## 3. Architecture-Neutral `BenchAbi` & Generic `Eventually` Lifts -/

/-- Architecture-agnostic ABI bridge connecting `Target`/`TargetInit` semantics to
ISA-specific Kraken machine-state predicates (`rdi..r9`/`rsp`/`rax` on x64 vs
`X0..X5`/`SP`/`X30` on Arm64) with separate `calleeSavedOk` and `spRestored` fields so
right-associated conjunctions unify definitionally with concrete ISA theorem statements. -/
structure BenchAbi where
  T : Target
  L : TargetLayout T
  lt : LegalTarget
  hcl : Rega.LabelClean T.toIsa
  maxStack : Nat := 2048
  maxMem : Nat := 8192
  init : TargetInit T maxStack maxMem
  maxStack_ge : 2048 ≤ maxStack := by omega
  maxMem_ge : 8192 ≤ maxMem := by omega
  legalSig_i64 : lt.legalSig [i64] = [i64]
  assignArgs_i64 : ∀ n ≤ 6, (T.toIsa.assignArgs (List.replicate n i64)).isSome = true
  /-- Read the `i`-th `i64` argument register (`i < 6`) from machine data. -/
  argAt : Fin 6 → T.mach.MData → BitVec 64
  /-- Entry stack / link-register alignment predicate (`stackPre s ra`). -/
  stackPre : T.mach.MData → T.mach.Addr → Prop
  /-- Exit-site stack alignment predicate (`exitSpOk stData`). -/
  exitSpOk : T.mach.MData → Prop
  /-- Caller-side entry stack frame separation predicate (`entryFrame s ra b`). -/
  entryFrame : T.mach.MData → T.mach.Addr → Nat → Mem 64 → Prop
  /-- Return-side stack frame separation predicate (`exitFrame s b`). -/
  exitFrame : T.mach.MData → Nat → Mem 64 → Prop
  /-- Initial-state exit stack frame predicate (`initExitFrame b`). -/
  initExitFrame : Nat → Mem 64 → Prop
  /-- Callee-saved register preservation (`calleeSavedOk s_in s_out`). -/
  calleeSavedOk : T.mach.MData → T.mach.MData → Prop
  /-- Stack pointer restoration (`spRestored s_in s_out`). -/
  spRestored : T.mach.MData → T.mach.MData → Prop
  /-- Primary `i64` GPR return value (`rax` on x64, `X0.toBitVec` on Arm64). -/
  retGpr : T.mach.MData → BitVec 64
  argsIn_1 : ∀ {s a0}, argAt 0 s = a0 → T.ArgsIn (as := [i64]) (a0, ()) s
  argsIn_2 : ∀ {s a0 a1}, argAt 0 s = a0 → argAt 1 s = a1 →
    T.ArgsIn (as := [i64, i64]) (a0, a1, ()) s
  argsIn_3 : ∀ {s a0 a1 a2}, argAt 0 s = a0 → argAt 1 s = a1 → argAt 2 s = a2 →
    T.ArgsIn (as := [i64, i64, i64]) (a0, a1, a2, ()) s
  argsIn_5 : ∀ {s a0 a1 a2 a3 a4}, argAt 0 s = a0 → argAt 1 s = a1 → argAt 2 s = a2 →
    argAt 3 s = a3 → argAt 4 s = a4 →
    T.ArgsIn (as := [i64, i64, i64, i64, i64]) (a0, a1, a2, a3, a4, ()) s
  argsIn_6 : ∀ {s a0 a1 a2 a3 a4 a5}, argAt 0 s = a0 → argAt 1 s = a1 → argAt 2 s = a2 →
    argAt 3 s = a3 → argAt 4 s = a4 → argAt 5 s = a5 →
    T.ArgsIn (as := [i64, i64, i64, i64, i64, i64]) (a0, a1, a2, a3, a4, a5, ()) s
  raReg_spEntry_of_stackPre : ∀ {s ra},
    stackPre s ra →
    T.frameSpec.raReg s ra ∧ T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp)
  entry_of_entryFrame : ∀ {s ra b m},
    entryFrame s ra b m → T.Entry (T.mach.getGpr s T.frame.sp) ra b m
  exitFrame_of_exit : ∀ {s b m},
    T.Exit (T.mach.getGpr s T.frame.sp) b m → exitFrame s b m
  initExitFrame_of_exit : ∀ {b m},
    T.Exit init.sp0 b m → initExitFrame b m
  calleeSavedOk_of_restored : ∀ {s s'}, T.Restored s s' → calleeSavedOk s s'
  spRestored_of_restored : ∀ {s s'}, T.Restored s s' → spRestored s s'
  retGpr_eq_of_retsIn : ∀ {r : Val i64} {st},
    T.RetsIn (bs := [i64]) (r, ()) st → retGpr st = r
  arg0_eq_of_argsIn : ∀ {v : Val i64} {st},
    T.ArgsIn (as := [i64]) (v, ()) st → argAt 0 st = v
  exitSpOk_of_spEntry : ∀ {st},
    T.frameSpec.spEntry (T.mach.getGpr st T.frame.sp) → exitSpOk st

/-- Combined callee-saved register + stack-pointer preservation predicate over `BenchAbi`. -/
@[expose, reducible] def BenchAbi.calleeSpOk (A : BenchAbi)
    (s s' : A.T.mach.MData) : Prop :=
  A.calleeSavedOk s s' ∧ A.spRestored s s'

theorem BenchAbi.calleeSpOk_of_restored (A : BenchAbi) {s s' : A.T.mach.MData}
    (h : A.T.Restored s s') : A.calleeSpOk s s' :=
  ⟨A.calleeSavedOk_of_restored h, A.spRestored_of_restored h⟩

/-- Cast an environment-indexed `T.FnSpec` to concrete parameter/result lists and `spec`. -/
theorem abi_fnSpec_cast {T : Target} {hh : T.mach.Host} {Γ : Env} {f : Fn}
    {as' bs' : List Ty} {spec : Spec as' bs'} {b nX : Nat}
    (hfn : T.FnSpec hh f.name (Γ f.name f.as f.rs) b nX)
    (has : f.as = as') (hrs : f.rs = bs') (hspec : Γ f.name as' bs' = spec) :
    T.FnSpec hh f.name spec b nX := by
  cases has; cases hrs; cases hspec; exact hfn

/-- Generic closed no-exit `FnSpec` extractor for all-`i64` functions in a `Compiled` module. -/
theorem abi_module_noExit_fnspec {T : Target} [PostPairOk T] {lt : LegalTarget}
    {maxB : Nat} (mod : Module) {fns : List Fn} {hints : List T.toIsa.Hints}
    (hmod_fns : mod.fns = fns)
    (M : Compiled T lt [] [] 0 fns hints maxB) (hh : T.mach.Host) (Γ : Env)
    (hi64 : lt.legalSig [i64] = [i64])
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ g ∈ mod.fns, g.Wf)
    (hsupp : ∀ g ∈ mod.fns, (g.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ g ∈ mod.fns, ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X)
    (k₀ : Nat) (hc : M.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh)
    {f : Fn} (hf : f ∈ mod.fns)
    (has_i64 : (f.as.all (· == i64)) = true) (hrs_i64 : (f.rs.all (· == i64)) = true)
    (hnoex : ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    T.Defined hh f.name ∧ T.FnSpec hh f.name (Γ f.name f.as f.rs) (M.bound f.name) 0 :=
  M.fnSpec_noExit_id mod hmod_fns hh Γ k₀ hc hu hacyc hwf hsupp hwp hf
    (legalSig_of_all_i64 hi64 has_i64) (legalSig_of_all_i64 hi64 hrs_i64) hnoex

section AbiLifts

variable (A : BenchAbi)

/-- Generic `FnSpec` -> `Eventually` lift for potentially-exiting empty-heap calls. -/
theorem abi_of_call_emp (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat} {as bs : List Ty}
    {spec : Spec as bs} (hfn : A.T.FnSpec hh sym spec b nX)
    {args : Tup Val as} {Q : Post bs} {X : XPost} (hspec : spec args ∅ Q X)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (A.entryFrame s ra b ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        (A.T.mach.pc st = ra ∧
          A.calleeSavedOk s (A.T.mach.data st) ∧
          A.spRestored s (A.T.mach.data st) ∧
          ∃ rets m', Q rets m' ∧ A.T.RetsIn rets (A.T.mach.data st) ∧
            (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ R)) ∨
        (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
          X sym' cs xs m' ∧ A.T.Defined hh sym' ∧
          A.T.mach.pc st = A.T.mach.labelAddr hh sym' ∧
          A.T.ArgsIn xs (A.T.mach.data st) ∧ A.exitSpOk (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem' : (A.T.mach.mem s =⋆ Eq (∅ : Mem 64) ⋆
      A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra b ⋆ R) := by
    rw [eq_empty_eq_emp, emp_sep]
    exact sep_mono (fun _ he => A.entry_of_entryFrame he) hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args ∅ Q X hspec s ra R hargs hra hspE hmem')
  rintro st (⟨hpc, rets, m', hQ, hrets, hrest, hm'⟩ |
    ⟨sym', cs, xs, m', hX, hdef, hpc, has, hsp', _⟩)
  · exact Or.inl ⟨hpc, A.calleeSavedOk_of_restored hrest, A.spRestored_of_restored hrest,
      rets, m', hQ, hrets, sep_mono_mid (fun _ hex => A.exitFrame_of_exit hex) hm'⟩
  · exact Or.inr ⟨sym', cs, xs, m', hX, hdef, hpc, has, A.exitSpOk_of_spEntry hsp'⟩

/-- Generic non-exiting `FnSpec` -> `Eventually` lift over `Eq m ⋆ entryFrame`. -/
theorem abi_of_returns (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat} {as bs : List Ty}
    {spec : Spec as bs} (hfn : A.T.FnSpec hh sym spec b nX)
    {args : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hspec : spec args m Q (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra b ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ rets m', Q rets m' ∧ A.T.RetsIn rets (A.T.mach.data st) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem' : (A.T.mach.mem s =⋆ Eq m ⋆
      A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra b ⋆ R) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args m Q (fun _ _ _ _ => False) hspec s ra R hargs hra hspE hmem')
  rintro st (⟨hpc, rets, m', hQ, hrets, hrest, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, A.calleeSavedOk_of_restored hrest, A.spRestored_of_restored hrest,
      rets, m', hQ, hrets, sep_mono_mid (fun _ hex => A.exitFrame_of_exit hex) hm'⟩
  · exact hx.elim

/-- Specialization of `abi_of_returns` for `rs = []` transforming heap `P` into `P'`. -/
theorem abi_of_returns_sep0 (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat} {as : List Ty}
    {spec : Spec as []} (hfn : A.T.FnSpec hh sym spec b nX)
    {args : Tup Val as} {P P' : Mem 64 → Prop}
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ P ⋆ A.entryFrame s ra b ⋆ R))
    (hspec : ∀ m, P m → spec args m (fun _ m' => P' m') (fun _ _ _ _ => False)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆ P' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns A hh hfn (hspec m hm) s ra R hargs hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', _, m', hP', _, hm'⟩
  exact ⟨hpc, hcs, hsp', sep_mono (fun _ => sep_mono (fun _ e => e ▸ hP')) hm'⟩

/-- Specialization of `abi_of_returns` for `rs = [i64]` returning `v` and establishing `P'`. -/
theorem abi_of_returns_ret1_sep (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat} {as : List Ty}
    {spec : Spec as [i64]} (hfn : A.T.FnSpec hh sym spec b nX)
    {args : Tup Val as} {v : BitVec 64} {P P' : Mem 64 → Prop}
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ P ⋆ A.entryFrame s ra b ⋆ R))
    (hspec : ∀ m, P m →
      spec args m (fun r m' => r = (v, ()) ∧ P' m') (fun _ _ _ _ => False)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.retGpr (A.T.mach.data st) = v ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆ P' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns A hh hfn (hspec m hm) s ra R hargs hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', _, m', ⟨rfl, hP'⟩, hrets, hm'⟩
  exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, hcs, hsp',
    sep_mono (fun _ => sep_mono (fun _ e => e ▸ hP')) hm'⟩

/-- Specialization of `abi_of_call_emp` for non-exiting empty-heap `rs = [i64]` returning `v`. -/
theorem abi_of_returns_ret1_emp (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat} {as : List Ty}
    {spec : Spec as [i64]} (hfn : A.T.FnSpec hh sym spec b nX)
    {args : Tup Val as} {v : BitVec 64}
    (hspec : spec args ∅ (fun r m' => r = (v, ()) ∧ emp m') (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (A.entryFrame s ra b ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.retGpr (A.T.mach.data st) = v ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_call_emp A hh hfn hspec s ra R hargs hsp hmem)
  rintro st (⟨hpc, hcs, hsp', _, m', ⟨rfl, hm0⟩, hrets, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · rw [← eq_empty_eq_emp] at hm0; subst hm0
    rw [eq_empty_eq_emp, emp_sep] at hm'
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, hcs, hsp', hm'⟩
  · exact hx.elim

/-- Specialization of `abi_of_returns` for `rs = [i64]` with an arbitrary `Q : Post [i64]`. -/
theorem abi_of_returns_ret1_q (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat} {as : List Ty}
    {spec : Spec as [i64]} (hfn : A.T.FnSpec hh sym spec b nX)
    {args : Tup Val as} {m : Mem 64} {Q : Post [i64]}
    (hspec : spec args m Q (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra b ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ m', Q (A.retGpr (A.T.mach.data st), ()) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  refine eventually_weaken _ _ _ _ ?_ (abi_of_returns A hh hfn hspec s ra R hargs hsp hmem)
  rintro st ⟨hpc, hcs, hsp', ⟨r, ⟨⟩⟩, m', hQ, hrets, hm'⟩
  rw [← A.retGpr_eq_of_retsIn hrets] at hQ
  exact ⟨hpc, hcs, hsp', m', hQ, hm'⟩

/-! ## 4. Generic `TargetInit` Concrete Execution Runners over `BenchAbi` -/

/-- Run a non-exiting `rs = []` function establishing heap predicate `P` on `M.host`. -/
theorem abi_run_sep0 {fns : List Fn} {hints : List A.T.toIsa.Hints} {as : List Ty}
    (M : Compiled A.T A.lt [] [] 0 fns hints 2048) {sym : Sym} {spec : Spec as []}
    (hfn : A.T.FnSpec M.host sym spec (M.bound sym) 0)
    (bytes : List UInt8) (xs : Tup Val as) (hlen : bytes.length ≤ 8192)
    (hargs : (A.T.toIsa.assignArgs as).isSome = true) {P : Mem 64 → Prop}
    (hspec : spec xs (bytes.At 0x1000#64) (fun _ m' => P m') (fun _ _ _ _ => False)) :
    Eventually (A.T.mach.step M.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆ P ⋆ A.initExitFrame (M.bound sym) ⋆ emp))
      (A.T.mach.mkState (A.init.initState (M.bound sym) bytes xs)
        (A.T.mach.labelAddr M.host sym)) := by
  refine A.init.run_fnSpec M hfn bytes xs (Nat.le_trans hlen A.maxMem_ge) hargs hspec ?_
    A.maxStack_ge
  rintro st (⟨hpc, _, m', hP, _, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, sep_mono_mid (fun _ hex => A.initExitFrame_of_exit hex)
      (sep_mono (fun _ => sep_mono (fun _ e => e ▸ hP)) hm')⟩
  · exact hx.elim

/-- Postcondition-weakened `abi_run_sep0` for witnesses deriving extra properties from `st`. -/
theorem abi_run_sep0_weaken {fns : List Fn} {hints : List A.T.toIsa.Hints} {as : List Ty}
    (M : Compiled A.T A.lt [] [] 0 fns hints 2048) {sym : Sym} {spec : Spec as []}
    (hfn : A.T.FnSpec M.host sym spec (M.bound sym) 0)
    (bytes : List UInt8) (xs : Tup Val as) (hlen : bytes.length ≤ 8192)
    (hargs : (A.T.toIsa.assignArgs as).isSome = true) {P : Mem 64 → Prop}
    (hspec : spec xs (bytes.At 0x1000#64) (fun _ m' => P m') (fun _ _ _ _ => False))
    {post : A.T.mach.State → Prop}
    (hpost : ∀ st, A.T.mach.pc st = A.init.ra0 →
      (A.T.mach.mem (A.T.mach.data st) =⋆ P ⋆ A.initExitFrame (M.bound sym) ⋆ emp) → post st) :
    Eventually (A.T.mach.step M.host) post
      (A.T.mach.mkState (A.init.initState (M.bound sym) bytes xs)
        (A.T.mach.labelAddr M.host sym)) :=
  eventually_weaken _ _ _ _ (fun st ⟨hpc, hm⟩ => hpost st hpc hm)
    (abi_run_sep0 A M hfn bytes xs hlen hargs hspec)

/-- Run a non-exiting `rs = [i64]` function returning `v` and establishing `P` on `M.host`. -/
theorem abi_run_ret1_sep_i64 {fns : List Fn} {hints : List A.T.toIsa.Hints} {as : List Ty}
    (M : Compiled A.T A.lt [] [] 0 fns hints 2048) {sym : Sym} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec M.host sym spec (M.bound sym) 0)
    (bytes : List UInt8) (xs : Tup Val as) (v : BitVec 64) (P : Mem 64 → Prop)
    (hlen : bytes.length ≤ 8192) (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec xs (bytes.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m') :
    Eventually (A.T.mach.step M.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = v ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆ P ⋆ A.initExitFrame (M.bound sym) ⋆ emp))
      (A.T.mach.mkState (A.init.initState (M.bound sym) bytes xs)
        (A.T.mach.labelAddr M.host sym)) := by
  refine eventually_weaken _ _ _ _ ?_
    (A.init.run_ret1_sep M hfn bytes xs v P
      (Nat.le_trans hlen A.maxMem_ge) hargs hspec hQ A.maxStack_ge)
  rintro st ⟨hpc, hrets, hm⟩
  exact ⟨hpc, A.retGpr_eq_of_retsIn hrets,
    sep_mono_mid (fun _ hex => A.initExitFrame_of_exit hex) hm⟩

/-- Run a non-exiting `rs = [i64]` function returning `v` on `M.host`. -/
theorem abi_run_ret1_i64 {fns : List Fn} {hints : List A.T.toIsa.Hints} {as : List Ty}
    (M : Compiled A.T A.lt [] [] 0 fns hints 2048) {sym : Sym} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec M.host sym spec (M.bound sym) 0)
    (bytes : List UInt8) (xs : Tup Val as) (v : BitVec 64)
    (hlen : bytes.length ≤ 8192) (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec xs (bytes.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) :
    Eventually (A.T.mach.step M.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = v)
      (A.T.mach.mkState (A.init.initState (M.bound sym) bytes xs)
        (A.T.mach.labelAddr M.host sym)) := by
  refine eventually_weaken _ _ _ _ ?_
    (A.init.run_ret1 M hfn bytes xs v
      (Nat.le_trans hlen A.maxMem_ge) hargs hspec hQ A.maxStack_ge)
  rintro st ⟨hpc, hrets⟩
  exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩

/-- Run a non-exiting `rs = [i64]` function returning `v` and establishing pure `φ` on `M.host`. -/
theorem abi_run_ret1_prop_i64 {fns : List Fn} {hints : List A.T.toIsa.Hints} {as : List Ty}
    (M : Compiled A.T A.lt [] [] 0 fns hints 2048) {sym : Sym} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec M.host sym spec (M.bound sym) 0)
    (bytes : List UInt8) (xs : Tup Val as) (v : BitVec 64) {φ : Prop}
    (hlen : bytes.length ≤ 8192) (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec xs (bytes.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ φ) :
    Eventually (A.T.mach.step M.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = v ∧ φ)
      (A.T.mach.mkState (A.init.initState (M.bound sym) bytes xs)
        (A.T.mach.labelAddr M.host sym)) := by
  refine A.init.run_fnSpec M hfn bytes xs
    (Nat.le_trans hlen A.maxMem_ge) hargs hspec ?_ A.maxStack_ge
  rintro st (⟨hpc, rets, m', hq, hrets, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · obtain ⟨rfl, hφ⟩ := hQ rets m' hq
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, hφ⟩
  · exact hx.elim

/-- Run an exiting `Compiled` function reaching abnormal exit label `g` with `[i64]` arg `v`. -/
theorem abi_run_exit1_i64 {exits : List Sym} {nX : Nat} {fns : List Fn}
    {hints : List A.T.toIsa.Hints} {as bs : List Ty}
    (M : Compiled A.T A.lt [] exits nX fns hints 2048) {sym : Sym} {spec : Spec as bs}
    (hfn : A.T.FnSpec M.host sym spec (M.bound sym) nX)
    (bytes : List UInt8) (xs : Tup Val as) (g : Sym) (v : BitVec 64)
    (hlen : bytes.length ≤ 8192) (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    {X : XPost} (hspec : spec xs (bytes.At 0x1000#64) (fun _ _ => False) X)
    (hX : ∀ sym' cs xs' m', X sym' cs xs' m' →
      ∃ h : cs = [i64], sym' = g ∧ xs' = h ▸ (v, ())) :
    Eventually (A.T.mach.step M.host)
      (fun st => A.T.mach.pc st = A.T.mach.labelAddr M.host g ∧
        A.argAt 0 (A.T.mach.data st) = v)
      (A.T.mach.mkState (A.init.initState (M.bound sym) bytes xs)
        (A.T.mach.labelAddr M.host sym)) := by
  refine A.init.run_fnSpec M hfn bytes xs
    (Nat.le_trans hlen A.maxMem_ge) hargs hspec ?_ A.maxStack_ge
  rintro st (⟨_, _, _, hq, _⟩ | ⟨sym', cs, xs', m', hx, hpc, has⟩)
  · exact hq.elim
  · obtain ⟨rfl, rfl, rfl⟩ := hX sym' cs xs' m' hx
    exact ⟨hpc, A.arg0_eq_of_argsIn has⟩

/-- Run a non-exiting `CompiledRec` function at fuel `k ≤ fuel` returning `v` in `retGpr`. -/
theorem abi_run_rec_ret1_i64 {exits : List Sym} {nX fuel : Nat} {fns : List Fn}
    {hints : List A.T.toIsa.Hints}
    (M : CompiledRec A.T A.lt [] exits nX fuel fns hints 2048) {k : Nat} (hk : k ≤ fuel)
    {sym : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec M.host sym spec (M.boundAt k) nX)
    (bytes : List UInt8) (xs : Tup Val as) (v : BitVec 64)
    (hlen : bytes.length ≤ 8192) (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec xs (bytes.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) :
    Eventually (A.T.mach.step M.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = v)
      (A.T.mach.mkState (A.init.initState (M.boundAt k) bytes xs)
        (A.T.mach.labelAddr M.host sym)) := by
  refine eventually_weaken _ _ _ _ ?_
    (run_rec_ret1 A.init M hk hfn bytes xs v
      (Nat.le_trans hlen A.maxMem_ge) hargs hspec hQ A.maxStack_ge)
  rintro st ⟨hpc, hrets⟩
  exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩

/-- Run an exiting `CompiledRec` function reaching exit `g` with `[i64]` arg `v`. -/
theorem abi_run_rec_exit1_i64 {exits : List Sym} {nX fuel : Nat} {fns : List Fn}
    {hints : List A.T.toIsa.Hints}
    (M : CompiledRec A.T A.lt [] exits nX fuel fns hints 2048) {k : Nat} (hk : k ≤ fuel)
    {sym : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hfn : A.T.FnSpec M.host sym spec (M.boundAt k) nX)
    (bytes : List UInt8) (xs : Tup Val as) (g : Sym) (v : BitVec 64)
    (hlen : bytes.length ≤ 8192) (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    {X : XPost} (hspec : spec xs (bytes.At 0x1000#64) (fun _ _ => False) X)
    (hX : ∀ sym' cs xs' m', X sym' cs xs' m' →
      sym' = g ∧ cs = [i64] ∧ HEq xs' ((v, ()) : Tup Val [i64])) :
    Eventually (A.T.mach.step M.host)
      (fun st => A.T.mach.pc st = A.T.mach.labelAddr M.host g ∧
        A.argAt 0 (A.T.mach.data st) = v)
      (A.T.mach.mkState (A.init.initState (M.boundAt k) bytes xs)
        (A.T.mach.labelAddr M.host sym)) := by
  refine run_rec_fnSpec A.init M hk hfn bytes xs
    (Nat.le_trans hlen A.maxMem_ge) hargs hspec ?_ A.maxStack_ge
  rintro st (⟨_, _, _, hq, _⟩ | ⟨sym', cs, xs', m', hx, hpc, has⟩)
  · exact hq.elim
  · obtain ⟨rfl, rfl, hheq⟩ := hX sym' cs xs' m' hx
    obtain rfl := eq_of_heq hheq
    exact ⟨hpc, A.arg0_eq_of_argsIn has⟩

end AbiLifts

/-! ## 5. Single- & Dual-Architecture Benchmark `Compiled` Bundles (`bench_compiled_bundle!`) -/

/-- Literal-backed `Compiled` benchmark bundle derived from a zero-extern `LinkedCert` over
`A : BenchAbi`, packaging `cert`, `hints`, `compiled`, `check`, and `supportsSource`. -/
structure BenchCompiledBundle (A : BenchAbi) (mod : Module)
    (exits : List Sym := []) (nX : Nat := 0) (maxB : Nat := 2048) where
  cert : LinkedCert A.T A.L A.lt A.hcl mod [] exits nX maxB
  hints : List A.T.toIsa.Hints
  compiled : Compiled A.T A.lt [] exits nX mod.fns hints maxB
  check : checkCompile A.T A.L A.lt [] exits nX mod.fns hints maxB = true
  supportsSource : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource A.lt = true

namespace BenchCompiledBundle

/-- Construct a `BenchCompiledBundle` from a zero-extern `LinkedCert` with zero recompilation. -/
@[expose, reducible] def ofCert (A : BenchAbi) {mod : Module}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl mod [] exits nX maxB) :
    BenchCompiledBundle A mod exits nX maxB where
  cert := cert
  hints := chunksHints cert.chunks
  compiled := linkedCert_to_compiled cert
  check := linkedCert_checkCompile cert
  supportsSource := cert.supportsAll

/-- Instantiate any `BenchAbi`-parameterized theorem on `B.compiled` using `B.supportsSource`. -/
theorem apply {A : BenchAbi} {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (B : BenchCompiledBundle A mod exits nX maxB)
    {Claim : ∀ {hints}, Compiled A.T A.lt [] exits nX mod.fns hints maxB → Prop}
    (thm : ∀ {hints} (M : Compiled A.T A.lt [] exits nX mod.fns hints maxB),
      (∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource A.lt = true) → Claim M) :
    Claim B.compiled :=
  thm B.compiled B.supportsSource

end BenchCompiledBundle

/-- Dual-architecture benchmark `Compiled` bundle pairing `BenchCompiledBundle` across two
`BenchAbi` targets (`A₁`, `A₂`) for the same `Module`. -/
structure DualBenchCompiledBundle (A₁ A₂ : BenchAbi) (mod : Module)
    (exits : List Sym := []) (nX : Nat := 0) (maxB : Nat := 2048) where
  fst : BenchCompiledBundle A₁ mod exits nX maxB
  snd : BenchCompiledBundle A₂ mod exits nX maxB

namespace DualBenchCompiledBundle

/-- Construct a `DualBenchCompiledBundle` from two zero-extern `LinkedCert`s over `A₁` and `A₂`. -/
@[expose, reducible] def ofCerts (A₁ A₂ : BenchAbi) {mod : Module}
    {exits : List Sym} {nX maxB : Nat}
    (c₁ : LinkedCert A₁.T A₁.L A₁.lt A₁.hcl mod [] exits nX maxB)
    (c₂ : LinkedCert A₂.T A₂.L A₂.lt A₂.hcl mod [] exits nX maxB) :
    DualBenchCompiledBundle A₁ A₂ mod exits nX maxB :=
  ⟨BenchCompiledBundle.ofCert A₁ c₁, BenchCompiledBundle.ofCert A₂ c₂⟩

/-- Paired `checkCompile = true` certificate theorem across both architectures. -/
theorem check_pair {A₁ A₂ : BenchAbi} {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (B : DualBenchCompiledBundle A₁ A₂ mod exits nX maxB) :
    checkCompile A₁.T A₁.L A₁.lt [] exits nX mod.fns B.fst.hints maxB = true ∧
      checkCompile A₂.T A₂.L A₂.lt [] exits nX mod.fns B.snd.hints maxB = true :=
  ⟨B.fst.check, B.snd.check⟩

/-- Paired `supportsSource = true` theorem across both architectures. -/
theorem supportsSource_pair {A₁ A₂ : BenchAbi} {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (B : DualBenchCompiledBundle A₁ A₂ mod exits nX maxB) :
    (∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource A₁.lt = true) ∧
      (∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource A₂.lt = true) :=
  ⟨B.fst.supportsSource, B.snd.supportsSource⟩

/-- Lift any `BenchAbi`-parametric theorem simultaneously onto both compiled bundles `(fst, snd)`.
-/
theorem applyPair {A₁ A₂ : BenchAbi} [PostPairOk A₁.T] [PostPairOk A₂.T]
    {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (B : DualBenchCompiledBundle A₁ A₂ mod exits nX maxB)
    {Claim : ∀ (A : BenchAbi) {hints},
      Compiled A.T A.lt [] exits nX mod.fns hints maxB → Prop}
    (thm : ∀ (A : BenchAbi) [PostPairOk A.T] {hints}
      (M : Compiled A.T A.lt [] exits nX mod.fns hints maxB),
      (∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource A.lt = true) → Claim A M) :
    Claim A₁ B.fst.compiled ∧ Claim A₂ B.snd.compiled :=
  ⟨thm A₁ B.fst.compiled B.fst.supportsSource, thm A₂ B.snd.compiled B.snd.supportsSource⟩

end DualBenchCompiledBundle

/-- Reducible `checkCompile = true` proposition inferred directly from a zero-extern `LinkedCert`.
-/
@[expose, reducible] def LinkedCert.CheckCompileProp {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {exits : List Sym} {nX maxB : Nat}
    (_cert : LinkedCert T L lt hcl mod [] exits nX maxB)
    (hints : List T.toIsa.Hints) : Prop :=
  checkCompile T L lt [] exits nX mod.fns hints maxB = true

/-- Reducible `supportsSource = true` proposition inferred directly from a `LinkedCert`. -/
@[expose, reducible] def LinkedCert.SupportsSourceProp {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxB : Nat}
    (_cert : LinkedCert T L lt hcl mod ext₀ exits nX maxB) : Prop :=
  ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true

/-- `bench_compiled_bundle! [noncomputable] bundleId abi1 abi2 cert1 cert2` emits a
`DualBenchCompiledBundle` (`bundleId`) from two zero-extern `LinkedCert`s over `abi1` and `abi2`. -/
syntax "bench_compiled_bundle! " ("noncomputable ")?
    ident term:arg term:arg term:arg term:arg : command

/-- `bench_compiled_decls! [noncomputable] hintsId checkId compiledId suppId abi cert` emits the
four standard unpacked single-architecture benchmark declarations (`Hints`, `checkCompile`,
`Compiled`, and `supportsSource`) from `cert` over `abi : BenchAbi`. -/
syntax "bench_compiled_decls! " ("noncomputable ")?
    ident ident ident ident term:arg term:arg : command

end

public meta section

macro_rules
  | `(bench_compiled_bundle! $bundleId:ident $abi1:term $abi2:term $cert1:term $cert2:term) =>
    `(@[expose, reducible] def $bundleId :=
        LeanQbe.T.BenchmarkCertKit.DualBenchCompiledBundle.ofCerts $abi1 $abi2 $cert1 $cert2)
  | `(bench_compiled_bundle! noncomputable
        $bundleId:ident $abi1:term $abi2:term $cert1:term $cert2:term) =>
    `(@[expose, reducible] noncomputable def $bundleId :=
        LeanQbe.T.BenchmarkCertKit.DualBenchCompiledBundle.ofCerts $abi1 $abi2 $cert1 $cert2)
  | `(bench_compiled_decls! $hintsId:ident $checkId:ident $compiledId:ident $suppId:ident
        $abi:term $cert:term) =>
    `(@[expose] def $hintsId : List ($abi).T.toIsa.Hints :=
        LeanQbe.T.chunksHints ($cert).chunks
      theorem $checkId :
          LeanQbe.T.BenchmarkCertKit.LinkedCert.CheckCompileProp $cert $hintsId :=
        LeanQbe.T.BenchmarkCertKit.linkedCert_checkCompile $cert
      @[expose] def $compiledId :=
        LeanQbe.T.BenchmarkCertKit.linkedCert_to_compiled $cert
      theorem $suppId :
          LeanQbe.T.BenchmarkCertKit.LinkedCert.SupportsSourceProp $cert :=
        ($cert).supportsAll)
  | `(bench_compiled_decls! noncomputable
        $hintsId:ident $checkId:ident $compiledId:ident $suppId:ident $abi:term $cert:term) =>
    `(@[expose] noncomputable def $hintsId : List ($abi).T.toIsa.Hints :=
        LeanQbe.T.chunksHints ($cert).chunks
      theorem $checkId :
          LeanQbe.T.BenchmarkCertKit.LinkedCert.CheckCompileProp $cert $hintsId :=
        LeanQbe.T.BenchmarkCertKit.linkedCert_checkCompile $cert
      @[expose] noncomputable def $compiledId :=
        LeanQbe.T.BenchmarkCertKit.linkedCert_to_compiled $cert
      theorem $suppId :
          LeanQbe.T.BenchmarkCertKit.LinkedCert.SupportsSourceProp $cert :=
        ($cert).supportsAll)

end

end LeanQbe.T.BenchmarkCertKit
