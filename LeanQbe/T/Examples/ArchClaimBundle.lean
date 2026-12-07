/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Native.Portable
import LeanQbe.T.InlineLemmas

/-!
# Arch-Free `LinkedCert` & `TargetInit` Claim Bundle (`LeanQbe.T.Examples.ArchClaimBundle`)

Pure, arch-independent (`0` `Amd64`/`Arm64`/`X64`/`AArch64` imports, `0` metaprograms)
combinators unifying dual-arch Kraken assembly claims and machine-state non-vacuity runners:

* `ArchClaimTarget`: bundles an arch-parametric `BenchAbi` with `PostPairOk abi.T`, plus
  `TargetInit.withWindow` / `BenchAbi.withWindow` / `ArchClaimTarget.withWindow` to extend
  stack/memory slab bounds while keeping `sp0`, `ra0`, `ret0`, `arg0`, and `initState`
  definitionally identical.
* `section KeyDefinitions`: kernel-checked `Iff.rfl` unfoldings for `Target.Defined`,
  `Target.Entry`, `Target.Exit`, `Target.Restored`, and `Target.FnSpec`.
* Generic `LinkedCert` bridges: `emit_eq_of_linkedCert`, `fnSpec_noExit_of_linkedCert`,
  `nv_run_of_fnSpec`, and `nv_run_of_linkedCert`.
* `DualArchCert`: arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization` certificate
  bundle (`DualArchCert.dual_spec`, `DualArchCert.obs_eq_of_single_out`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.ArchClaimBundle

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.Native

public section

/-- Pure, arch-parametric bundle packaging a `BenchAbi` and its `PostPairOk` contract so
arch-independent proof bridges carry the full `Target` + ABI proof context in one value. -/
structure ArchClaimTarget where
  abi : BenchAbi
  postPairOk : PostPairOk abi.T

namespace ArchClaimTarget

/-- Underlying typed Kraken `Target`. -/
@[expose] def T (τ : ArchClaimTarget) : Target := τ.abi.T

/-- Target layout for chunk linking. -/
@[expose] def L (τ : ArchClaimTarget) : TargetLayout τ.T := τ.abi.L

/-- Legalization contract. -/
@[expose] def lt (τ : ArchClaimTarget) : LegalTarget := τ.abi.lt

/-- Label hygiene witness. -/
theorem hcl (τ : ArchClaimTarget) : Rega.LabelClean τ.T.toIsa := τ.abi.hcl

/-- Concrete entry machine-state initializer. -/
@[expose] def init (τ : ArchClaimTarget) :
    TargetInit τ.T τ.abi.maxStack τ.abi.maxMem := τ.abi.init

end ArchClaimTarget

/-- Extend `(maxStack, maxMem)` bounds on an existing `TargetInit` via a generalized
`mem_entry` proof, keeping `sp0`, `ra0`, `ret0`, `arg0`, and `initState` definitionally
unchanged. -/
@[expose] def TargetInit.withWindow {T : Target} {maxStack maxMem : Nat}
    (I : TargetInit T maxStack maxMem) (maxStack' maxMem' : Nat)
    (hmem : ∀ (n : Nat) (bs : List UInt8) {as : List Ty} (args : Tup Val as),
      n ≤ maxStack' → bs.length ≤ maxMem' →
      (Eq (bs.At 4096#64) ⋆ T.Entry I.sp0 I.ra0 n ⋆ emp)
        (T.mach.mem (I.initState n bs args))) :
    TargetInit T maxStack' maxMem' where
  sp0 := I.sp0
  ra0 := I.ra0
  ret0 := I.ret0
  arg0 := I.arg0
  initState := I.initState
  get_sp := I.get_sp
  argsIn := I.argsIn
  raReg := I.raReg
  spEntry := I.spEntry
  mem_entry := hmem
  retsIn_singleton := I.retsIn_singleton
  argsIn_singleton := I.argsIn_singleton

/-- Extend `(maxStack, maxMem)` bounds on a `BenchAbi` while preserving all ABI predicates,
register accessors, and `init.sp0`/`initState` definitional equalities. -/
@[expose] def BenchAbi.withWindow (A : BenchAbi) (maxStack' maxMem' : Nat)
    (hS : 2048 ≤ maxStack' := by omega) (hM : 8192 ≤ maxMem' := by omega)
    (hmem : ∀ (n : Nat) (bs : List UInt8) {as : List Ty} (args : Tup Val as),
      n ≤ maxStack' → bs.length ≤ maxMem' →
      (Eq (bs.At 4096#64) ⋆ A.T.Entry A.init.sp0 A.init.ra0 n ⋆ emp)
        (A.T.mach.mem (A.init.initState n bs args))) :
    BenchAbi :=
  BenchAbi.mk A.T A.L A.lt A.hcl maxStack' maxMem'
    (TargetInit.withWindow A.init maxStack' maxMem' hmem)
    hS hM A.legalSig_i64 A.assignArgs_i64 A.argAt A.stackPre A.exitSpOk
    A.entryFrame A.exitFrame A.initExitFrame A.calleeSavedOk A.spRestored A.retGpr
    A.argsIn_1 A.argsIn_2 A.argsIn_3 A.argsIn_5 A.argsIn_6
    A.raReg_spEntry_of_stackPre A.entry_of_entryFrame A.exitFrame_of_exit
    A.initExitFrame_of_exit A.calleeSavedOk_of_restored A.spRestored_of_restored
    A.retGpr_eq_of_retsIn A.arg0_eq_of_argsIn A.exitSpOk_of_spEntry

/-- Extend `(maxStack, maxMem)` bounds on an `ArchClaimTarget`. -/
@[expose] def ArchClaimTarget.withWindow (τ : ArchClaimTarget) (maxStack' maxMem' : Nat)
    (hS : 2048 ≤ maxStack' := by omega) (hM : 8192 ≤ maxMem' := by omega)
    (hmem : ∀ (n : Nat) (bs : List UInt8) {as : List Ty} (args : Tup Val as),
      n ≤ maxStack' → bs.length ≤ maxMem' →
      (Eq (bs.At 4096#64) ⋆ τ.abi.T.Entry τ.abi.init.sp0 τ.abi.init.ra0 n ⋆ emp)
        (τ.abi.T.mach.mem (τ.abi.init.initState n bs args))) :
    ArchClaimTarget where
  abi := BenchAbi.withWindow τ.abi maxStack' maxMem' hS hM hmem
  postPairOk := τ.postPairOk

section KeyDefinitions

/-- Kernel-checked unfolding of `T.Defined`: label `l` appears at some index `k` in
`T.mach.prog h`. -/
theorem Target_Defined_def (T : Target) (h : T.mach.Host) (l : Sym) :
    T.Defined h l ↔ ∃ k : Nat, (T.mach.prog h)[k]? = some (T.frame.label l) :=
  Iff.rfl

/-- Kernel-checked unfolding of `T.Entry`: `n`-byte entry stack frame below `sp` separated from
the target return-address cell. -/
theorem Target_Entry_def (T : Target) (sp : BitVec 64) (ra : T.mach.Addr) (n : Nat)
    (mem : Mem 64) :
    T.Entry sp ra n mem ↔
      (region (sp - BitVec.ofNat 64 n) n ⋆ T.frameSpec.RetAddr sp ra) mem :=
  Iff.rfl

/-- Kernel-checked unfolding of `T.Exit`: released `n + raBytes` exit stack frame below `sp`. -/
theorem Target_Exit_def (T : Target) (sp : BitVec 64) (n : Nat) (mem : Mem 64) :
    T.Exit sp n mem ↔ region (sp - BitVec.ofNat 64 n) (n + T.frame.raBytes) mem :=
  Iff.rfl

/-- Kernel-checked unfolding of `T.Restored`: callee-saved registers and caller `sp`
restored on normal return. -/
theorem Target_Restored_def (T : Target) (s s' : T.mach.MData) :
    T.Restored s s' ↔
      (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s' r = T.mach.getGpr s r) ∧
        T.mach.getGpr s' T.frame.sp =
          T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes :=
  Iff.rfl

/-- Kernel-checked unfolding of `T.FnSpec`: host-parametric Kraken assembly WP refinement. -/
theorem Target_FnSpec_def (T : Target) (h : T.mach.Host) (sym : Sym)
    {as bs : List Ty} (spec : Spec as bs) (n nX : Nat) :
    T.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : LeanQbe.T.Post bs) (X : XPost), spec args m Q X →
      ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
        T.ArgsIn args s → T.frameSpec.raReg s ra →
        T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
        (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ R) →
        Eventually (T.mach.step h)
          (fun st =>
            (T.mach.pc st = ra ∧
              ∃ (rets : Tup Val bs) (m' : Mem 64),
                Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧ T.Restored s (T.mach.data st) ∧
                (T.mach.mem (T.mach.data st) =⋆
                  Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ R)) ∨
            (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
              X sym' cs xs m' ∧ T.Defined h sym' ∧ T.mach.pc st = T.mach.labelAddr h sym' ∧
              T.ArgsIn xs (T.mach.data st) ∧
              T.frameSpec.spEntry (T.mach.getGpr (T.mach.data st) T.frame.sp) ∧
              ∃ (ra' : T.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
                nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧
                T.frameSpec.raReg (T.mach.data st) ra' ∧
                (T.mach.mem (T.mach.data st) =⋆
                  Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n' ⋆
                    F ⋆ R)))
          (T.mach.mkState s (T.mach.labelAddr h sym)) :=
  Iff.rfl

end KeyDefinitions

/-- Generic `compileModule` emission identity for any `LinkedCert`: compiling `mod.fns` with
`chunksHints cert.chunks` reproduces `(cert.code, cert.bounds)` verbatim. -/
theorem emit_eq_of_linkedCert {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxB) :
    compileModule T.toIsa lt T.frame.raBytes ext₀ exits nX mod.fns
        (chunksHints cert.chunks) =
      Except.ok (cert.code, cert.bounds) :=
  linkedCert_compileModule cert

/-- Generic host-parametric `T.Defined ∧ T.FnSpec` theorem for any closed no-exit
`LinkedCert` whose module satisfies `checkAcyclic`, `Fn.Wf`, `LegalSigAll`, and `Func.wp`. -/
theorem fnSpec_noExit_of_linkedCert {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] [] nX maxB)
    (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h)
    (hacyc : mod.checkAcyclic = true)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hleg : LegalSigAll lt mod.fns)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns)
    (hmono : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    T.Defined h f.name ∧ T.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.fnSpec_noExit_of_legalSigAll h Γ k₀ hc hu hacyc hwf hleg hwp hf hmono

/-- Run an established `T.FnSpec` on `cert.host` from `I.initState (cert.bound nm) bsMem args`
when only the function-specific bound `cert.bound nm ≤ maxStack` holds (even if the module
cap `maxB` exceeds `maxStack`). -/
theorem nv_run_of_fnSpec {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxB)
    (I : TargetInit T maxStack maxMem) {nm : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hspec : T.FnSpec cert.host nm spec (cert.bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as)
    (hbound : cert.bound nm ≤ maxStack) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.assignArgs as).isSome = true)
    {Q : LeanQbe.T.Post bs} {X : XPost} (hs : spec args (bsMem.At 4096#64) Q X)
    {post : T.mach.State → Prop}
    (hpost : ∀ st,
      ((T.mach.pc st = I.ra0 ∧
          ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
            T.Restored (I.initState (cert.bound nm) bsMem args) (T.mach.data st) ∧
            (Eq m' ⋆ T.Exit I.sp0 (cert.bound nm) ⋆ emp) (T.mach.mem (T.mach.data st))) ∨
        (∃ sym' cs xs m',
          X sym' cs xs m' ∧ T.mach.pc st = T.mach.labelAddr cert.host sym' ∧
            T.ArgsIn xs (T.mach.data st))) →
      post st) :
    Eventually (T.mach.step cert.host) post
      (T.mach.mkState (I.initState (cert.bound nm) bsMem args)
        (T.mach.labelAddr cert.host nm)) := by
  let s := I.initState (cert.bound nm) bsMem args
  have hsp : T.mach.getGpr s T.frame.sp = I.sp0 := I.get_sp (cert.bound nm) bsMem args
  have hmem : (T.mach.mem s =⋆
      Eq (bsMem.At 4096#64) ⋆
        T.Entry (T.mach.getGpr s T.frame.sp) I.ra0 (cert.bound nm) ⋆ emp) := by
    rw [hsp]
    exact I.mem_entry (cert.bound nm) bsMem args hbound hbs
  have hrun := hspec args (bsMem.At 4096#64) Q X hs s I.ra0 emp
    (I.argsIn (cert.bound nm) bsMem args hargs) (I.raReg (cert.bound nm) bsMem args)
    (hsp ▸ I.spEntry) hmem
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st (⟨hpc, rets, m', hQ, hrets, hrest, hm⟩ | ⟨sym', cs, xs, m', hX, _, hpc, hxs, _⟩)
  · rw [hsp] at hm
    exact hpost st (Or.inl ⟨hpc, rets, m', hQ, hrets, hrest, hm⟩)
  · exact hpost st (Or.inr ⟨sym', cs, xs, m', hX, hpc, hxs⟩)

/-- End-to-end closed-`LinkedCert` concrete-host non-vacuity runner combining
`fnSpec_noExit_of_linkedCert` on `cert.host` with `nv_run_of_fnSpec`. -/
theorem nv_run_of_linkedCert {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {nX maxB : Nat}
    {maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl mod [] [] nX maxB)
    (I : TargetInit T maxStack maxMem) (Γ : Env)
    (hacyc : mod.checkAcyclic = true)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hleg : LegalSigAll lt mod.fns)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns)
    (hmono : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X')
    (bsMem : List UInt8) (args : Tup Val f.as)
    (hbound : cert.bound f.name ≤ maxStack) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.assignArgs f.as).isSome = true)
    {Q : LeanQbe.T.Post f.rs} {X : XPost} (hs : Γ f.name f.as f.rs args (bsMem.At 4096#64) Q X)
    {post : T.mach.State → Prop}
    (hpost : ∀ st,
      ((T.mach.pc st = I.ra0 ∧
          ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
            T.Restored (I.initState (cert.bound f.name) bsMem args) (T.mach.data st) ∧
            (Eq m' ⋆ T.Exit I.sp0 (cert.bound f.name) ⋆ emp) (T.mach.mem (T.mach.data st))) ∨
        (∃ sym' cs xs m',
          X sym' cs xs m' ∧ T.mach.pc st = T.mach.labelAddr cert.host sym' ∧
            T.ArgsIn xs (T.mach.data st))) →
      post st) :
    Eventually (T.mach.step cert.host) post
      (T.mach.mkState (I.initState (cert.bound f.name) bsMem args)
        (T.mach.labelAddr cert.host f.name)) :=
  have ⟨_, hspec⟩ := fnSpec_noExit_of_linkedCert cert cert.host Γ 0
    cert.code_infix_host cert.labelsUnique hacyc hwf hleg hwp hf hmono
  nv_run_of_fnSpec cert I hspec bsMem args hbound hbs hargs hs hpost

private theorem checkFnsCallsOk_of_forall (exits : List Sym) (extSigs : List SigEntry) :
    ∀ (seen rest : List Fn),
      (∀ pre fn post, rest = pre ++ fn :: post →
        fn.callsOk ((seen ++ pre).map Fn.sig ++ extSigs) exits) →
      Module.checkFnsCallsOk exits extSigs (seen.map Fn.sig) rest = true
  | _, [], _ => rfl
  | seen, fn :: rest, h => by
    simp only [Module.checkFnsCallsOk, Bool.and_eq_true]
    constructor
    · have h0 := h [] fn rest rfl
      rw [List.append_nil] at h0
      exact Expr.checkCallsOk_of_callsOk _ h0
    · rw [show seen.map Fn.sig ++ [fn.sig] = (seen ++ [fn]).map Fn.sig by simp]
      refine checkFnsCallsOk_of_forall exits extSigs (seen ++ [fn]) rest fun pre fn' post hsp => ?_
      have h1 := h (fn :: pre) fn' post (by rw [hsp]; simp)
      simpa [List.append_assoc] using h1

/-- Recover `M.checkAcyclic = true` directly from any `ModuleOk Γ M`. -/
theorem checkAcyclic_of_moduleOk {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup,
    checkFnsCallsOk_of_forall _ _ [] _ fun p fn q hsp => ?_⟩
  simpa using (hM.fnsOk p fn q hsp).2.1

/-- `ModuleOk`-backed specialization of `nv_run_of_linkedCert`, discharging `checkAcyclic`, `Wf`,
and `Func.wp` automatically from `hM : ModuleOk Γ mod`. -/
theorem nv_run_of_moduleOk {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {nX maxB : Nat}
    {maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl mod [] [] nX maxB)
    (I : TargetInit T maxStack maxMem) {Γ : Env} (hM : ModuleOk Γ mod)
    (hleg : LegalSigAll lt mod.fns)
    {f : Fn} (hf : f ∈ mod.fns)
    (hmono : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X')
    (bsMem : List UInt8) (args : Tup Val f.as)
    (hbound : cert.bound f.name ≤ maxStack) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.assignArgs f.as).isSome = true)
    {Q : LeanQbe.T.Post f.rs} {X : XPost} (hs : Γ f.name f.as f.rs args (bsMem.At 4096#64) Q X)
    {post : T.mach.State → Prop}
    (hpost : ∀ st,
      ((T.mach.pc st = I.ra0 ∧
          ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
            T.Restored (I.initState (cert.bound f.name) bsMem args) (T.mach.data st) ∧
            (Eq m' ⋆ T.Exit I.sp0 (cert.bound f.name) ⋆ emp) (T.mach.mem (T.mach.data st))) ∨
        (∃ sym' cs xs m',
          X sym' cs xs m' ∧ T.mach.pc st = T.mach.labelAddr cert.host sym' ∧
            T.ArgsIn xs (T.mach.data st))) →
      post st) :
    Eventually (T.mach.step cert.host) post
      (T.mach.mkState (I.initState (cert.bound f.name) bsMem args)
        (T.mach.labelAddr cert.host f.name)) :=
  nv_run_of_linkedCert cert I Γ (checkAcyclic_of_moduleOk hM)
    (fun fn hfn => by
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfn
      exact (hM.fnsOk pre fn post hsp).1)
    hleg
    (fun fn hfn => by
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfn
      exact (hM.fnsOk pre fn post hsp).2.2)
    hf hmono bsMem args hbound hbs hargs hs hpost

end

@[expose] public section

/-- Generic arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization` certificate bundle
for a verified `QbeUnit`. -/
structure DualArchCert (x64Sem arm64Sem : NativeSem) (U : QbeUnit) where
  hx64Arch   : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real    : Realization x64Sem U
  arm64Real  : Realization arm64Sem U

end

public section

namespace DualArchCert

/-- Lift any `QbeCallSpec` over `U` simultaneously to `CodeImage.Spec` on both `x86-64` and
`AArch64`. -/
theorem dual_spec {x64Sem arm64Sem : NativeSem} {U : QbeUnit}
    (C : DualArchCert x64Sem arm64Sem U) {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost}
    (hx : fn ∈ C.x64Real.exports) (ha : fn ∈ C.arm64Real.exports)
    (hspec : QbeCallSpec U fn abi dom post) :
    C.x64Real.image.Spec x64Sem dom fn abi post ∧
    C.arm64Real.image.Spec arm64Sem dom fn abi post :=
  ⟨C.x64Real.lift hx hspec, C.arm64Real.lift ha hspec⟩

private theorem array_size1_eq {α : Type} [Inhabited α] {a b : Array α}
    (ha : a.size = 1) (hb : b.size = 1) (h0 : a[0]! = b[0]!) : a = b := by
  rcases a with ⟨la⟩; rcases b with ⟨lb⟩
  rcases la with _ | ⟨x, _ | _⟩ <;> simp at ha
  rcases lb with _ | ⟨y, _ | _⟩ <;> simp at hb
  have hxy : x = y := by simpa using h0
  subst hxy; rfl

/-- Generic single-output `NativeObs` equality from `rc ∈ {0, 1}`, matching `rc = 1 ↔ P`
acceptance predicate, deterministic `rc = 0` fallback bytes, and deterministic `rc = 1` output
bytes. -/
theorem obs_eq_of_single_out {obsX obsA : NativeObs} {P : Prop} {zeroBs : List UInt8}
    (hszX : obsX.outs.size = 1) (hszA : obsA.outs.size = 1)
    (hrcX : obsX.rc = 0#64 ∨ obsX.rc = 1#64) (hrcA : obsA.rc = 0#64 ∨ obsA.rc = 1#64)
    (h0X : obsX.rc = 0#64 → obsX.outs[0]! = zeroBs)
    (h0A : obsA.rc = 0#64 → obsA.outs[0]! = zeroBs)
    (hiffX : obsX.rc = 1#64 ↔ P) (hiffA : obsA.rc = 1#64 ↔ P)
    (h1eq : obsX.rc = 1#64 → obsA.rc = 1#64 → obsX.outs[0]! = obsA.outs[0]!) :
    obsX = obsA := by
  have hrc_eq : obsX.rc = obsA.rc := by
    rcases hrcX with hx0 | hx1 <;> rcases hrcA with ha0 | ha1
    · rw [hx0, ha0]
    · exact absurd (hiffX.mpr (hiffA.mp ha1)) (by rw [hx0]; decide)
    · exact absurd (hiffA.mpr (hiffX.mp hx1)) (by rw [ha0]; decide)
    · rw [hx1, ha1]
  have hout0_eq : obsX.outs[0]! = obsA.outs[0]! := by
    rcases hrcX with hx0 | hx1
    · rw [h0X hx0, h0A (hrc_eq ▸ hx0)]
    · exact h1eq hx1 (hrc_eq ▸ hx1)
  rcases obsX with ⟨rc1, outs1⟩; rcases obsA with ⟨rc2, outs2⟩
  dsimp only at hrc_eq hszX hszA hout0_eq
  rw [hrc_eq, array_size1_eq hszX hszA hout0_eq]

end DualArchCert

end

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.Target_Defined_def

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.Target_Entry_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.Target_Entry_def

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.Target_Exit_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.Target_Exit_def

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.Target_Restored_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.Target_Restored_def

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.Target_FnSpec_def

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.emit_eq_of_linkedCert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.emit_eq_of_linkedCert

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.fnSpec_noExit_of_linkedCert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.fnSpec_noExit_of_linkedCert

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.nv_run_of_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.nv_run_of_fnSpec

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.nv_run_of_linkedCert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.nv_run_of_linkedCert

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.checkAcyclic_of_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.checkAcyclic_of_moduleOk

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.nv_run_of_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.nv_run_of_moduleOk

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.DualArchCert.dual_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.DualArchCert.dual_spec

/-- info: 'LeanQbe.T.Examples.ArchClaimBundle.DualArchCert.obs_eq_of_single_out' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.ArchClaimBundle.DualArchCert.obs_eq_of_single_out

end LeanQbe.T.Examples.ArchClaimBundle
