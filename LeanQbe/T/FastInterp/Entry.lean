/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.VMLemmas
public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64VM
public import LeanQbe.T.FastInterp.ParallelCompile
public import LeanQbe.T.FastInterp.RB64
public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.RB64.Statements
import LeanQbe.T.FastInterp.RB64.WfLemmas
import LeanQbe.T.FastInterp.RB64.EmitLemmas
import LeanQbe.T.FastInterp.RB64.CompileLemmas
import LeanQbe.T.FastInterp.RB64.SlotAllocLemmas
import LeanQbe.T.FastInterp.RB64.BlockOptLemmas
import LeanQbe.T.FastInterp.RB64.ToFILemmas

/-!
# Verified Base-0 Fuel-Free FastInterp Entry API (`LeanQbe.T.FastInterp.Entry`)

Provides the fuel-free, proof-carrying, base-0 FastInterp runtime entry API and end-to-end
soundness theorems (`<= std3`, zero runtime `Nat` fuel, zero kernel evaluation of `compile`):
- `Spec6At`: canonical base-0 specification package at `(0, l1, l1, l2, l1+l2, n)` over
  `((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)` with `XPost := fun _ _ _ _ => False`.
- `VerifiedProg`, `Verified6`, and `Verified6.ofSpec`: proof-carrying bundle built from
  `Spec6At`, `ModuleOk`, and runtime `hc : compile M = .ok P` (backed directly by the strict
  native `RB64S` pipeline: `QbeToRB64.compileModule ≫ RB64.slotAlloc ≫ RB64.optProg ≫ Prog.toFI`).
- `runFastInterpWith`: zero-copy continuation-passing entry over `VM.runSafe`.
- `runFastInterpRc` / `runFastInterp`: return-code-only and `(rc, out)` slice wrappers.
- `runFastInterpWith_sound`, `runFastInterpRc_post`, `runFastInterp_post`, and
  `runFastInterp_eq_expected`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Canonical Base-0 Arguments & `Spec6At` -/

/-- Canonical 6-argument `base = 0` IR tuple `(0, len1, len1, len2, len1 + len2, outlen)`. -/
@[expose] public def canonArgs (len1 len2 outlen : Nat) :
    Tup Val [i64, i64, i64, i64, i64, i64] :=
  (p1, p2 len1, p2 len1, BitVec.ofNat 64 len2, po len1 len2, BitVec.ofNat 64 outlen, ())

/-- Canonical 6-argument `base = 0` encoded `UInt64` argument list for `initVMState`. -/
@[expose] public def canonArgsList (len1 len2 outlen : Nat) : List UInt64 :=
  [p1U64, p2U64 len1, p2U64 len1, UInt64.ofNat len2, poU64 len1 len2, UInt64.ofNat outlen]

/-- Canonical `base = 0` FastInterp specification package for a 6-argument function `fn` in `M`
evaluated at `(0, len1, len1, len2, len1 + len2, n)` over `(bs1 ++ bs2 ++ zeros n).At 0#64`. -/
public structure Spec6At (Γ : Env) (M : Module) (fn : Fn)
    (Pre : List UInt8 → List UInt8 → Nat → Prop)
    (Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop) : Prop where
  sig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64]
  wp  : ∀ bs1 bs2 n, Pre bs1 bs2 n → bs1.length + bs2.length + n < 2 ^ 64 →
    Func.wp (Env.ofModule M Γ) fn.body
      (sig.1 ▸ canonArgs bs1.length bs2.length n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
      (fun r m' => Post bs1 bs2 n (sig.2 ▸ r).1 m')
      (fun _ _ _ _ => False)

/-- Build a `Spec6At` directly from any address-polymorphic specification. -/
public theorem Spec6At.ofAllAddrs {Γ : Env} {M : Module} {fn : Fn}
    {AddrOk : BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hsig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64])
    (haddr : ∀ l1 l2 n, l1 + l2 + n < 2 ^ 64 → AddrOk p1 (p2 l1) (po l1 l2))
    (hwp : ∀ bs1 bs2 n p1' p2' po' m,
      Pre bs1 bs2 n → AddrOk p1' p2' po' →
      p1'.toNat + bs1.length < 2 ^ 64 →
      p2'.toNat + bs2.length < 2 ^ 64 →
      po'.toNat + n < 2 ^ 64 →
      (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ region po' n) m →
      Func.wp (Env.ofModule M Γ) fn.body
        (hsig.1 ▸ (p1', BitVec.ofNat 64 bs1.length, p2', BitVec.ofNat 64 bs2.length,
          po', BitVec.ofNat 64 n, ()))
        m (fun r m' => Post bs1 bs2 n (hsig.2 ▸ r).1 m') (fun _ _ _ _ => False)) :
    Spec6At Γ M fn Pre Post := by
  refine ⟨hsig, fun bs1 bs2 n hPre hfit => ?_⟩
  have h0 : p1.toNat + bs1.length < 2 ^ 64 := by
    change 0 + bs1.length < 2 ^ 64
    rw [Nat.zero_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ bs2.length) (Nat.le_add_right _ n))
      hfit
  have h12 : bs1.length + bs2.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ n) hfit
  have h1 : (p2 bs1.length).toNat + bs2.length < 2 ^ 64 := by
    rw [p2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h12)]
    exact h12
  have h2 : (po bs1.length bs2.length).toNat + n < 2 ^ 64 := by
    rw [po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h12]
    exact hfit
  exact hwp bs1 bs2 n p1 (p2 bs1.length) (po bs1.length bs2.length)
    ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    hPre (haddr bs1.length bs2.length n hfit) h0 h1 h2
    (by simpa [p1] using layout_sep bs1 bs2 n (Nat.le_of_lt hfit))

/-! ## 2. `VM.runSafe` Helpers & Native `RB64S` `compile` Soundness -/

/-- Proof irrelevance of `VM.runSafe` with respect to the `SafeHalts` certificate. -/
public theorem runSafe_irrel {P : Prog} {s : VM.State}
    (h1 h2 : VM.SafeHalts P s) :
    VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount h1 =
    VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount h2 :=
  congrArg (VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount) (Subsingleton.elim h1 h2)

private theorem runSafeIn_mem_size {P : Prog} {n : Nat} {s : VM.State}
    (hn : VM.SafeHaltsIn P n s) (h : VM.SafeHalts P s) :
    (VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount h).2.size = s.mem.size := by
  induction hn with
  | zero hs hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    have hstep := VM.stepSafe_mem_size P _ hs
    have hd' : VM.stepSafe P _ h.safeStep = .done rs mem := by
      simpa [Subsingleton.elim h.safeStep hs] using hd
    rw [hd] at hstep
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]; split
    · next rs1 mem1 heq => cases heq.symm.trans hd'; exact hstep
    · next pc1 hi1 mem1 stk1 rc1 heq => cases heq.symm.trans hd'
  | succ hs _ ih =>
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]; split
    · next rs1 mem1 heq =>
      have hsz := VM.stepSafe_mem_size P _ h.safeStep
      rw [heq] at hsz; exact hsz
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have hs' : VM.stepSafe P _ hs = .next ⟨pc1, hi1, mem1, stk1, rc1⟩ := by
        simpa [Subsingleton.elim h.safeStep hs] using heq
      have hszStep := VM.stepSafe_mem_size P _ hs
      rw [hs'] at hszStep
      have hih := ih _ hs' (h.next heq)
      rw [← VM.runSafe_eq_slow (lo := ())]
      exact hih.trans hszStep

/-- Fuel-free `VM.runSafe` preserves linear memory `ByteArray.size`. -/
public theorem runSafe_mem_size {P : Prog} {s : VM.State} (h : VM.SafeHalts P s) :
    (VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount h).2.size = s.mem.size := by
  obtain ⟨n, hn⟩ := h
  exact runSafeIn_mem_size hn ⟨n, hn⟩

/-! ## 3. `VerifiedProg`, `VerifiedModProp`, & `Verified6` Bundle -/

/-- Multi-entry bytecode refinement proposition witnessing that `P` is a well-formed, closed, sound
compilation of `M`. -/
public structure VerifiedModProp (M : Module) (P : Prog) : Prop where
  wf : Prog.wf P = true
  closed : P.closed = true
  noStackAlloc : ModuleNoStackAlloc M
  fnSpec : ∀ {g : Fn}, g ∈ M.fns →
    ∃ idx info, P.findFn g.name = some idx ∧ P.fns[idx]? = some info ∧
      info.arity.toNat = g.as.length
  compileSound : ∀ {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m : Mem 64}
    {res : Tup Val g.rs} {m' : Mem 64},
    g ∈ M.fns → interpFn M fuel g args m = .ok res m' →
    ∃ steps, AVM.run P steps (AVM.init P g.name (encTup args) m) = .done (encTup res) m'

/-- Construct `VerifiedModProp M P` from a split `QbeToRB64.compileModule` + `RB64.lower`
pipeline (`<= std3`, zero kernel unfolding). -/
public theorem VerifiedModProp.ofRB64Split {M : Module} {R : RB64.Prog} {P : Prog}
    (hc : QbeToRB64.compileModule M = .ok R) (hl : RB64.lower R = .ok P) :
    VerifiedModProp M P :=
  let hSpec := RB64.rb64_verifiedModSpec_of RB64.compileModule_wf
    (RB64.compileModule_sound_of_bundle RB64.emitSoundBundle)
    RB64.lower_shape RB64.lower_sound hc hl
  { wf := hSpec.wf
    closed := hSpec.closed
    noStackAlloc := ⟨List.all_eq_true.mpr fun fn hfn =>
      tflat_noStackAlloc_of_fiSupported (reifyFunc fn.body) (RB64.compileModule_fiSupported hc hfn)⟩
    fnSpec := hSpec.fnSpec
    compileSound := hSpec.compileSound }

/-- Construct `VerifiedModProp M P` directly from `RB64.compileModuleToLIR M = .ok P`
(`QBE IR → RB64 → FastInterp.Prog`, `<= std3`, zero kernel unfolding). -/
public theorem VerifiedModProp.ofRB64 {M : Module} {P : Prog}
    (hc : RB64.compileModuleToLIR M = .ok P) : VerifiedModProp M P := by
  unfold RB64.compileModuleToLIR at hc
  cases hC : QbeToRB64.compileModule M with
  | error e => simp only [hC] at hc; cases hc
  | ok R =>
    simp only [hC] at hc
    cases hL : RB64.lower R with
    | error e => simp only [hL] at hc; cases hc
    | ok P' =>
      simp only [hL] at hc
      cases hc
      exact VerifiedModProp.ofRB64Split hC hL

private theorem optProg_fn_getElem? (P : RB64.Prog) (truncSt4 : Bool)
    (protFn : RB64.Prog → Array (Array Bool) × Array Bool) {idx : Nat} {fn : RB64.FnInfo}
    (hget : P.fns[idx]? = some fn) :
    ∃ fn', (RB64.optProg P truncSt4 protFn).fns[idx]? = some fn' ∧
      fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount := by
  have hi : idx < P.fns.size := by
    rcases Nat.lt_or_ge idx P.fns.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hget; cases hget
  have hfnEq : P.fns[idx] = fn := by
    rw [Array.getElem?_eq_getElem hi] at hget; exact Option.some.inj hget
  obtain ⟨_, hsz, hfnSpec⟩ := RB64.optProg_fn_spec P truncSt4 protFn
  have hi' : idx < (RB64.optProg P truncSt4 protFn).fns.size := hsz.symm ▸ hi
  refine ⟨(RB64.optProg P truncSt4 protFn).fns[idx]'hi', Array.getElem?_eq_getElem hi', ?_⟩
  have hspec := hfnSpec idx hi
  simpa [hfnEq] using hspec

/-- Construct `VerifiedModProp M (RB64.optRB64 R ...).toFI` from `QbeToRB64.compileModule M = .ok R`
through the native verified `RB64S` pipeline (`RB64.slotAlloc ≫ RB64.optProg ≫ Prog.toFI`,
`<= std3`, zero legacy FI mid-tier passes). -/
public theorem VerifiedModProp.ofRB64Prog {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R)
    (useSlotAlloc : Bool := true) (useBlockOpt : Bool := true) (truncSt4 : Bool := true) :
    VerifiedModProp M (RB64.optRB64 R useSlotAlloc useBlockOpt truncSt4).toFI := by
  obtain ⟨hRwf, hRcl, _, hRfn⟩ := RB64.compileModule_wf hc
  let r1 := if useSlotAlloc then RB64.slotAlloc R else R
  let r2 := if useBlockOpt then RB64.optProg r1 truncSt4 RB64.fiKernelProt else r1
  have hr1Wf : r1.wf = true := by
    dsimp only [r1]; cases useSlotAlloc
    · exact hRwf
    · exact RB64.slotAlloc_wf R hRwf
  have hr1Cl : r1.closed = true := by
    dsimp only [r1]; cases useSlotAlloc
    · exact hRcl
    · exact RB64.slotAlloc_closed R hRcl
  have hr2Wf : r2.wf = true := by
    dsimp only [r2]; cases useBlockOpt
    · exact hr1Wf
    · exact RB64.optProg_wf r1 hr1Wf truncSt4 RB64.fiKernelProt
  have hr2Cl : r2.closed = true := by
    dsimp only [r2]; cases useBlockOpt
    · exact hr1Cl
    · exact RB64.optProg_closed r1 hr1Cl truncSt4 RB64.fiKernelProt
  refine
    { wf := RB64.prog_toFI_wf hr2Wf
      closed := RB64.prog_toFI_closed hr2Cl
      noStackAlloc := ⟨List.all_eq_true.mpr fun fn hfn =>
        tflat_noStackAlloc_of_fiSupported (reifyFunc fn.body)
          (RB64.compileModule_fiSupported hc hfn)⟩
      fnSpec := ?_
      compileSound := ?_ }
  · intro g hg
    obtain ⟨idx, rInfo, hRfind, hRget, hRar, _, _⟩ := hRfn hg
    have ⟨h1Find, info1, h1Get, h1Ar⟩ :
        r1.findFn g.name = some idx ∧
          ∃ info1, r1.fns[idx]? = some info1 ∧ info1.arity = rInfo.arity := by
      dsimp only [r1]
      cases useSlotAlloc
      · exact ⟨hRfind, rInfo, hRget, rfl⟩
      · obtain ⟨hf1, i1, hg1, har1, _⟩ := RB64.slotAlloc_fn_spec R g.name hRfind hRget
        exact ⟨hf1, i1, hg1, har1⟩
    have ⟨h2Find, info2, h2Get, h2Ar⟩ :
        r2.findFn g.name = some idx ∧
          ∃ info2, r2.fns[idx]? = some info2 ∧ info2.arity = info1.arity := by
      dsimp only [r2]
      cases useBlockOpt
      · exact ⟨h1Find, info1, h1Get, rfl⟩
      · obtain ⟨i2, hg2, har2, _⟩ := optProg_fn_getElem? r1 truncSt4 RB64.fiKernelProt h1Get
        exact ⟨by
            simp only [↓reduceIte]
            rw [RB64.optProg_findFn r1 g.name truncSt4 RB64.fiKernelProt, h1Find],
          i2, hg2, har2⟩
    exact ⟨idx, info2, h2Find, h2Get, by rw [h2Ar, h1Ar]; exact hRar⟩
  · intro g fuel args m res m' hg hrun
    obtain ⟨s0, h0⟩ := RB64.compileModule_sound_of_bundle RB64.emitSoundBundle hc hg hrun
    obtain ⟨s1, h1⟩ : ∃ steps, RB64.run r1 steps (RB64.init r1 g.name (encTup args) m) =
        .done (encTup res) m' := by
      dsimp only [r1]
      cases useSlotAlloc
      · exact ⟨s0, h0⟩
      · exact RB64.slotAlloc_sound hRwf hRcl h0
    obtain ⟨s2, h2⟩ : ∃ steps, RB64.run r2 steps (RB64.init r2 g.name (encTup args) m) =
        .done (encTup res) m' := by
      dsimp only [r2]
      cases useBlockOpt
      · exact ⟨s1, h1⟩
      · exact RB64.optProg_sound hr1Wf truncSt4 RB64.fiKernelProt h1
    exact ⟨s2, (RB64.toFI_run_eq hr2Wf hr2Cl s2 g.name (encTup args) m).trans h2⟩

/-- Construct `VerifiedModProp M P` directly from `RB64.compileModuleOpt M ... = .ok P`
(`QBE IR → RB64 → RB64.slotAlloc → RB64.optProg → Prog.toFI`, `<= std3`, zero kernel unfolding). -/
public theorem VerifiedModProp.ofRB64Opt {M : Module} {P : Prog}
    {useSlotAlloc useBlockOpt truncSt4 : Bool}
    (hc : RB64.compileModuleOpt M useSlotAlloc useBlockOpt truncSt4 = .ok P) :
    VerifiedModProp M P := by
  unfold RB64.compileModuleOpt at hc
  cases hC : QbeToRB64.compileModule M with
  | error e => simp only [hC] at hc; cases hc
  | ok R =>
    simp only [hC] at hc
    cases hc
    exact VerifiedModProp.ofRB64Prog hC useSlotAlloc useBlockOpt truncSt4

/-- Construct `VerifiedModProp M P` from `compile M = .ok P` (backed directly by `RB64S`). -/
public theorem VerifiedModProp.ofCompile {M : Module} {P : Prog}
    (hc : compile M = .ok P) : VerifiedModProp M P :=
  VerifiedModProp.ofRB64Opt hc

/-- Well-formedness of `FastInterp.compile M = .ok P` (`<= std3`). -/
public theorem compile_wf {M : Module} {P : Prog} (hc : compile M = .ok P) :
    Prog.wf P = true :=
  (VerifiedModProp.ofCompile hc).wf

/-- Compiled bytecode programs always satisfy `Prog.closed P = true` (`<= std3`). -/
public theorem compile_closed {M : Module} {P : Prog} (hc : compile M = .ok P) :
    P.closed = true :=
  (VerifiedModProp.ofCompile hc).closed

/-- Every successfully compiled FastInterp module contains no `.stackalloc` nodes (`<= std3`). -/
public theorem compile_noStackAlloc {M : Module} {P : Prog} (hc : compile M = .ok P) :
    ModuleNoStackAlloc M :=
  (VerifiedModProp.ofCompile hc).noStackAlloc

/-- Top-level `FlatInterp.interpFn → FastInterp.AVM.run` compilation soundness for
`FastInterp.compile` (`QBE IR → RB64 → RB64.slotAlloc → RB64.optProg → Prog.toFI`, `<= std3`). -/
public theorem compile_sound {M : Module} {P : Prog} (hc : compile M = .ok P)
    {fn : Fn} {fuel : Nat} {args : Tup Val fn.as} {m : Mem 64} {res : Tup Val fn.rs}
    {m' : Mem 64} (hfn : fn ∈ M.fns) (hrun : interpFn M fuel fn args m = .ok res m') :
    ∃ steps, AVM.run P steps (AVM.init P fn.name (encTup args) m) = .done (encTup res) m' :=
  (VerifiedModProp.ofCompile hc).compileSound hfn hrun

/-- Parallel `FastInterp.compilePar` produces the exact same `Except CompileError Prog` as
sequential `FastInterp.compile` (`<= std3`). -/
public theorem compilePar_eq (M : Module) (workers : Nat := 24) (threshold : Nat := 16) :
    compilePar M workers threshold = compile M := by
  unfold compilePar compile RB64.compileModuleOptPar RB64.compileModuleOpt
  rw [RB64.compileModulePar_eq]
  cases QbeToRB64.compileModule M with
  | error _ => rfl
  | ok R =>
    dsimp only [RB64.optRB64Par, RB64.optRB64]
    simp [RB64.slotAllocPar_eq, RB64.optProgPar_eq]

/-- Direct `compileFlat externs fns` equals `compile ⟨fns.map TFlatFn.toFn, externs, exits, rodata⟩`
whenever all `fns` pass `TFlatFn.wfCheck` (`0` `reifyFunc` round-trips, `<= std3`). -/
public theorem compileFlat_eq (externs : List Extern) (exits : List Sym)
    (fns : List TFlatFn) (hwf : ∀ f ∈ fns, f.wfCheck = true)
    {rodata : List RodataDef} :
    compileFlat externs fns = compile ⟨fns.map TFlatFn.toFn, externs, exits, rodata⟩ := by
  unfold compileFlat compile RB64.compileModuleOpt
  rw [RB64.compileFlat_eq_compileModule externs exits rodata fns hwf]

/-- Abstract bytecode refinement bundle witnessing that `P` is a well-formed, closed, sound
compilation of module `M` satisfying `(Pre, Post)` at entry `fn`. -/
public structure VerifiedProg (M : Module) (P : Prog) (fn : Fn)
    (Pre : List UInt8 → List UInt8 → Nat → Prop)
    (Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop) : Prop where
  wf : Prog.wf P = true
  closed : P.closed = true
  noStackAlloc : ModuleNoStackAlloc M
  fnSpec : ∀ {g : Fn}, g ∈ M.fns →
    ∃ idx info, P.findFn g.name = some idx ∧ P.fns[idx]? = some info ∧
      info.arity.toNat = g.as.length
  compileSound : ∀ {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m : Mem 64}
    {res : Tup Val g.rs} {m' : Mem 64},
    g ∈ M.fns → interpFn M fuel g args m = .ok res m' →
    ∃ steps, AVM.run P steps (AVM.init P g.name (encTup args) m) = .done (encTup res) m'
  avmSpec : ∀ (bs1 bs2 : List UInt8) (n : Nat),
    Pre bs1 bs2 n → bs1.length + bs2.length + n < 2 ^ 64 →
    ∃ (steps : Nat) (rc : BitVec 64) (m' : Mem 64),
      AVM.run P steps
        (AVM.init P fn.name (canonArgsList bs1.length bs2.length n)
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)) =
        .done [UInt64.ofBitVec rc] m' ∧
      Post bs1 bs2 n rc m'

/-- Proof-carrying verified base-0 FastInterp bundle (`<= std3`, zero runtime `Nat` fuel). -/
public structure Verified6 where
  M : Module
  P : Prog
  fn : Fn
  entryIdx : Nat
  entryInfo : FnInfo
  Pre : List UInt8 → List UInt8 → Nat → Prop
  Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop
  hComp : VerifiedProg M P fn Pre Post
  hfn : fn ∈ M.fns
  hSig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64]
  hFind : P.findFn fn.name = some entryIdx
  hEntry : P.fns[entryIdx]? = some entryInfo
  hHalts : ∀ (bs1 bs2 : ByteArray) (n : Nat),
    Pre bs1.data.toList bs2.data.toList n →
    bs1.size + bs2.size + n < USize.size →
    VM.SafeHalts P
      (initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n))
  hSound : ∀ (bs1 bs2 : ByteArray) (n : Nat)
    (_hPre : Pre bs1.data.toList bs2.data.toList n)
    (_hFit : bs1.size + bs2.size + n < USize.size)
    (hs : VM.SafeHalts P
      (initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n))),
    let s0 := initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n)
    let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
    ∃ (rc : UInt64) (m' : Mem 64),
      res.1 = [rc] ∧ MemRefines res.2 m' ∧
      Post bs1.data.toList bs2.data.toList n rc.toBitVec m'

private theorem u64_ofNat_mod64 (k : Nat) :
    UInt64.ofNat (k % 2 ^ 64) = UInt64.ofNat k := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.toNat_ofNat']

private theorem encTup_canonArgs (len1 len2 outlen : Nat) :
    encTup (canonArgs len1 len2 outlen) = canonArgsList len1 len2 outlen := by
  simp only [canonArgs, canonArgsList, encTup, encVal, p1, p2, po, p1U64, p2U64, poU64,
    BitVec.toNat_ofNat, u64_ofNat_mod64]
  rfl

private theorem encTup_cast_eq {ts : List Ty} (h : ts = [i64, i64, i64, i64, i64, i64])
    (xs : Tup Val [i64, i64, i64, i64, i64, i64]) :
    encTup (h ▸ xs) = encTup xs := by
  cases h; rfl

private theorem encTup_ret_i64 {rs : List Ty} (h : rs = [i64]) (r : Tup Val rs) :
    encTup r = [UInt64.ofBitVec (h ▸ r).1] := by
  cases h
  rcases r with ⟨v, ⟨⟩⟩
  simp only [encTup, encVal]
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem entry_u64_ofBitVec_toBitVec (x : BitVec 64) :
    (UInt64.ofBitVec x).toBitVec = x := rfl

/-- Lift any `VerifiedModProp M P` witness into `VerifiedProg M P fn Pre Post` (`<= std3`). -/
public theorem VerifiedProg.ofVerifiedModProp {Γ : Env} {M : Module} {P : Prog} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    (hm : VerifiedModProp M P) : VerifiedProg M P fn Pre Post where
  wf := hm.wf
  closed := hm.closed
  noStackAlloc := hm.noStackAlloc
  fnSpec := hm.fnSpec
  compileSound := hm.compileSound
  avmSpec := by
    intro bs1 bs2 n hPre hfit64
    have hwp := hspec.wp bs1 bs2 n hPre hfit64
    haveI := hm.noStackAlloc
    obtain ⟨fuel, res, m', hrun, hpost⟩ := interpFn_terminates_of_wp hM hext hfn hwp
    have hAVM := hm.compileSound hfn hrun
    rw [encTup_cast_eq hspec.sig.1, encTup_canonArgs, encTup_ret_i64 hspec.sig.2] at hAVM
    obtain ⟨steps, hrunAVM⟩ := hAVM
    exact ⟨steps, (hspec.sig.2 ▸ res).1, m', hrunAVM, hpost⟩

/-- Build a `VerifiedProg` witness from `ModuleOk`, `Spec6At`, and `compile M = .ok P`. -/
public theorem VerifiedProg.ofSpec {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile M = .ok P) : VerifiedProg M P fn Pre Post :=
  VerifiedProg.ofVerifiedModProp hM hext hfn hspec (VerifiedModProp.ofCompile hc)

private theorem verifiedProg_core {M : Module} {P : Prog} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hr : VerifiedProg M P fn Pre Post)
    (hfn : fn ∈ M.fns) (hSig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64])
    {entryIdx : Nat} {entryInfo : FnInfo}
    (hFind : P.findFn fn.name = some entryIdx)
    (hEntry : P.fns[entryIdx]? = some entryInfo)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    ∃ (hs : VM.SafeHalts P
      (initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n))),
      let s0 := initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n)
      let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      ∃ (rc : UInt64) (m' : Mem 64),
        res.1 = [rc] ∧ MemRefines res.2 m' ∧
        Post bs1.data.toList bs2.data.toList n rc.toBitVec m' := by
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have hfit64 : bs1.data.toList.length + bs2.data.toList.length + n < 2 ^ 64 := by
    rw [hl1, hl2]; exact Nat.lt_of_lt_of_le hFit USize.size_le
  obtain ⟨steps, rc, m', hrunAVM, hpost⟩ :=
    hr.avmSpec bs1.data.toList bs2.data.toList n hPre hfit64
  rw [hl1, hl2] at hrunAVM
  obtain ⟨idx', info', hfind', hpfns', harEq⟩ := hr.fnSpec hfn
  have hidxEq : entryIdx = idx' := Option.some.inj (hFind.symm.trans hfind')
  subst hidxEq
  have hinfoEq : entryInfo = info' := Option.some.inj (hEntry.symm.trans hpfns')
  subst hinfoEq
  have hargsLen : (canonArgsList bs1.size bs2.size n).length ≤ entryInfo.arity.toNat := by
    rw [harEq, hSig.1]; exact Nat.le_refl _
  have hmemSz : (initMemRaw bs1 bs2 n).size < USize.size := by
    rw [initMemRaw_size]; exact hFit
  have hmemRef : MemRefines (initMemRaw bs1 bs2 n)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) := by
    simpa [p1] using initMemRaw_refines bs1 bs2 n hFit
  have hRel := stateRel_of_init hr.wf hr.closed hFind hEntry hargsLen hmemSz hmemRef
  obtain ⟨hs, hrs, href'⟩ := vm_refines hr.wf hRel hrunAVM
  refine ⟨hs, UInt64.ofBitVec rc, m', hrs, href', ?_⟩
  rw [entry_u64_ofBitVec_toBitVec]
  exact hpost

/-- `SafeHalts` proof obligation from any `VerifiedProg` witness. -/
public theorem verifiedProg_halts {M : Module} {P : Prog} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hr : VerifiedProg M P fn Pre Post)
    (hfn : fn ∈ M.fns) (hSig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64])
    {entryIdx : Nat} {entryInfo : FnInfo}
    (hFind : P.findFn fn.name = some entryIdx)
    (hEntry : P.fns[entryIdx]? = some entryInfo) :
    ∀ (bs1 bs2 : ByteArray) (n : Nat),
      Pre bs1.data.toList bs2.data.toList n →
      bs1.size + bs2.size + n < USize.size →
      VM.SafeHalts P
        (initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n)) :=
  fun bs1 bs2 n hPre hFit =>
    (verifiedProg_core hr hfn hSig hFind hEntry bs1 bs2 n hPre hFit).1

/-- End-to-end soundness proof obligation from any `VerifiedProg` witness. -/
public theorem verifiedProg_sound {M : Module} {P : Prog} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hr : VerifiedProg M P fn Pre Post)
    (hfn : fn ∈ M.fns) (hSig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64])
    {entryIdx : Nat} {entryInfo : FnInfo}
    (hFind : P.findFn fn.name = some entryIdx)
    (hEntry : P.fns[entryIdx]? = some entryInfo) :
    ∀ (bs1 bs2 : ByteArray) (n : Nat)
      (_hPre : Pre bs1.data.toList bs2.data.toList n)
      (_hFit : bs1.size + bs2.size + n < USize.size)
      (hs : VM.SafeHalts P
        (initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n))),
      let s0 := initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n)
      let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      ∃ (rc : UInt64) (m' : Mem 64),
        res.1 = [rc] ∧ MemRefines res.2 m' ∧
        Post bs1.data.toList bs2.data.toList n rc.toBitVec m' := by
  intro bs1 bs2 n hPre hFit hs
  obtain ⟨hs0, rc, m', hrs, href, hpost⟩ :=
    verifiedProg_core hr hfn hSig hFind hEntry bs1 bs2 n hPre hFit
  have hirr := runSafe_irrel hs hs0
  refine ⟨rc, m', ?_, ?_, hpost⟩
  · exact (congrArg Prod.fst hirr).trans hrs
  · exact (congrArg Prod.snd hirr) ▸ href

/-- `SafeHalts` proof obligation for `Verified6.ofSpec`. -/
public theorem ofSpec_halts {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile M = .ok P)
    {entryIdx : Nat} {entryInfo : FnInfo}
    (hFind : P.findFn fn.name = some entryIdx)
    (hEntry : P.fns[entryIdx]? = some entryInfo) :
    ∀ (bs1 bs2 : ByteArray) (n : Nat),
      Pre bs1.data.toList bs2.data.toList n →
      bs1.size + bs2.size + n < USize.size →
      VM.SafeHalts P
        (initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n)) :=
  verifiedProg_halts (VerifiedProg.ofSpec hM hext hfn hspec hc) hfn hspec.sig hFind hEntry

/-- End-to-end soundness proof obligation for `Verified6.ofSpec`. -/
public theorem ofSpec_sound {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile M = .ok P)
    {entryIdx : Nat} {entryInfo : FnInfo}
    (hFind : P.findFn fn.name = some entryIdx)
    (hEntry : P.fns[entryIdx]? = some entryInfo) :
    ∀ (bs1 bs2 : ByteArray) (n : Nat)
      (_hPre : Pre bs1.data.toList bs2.data.toList n)
      (_hFit : bs1.size + bs2.size + n < USize.size)
      (hs : VM.SafeHalts P
        (initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n))),
      let s0 := initVMState entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n)
      let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      ∃ (rc : UInt64) (m' : Mem 64),
        res.1 = [rc] ∧ MemRefines res.2 m' ∧
        Post bs1.data.toList bs2.data.toList n rc.toBitVec m' :=
  verifiedProg_sound (VerifiedProg.ofSpec hM hext hfn hspec hc) hfn hspec.sig hFind hEntry

public theorem verifiedModProp_findFn {M : Module} {P : Prog} {fn : Fn}
    (hm : VerifiedModProp M P) (hfn : fn ∈ M.fns) :
    P.findFn fn.name = some ((P.findFn fn.name).getD 0) := by
  obtain ⟨idx, _, hfind, _⟩ := hm.fnSpec hfn
  simp [hfind]

public theorem verifiedModProp_entryInfo {M : Module} {P : Prog} {fn : Fn}
    (hm : VerifiedModProp M P) (hfn : fn ∈ M.fns) :
    let idx := (P.findFn fn.name).getD 0
    P.fns[idx]? = some (P.fns[idx]?.getD default) := by
  obtain ⟨idx, info, hfind, hpfns, _⟩ := hm.fnSpec hfn
  simp [hfind, hpfns]

public theorem ofSpec_findFn {M : Module} {P : Prog} {fn : Fn}
    (hc : compile M = .ok P) (hfn : fn ∈ M.fns) :
    P.findFn fn.name = some ((P.findFn fn.name).getD 0) :=
  verifiedModProp_findFn (VerifiedModProp.ofCompile hc) hfn

public theorem ofSpec_entryInfo {M : Module} {P : Prog} {fn : Fn}
    (hc : compile M = .ok P) (hfn : fn ∈ M.fns) :
    let idx := (P.findFn fn.name).getD 0
    P.fns[idx]? = some (P.fns[idx]?.getD default) :=
  verifiedModProp_entryInfo (VerifiedModProp.ofCompile hc) hfn

/-- Construct a `Verified6` bundle from any `VerifiedModProp M P` witness (`<= std3`). -/
@[expose] public def Verified6.ofVerifiedModProp {Γ : Env} {M : Module} {P : Prog} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    (hm : VerifiedModProp M P) : Verified6 :=
  { M := M
    P := P
    fn := fn
    entryIdx := (P.findFn fn.name).getD 0
    entryInfo := P.fns[(P.findFn fn.name).getD 0]?.getD default
    Pre := Pre
    Post := Post
    hComp := VerifiedProg.ofVerifiedModProp hM hext hfn hspec hm
    hfn := hfn
    hSig := hspec.sig
    hFind := verifiedModProp_findFn hm hfn
    hEntry := verifiedModProp_entryInfo hm hfn
    hHalts := verifiedProg_halts (VerifiedProg.ofVerifiedModProp hM hext hfn hspec hm) hfn
      hspec.sig (verifiedModProp_findFn hm hfn) (verifiedModProp_entryInfo hm hfn)
    hSound := verifiedProg_sound (VerifiedProg.ofVerifiedModProp hM hext hfn hspec hm) hfn
      hspec.sig (verifiedModProp_findFn hm hfn) (verifiedModProp_entryInfo hm hfn) }

/-- Construct a `Verified6` bundle directly from `Spec6At`, `ModuleOk`, and runtime
`hc : compile M = .ok P` (zero kernel evaluation of `compile`). -/
@[expose] public def Verified6.ofSpec {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile M = .ok P) : Verified6 :=
  Verified6.ofVerifiedModProp hM hext hfn hspec (VerifiedModProp.ofCompile hc)

/-- Construct a `Verified6` bundle directly from `Spec6At`, `ModuleOk`, and parallel
`Task.spawn` runtime compilation `hc : compilePar M workers threshold = .ok P`. -/
@[expose] public def Verified6.ofSpecPar {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold)
    (hc : compilePar M workers threshold = .ok P) : Verified6 :=
  Verified6.ofSpec hM hext hfn hspec ((compilePar_eq M workers threshold).symm.trans hc)

/-! ## 4. Fast Doubling Zero-Buffer & Memory Init (`fiZerosBA`, `initMemRawFast`) -/

public def fiZerosSeed : ByteArray :=
  ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private theorem fiZerosSeed_size : fiZerosSeed.size = 64 := rfl

private theorem fiZerosSeed_zero : ∀ i (h : i < fiZerosSeed.size), fiZerosSeed[i] = 0 := by
  have heq : fiZerosSeed.data = Array.replicate 64 0 := rfl
  intro i hi
  show fiZerosSeed.data[i] = 0
  simp only [heq, Array.getElem_replicate]

private theorem copySlice_self_size (acc : ByteArray) (len : Nat) (hlen : len ≤ acc.size) :
    (acc.copySlice 0 acc acc.size len false).size = acc.size + len := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
  change min acc.size acc.size - 0 + (min (0 + len) acc.size - 0) +
    (min acc.size acc.size - (acc.size + min len (acc.size - 0))) = acc.size + len
  rw [Nat.min_self, Nat.sub_zero, Nat.zero_add, Nat.min_eq_left hlen, Nat.sub_zero,
    Nat.sub_eq_zero_of_le (Nat.le_add_right acc.size _), Nat.add_zero]

private theorem copySlice_self_zero (acc : ByteArray) (len : Nat) (hlen : len ≤ acc.size)
    (hz : ∀ j (hj : j < acc.size), acc[j] = 0) :
    ∀ i (hi : i < (acc.copySlice 0 acc acc.size len false).size),
      (acc.copySlice 0 acc acc.size len false)[i] = 0 := by
  intro i hi
  have heq : acc.copySlice 0 acc acc.size len false =
      acc ++ acc.extract 0 len ++
        acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size := by
    simpa [ByteArray.extract_zero_size, Nat.zero_add] using
      (ByteArray.copySlice_eq_append (src := acc) (srcOff := 0) (dest := acc)
        (destOff := acc.size) (len := len) (exact := false))
  have hsz3 : (acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size).size = 0 := by
    rw [ByteArray.size_extract]
    change min acc.size acc.size - (acc.size + min len (acc.size - 0)) = 0
    rw [Nat.min_self]
    exact Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)
  have hsz12 : (acc ++ acc.extract 0 len).size = acc.size + len := by
    rw [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left hlen, Nat.sub_zero]
  have hi' : i < (acc ++ acc.extract 0 len ++
      acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size).size := by
    rwa [← heq]
  have hi12 : i < (acc ++ acc.extract 0 len).size := by
    rw [ByteArray.size_append, hsz3, Nat.add_zero] at hi'; exact hi'
  simp only [heq]
  rw [ByteArray.getElem_append_left hi12]
  by_cases hi1 : i < acc.size
  · rw [ByteArray.getElem_append_left hi1]
    exact hz i hi1
  · have hge : acc.size ≤ i := Nat.le_of_not_lt hi1
    rw [ByteArray.getElem_append_right hge, ByteArray.getElem_extract]
    have hi12' : i < acc.size + len := hsz12 ▸ hi12
    have hltLen : i - acc.size < len :=
      Nat.sub_lt_left_of_lt_add hge (Nat.add_comm acc.size len ▸ hi12')
    have hidx : 0 + (i - acc.size) < acc.size := by
      rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hltLen hlen
    exact hz _ hidx

private theorem fi_double_pos {a : Nat} (h : 0 < a) : 0 < a + a :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right a a)

private theorem fi_sub_double_lt {n a : Nat} (hpos : 0 < a) (h2 : 2 * a ≤ n) :
    n - (a + a) < n - a := by
  rw [← Nat.two_mul]
  have hlt : a < 2 * a := by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hpos
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt h2) hlt

public def fiZerosLoop (n : Nat) (acc : ByteArray) (hpos : 0 < acc.size) : ByteArray :=
  if _h2 : 2 * acc.size ≤ n then
    let acc' := acc.copySlice 0 acc acc.size acc.size false
    have hpos' : 0 < acc'.size :=
      (copySlice_self_size acc acc.size (Nat.le_refl _)).symm ▸ fi_double_pos hpos
    fiZerosLoop n acc' hpos'
  else if acc.size < n then
    acc.copySlice 0 acc acc.size (n - acc.size) false
  else
    acc
termination_by n - acc.size
decreasing_by
  rw [copySlice_self_size acc acc.size (Nat.le_refl _)]
  exact fi_sub_double_lt hpos _h2

private theorem fiZerosLoop_spec (n : Nat) (acc : ByteArray) (hpos : 0 < acc.size)
    (hle : acc.size ≤ n)
    (hz : ∀ j (hj : j < acc.size), acc[j] = 0) :
    (fiZerosLoop n acc hpos).size = n ∧
    ∀ i (hi : i < (fiZerosLoop n acc hpos).size), (fiZerosLoop n acc hpos)[i] = 0 := by
  fun_induction fiZerosLoop n acc hpos with
  | case1 acc hpos h2 acc' hpos' ih =>
    have hle' : acc'.size ≤ n := by
      dsimp only [acc']
      rw [copySlice_self_size acc acc.size (Nat.le_refl _), ← Nat.two_mul]
      exact h2
    exact ih hle' (copySlice_self_zero acc acc.size (Nat.le_refl _) hz)
  | case2 acc hpos h2 _hlt =>
    have hlen : n - acc.size ≤ acc.size := by
      have hgt : n < acc.size + acc.size := Nat.two_mul acc.size ▸ Nat.lt_of_not_ge h2
      exact Nat.le_of_lt (Nat.sub_lt_left_of_lt_add hle hgt)
    refine ⟨?_, copySlice_self_zero acc (n - acc.size) hlen hz⟩
    rw [copySlice_self_size acc (n - acc.size) hlen, Nat.add_sub_of_le hle]
  | case3 acc hpos _h2 hlt =>
    exact ⟨Nat.le_antisymm hle (Nat.le_of_not_lt hlt), fun i hi => hz i hi⟩

/-- Pure doubling `ByteArray.copySlice` zero-buffer builder (`O(log n)` copies, unboxed). -/
public def fiZerosBA (n : Nat) : ByteArray :=
  if n == 0 then ByteArray.empty
  else if n ≤ 64 then fiZerosSeed.extract 0 n
  else fiZerosLoop n fiZerosSeed (fiZerosSeed_size.symm ▸ (by decide : 0 < 64))

public theorem fiZerosBA_eq_zeroBytes (n : Nat) : fiZerosBA n = zeroBytes n := by
  have hzb_sz : (zeroBytes n).size = n := zeroBytes_size n
  have hpos64 : 0 < fiZerosSeed.size := fiZerosSeed_size.symm ▸ (by decide : 0 < 64)
  apply ByteArray.ext_getElem
  · rw [hzb_sz]
    unfold fiZerosBA
    split
    · next h => have heq := beq_iff_eq.mp h; subst heq; rfl
    · split
      · next hle =>
        rw [ByteArray.size_extract, fiZerosSeed_size, Nat.min_eq_left hle, Nat.sub_zero]
      · next hgt =>
        exact (fiZerosLoop_spec n fiZerosSeed hpos64
          (fiZerosSeed_size ▸ Nat.le_of_not_ge hgt) fiZerosSeed_zero).1
  · intro i hi hi'
    have hzero : (zeroBytes n)[i] = 0 := Array.getElem_replicate ..
    rw [hzero]
    unfold fiZerosBA at hi ⊢
    by_cases hn0 : n = 0
    · subst hn0; exact absurd hi (Nat.not_lt_zero _)
    · have hbeq : (n == 0) = false := beq_false_of_ne hn0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      by_cases hn64 : n ≤ 64
      · simp only [hn64, ↓reduceIte] at hi ⊢
        rw [ByteArray.getElem_extract]
        have hilt : i < n := by
          rw [ByteArray.size_extract, fiZerosSeed_size, Nat.min_eq_left hn64, Nat.sub_zero] at hi
          exact hi
        have hidx : 0 + i < fiZerosSeed.size := by
          rw [Nat.zero_add, fiZerosSeed_size]; exact Nat.lt_of_lt_of_le hilt hn64
        exact fiZerosSeed_zero _ hidx
      · simp only [hn64, ↓reduceIte] at hi ⊢
        exact (fiZerosLoop_spec n fiZerosSeed hpos64
          (fiZerosSeed_size ▸ Nat.le_of_not_ge hn64) fiZerosSeed_zero).2 i hi

/-- Fast pure linear-memory initialization `bs1 ++ bs2 ++ fiZerosBA outlen`
(definitionally identical to `initMemRaw` on bytes, `>10×` faster for MiB workspaces). -/
public def initMemRawFast (bs1 bs2 : ByteArray) (outlen : Nat) : ByteArray :=
  bs1 ++ bs2 ++ fiZerosBA outlen

public theorem initMemRawFast_eq (bs1 bs2 : ByteArray) (outlen : Nat) :
    initMemRawFast bs1 bs2 outlen = initMemRaw bs1 bs2 outlen := by
  simp only [initMemRawFast, initMemRaw, fiZerosBA_eq_zeroBytes]

public theorem initMemRawFast_size (bs1 bs2 : ByteArray) (outlen : Nat) :
    (initMemRawFast bs1 bs2 outlen).size = bs1.size + bs2.size + outlen := by
  rw [initMemRawFast_eq, initMemRaw_size]

public theorem initMemRawFast_refines (bs1 bs2 : ByteArray) (outlen : Nat)
    (hfit : bs1.size + bs2.size + outlen < USize.size) :
    MemRefines (initMemRawFast bs1 bs2 outlen)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0).At p1) := by
  rw [initMemRawFast_eq]
  exact initMemRaw_refines bs1 bs2 outlen hfit

/-! ## 5. Fuel-Free Entry Functions (`runFastInterpWith`, `runFastInterpRc`, `runFastInterp`) -/

/-- Execute `V : Verified6` at canonical `base = 0` via fuel-free `VM.runSafe` on
`initMemRaw bs1 bs2 n`, passing `(rc, finalMem)` directly to continuation `k` without copying the
output workspace. -/
@[expose] public def runFastInterpWith {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : α :=
  let mem0 := initMemRaw bs1 bs2 n
  let s0 := initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) mem0
  let res := VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount
    (V.hHalts bs1 bs2 n hPre hFit)
  k (res.1.headD 0) res.2

/-- Execute `V : Verified6` at canonical `base = 0` and return only the `UInt64` return code
without copying memory. -/
@[expose] public def runFastInterpRc (V : Verified6) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) : UInt64 :=
  runFastInterpWith V bs1 bs2 n hPre hFit fun rc _ => rc

/-- Execute `V : Verified6` at canonical `base = 0` and return `(rc, out)` where `out` is the
extracted slice `[len1 + len2 .. len1 + len2 + n)`. -/
@[expose] public def runFastInterp (V : Verified6) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) : UInt64 × ByteArray :=
  runFastInterpWith V bs1 bs2 n hPre hFit fun rc mem' =>
    (rc, extractOut bs1.size bs2.size n mem')

/-! ## 5. End-to-End Soundness Theorems -/

/-- End-to-end soundness of `runFastInterpWith`: `k` receives `(rc, mem')` refining a logical
memory `m'` that satisfies `V.Post` and preserves `mem'.size = bs1.size + bs2.size + n`. -/
public theorem runFastInterpWith_sound {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpWith V bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      V.Post bs1.data.toList bs2.data.toList n rc.toBitVec m' := by
  let s0 := initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n)
  have hs := V.hHalts bs1 bs2 n hPre hFit
  obtain ⟨rc, m', hrs, href, hpost⟩ := V.hSound bs1 bs2 n hPre hFit hs
  have hsz : (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2.size =
      bs1.size + bs2.size + n := by
    rw [runSafe_mem_size hs]
    exact initMemRaw_size bs1 bs2 n
  refine ⟨rc, (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2, m',
    ?_, hsz, href, hpost⟩
  dsimp only [runFastInterpWith]
  change k ((VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).1.headD 0) _ = _
  rw [hrs]
  rfl

/-- End-to-end postcondition soundness for `runFastInterpRc`. -/
public theorem runFastInterpRc_post (V : Verified6) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    ∃ (mem' : ByteArray) (m' : Mem 64),
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      V.Post bs1.data.toList bs2.data.toList n
        (runFastInterpRc V bs1 bs2 n hPre hFit).toBitVec m' := by
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runFastInterpWith_sound V bs1 bs2 n hPre hFit (fun rc _ => rc)
  have hrc : runFastInterpRc V bs1 bs2 n hPre hFit = rc := heq
  rw [hrc]
  exact ⟨mem', m', hsz, href, hpost⟩

/-- End-to-end postcondition soundness for `runFastInterp`. -/
public theorem runFastInterp_post (V : Verified6) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let res := runFastInterp V bs1 bs2 n hPre hFit
    ∃ (mem' : ByteArray) (m' : Mem 64),
      res.2 = extractOut bs1.size bs2.size n mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      V.Post bs1.data.toList bs2.data.toList n res.1.toBitVec m' := by
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runFastInterpWith_sound V bs1 bs2 n hPre hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have hres : runFastInterp V bs1 bs2 n hPre hFit = (rc, extractOut bs1.size bs2.size n mem') :=
    heq
  dsimp only
  rw [hres]
  exact ⟨mem', m', rfl, hsz, href, hpost⟩

/-- Specialization of `runFastInterp_post` for functional postconditions pinning `(rc, out)` to
`expected bs1 bs2 n`. -/
public theorem runFastInterp_eq_expected (V : Verified6) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (expected : List UInt8 → List UInt8 → Nat → BitVec 64 × List UInt8)
    (hPost : ∀ (r : BitVec 64) (m' : Mem 64),
      V.Post bs1.data.toList bs2.data.toList n r m' →
      ∃ out, m'.loadBytes (po bs1.size bs2.size) n = some out ∧
        (r, out) = expected bs1.data.toList bs2.data.toList n) :
    runFastInterp V bs1 bs2 n hPre hFit =
      (UInt64.ofBitVec (expected bs1.data.toList bs2.data.toList n).1,
        ⟨(expected bs1.data.toList bs2.data.toList n).2.toArray⟩) := by
  obtain ⟨mem', m', hout, hsz, href, hpost⟩ := runFastInterp_post V bs1 bs2 n hPre hFit
  obtain ⟨out, hload, hexp⟩ := hPost _ m' hpost
  have hmemLt : mem'.size < USize.size := hsz.symm ▸ hFit
  have hle : bs1.size + bs2.size + n ≤ mem'.size := Nat.le_of_eq hsz.symm
  have houtEq := extractOut_of_loadBytes href hmemLt hle hload
  have hrcEq : (runFastInterp V bs1 bs2 n hPre hFit).1 =
      UInt64.ofBitVec (expected bs1.data.toList bs2.data.toList n).1 := by
    apply UInt64.eq_of_toBitVec_eq
    have hr := congrArg Prod.fst hexp
    simpa [entry_u64_ofBitVec_toBitVec] using hr
  apply Prod.ext hrcEq
  have ho2 : (runFastInterp V bs1 bs2 n hPre hFit).2 = extractOut bs1.size bs2.size n mem' := hout
  rw [ho2, houtEq]
  have hr2 := congrArg Prod.snd hexp
  simp only at hr2
  rw [hr2]

/-! ## 6. Verified Pack64 Entry Points (`Verified6.pack64`, `runFastInterpPacked*`) -/

/-- Pack `V.P` into a compact 8-byte `ByteArray` `PackedProg` (`untrusted` encoder validated at
runtime via `checkPacked` — zero TCB expansion, zero kernel unfolding). -/
public def Verified6.pack64 (V : Verified6) : PackedProg :=
  packProg V.P

/-- Execute `V : Verified6` using a pre-packed and pre-validated `(pp, hchk)` via `runPackedSafe`
for all linear memories `< 2^40` (without re-checking `checkPacked` on repeated calls). -/
public def runFastInterpPackedCheckedWith {α : Type} (V : Verified6)
    (pp : PackedProg) (hchk : checkPacked V.P pp = true)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : α :=
  let mem0 := initMemRawFast bs1 bs2 n
  let s0 := initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) mem0
  have hsFast : VM.SafeHalts V.P s0 := by
    dsimp only [s0, mem0]; rw [initMemRawFast_eq]; exact V.hHalts bs1 bs2 n hPre hFit
  let res :=
    if _hlt : s0.mem.size.toUInt64 < (0x10000000000 : UInt64) then
      runPackedSafe V.P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hsFast
    else
      VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hsFast
  k (res.1.headD 0) res.2

private theorem runSafe_mem_congr (V : Verified6) (bs1 bs2 : ByteArray) (n : Nat)
    {m1 m2 : ByteArray} (hm : m1 = m2)
    (h1 : VM.SafeHalts V.P (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) m1))
    (h2 : VM.SafeHalts V.P (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) m2)) :
    let s1 := initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) m1
    let s2 := initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) m2
    VM.runSafe V.P s1.pc s1.lo s1.hi s1.mem s1.stk s1.retCount h1 =
    VM.runSafe V.P s2.pc s2.lo s2.hi s2.mem s2.stk s2.retCount h2 := by
  subst hm
  exact runSafe_irrel h1 h2

/-- Exact equality between `runFastInterpPackedCheckedWith` and `runFastInterpWith`. -/
public theorem runFastInterpPackedCheckedWith_eq {α : Type} (V : Verified6)
    (pp : PackedProg) (hchk : checkPacked V.P pp = true)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    runFastInterpPackedCheckedWith V pp hchk bs1 bs2 n hPre hFit k =
    runFastInterpWith V bs1 bs2 n hPre hFit k := by
  unfold runFastInterpPackedCheckedWith runFastInterpWith
  dsimp only
  have hsFast : VM.SafeHalts V.P (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n)
      (initMemRawFast bs1 bs2 n)) := by
    rw [initMemRawFast_eq]; exact V.hHalts bs1 bs2 n hPre hFit
  have hmemCon := runSafe_mem_congr V bs1 bs2 n (initMemRawFast_eq bs1 bs2 n) hsFast
    (V.hHalts bs1 bs2 n hPre hFit)
  split
  · next hlt =>
    let s1 := initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRawFast bs1 bs2 n)
    have hp := runPackedSafe_eq_runSafe_u64 V.P pp hchk
      s1.pc s1.lo s1.hi s1.mem s1.stk s1.retCount hsFast hlt
    rw [hp, hmemCon]
  · rw [hmemCon]

/-- Execute `V : Verified6` via `Pack64` (`checkPacked V.P pp` validated at runtime, falling
back safely to `VM.runSafe` if ever invalid), passing `(rc, finalMem)` directly to `k`. -/
public def runFastInterpPackedWith {α : Type} (V : Verified6)
    (pp : PackedProg := V.pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : α :=
  if hchk : checkPacked V.P pp = true then
    runFastInterpPackedCheckedWith V pp hchk bs1 bs2 n hPre hFit k
  else
    runFastInterpWith V bs1 bs2 n hPre hFit k

/-- Return-code-only `Pack64` entry point (`runFastInterpRc` equivalent). -/
public def runFastInterpPackedRc (V : Verified6) (pp : PackedProg := V.pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) : UInt64 :=
  runFastInterpPackedWith V pp bs1 bs2 n hPre hFit fun rc _ => rc

/-- Slice-returning `Pack64` entry point (`runFastInterp` equivalent). -/
public def runFastInterpPacked (V : Verified6) (pp : PackedProg := V.pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) : UInt64 × ByteArray :=
  runFastInterpPackedWith V pp bs1 bs2 n hPre hFit fun rc mem' =>
    (rc, extractOut bs1.size bs2.size n mem')

/-- Exact observational equivalence between `runFastInterpPackedWith` and `runFastInterpWith`. -/
public theorem runFastInterpPackedWith_eq {α : Type} (V : Verified6) (pp : PackedProg)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    runFastInterpPackedWith V pp bs1 bs2 n hPre hFit k =
    runFastInterpWith V bs1 bs2 n hPre hFit k := by
  unfold runFastInterpPackedWith
  split
  · next hchk => exact runFastInterpPackedCheckedWith_eq V pp hchk bs1 bs2 n hPre hFit k
  · rfl

/-- Exact observational equivalence between `runFastInterpPackedRc` and `runFastInterpRc`. -/
public theorem runFastInterpPackedRc_eq (V : Verified6) (pp : PackedProg)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpPackedRc V pp bs1 bs2 n hPre hFit =
    runFastInterpRc V bs1 bs2 n hPre hFit :=
  runFastInterpPackedWith_eq V pp bs1 bs2 n hPre hFit fun rc _ => rc

/-- Exact observational equivalence between `runFastInterpPacked` and `runFastInterp`. -/
public theorem runFastInterpPacked_eq (V : Verified6) (pp : PackedProg)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpPacked V pp bs1 bs2 n hPre hFit =
    runFastInterp V bs1 bs2 n hPre hFit :=
  runFastInterpPackedWith_eq V pp bs1 bs2 n hPre hFit fun rc mem' =>
    (rc, extractOut bs1.size bs2.size n mem')

/-- End-to-end soundness of `runFastInterpPackedWith`. -/
public theorem runFastInterpPackedWith_sound {α : Type} (V : Verified6) (pp : PackedProg)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith V pp bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      V.Post bs1.data.toList bs2.data.toList n rc.toBitVec m' := by
  rw [runFastInterpPackedWith_eq]
  exact runFastInterpWith_sound V bs1 bs2 n hPre hFit k

/-- End-to-end postcondition soundness for `runFastInterpPackedRc`. -/
public theorem runFastInterpPackedRc_post (V : Verified6) (pp : PackedProg)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    ∃ (mem' : ByteArray) (m' : Mem 64),
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      V.Post bs1.data.toList bs2.data.toList n
        (runFastInterpPackedRc V pp bs1 bs2 n hPre hFit).toBitVec m' := by
  dsimp only [runFastInterpPackedRc]
  rw [runFastInterpPackedWith_eq]
  exact runFastInterpRc_post V bs1 bs2 n hPre hFit

/-- End-to-end postcondition soundness for `runFastInterpPacked`. -/
public theorem runFastInterpPacked_post (V : Verified6) (pp : PackedProg)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let res := runFastInterpPacked V pp bs1 bs2 n hPre hFit
    ∃ (mem' : ByteArray) (m' : Mem 64),
      res.2 = extractOut bs1.size bs2.size n mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      V.Post bs1.data.toList bs2.data.toList n res.1.toBitVec m' := by
  dsimp only [runFastInterpPacked]
  rw [runFastInterpPackedWith_eq]
  exact runFastInterp_post V bs1 bs2 n hPre hFit

/-- Expected-output specialization for `runFastInterpPacked`. -/
public theorem runFastInterpPacked_eq_expected (V : Verified6) (pp : PackedProg)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (expected : List UInt8 → List UInt8 → Nat → BitVec 64 × List UInt8)
    (hPost : ∀ (r : BitVec 64) (m' : Mem 64),
      V.Post bs1.data.toList bs2.data.toList n r m' →
      ∃ out, m'.loadBytes (po bs1.size bs2.size) n = some out ∧
        (r, out) = expected bs1.data.toList bs2.data.toList n) :
    runFastInterpPacked V pp bs1 bs2 n hPre hFit =
      (UInt64.ofBitVec (expected bs1.data.toList bs2.data.toList n).1,
        ⟨(expected bs1.data.toList bs2.data.toList n).2.toArray⟩) := by
  unfold runFastInterpPacked
  rw [runFastInterpPackedWith_eq]
  exact runFastInterp_eq_expected V bs1 bs2 n hPre hFit expected hPost

/-! ## 7. Multi-Signature, `out`-Less, and Multi-Entry `Verified (Sig : List Ty)` -/

/-- `MemRefines` holds for any raw `ByteArray` `< USize.size` against `(mem.data.toList).At 0`. -/
public theorem byteArray_refines_at0 (mem : ByteArray) (hfit : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have h := initMemRaw_refines mem ByteArray.empty 0 (by simpa using hfit)
  have hem : initMemRaw mem ByteArray.empty 0 = mem := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa using initMemRaw_data_toList mem ByteArray.empty 0
  rw [hem] at h
  simpa [p1] using h

private theorem encTup_cast_sig {ts Sig : List Ty} (h : ts = Sig) (xs : Tup Val Sig) :
    encTup (h ▸ xs) = encTup xs := by
  cases h; rfl

/-- Multi-signature canonical `base = 0` specification package for any argument signature
`Sig : List Ty` returning `[i64]` over an arbitrary initial byte image `bs.At 0#64` (covering
`0`-buffer stateless calls with `bs = []`, `out`-less `1`/`2`-buffer calls, and `N`-buffer calls
without synthetic 6-argument wrappers). -/
public structure SpecAt (Sig : List Ty) (Γ : Env) (M : Module) (fn : Fn)
    (Pre : Tup Val Sig → List UInt8 → Prop)
    (Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop) : Prop where
  sig : fn.as = Sig ∧ fn.rs = [i64]
  wp  : ∀ (args : Tup Val Sig) (bs : List UInt8),
    Pre args bs → bs.length < 2 ^ 64 →
    Func.wp (Env.ofModule M Γ) fn.body
      (sig.1 ▸ args) (bs.At 0#64)
      (fun r m' => Post args bs (sig.2 ▸ r).1 m')
      (fun _ _ _ _ => False)

/-- Stateless (`0`-buffer, `bs = []`) specialization of `SpecAt Sig` for pure register-only
entrypoints `fn : Sig → [i64]`. -/
@[expose] public def Spec0At (Sig : List Ty) (Γ : Env) (M : Module) (fn : Fn)
    (Pre : Tup Val Sig → Prop)
    (Post : Tup Val Sig → BitVec 64 → Mem 64 → Prop) : Prop :=
  SpecAt Sig Γ M fn
    (fun args bs => bs = [] ∧ Pre args)
    (fun args _ rc m' => Post args rc m')

/-- Canonical `out`-less 4-argument `base = 0` IR tuple `(0, len1, len1, len2)` for stateless
2-buffer functions (such as `RegexC0` `(hayPtr, hayLen, patPtr, patLen)` with `0` workspace). -/
@[expose] public def canon4Args (len1 len2 : Nat) : Tup Val [i64, i64, i64, i64] :=
  (p1, p2 len1, p2 len1, BitVec.ofNat 64 len2, ())

/-- `out`-less 2-buffer (`bs1 ++ bs2`) specification package for 4-argument `[i64×4] → [i64]`
entrypoints without artificial `po`/`outlen` scratch arguments. -/
public structure Spec4At (Γ : Env) (M : Module) (fn : Fn)
    (Pre : List UInt8 → List UInt8 → Prop)
    (Post : List UInt8 → List UInt8 → BitVec 64 → Mem 64 → Prop) : Prop where
  sig : fn.as = [i64, i64, i64, i64] ∧ fn.rs = [i64]
  wp  : ∀ bs1 bs2, Pre bs1 bs2 → bs1.length + bs2.length < 2 ^ 64 →
    Func.wp (Env.ofModule M Γ) fn.body
      (sig.1 ▸ canon4Args bs1.length bs2.length)
      ((bs1 ++ bs2).At 0#64)
      (fun r m' => Post bs1 bs2 (sig.2 ▸ r).1 m')
      (fun _ _ _ _ => False)

/-- Embed an `out`-less `Spec4At` contract into `SpecAt [i64, i64, i64, i64]`. -/
public theorem Spec4At.toSpecAt {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Prop}
    {Post : List UInt8 → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (h : Spec4At Γ M fn Pre Post) :
    SpecAt [i64, i64, i64, i64] Γ M fn
      (fun args bs => ∃ bs1 bs2, bs = bs1 ++ bs2 ∧
        args = canon4Args bs1.length bs2.length ∧ Pre bs1 bs2)
      (fun args bs rc m' => ∀ bs1 bs2,
        bs = bs1 ++ bs2 → args = canon4Args bs1.length bs2.length →
        Post bs1 bs2 rc m') where
  sig := h.sig
  wp := by
    rintro _ _ ⟨bs1, bs2, rfl, rfl, hPre⟩ hfit
    rw [List.length_append] at hfit
    exact wp_mono
      (fun r m' hP bs1' bs2' hbs hargs => by
        have hfit' : bs1'.length + bs2'.length < 2 ^ 64 := by
          have hl := congrArg List.length hbs
          rw [List.length_append, List.length_append] at hl
          exact hl ▸ hfit
        have hp2_eq : p2 bs1.length = p2 bs1'.length := congrArg (fun x => x.2.1) hargs
        have hlen1_eq : bs1.length = bs1'.length := by
          have ht := congrArg BitVec.toNat hp2_eq
          unfold p2 at ht
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit')]
            at ht
          exact ht
        obtain ⟨rfl, rfl⟩ := List.append_inj hbs hlen1_eq
        exact hP)
      (fun _ _ _ _ hx => hx) _ _ (h.wp bs1 bs2 hPre hfit)

/-- Embed any `Spec6At` contract into `SpecAt [i64, i64, i64, i64, i64, i64]`. -/
public theorem Spec6At.toSpecAt {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (h : Spec6At Γ M fn Pre Post) :
    SpecAt [i64, i64, i64, i64, i64, i64] Γ M fn
      (fun args bs => ∃ bs1 bs2 n,
        bs = bs1 ++ bs2 ++ List.replicate n 0 ∧
        args = canonArgs bs1.length bs2.length n ∧ Pre bs1 bs2 n)
      (fun args bs rc m' => ∀ bs1 bs2 n,
        bs = bs1 ++ bs2 ++ List.replicate n 0 →
        args = canonArgs bs1.length bs2.length n →
        Post bs1 bs2 n rc m') where
  sig := h.sig
  wp := by
    rintro _ _ ⟨bs1, bs2, n, rfl, rfl, hPre⟩ hfit
    rw [List.length_append, List.length_append, List.length_replicate] at hfit
    exact wp_mono
      (fun r m' hP bs1' bs2' n' hbs hargs => by
        have hlen_all := congrArg List.length hbs
        rw [List.length_append, List.length_append, List.length_replicate,
          List.length_append, List.length_append, List.length_replicate] at hlen_all
        have hfit' : bs1'.length + bs2'.length + n' < 2 ^ 64 := hlen_all ▸ hfit
        have h12 : bs1.length + bs2.length < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit
        have h12' : bs1'.length + bs2'.length < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit'
        have hp2_eq : p2 bs1.length = p2 bs1'.length := congrArg (fun x => x.2.1) hargs
        have hl2_eq : BitVec.ofNat 64 bs2.length = BitVec.ofNat 64 bs2'.length :=
          congrArg (fun x => x.2.2.2.1) hargs
        have hlen1_eq : bs1.length = bs1'.length := by
          have ht := congrArg BitVec.toNat hp2_eq
          unfold p2 at ht
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h12),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h12')]
            at ht
          exact ht
        have hlen2_eq : bs2.length = bs2'.length := by
          have ht := congrArg BitVec.toNat hl2_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h12),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h12')]
            at ht
          exact ht
        have hn_eq : n = n' := by
          rw [hlen1_eq, hlen2_eq] at hlen_all
          exact Nat.add_left_cancel hlen_all
        subst hn_eq
        obtain ⟨hbs12, _⟩ := List.append_inj hbs (by
          rw [List.length_append, List.length_append, hlen1_eq, hlen2_eq])
        obtain ⟨rfl, rfl⟩ := List.append_inj hbs12 hlen1_eq
        exact hP)
      (fun _ _ _ _ hx => hx) _ _ (h.wp bs1 bs2 n hPre hfit)

/-- Multi-entry compiled bytecode module bundle (`<= std3`, zero kernel evaluation of `compile`):
compiles and packs a multi-function `Module` **once** and supports extracting verified
entrypoints `Verified Sig` at arbitrary signatures `Sig : List Ty` by symbol name. -/
public structure VerifiedMod where
  M : Module
  P : Prog
  hMod : VerifiedModProp M P

/-- Build a multi-entry `VerifiedMod` from `hc : compile M = .ok P` (`0` kernel unfolding). -/
@[expose] public def VerifiedMod.ofCompile {M : Module} {P : Prog}
    (hc : compile M = .ok P) : VerifiedMod :=
  { M := M, P := P, hMod := VerifiedModProp.ofCompile hc }

/-- Build a multi-entry `VerifiedMod` from the verified RB64 frontend
`hc : RB64.compileModuleToLIR M = .ok P` (`<= std3`, `0` kernel unfolding). -/
@[expose] public def VerifiedMod.ofRB64 {M : Module} {P : Prog}
    (hc : RB64.compileModuleToLIR M = .ok P) : VerifiedMod :=
  { M := M, P := P, hMod := VerifiedModProp.ofRB64 hc }

/-- Build a multi-entry `VerifiedMod` from the full native `RB64S` pipeline
`hc : RB64.compileModuleOpt M ... = .ok P` (`<= std3`, `0` kernel unfolding). -/
@[expose] public def VerifiedMod.ofRB64Opt {M : Module} {P : Prog}
    {useSlotAlloc useBlockOpt truncSt4 : Bool}
    (hc : RB64.compileModuleOpt M useSlotAlloc useBlockOpt truncSt4 = .ok P) : VerifiedMod :=
  { M := M, P := P, hMod := VerifiedModProp.ofRB64Opt hc }

/-- Build a `VerifiedProg` witness from `ModuleOk`, `Spec6At`, and the verified RB64 frontend
`hc : RB64.compileModuleToLIR M = .ok P` (`<= std3`). -/
public theorem VerifiedProg.ofRB64 {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : RB64.compileModuleToLIR M = .ok P) : VerifiedProg M P fn Pre Post :=
  VerifiedProg.ofVerifiedModProp hM hext hfn hspec (VerifiedModProp.ofRB64 hc)

/-- Construct a `Verified6` bundle directly via the verified RB64 frontend
`hc : RB64.compileModuleToLIR M = .ok P` (`<= std3`, `0` kernel unfolding). -/
@[expose] public def Verified6.ofSpecRB64 {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : RB64.compileModuleToLIR M = .ok P) : Verified6 :=
  Verified6.ofVerifiedModProp hM hext hfn hspec (VerifiedModProp.ofRB64 hc)

/-- Pack `VM.P` once into a `PackedProg` shared across all entrypoints of `VM`. -/
public def VerifiedMod.pack64 (VM : VerifiedMod) : PackedProg :=
  packProg VM.P

/-- Multi-signature abstract bytecode refinement bundle witnessing that `P` is a well-formed,
closed, sound compilation of `M` satisfying `(Pre, Post)` at `fn : Sig → [i64]`. -/
public structure VerifiedProgAt (Sig : List Ty) (M : Module) (P : Prog) (fn : Fn)
    (Pre : Tup Val Sig → List UInt8 → Prop)
    (Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop) : Prop where
  wf : Prog.wf P = true
  closed : P.closed = true
  fnSpec : ∀ {g : Fn}, g ∈ M.fns →
    ∃ idx info, P.findFn g.name = some idx ∧ P.fns[idx]? = some info ∧
      info.arity.toNat = g.as.length
  compileSound : ∀ {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m : Mem 64}
    {res : Tup Val g.rs} {m' : Mem 64},
    g ∈ M.fns → interpFn M fuel g args m = .ok res m' →
    ∃ steps, AVM.run P steps (AVM.init P g.name (encTup args) m) = .done (encTup res) m'
  avmSpec : ∀ (args : Tup Val Sig) (bs : List UInt8),
    Pre args bs → bs.length < 2 ^ 64 →
    ∃ (steps : Nat) (rc : BitVec 64) (m' : Mem 64),
      AVM.run P steps (AVM.init P fn.name (encTup args) (bs.At 0#64)) =
        .done [UInt64.ofBitVec rc] m' ∧
      Post args bs rc m'

/-- Build `VerifiedProgAt Sig` from a shared multi-entry `VerifiedMod` and `SpecAt Sig`. -/
public theorem VerifiedMod.progAt {Sig : List Ty} {Γ : Env}
    (VM : VerifiedMod) {fn : Fn}
    {Pre : Tup Val Sig → List UInt8 → Prop}
    {Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ VM.M) (hext : VM.M.externs = []) (hfn : fn ∈ VM.M.fns)
    (hspec : SpecAt Sig Γ VM.M fn Pre Post) :
    VerifiedProgAt Sig VM.M VM.P fn Pre Post where
  wf := VM.hMod.wf
  closed := VM.hMod.closed
  fnSpec := VM.hMod.fnSpec
  compileSound := VM.hMod.compileSound
  avmSpec := by
    intro args bs hPre hfit64
    haveI := VM.hMod.noStackAlloc
    have hwp := hspec.wp args bs hPre hfit64
    obtain ⟨fuel, res, m', hrun, hpost⟩ := interpFn_terminates_of_wp hM hext hfn hwp
    have hAVM := VM.hMod.compileSound hfn hrun
    rw [encTup_cast_sig hspec.sig.1, encTup_ret_i64 hspec.sig.2] at hAVM
    obtain ⟨steps, hrunAVM⟩ := hAVM
    exact ⟨steps, (hspec.sig.2 ▸ res).1, m', hrunAVM, hpost⟩

/-- Proof-carrying multi-signature FastInterp bundle (`<= std3`, zero runtime `Nat` fuel)
parameterized by `Sig : List Ty` (generalizing `Verified6` to arbitrary argument lists, `0`-buffer
stateless calls, `out`-less `Spec4At` calls, and multi-entry modules). -/
public structure Verified (Sig : List Ty) where
  M : Module
  P : Prog
  fn : Fn
  entryIdx : Nat
  entryInfo : FnInfo
  Pre : Tup Val Sig → List UInt8 → Prop
  Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop
  hComp : VerifiedProgAt Sig M P fn Pre Post
  hfn : fn ∈ M.fns
  hSig : fn.as = Sig ∧ fn.rs = [i64]
  hFind : P.findFn fn.name = some entryIdx
  hEntry : P.fns[entryIdx]? = some entryInfo
  hHalts : ∀ (args : Tup Val Sig) (mem0 : ByteArray),
    Pre args mem0.data.toList →
    mem0.size < USize.size →
    VM.SafeHalts P (initVMState entryInfo (encTup args) mem0)
  hSound : ∀ (args : Tup Val Sig) (mem0 : ByteArray)
    (_hPre : Pre args mem0.data.toList)
    (_hFit : mem0.size < USize.size)
    (hs : VM.SafeHalts P (initVMState entryInfo (encTup args) mem0)),
    let s0 := initVMState entryInfo (encTup args) mem0
    let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
    ∃ (rc : UInt64) (m' : Mem 64),
      res.1 = [rc] ∧ MemRefines res.2 m' ∧
      Post args mem0.data.toList rc.toBitVec m'

public theorem verifiedMod_findFn (VM : VerifiedMod) {fn : Fn} (hfn : fn ∈ VM.M.fns) :
    VM.P.findFn fn.name = some ((VM.P.findFn fn.name).getD 0) := by
  obtain ⟨idx, _, hfind, _⟩ := VM.hMod.fnSpec hfn
  simp [hfind]

public theorem verifiedMod_entryInfo (VM : VerifiedMod) {fn : Fn} (hfn : fn ∈ VM.M.fns) :
    let idx := (VM.P.findFn fn.name).getD 0
    VM.P.fns[idx]? = some (VM.P.fns[idx]?.getD default) := by
  obtain ⟨idx, info, hfind, hpfns, _⟩ := VM.hMod.fnSpec hfn
  simp [hfind, hpfns]

private theorem verifiedProgAt_core {Sig : List Ty} {M : Module} {P : Prog} {fn : Fn}
    {Pre : Tup Val Sig → List UInt8 → Prop}
    {Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hr : VerifiedProgAt Sig M P fn Pre Post)
    (hfn : fn ∈ M.fns) (hSig : fn.as = Sig ∧ fn.rs = [i64])
    {entryIdx : Nat} {entryInfo : FnInfo}
    (hFind : P.findFn fn.name = some entryIdx)
    (hEntry : P.fns[entryIdx]? = some entryInfo)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size) :
    ∃ (hs : VM.SafeHalts P (initVMState entryInfo (encTup args) mem0)),
      let s0 := initVMState entryInfo (encTup args) mem0
      let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      ∃ (rc : UInt64) (m' : Mem 64),
        res.1 = [rc] ∧ MemRefines res.2 m' ∧
        Post args mem0.data.toList rc.toBitVec m' := by
  have hfit64 : mem0.data.toList.length < 2 ^ 64 :=
    Array.length_toList.symm ▸ Nat.lt_of_lt_of_le hFit USize.size_le
  obtain ⟨steps, rc, m', hrunAVM, hpost⟩ := hr.avmSpec args mem0.data.toList hPre hfit64
  obtain ⟨idx', info', hfind', hpfns', harEq⟩ := hr.fnSpec hfn
  have hidxEq : entryIdx = idx' := Option.some.inj (hFind.symm.trans hfind')
  subst hidxEq
  have hinfoEq : entryInfo = info' := Option.some.inj (hEntry.symm.trans hpfns')
  subst hinfoEq
  have hargsLen : (encTup args).length ≤ entryInfo.arity.toNat := by
    rw [encTup_length, harEq, hSig.1]; exact Nat.le_refl _
  have hmemRef : MemRefines mem0 (mem0.data.toList.At 0#64) := byteArray_refines_at0 mem0 hFit
  have hRel := stateRel_of_init hr.wf hr.closed hFind hEntry hargsLen hFit hmemRef
  obtain ⟨hs, hrs, href'⟩ := vm_refines hr.wf hRel hrunAVM
  refine ⟨hs, UInt64.ofBitVec rc, m', hrs, href', ?_⟩
  rw [entry_u64_ofBitVec_toBitVec]
  exact hpost

/-- `SafeHalts` proof obligation from any `VerifiedProgAt Sig` witness. -/
public theorem verifiedProgAt_halts {Sig : List Ty} {M : Module} {P : Prog} {fn : Fn}
    {Pre : Tup Val Sig → List UInt8 → Prop}
    {Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hr : VerifiedProgAt Sig M P fn Pre Post)
    (hfn : fn ∈ M.fns) (hSig : fn.as = Sig ∧ fn.rs = [i64])
    {entryIdx : Nat} {entryInfo : FnInfo}
    (hFind : P.findFn fn.name = some entryIdx)
    (hEntry : P.fns[entryIdx]? = some entryInfo) :
    ∀ (args : Tup Val Sig) (mem0 : ByteArray),
      Pre args mem0.data.toList →
      mem0.size < USize.size →
      VM.SafeHalts P (initVMState entryInfo (encTup args) mem0) :=
  fun args mem0 hPre hFit =>
    (verifiedProgAt_core hr hfn hSig hFind hEntry args mem0 hPre hFit).1

/-- End-to-end soundness proof obligation from any `VerifiedProgAt Sig` witness. -/
public theorem verifiedProgAt_sound {Sig : List Ty} {M : Module} {P : Prog} {fn : Fn}
    {Pre : Tup Val Sig → List UInt8 → Prop}
    {Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hr : VerifiedProgAt Sig M P fn Pre Post)
    (hfn : fn ∈ M.fns) (hSig : fn.as = Sig ∧ fn.rs = [i64])
    {entryIdx : Nat} {entryInfo : FnInfo}
    (hFind : P.findFn fn.name = some entryIdx)
    (hEntry : P.fns[entryIdx]? = some entryInfo) :
    ∀ (args : Tup Val Sig) (mem0 : ByteArray)
      (_hPre : Pre args mem0.data.toList)
      (_hFit : mem0.size < USize.size)
      (hs : VM.SafeHalts P (initVMState entryInfo (encTup args) mem0)),
      let s0 := initVMState entryInfo (encTup args) mem0
      let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      ∃ (rc : UInt64) (m' : Mem 64),
        res.1 = [rc] ∧ MemRefines res.2 m' ∧
        Post args mem0.data.toList rc.toBitVec m' := by
  intro args mem0 hPre hFit hs
  obtain ⟨hs0, rc, m', hrs, href, hpost⟩ :=
    verifiedProgAt_core hr hfn hSig hFind hEntry args mem0 hPre hFit
  have hirr := runSafe_irrel hs hs0
  exact ⟨rc, m', (congrArg Prod.fst hirr).trans hrs, (congrArg Prod.snd hirr) ▸ href, hpost⟩

/-- Extract a verified entrypoint `Verified Sig` for `fn` from a shared multi-entry `VerifiedMod`
without re-running `FastInterp.compile` or `FastInterp.fuse`. -/
@[expose] public def VerifiedMod.entry {Sig : List Ty} {Γ : Env}
    (VM : VerifiedMod) {fn : Fn}
    {Pre : Tup Val Sig → List UInt8 → Prop}
    {Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ VM.M) (hext : VM.M.externs = []) (hfn : fn ∈ VM.M.fns)
    (hspec : SpecAt Sig Γ VM.M fn Pre Post) : Verified Sig :=
  { M := VM.M
    P := VM.P
    fn := fn
    entryIdx := (VM.P.findFn fn.name).getD 0
    entryInfo := VM.P.fns[(VM.P.findFn fn.name).getD 0]?.getD default
    Pre := Pre
    Post := Post
    hComp := VM.progAt hM hext hfn hspec
    hfn := hfn
    hSig := hspec.sig
    hFind := verifiedMod_findFn VM hfn
    hEntry := verifiedMod_entryInfo VM hfn
    hHalts := verifiedProgAt_halts (VM.progAt hM hext hfn hspec) hfn hspec.sig
      (verifiedMod_findFn VM hfn) (verifiedMod_entryInfo VM hfn)
    hSound := verifiedProgAt_sound (VM.progAt hM hext hfn hspec) hfn hspec.sig
      (verifiedMod_findFn VM hfn) (verifiedMod_entryInfo VM hfn) }

/-- Build a multi-signature `Verified Sig` directly from `SpecAt Sig`, `ModuleOk`, and
`hc : compile M = .ok P` (`0` kernel unfolding of `compile`). -/
@[expose] public def Verified.ofSpec {Sig : List Ty} {Γ : Env} {M : Module} {fn : Fn}
    {Pre : Tup Val Sig → List UInt8 → Prop}
    {Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : SpecAt Sig Γ M fn Pre Post)
    {P : Prog} (hc : compile M = .ok P) : Verified Sig :=
  (VerifiedMod.ofCompile hc).entry hM hext hfn hspec

/-- Build a multi-signature `Verified Sig` directly via the verified RB64 frontend
`hc : RB64.compileModuleToLIR M = .ok P` (`<= std3`, `0` kernel unfolding). -/
@[expose] public def Verified.ofSpecRB64 {Sig : List Ty} {Γ : Env} {M : Module} {fn : Fn}
    {Pre : Tup Val Sig → List UInt8 → Prop}
    {Post : Tup Val Sig → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : SpecAt Sig Γ M fn Pre Post)
    {P : Prog} (hc : RB64.compileModuleToLIR M = .ok P) : Verified Sig :=
  (VerifiedMod.ofRB64 hc).entry hM hext hfn hspec

/-- Build an `out`-less 2-buffer `Verified [i64, i64, i64, i64]` directly from `Spec4At`. -/
@[expose] public def Verified.ofSpec4 {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Prop}
    {Post : List UInt8 → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec4At Γ M fn Pre Post)
    {P : Prog} (hc : compile M = .ok P) : Verified [i64, i64, i64, i64] :=
  Verified.ofSpec hM hext hfn hspec.toSpecAt hc

/-- Pack `V.P` into a `PackedProg` (`checkPacked` validated at runtime). -/
public def Verified.pack64 {Sig : List Ty} (V : Verified Sig) : PackedProg :=
  packProg V.P

/-- Execute `V : Verified Sig` at canonical `base = 0` via fuel-free `VM.runSafe` on `mem0`,
passing `(rc, finalMem)` directly to continuation `k` without copying memory. -/
public def runVerifiedWith {Sig : List Ty} {α : Type} (V : Verified Sig)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size)
    (k : UInt64 → ByteArray → α) : α :=
  let s0 := initVMState V.entryInfo (encTup args) mem0
  let res := VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount
    (V.hHalts args mem0 hPre hFit)
  k (res.1.headD 0) res.2

/-- Return-code-only execution for `V : Verified Sig` on `mem0`. -/
public def runVerifiedRc {Sig : List Ty} (V : Verified Sig)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size) : UInt64 :=
  runVerifiedWith V args mem0 hPre hFit fun rc _ => rc

/-- Stateless (`0`-buffer, `ByteArray.empty`) return-code runner for `Spec0At` bundles. -/
public def runVerified0Rc {Sig : List Ty} (V : Verified Sig)
    (args : Tup Val Sig)
    (hPre : V.Pre args []) : UInt64 :=
  have h0 : ByteArray.empty.size < USize.size := USize.size_pos
  runVerifiedRc V args ByteArray.empty (by simpa using hPre) h0

/-- `out`-less 2-buffer (`bs1 ++ bs2`) return-code runner for `Verified.ofSpec4` bundles. -/
public def runVerified4Rc (V : Verified [i64, i64, i64, i64])
    (bs1 bs2 : ByteArray)
    (hPre : V.Pre (canon4Args bs1.size bs2.size) (bs1 ++ bs2).data.toList)
    (hFit : bs1.size + bs2.size < USize.size) : UInt64 :=
  runVerifiedRc V (canon4Args bs1.size bs2.size) (bs1 ++ bs2) hPre
    (by rw [ByteArray.size_append]; exact hFit)

/-- End-to-end soundness of `runVerifiedWith` for any signature `Sig : List Ty`. -/
public theorem runVerifiedWith_sound {Sig : List Ty} {α : Type} (V : Verified Sig)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runVerifiedWith V args mem0 hPre hFit k = k rc mem' ∧
      mem'.size = mem0.size ∧
      MemRefines mem' m' ∧
      V.Post args mem0.data.toList rc.toBitVec m' := by
  let s0 := initVMState V.entryInfo (encTup args) mem0
  have hs := V.hHalts args mem0 hPre hFit
  obtain ⟨rc, m', hrs, href, hpost⟩ := V.hSound args mem0 hPre hFit hs
  have hsz : (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2.size =
      mem0.size := runSafe_mem_size hs
  refine ⟨rc, (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2, m',
    ?_, hsz, href, hpost⟩
  dsimp only [runVerifiedWith]
  change k ((VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).1.headD 0) _ = _
  rw [hrs]; rfl

/-- End-to-end postcondition soundness of `runVerifiedRc` for any signature `Sig : List Ty`. -/
public theorem runVerifiedRc_post {Sig : List Ty} (V : Verified Sig)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size) :
    ∃ (mem' : ByteArray) (m' : Mem 64),
      mem'.size = mem0.size ∧
      MemRefines mem' m' ∧
      V.Post args mem0.data.toList
        (runVerifiedRc V args mem0 hPre hFit).toBitVec m' := by
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runVerifiedWith_sound V args mem0 hPre hFit (fun rc _ => rc)
  have hrc : runVerifiedRc V args mem0 hPre hFit = rc := heq
  rw [hrc]
  exact ⟨mem', m', hsz, href, hpost⟩

/-- Execute `V : Verified Sig` via pre-validated `(pp, hchk)` using `Pack64` for all linear
memories `< 2^40`. -/
public def runVerifiedPackedCheckedWith {Sig : List Ty} {α : Type}
    (V : Verified Sig) (pp : PackedProg) (hchk : checkPacked V.P pp = true)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size)
    (k : UInt64 → ByteArray → α) : α :=
  let s0 := initVMState V.entryInfo (encTup args) mem0
  let hs := V.hHalts args mem0 hPre hFit
  let res :=
    if _hlt : s0.mem.size.toUInt64 < (0x10000000000 : UInt64) then
      runPackedSafe V.P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
    else
      VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
  k (res.1.headD 0) res.2

/-- Execute `V : Verified Sig` via `Pack64` (`checkPacked V.P pp` validated at runtime, falling
back safely to `VM.runSafe`). -/
public def runVerifiedPackedWith {Sig : List Ty} {α : Type}
    (V : Verified Sig) (pp : PackedProg := V.pack64)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size)
    (k : UInt64 → ByteArray → α) : α :=
  if hchk : checkPacked V.P pp = true then
    runVerifiedPackedCheckedWith V pp hchk args mem0 hPre hFit k
  else
    runVerifiedWith V args mem0 hPre hFit k

/-- Return-code-only `Pack64` entry point for `V : Verified Sig`. -/
public def runVerifiedPackedRc {Sig : List Ty}
    (V : Verified Sig) (pp : PackedProg := V.pack64)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size) : UInt64 :=
  runVerifiedPackedWith V pp args mem0 hPre hFit fun rc _ => rc

/-- Exact observational equivalence between `runVerifiedPackedWith` and `runVerifiedWith`. -/
public theorem runVerifiedPackedWith_eq {Sig : List Ty} {α : Type}
    (V : Verified Sig) (pp : PackedProg)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size)
    (k : UInt64 → ByteArray → α) :
    runVerifiedPackedWith V pp args mem0 hPre hFit k =
    runVerifiedWith V args mem0 hPre hFit k := by
  unfold runVerifiedPackedWith
  split
  · next hchk =>
    unfold runVerifiedPackedCheckedWith runVerifiedWith
    dsimp only
    split
    · next hlt =>
      let s0 := initVMState V.entryInfo (encTup args) mem0
      have hp := runPackedSafe_eq_runSafe_u64 V.P pp hchk
        s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount (V.hHalts args mem0 hPre hFit) hlt
      rw [hp]
    · rfl
  · rfl

/-- End-to-end soundness of `runVerifiedPackedWith` for any signature `Sig : List Ty`. -/
public theorem runVerifiedPackedWith_sound {Sig : List Ty} {α : Type}
    (V : Verified Sig) (pp : PackedProg)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runVerifiedPackedWith V pp args mem0 hPre hFit k = k rc mem' ∧
      mem'.size = mem0.size ∧
      MemRefines mem' m' ∧
      V.Post args mem0.data.toList rc.toBitVec m' := by
  rw [runVerifiedPackedWith_eq]
  exact runVerifiedWith_sound V args mem0 hPre hFit k

/-- End-to-end postcondition soundness of `runVerifiedPackedRc` for any `Sig : List Ty`. -/
public theorem runVerifiedPackedRc_post {Sig : List Ty}
    (V : Verified Sig) (pp : PackedProg)
    (args : Tup Val Sig) (mem0 : ByteArray)
    (hPre : V.Pre args mem0.data.toList)
    (hFit : mem0.size < USize.size) :
    ∃ (mem' : ByteArray) (m' : Mem 64),
      mem'.size = mem0.size ∧
      MemRefines mem' m' ∧
      V.Post args mem0.data.toList
        (runVerifiedPackedRc V pp args mem0 hPre hFit).toBitVec m' := by
  dsimp only [runVerifiedPackedRc]
  rw [runVerifiedPackedWith_eq]
  exact runVerifiedRc_post V args mem0 hPre hFit



end LeanQbe.T.FastInterp
