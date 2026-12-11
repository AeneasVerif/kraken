/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64
public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.ToFILemmas
public import LeanQbe.T.FastInterp.RB64.SlotAllocLemmas
public import LeanQbe.T.FastInterp.RB64.BlockOptLemmas
public import LeanQbe.T.FastInterp.RB64.EmitLemmas
public import LeanQbe.T.FastInterp.RB64.CompileLemmas
public import LeanQbe.T.FastInterp.RB64.WfLemmas
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
public import LeanQbe.T.FastInterp.FuseLemmas
public import LeanQbe.T.FastInterp.VMLemmas
public import LeanQbe.T.FastInterp.Pack64Lemmas

/-!
# End-to-End Composed `RB64` Soundness Theorems (`LeanQbe.T.FastInterp.RB64.E2ELemmas`)

Closes the full `RB64` verified compiler & VM stack strictly `<= std3`:
1. **`QBE IR → RB64` (`CompileModuleSound`):**
   - `compileModule_sound : CompileModuleSound` (`compileModule_sound_of_bundle emitSoundBundle`)
   - `compileModulePar_sound`, `compileModulePar_wf` (via `compileModulePar_eq`)
   - `compileModuleToLIR_spec : compileModuleToLIR M = .ok P → RB64VerifiedModSpec M P`
   - `compileModuleToLIRPar_eq` (via `compileModulePar_eq` + `lowerPar_eq`)
2. **`RB64 → SlotAlloc → CopyProp → Fuse → FuseAmode → Pack64VM` (`RB64.VM` Backend):**
   - `rb64_to_optLir_sound` (pure `0`-`@[extern]` AVM refinement for `lower ≫ slotAlloc ≫ fuse`)
   - `compileVM_shape`, `compileVM_runLIR_sound`, `compileVMPar_eq`
   - `compileVM_runPackedSafe_sound`: end-to-end `RB64.Sem → Pack64VM` (`runPackedSafe`)
   - `compileVM_kernelCheckPackedCompat`: connects `cp.isReady` to post-6b
     `KernelCheckPackedCompat` (`verifySuperDead` + `Float64`/`NatGcd`/`NatDiv` parity)
3. **Full `QBE IR → RB64 → Pack64VM` End-to-End Composition:**
   - `qbe_to_optLir_rb64_verifiedModProp` & `qbe_to_optLir_rb64_sound` (pure `0`-`@[extern]`)
   - `compileModuleToVM_verifiedModProp`, `compileModuleToVM_sound`, `compileModuleToVMPar_eq`
   - `compileModuleToVM_runPackedSafe_sound`: full `interpFn → RB64 → Pack64VM` (`runPackedSafe`)
   - `VerifiedPack64RB64` & `compileToPack64RB64`: proof-carrying `RB64 → Pack64VM` compiler output.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Closed `QBE IR → RB64` & `QBE IR → FastInterp LIR` Soundness (`<= std3`) -/

/-- Closed `QBE IR → RB64` compilation soundness (`FlatInterp.interpFn → RB64.run`, `<= std3`),
discharging `PR3`'s `compileModule_sound_of_bundle` with `PR2`'s `emitSoundBundle`. -/
public theorem compileModule_sound : CompileModuleSound :=
  compileModule_sound_of_bundle emitSoundBundle

/-- Parallel `QbeToRB64.compileModulePar` well-formedness (`<= std3`). -/
public theorem compileModulePar_wf {M : Module} {R : RB64.Prog} {workers threshold : Nat}
    (hc : QbeToRB64.compileModulePar M workers threshold = .ok R) :
    R.wf = true ∧
    R.closed = true ∧
    R.fnNames = (M.fns.map (·.name)).toArray ∧
    ∀ {g : Fn}, g ∈ M.fns →
      ∃ (idx : Nat) (info : RB64.FnInfo),
        R.findFn g.name = some idx ∧
        R.fns[idx]? = some info ∧
        info.arity.toNat = g.as.length ∧
        info.retCount.toNat = g.rs.length ∧
        info.numSlots.toNat < 65536 := by
  rw [compileModulePar_eq] at hc
  exact compileModule_wf hc

/-- Parallel `QbeToRB64.compileModulePar` compilation soundness (`<= std3`). -/
public theorem compileModulePar_sound {M : Module} {R : RB64.Prog} {workers threshold : Nat}
    (hc : QbeToRB64.compileModulePar M workers threshold = .ok R)
    {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m m' : Mem 64} {res : Tup Val g.rs}
    (hg : g ∈ M.fns) (hinterp : interpFn M fuel g args m = .ok res m') :
    ∃ steps, RB64.run R steps (RB64.init R g.name (encTup args) m) = .done (encTup res) m' := by
  rw [compileModulePar_eq] at hc
  exact compileModule_sound hc hg hinterp

private theorem compileModuleToLIR_inv {M : Module} {P : FastInterp.Prog}
    (hc : RB64.compileModuleToLIR M = .ok P) :
    ∃ R, QbeToRB64.compileModule M = .ok R ∧ RB64.lower R = .ok P := by
  dsimp only [RB64.compileModuleToLIR] at hc
  cases hC : QbeToRB64.compileModule M with
  | error e =>
    rw [hC] at hc
    have hc' : Except.error (PipelineError.compile e) = .ok P := hc
    cases hc'
  | ok R =>
    rw [hC] at hc
    have hc1 : (match RB64.lower R with
        | .error e => Except.error (PipelineError.lower e) | .ok P => .ok P) = .ok P := hc
    cases hL : RB64.lower R with
    | error e =>
      rw [hL] at hc1
      have hc' : Except.error (PipelineError.lower e) = .ok P := hc1
      cases hc'
    | ok P' =>
      rw [hL] at hc1
      have hc' : Except.ok P' = .ok P := hc1
      cases hc'; exact ⟨R, rfl, hL⟩

private theorem compileModuleToVM_inv {M : Module} {cp : CompiledProg}
    (hc : RB64.compileModuleToVM M = .ok cp) :
    ∃ R, QbeToRB64.compileModule M = .ok R ∧ RB64.compileVM R = .ok cp := by
  dsimp only [RB64.compileModuleToVM] at hc
  cases hC : QbeToRB64.compileModule M with
  | error e =>
    rw [hC] at hc
    have hc' : Except.error (PipelineError.compile e) = .ok cp := hc
    cases hc'
  | ok R =>
    rw [hC] at hc
    have hc1 : (match RB64.compileVM R with
        | .error e => Except.error (PipelineError.lower e) | .ok cp => .ok cp) = .ok cp := hc
    cases hV : RB64.compileVM R with
    | error e =>
      rw [hV] at hc1
      have hc' : Except.error (PipelineError.lower e) = .ok cp := hc1
      cases hc'
    | ok cp' =>
      rw [hV] at hc1
      have hc' : Except.ok cp' = .ok cp := hc1
      cases hc'; exact ⟨R, rfl, hV⟩

/-- End-to-end `RB64VerifiedModSpec` for `RB64.compileModuleToLIR` (`QBE IR → RB64 → LIR`,
`0` `@[extern]`, `<= std3`). -/
public theorem compileModuleToLIR_spec {M : Module} {P : FastInterp.Prog}
    (hc : RB64.compileModuleToLIR M = .ok P) : RB64VerifiedModSpec M P := by
  obtain ⟨R, hC, hL⟩ := compileModuleToLIR_inv hc
  exact rb64_verifiedModSpec_of compileModule_wf compileModule_sound lower_shape lower_sound hC hL

/-- Parallel `RB64.compileModuleToLIRPar` equals sequential `RB64.compileModuleToLIR` (`<= std3`).
-/
public theorem compileModuleToLIRPar_eq (M : Module) (workers threshold : Nat) :
    RB64.compileModuleToLIRPar M workers threshold = RB64.compileModuleToLIR M := by
  unfold RB64.compileModuleToLIRPar RB64.compileModuleToLIR
  rw [compileModulePar_eq]
  cases QbeToRB64.compileModule M with
  | error _ => rfl
  | ok R => dsimp only; rw [lowerPar_eq]

/-- Pure `0`-`@[extern]`, `0`-`repeatM` end-to-end `VerifiedModProp` for `QBE → RB64 → LIR → Fuse`.
-/
public theorem qbe_to_fusedLir_rb64_verifiedModProp {M : Module} {P : FastInterp.Prog}
    (hc : RB64.compileModuleToLIR M = .ok P) :
    VerifiedModProp M (FastInterp.fuse P) :=
  (VerifiedModProp.ofRB64 hc).fuse

/-- Pure `0`-`@[extern]`, `0`-`repeatM` end-to-end AVM soundness for `QBE → RB64 → LIR → Fuse`. -/
public theorem qbe_to_fusedLir_rb64_sound {M : Module} {P : FastInterp.Prog}
    (hc : RB64.compileModuleToLIR M = .ok P)
    {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m m' : Mem 64} {res : Tup Val g.rs}
    (hg : g ∈ M.fns) (hinterp : interpFn M fuel g args m = .ok res m') :
    let Pf := FastInterp.fuse P
    ∃ steps, FastInterp.AVM.run Pf steps (FastInterp.AVM.init Pf g.name (encTup args) m) =
      .done (encTup res) m' :=
  (qbe_to_fusedLir_rb64_verifiedModProp hc).compileSound hg hinterp

/-- End-to-end `VerifiedModProp` for `QBE → RB64 → LIR → SlotAlloc → Fuse` (`<= std3`). -/
public theorem qbe_to_optLir_rb64_verifiedModProp {M : Module} {P : FastInterp.Prog}
    (hc : RB64.compileModuleToLIR M = .ok P) :
    VerifiedModProp M (FastInterp.fuse (FastInterp.slotAlloc P)) :=
  (VerifiedModProp.ofRB64 hc).slotAlloc.fuse

/-- Pure `0`-`@[extern]` end-to-end AVM soundness for `QBE → RB64 → LIR → SlotAlloc → Fuse`. -/
public theorem qbe_to_optLir_rb64_sound {M : Module} {P : FastInterp.Prog}
    (hc : RB64.compileModuleToLIR M = .ok P)
    {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m m' : Mem 64} {res : Tup Val g.rs}
    (hg : g ∈ M.fns) (hinterp : interpFn M fuel g args m = .ok res m') :
    let Popt := FastInterp.fuse (FastInterp.slotAlloc P)
    ∃ steps, FastInterp.AVM.run Popt steps (FastInterp.AVM.init Popt g.name (encTup args) m) =
      .done (encTup res) m' :=
  (qbe_to_optLir_rb64_verifiedModProp hc).compileSound hg hinterp

/-! ## 2. `RB64 → SlotAlloc → CopyProp → Fuse → FuseAmode → Pack64VM` (`RB64.VM` Backend) -/

/-- Pure `0`-`@[extern]`, `0`-`repeatM` backend soundness from `RB64.Sem` through `lower ≫ fuse`
(`<= std3`). -/
public theorem rb64_to_fusedLir_sound {R : RB64.Prog} {P : FastInterp.Prog}
    (hwf : R.wf = true) (hclosed : R.closed = true) (hl : RB64.lower R = .ok P)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : RB64.run R fuel (RB64.init R entry args m) = .done res m') :
    let Pf := FastInterp.fuse P
    FastInterp.Prog.wf Pf = true ∧
    FastInterp.Prog.closed Pf = true ∧
    ∃ steps, FastInterp.AVM.run Pf steps (FastInterp.AVM.init Pf entry args m) =
      .done res m' := by
  have hsh := lower_shape hwf hl
  have hPwf : FastInterp.Prog.wf P = true := hsh.1
  have hPcl : FastInterp.Prog.closed P = true := hsh.2.1 hclosed
  obtain ⟨s1, h1⟩ := lower_sound hwf hclosed hl hrun
  obtain ⟨s2, h2⟩ := fuse_sound hPwf h1
  exact ⟨fuse_wf _ hPwf, fuse_closed _ hPcl, s2, h2⟩

/-- Backend soundness from `RB64.Sem` through `lower ≫ slotAlloc ≫ fuse` (`<= std3`). -/
public theorem rb64_to_optLir_sound {R : RB64.Prog} {P : FastInterp.Prog}
    (hwf : R.wf = true) (hclosed : R.closed = true) (hl : RB64.lower R = .ok P)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : RB64.run R fuel (RB64.init R entry args m) = .done res m') :
    let Popt := FastInterp.fuse (FastInterp.slotAlloc P)
    FastInterp.Prog.wf Popt = true ∧
    FastInterp.Prog.closed Popt = true ∧
    ∃ steps, FastInterp.AVM.run Popt steps (FastInterp.AVM.init Popt entry args m) =
      .done res m' := by
  have hsh := lower_shape hwf hl
  have hPwf : FastInterp.Prog.wf P = true := hsh.1
  have hPcl : FastInterp.Prog.closed P = true := hsh.2.1 hclosed
  have hSAwf : FastInterp.Prog.wf (FastInterp.slotAlloc P) = true := FastInterp.slotAlloc_wf P hPwf
  have hSAcl : FastInterp.Prog.closed (FastInterp.slotAlloc P) = true :=
    FastInterp.slotAlloc_closed P hPcl
  obtain ⟨s1, h1⟩ := lower_sound hwf hclosed hl hrun
  obtain ⟨s2, h2⟩ := slotAlloc_avm_sim hPwf h1
  obtain ⟨s3, h3⟩ := fuse_sound hSAwf h2
  exact ⟨fuse_wf _ hSAwf, fuse_closed _ hSAcl, s3, h3⟩

/-- Parallel `RB64.optRB64Par` equals sequential `RB64.optRB64` (`<= std3`). -/
public theorem optRB64Par_eq (R : RB64.Prog)
    (useSlotAlloc : Bool := true) (useBlockOpt : Bool := true) (truncSt4 : Bool := true)
    (workers : Nat := 24) (threshold : Nat := 16) :
    RB64.optRB64Par R useSlotAlloc useBlockOpt truncSt4 workers threshold =
      RB64.optRB64 R useSlotAlloc useBlockOpt truncSt4 := by
  unfold RB64.optRB64Par RB64.optRB64
  cases useSlotAlloc <;> cases useBlockOpt <;>
    simp [RB64.slotAllocPar_eq, RB64.optProgPar_eq]

/-- Parallel `RB64.compileModuleOptPar` equals sequential `RB64.compileModuleOpt` (`<= std3`). -/
public theorem compileModuleOptPar_eq (M : Module)
    (useSlotAlloc : Bool := true) (useBlockOpt : Bool := true) (truncSt4 : Bool := true)
    (workers : Nat := 24) (threshold : Nat := 16) :
    RB64.compileModuleOptPar M useSlotAlloc useBlockOpt truncSt4 workers threshold =
      RB64.compileModuleOpt M useSlotAlloc useBlockOpt truncSt4 := by
  unfold RB64.compileModuleOptPar RB64.compileModuleOpt
  rw [compileModulePar_eq]
  cases QbeToRB64.compileModule M with
  | error _ => rfl
  | ok R => dsimp only; rw [optRB64Par_eq R useSlotAlloc useBlockOpt truncSt4 workers threshold]

/-- Pure `0`-`@[extern]` backend soundness from `RB64.Sem` through native
`RB64.slotAlloc ≫ RB64.optProg (checkProgOpt) ≫ Prog.toFI` (`<= std3`). -/
public theorem rb64_to_optRB64_toFI_sound {R : RB64.Prog}
    (hwf : R.wf = true) (hclosed : R.closed = true) (truncSt4 : Bool := true)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : RB64.run R fuel (RB64.init R entry args m) = .done res m') :
    let Popt := (RB64.optProg (RB64.slotAlloc R) truncSt4 fiKernelProt).toFI
    FastInterp.Prog.wf Popt = true ∧
    FastInterp.Prog.closed Popt = true ∧
    ∃ steps, FastInterp.AVM.run Popt steps (FastInterp.AVM.init Popt entry args m) =
      .done res m' := by
  have hSAwf : (RB64.slotAlloc R).wf = true := RB64.slotAlloc_wf R hwf
  have hSAcl : (RB64.slotAlloc R).closed = true := RB64.slotAlloc_closed R hclosed
  have hOptWf : (RB64.optProg (RB64.slotAlloc R) truncSt4 fiKernelProt).wf = true :=
    RB64.optProg_wf _ hSAwf truncSt4 fiKernelProt
  have hOptCl : (RB64.optProg (RB64.slotAlloc R) truncSt4 fiKernelProt).closed = true :=
    RB64.optProg_closed _ hSAcl truncSt4 fiKernelProt
  obtain ⟨s1, h1⟩ := RB64.slotAlloc_sound hwf hclosed hrun
  obtain ⟨s2, h2⟩ := RB64.optProg_sound hSAwf truncSt4 fiKernelProt h1
  exact ⟨prog_toFI_wf hOptWf, prog_toFI_closed hOptCl, s2,
    (toFI_run_eq hOptWf hOptCl s2 entry args m).trans h2⟩

private theorem optProg_getElem_spec (P : RB64.Prog) (truncSt4 : Bool)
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

/-- Structural invariants of `RB64.compileVM R = .ok cp` across all internal stages (`lir`,
`allocLir`, `optLir`, `packed`, `packedValid`, symbol table & function arities) under the native
`RB64.slotAlloc ≫ RB64.optProg (checkProgOpt) ≫ Prog.toFI` pipeline (`<= std3`). -/
public theorem compileVM_shape {R : RB64.Prog} {cp : CompiledProg}
    (hwf : R.wf = true) (hclosed : R.closed = true)
    (hvm : RB64.compileVM R = .ok cp) :
    cp.src = R ∧
    cp.lir = R.toFI ∧
    cp.allocLir = (RB64.slotAlloc R).toFI ∧
    cp.optLir = (RB64.optProg (RB64.slotAlloc R) true fiKernelProt).toFI ∧
    cp.packed = FastInterp.packProg cp.optLir ∧
    cp.packedValid = FastInterp.checkPacked cp.optLir cp.packed ∧
    FastInterp.Prog.wf cp.lir = true ∧
    FastInterp.Prog.closed cp.lir = true ∧
    FastInterp.Prog.wf cp.allocLir = true ∧
    FastInterp.Prog.closed cp.allocLir = true ∧
    FastInterp.Prog.wf cp.optLir = true ∧
    FastInterp.Prog.closed cp.optLir = true ∧
    ∀ {nm : String} {idx : Nat} {rInfo : RB64.FnInfo},
      R.findFn nm = some idx → R.fns[idx]? = some rInfo →
      ∃ oInfo : FastInterp.FnInfo,
        cp.optLir.findFn nm = some idx ∧
        cp.optLir.fns[idx]? = some oInfo ∧
        oInfo.arity = rInfo.arity ∧
        oInfo.retCount = rInfo.retCount := by
  unfold RB64.compileVM at hvm
  simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvm
  cases hvm
  have hLwf : FastInterp.Prog.wf R.toFI = true := prog_toFI_wf hwf
  have hLcl : FastInterp.Prog.closed R.toFI = true := prog_toFI_closed hclosed
  have hSAwfRb : (RB64.slotAlloc R).wf = true := RB64.slotAlloc_wf R hwf
  have hSAclRb : (RB64.slotAlloc R).closed = true := RB64.slotAlloc_closed R hclosed
  have hOptWfRb : (RB64.optProg (RB64.slotAlloc R) true fiKernelProt).wf = true :=
    RB64.optProg_wf _ hSAwfRb true fiKernelProt
  have hOptClRb : (RB64.optProg (RB64.slotAlloc R) true fiKernelProt).closed = true :=
    RB64.optProg_closed _ hSAclRb true fiKernelProt
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hLwf, hLcl,
    prog_toFI_wf hSAwfRb, prog_toFI_closed hSAclRb,
    prog_toFI_wf hOptWfRb, prog_toFI_closed hOptClRb, ?_⟩
  intro nm idx rInfo hRfind hRget
  obtain ⟨hSAfind, saInfo, hSAget, hSAar, hSArc⟩ := RB64.slotAlloc_fn_spec R nm hRfind hRget
  obtain ⟨oInfo, hOget, hOar, hOrc⟩ :=
    optProg_getElem_spec (RB64.slotAlloc R) true fiKernelProt hSAget
  refine ⟨oInfo, ?_, hOget, hOar.trans hSAar, hOrc.trans hSArc⟩
  change (RB64.optProg (RB64.slotAlloc R) true fiKernelProt).findFn nm = some idx
  rw [RB64.optProg_findFn _ nm true fiKernelProt, hSAfind]

/-- Forward AVM soundness for `RB64.VM.compileVM`: every terminating `cp.runSem` terminates with
identical return words and memory under `cp.runLIR` (`RB64.slotAlloc ≫ RB64.optProg ≫ Prog.toFI`,
`<= std3`). -/
public theorem compileVM_runLIR_sound {R : RB64.Prog} {cp : CompiledProg}
    (hwf : R.wf = true) (hclosed : R.closed = true) (hvm : RB64.compileVM R = .ok cp)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : cp.runSem fuel entry args m = .done res m') :
    ∃ steps, cp.runLIR steps entry args m = .done res m' := by
  obtain ⟨hsrc, _, _, hopt, _⟩ := compileVM_shape hwf hclosed hvm
  unfold CompiledProg.runSem at hrun
  rw [hsrc] at hrun
  unfold CompiledProg.runLIR
  rw [hopt]
  exact (rb64_to_optRB64_toFI_sound hwf hclosed true hrun).2.2

/-- Parallel `RB64.compileVMPar` equals sequential `RB64.compileVM` (`<= std3`). -/
public theorem compileVMPar_eq (R : RB64.Prog) (workers threshold : Nat) :
    RB64.compileVMPar R workers threshold = RB64.compileVM R := by
  unfold RB64.compileVMPar RB64.compileVM
  simp [RB64.slotAllocPar_eq, RB64.optProgPar_eq]

/-- **End-to-End `RB64.Sem → Pack64VM` Execution Soundness (`<= std3`):**
For any well-formed, closed `R : RB64.Prog` compiled via `RB64.compileVM R = .ok cp` whose
translation validator passed (`cp.packedValid = true`), every terminating `RB64.Sem` run refines
directly to fuel-free `Pack64VM` execution (`runPackedSafe`) with identical return words and
refined linear memory (`MemRefines`). -/
public theorem compileVM_runPackedSafe_sound {R : RB64.Prog} {cp : CompiledProg}
    (hwf : R.wf = true) (hclosed : R.closed = true)
    (hvm : RB64.compileVM R = .ok cp)
    (hvalid : cp.packedValid = true)
    {entry : String} {idx : Nat} {rInfo : RB64.FnInfo}
    (hfind : R.findFn entry = some idx) (hfn : R.fns[idx]? = some rInfo)
    {args : List UInt64} (hargs : args.length ≤ rInfo.arity.toNat)
    {m m' : Mem 64} {mem0 : ByteArray}
    (hmemSz : mem0.size < USize.size) (hmemRef : MemRefines mem0 m)
    {res : List UInt64} {fuel : Nat}
    (hrun : cp.runSem fuel entry args m = .done res m') :
    ∃ (oInfo : FastInterp.FnInfo)
      (hchk : FastInterp.checkPacked cp.optLir cp.packed = true)
      (hs : VM.SafeHalts cp.optLir (initVMState oInfo args mem0)),
      cp.optLir.findFn entry = some idx ∧
      cp.optLir.fns[idx]? = some oInfo ∧
      let s0 := initVMState oInfo args mem0
      let out := runPackedSafe cp.optLir cp.packed hchk
        s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      out.1 = res ∧ MemRefines out.2 m' := by
  obtain ⟨_, _, _, _, _, hvalEq, _, _, _, _, hOwf, hOcl, hfnMap⟩ :=
    compileVM_shape hwf hclosed hvm
  have hchk : FastInterp.checkPacked cp.optLir cp.packed = true := hvalEq ▸ hvalid
  obtain ⟨oInfo, hOfind, hOget, hOar, _⟩ := hfnMap hfind hfn
  obtain ⟨steps, hLir⟩ := compileVM_runLIR_sound hwf hclosed hvm hrun
  have hRel := stateRel_of_init hOwf hOcl hOfind hOget (hOar ▸ hargs) hmemSz hmemRef
  obtain ⟨hs, hres, href'⟩ := vm_refines hOwf hRel hLir
  refine ⟨oInfo, hchk, hs, hOfind, hOget, ?_⟩
  let s0 := initVMState oInfo args mem0
  have hEqPacked :
      runPackedSafe cp.optLir cp.packed hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs =
      VM.runSafe cp.optLir s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs := by
    rw [runPackedSafe_refines_runSafeSlow, ← VM.runSafe_eq_slow]
  dsimp only [s0] at hEqPacked ⊢
  rw [hEqPacked]
  exact ⟨hres, href'⟩

/-- Any ready `RB64.compileVM` output (`cp.isReady = true`) satisfies `KernelCheckPackedCompat`
against post-FI-ROAD-6b `Pack64.checkPacked` (`verifySuperDead` & `verifyMacroWords`). -/
public theorem compileVM_kernelCheckPackedCompat {R : RB64.Prog} {cp : CompiledProg}
    (hwf : R.wf = true) (hclosed : R.closed = true)
    (hvm : RB64.compileVM R = .ok cp) (hready : cp.isReady = true) :
    KernelCheckPackedCompat cp.optLir cp.packed ∧
    verifySuperDead cp.optLir cp.packed = true ∧
    verifyMacroWords cp.optLir cp.packed = true := by
  obtain ⟨_, _, _, _, _, hvalEq, _⟩ := compileVM_shape hwf hclosed hvm
  unfold CompiledProg.isReady CompiledProg.isValid at hready
  simp only [Bool.and_eq_true] at hready
  have hchk : FastInterp.checkPacked cp.optLir cp.packed = true := hvalEq ▸ hready.2
  exact ⟨hchk, checkPacked_verifySuperDead hchk, checkPacked_verifyMacroWords hchk⟩

/-! ## 3. Full End-to-End `QBE IR → RB64 → Pack64VM` Composition (`<= std3`) -/

/-- Full `QBE IR → RB64 → RB64.slotAlloc → RB64.optProg → Prog.toFI` `VerifiedModProp` witness for
`RB64.compileModuleToVM` (`<= std3`). -/
public theorem compileModuleToVM_verifiedModProp {M : Module} {cp : CompiledProg}
    (hc : RB64.compileModuleToVM M = .ok cp) : VerifiedModProp M cp.optLir := by
  obtain ⟨R, hC, hV⟩ := compileModuleToVM_inv hc
  obtain ⟨hRwf, hRcl, _⟩ := compileModule_wf hC
  obtain ⟨_, _, _, hopt, _⟩ := compileVM_shape hRwf hRcl hV
  rw [hopt]
  exact VerifiedModProp.ofRB64Prog hC true true true

/-- Full `QBE IR → RB64 → optLir` AVM soundness for `RB64.compileModuleToVM` (`<= std3`). -/
public theorem compileModuleToVM_sound {M : Module} {cp : CompiledProg}
    (hc : RB64.compileModuleToVM M = .ok cp)
    {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m m' : Mem 64} {res : Tup Val g.rs}
    (hg : g ∈ M.fns) (hinterp : interpFn M fuel g args m = .ok res m') :
    ∃ steps, cp.runLIR steps g.name (encTup args) m = .done (encTup res) m' :=
  (compileModuleToVM_verifiedModProp hc).compileSound hg hinterp

/-- Parallel `RB64.compileModuleToVMPar` equals sequential `RB64.compileModuleToVM` (`<= std3`). -/
public theorem compileModuleToVMPar_eq (M : Module) (workers threshold : Nat) :
    RB64.compileModuleToVMPar M workers threshold = RB64.compileModuleToVM M := by
  unfold RB64.compileModuleToVMPar RB64.compileModuleToVM
  rw [compileModulePar_eq]
  cases QbeToRB64.compileModule M with
  | error _ => rfl
  | ok R => dsimp only; rw [compileVMPar_eq]

/-- **Headline Full End-to-End `QBE IR → RB64 → Pack64VM` Soundness Theorem (`<= std3`):**
Composes `QbeToRB64.compileModule` (`PR2`+`PR3`) → `RB64.lower` (`PR1`) → `FastInterp.slotAlloc`
(256-slot alloc + CopyProp) → `FastInterp.fuse` (Fuse + FuseAmode + CleanJmp) → `Pack64.checkPacked`
+ `Pack64VM` (`runPackedSafe`, including `PR4` kernels and `FI-ROAD-6b` chain superops). -/
public theorem compileModuleToVM_runPackedSafe_sound {M : Module} {cp : CompiledProg}
    (hc : RB64.compileModuleToVM M = .ok cp)
    (hvalid : cp.packedValid = true)
    {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m m' : Mem 64} {res : Tup Val g.rs}
    (hg : g ∈ M.fns) (hinterp : interpFn M fuel g args m = .ok res m')
    {mem0 : ByteArray} (hmemSz : mem0.size < USize.size) (hmemRef : MemRefines mem0 m) :
    ∃ (idx : Nat) (oInfo : FastInterp.FnInfo)
      (hchk : FastInterp.checkPacked cp.optLir cp.packed = true)
      (hs : VM.SafeHalts cp.optLir (initVMState oInfo (encTup args) mem0)),
      cp.optLir.findFn g.name = some idx ∧
      cp.optLir.fns[idx]? = some oInfo ∧
      let s0 := initVMState oInfo (encTup args) mem0
      let out := runPackedSafe cp.optLir cp.packed hchk
        s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      out.1 = encTup res ∧ MemRefines out.2 m' := by
  obtain ⟨R, hC, hV⟩ := compileModuleToVM_inv hc
  obtain ⟨hRwf, hRcl, _, hRfn⟩ := compileModule_wf hC
  obtain ⟨idx, rInfo, hRfind, hRget, hRar, _⟩ := hRfn hg
  obtain ⟨rbSteps, hrbRun⟩ := compileModule_sound hC hg hinterp
  have hsrc : cp.src = R := (compileVM_shape hRwf hRcl hV).1
  have hsem : cp.runSem rbSteps g.name (encTup args) m = .done (encTup res) m' := by
    unfold CompiledProg.runSem
    rw [hsrc]
    exact hrbRun
  have hargsLen : (encTup args).length ≤ rInfo.arity.toNat := by
    rw [encTup_length, hRar]; exact Nat.le_refl _
  obtain ⟨oInfo, hchk, hs, hOfind, hOget, hPack⟩ :=
    compileVM_runPackedSafe_sound hRwf hRcl hV hvalid hRfind hRget hargsLen hmemSz hmemRef hsem
  exact ⟨idx, oInfo, hchk, hs, hOfind, hOget, hPack⟩

/-- Proof-carrying end-to-end `QBE IR → RB64 → Pack64VM` compilation artifact bundling the
`RB64.CompiledProg`, its `VerifiedModProp M cp.optLir`, and its validated `checkPacked = true`
witness (`<= std3`). -/
public structure VerifiedPack64RB64 (M : Module) : Type where
  cp : CompiledProg
  verified : VerifiedModProp M cp.optLir
  checked : FastInterp.checkPacked cp.optLir cp.packed = true

/-- Compile `M` end-to-end through `RB64` (`QbeToRB64.compileModulePar → RB64.compileVMPar`)
into a proof-carrying `VerifiedPack64RB64 M` artifact (`<= std3`). -/
public def compileToPack64RB64 (M : Module) (useParallel : Bool := true)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    Except String (VerifiedPack64RB64 M) :=
  let ⟨res, hEq⟩ :
      { r : Except PipelineError CompiledProg // r = RB64.compileModuleToVM M } :=
    if useParallel then
      ⟨RB64.compileModuleToVMPar M workers threshold,
        compileModuleToVMPar_eq M workers threshold⟩
    else
      ⟨RB64.compileModuleToVM M, rfl⟩
  match res, hEq with
  | .error e, _ => .error s!"RB64 compileModuleToVM failed: {reprStr e}"
  | .ok cp, hOk =>
    if hchk : FastInterp.checkPacked cp.optLir cp.packed = true then
      .ok {
        cp := cp
        verified := compileModuleToVM_verifiedModProp hOk.symm
        checked := hchk
      }
    else
      .error "RB64 checkPacked validation failed"

/-- Every `compileToPack64RB64 M` artifact executes any terminating `FlatInterp.interpFn` call
soundly on `Pack64VM` (`runPackedSafe`) with identical return words and refined memory (`<= std3`).
-/
public theorem compileToPack64RB64_sound {M : Module} {vp : VerifiedPack64RB64 M}
    {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m m' : Mem 64} {res : Tup Val g.rs}
    (hg : g ∈ M.fns) (hinterp : interpFn M fuel g args m = .ok res m')
    {mem0 : ByteArray} (hmemSz : mem0.size < USize.size) (hmemRef : MemRefines mem0 m) :
    ∃ (idx : Nat) (oInfo : FastInterp.FnInfo)
      (hs : VM.SafeHalts vp.cp.optLir (initVMState oInfo (encTup args) mem0)),
      vp.cp.optLir.findFn g.name = some idx ∧
      vp.cp.optLir.fns[idx]? = some oInfo ∧
      let s0 := initVMState oInfo (encTup args) mem0
      let out := runPackedSafe vp.cp.optLir vp.cp.packed vp.checked
        s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      out.1 = encTup res ∧ MemRefines out.2 m' := by
  obtain ⟨idx, oInfo, hfind, hget, har⟩ := vp.verified.fnSpec hg
  obtain ⟨steps, hAVM⟩ := vp.verified.compileSound hg hinterp
  have hargsLen : (encTup args).length ≤ oInfo.arity.toNat := by
    rw [encTup_length, har]; exact Nat.le_refl _
  have hRel := stateRel_of_init vp.verified.wf vp.verified.closed hfind hget hargsLen hmemSz hmemRef
  obtain ⟨hs, hres, href'⟩ := vm_refines vp.verified.wf hRel hAVM
  refine ⟨idx, oInfo, hs, hfind, hget, ?_⟩
  let s0 := initVMState oInfo (encTup args) mem0
  have hEqPacked :
      runPackedSafe vp.cp.optLir vp.cp.packed vp.checked
        s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs =
      VM.runSafe vp.cp.optLir s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs := by
    rw [runPackedSafe_refines_runSafeSlow, ← VM.runSafe_eq_slow]
  dsimp only [s0] at hEqPacked ⊢
  rw [hEqPacked]
  exact ⟨hres, href'⟩

end LeanQbe.T.FastInterp.RB64
