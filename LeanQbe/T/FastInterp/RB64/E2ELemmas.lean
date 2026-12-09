/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64
public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.ToFILemmas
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
  have hSAwf : FastInterp.Prog.wf (FastInterp.slotAlloc P) = true := slotAlloc_wf P hPwf
  have hSAcl : FastInterp.Prog.closed (FastInterp.slotAlloc P) = true := slotAlloc_closed P hPcl
  obtain ⟨s1, h1⟩ := lower_sound hwf hclosed hl hrun
  obtain ⟨s2, h2⟩ := slotAlloc_avm_sim hPwf h1
  obtain ⟨s3, h3⟩ := fuse_sound hSAwf h2
  exact ⟨fuse_wf _ hSAwf, fuse_closed _ hSAcl, s3, h3⟩

private theorem lower_of_lowerWithStats {R : RB64.Prog} {P : FastInterp.Prog} {st : WindowStats}
    (h : RB64.lowerWithStats R = .ok (P, st)) : RB64.lower R = .ok P := by
  unfold RB64.lower
  rw [h]
  rfl

/-- Structural invariants of `RB64.compileVM R = .ok cp` across all internal stages (`lir`,
`allocLir`, `optLir`, `packed`, `packedValid`, symbol table & function arities). -/
public theorem compileVM_shape {R : RB64.Prog} {cp : CompiledProg}
    (hwf : R.wf = true) (hclosed : R.closed = true)
    (hvm : RB64.compileVM R = .ok cp) :
    cp.src = R ∧
    RB64.lower R = .ok cp.lir ∧
    cp.allocLir = FastInterp.slotAlloc cp.lir ∧
    cp.optLir = FastInterp.fuse cp.allocLir ∧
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
  cases hls : RB64.lowerWithStats R with
  | error e => simp only [hls] at hvm; cases hvm
  | ok pair =>
    rcases pair with ⟨lir, st⟩
    simp only [hls] at hvm
    cases hvm
    have hl : RB64.lower R = .ok lir := lower_of_lowerWithStats hls
    have hsh := lower_shape hwf hl
    have hLwf : FastInterp.Prog.wf lir = true := hsh.1
    have hLcl : FastInterp.Prog.closed lir = true := hsh.2.1 hclosed
    have hSAwf : FastInterp.Prog.wf (FastInterp.slotAlloc lir) = true := slotAlloc_wf lir hLwf
    have hSAcl : FastInterp.Prog.closed (FastInterp.slotAlloc lir) = true :=
      slotAlloc_closed lir hLcl
    have hFwf : FastInterp.Prog.wf (FastInterp.fuse (FastInterp.slotAlloc lir)) = true :=
      fuse_wf _ hSAwf
    have hFcl : FastInterp.Prog.closed (FastInterp.fuse (FastInterp.slotAlloc lir)) = true :=
      fuse_closed _ hSAcl
    refine ⟨rfl, hl, rfl, rfl, rfl, rfl, hLwf, hLcl, hSAwf, hSAcl, hFwf, hFcl, ?_⟩
    intro nm idx rInfo hRfind hRget
    have hLfind : lir.findFn nm = some idx := by rw [hsh.2.2.2.2.1, hRfind]
    obtain ⟨lInfo, hLget, hLar, hLrc⟩ := hsh.2.2.2.2.2 idx rInfo hRget
    have hSA := slotAlloc_fn_spec lir nm hLfind hLget
    have hFu := fuse_fn_spec (FastInterp.slotAlloc lir) nm hSA.1 hSA.2.1
    refine ⟨_, hFu.1, hFu.2.1, ?_, ?_⟩
    · rw [hFu.2.2.1, hSA.2.2.1, hLar]
    · rw [hFu.2.2.2.1, hSA.2.2.2, hLrc]

/-- Forward AVM soundness for `RB64.VM.compileVM`: every terminating `cp.runSem` terminates with
identical return words and memory under `cp.runLIR` (`lower ≫ slotAlloc ≫ fuse`, `<= std3`). -/
public theorem compileVM_runLIR_sound {R : RB64.Prog} {cp : CompiledProg}
    (hwf : R.wf = true) (hclosed : R.closed = true) (hvm : RB64.compileVM R = .ok cp)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : cp.runSem fuel entry args m = .done res m') :
    ∃ steps, cp.runLIR steps entry args m = .done res m' := by
  obtain ⟨hsrc, hl, halloc, hopt, _⟩ := compileVM_shape hwf hclosed hvm
  unfold CompiledProg.runSem at hrun
  rw [hsrc] at hrun
  unfold CompiledProg.runLIR
  rw [hopt, halloc]
  exact (rb64_to_optLir_sound hwf hclosed hl hrun).2.2

/-- Parallel `RB64.compileVMPar` equals sequential `RB64.compileVM` (`<= std3`). -/
public theorem compileVMPar_eq (R : RB64.Prog) (workers threshold : Nat) :
    RB64.compileVMPar R workers threshold = RB64.compileVM R := by
  unfold RB64.compileVMPar RB64.compileVM
  rw [lowerParWithStats_eq]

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

/-- Full `QBE IR → RB64 → SlotAlloc → CopyProp → Fuse → FuseAmode` `VerifiedModProp` witness for
`RB64.compileModuleToVM` (`<= std3`). -/
public theorem compileModuleToVM_verifiedModProp {M : Module} {cp : CompiledProg}
    (hc : RB64.compileModuleToVM M = .ok cp) : VerifiedModProp M cp.optLir := by
  obtain ⟨R, hC, hV⟩ := compileModuleToVM_inv hc
  obtain ⟨hRwf, hRcl, _⟩ := compileModule_wf hC
  obtain ⟨_, hl, halloc, hopt, _⟩ := compileVM_shape hRwf hRcl hV
  rw [hopt, halloc]
  exact (VerifiedModProp.ofRB64Split hC hl).slotAlloc.fuse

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
