/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Lower
public import LeanQbe.T.FastInterp.RB64.Emit
public import LeanQbe.T.FastInterp.RB64.Compile
public import LeanQbe.T.FastInterp.RB64.VM
public import LeanQbe.T.FastInterp.ProgClosed
public import LeanQbe.T.FastInterp.EnvRelLemmas
public import LeanQbe.T.FlatInterp

/-!
# Frozen Parallel Proof Interfaces (`LeanQbe.T.FastInterp.RB64.Statements`)

Freezes the exact theorem signatures connecting parallel `RB64-PR1` through `RB64-PR6` so all five
downstream PRs can execute concurrently with zero file conflicts and zero signature drift:
* **PR1 (`Lower*Lemmas`):** `LowerShape`, `LowerSound`, `LowerParEq`.
* **PR2 (`Op*Lemmas`):** `EmitOpSound`, `EmitLoadSound`, `EmitStoreSound`, `EmitRetSound`,
  `EmitSoundBundle`.
* **PR3 (`Code/Wf/Rel/Sound*Lemmas`):** `CompileModuleWf`, `CompileModuleSound`,
  `CompileModuleSoundOf`, `CompileModuleSoundOfBundle`, `CompileModuleParEq`.
* **PR4 (`Pack64*RB64*Lemmas`):** `KernelTemplateExact`, `KernelCheckPackedCompat`.
* **PR5 (`DiffParityTest` / static gate):** `ParityCaseOk`.
* **PR6 (`EndToEndLemmas`):** `RB64VerifiedModSpec` (matching `FastInterp.VerifiedModProp`
  field-for-field, with `rb64_verifiedModSpec_of` already proved here in PR0) and `VMBackendSound`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## PR1 Frozen Interfaces: Lowering Soundness (`RB64 → FastInterp.Prog`) -/

/-- Structural invariants preserved by `RB64.lower`
(discharges `VerifiedModProp.{wf,closed,fnSpec}`). -/
def LowerShape : Prop :=
  ∀ {R : RB64.Prog} {P : FastInterp.Prog},
    R.wf = true → RB64.lower R = .ok P →
      FastInterp.Prog.wf P = true ∧
      (R.closed = true → FastInterp.Prog.closed P = true) ∧
      P.fnNames = R.fnNames ∧
      P.fns.size = R.fns.size ∧
      (∀ nm, P.findFn nm = R.findFn nm) ∧
      ∀ (idx : Nat) (rInfo : RB64.FnInfo), R.fns[idx]? = some rInfo →
        ∃ pInfo : FastInterp.FnInfo,
          P.fns[idx]? = some pInfo ∧
          pInfo.arity = rInfo.arity ∧
          pInfo.retCount = rInfo.retCount

/-- Forward simulation of `RB64.lower`: every terminating `RB64.run` terminates with identical
results and memory under `FastInterp.AVM.run`. -/
def LowerSound : Prop :=
  ∀ {R : RB64.Prog} {P : FastInterp.Prog},
    R.wf = true → R.closed = true → RB64.lower R = .ok P →
    ∀ {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat},
      RB64.run R fuel (RB64.init R entry args m) = .done res m' →
      ∃ steps, FastInterp.AVM.run P steps (FastInterp.AVM.init P entry args m) = .done res m'

/-- Equivalence of parallel `RB64.lowerPar` with sequential `RB64.lower`. -/
def LowerParEq : Prop :=
  ∀ (R : RB64.Prog) (workers threshold : Nat),
    RB64.lowerPar R workers threshold = RB64.lower R

/-! ## PR2 Frozen Interfaces: QBE → RB64 Operation Soundness -/

/-- Operation-level soundness of `QbeToRB64.emitOp` (the RB64 analog of `reachIn_emitOp`).
Discharges `PR3`'s `CompileModuleSoundOf`. -/
def EmitOpSound : Prop :=
  ∀ {R : RB64.Prog} {info : RB64.FnInfo}
    (_hwf : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (_hpriv : info.privBase.toNat < info.numSlots.toNat)
    (_h65 : info.numSlots.toNat < 65536)
    (s : FastInterp.AVM.State) (vs : List ((t : Ty) × Val t))
    {rs : List Ty} (op : Op K rs) (r : Tup Val rs)
    (_hsup : QbeToRB64.opRB64Supported op.code = true)
    (_hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length info.privBase.toNat op))
    (_hlo : info.entry.toNat ≤ s.pc)
    (_hhi : s.pc + (QbeToRB64.emitOp vs.length info.privBase.toNat op).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (_hrel : FastInterp.EnvRel vs s.frame)
    (_hreq : QbeToRB64.opReqSlots vs.length op ≤ info.privBase.toNat)
    (_hlen : s.frame.length = info.numSlots.toNat)
    (_heval : evalOp vs op = some r),
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length info.privBase.toNat op).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length info.privBase.toNat op).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.privBase.toNat ∧
      FastInterp.EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?)

/-- Load emission soundness of `QbeToRB64.emitLoad` (`.bool` uses `.lbu`; source traps on `≥ 2`). -/
def EmitLoadSound : Prop :=
  ∀ {R : RB64.Prog} {info : RB64.FnInfo}
    (_hwf : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (_h65 : info.numSlots.toNat < 65536)
    (s : FastInterp.AVM.State) (vs : List ((t : Ty) × Val t))
    (t : Ty) (a : Arg K i64) (addr : BitVec 64) (v : Val t)
    (_hsup : tyFiMemSupported t = true)
    (_hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitLoad vs.length t a))
    (_hlo : info.entry.toNat ≤ s.pc)
    (_hhi : s.pc + (QbeToRB64.emitLoad vs.length t a).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (_hrel : FastInterp.EnvRel vs s.frame)
    (_hreq : vs.length + 1 ≤ info.privBase.toNat)
    (_hpriv : info.privBase.toNat ≤ info.numSlots.toNat)
    (_hlen : s.frame.length = info.numSlots.toNat)
    (_ha : evalArg vs a = some addr)
    (_hld : loadVal s.mem t addr = some v),
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitLoad vs.length t a).length s
        { s with
          pc := s.pc + (QbeToRB64.emitLoad vs.length t a).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      FastInterp.EnvRel (⟨t, v⟩ :: vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?)

/-- Store emission soundness of `QbeToRB64.emitStore`. -/
def EmitStoreSound : Prop :=
  ∀ {R : RB64.Prog} {info : RB64.FnInfo}
    (_hwf : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (_h65 : info.numSlots.toNat < 65536)
    (s : FastInterp.AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (v : Arg K t) (a : Arg K i64) (vv : Val t) (addr : BitVec 64)
    (_hsup : tyFiMemSupported t = true)
    (_hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitStore vs.length v a))
    (_hlo : info.entry.toNat ≤ s.pc)
    (_hhi : s.pc + (QbeToRB64.emitStore vs.length v a).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (_hrel : FastInterp.EnvRel vs s.frame)
    (_hreq : vs.length + 2 ≤ info.privBase.toNat)
    (_hpriv : info.privBase.toNat ≤ info.numSlots.toNat)
    (_hlen : s.frame.length = info.numSlots.toNat)
    (_hv : evalArg vs v = some vv)
    (_ha : evalArg vs a = some addr)
    (_hok : storeOk s.mem t addr = true),
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitStore vs.length v a).length s
        { s with
          pc := s.pc + (QbeToRB64.emitStore vs.length v a).length
          frame := frame'
          mem := storeMem s.mem t addr vv } ∧
      frame'.length = info.numSlots.toNat ∧
      FastInterp.EnvRel vs frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?)

/-- Return emission soundness of `QbeToRB64.emitRet`. -/
def EmitRetSound : Prop :=
  ∀ {R : RB64.Prog} {info : RB64.FnInfo}
    (_hwf : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (_h65 : info.numSlots.toNat < 65536)
    (s : FastInterp.AVM.State) (vs : List ((t : Ty) × Val t))
    {rs : List Ty} (args : Tup (Arg K) rs) (r : Tup Val rs)
    (_hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitRet vs.length args))
    (_hlo : info.entry.toNat ≤ s.pc)
    (_hhi : s.pc + (QbeToRB64.emitRet vs.length args).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (_hrel : FastInterp.EnvRel vs s.frame)
    (_hreq : vs.length + rs.length ≤ info.privBase.toNat)
    (_hpriv : info.privBase.toNat ≤ info.numSlots.toNat)
    (_hlen : s.frame.length = info.numSlots.toNat)
    (_hrc : s.retCount = rs.length)
    (_heval : evalArgs vs args = some r),
    (s.stk = [] →
      RB64.run R (QbeToRB64.emitRet vs.length args).length s = .done (encTup r) s.mem) ∧
    (∀ saved rest, s.stk = saved :: rest →
      RB64.ReachIn R (QbeToRB64.emitRet vs.length args).length s
        { pc := saved.pc
          frame := FastInterp.AVM.writeSlice saved.frame saved.retBase.toNat (encTup r)
          retCount := saved.retCount
          mem := s.mem
          stk := rest })

/-- Combined PR2 soundness bundle (`emitOp` + `emitLoad` + `emitStore` + `emitRet`). -/
def EmitSoundBundle : Prop :=
  EmitOpSound ∧ EmitLoadSound ∧ EmitStoreSound ∧ EmitRetSound

/-! ## PR3 Frozen Interfaces: QBE → RB64 Module / CFG Soundness -/

/-- Structural well-formedness, closure, `privOk`, `fnSpec`, and `< 65536` slot bounds of
`QbeToRB64.compileModule`. -/
def CompileModuleWf : Prop :=
  ∀ {M : Module} {R : RB64.Prog},
    QbeToRB64.compileModule M = .ok R →
      R.wf = true ∧
      R.closed = true ∧
      R.privOk = true ∧
      R.fnNames = (M.fns.map (·.name)).toArray ∧
      ∀ {g : Fn}, g ∈ M.fns →
        ∃ (idx : Nat) (info : RB64.FnInfo),
          R.findFn g.name = some idx ∧
          R.fns[idx]? = some info ∧
          info.arity.toNat = g.as.length ∧
          info.retCount.toNat = g.rs.length ∧
          info.privBase.toNat < info.numSlots.toNat ∧
          info.numSlots.toNat < 65536

/-- Top-level QBE → RB64 compilation soundness (`FlatInterp.interpFn` → `RB64.run`). -/
def CompileModuleSound : Prop :=
  ∀ {M : Module} {R : RB64.Prog},
    QbeToRB64.compileModule M = .ok R →
    ∀ {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m m' : Mem 64} {res : Tup Val g.rs},
      g ∈ M.fns →
      interpFn M fuel g args m = .ok res m' →
      ∃ steps, RB64.run R steps (RB64.init R g.name (encTup args) m) = .done (encTup res) m'

/-- PR3 parameterized headline taking only `EmitOpSound`. -/
def CompileModuleSoundOf : Prop :=
  EmitOpSound → CompileModuleSound

/-- PR3 parameterized headline taking `EmitSoundBundle`. -/
def CompileModuleSoundOfBundle : Prop :=
  EmitSoundBundle → CompileModuleSound

/-- Equivalence of parallel `QbeToRB64.compileModulePar` with sequential `compileModule`. -/
def CompileModuleParEq : Prop :=
  ∀ (M : Module) (workers threshold : Nat),
    QbeToRB64.compileModulePar M workers threshold = QbeToRB64.compileModule M

/-! ## PR4 & PR5 Frozen Interfaces: Kernel Templates & Parity Gates -/

/-- PR4 exact AVM contract for an RB64-pipeline canonical kernel template recognizer (`Float64`,
`NatDiv`, `NatGcd`) at entry PC `pc` of an optimized LIR `FastInterp.Prog`. -/
def KernelTemplateExact (check : FastInterp.Prog → Nat → Bool)
    (spec : List UInt64 → Mem 64 → Option (List UInt64 × Mem 64)) : Prop :=
  ∀ (P : FastInterp.Prog) (pc : Nat) (s : FastInterp.AVM.State)
    (res : List UInt64) (m' : Mem 64),
    FastInterp.Prog.wf P = true →
    check P pc = true →
    s.pc = pc →
    spec s.frame s.mem = some (res, m') →
    ∃ steps, FastInterp.AVM.run P steps s = .done res m'

/-- PR4/PR5 compatibility invariant against post-FI-ROAD-6b `Pack64.checkPacked` (including
`verifySuperDead` and `pp.dirtyOk = true`). -/
def KernelCheckPackedCompat (P : FastInterp.Prog) (pp : PackedProg) : Prop :=
  FastInterp.checkPacked P pp = true ∧ pp.dirtyOk = true

/-- PR5 differential parity property for one `(M, entry, args, m, fuel)` workload. -/
def ParityCaseOk (M : Module) (entry : String) (args : List UInt64)
    (m : Mem 64) (fuel : Nat) : Prop :=
  ∃ R cp,
    QbeToRB64.compileModule M = .ok R ∧
    RB64.compileVM R = .ok cp ∧
    cp.isReady = true ∧
    cp.runSem fuel entry args m = cp.runLIR fuel entry args m

/-! ## PR6 Composition Interface (`VerifiedModProp` & `RB64.VM` Backend) -/

/-- Exact field-for-field match of `FastInterp.VerifiedModProp M P`, decoupling `Statements.lean`
from `Entry.lean` while guaranteeing `PR6` can construct `VerifiedModProp.ofRB64` with zero gaps. -/
structure RB64VerifiedModSpec (M : Module) (P : FastInterp.Prog) : Prop where
  wf : FastInterp.Prog.wf P = true
  closed : FastInterp.Prog.closed P = true
  fnSpec : ∀ {g : Fn}, g ∈ M.fns →
    ∃ (idx : Nat) (info : FastInterp.FnInfo),
      P.findFn g.name = some idx ∧ P.fns[idx]? = some info ∧
      info.arity.toNat = g.as.length
  compileSound : ∀ {g : Fn} {fuel : Nat} {args : Tup Val g.as} {m : Mem 64}
    {res : Tup Val g.rs} {m' : Mem 64},
    g ∈ M.fns → interpFn M fuel g args m = .ok res m' →
    ∃ steps, FastInterp.AVM.run P steps (FastInterp.AVM.init P g.name (encTup args) m) =
      .done (encTup res) m'

/-- Machine-checked PR0 composition theorem proving that `CompileModuleWf`, `CompileModuleSound`,
`LowerShape`, and `LowerSound` assemble directly into every field of `VerifiedModProp M P`. -/
theorem rb64_verifiedModSpec_of
    (hWf : CompileModuleWf) (hSound : CompileModuleSound)
    (hLShape : LowerShape) (hLSound : LowerSound)
    {M : Module} {R : RB64.Prog} {P : FastInterp.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) (hl : RB64.lower R = .ok P) :
    RB64VerifiedModSpec M P := by
  obtain ⟨hRwf, hRclosed, _, _, hRfn⟩ := hWf hc
  obtain ⟨hPwf, hPclosedFn, _, _, hPfind, hPfns⟩ := hLShape hRwf hl
  refine ⟨hPwf, hPclosedFn hRclosed, ?_, ?_⟩
  · intro g hg
    obtain ⟨idx, rInfo, hRfind, hRget, hRar, _, _, _⟩ := hRfn hg
    obtain ⟨pInfo, hPget, hParEq, _⟩ := hPfns idx rInfo hRget
    refine ⟨idx, pInfo, ?_, hPget, ?_⟩
    · rw [hPfind, hRfind]
    · rw [hParEq]; exact hRar
  · intro g fuel args m res m' hg hinterp
    obtain ⟨rbSteps, hrbRun⟩ := hSound hc hg hinterp
    exact hLSound hRwf hRclosed hl hrbRun

/-- End-to-end backend refinement contract for the `RB64.VM` facade (`compileVM`). -/
def VMBackendSound : Prop :=
  ∀ {R : RB64.Prog} {cp : CompiledProg},
    R.wf = true → R.closed = true → RB64.compileVM R = .ok cp →
      cp.packedValid = true ∧
      ∀ {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat},
        cp.runSem fuel entry args m = .done res m' →
        ∃ steps, cp.runLIR steps entry args m = .done res m'

end LeanQbe.T.FastInterp.RB64
