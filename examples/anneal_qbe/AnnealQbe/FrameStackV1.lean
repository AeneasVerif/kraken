module

public import AnnealQbe.TermExtract
meta import LeanQbe.T.Native.Std3Guard

/-!
# Profile v1 Frame-Stack & Small-Step Invariants (`AnnealQbe.FrameStackV1`)

Pure small-step invariants over Anneal Profile v1 `evalStep` and `runDetSteps`:
- Single-step non-termination and metadata preservation for `evalStatement`,
  `evalTerminator`, `evalCallTerminator`, and `evalNonRootReturn`;
- Bottom-frame `retDst?`/`retTarget?` clearing (`runDetSteps_clear_bottom_retMeta`);
- Compositional call-frame decomposition (`runDetSteps_pop_frame`);
- `callerMem` preservation (`runDetSteps_preserves_callerMem`).
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics

private theorem attachCallers_fault (cs : List FrameState) (k : FaultKind) :
    attachCallers cs (.fault k) = .fault k := by cases cs <;> rfl

private theorem attachCallers_step_single (cs : List FrameState) (f : FrameState)
    (cm : CallerMemory) (mem : MemoryState) :
    attachCallers cs (.step { frames := [f], callerMem := cm, mem }) =
      .step { frames := f :: cs, callerMem := cm, mem } := by cases cs <;> rfl

private theorem attachCallers_step_eq (cs : List FrameState) {st : State} {f : FrameState}
    (hsf : st.frames = [f]) :
    attachCallers cs (.step st) =
      .step { frames := f :: cs, callerMem := st.callerMem, mem := st.mem } := by
  cases st; simp only at hsf; subst hsf; exact attachCallers_step_single cs f _ _

public theorem evalStatement_inv (body : Body) (f : FrameState) (mem : MemoryState)
    (cm : CallerMemory) (stmt : StatementKind) :
    (∀ out, evalStatement body f mem cm stmt ≠ .done out) ∧
    (∀ st, evalStatement body f mem cm stmt = .step st →
      ∃ f1, st.frames = [f1] ∧ st.callerMem = cm ∧
        f1.retDst? = f.retDst? ∧ f1.retTarget? = f.retTarget? ∧
        evalStatement body { f with retDst? := none, retTarget? := none } mem cm stmt =
          .step { st with frames := [{ f1 with retDst? := none, retTarget? := none }] }) := by
  cases stmt with
  | nop =>
    exact ⟨(fun _ h => by cases h),
      (fun st h => by cases h; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)⟩
  | storageLive id =>
    dsimp only [evalStatement]
    cases Trusted.MirSemantics.getElem? body.locals id with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some lty =>
      dsimp only
      cases Trusted.MirSemantics.getElem? f.locals id with
      | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      | some old =>
        dsimp only
        cases Trusted.MirSemantics.setElem? f.locals id (liveUninitSlot lty) with
        | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        | some locs' =>
          dsimp only
          cases deallocateLocal mem old with
          | error _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          | ok mem' =>
            exact ⟨(fun _ h => by cases h),
              (fun st h => by cases h; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)⟩
  | storageDead id =>
    dsimp only [evalStatement]
    by_cases h0 : Nat.beq id 0 = true
    · rw [ite_eq_left h0]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    · rw [ite_eq_right h0, ite_eq_right h0]
      cases Trusted.MirSemantics.getElem? f.locals id with
      | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      | some old =>
        dsimp only
        cases Trusted.MirSemantics.setElem? f.locals id .dead with
        | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        | some locs' =>
          dsimp only
          cases deallocateLocal mem old with
          | error _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          | ok mem' =>
            exact ⟨(fun _ h => by cases h),
              (fun st h => by cases h; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)⟩
  | assign dst rv =>
    dsimp only [evalStatement]
    by_cases hpe : (!dst.projection.isEmpty) = true
    · rw [ite_eq_left hpe]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    · rw [ite_eq_right hpe, ite_eq_right hpe]
      cases Trusted.MirSemantics.getElem? body.locals dst.localId with
      | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      | some dty =>
        dsimp only
        cases evalRvalue body.locals f.locals mem dty rv with
        | error _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        | ok tup =>
          dsimp only
          cases writePlace tup.2.1 tup.2.2 dst.localId dty tup.1 with
          | error _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          | ok wr =>
            exact ⟨(fun _ h => by cases h),
              (fun st h => by cases h; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)⟩
  | placeMention _ | unsupported =>
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

public theorem evalTerminator_not_return_inv (body : Body) (bb : BasicBlock) (f : FrameState)
    (mem : MemoryState) (cm : CallerMemory) (ps : PanicStrategy) (hlph : Bool)
    (hnret : bb.terminator ≠ .return_) :
    (∀ out, evalTerminator body bb f mem cm ps hlph ≠ .done out) ∧
    (∀ st, evalTerminator body bb f mem cm ps hlph = .step st →
      ∃ f1, st.frames = [f1] ∧ st.callerMem = cm ∧
        f1.retDst? = f.retDst? ∧ f1.retTarget? = f.retTarget? ∧
        evalTerminator body bb { f with retDst? := none, retTarget? := none } mem cm ps hlph =
          .step { st with frames := [{ f1 with retDst? := none, retTarget? := none }] }) := by
  dsimp only [evalTerminator]
  cases hterm : bb.terminator with
  | return_ => exact absurd hterm hnret
  | goto tgt =>
    exact ⟨(fun _ h => by cases h),
      (fun st h => by cases h; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)⟩
  | switchInt discr targets =>
    constructor
    · intro out h
      dsimp only at h
      cases hpo : evalPrimitiveOperand body.locals f.locals mem discr with
      | error _ => rw [hpo] at h; cases h
      | ok tup =>
        rcases tup with ⟨dv, l1, m1⟩
        rw [hpo] at h; dsimp only at h
        split at h <;> cases h
    · intro st h
      dsimp only at h ⊢
      cases hpo : evalPrimitiveOperand body.locals f.locals mem discr with
      | error _ => rw [hpo] at h; cases h
      | ok tup =>
        rcases tup with ⟨dv, l1, m1⟩
        rw [hpo] at h; dsimp only at h ⊢
        split at h
        · cases h
        · rename_i tgt _
          dsimp only [jumpToBlock] at h ⊢
          cases h; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | assert cond exp _ tgt _ =>
    dsimp only
    cases evalPrimitiveOperand body.locals f.locals mem cond with
    | error _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | ok tup =>
      rcases tup with ⟨cv, l1, m1⟩
      dsimp only
      cases cv with
      | bool b =>
        dsimp only
        by_cases he : (b == exp) = true
        · rw [ite_eq_left he, ite_eq_left he]
          exact ⟨(fun _ h => by cases h),
            (fun st h => by cases h; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)⟩
        · rw [ite_eq_right he]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      | _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | unreachable | unwindResume | call _ _ _ _ _ | coreCall _ _ _ _ _ | sysrootCall _ _ _ _ _
  | callNe _ _ _ _ _ | callVia _ _ _ _ _ _ | drop _ _ _ | unsupported =>
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

public theorem evalCallTerminator_inv (callerBody : Body) (bb : BasicBlock)
    (caller : FrameState) (callers : List FrameState) (mem : MemoryState)
    (cm : CallerMemory) (calleeDefId : DefId) (sysOp? : Option SysrootNumOp)
    (calleeBody : Body) (args : List Operand) (dst : Place) (tgt : Option BasicBlockId)
    (uw : UnwindAction) :
    (∀ out, evalCallTerminator callerBody bb caller callers mem cm calleeDefId sysOp?
      calleeBody args dst tgt uw ≠ .done out) ∧
    (∀ st, evalCallTerminator callerBody bb caller callers mem cm calleeDefId sysOp?
      calleeBody args dst tgt uw = .step st →
      ∃ cFrame caller' mem',
        st = { frames := cFrame :: caller' :: callers, callerMem := cm, mem := mem' } ∧
        caller'.retDst? = caller.retDst? ∧ caller'.retTarget? = caller.retTarget? ∧
        ∀ callers2, evalCallTerminator callerBody bb caller callers2 mem cm calleeDefId sysOp?
          calleeBody args dst tgt uw =
          .step { frames := cFrame :: caller' :: callers2, callerMem := cm, mem := mem' } ∧
        evalCallTerminator callerBody bb { caller with retDst? := none, retTarget? := none }
          callers2 mem cm calleeDefId sysOp? calleeBody args dst tgt uw =
          .step {
            frames := cFrame :: { caller' with retDst? := none, retTarget? := none } :: callers2
            callerMem := cm, mem := mem'
          }) := by
  dsimp only [evalCallTerminator]
  by_cases hbad : (!callTargetAdmitted callerBody bb calleeBody args dst tgt uw ||
      calleeBody.isExternal || calleeBody.basicBlocks.isEmpty ||
      !storageAnnotationsInBounds calleeBody || !discriminantTypesValid calleeBody ||
      !castTypesValid calleeBody || !assignTypesValid calleeBody ||
      !calleeBody.locals.all isSupportedScalarOrUnitTy) = true
  · rw [ite_eq_left hbad]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · rw [ite_eq_right hbad]
    constructor
    · intro out h
      cases hca : evalCallArgs callerBody.locals caller.locals mem _ args _ with
      | error _ => rw [hca] at h; cases h
      | ok ca =>
        rcases ca with ⟨avals, l1, m1⟩
        rw [hca] at h; dsimp only at h
        cases hgd : Trusted.MirSemantics.getElem? l1 dst.localId with
        | none => rw [hgd] at h; cases h
        | some sl => rw [hgd] at h; cases sl <;> cases h
    · intro st h
      cases hca : evalCallArgs callerBody.locals caller.locals mem _ args _ with
      | error _ => rw [hca] at h; cases h
      | ok ca =>
        rcases ca with ⟨avals, l1, m1⟩
        rw [hca] at h; dsimp only at h
        cases hgd : Trusted.MirSemantics.getElem? l1 dst.localId with
        | none => rw [hgd] at h; cases h
        | some sl =>
          rw [hgd] at h
          cases sl with
          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ => cases h
          | immediate _ =>
            cases h
            refine ⟨_, _, _, rfl, rfl, rfl, fun c2 => ⟨?_, ?_⟩⟩
            · dsimp only [evalCallTerminator]; rw [ite_eq_right hbad, hgd]
            · dsimp only [evalCallTerminator]; rw [ite_eq_right hbad, hgd]

public theorem evalNonRootReturn_inv (p : Program) (calleeBody : Body) (bb : BasicBlock)
    (hterm : bb.terminator = .return_)
    (callee caller : FrameState) (rest : List FrameState) (mem : MemoryState)
    (cm : CallerMemory) :
    (∀ out, evalNonRootReturn p calleeBody bb callee caller rest mem cm ≠ .done out) ∧
    (∀ st, evalNonRootReturn p calleeBody bb callee caller rest mem cm = .step st →
      ∃ (retVal : Val) (dst : Place) (tgt : BasicBlockId) (cbody : Body) (dty : MirTy)
        (cl' : List LocalSlot) (mem' : MemoryState),
        evalTerminator calleeBody bb callee mem cm p.panicStrategy p.hasLocalPanicHandler =
          .done (.returned ⟨retVal, cm⟩) ∧
        callee.retDst? = some dst ∧ dst.projection.isEmpty = true ∧
        callee.retTarget? = some tgt ∧
        activeFrameBody p caller = some cbody ∧
        Trusted.MirSemantics.getElem? cbody.locals dst.localId = some dty ∧
        writePlace caller.locals mem dst.localId dty retVal = .ok (cl', mem') ∧
        st = {
          frames := { caller with blockIdx := tgt, stmtIdx := 0, locals := cl' } :: rest
          callerMem := cm, mem := mem'
        } ∧
        (∀ rest2, evalNonRootReturn p calleeBody bb callee caller rest2 mem cm =
          .step {
            frames := { caller with blockIdx := tgt, stmtIdx := 0, locals := cl' } :: rest2
            callerMem := cm, mem := mem'
          }) ∧
        (evalNonRootReturn p calleeBody bb callee
          { caller with retDst? := none, retTarget? := none } rest mem cm =
          .step {
            frames := ({ caller with
              blockIdx := tgt, stmtIdx := 0, locals := cl',
              retDst? := none, retTarget? := none } : FrameState) :: rest
            callerMem := cm, mem := mem'
          })) := by
  have hstep : ∀ {st : State} {rv : Val} (hret :
      evalTerminator calleeBody bb callee mem cm p.panicStrategy p.hasLocalPanicHandler =
        .done (.returned ⟨rv, cm⟩))
      (hbad : ¬(bb.cleanup || localsHaveIndirect callee.locals) = true)
      (hread : (match Trusted.MirSemantics.getElem? callee.locals 0 with
        | some (.immediate (some v)) => Except.ok v
        | some (.immediate none) | some .dead => Except.error FaultKind.undefined
        | some (.partialTuple _) | some (.movedEnumDiscr _) => Except.error FaultKind.unsupported
        | some (.indirect mp) =>
          match Trusted.MirSemantics.getElem? calleeBody.locals 0 with
          | none => Except.error FaultKind.unsupported
          | some rt =>
            match loadIndirect mem rt mp with
            | .ok (some v) => Except.ok v
            | .ok none => Except.error FaultKind.undefined
            | .error k => Except.error k
        | none => Except.error FaultKind.unsupported) = .ok rv)
      (h : (match callee.retDst? with
        | none => StepResult.fault FaultKind.unsupported
        | some dst =>
          if !dst.projection.isEmpty then StepResult.fault FaultKind.unsupported
          else match activeFrameBody p caller with
            | none => StepResult.fault FaultKind.unsupported
            | some callerBody =>
              match Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
              | none => StepResult.fault FaultKind.unsupported
              | some dstTy =>
                match writePlace caller.locals mem dst.localId dstTy rv with
                | .error k => StepResult.fault k
                | .ok (callerLocals', mem') =>
                  match callee.retTarget? with
                  | none => StepResult.fault FaultKind.undefined
                  | some tgt =>
                    StepResult.step ({
                      frames := ({ caller with
                        blockIdx := tgt, stmtIdx := 0,
                        locals := callerLocals' } : FrameState) :: rest
                      callerMem := cm, mem := mem'
                    } : State)) = (StepResult.step st : StepResult State TerminalOut)),
      ∃ (retVal : Val) (dst : Place) (tgt : BasicBlockId) (cbody : Body) (dty : MirTy)
        (cl' : List LocalSlot) (mem' : MemoryState),
        evalTerminator calleeBody bb callee mem cm p.panicStrategy p.hasLocalPanicHandler =
          .done (.returned ⟨retVal, cm⟩) ∧
        callee.retDst? = some dst ∧ dst.projection.isEmpty = true ∧
        callee.retTarget? = some tgt ∧
        activeFrameBody p caller = some cbody ∧
        Trusted.MirSemantics.getElem? cbody.locals dst.localId = some dty ∧
        writePlace caller.locals mem dst.localId dty retVal = .ok (cl', mem') ∧
        st = {
          frames := { caller with blockIdx := tgt, stmtIdx := 0, locals := cl' } :: rest
          callerMem := cm, mem := mem'
        } ∧
        (∀ rest2, evalNonRootReturn p calleeBody bb callee caller rest2 mem cm =
          .step {
            frames := { caller with blockIdx := tgt, stmtIdx := 0, locals := cl' } :: rest2
            callerMem := cm, mem := mem'
          }) ∧
        (evalNonRootReturn p calleeBody bb callee
          { caller with retDst? := none, retTarget? := none } rest mem cm =
          .step {
            frames := ({ caller with
              blockIdx := tgt, stmtIdx := 0, locals := cl',
              retDst? := none, retTarget? := none } : FrameState) :: rest
            callerMem := cm, mem := mem'
          }) := by
    intro st rv hret hbad hread h
    cases hd : callee.retDst? with
    | none => rw [hd] at h; cases h
    | some dst =>
      rw [hd] at h; dsimp only at h
      by_cases hpe : dst.projection.isEmpty = true
      · simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hcb : activeFrameBody p caller with
        | none => rw [hcb] at h; cases h
        | some cbody =>
          rw [hcb] at h; dsimp only at h
          cases hdt : Trusted.MirSemantics.getElem? cbody.locals dst.localId with
          | none => rw [hdt] at h; cases h
          | some dty =>
            rw [hdt] at h; dsimp only at h
            cases hwp : writePlace caller.locals mem dst.localId dty rv with
            | error _ => rw [hwp] at h; cases h
            | ok wr =>
              rcases wr with ⟨cl', mem'⟩
              rw [hwp] at h; dsimp only at h
              cases ht : callee.retTarget? with
              | none => rw [ht] at h; cases h
              | some tgt =>
                rw [ht] at h; cases h
                have hcb0 : activeFrameBody p { caller with retDst? := none, retTarget? := none } =
                    some cbody := hcb
                refine ⟨rv, dst, tgt, cbody, dty, cl', mem', hret, rfl, hpe, rfl, rfl, hdt, hwp,
                  rfl, ?_, ?_⟩
                · intro r2
                  dsimp only [evalNonRootReturn]; rw [ite_eq_right hbad]
                  cases hg0 : Trusted.MirSemantics.getElem? callee.locals 0 with
                  | none => rw [hg0] at hread; cases hread
                  | some sl0 =>
                    rw [hg0] at hread
                    cases sl0 with
                    | immediate o =>
                      cases o with
                      | none => cases hread
                      | some v0 =>
                        cases hread; dsimp only; rw [hd]
                        simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        rw [hcb]; dsimp only; rw [hdt]; dsimp only; rw [hwp]; dsimp only; rw [ht]
                    | dead | partialTuple _ | movedEnumDiscr _ => cases hread
                    | indirect mp =>
                      dsimp only at hread
                      cases hgl0 : Trusted.MirSemantics.getElem? calleeBody.locals 0 with
                      | none => rw [hgl0] at hread; cases hread
                      | some rt =>
                        rw [hgl0] at hread; dsimp only at hread
                        cases hld : loadIndirect mem rt mp with
                        | error _ => rw [hld] at hread; cases hread
                        | ok ov =>
                          rw [hld] at hread
                          cases ov with
                          | none => cases hread
                          | some v0 =>
                            cases hread; dsimp only; rw [hld]; dsimp only; rw [hd]
                            simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            rw [hcb]; dsimp only; rw [hdt]; dsimp only
                            rw [hwp]; dsimp only; rw [ht]
                · dsimp only [evalNonRootReturn]; rw [ite_eq_right hbad]
                  cases hg0 : Trusted.MirSemantics.getElem? callee.locals 0 with
                  | none => rw [hg0] at hread; cases hread
                  | some sl0 =>
                    rw [hg0] at hread
                    cases sl0 with
                    | immediate o =>
                      cases o with
                      | none => cases hread
                      | some v0 =>
                        cases hread; dsimp only; rw [hd]
                        simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        rw [hcb0]; dsimp only; rw [hdt]; dsimp only; rw [hwp]; dsimp only; rw [ht]
                    | dead | partialTuple _ | movedEnumDiscr _ => cases hread
                    | indirect mp =>
                      dsimp only at hread
                      cases hgl0 : Trusted.MirSemantics.getElem? calleeBody.locals 0 with
                      | none => rw [hgl0] at hread; cases hread
                      | some rt =>
                        rw [hgl0] at hread; dsimp only at hread
                        cases hld : loadIndirect mem rt mp with
                        | error _ => rw [hld] at hread; cases hread
                        | ok ov =>
                          rw [hld] at hread
                          cases ov with
                          | none => cases hread
                          | some v0 =>
                            cases hread; dsimp only; rw [hld]; dsimp only; rw [hd]
                            simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            rw [hcb0]; dsimp only; rw [hdt]; dsimp only
                            rw [hwp]; dsimp only; rw [ht]
      · simp only [hpe, Bool.not_false, ↓reduceIte] at h; cases h
  constructor
  · intro out h
    dsimp only [evalNonRootReturn] at h
    by_cases hbad : (bb.cleanup || localsHaveIndirect callee.locals) = true
    · rw [ite_eq_left hbad] at h; cases h
    · rw [ite_eq_right hbad] at h
      split at h
      · cases h
      · rename_i rv _
        cases hd : callee.retDst? with
        | none => rw [hd] at h; cases h
        | some dst =>
          rw [hd] at h; dsimp only at h
          by_cases hpe : dst.projection.isEmpty = true
          · simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hcb : activeFrameBody p caller <;> rw [hcb] at h <;> try cases h
            dsimp only at h
            cases hdt : Trusted.MirSemantics.getElem? _ dst.localId <;>
              rw [hdt] at h <;> try cases h
            dsimp only at h
            cases hwp : writePlace caller.locals mem dst.localId _ rv <;>
              rw [hwp] at h <;> try cases h
            dsimp only at h
            cases ht : callee.retTarget? <;> rw [ht] at h <;> cases h
          · simp only [hpe, Bool.not_false, ↓reduceIte] at h; cases h
  · intro st h
    dsimp only [evalNonRootReturn] at h
    by_cases hbad : (bb.cleanup || localsHaveIndirect callee.locals) = true
    · rw [ite_eq_left hbad] at h; cases h
    · rw [ite_eq_right hbad] at h
      have hnc : bb.cleanup = false := by
        cases hc : bb.cleanup
        · rfl
        · exfalso; apply hbad; simp [hc]
      cases hg0 : Trusted.MirSemantics.getElem? callee.locals 0 with
      | none => rw [hg0] at h; cases h
      | some sl0 =>
        rw [hg0] at h
        cases sl0 with
        | immediate o =>
          cases o with
          | none => cases h
          | some v0 =>
            exact hstep (by
              dsimp only [evalTerminator]; rw [hterm, hnc]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hg0]) hbad (by rw [hg0]) h
        | dead | partialTuple _ | movedEnumDiscr _ => cases h
        | indirect mp =>
          dsimp only at h
          cases hgl0 : Trusted.MirSemantics.getElem? calleeBody.locals 0 with
          | none => rw [hgl0] at h; cases h
          | some rt =>
            rw [hgl0] at h; dsimp only at h
            cases hld : loadIndirect mem rt mp with
            | error _ => rw [hld] at h; cases h
            | ok ov =>
              rw [hld] at h
              cases ov with
              | none => cases h
              | some v0 =>
                exact hstep (by
                  dsimp only [evalTerminator]; rw [hterm, hnc]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hg0]; dsimp only; rw [hgl0]; dsimp only; rw [hld])
                  hbad (by rw [hg0]; dsimp only; rw [hgl0]; dsimp only; rw [hld]) h

private theorem evalStep_clear_retMeta_root (p : Program) (f : FrameState)
    (cm : CallerMemory) (mem : MemoryState) :
    let f0 : FrameState := { f with retDst? := none, retTarget? := none }
    (∀ out, evalStep p 0 { frames := [f], callerMem := cm, mem } = .done out →
      evalStep p 0 { frames := [f0], callerMem := cm, mem } = .done out) ∧
    (∀ st, evalStep p 0 { frames := [f], callerMem := cm, mem } = .step st →
      (∃ f1, st.frames = [f1] ∧
        evalStep p 0 { frames := [f0], callerMem := cm, mem } =
          .step { st with frames := [{ f1 with retDst? := none, retTarget? := none }] }) ∨
      (∃ f2 f1, st.frames = [f2, f1] ∧
        evalStep p 0 { frames := [f0], callerMem := cm, mem } =
          .step { st with frames := [f2, { f1 with retDst? := none, retTarget? := none }] })) := by
  intro f0
  dsimp only [evalStep]
  have hact0 : activeFrameBody p f0 = activeFrameBody p f := rfl
  have hf0b : f0.blockIdx = f.blockIdx := rfl
  have hf0s : f0.stmtIdx = f.stmtIdx := rfl
  rw [hact0, hf0b, hf0s]
  cases hact : activeFrameBody p f with
  | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | some body =>
    dsimp only
    cases hbb : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some bb =>
      dsimp only
      cases hst : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
      | some stmt =>
        dsimp only
        have ⟨hnd, hsi⟩ := evalStatement_inv body f mem cm stmt
        constructor
        · intro out h
          cases hres : evalStatement body f mem cm stmt with
          | done o => exact absurd hres (hnd o)
          | fault _ => rw [hres] at h; cases h
          | step st => rw [hres] at h; cases h
        · intro st h
          cases hres : evalStatement body f mem cm stmt with
          | done o => exact absurd hres (hnd o)
          | fault _ => rw [hres] at h; cases h
          | step st0 =>
            obtain ⟨f1, hsf, _, _, _, hclear⟩ := hsi st0 hres
            rw [hres] at h; dsimp only [attachCallers] at h
            simp only [StepResult.step.injEq] at h; subst h
            left; refine ⟨f1, hsf, ?_⟩
            dsimp only [f0, attachCallers]; exact hclear
      | none =>
        dsimp only
        by_cases hlen : Nat.beq f.stmtIdx bb.statements.length = true
        · simp only [hlen, ↓reduceIte]
          cases hterm : bb.terminator with
          | return_ =>
            dsimp only [f0, evalTerminator]
            constructor
            · intro out h; rw [hterm] at h ⊢; exact h
            · intro st h
              rw [hterm] at h
              by_cases hc : bb.cleanup = true
              · rw [ite_eq_left hc] at h; cases h
              · rw [ite_eq_right hc] at h
                cases hg0 : Trusted.MirSemantics.getElem? f.locals 0 with
                | none => rw [hg0] at h; cases h
                | some sl =>
                  rw [hg0] at h; dsimp only at h
                  cases sl with
                  | immediate o => cases o <;> cases h
                  | dead | partialTuple _ | movedEnumDiscr _ => cases h
                  | indirect mp =>
                    cases hg1 : Trusted.MirSemantics.getElem? body.locals 0 with
                    | none => rw [hg1] at h; cases h
                    | some rt =>
                      rw [hg1] at h; dsimp only at h
                      split at h <;> cases h
          | call callee args dst tgt uw =>
            dsimp only [f0]
            cases Trusted.MirSemantics.getElem? p.bodies callee with
            | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
            | some cb =>
              dsimp only
              have ⟨hnd, hci⟩ := evalCallTerminator_inv body bb f [] mem cm callee none cb
                args dst tgt uw
              exact ⟨(fun out h => absurd h (hnd out)), (fun st h => by
                obtain ⟨cf, f1, m', rfl, _, _, hall⟩ := hci st h
                exact Or.inr ⟨cf, f1, rfl, (hall []).2⟩)⟩
          | sysrootCall op args dst tgt uw =>
            dsimp only [f0]
            have ⟨hnd, hci⟩ := evalCallTerminator_inv body bb f [] mem cm 0 (some op)
              (sysrootNumBody op) args dst tgt uw
            exact ⟨(fun out h => absurd h (hnd out)), (fun st h => by
              obtain ⟨cf, f1, m', rfl, _, _, hall⟩ := hci st h
              exact Or.inr ⟨cf, f1, rfl, (hall []).2⟩)⟩
          | goto _ | unreachable | switchInt _ _ | assert _ _ _ _ _
          | unwindResume | coreCall _ _ _ _ _ | callNe _ _ _ _ _ | callVia _ _ _ _ _ _
          | drop _ _ _ | unsupported =>
            dsimp only [f0]
            have ⟨hnd, hti⟩ := evalTerminator_not_return_inv body bb f mem cm p.panicStrategy
              p.hasLocalPanicHandler (by rw [hterm]; intro h; cases h)
            constructor
            · intro out h
              cases hres : evalTerminator body bb f mem cm p.panicStrategy
                  p.hasLocalPanicHandler with
              | done o => exact absurd hres (hnd o)
              | fault _ => rw [hres] at h; cases h
              | step st => rw [hres] at h; cases h
            · intro st h
              cases hres : evalTerminator body bb f mem cm p.panicStrategy
                  p.hasLocalPanicHandler with
              | done o => exact absurd hres (hnd o)
              | fault _ => rw [hres] at h; cases h
              | step st0 =>
                obtain ⟨f1, hsf, _, _, _, hclear⟩ := hti st0 hres
                rw [hres] at h; dsimp only [attachCallers] at h
                simp only [StepResult.step.injEq] at h; subst h
                left; refine ⟨f1, hsf, ?_⟩
                dsimp only [attachCallers]; exact hclear
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem evalStep_nonempty_stack_inv (p : Program) (f : FrameState)
    (rest : List FrameState) (bot : FrameState) (cm : CallerMemory) (mem : MemoryState) :
    let bot0 : FrameState := { bot with retDst? := none, retTarget? := none }
    (∀ out, evalStep p 0 { frames := f :: (rest ++ [bot]), callerMem := cm, mem } ≠ .done out) ∧
    (∀ st, evalStep p 0 { frames := f :: (rest ++ [bot]), callerMem := cm, mem } = .step st →
      (∃ (top' : List FrameState) (hne : top' ≠ []),
        st.frames = top' ++ [bot] ∧ st.callerMem = cm ∧
        evalStep p 0 { frames := f :: rest, callerMem := cm, mem } =
          .step { st with frames := top' } ∧
        (top'.getLast hne).retDst? = ((f :: rest).getLast (List.cons_ne_nil _ _)).retDst? ∧
        (top'.getLast hne).retTarget? = ((f :: rest).getLast (List.cons_ne_nil _ _)).retTarget? ∧
        evalStep p 0 { frames := f :: (rest ++ [bot0]), callerMem := cm, mem } =
          .step { st with frames := top' ++ [bot0] }) ∨
      (rest = [] ∧ ∃ (retVal : Val) (dst : Place) (tgt : BasicBlockId) (cbody : Body)
        (dty : MirTy) (cl' : List LocalSlot) (mem' : MemoryState),
        evalStep p 0 { frames := [f], callerMem := cm, mem } = .done (.returned ⟨retVal, cm⟩) ∧
        f.retDst? = some dst ∧ dst.projection.isEmpty = true ∧ f.retTarget? = some tgt ∧
        activeFrameBody p bot = some cbody ∧
        Trusted.MirSemantics.getElem? cbody.locals dst.localId = some dty ∧
        writePlace bot.locals mem dst.localId dty retVal = .ok (cl', mem') ∧
        st = {
          frames := [{ bot with blockIdx := tgt, stmtIdx := 0, locals := cl' }]
          callerMem := cm, mem := mem'
        } ∧
        evalStep p 0 { frames := [f, bot0], callerMem := cm, mem } =
          .step {
            frames := [{ bot0 with blockIdx := tgt, stmtIdx := 0, locals := cl' }]
            callerMem := cm, mem := mem'
          })) := by
  dsimp only [evalStep]
  cases hact : activeFrameBody p f with
  | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | some body =>
    dsimp only
    cases hbb : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some bb =>
      dsimp only
      cases hst : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
      | some stmt =>
        dsimp only
        have ⟨hnd, hsi⟩ := evalStatement_inv body f mem cm stmt
        constructor
        · intro out h
          cases hres : evalStatement body f mem cm stmt with
          | done o => exact absurd hres (hnd o)
          | fault k => rw [hres, attachCallers_fault] at h; cases h
          | step st =>
            obtain ⟨f1, hsf, _, _, _, _⟩ := hsi st hres
            rw [hres, attachCallers_step_eq _ hsf] at h; cases h
        · intro st h
          cases hres : evalStatement body f mem cm stmt with
          | done o => exact absurd hres (hnd o)
          | fault k => rw [hres, attachCallers_fault] at h; cases h
          | step st0 =>
            obtain ⟨f1, hsf, hcm, hmd, hmt, _⟩ := hsi st0 hres
            rw [hres, attachCallers_step_eq _ hsf] at h
            cases h
            left
            refine ⟨f1 :: rest, List.cons_ne_nil _ _, rfl, hcm, ?_, ?_, ?_, ?_⟩
            · exact attachCallers_step_eq rest hsf
            · cases rest with | nil => exact hmd | cons _ _ => rfl
            · cases rest with | nil => exact hmt | cons _ _ => rfl
            · rw [attachCallers_step_eq _ hsf]; rfl
      | none =>
        dsimp only
        by_cases hlen : Nat.beq f.stmtIdx bb.statements.length = true
        · simp only [hlen, ↓reduceIte]
          cases hterm : bb.terminator with
          | call callee args dst tgt uw =>
            dsimp only
            cases hcb : Trusted.MirSemantics.getElem? p.bodies callee with
            | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
            | some cb =>
              dsimp only
              have ⟨hnd, hci⟩ := evalCallTerminator_inv body bb f (rest ++ [bot]) mem cm
                callee none cb args dst tgt uw
              exact ⟨hnd, (fun st h => by
                obtain ⟨cf, f1, m', rfl, hmd, hmt, hall⟩ := hci st h
                left
                refine ⟨cf :: f1 :: rest, List.cons_ne_nil _ _, rfl, rfl, ?_, ?_, ?_,
                  (hall (rest ++ [_])).1⟩
                · exact (hall rest).1
                · cases rest with | nil => exact hmd | cons _ _ => rfl
                · cases rest with | nil => exact hmt | cons _ _ => rfl)⟩
          | sysrootCall op args dst tgt uw =>
            dsimp only
            have ⟨hnd, hci⟩ := evalCallTerminator_inv body bb f (rest ++ [bot]) mem cm
              0 (some op) (sysrootNumBody op) args dst tgt uw
            exact ⟨hnd, (fun st h => by
              obtain ⟨cf, f1, m', rfl, hmd, hmt, hall⟩ := hci st h
              left
              refine ⟨cf :: f1 :: rest, List.cons_ne_nil _ _, rfl, rfl, ?_, ?_, ?_,
                (hall (rest ++ [_])).1⟩
              · exact (hall rest).1
              · cases rest with | nil => exact hmd | cons _ _ => rfl
              · cases rest with | nil => exact hmt | cons _ _ => rfl)⟩
          | return_ =>
            dsimp only
            cases rest with
            | nil =>
              dsimp only [List.nil_append]
              have ⟨hnd, hnr⟩ := evalNonRootReturn_inv p body bb hterm f bot [] mem cm
              refine ⟨hnd, fun st h => ?_⟩
              obtain ⟨rv, dst, tgt, cbody, dty, cl', mem', hret, hdst, hpe, htgt, hcb, hdt, hwp,
                rfl, _, hcl⟩ := hnr st h
              right
              exact ⟨rfl, rv, dst, tgt, cbody, dty, cl', mem', hret, hdst, hpe, htgt, hcb, hdt,
                hwp, rfl, hcl⟩
            | cons f2 r2 =>
              dsimp only [List.cons_append]
              have ⟨hnd, hnr⟩ := evalNonRootReturn_inv p body bb hterm f f2 (r2 ++ [bot]) mem cm
              exact ⟨hnd, (fun st h => by
                obtain ⟨_, _, tgt, _, _, cl', mem', _, _, _, _, _, _, _, rfl, hall, _⟩ := hnr st h
                left
                refine ⟨{ f2 with blockIdx := tgt, stmtIdx := 0, locals := cl' } :: r2,
                  List.cons_ne_nil _ _, rfl, rfl, hall r2, ?_, ?_, hall (r2 ++ [_])⟩
                · cases r2 with | nil => rfl | cons _ _ => rfl
                · cases r2 with | nil => rfl | cons _ _ => rfl)⟩
          | goto _ | unreachable | switchInt _ _ | assert _ _ _ _ _
          | unwindResume | coreCall _ _ _ _ _ | callNe _ _ _ _ _ | callVia _ _ _ _ _ _
          | drop _ _ _ | unsupported =>
            dsimp only
            have ⟨hnd, hti⟩ := evalTerminator_not_return_inv body bb f mem cm p.panicStrategy
              p.hasLocalPanicHandler (by rw [hterm]; intro h; cases h)
            constructor
            · intro out h
              cases hres : evalTerminator body bb f mem cm p.panicStrategy
                  p.hasLocalPanicHandler with
              | done o => exact absurd hres (hnd o)
              | fault k => rw [hres, attachCallers_fault] at h; cases h
              | step st =>
                obtain ⟨f1, hsf, _, _, _, _⟩ := hti st hres
                rw [hres, attachCallers_step_eq _ hsf] at h; cases h
            · intro st h
              cases hres : evalTerminator body bb f mem cm p.panicStrategy
                  p.hasLocalPanicHandler with
              | done o => exact absurd hres (hnd o)
              | fault k => rw [hres, attachCallers_fault] at h; cases h
              | step st0 =>
                obtain ⟨f1, hsf, hcm, hmd, hmt, _⟩ := hti st0 hres
                rw [hres, attachCallers_step_eq _ hsf] at h
                cases h
                left
                refine ⟨f1 :: rest, List.cons_ne_nil _ _, rfl, hcm, attachCallers_step_eq rest hsf,
                  ?_, ?_, ?_⟩
                · cases rest with | nil => exact hmd | cons _ _ => rfl
                · cases rest with | nil => exact hmt | cons _ _ => rfl
                · rw [attachCallers_step_eq _ hsf]; rfl
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

public theorem runDetSteps_clear_bottom_retMeta (p : Program) :
    ∀ (N : Nat) (top : List FrameState) (bot : FrameState) (cm : CallerMemory)
      (mem : MemoryState) (out : TerminalOut),
      runDetSteps p { frames := top ++ [bot], callerMem := cm, mem } N = .done out →
      runDetSteps p {
        frames := top ++ [{ bot with retDst? := none, retTarget? := none }]
        callerMem := cm, mem
      } N = .done out := by
  intro N
  induction N with
  | zero =>
    intro top bot cm mem out h
    cases top with
    | nil => exact (evalStep_clear_retMeta_root p bot cm mem).1 out h
    | cons f rest => exact absurd h ((evalStep_nonempty_stack_inv p f rest bot cm mem).1 out)
  | succ n ih =>
    intro top bot cm mem out h
    dsimp only [runDetSteps] at h ⊢
    cases top with
    | nil =>
      dsimp only [List.nil_append] at h ⊢
      have ⟨hd, hs⟩ := evalStep_clear_retMeta_root p bot cm mem
      cases hst : evalStep p 0 { frames := [bot], callerMem := cm, mem } with
      | done o => rw [hst] at h; cases h; rw [hd out hst]
      | fault _ => rw [hst] at h; cases h
      | step st =>
        rw [hst] at h
        rcases hs st hst with ⟨f1, hsf, hcl⟩ | ⟨f2, f1, hsf, hcl⟩
        · rw [hcl]
          exact ih [] f1 st.callerMem st.mem out (by cases st; simp at hsf; subst hsf; exact h)
        · rw [hcl]
          exact ih [f2] f1 st.callerMem st.mem out (by cases st; simp at hsf; subst hsf; exact h)
    | cons f rest =>
      dsimp only [List.cons_append] at h ⊢
      have ⟨hd, hs⟩ := evalStep_nonempty_stack_inv p f rest bot cm mem
      cases hst : evalStep p 0 { frames := f :: (rest ++ [bot]), callerMem := cm, mem } with
      | done o => exact absurd hst (hd o)
      | fault _ => rw [hst] at h; cases h
      | step st =>
        rw [hst] at h
        rcases hs st hst with
          ⟨top', _, hsf, hcm, _, _, _, hcl⟩ |
          ⟨rfl, _, _, tgt, _, _, cl', mem', _, _, _, _, _, _, _, rfl, hcl⟩
        · rw [hcl]
          exact ih top' bot st.callerMem st.mem out (by cases st; simp at hsf; subst hsf; exact h)
        · dsimp only [List.nil_append] at hcl ⊢
          rw [hcl]
          exact ih [] { bot with blockIdx := tgt, stmtIdx := 0, locals := cl' } cm mem' out h

public theorem runDetSteps_pop_frame (p : Program) :
    ∀ (N : Nat) (sub : List FrameState) (hsub : sub ≠ []) (caller : FrameState)
      (cm : CallerMemory) (mem : MemoryState) (out : TerminalOut),
      runDetSteps p { frames := sub ++ [caller], callerMem := cm, mem } N = .done out →
      ∃ (k : Nat) (retVal : Val) (fRet : FrameState) (memRet mem' : MemoryState)
        (callerLocals' : List LocalSlot) (dst : Place) (tgt : BasicBlockId) (callerBody : Body)
        (dstTy : MirTy),
        k < N ∧
        runDetSteps p { frames := sub, callerMem := cm, mem } k =
          .done (.returned ⟨retVal, cm⟩) ∧
        fRet.retDst? = some dst ∧ dst.projection.isEmpty = true ∧
        fRet.retTarget? = some tgt ∧
        activeFrameBody p caller = some callerBody ∧
        Trusted.MirSemantics.getElem? callerBody.locals dst.localId = some dstTy ∧
        writePlace caller.locals memRet dst.localId dstTy retVal = .ok (callerLocals', mem') ∧
        fRet.retDst? = (sub.getLast hsub).retDst? ∧
        fRet.retTarget? = (sub.getLast hsub).retTarget? ∧
        runDetSteps p {
          frames := [{ caller with blockIdx := tgt, stmtIdx := 0, locals := callerLocals' }]
          callerMem := cm, mem := mem'
        } (N - k - 1) = .done out := by
  intro N
  induction N with
  | zero =>
    intro sub hsub caller cm mem out h
    cases sub with
    | nil => exact absurd rfl hsub
    | cons f rest => exact absurd h ((evalStep_nonempty_stack_inv p f rest caller cm mem).1 out)
  | succ n ih =>
    intro sub hsub caller cm mem out h
    cases sub with
    | nil => exact absurd rfl hsub
    | cons f rest =>
      dsimp only [List.cons_append, runDetSteps] at h
      have ⟨hd, hs⟩ := evalStep_nonempty_stack_inv p f rest caller cm mem
      cases hst : evalStep p 0 { frames := f :: (rest ++ [caller]), callerMem := cm, mem } with
      | done o => exact absurd hst (hd o)
      | fault _ => rw [hst] at h; cases h
      | step st =>
        rw [hst] at h
        rcases hs st hst with
          ⟨top', hne, hsf, hcm, hsubStep, hmd, hmt, _⟩ |
          ⟨rfl, rv, dst, tgt, cbody, dty, cl', mem', hsubDone, hdst, hpe, htgt, hcb, hdt, hwp,
            rfl, _⟩
        · obtain ⟨k, rv, fRet, mRet, m', cl', dst, tgt, cbody, dty, hlt, hsubD,
            hdst, hpe, htgt, hcb, hdt, hwp, hld, hlt', hrem⟩ :=
            ih top' hne caller cm st.mem out (by rw [← hcm, ← hsf]; exact h)
          refine ⟨k + 1, rv, fRet, mRet, m', cl', dst, tgt, cbody, dty, by omega, ?_,
            hdst, hpe, htgt, hcb, hdt, hwp, hld.trans hmd, hlt'.trans hmt, ?_⟩
          · dsimp only [runDetSteps]; rw [hsubStep, hcm]; exact hsubD
          · have hsubN : n + 1 - (k + 1) - 1 = n - k - 1 := by omega
            rw [hsubN]; exact hrem
        · refine ⟨0, rv, f, mem, mem', cl', dst, tgt, cbody, dty, by omega, hsubDone,
            hdst, hpe, htgt, hcb, hdt, hwp, rfl, rfl, ?_⟩
          have hsubN : n + 1 - 0 - 1 = n := by omega
          rw [hsubN]; exact h

private theorem evalStep_preserves_callerMem (p : Program) (s : State) :
    (∀ st, evalStep p 0 s = .step st → st.callerMem = s.callerMem) ∧
    (∀ ro, evalStep p 0 s = .done (.returned ro) → ro.callerMem = s.callerMem) := by
  cases s with
  | mk frames cm mem =>
    cases frames with
    | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | cons f callers =>
      dsimp only [evalStep]
      cases activeFrameBody p f with
      | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      | some body =>
        dsimp only
        cases Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx with
        | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        | some bb =>
          dsimp only
          cases Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
          | some stmt =>
            dsimp only
            have ⟨hnd, hsi⟩ := evalStatement_inv body f mem cm stmt
            cases hres : evalStatement body f mem cm stmt with
            | done o => exact absurd hres (hnd o)
            | fault k =>
              rw [attachCallers_fault]
              exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
            | step st =>
              obtain ⟨f1, hsf, hcm, _, _, _⟩ := hsi st hres
              rw [attachCallers_step_eq _ hsf]
              exact ⟨(fun _ h => by cases h; exact hcm), (fun _ h => by cases h)⟩
          | none =>
            dsimp only
            by_cases hlen : Nat.beq f.stmtIdx bb.statements.length = true
            · rw [ite_eq_left hlen]
              cases hterm : bb.terminator with
              | call callee args dst tgt uw =>
                dsimp only
                cases Trusted.MirSemantics.getElem? p.bodies callee with
                | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                | some cb =>
                  dsimp only
                  have ⟨hnd, hci⟩ := evalCallTerminator_inv body bb f callers mem cm
                    callee none cb args dst tgt uw
                  exact ⟨(fun st h => by obtain ⟨_, _, _, rfl, _⟩ := hci st h; rfl),
                    (fun ro h => absurd h (hnd _))⟩
              | sysrootCall op args dst tgt uw =>
                dsimp only
                have ⟨hnd, hci⟩ := evalCallTerminator_inv body bb f callers mem cm
                  0 (some op) (sysrootNumBody op) args dst tgt uw
                exact ⟨(fun st h => by obtain ⟨_, _, _, rfl, _⟩ := hci st h; rfl),
                  (fun ro h => absurd h (hnd _))⟩
              | return_ =>
                dsimp only
                cases callers with
                | nil =>
                  dsimp only [evalTerminator]; rw [hterm]
                  by_cases hc : bb.cleanup = true
                  · rw [ite_eq_left hc]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                  · rw [ite_eq_right hc]
                    cases Trusted.MirSemantics.getElem? f.locals 0 with
                    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                    | some sl =>
                      dsimp only
                      cases sl with
                      | immediate o =>
                        cases o with
                        | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                        | some _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; rfl)⟩
                      | dead | partialTuple _ | movedEnumDiscr _ =>
                        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                      | indirect mp =>
                        cases Trusted.MirSemantics.getElem? body.locals 0 with
                        | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                        | some rt =>
                          dsimp only
                          cases loadIndirect mem rt mp with
                          | error _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                          | ok o =>
                            cases o with
                            | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                            | some _ =>
                              exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; rfl)⟩
                | cons c cs =>
                  dsimp only
                  have ⟨hnd, hnr⟩ := evalNonRootReturn_inv p body bb hterm f c cs mem cm
                  exact ⟨(fun st h => by
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _, _⟩ := hnr st h; rfl),
                    (fun ro h => absurd h (hnd _))⟩
              | goto _ | unreachable | switchInt _ _ | assert _ _ _ _ _
              | unwindResume | coreCall _ _ _ _ _ | callNe _ _ _ _ _ | callVia _ _ _ _ _ _
              | drop _ _ _ | unsupported =>
                dsimp only
                have ⟨hnd, hti⟩ := evalTerminator_not_return_inv body bb f mem cm p.panicStrategy
                  p.hasLocalPanicHandler (by rw [hterm]; intro h; cases h)
                cases hres : evalTerminator body bb f mem cm p.panicStrategy
                  p.hasLocalPanicHandler with
                | done o => exact absurd hres (hnd o)
                | fault k =>
                  rw [attachCallers_fault]
                  exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                | step st =>
                  obtain ⟨f1, hsf, hcm, _, _, _⟩ := hti st hres
                  rw [attachCallers_step_eq _ hsf]
                  exact ⟨(fun _ h => by cases h; exact hcm), (fun _ h => by cases h)⟩
            · rw [ite_eq_right hlen]
              exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

public theorem runDetSteps_preserves_callerMem (p : Program) :
    ∀ (N : Nat) (s : State) (ro : Out),
      runDetSteps p s N = .done (.returned ro) → ro.callerMem = s.callerMem
  | 0, s, ro, h => (evalStep_preserves_callerMem p s).2 ro h
  | n + 1, s, ro, h => by
    dsimp only [runDetSteps] at h
    cases hst : evalStep p 0 s with
    | done o => rw [hst] at h; cases h; exact (evalStep_preserves_callerMem p s).2 ro hst
    | fault _ => rw [hst] at h; cases h
    | step st =>
      rw [hst] at h
      exact (runDetSteps_preserves_callerMem p n st ro h).trans
        ((evalStep_preserves_callerMem p s).1 st hst)

#assert_std3 runDetSteps_clear_bottom_retMeta
#assert_std3 runDetSteps_pop_frame
#assert_std3 runDetSteps_preserves_callerMem

end AnnealQbe
