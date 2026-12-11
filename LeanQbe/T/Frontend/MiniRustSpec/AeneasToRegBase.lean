/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.ScalarLangKit

/-!
# `AeneasMachineCallWp → RegFuncWp` Base Simulation (`MiniRustSpec.AeneasToRegBase`)

Split-step `PendingWp`, `FrameMemSim`, and `createFrame` adequacy primitives for
`MiniRustSpec.AeneasToReg` (`<= std3`, complete total-correctness proof).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

@[expose] public section

/-! ## 1. Split-Step `PendingWp`, `NdStepsTo` & Simulation Definitions -/

/-- Forward deterministic/demonic-choice path relation for `NdResultM BasicProv`. -/
def NdStepsTo {α : Type} (m : NdResultM BasicProv α) (a : α) : Prop :=
  ∀ (Q : α → Prop) (A : Prop), NdResultMWp Q A m → Q a

/-- Single-enabled-thread invariant on `SchedulerPool (BasicMem X86_64)`. -/
def PoolSingle (pool : SchedulerPool (BasicMem X86_64)) : Prop :=
  ∃ th p, pool.threads = [th] ∧ th.state = .Enabled ∧
    pool.pending = [p] ∧ pool.active_thread = 0

/-- Structural WP over a finite `PendingStep (BasicMem X86_64)` tree stripping `.yield` pauses. -/
def PendingWp
    (P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop)
    (Amr : Prop) :
    PendingStep (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop
  | .ret (.ok th), shared, pool => P th shared pool
  | .ret (.error .Abort), _, _ => Amr
  | .ret (.error _), _, _ => False
  | .vis (.inl (.inl (.panic _))) _, _, _ => False
  | .vis (.inl (.inl (.write _ _))) _, _, _ => False
  | .vis (.inl (.inl (.pick _ _ _))) k, shared, pool =>
      ∀ x, PendingWp P Amr (k x) shared pool
  | .vis (.inl (.inl (.predict _ _))) k, shared, pool =>
      ∃ x, PendingWp P Amr (k x) shared pool
  | .vis (.inl (.inr .yield)) k, shared, pool =>
      PoolSingle pool →
      PendingWp P Amr (k ()) shared { pool with pending := [some (k ())] }
  | .vis (.inl (.inr (.base cq))) k, shared, pool =>
      SpecTreeWp
        (fun
          | .ok (resp, pool') => PendingWp P Amr (k resp) shared pool'
          | .error .Abort => Amr
          | .error _ => False)
        (pool.handleConcReq cq).run
  | .vis (.inr q) k, shared, pool =>
      SpecTreeWp
        (fun
          | .ok (resp, shared') => PendingWp P Amr (k resp) shared' pool
          | .error .Abort => Amr
          | .error _ => False)
        (shared.handleRaceMemCastReq q).run

/-- Shorthand for `PendingWp` over `expandNonAtomic t.run`. -/
def RunLangWp
    (P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop)
    (Amr : Prop)
    (t : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))
    (shared : SharedMem (BasicMem X86_64))
    (pool : SchedulerPool (BasicMem X86_64)) : Prop :=
  PendingWp P Amr (expandNonAtomic t.run) shared pool

/-- Lift a boundary invariant on `Machine` across mid-instruction `.yield` states. -/
def FullInv (BoundaryInv : Machine (BasicMem X86_64) → Prop) (Amr : Prop)
    (m : Machine (BasicMem X86_64)) : Prop :=
  match m.threads, m.pending with
  | [_], [none] => BoundaryInv m
  | [th], [some tr] =>
      th.state = .Enabled →
      PendingWp
        (fun th1 shared1 pool1 =>
          PoolSingle pool1 →
          BoundaryInv (commitStepOutcome m.toGlobalEnv (.inl th1) shared1 pool1))
        Amr
        tr
        ⟨m.mem, m.intptrcast⟩
        { threads := [th], pending := [some tr], active_thread := 0, locks := m.locks }
  | _, _ => True

/-- Dummy caller function with empty block map so stepping after callee return is impossible. -/
def callerDummyFn (cc : CallingConvention) : Function :=
  { locals := SpecMap.empty
    args := []
    ret := ⟨⟨0⟩⟩
    calling_convention := cc
    blocks := SpecMap.empty
    start := ⟨⟨0⟩⟩
    implicit_writes := false }

/-- Dummy caller stack frame sitting below the callee frame. -/
def callerDummyFrame (cc : CallingConvention) : StackFrame (BasicMem X86_64) :=
  { func := callerDummyFn cc
    locals := SpecMap.empty
    stack_pop_action := .BottomOfStack
    next_block := ⟨⟨0⟩⟩
    next_stmt := 0
    extra := () }

/-- Caller return-slot allocation at fixed address `16` (`AllocId` `0`). -/
def callerRetAlloc (retSz : Size) (retAl : Align) : Allocation Unit Unit :=
  { data := List.replicate retSz.raw .Uninit
    addr := 16
    align := retAl
    kind := .Stack
    live := true
    extra := () }

/-- Initial single-threaded caller `Machine` for `AeneasMachineCallWp` instantiation. -/
def mkCallerMachine (cc : CallingConvention) (retSz : Size) (retAl : Align) :
    Machine (BasicMem X86_64) :=
  { prog :=
      { functions := SpecMap.empty
        start := ⟨⟨0⟩⟩
        globals := SpecMap.empty
        traits := SpecMap.empty
        vtables := SpecMap.empty }
    mem :=
      { memory := ⟨[callerRetAlloc retSz retAl]⟩
        active_accesses := []
        next_access_id := 0 }
    intptrcast := IntPtrCast.new
    threads := [{ stack := [callerDummyFrame cc], state := .Enabled, unwind_payloads := [] }]
    pending := [none]
    active_thread := 0
    locks := []
    global_ptrs := SpecMap.empty
    fn_ptrs := SpecMap.empty
    vtable_ptrs := SpecMap.empty
    stdout := .Stdout
    stderr := .Stderr }

/-- Memory and local-map correspondence between `StackFrame.locals`, `RegFrameState.locals`,
and `BasicMem X86_64`. -/
def FrameMemSim (pf : ParsedFn) (retSz : Size) (retAl : Align)
    (cLocs : SpecMap LocalName (ThinPointer BasicProv))
    (rLocs : SpecMap LocalName (Option (Value BasicProv)))
    (mm : BasicMem X86_64) : Prop :=
  LocalKeysSorted cLocs ∧
  LocalKeysSorted rLocs ∧
  ∃ (h0 : 0 < mm.allocations.length),
    (mm.allocations[0]'h0).addr = 16 ∧
    (mm.allocations[0]'h0).live = true ∧
    (mm.allocations[0]'h0).data.length = retSz.raw ∧
    (mm.allocations[0]'h0).align = retAl ∧
    (∀ k (hk : k < mm.allocations.length),
      1 ≤ k → (mm.allocations[k]'hk).live = true →
      ∃ nm idx s,
        findLocalIdx pf.localEntries nm = some (idx, s) ∧
        cLocs.get nm = some ⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩ ∧
        (mm.allocations[k]'hk).addr = slotAddr 32 idx ∧
        (mm.allocations[k]'hk).data.length ≤ 8) ∧
    (∀ nm,
      match rLocs.get nm with
      | none => cLocs.get nm = none
      | some optV =>
          ∃ ty idx s sz al k, ∃ (hk : k < mm.allocations.length),
            pf.fn.locals.get nm = some ty ∧
            findLocalIdx pf.localEntries nm = some (idx, s) ∧
            ty.layout? X86_64 = some (.Sized sz al) ∧
            1 ≤ k ∧
            cLocs.get nm = some ⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩ ∧
            (mm.allocations[k]'hk).addr = slotAddr 32 idx ∧
            (mm.allocations[k]'hk).live = true ∧
            (mm.allocations[k]'hk).kind = .Stack ∧
            (mm.allocations[k]'hk).align = al ∧
            (mm.allocations[k]'hk).data.length = sz.raw ∧
            (Ty.decode X86_64 (Prov := BasicProv) ty (mm.allocations[k]'hk).data).run =
              .ret optV ∧
            (∀ v, optV = some v → ScalarValOk ty v))

/-- Boundary simulation between active callee `Machine` state and `RegFrameState`. -/
def ActiveBoundarySim (pf : ParsedFn) (retSz : Size) (retAl : Align)
    (m : Machine (BasicMem X86_64)) (stR : RegFrameState) : Prop :=
  ∃ calleeFr : StackFrame (BasicMem X86_64),
    m.threads = [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
                   state := .Enabled, unwind_payloads := [] }] ∧
    m.pending = [none] ∧
    m.mem.active_accesses = [] ∧
    calleeFr.func = pf.fn ∧
    calleeFr.stack_pop_action =
      .BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩ ∧
    calleeFr.next_block = stR.bb ∧
    calleeFr.next_stmt = Int.ofNat stR.stmtIdx ∧
    calleeFr.extra = () ∧
    FrameMemSim pf retSz retAl calleeFr.locals stR.locals m.mem.memory

/-- Boundary simulation after `Terminator.Return` pops the callee frame and writes `v`. -/
def ReturnedBoundarySim (cc : CallingConvention) (retTy : Ty) (retSz : Size)
    (m : Machine (BasicMem X86_64)) (v : Value BasicProv) : Prop :=
  m.threads = [{ stack := [(callerDummyFrame cc).jumpToBlock ⟨⟨0⟩⟩],
                 state := .Enabled, unwind_payloads := [] }] ∧
  m.pending = [none] ∧
  m.mem.active_accesses = [] ∧
  ScalarValOk retTy v ∧
  (0 < retSz.raw →
    ∃ (h0 : 0 < m.mem.memory.allocations.length),
      (Ty.decode X86_64 (Prov := BasicProv) retTy
        (m.mem.memory.allocations[0]'h0).data).run = .ret (some v))

/-- Combined instruction-boundary invariant for Knaster-Tarski induction on `AeneasMachineReach`. -/
def CalleeBoundaryInv (pf : ParsedFn) (retTy : Ty) (retSz : Size) (retAl : Align)
    (Qmr : Value BasicProv → Prop) (Amr : Prop) (m : Machine (BasicMem X86_64)) : Prop :=
  (∀ stR, ActiveBoundarySim pf retSz retAl m stR →
    RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr) stR) ∧
  (∀ v, ReturnedBoundarySim pf.fn.calling_convention retTy retSz m v → Qmr v)

end

public section

/-! ## 2. `NdStepsTo` & `PendingWp` Core Combinators -/

private theorem ndStepsTo_ret {α : Type} {m : NdResultM BasicProv α} {a : α}
    (h : m.run = .ret (.ok a)) : NdStepsTo m a := by
  intro Q A hwp
  unfold NdResultMWp at hwp
  rw [h] at hwp
  exact hwp

private theorem ndStepsTo_pure {α : Type} (a : α) : NdStepsTo (pure a) a :=
  ndStepsTo_ret rfl

private theorem ndStepsTo_bind {α β : Type} {m : NdResultM BasicProv α}
    {f : α → NdResultM BasicProv β} {a : α} {b : β}
    (hm : NdStepsTo m a) (hf : NdStepsTo (f a) b) : NdStepsTo (m >>= f) b := by
  intro Q A hwp
  unfold NdResultMWp at hwp
  change SpecTreeWp _ (m.run >>= ExceptT.bindCont f) at hwp
  rw [SpecTreeWp.bind] at hwp
  have hm' : NdResultMWp (fun x => NdResultMWp Q A (f x)) A m := by
    refine SpecTreeWp.mono ?_ hwp
    intro r hr
    cases r with
    | ok x => exact hr
    | error e => cases e <;> exact hr
  exact hf Q A (hm _ A hm')

private theorem ndStepsTo_of_run_eq {α : Type} {m₁ m₂ : NdResultM BasicProv α} {a : α}
    (h : m₁.run = m₂.run) (h2 : NdStepsTo m₂ a) : NdStepsTo m₁ a := by
  intro Q A hwp
  unfold NdResultMWp at hwp
  rw [h] at hwp
  exact h2 Q A hwp

private theorem ndStepsTo_pickInt {distr : IntDistribution} {pred : Int → Bool} {addr : Int}
    (hpred : pred addr = true) :
    NdStepsTo (liftM (pickInt (Prov := BasicProv) distr pred)) addr := by
  intro Q A hwp
  unfold NdResultMWp at hwp
  exact hwp ⟨addr, hpred⟩

/-- Backwards soundness of `PendingWp` from one `stepUntilYield` pass into `FullInv`. -/
theorem pendingWp_of_stepUntilYield
    {BoundaryInv : Machine (BasicMem X86_64) → Prop} {Amr : Prop}
    (env : GlobalEnv (BasicMem X86_64))
    (tr : PendingStep (BasicMem X86_64))
    (shared : SharedMem (BasicMem X86_64))
    (pool : SchedulerPool (BasicMem X86_64))
    (hstep : SpecTreeWp
      (fun
        | .ok (outcome, shared1, pool1) =>
            FullInv BoundaryInv Amr (commitStepOutcome env outcome shared1 pool1)
        | .error .Abort => Amr
        | .error _ => False)
      (stepUntilYield tr shared pool)) :
    PendingWp
      (fun th1 shared1 pool1 =>
        PoolSingle pool1 →
        BoundaryInv (commitStepOutcome env (.inl th1) shared1 pool1))
      Amr tr shared pool := by
  induction tr generalizing shared pool with
  | ret r =>
      cases r with
      | ok th1 =>
          rintro ⟨th0, p0, hth, _, hpend, hact⟩
          dsimp only [stepUntilYield, SpecTreeWp] at hstep
          unfold FullInv commitStepOutcome at hstep
          unfold commitStepOutcome
          simp only [hth, hpend, hact] at hstep ⊢
          exact hstep
      | error info =>
          cases info <;> exact hstep
  | vis q k ih =>
      rcases q with ⟨q1 | q2⟩ | q3
      · cases q1 with
        | panic _ => exact hstep
        | write _ _ => exact hstep
        | pick _ _ _ => exact fun x => ih x shared pool (hstep x)
        | predict _ _ =>
            rcases hstep with ⟨x, hx⟩
            exact ⟨x, ih x shared pool hx⟩
      · cases q2 with
        | yield =>
            rintro ⟨th0, p0, hth, hthEn, hpend, hact⟩
            dsimp only [stepUntilYield, SpecTreeWp] at hstep
            unfold FullInv commitStepOutcome at hstep
            rcases shared with ⟨smem, scast⟩
            rcases pool with ⟨pthreads, ppending, pactive, plocks⟩
            dsimp only at hth hpend hact
            subst hth hpend hact
            exact hstep hthEn
        | base cq =>
            unfold stepUntilYield at hstep
            unfold PendingWp
            rw [SpecTreeWp.bind] at hstep
            refine SpecTreeWp.mono ?_ hstep
            intro r hr
            cases r with
            | ok pair => exact ih pair.1 shared pair.2 hr
            | error info => cases info <;> exact hr
      · unfold stepUntilYield at hstep
        unfold PendingWp
        rw [SpecTreeWp.bind] at hstep
        refine SpecTreeWp.mono ?_ hstep
        intro r hr
        cases r with
        | ok pair => exact ih pair.1 pair.2 pool hr
        | error info => cases info <;> exact hr

/-- Unpack `MachineStepWp` on a single enabled thread at `tid = 0`. -/
theorem machineStepWp_singleThread
    {Next : Machine (BasicMem X86_64) → Prop} {Amr : Prop}
    {m : Machine (BasicMem X86_64)} {th : Thread (BasicMem X86_64)}
    {pendOpt : Option (PendingStep (BasicMem X86_64))}
    (hth : m.threads = [th]) (hthEn : th.state = .Enabled) (hpend : m.pending = [pendOpt])
    (hstep : MachineStepWp Next (fun _ => Amr) m) :
    let tr0 : PendingStep (BasicMem X86_64) :=
      match pendOpt with
      | some k => k
      | none => expandNonAtomic (th.stepLang m.toGlobalEnv).run
    let shared0 : SharedMem (BasicMem X86_64) := ⟨m.mem, m.intptrcast⟩
    let pool0 : SchedulerPool (BasicMem X86_64) :=
      { threads := [th], pending := [pendOpt], active_thread := 0, locks := m.locks }
    SpecTreeWp
      (fun
        | .ok (outcome, shared1, pool1) =>
            Next (commitStepOutcome m.toGlobalEnv outcome shared1 pool1)
        | .error .Abort => Amr
        | .error _ => False)
      (stepUntilYield tr0 shared0 pool0) := by
  intro tr0 shared0 pool0
  obtain ⟨pred, hpred, hrun⟩ := machine_step_singleThread_run m th hth hthEn
  unfold MachineStepWp at hstep
  rw [hrun] at hstep
  have hpred0 : pred 0 = true := by
    rw [hpred 0, hth]
    have hg : SpecList.get? [th] 0 = some th := rfl
    rw [hg]; dsimp only; rw [hthEn]; rfl
  have hpick := hstep ⟨0, hpred0⟩
  have hidxP : SpecList.indexAtM m.pending 0 = .ret pendOpt := by rw [hpend]; rfl
  dsimp only at hpick
  rw [liftPanic_nd_bind_ret _ hidxP] at hpick
  have hpoolEq : ({ m with active_thread := 0 } : Machine (BasicMem X86_64)).toSchedulerPool =
      pool0 := by
    unfold Machine.toSchedulerPool; simp only [hth, hpend]; rfl
  have hstepTr :
      SpecTreeWp
        (fun | .ok m' => Next m' | .error .Abort => Amr | .error _ => False)
        (ExceptT.mk (stepUntilYield tr0 shared0 pool0) >>= fun (outcome, shared1, pool1) =>
          pure (commitStepOutcome m.toGlobalEnv outcome shared1 pool1)).run := by
    cases pendOpt with
    | some k =>
        dsimp only [tr0] at hpick ⊢
        rw [exceptT_pure_bind, hpoolEq] at hpick
        exact hpick
    | none =>
        have hidxT : SpecList.indexAtM m.threads 0 = .ret th := by rw [hth]; rfl
        dsimp only [tr0] at hpick ⊢
        rw [liftPanic_nd_bind_ret _ hidxT, exceptT_pure_bind, hpoolEq] at hpick
        exact hpick
  change SpecTreeWp _ (stepUntilYield tr0 shared0 pool0 >>= _) at hstepTr
  rw [SpecTreeWp.bind] at hstepTr
  refine SpecTreeWp.mono ?_ hstepTr
  intro r hr
  cases r with
  | ok p => exact hr
  | error e => cases e <;> exact hr

/-! ## 3. `RunLangWp` Bind & Memory Reduction Lemmas -/

theorem runLangWp_bind_ok {α : Type}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {m : LangStepM (BasicMem X86_64) α} {a : α}
    {f : α → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    (hm : m.run = .ret (.ok a))
    (hwp : RunLangWp P Amr (m >>= f) shared pool) :
    RunLangWp P Amr (f a) shared pool := by
  unfold RunLangWp at hwp ⊢
  rw [exceptT_bind_ok _ hm] at hwp
  exact hwp

theorem runLangWp_bind_ub {α : Type}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {m : LangStepM (BasicMem X86_64) α} {msg : String}
    {f : α → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    (hm : m.run = .ret (.error (.Ub msg)))
    (hwp : RunLangWp P Amr (m >>= f) shared pool) : False := by
  unfold RunLangWp at hwp
  rw [exceptT_bind_error _ hm] at hwp
  exact hwp

theorem runLangWp_liftPanic_ret {α : Type}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {p : PanicM α} {a : α}
    {f : α → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    (hp : p = .ret a)
    (hwp : RunLangWp P Amr (liftM p >>= f) shared pool) :
    RunLangWp P Amr (f a) shared pool := by
  unfold RunLangWp at hwp ⊢
  rw [liftPanic_lang_bind_ret _ hp] at hwp
  exact hwp

theorem runLangWp_liftPanic_panic {α : Type}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {p : PanicM α} {msg : String}
    {f : α → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    (hp : p = specPanic msg)
    (hwp : RunLangWp P Amr (liftM p >>= f) shared pool) : False := by
  subst hp
  exact hwp

theorem runLangWp_liftResultPanic_ok {α : Type}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {r : ResultPanicM α} {a : α}
    {f : α → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    (hr : r.run = .ret (.ok a))
    (hwp : RunLangWp P Amr (liftM r >>= f) shared pool) :
    RunLangWp P Amr (f a) shared pool := by
  unfold RunLangWp at hwp ⊢
  rw [liftResult_lang_bind_ok _ hr] at hwp
  exact hwp

/-- Step `triggerMem (.load ptr sz al .None)` across `beginNaLoad` (+ `.yield` + `endAccess`). -/
theorem runLangWp_naLoad_slot
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {shared : SharedMem (BasicMem X86_64)}
    {pool : SchedulerPool (BasicMem X86_64)}
    {k : Nat} {sz : Size} {al : Align}
    {f : SpecList (AbstractByte BasicProv) →
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hact : shared.mem.active_accesses = [])
    (hpool : PoolSingle pool)
    (hk : k < shared.mem.memory.allocations.length)
    (hlive : (shared.mem.memory.allocations[k]'hk).live = true)
    (hlen : (shared.mem.memory.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (shared.mem.memory.allocations[k]'hk).addr = true)
    (hwp : RunLangWp P Amr
      (triggerMem (.load ⟨(shared.mem.memory.allocations[k]'hk).addr,
        some (⟨Int.ofNat k⟩, ())⟩ sz al .None) >>= f)
      shared pool) :
    ∃ shared' pool',
      shared'.mem.memory = shared.mem.memory ∧
      shared'.mem.active_accesses = [] ∧
      PoolSingle pool' ∧
      pool'.threads = pool.threads ∧
      RunLangWp P Amr (f (shared.mem.memory.allocations[k]'hk).data) shared' pool' := by
  let ptr : ThinPointer BasicProv :=
    ⟨(shared.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
  have hload := basicMem_memLoad_at_slot hk hlive hlen hal
  unfold RunLangWp at hwp
  have hexp :
      expandNonAtomic (triggerMem (M := BasicMem X86_64) (.load ptr sz al .None) >>= f).run =
      .vis (.inr (.inl (.beginNaLoad ptr sz al))) (fun (bytes, tokOpt) =>
        match tokOpt with
        | some tok =>
          .vis (.inl (.inr .yield)) fun () =>
            .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (f bytes).run
        | none => expandNonAtomic (f bytes).run) :=
    expandNonAtomic_load_none (M := BasicMem X86_64) ptr sz al (fun bs => (f bs).run)
  rw [hexp] at hwp
  unfold PendingWp at hwp
  cases hszZ : sz.isZero with
  | true =>
      rw [handleRaceMemCastReq_beginNaLoad_zero hszZ hload] at hwp
      dsimp only [SpecTreeWp] at hwp
      exact ⟨{ shared with mem := { shared.mem with memory := shared.mem.memory } },
        pool, rfl, hact, hpool, rfl, hwp⟩
  | false =>
      rw [handleRaceMemCastReq_beginNaLoad_pos (prov := (⟨Int.ofNat k⟩, ()))
        hact hszZ rfl hload] at hwp
      dsimp only [SpecTreeWp] at hwp
      have hy := hwp hpool
      unfold PendingWp at hy
      rw [handleRaceMemCastReq_endAccess_singleton] at hy
      dsimp only [SpecTreeWp] at hy
      rcases hpool with ⟨th0, _, hth0, hthEn0, _, hact0⟩
      let pendTr := mkEndAccessStep shared.mem.next_access_id
        (expandNonAtomic (f (shared.mem.memory.allocations[k]'hk).data).run)
      exact ⟨{ shared with mem :=
          { memory := shared.mem.memory, active_accesses := [],
            next_access_id := shared.mem.next_access_id + 1 } },
        { pool with pending := [some pendTr] }, rfl, rfl,
        ⟨th0, some pendTr, hth0, hthEn0, rfl, hact0⟩, rfl, hy⟩

/-- Step `triggerMem (.store ptr bs al .None)` across `beginNaStore` (+ `.yield` + `endAccess`). -/
theorem runLangWp_naStore_slot
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {shared : SharedMem (BasicMem X86_64)}
    {pool : SchedulerPool (BasicMem X86_64)}
    {k : Nat} {sz : Size} {al : Align} {bs : List (AbstractByte BasicProv)}
    {f : Unit → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hact : shared.mem.active_accesses = [])
    (hpool : PoolSingle pool)
    (hk : k < shared.mem.memory.allocations.length)
    (hbsLen : bs.length = sz.raw)
    (hlive : (shared.mem.memory.allocations[k]'hk).live = true)
    (hlen : (shared.mem.memory.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (shared.mem.memory.allocations[k]'hk).addr = true)
    (hwp : RunLangWp P Amr
      (triggerMem (.store ⟨(shared.mem.memory.allocations[k]'hk).addr,
        some (⟨Int.ofNat k⟩, ())⟩ bs al .None) >>= f)
      shared pool) :
    ∃ shared' pool',
      shared'.mem.memory =
        ⟨shared.mem.memory.allocations.set k
          { (shared.mem.memory.allocations[k]'hk) with data := bs }⟩ ∧
      shared'.mem.active_accesses = [] ∧
      PoolSingle pool' ∧
      pool'.threads = pool.threads ∧
      RunLangWp P Amr (f ()) shared' pool' := by
  let ptr : ThinPointer BasicProv :=
    ⟨(shared.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
  have hstore := basicMem_memStore_at_slot hk hbsLen hlive hlen hal
  unfold RunLangWp at hwp
  rw [show expandNonAtomic (triggerMem (.store ptr bs al .None) >>= f).run = _ from
    expandNonAtomic_store_none ptr bs al (fun () => (f ()).run)] at hwp
  unfold PendingWp at hwp
  cases hszZ : sz.isZero with
  | true =>
      rw [handleRaceMemCastReq_beginNaStore_zero hbsLen hszZ hstore] at hwp
      dsimp only [SpecTreeWp] at hwp
      refine ⟨_, pool, rfl, ?_, hpool, rfl, hwp⟩
      exact hact
  | false =>
      rw [handleRaceMemCastReq_beginNaStore_pos (prov := (⟨Int.ofNat k⟩, ()))
        hact hbsLen hszZ rfl hstore] at hwp
      dsimp only [SpecTreeWp] at hwp
      have hy := hwp hpool
      unfold PendingWp at hy
      rw [handleRaceMemCastReq_endAccess_singleton] at hy
      dsimp only [SpecTreeWp] at hy
      rcases hpool with ⟨th0, _, hth0, hthEn0, _, hact0⟩
      let pendTr := mkEndAccessStep shared.mem.next_access_id (expandNonAtomic (f ()).run)
      exact ⟨{ shared with mem :=
          { memory := ⟨shared.mem.memory.allocations.set k
              { (shared.mem.memory.allocations[k]'hk) with data := bs }⟩,
            active_accesses := [],
            next_access_id := shared.mem.next_access_id + 1 } },
        { pool with pending := [some pendTr] }, rfl, rfl,
        ⟨th0, some pendTr, hth0, hthEn0, rfl, hact0⟩, rfl, hy⟩

/-- Step `triggerMem (.deallocate ptr .Stack sz al)` on live stack slot `k`. -/
theorem runLangWp_dealloc_slot
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {shared : SharedMem (BasicMem X86_64)}
    {pool : SchedulerPool (BasicMem X86_64)}
    {k : Nat} {sz : Size} {al : Align}
    {f : Unit → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hact : shared.mem.active_accesses = [])
    (hk : k < shared.mem.memory.allocations.length)
    (hlive : (shared.mem.memory.allocations[k]'hk).live = true)
    (hkind : (shared.mem.memory.allocations[k]'hk).kind = .Stack)
    (hlen : (shared.mem.memory.allocations[k]'hk).data.length = sz.raw)
    (hal : (shared.mem.memory.allocations[k]'hk).align = al)
    (hwp : RunLangWp P Amr
      (triggerMem (.deallocate ⟨(shared.mem.memory.allocations[k]'hk).addr,
        some (⟨Int.ofNat k⟩, ())⟩ .Stack sz al) >>= f)
      shared pool) :
    RunLangWp P Amr (f ())
      { shared with mem :=
          { shared.mem with memory :=
              ⟨shared.mem.memory.allocations.set k
                { (shared.mem.memory.allocations[k]'hk) with live := false }⟩ } }
      pool := by
  unfold RunLangWp at hwp ⊢
  rw [show expandNonAtomic (triggerMem (.deallocate _ .Stack sz al) >>= f).run = _ from
    expandNonAtomic_deallocate _ .Stack sz al (fun () => (f ()).run)] at hwp
  unfold PendingWp at hwp
  rw [handleRaceMemCastReq_deallocate_of_empty hact
    (basicMem_memDealloc_at_slot hk hlive hkind hlen hal)] at hwp
  exact hwp

/-- Step `triggerMem (.endCall ())` through `expandNonAtomic` and `handleRaceMemCastReq`. -/
theorem runLangWp_endCall
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {shared : SharedMem (BasicMem X86_64)}
    {pool : SchedulerPool (BasicMem X86_64)}
    {f : Unit → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hwp : RunLangWp P Amr (triggerMem (.endCall ()) >>= f) shared pool) :
    RunLangWp P Amr (f ()) shared pool := by
  unfold RunLangWp at hwp ⊢
  rw [show expandNonAtomic (triggerMem (.endCall ()) >>= f).run = _ from
    expandNonAtomic_endCall () (fun () => (f ()).run)] at hwp
  unfold PendingWp at hwp
  rw [handleRaceMemCastReq_endCall] at hwp
  exact hwp

/-- Step `triggerMem (.allocate .Stack sz al)` instantiating `pickInt` at `addr`. -/
theorem runLangWp_alloc_slot
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop} {shared : SharedMem (BasicMem X86_64)}
    {pool : SchedulerPool (BasicMem X86_64)}
    {sz : Size} {al : Align} {addr : Int}
    {f : ThinPointer BasicProv → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hvalidSz : Target.validSize X86_64 sz = true)
    (hpred :
      (if addr ≤ 0 then false
       else if !(al.isAligned addr) then false
       else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
       else if shared.mem.memory.allocations.any (fun a => a.live && a.overlaps addr sz) then false
       else true) = true)
    (hwp : RunLangWp P Amr (triggerMem (.allocate .Stack sz al) >>= f) shared pool) :
    let newAlloc : Allocation Unit Unit :=
      { data := List.replicate sz.raw .Uninit
        addr := addr
        align := al
        kind := .Stack
        live := true
        extra := () }
    let kNew := shared.mem.memory.allocations.length
    let newPtr : ThinPointer BasicProv := ⟨addr, some (⟨Int.ofNat kNew⟩, ())⟩
    RunLangWp P Amr (f newPtr)
      { shared with mem :=
          { shared.mem with memory := ⟨shared.mem.memory.allocations ++ [newAlloc]⟩ } }
      pool := by
  unfold RunLangWp at hwp ⊢
  have hexp :
      expandNonAtomic (triggerMem (M := BasicMem X86_64) (.allocate .Stack sz al) >>= f).run =
      .vis (.inr (.inl (.base (.allocate .Stack sz al)))) (fun p => expandNonAtomic (f p).run) :=
    expandNonAtomic_allocate (M := BasicMem X86_64) .Stack sz al (fun p => (f p).run)
  rw [hexp] at hwp
  unfold PendingWp at hwp
  dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq,
    SharedMem.handleMemReq, ConcurrentMemory.allocate, Memory.allocate, BasicMemory.allocate,
    Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
    MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift,
    Functor.map, Function.comp] at hwp
  rw [hvalidSz] at hwp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwp
  exact hwp ⟨addr, hpred⟩

/-! ## 4. Reusable `FrameMemSim` Transition Lemmas -/

theorem frameMemSim_map {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {cLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {mm : BasicMem X86_64}
    (hsim : FrameMemSim pf retSz retAl cLocs rLocs mm) (nm : LocalName) :
    match rLocs.get nm with
    | none => cLocs.get nm = none
    | some optV =>
        ∃ ty idx s sz al k, ∃ (hk : k < mm.allocations.length),
          pf.fn.locals.get nm = some ty ∧
          findLocalIdx pf.localEntries nm = some (idx, s) ∧
          ty.layout? X86_64 = some (.Sized sz al) ∧
          1 ≤ k ∧
          cLocs.get nm = some ⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩ ∧
          (mm.allocations[k]'hk).addr = slotAddr 32 idx ∧
          (mm.allocations[k]'hk).live = true ∧
          (mm.allocations[k]'hk).kind = .Stack ∧
          (mm.allocations[k]'hk).align = al ∧
          (mm.allocations[k]'hk).data.length = sz.raw ∧
          (Ty.decode X86_64 (Prov := BasicProv) ty (mm.allocations[k]'hk).data).run =
            .ret optV ∧
          (∀ v, optV = some v → ScalarValOk ty v) := by
  obtain ⟨_, _, _, _, _, _, _, _, hmap⟩ := hsim
  exact hmap nm

private theorem frameMemSim_init (pf : ParsedFn) (retSz : Size) (retAl : Align) :
    FrameMemSim pf retSz retAl SpecMap.empty SpecMap.empty ⟨[callerRetAlloc retSz retAl]⟩ := by
  refine ⟨localKeysSorted_empty, localKeysSorted_empty, Nat.zero_lt_succ 0,
    rfl, rfl, List.length_replicate, rfl, ?_, ?_⟩
  · intro k hk hge; dsimp only [List.length] at hk; omega
  · intro nm
    have hr : (SpecMap.empty : SpecMap LocalName (Option (Value BasicProv))).get nm = none := rfl
    rw [hr]; rfl

theorem frameMemSim_remove_none {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {cLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {mm : BasicMem X86_64} {nm : LocalName}
    (hsim : FrameMemSim pf retSz retAl cLocs rLocs mm)
    (hnone : rLocs.get nm = none) :
    (cLocs.remove nm).1 = none ∧
    FrameMemSim pf retSz retAl (cLocs.remove nm).2 (rLocs.remove nm).2 mm := by
  obtain ⟨hcs, hrs, h0, ha0, hl0, hd0, hal0, hallocs, hmap⟩ := hsim
  have hcnone : cLocs.get nm = none := by
    have := hmap nm; rw [hnone] at this; exact this
  have hrem1 : (cLocs.remove nm).1 = none := by
    rw [specMap_remove_fst_eq_get hcs nm, hcnone]
  refine ⟨hrem1, localKeysSorted_remove hcs nm, localKeysSorted_remove hrs nm,
    h0, ha0, hl0, hd0, hal0, ?_, ?_⟩
  · intro k hk hge hklive
    obtain ⟨nm', idx', s', hfi', hc', ha', hdl'⟩ := hallocs k hk hge hklive
    have hne : nm' ≠ nm := by
      intro heq; subst heq; rw [hcnone] at hc'; cases hc'
    refine ⟨nm', idx', s', hfi', ?_, ha', hdl'⟩
    rw [specMap_get_remove_ne hcs hne]; exact hc'
  · intro nm'
    by_cases hne : nm' = nm
    · rw [hne, specMap_get_remove_self hrs nm, specMap_get_remove_self hcs nm]
    · rw [specMap_get_remove_ne hrs hne, specMap_get_remove_ne hcs hne]
      exact hmap nm'

theorem frameMemSim_remove_some {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {cLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {mm : BasicMem X86_64} {nm : LocalName} {optV : Option (Value BasicProv)}
    (hsim : FrameMemSim pf retSz retAl cLocs rLocs mm)
    (hsome : rLocs.get nm = some optV) :
    ∃ ty idx s sz al k, ∃ (hk : k < mm.allocations.length),
      pf.fn.locals.get nm = some ty ∧
      findLocalIdx pf.localEntries nm = some (idx, s) ∧
      ty.layout? X86_64 = some (.Sized sz al) ∧
      1 ≤ k ∧
      (cLocs.remove nm).1 = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
      (mm.allocations[k]'hk).live = true ∧
      (mm.allocations[k]'hk).kind = .Stack ∧
      (mm.allocations[k]'hk).data.length = sz.raw ∧
      (mm.allocations[k]'hk).align = al ∧
      FrameMemSim pf retSz retAl (cLocs.remove nm).2 (rLocs.remove nm).2
        ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩ := by
  obtain ⟨hcs, hrs, h0, ha0, hl0, hd0, hal0, hallocs, hmap⟩ := hsim
  have hmNm := hmap nm
  rw [hsome] at hmNm
  obtain ⟨ty, idx, s, sz, al, k, hk, hty, hfi, hlay, hk1, hcGet, haddr, hlive, hkind, hal,
    hlen, _, _⟩ := hmNm
  have hrem1 : (cLocs.remove nm).1 =
      some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ := by
    rw [specMap_remove_fst_eq_get hcs nm, hcGet, haddr]
  refine ⟨ty, idx, s, sz, al, k, hk, hty, hfi, hlay, hk1, hrem1, hlive, hkind, hlen, hal, ?_⟩
  have hlenSet : (mm.allocations.set k
      { (mm.allocations[k]'hk) with live := false }).length = mm.allocations.length :=
    List.length_set
  have h0' : 0 < (mm.allocations.set k
      { (mm.allocations[k]'hk) with live := false }).length := by rw [hlenSet]; exact h0
  have h0ne : 0 ≠ k := by omega
  refine ⟨localKeysSorted_remove hcs nm, localKeysSorted_remove hrs nm, h0',
    by rw [List.getElem_set_ne h0ne.symm]; exact ha0,
    by rw [List.getElem_set_ne h0ne.symm]; exact hl0,
    by rw [List.getElem_set_ne h0ne.symm]; exact hd0,
    by rw [List.getElem_set_ne h0ne.symm]; exact hal0, ?_, ?_⟩
  · intro k' hk' hge' hklive'
    have hk'Orig : k' < mm.allocations.length := by rw [← hlenSet]; exact hk'
    by_cases hkk : k' = k
    · subst k'
      simp only [List.getElem_set_self] at hklive'
      cases hklive'
    · simp only [List.getElem_set_ne (Ne.symm hkk)] at hklive' ⊢
      obtain ⟨nm', idx', s', hfi', hc', ha', hdl'⟩ := hallocs k' hk'Orig hge' hklive'
      have hneNm : nm' ≠ nm := by
        intro heq; subst nm'
        rw [hcGet] at hc'
        injection hc' with hp; injection hp with _ hprov
        injection hprov with hpair; injection hpair with hid _
        injection hid with hi
        exact hkk (Int.ofNat.inj hi.symm)
      refine ⟨nm', idx', s', hfi', ?_, ha', hdl'⟩
      rw [specMap_get_remove_ne hcs hneNm]; exact hc'
  · intro nm'
    by_cases hneNm : nm' = nm
    · rw [hneNm, specMap_get_remove_self hrs nm, specMap_get_remove_self hcs nm]
    · rw [specMap_get_remove_ne hrs hneNm, specMap_get_remove_ne hcs hneNm]
      have hm' := hmap nm'
      cases hr' : rLocs.get nm' <;> rw [hr'] at hm'
      · exact hm'
      · obtain ⟨ty', idx', s', sz', al', k', hk', hty', hfi', hlay', hk1', hc', haddr',
          hlive', hkind', hal', hlen', hdec', hok'⟩ := hm'
        have hidxNe : idx' ≠ idx := fun heq => by
          subst idx'; exact hneNm (findLocalIdx_inj hfi' hfi).1
        have hkNe : k' ≠ k := fun heq => by
          subst k'
          exact slotAddr_ne 32 hidxNe (haddr'.symm.trans haddr)
        have hk'Set : k' < (mm.allocations.set k
            { (mm.allocations[k]'hk) with live := false }).length := by rw [hlenSet]; exact hk'
        refine ⟨ty', idx', s', sz', al', k', hk'Set, hty', hfi', hlay', hk1', hc', ?_⟩
        simp only [List.getElem_set_ne (Ne.symm hkNe)]
        exact ⟨haddr', hlive', hkind', hal', hlen', hdec', hok'⟩

theorem frameMemSim_alloc_after_remove {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {cLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs rLocsBase : SpecMap LocalName (Option (Value BasicProv))}
    {mm : BasicMem X86_64} {nm : LocalName} {ty : Ty} {idx : Nat} {s : STy}
    {sz : Size} {al : Align}
    (hpure : PureLocalScalarFn pf)
    (hretSz : retSz.raw ≤ 8)
    (hsim : FrameMemSim pf retSz retAl cLocs rLocs mm)
    (hnone : rLocs.get nm = none)
    (hbaseSorted : LocalKeysSorted rLocsBase)
    (hbaseEq : ∀ nm', nm' ≠ nm → rLocsBase.get nm' = rLocs.get nm')
    (hty : pf.fn.locals.get nm = some ty)
    (hfi : findLocalIdx pf.localEntries nm = some (idx, s))
    (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) :
    let addr := slotAddr 32 idx
    let newAlloc : Allocation Unit Unit :=
      { data := List.replicate sz.raw .Uninit
        addr := addr
        align := al
        kind := .Stack
        live := true
        extra := () }
    let kNew := mm.allocations.length
    let newPtr : ThinPointer BasicProv := ⟨addr, some (⟨Int.ofNat kNew⟩, ())⟩
    (if addr ≤ 0 then false
     else if !(al.isAligned addr) then false
     else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
     else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
     else true) = true ∧
    FrameMemSim pf retSz retAl
      (cLocs.insertOnly nm newPtr)
      (rLocsBase.insertOnly nm (initLocalVal ty))
      ⟨mm.allocations ++ [newAlloc]⟩ := by
  obtain ⟨_, sz', al', hlay', _, hsz8, hal3, _, _, _, hdecAll, hdecInit⟩ := hrt
  rw [hlay] at hlay'
  injection hlay' with hlayEq; injection hlayEq with hszEq halEq; subst hszEq halEq
  obtain ⟨hcs, _, h0, ha0, hl0, hd0, hal0, hallocs, hmap⟩ := hsim
  have hcnone : cLocs.get nm = none := by
    have := hmap nm; rw [hnone] at this; exact this
  have hidxLt : idx < 1024 := Nat.lt_trans (findLocalIdx_lt hfi) hpure.2.2.1
  have hpred :
      (if slotAddr 32 idx ≤ 0 then false
       else if !(al.isAligned (slotAddr 32 idx)) then false
       else if !(SpecInt.inBounds (slotAddr 32 idx + sz.bytes) .Unsigned
           (Target.ptrSize X86_64)) then false
       else if mm.allocations.any (fun a => a.live && a.overlaps (slotAddr 32 idx) sz) then false
       else true) = true := by
    refine basicMem_slotAddr_valid_disjoint (by decide) (by decide) hidxLt hsz8 hal3 ?_
    intro a ha halive
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    by_cases hk0 : k = 0
    · subst k
      left
      rw [ha0, hd0]
      exact Int.le_trans (Int.add_le_add_left (Int.ofNat_le.mpr hretSz) 16) (by decide)
    · right
      have hk1 : 1 ≤ k := by omega
      obtain ⟨nm', idx', s', hfi', hc', ha', hdl'⟩ := hallocs k hk hk1 halive
      have hneNm : nm' ≠ nm := fun heq => by
        subst nm'; rw [hcnone] at hc'; cases hc'
      have hidxNe : idx' ≠ idx := fun heq => by
        subst idx'; exact hneNm (findLocalIdx_inj hfi' hfi).1
      exact ⟨idx', hidxNe, ha', hdl'⟩
  refine ⟨hpred, localKeysSorted_insertOnly hcs nm _,
    localKeysSorted_insertOnly hbaseSorted nm _, ?_⟩
  let newAlloc : Allocation Unit Unit :=
    { data := List.replicate sz.raw .Uninit
      addr := slotAddr 32 idx
      align := al
      kind := .Stack
      live := true
      extra := () }
  have h0' : 0 < (mm.allocations ++ [newAlloc]).length := by
    rw [List.length_append, List.length_singleton]; omega
  refine ⟨h0',
    by rw [List.getElem_append_left h0]; exact ha0,
    by rw [List.getElem_append_left h0]; exact hl0,
    by rw [List.getElem_append_left h0]; exact hd0,
    by rw [List.getElem_append_left h0]; exact hal0, ?_, ?_⟩
  · intro k hk hge hklive
    by_cases hlt : k < mm.allocations.length
    · rw [List.getElem_append_left hlt] at hklive ⊢
      obtain ⟨nm', idx', s', hfi', hc', ha', hdl'⟩ := hallocs k hlt hge hklive
      have hneNm : nm' ≠ nm := fun heq => by
        subst nm'; rw [hcnone] at hc'; cases hc'
      refine ⟨nm', idx', s', hfi', ?_, ha', hdl'⟩
      rw [specMap_get_insertOnly_ne cLocs hneNm]; exact hc'
    · have hkEq : k = mm.allocations.length := by
        rw [List.length_append, List.length_singleton] at hk; omega
      subst k
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      refine ⟨nm, idx, s, hfi, specMap_get_insertOnly_eq cLocs nm _, rfl, ?_⟩
      show (List.replicate sz.raw AbstractByte.Uninit).length ≤ 8
      rw [List.length_replicate]; exact hsz8
  · intro nm'
    by_cases hne : nm' = nm
    · rw [hne, specMap_get_insertOnly_eq rLocsBase nm]
      have hkNewLt : mm.allocations.length < (mm.allocations ++ [newAlloc]).length := by
        rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
      refine ⟨ty, idx, s, sz, al, mm.allocations.length, hkNewLt, hty, hfi, hlay,
        Nat.succ_le_of_lt h0, specMap_get_insertOnly_eq cLocs nm _, ?_⟩
      have hgetNew : (mm.allocations ++ [newAlloc])[mm.allocations.length]'hkNewLt =
          newAlloc := by
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hgetNew]
      obtain ⟨optV', hdecOpt, hokOpt⟩ :=
        hdecAll (List.replicate sz.raw .Uninit) List.length_replicate
      rw [hdecInit] at hdecOpt
      injection hdecOpt with hoptEq
      exact ⟨rfl, rfl, rfl, rfl, List.length_replicate, hdecInit,
        fun v hv => hokOpt v (hoptEq.symm.trans hv)⟩
    · rw [specMap_get_insertOnly_ne rLocsBase hne, hbaseEq nm' hne]
      have hm' := hmap nm'
      cases hr' : rLocs.get nm' <;> rw [hr'] at hm'
      · rw [specMap_get_insertOnly_ne cLocs hne]; exact hm'
      · obtain ⟨ty', idx', s', sz', al', k', hk', hty', hfi', hlay', hk1', hc', haddr',
          hlive', hkind', hal', hlen', hdec', hok'⟩ := hm'
        have hk'App : k' < (mm.allocations ++ [newAlloc]).length := by
          rw [List.length_append, List.length_singleton]; omega
        refine ⟨ty', idx', s', sz', al', k', hk'App, hty', hfi', hlay', hk1', ?_, ?_⟩
        · rw [specMap_get_insertOnly_ne cLocs hne]; exact hc'
        · simp only [List.getElem_append_left hk']
          exact ⟨haddr', hlive', hkind', hal', hlen', hdec', hok'⟩

theorem frameMemSim_store {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {cLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {mm : BasicMem X86_64} {nm : LocalName} {ty : Ty} {sz : Size} {al : Align}
    {k : Nat} (hk : k < mm.allocations.length)
    {bs : List (AbstractByte BasicProv)} {newOptV : Option (Value BasicProv)}
    (hsim : FrameMemSim pf retSz retAl cLocs rLocs mm)
    (hty : pf.fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hcGet : cLocs.get nm = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hbsLen : bs.length = sz.raw)
    (hdec : (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret newOptV)
    (hok : ∀ v, newOptV = some v → ScalarValOk ty v) :
    FrameMemSim pf retSz retAl cLocs (rLocs.insertOnly nm newOptV)
      ⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩ := by
  obtain ⟨hcs, hrs, h0, ha0, hl0, hd0, hal0, hallocs, hmap⟩ := hsim
  have hmNm := hmap nm
  cases hrNm : rLocs.get nm <;> rw [hrNm] at hmNm
  · rw [hmNm] at hcGet; cases hcGet
  · obtain ⟨ty0, idx, s, sz0, al0, k0, hk0, hty0, hfi, hlay0, hk1, hc0, haddr0, hlive0,
      hkind0, hal_k0, hlen0, _, _⟩ := hmNm
    rw [hty] at hty0; injection hty0 with htyEq; subst htyEq
    rw [hlay] at hlay0; injection hlay0 with hlEq; injection hlEq with hsEq haEq
    subst hsEq haEq
    rw [hc0] at hcGet
    injection hcGet with hp; injection hp with _ hprov
    injection hprov with hpair; injection hpair with hid _
    injection hid with hi
    have hkEq : k0 = k := Int.ofNat.inj hi
    subst k0
    have hlenSet : (mm.allocations.set k
        { (mm.allocations[k]'hk) with data := bs }).length = mm.allocations.length :=
      List.length_set
    have h0' : 0 < (mm.allocations.set k
        { (mm.allocations[k]'hk) with data := bs }).length := by rw [hlenSet]; exact h0
    have h0ne : 0 ≠ k := by omega
    refine ⟨hcs, localKeysSorted_insertOnly hrs nm newOptV, h0',
      by rw [List.getElem_set_ne h0ne.symm]; exact ha0,
      by rw [List.getElem_set_ne h0ne.symm]; exact hl0,
      by rw [List.getElem_set_ne h0ne.symm]; exact hd0,
      by rw [List.getElem_set_ne h0ne.symm]; exact hal0, ?_, ?_⟩
    · intro k' hk' hge' hklive'
      have hk'Orig : k' < mm.allocations.length := by rw [← hlenSet]; exact hk'
      by_cases hkk : k' = k
      · subst k'
        simp only [List.getElem_set_self] at hklive' ⊢
        obtain ⟨_, _, _, _, _, _, hdl⟩ := hallocs k hk hk1 hlive0
        have hbs8 : bs.length ≤ 8 := by omega
        exact ⟨nm, idx, s, hfi, hc0, haddr0, hbs8⟩
      · simp only [List.getElem_set_ne (Ne.symm hkk)] at hklive' ⊢
        exact hallocs k' hk'Orig hge' hklive'
    · intro nm'
      by_cases hne : nm' = nm
      · rw [hne, specMap_get_insertOnly_eq rLocs nm]
        have hkSet : k < (mm.allocations.set k
            { (mm.allocations[k]'hk) with data := bs }).length := by rw [hlenSet]; exact hk
        refine ⟨ty, idx, s, sz, al, k, hkSet, hty, hfi, hlay, hk1, hc0, ?_⟩
        simp only [List.getElem_set_self]
        exact ⟨haddr0, hlive0, hkind0, hal_k0, hbsLen, hdec, hok⟩
      · rw [specMap_get_insertOnly_ne rLocs hne]
        have hm' := hmap nm'
        cases hr' : rLocs.get nm' <;> rw [hr'] at hm'
        · exact hm'
        · obtain ⟨ty', idx', s', sz', al', k', hk', hty', hfi', hlay', hk1', hc', haddr',
            hlive', hkind', hal', hlen', hdec', hok'⟩ := hm'
          have hidxNe : idx' ≠ idx := fun heq => by
            subst idx'; exact hne (findLocalIdx_inj hfi' hfi).1
          have hkNe : k' ≠ k := fun heq => by
            subst k'; exact slotAddr_ne 32 hidxNe (haddr'.symm.trans haddr0)
          have hk'Set : k' < (mm.allocations.set k
              { (mm.allocations[k]'hk) with data := bs }).length := by rw [hlenSet]; exact hk'
          refine ⟨ty', idx', s', sz', al', k', hk'Set, hty', hfi', hlay', hk1', hc', ?_⟩
          simp only [List.getElem_set_ne (Ne.symm hkNe)]
          exact ⟨haddr', hlive', hkind', hal', hlen', hdec', hok'⟩

/-! ## 5. `createFrame` Step-Through (`NdStepsTo` to `ActiveBoundarySim`) -/

private theorem mapM_locals_props {fn : Function} :
    ∀ (nms : List LocalName) {tys : List Ty},
      nms.mapM (fun nm => fn.locals.get nm) = some tys →
      tys.length = nms.length ∧ ∀ x ∈ nms, ∃ ty, fn.locals.get x = some ty := by
  intro nms
  induction nms with
  | nil =>
      intro _ h
      simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons nm rest ih =>
      intro _ h
      rw [List.mapM_cons] at h
      cases hgt : fn.locals.get nm with
      | none => rw [hgt] at h; cases h
      | some ty =>
          rw [hgt] at h
          cases hrest : rest.mapM (fun nm' => fn.locals.get nm') with
          | none => rw [hrest] at h; cases h
          | some tys' =>
              rw [hrest] at h
              simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h; subst h
              obtain ⟨hlen, hmem⟩ := ih hrest
              refine ⟨congrArg Nat.succ hlen, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | htl
              · exact ⟨ty, hgt⟩
              · exact hmem x htl

private theorem ndStepsTo_storageLive_fresh {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {fr : StackFrame (BasicMem X86_64)} {cmem : ConcurrentMemory (BasicMem X86_64)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {nm : LocalName} {ty : Ty}
    (hpure : PureLocalScalarFn pf)
    (hretSz : retSz.raw ≤ 8)
    (hfn : fr.func = pf.fn)
    (hact : cmem.active_accesses = [])
    (hsim : FrameMemSim pf retSz retAl fr.locals rLocs cmem.memory)
    (hnone : rLocs.get nm = none)
    (hty : pf.fn.locals.get nm = some ty) :
    ∃ fr' cmem',
      NdStepsTo (fr.storageLive cmem nm) (fr', cmem') ∧
      fr'.func = fr.func ∧
      fr'.stack_pop_action = fr.stack_pop_action ∧
      fr'.next_block = fr.next_block ∧
      fr'.next_stmt = fr.next_stmt ∧
      fr'.extra = fr.extra ∧
      cmem'.active_accesses = [] ∧
      FrameMemSim pf retSz retAl fr'.locals (rLocs.insertOnly nm (initLocalVal ty))
        cmem'.memory := by
  have hrt := hpure.2.2.2.2.2 nm ty hty
  obtain ⟨idx, s, hfi, _⟩ := hpure.1.1 nm ty hty
  have ⟨_, sz, al, hlay?, hlay, _, _, hvalSz, _⟩ := hrt
  have htyFr : fr.func.locals.get nm = some ty := hfn ▸ hty
  obtain ⟨hrem1, hsimRem⟩ := frameMemSim_remove_none hsim hnone
  have hremNone : (rLocs.remove nm).2.get nm = none := specMap_get_remove_self hsim.2.1 nm
  have hbaseEq : ∀ nm', nm' ≠ nm → rLocs.get nm' = (rLocs.remove nm).2.get nm' :=
    fun _ hne => (specMap_get_remove_ne hsim.2.1 hne).symm
  obtain ⟨hpred, hsimIns⟩ :=
    frameMemSim_alloc_after_remove hpure hretSz hsimRem hremNone hsim.2.1 hbaseEq
      hty hfi hrt hlay?
  have hdead : (fr.storageDead cmem nm).run =
      .ret (.ok ({ fr with locals := (fr.locals.remove nm).2 }, cmem)) := by
    unfold StackFrame.storageDead
    dsimp only [Memory.T]
    rw [liftPanic_res_bind_ret _ (specMap_indexAtM_of_get htyFr),
      liftPanic_res_bind_ret _ hlay,
      liftPanic_res_bind_ret (p := LayoutStrategy.expectSize (.Sized sz al) _) _ rfl,
      liftPanic_res_bind_ret (p := LayoutStrategy.expectAlign (.Sized sz al) _) _ rfl, hrem1]
    rfl
  let newAlloc : Allocation Unit Unit :=
    { data := List.replicate sz.raw .Uninit
      addr := slotAddr 32 idx
      align := al
      kind := .Stack
      live := true
      extra := () }
  let newPtr : ThinPointer BasicProv :=
    ⟨slotAddr 32 idx, some (⟨Int.ofNat cmem.memory.allocations.length⟩, ())⟩
  let fr' : StackFrame (BasicMem X86_64) :=
    { fr with locals := (fr.locals.remove nm).2.insertOnly nm newPtr }
  let cmem' : ConcurrentMemory (BasicMem X86_64) :=
    { cmem with memory := ⟨cmem.memory.allocations ++ [newAlloc]⟩ }
  refine ⟨fr', cmem', ?_, rfl, rfl, rfl, rfl, rfl, hact, hsimIns⟩
  unfold StackFrame.storageLive
  refine ndStepsTo_of_run_eq (m₂ := do
    let (ptr, mem2) ← cmem.allocate .Stack sz al
    let locals' := (fr.locals.remove nm).2.insertOnly nm ptr
    pure ({ fr with locals := locals' }, mem2)) ?_ ?_
  · dsimp only [Memory.T]
    rw [liftResult_nd_bind_ok _ hdead,
      liftPanic_nd_bind_ret _ (specMap_indexAtM_of_get htyFr),
      liftPanic_nd_bind_ret _ hlay,
      liftPanic_nd_bind_ret (p := LayoutStrategy.expectSize (.Sized sz al) _) _ rfl,
      liftPanic_nd_bind_ret (p := LayoutStrategy.expectAlign (.Sized sz al) _) _ rfl]
  · unfold ConcurrentMemory.allocate
    refine ndStepsTo_bind (a := (newPtr, cmem')) ?_ (by dsimp only; exact ndStepsTo_pure _)
    refine ndStepsTo_bind (a := (newPtr, cmem'.memory)) ?_ (by dsimp only; exact ndStepsTo_pure _)
    show NdStepsTo (BasicMemory.allocate cmem.memory .Stack sz al () ()) _
    unfold BasicMemory.allocate
    rw [hvalSz]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ndStepsTo_bind (ndStepsTo_pickInt hpred) (ndStepsTo_pure _)

private theorem ndStepsTo_createFrame_allocArgs {pf : ParsedFn} {retSz : Size} {retAl : Align}
    (hpure : PureLocalScalarFn pf) (hRetSz8 : retSz.raw ≤ 8)
    (popAct : StackPopAction BasicProv) :
    ∀ (remArgs : List LocalName)
      (fr : StackFrame (BasicMem X86_64))
      (cm : ConcurrentMemory (BasicMem X86_64))
      (rLocs : SpecMap LocalName (Option (Value BasicProv))),
      remArgs.Nodup →
      (∀ x ∈ remArgs, rLocs.get x = none) →
      (∀ x ∈ remArgs, ∃ ty, pf.fn.locals.get x = some ty) →
      fr.func = pf.fn →
      fr.stack_pop_action = popAct →
      fr.next_block = pf.fn.start →
      fr.next_stmt = 0 →
      fr.extra = () →
      cm.active_accesses = [] →
      FrameMemSim pf retSz retAl fr.locals rLocs cm.memory →
      ∃ fr' cm' rLocs',
        NdStepsTo
          (forIn remArgs (fr, cm) fun arg_local r => do
            let (fr1, cm1) ← r.fst.storageLive r.snd arg_local
            return ForInStep.yield (fr1, cm1))
          (fr', cm') ∧
        fr'.func = pf.fn ∧
        fr'.stack_pop_action = popAct ∧
        fr'.next_block = pf.fn.start ∧
        fr'.next_stmt = 0 ∧
        fr'.extra = () ∧
        cm'.active_accesses = [] ∧
        FrameMemSim pf retSz retAl fr'.locals rLocs' cm'.memory ∧
        (∀ nm, nm ∉ remArgs → rLocs'.get nm = rLocs.get nm) ∧
        (∀ nm ∈ remArgs, (rLocs'.get nm).isSome = true) := by
  intro remArgs
  induction remArgs with
  | nil =>
      intro fr cm rLocs _ _ _ hfn hpop hbb hst hex hact hsim
      exact ⟨fr, cm, rLocs, ndStepsTo_pure _, hfn, hpop, hbb, hst, hex, hact, hsim,
        fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons a rest ih =>
      intro fr cm rLocs hnd hfresh hexTy hfn hpop hbb hst hex hact hsim
      rw [List.nodup_cons] at hnd
      obtain ⟨tyA, htyA⟩ := hexTy a (List.mem_cons_self ..)
      obtain ⟨frA, cmA, hstA, hfnA, hpopA, hbbA, hstIdxA, hexA, hactA, hsimA⟩ :=
        ndStepsTo_storageLive_fresh hpure hRetSz8 hfn hact hsim
          (hfresh a (List.mem_cons_self ..)) htyA
      have hfreshRest : ∀ x ∈ rest, (rLocs.insertOnly a (initLocalVal tyA)).get x = none := by
        intro x hx
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        rw [specMap_get_insertOnly_ne rLocs hne]
        exact hfresh x (List.mem_cons_of_mem _ hx)
      obtain ⟨fr', cm', rLocs', hstRest, hfn', hpop', hbb', hst', hex', hact', hsim',
        hpres, hmemSome⟩ :=
        ih frA cmA (rLocs.insertOnly a (initLocalVal tyA)) hnd.2 hfreshRest
          (fun x hx => hexTy x (List.mem_cons_of_mem _ hx))
          (hfnA.trans hfn) (hpopA.trans hpop) (hbbA.trans hbb)
          (hstIdxA.trans hst) (hexA.trans hex) hactA hsimA
      refine ⟨fr', cm', rLocs', ?_, hfn', hpop', hbb', hst', hex', hact', hsim', ?_, ?_⟩
      · rw [List.forIn_cons]
        exact ndStepsTo_bind (ndStepsTo_bind hstA (ndStepsTo_pure _)) hstRest
      · intro nm hnotMem
        have hneA : nm ≠ a := fun heq => hnotMem (heq ▸ List.mem_cons_self ..)
        have hnotRest : nm ∉ rest := fun hm => hnotMem (List.mem_cons_of_mem _ hm)
        rw [hpres nm hnotRest, specMap_get_insertOnly_ne rLocs hneA]
      · intro nm hmem
        rcases List.mem_cons.mp hmem with rfl | htl
        · rw [hpres nm hnd.1, specMap_get_insertOnly_eq]; rfl
        · exact hmemSome nm htl

private theorem ndStepsTo_createFrame_storeArgs
    {pf : ParsedFn} {retSz : Size} {retAl : Align}
    (hscalar : ∀ nm ty, pf.fn.locals.get nm = some ty → ScalarRoundTrip ty)
    (env0 : GlobalEnv (BasicMem X86_64))
    (cLocs : SpecMap LocalName (ThinPointer BasicProv)) :
    ∀ (nms : List LocalName) (vs : List (Value BasicProv)) (tys : List Ty)
      (cm : ConcurrentMemory (BasicMem X86_64))
      (rLocs : SpecMap LocalName (Option (Value BasicProv))),
      nms.mapM (fun nm => pf.fn.locals.get nm) = some tys →
      vs.length = tys.length →
      (∀ (i : Nat) (h1 : i < vs.length) (h2 : i < tys.length),
        ScalarValOk (tys[i]'h2) (vs[i]'h1)) →
      (∀ nm ∈ nms, (rLocs.get nm).isSome = true) →
      cm.active_accesses = [] →
      FrameMemSim pf retSz retAl cLocs rLocs cm.memory →
      ∃ cm',
        NdStepsTo
          (forIn (nms.zip (vs.zip tys)) cm fun (callee_local, (caller_val, caller_ty)) mem => do
            let callee_arg_ty ← liftM (pf.fn.locals.indexAtM callee_local)
            let argCompat ← liftM (checkAbiCompatibility caller_ty callee_arg_ty)
            if !argCompat then
              throwUb "call ABI violation: argument types are not compatible"
            let caller_lay ← liftM (caller_ty.layout (Memory.T (BasicMem X86_64)))
            let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
            let local_ptr ← liftM (cLocs.indexAtM callee_local)
            let mem' ← liftM
              (ResultPanicM.unwrapM
                (env0.typedStore mem local_ptr caller_val caller_ty align .None))
            return ForInStep.yield mem')
          cm' ∧
        cm'.active_accesses = [] ∧
        FrameMemSim pf retSz retAl cLocs
          ((nms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) rLocs)
          cm'.memory := by
  intro nms
  induction nms with
  | nil =>
      intro vs _ cm rLocs hArgTys hvl _ _ hact hsim
      simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at hArgTys; subst hArgTys
      cases vs with
      | nil => exact ⟨cm, ndStepsTo_pure cm, hact, hsim⟩
      | cons _ _ => cases hvl
  | cons nm rest ih =>
      intro vs _ cm rLocs hArgTys hvl hArgsOk hsome cmAct hsim
      rw [List.mapM_cons] at hArgTys
      cases hty : pf.fn.locals.get nm with
      | none => rw [hty] at hArgTys; cases hArgTys
      | some ty =>
          rw [hty] at hArgTys
          cases hrestTys : rest.mapM (fun nm' => pf.fn.locals.get nm') with
          | none => rw [hrestTys] at hArgTys; cases hArgTys
          | some tys' =>
              rw [hrestTys] at hArgTys
              simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hArgTys
              subst hArgTys
              cases vs with
              | nil => cases hvl
              | cons v vs' =>
                  have hrt := hscalar nm ty hty
                  have hvOk : ScalarValOk ty v :=
                    hArgsOk 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                  have ⟨_, sz, al, hlay?, hlay, _, hal3, _, _, hencDec, _⟩ := hrt
                  obtain ⟨bs, henc, hbsLen, hdecBs⟩ := hencDec v hvOk
                  have hsomeNm := hsome nm (List.mem_cons_self ..)
                  cases hrNm : rLocs.get nm <;> rw [hrNm] at hsomeNm
                  · cases hsomeNm
                  · have hmNm := frameMemSim_map hsim nm
                    rw [hrNm] at hmNm
                    obtain ⟨ty0, idx, _, sz0, al0, k, hk, hty0, _, hlay0, _, hcGet, haddr,
                      hlive, _, _, hlen, _, _⟩ := hmNm
                    rw [hty] at hty0; injection hty0 with hte; subst hte
                    rw [hlay?] at hlay0; injection hlay0 with hle
                    injection hle with hse hae; subst hse hae
                    have halOk : al.isAligned (cm.memory.allocations[k]'hk).addr = true := by
                      rw [haddr]; exact slotAddr_aligned 32 idx al hal3
                    have hchk := checkValue_of_scalarValOk env0 hrt hvOk
                    rcases cm with ⟨mm, act, next⟩
                    dsimp only at cmAct hk hlive hlen halOk haddr hsim
                    subst cmAct
                    let cmNext : ConcurrentMemory (BasicMem X86_64) :=
                      ⟨⟨mm.allocations.set k
                        { (mm.allocations[k]'hk) with data := bs }⟩, [], next⟩
                    have htypedRes :
                        (env0.typedStore ⟨mm, [], next⟩
                          ⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩
                          v ty al .None).run = .ret (.ok cmNext) := by
                      unfold GlobalEnv.typedStore
                      dsimp only [Memory.T]
                      rw [liftPanic_res_bind_ret _ hchk.2.1,
                        liftPanic_res_bind_ret (p := assertM true _) (a := ()) _ rfl,
                        liftPanic_res_bind_ret _ henc]
                      exact atomicStore_at_slot hk (by rw [haddr]) hbsLen hlive hlen halOk
                    have htyped := resultPanicM_unwrapM_ok htypedRes
                    have hsimNext : FrameMemSim pf retSz retAl cLocs
                        (rLocs.insertOnly nm (some v)) cmNext.memory := by
                      refine frameMemSim_store hk hsim hty hlay? ?_ hbsLen hdecBs
                        (fun v' hv' => by injection hv' with he; subst he; exact hvOk)
                      rw [hcGet, haddr]
                    have hsomeRest :
                        ∀ nm' ∈ rest,
                          ((rLocs.insertOnly nm (some v)).get nm').isSome = true := by
                      intro nm' hmem'
                      by_cases hne : nm' = nm
                      · subst hne; rw [specMap_get_insertOnly_eq]; rfl
                      · rw [specMap_get_insertOnly_ne rLocs hne]
                        exact hsome nm' (List.mem_cons_of_mem _ hmem')
                    have hArgsOk' : ∀ (i : Nat) (h1 : i < vs'.length) (h2 : i < tys'.length),
                        ScalarValOk (tys'[i]'h2) (vs'[i]'h1) :=
                      fun i h1 h2 => hArgsOk (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                    obtain ⟨cm', hrestStep, hact', hsim'⟩ :=
                      ih vs' tys' cmNext (rLocs.insertOnly nm (some v)) hrestTys
                        (Nat.succ.inj hvl) hArgsOk' hsomeRest rfl hsimNext
                    refine ⟨cm', ?_, hact', hsim'⟩
                    dsimp only [List.zip_cons_cons, List.foldl_cons]
                    rw [List.forIn_cons]
                    refine ndStepsTo_bind (a := ForInStep.yield cmNext) ?_ hrestStep
                    apply ndStepsTo_ret
                    rw [liftPanic_nd_bind_ret _ (specMap_indexAtM_of_get hty),
                      liftPanic_nd_bind_ret _
                        (checkAbiCompatibility_self_of_scalarRoundTrip hrt)]
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    dsimp only [Memory.T]
                    rw [liftPanic_nd_bind_ret _ hlay,
                      liftPanic_nd_bind_ret
                        (p := LayoutStrategy.expectAlign (.Sized sz al) _) _ rfl,
                      liftPanic_nd_bind_ret _ (specMap_indexAtM_of_get hcGet),
                      liftPanic_nd_bind_ret _ htyped]
                    rfl

theorem ndStepsTo_createFrame {pf : ParsedFn} {retTy : Ty}
    {retSz : Size} {retAl : Align}
    {args : List (Value BasicProv)} {argTys : List Ty}
    (hpure : PureLocalScalarFn pf)
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hRetRT : ScalarRoundTrip retTy)
    (hRetLay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hArgTys : pf.fn.args.mapM (fun nm => pf.fn.locals.get nm) = some argTys)
    (hArgsLen : args.length = argTys.length)
    (hArgsOk : ∀ (i : Nat) (h1 : i < args.length) (h2 : i < argTys.length),
      ScalarValOk (argTys[i]'h2) (args[i]'h1)) :
    let m0 := mkCallerMachine pf.fn.calling_convention retSz retAl
    ∃ calleeFr m1,
      NdStepsTo
        (m0.createFrame pf.fn
          (.BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩)
          pf.fn.calling_convention retTy (args.zip argTys))
        (calleeFr, m1) ∧
      ActiveBoundarySim pf retSz retAl
        { m1 with threads :=
            [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
               state := .Enabled, unwind_payloads := [] }] }
        (initRegFrame pf.fn args BasicMemory.new) := by
  have ⟨_, rs', ra', hrl', _, hRetSz8, _, _⟩ := hRetRT
  rw [hRetLay] at hrl'
  injection hrl' with heq; injection heq with hsEq haEq; subst hsEq haEq
  obtain ⟨hArgTysLen, hexArgTys⟩ := mapM_locals_props pf.fn.args hArgTys
  have hArgsFnLen : args.length = pf.fn.args.length := hArgsLen.trans hArgTysLen
  intro m0
  let popAct : StackPopAction BasicProv :=
    .BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩
  let frame0 : StackFrame (BasicMem X86_64) :=
    { func := pf.fn, locals := SpecMap.empty, stack_pop_action := popAct,
      next_block := pf.fn.start, next_stmt := 0, extra := () }
  have hsim0 : FrameMemSim pf retSz retAl frame0.locals SpecMap.empty m0.mem.memory :=
    frameMemSim_init pf retSz retAl
  obtain ⟨frame1, mem1, hstepRet, hfn1, hpop1, hbb1, hst1, hex1, hact1, hsim1⟩ :=
    ndStepsTo_storageLive_fresh hpure hRetSz8 rfl rfl hsim0 rfl hretTy
  have hfreshArgs :
      ∀ x ∈ pf.fn.args,
        (SpecMap.empty.insertOnly pf.fn.ret (initLocalVal retTy)).get x = none := by
    intro x hx
    have hne : x ≠ pf.fn.ret := fun heq => hpure.2.2.2.2.1 (heq ▸ hx)
    rw [specMap_get_insertOnly_ne SpecMap.empty hne]; rfl
  obtain ⟨frame2, mem2, rLocs2, hstepArgs, hfn2, hpop2, hbb2, hst2, hex2, hact2, hsim2,
    hpres2, hsome2⟩ :=
    ndStepsTo_createFrame_allocArgs hpure hRetSz8 popAct pf.fn.args frame1 mem1
      (SpecMap.empty.insertOnly pf.fn.ret (initLocalVal retTy))
      hpure.2.2.2.1 hfreshArgs hexArgTys hfn1 hpop1 hbb1 hst1 hex1 hact1 hsim1
  obtain ⟨mem3, hstepStores, hact3, hsim3⟩ :=
    ndStepsTo_createFrame_storeArgs hpure.2.2.2.2.2 m0.toGlobalEnv frame2.locals
      pf.fn.args args argTys mem2 rLocs2 hArgTys hArgsLen hArgsOk hsome2 hact2 hsim2
  refine ⟨frame2, { m0 with mem := mem3 }, ?_, ?_⟩
  · unfold Machine.createFrame GlobalEnv.createFrame
    refine ndStepsTo_bind (a := (frame2, mem3)) ?_ (by dsimp only; exact ndStepsTo_pure _)
    refine ndStepsTo_bind hstepRet ?_
    refine ndStepsTo_bind (a := (frame2, mem2)) hstepArgs ?_
    dsimp only
    have hccNe : (pf.fn.calling_convention != pf.fn.calling_convention) = false := by
      cases pf.fn.calling_convention <;> rfl
    have hlenNe : (SpecList.len pf.fn.args != SpecList.len (args.zip argTys)) = false := by
      unfold SpecList.len
      have hz : (args.zip argTys).length = pf.fn.args.length := by
        rw [List.length_zip, hArgsFnLen, hArgTysLen, Nat.min_self]
      rw [hz]; exact bne_self_eq_false _
    refine ndStepsTo_of_run_eq ?_
      (ndStepsTo_bind (f := fun mem3 => pure (frame2, mem3)) hstepStores (ndStepsTo_pure _))
    rw [hccNe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [liftPanic_nd_bind_ret _ (specMap_indexAtM_of_get hretTy),
      liftPanic_nd_bind_ret _ (checkAbiCompatibility_self_of_scalarRoundTrip hRetRT)]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlenNe]
    rfl
  · refine ⟨frame2, rfl, rfl, hact3, hfn2, hpop2, hbb2, hst2, hex2, ?_⟩
    unfold initRegFrame
    rw [hretTy]
    dsimp only
    obtain ⟨hcs, _, h0, ha0, hl0, hd0, hal0, hallocs, hmap3⟩ := hsim3
    have hrsInit : LocalKeysSorted
        ((pf.fn.args.zip args).foldl (fun m (nm, v) => m.insertOnly nm (some v))
          (SpecMap.empty.insertOnly pf.fn.ret (initLocalVal retTy))) :=
      localKeysSorted_foldl_insertOnly_some (pf.fn.args.zip args)
        (localKeysSorted_insertOnly localKeysSorted_empty _ _)
    refine ⟨hcs, hrsInit, h0, ha0, hl0, hd0, hal0, hallocs, ?_⟩
    intro nm
    have hgetEq :
        ((pf.fn.args.zip args).foldl (fun m (nm, v) => m.insertOnly nm (some v)) rLocs2).get nm =
        ((pf.fn.args.zip args).foldl (fun m (nm, v) => m.insertOnly nm (some v))
          (SpecMap.empty.insertOnly pf.fn.ret (initLocalVal retTy))).get nm :=
      specMap_foldl_zip_insertOnly_some_get_agree pf.fn.args args rLocs2
        (SpecMap.empty.insertOnly pf.fn.ret (initLocalVal retTy)) hArgsFnLen hpres2 nm
    rw [← hgetEq]
    exact hmap3 nm

end

end LeanQbe.T.Frontend.MiniRustSpec
