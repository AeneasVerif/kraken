/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.BasicMemCodec

/-!
# Compositional `LangStepSig` WP & Local-Slot Simulation Invariants (`MiniRustSpec.RegToAeneasBase`)

Foundational weakest-precondition combinators and stack-slot invariants for the
`RegFrameState` → `MiniRust.Machine` operational simulation (`<= std3`, total correctness):
- **`LangDirectWp` & `aeneasReach_of_langDirectWp`**: compositional direct WP over
  `ITree (LangStepSig (BasicMem X86_64))` bridging `Thread.stepLang`, `expandNonAtomic`,
  and `stepUntilYield` into `AeneasMachineReach`.
- **`PrefixPreserved`, `LocalSlotSim`, `EvalValWf`, `ArbMachineSim`, `ArgTriplesOk`**:
  pre-call allocation-prefix and frame-local stack-slot invariants.
- **Frame & Slot Helpers**: `LangDirectWp.bind`, stack-snoc frame lemmas,
  and `LocalSlotSim` allocation/deallocation/store preservation lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Tup Sym)

@[expose] public section

/-! ## 1. Direct `LangStepSig` Weakest Precondition & Simulation Invariants -/

/-- Direct total-correctness WP over `ITree (LangStepSig (BasicMem X86_64))` against
`SharedMem (BasicMem X86_64)` (when `active_accesses = []`), handling demonic stack-address
`pick`, split-step non-atomic loads/stores, stack deallocation, and `.endCall`. -/
def LangDirectWp {α : Type}
    (Post : α → SharedMem (BasicMem X86_64) → Prop)
    (Amr : Prop) :
    ITree (LangStepSig (BasicMem X86_64)) (Except TerminationInfo α) →
    SharedMem (BasicMem X86_64) → Prop
  | .ret (.ok a), sh => Post a sh
  | .ret (.error .Abort), _ => Amr
  | .ret (.error _), _ => False
  | .vis (.inl (.inl (.panic _))) _, _ => False
  | .vis (.inl (.inl (.write _ _))) _, _ => False
  | .vis (.inl (.inl (.pick _ _ _))) k, sh => ∀ x, LangDirectWp Post Amr (k x) sh
  | .vis (.inl (.inl (.predict _ _))) k, sh => ∃ x, LangDirectWp Post Amr (k x) sh
  | .vis (.inl (.inr _)) _, _ => False
  | .vis (.inr (.inr _)) _, _ => False
  | .vis (.inr (.inl (.allocate kind sz al))) k, sh =>
      Target.validSize X86_64 sz = true ∧
      ∀ (addr : Int), al.isAligned addr = true →
        let id : AllocId := ⟨Int.ofNat sh.mem.memory.allocations.length⟩
        let alloc : Allocation Unit Unit := {
          data := List.replicate sz.bytesNat .Uninit
          addr := addr
          align := al
          kind := kind
          live := true
          extra := ()
        }
        let ptr : ThinPointer BasicProv := ⟨addr, some (id, ())⟩
        let sh' : SharedMem (BasicMem X86_64) :=
          { sh with mem := { sh.mem with memory := ⟨sh.mem.memory.allocations ++ [alloc]⟩ } }
        LangDirectWp Post Amr (k ptr) sh'
  | .vis (.inr (.inl (.deallocate ptr kind sz al))) k, sh =>
      ∃ mem',
        (Memory.deallocate sh.mem.memory ptr kind sz al).run = .ret (.ok mem') ∧
        LangDirectWp Post Amr (k ()) { sh with mem := { sh.mem with memory := mem' } }
  | .vis (.inr (.inl (.store ptr bs al .None))) k, sh =>
      ∃ mem',
        (Memory.store sh.mem.memory ptr bs al).run = .ret (.ok mem') ∧
        (0 < bs.length → ptr.provenance.isSome = true) ∧
        let nextId :=
          if bs.length == 0 then sh.mem.next_access_id else sh.mem.next_access_id + 1
        LangDirectWp Post Amr (k ())
          { sh with mem := { sh.mem with memory := mem', next_access_id := nextId } }
  | .vis (.inr (.inl (.load ptr sz al .None))) k, sh =>
      ∃ bs mem',
        (Memory.load sh.mem.memory ptr sz al).run = .ret (.ok (bs, mem')) ∧
        (0 < sz.raw → ptr.provenance.isSome = true) ∧
        let nextId :=
          if sz.raw == 0 then sh.mem.next_access_id else sh.mem.next_access_id + 1
        LangDirectWp Post Amr (k bs)
          { sh with mem := { sh.mem with memory := mem', next_access_id := nextId } }
  | .vis (.inr (.inl (.endCall _))) k, sh =>
      LangDirectWp Post Amr (k ()) sh
  | .vis (.inr (.inl _)) _, _ => False

/-- Pre-call allocation prefix `[0, N0)` is preserved unchanged in `mm`. -/
def PrefixPreserved (N0 : Nat) (mm0 mm : BasicMem X86_64) : Prop :=
  ∃ (h0 : N0 ≤ mm0.allocations.length) (h1 : N0 ≤ mm.allocations.length),
    ∀ i (hi : i < N0),
      mm.allocations[i]'(Nat.lt_of_lt_of_le hi h1) =
        mm0.allocations[i]'(Nat.lt_of_lt_of_le hi h0)

/-- Invariant relating `RegFrameState.locals` (`rLocs`) to `StackFrame.locals` (`fLocs`)
and `BasicMem X86_64` (`mm`), with all callee local `AllocId`s `≥ N0`. -/
structure LocalSlotSim
    (fn : Function) (N0 : Nat)
    (rLocs : SpecMap LocalName (Option (Value BasicProv)))
    (fLocs : SpecMap LocalName (ThinPointer BasicProv))
    (mm : BasicMem X86_64) : Prop where
  n0_le : N0 ≤ mm.allocations.length
  rSorted : LocalKeysSorted rLocs
  fSorted : LocalKeysSorted fLocs
  hScalar : ∀ nm ty, fn.locals.get nm = some ty → ScalarRoundTrip ty
  dom_none : ∀ nm, rLocs.get nm = none ↔ fLocs.get nm = none
  slots :
    ∀ nm optV, rLocs.get nm = some optV →
      ∃ ty sz al k, ∃ (hk : k < mm.allocations.length),
        fn.locals.get nm = some ty ∧
        ty.layout? X86_64 = some (.Sized sz al) ∧
        N0 ≤ k ∧
        fLocs.get nm = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
        (mm.allocations[k]'hk).live = true ∧
        (mm.allocations[k]'hk).kind = .Stack ∧
        (mm.allocations[k]'hk).align = al ∧
        al.isAligned (mm.allocations[k]'hk).addr = true ∧
        (mm.allocations[k]'hk).data.length = sz.raw ∧
        (Ty.decode X86_64 (Prov := BasicProv) ty (mm.allocations[k]'hk).data).run = .ret optV ∧
        (∀ v, optV = some v → ScalarValOk ty v)
  disjoint :
    ∀ nm1 nm2 ptr1 ptr2,
      fLocs.get nm1 = some ptr1 →
      fLocs.get nm2 = some ptr2 →
      nm1 ≠ nm2 →
      ptr1.provenance ≠ ptr2.provenance

/-- Well-formedness invariant on `(Value BasicProv, Ty)` pairs produced by `regEvalVal`
on expressions accepted by `inferCoreExprTy`. -/
def EvalValWf : Value BasicProv → Ty → Prop
  | .Int x, .Int it =>
      (it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8) ∧
      it.canRepresent x = true
  | .Bool _, .Bool => True
  | .Tuple [], ty => ty = MiniRust.unitTy
  | .Ptr p, .Ptr pt =>
      pt = .Raw .None ∧ p.metadata = none ∧
      SpecInt.inBounds p.thin_pointer.addr .Unsigned (Size.fromBytesConst 8) = true
  | _, _ => False

/-- Full simulation invariant between `RegFrameState` and a running single-threaded
`Machine (BasicMem X86_64)` executing `pf.fn` on top of `callers ++ [callerFr]`. -/
structure ArbMachineSim
    (pf : ParsedFn)
    (m0 : Machine (BasicMem X86_64))
    (callers : List (StackFrame (BasicMem X86_64)))
    (callerFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (nextBb : BbName)
    (callerRetPtr : ThinPointer BasicProv)
    (stR : RegFrameState)
    (m : Machine (BasicMem X86_64))
    (calleeFr : StackFrame (BasicMem X86_64)) : Prop where
  threads_eq :
    m.threads = [{ stack := (callers ++ [callerFr]) ++ [calleeFr],
                   state := .Enabled, unwind_payloads := up }]
  pending_eq : m.pending = [none]
  active_empty : m.mem.active_accesses = []
  env_eq : m.toGlobalEnv = m0.toGlobalEnv
  locks_eq : m.locks = m0.locks
  func_eq : calleeFr.func = pf.fn
  pop_eq : calleeFr.stack_pop_action = .BackToCaller (some nextBb) none callerRetPtr
  bb_eq : calleeFr.next_block = stR.bb
  stmt_eq : calleeFr.next_stmt = Int.ofNat stR.stmtIdx
  stmt_le : ∀ blk, pf.fn.blocks.get stR.bb = some blk → stR.stmtIdx ≤ blk.statements.length
  prefix_ok : PrefixPreserved m0.mem.memory.allocations.length m0.mem.memory m.mem.memory
  locals_ok :
    LocalSlotSim pf.fn m0.mem.memory.allocations.length stR.locals calleeFr.locals m.mem.memory

/-- Pointwise typing and scalar-validity witness across `(fn.args, args, argTys)`. -/
inductive ArgTriplesOk (fn : Function) :
    List LocalName → List (Value BasicProv) → List Ty → Prop where
  | nil : ArgTriplesOk fn [] [] []
  | cons {nm : LocalName} {v : Value BasicProv} {ty : Ty}
      {nms : List LocalName} {vs : List (Value BasicProv)} {tys : List Ty} :
      fn.locals.get nm = some ty →
      ScalarRoundTrip ty →
      ScalarValOk ty v →
      ArgTriplesOk fn nms vs tys →
      ArgTriplesOk fn (nm :: nms) (v :: vs) (ty :: tys)

end

public section

/-! ## 2. Single-Thread `stepUntilYield` & `expandNonAtomic` Bridge -/

theorem LangDirectWp.bind {α β : Type}
    {Post : β → SharedMem (BasicMem X86_64) → Prop} {Amr : Prop}
    {m : LangStepM (BasicMem X86_64) α}
    {f : α → LangStepM (BasicMem X86_64) β}
    {sh : SharedMem (BasicMem X86_64)}
    (hm : LangDirectWp (fun a sh1 => LangDirectWp Post Amr (f a).run sh1) Amr m.run sh) :
    LangDirectWp Post Amr (m >>= f).run sh := by
  change LangDirectWp Post Amr (ITree.bind m.run (ExceptT.bindCont f)) sh
  generalize m.run = t at hm ⊢
  induction t generalizing sh with
  | ret r =>
      cases r with
      | ok a => exact hm
      | error e =>
          cases e with
          | Abort => exact hm
          | _ => exact False.elim hm
  | vis q k ih =>
      rcases q with ⟨mq | cq⟩ | ⟨memq | castq⟩
      · cases mq with
        | panic _ => exact False.elim hm
        | write _ _ => exact False.elim hm
        | pick _ _ _ => exact fun x => ih x (hm x)
        | predict _ _ => rcases hm with ⟨x, hx⟩; exact ⟨x, ih x hx⟩
      · exact False.elim hm
      · cases memq with
        | allocate kind sz al =>
            exact ⟨hm.1, fun addr hal => ih _ (hm.2 addr hal)⟩
        | deallocate ptr kind sz al =>
            rcases hm with ⟨mem', hmem, hk⟩
            exact ⟨mem', hmem, ih () hk⟩
        | store ptr bs al atom =>
            cases atom with
            | Atomic => exact False.elim hm
            | None =>
                rcases hm with ⟨mem', hmem, hp, hk⟩
                exact ⟨mem', hmem, hp, ih () hk⟩
        | load ptr sz al atom =>
            cases atom with
            | Atomic => exact False.elim hm
            | None =>
                rcases hm with ⟨bs, mem', hmem, hp, hk⟩
                exact ⟨bs, mem', hmem, hp, ih bs hk⟩
        | endCall _ => exact ih () hm
        | _ => exact False.elim hm
      · exact False.elim hm

private theorem machineStepWp_single
    {Next : Machine (BasicMem X86_64) → Prop}
    {AbortPost : BasicMem X86_64 → Prop}
    {m : Machine (BasicMem X86_64)}
    {th : Thread (BasicMem X86_64)}
    {pendOpt : Option (PendingStep (BasicMem X86_64))}
    (hth : m.threads = [th])
    (hen : th.state = .Enabled)
    (hpend : m.pending = [pendOpt])
    (hwp : SpecTreeWp
      (fun
        | .ok (outcome, sh1, pool1) =>
            Next (commitStepOutcome m.toGlobalEnv outcome sh1 pool1)
        | .error .Abort => AbortPost m.mem.memory
        | .error _ => False)
      (stepUntilYield
        (pendOpt.getD (expandNonAtomic (th.stepLang m.toGlobalEnv).run))
        ⟨m.mem, m.intptrcast⟩
        { threads := [th], pending := [pendOpt], active_thread := 0, locks := m.locks })) :
    MachineStepWp Next AbortPost m := by
  unfold MachineStepWp
  obtain ⟨pred, hpred, hrun⟩ := machine_step_singleThread_run m th hth hen
  rw [hrun]
  rintro ⟨tid, htid⟩
  have hx0 : tid = 0 :=
    pick_unique_tid_zero m.threads th hth tid (by
      have hp := (hpred tid).symm.trans htid
      cases hg : SpecList.get? m.threads tid <;> rw [hg] at hp <;> exact hp)
  dsimp only [Machine.toGlobalEnv, Machine.toSchedulerPool]
  rw [hx0, hpend, hth]
  cases pendOpt with
  | some tr =>
      rw [liftPanic_nd_bind_ret _ (rfl : SpecList.indexAtM [some tr] 0 = .ret (some tr))]
      dsimp only [Option.getD] at hwp
      rw [exceptT_pure_bind, exceptT_bind_run]
      refine SpecTreeWp.bind.mpr (SpecTreeWp.mono ?_ hwp)
      intro r hr; cases r with
      | error e => cases e <;> exact hr
      | ok _ => exact hr
  | none =>
      rw [liftPanic_nd_bind_ret _
          (rfl : SpecList.indexAtM [none (α := PendingStep (BasicMem X86_64))] 0 = .ret none),
        liftPanic_nd_bind_ret _ (rfl : SpecList.indexAtM [th] 0 = .ret th)]
      dsimp only [Option.getD] at hwp
      rw [exceptT_pure_bind, exceptT_bind_run]
      refine SpecTreeWp.bind.mpr (SpecTreeWp.mono ?_ hwp)
      intro r hr; cases r with
      | error e => cases e <;> exact hr
      | ok _ => exact hr

private theorem stepUntilYield_allocate_wp
    {Q : Except TerminationInfo
      ((Thread (BasicMem X86_64) ⊕ PendingStep (BasicMem X86_64)) ×
        SharedMem (BasicMem X86_64) × SchedulerPool (BasicMem X86_64)) → Prop}
    (kind : AllocationKind) (sz : Size) (al : Align)
    (k : ThinPointer BasicProv → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (sh : SharedMem (BasicMem X86_64))
    (pool : SchedulerPool (BasicMem X86_64))
    (hvs : Target.validSize X86_64 sz = true)
    (hk : ∀ (addr : Int), al.isAligned addr = true →
      let id : AllocId := ⟨Int.ofNat sh.mem.memory.allocations.length⟩
      let alloc : Allocation Unit Unit := {
        data := List.replicate sz.bytesNat .Uninit
        addr := addr, align := al, kind := kind, live := true, extra := ()
      }
      SpecTreeWp Q
        (stepUntilYield (expandNonAtomic (k ⟨addr, some (id, ())⟩))
          { sh with mem := { sh.mem with memory := ⟨sh.mem.memory.allocations ++ [alloc]⟩ } }
          pool)) :
    SpecTreeWp Q
      (stepUntilYield (expandNonAtomic
        (ITree.vis (E := LangStepSig (BasicMem X86_64))
          (.inr (.inl (MemReq.allocate kind sz al))) k))
        sh pool) := by
  rw [expandNonAtomic_allocate, stepUntilYield_vis_inr]
  change SpecTreeWp Q
    (ITree.bind
      (ITree.bind
        (ITree.bind (sh.mem.memory.allocate kind sz al () ()).run _) _) _)
  unfold BasicMemory.allocate
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  rw [hvs]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [ITree.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure, ITree.pure,
    MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    Functor.map, Function.comp]
  intro x
  exact hk x.val (alloc_pick_isAligned x.property)

private theorem stepUntilYield_expand_wp
    {Stop : Machine (BasicMem X86_64) → Prop}
    {Post : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (baseM : Machine (BasicMem X86_64))
    (th : Thread (BasicMem X86_64))
    (hen : th.state = .Enabled)
    (hPost : ∀ th1 sh1, Post th1 sh1 → sh1.mem.active_accesses = [] →
      AeneasMachineReach Stop (fun _ => Amr)
        { baseM with mem := sh1.mem, intptrcast := sh1.intptrcast,
                     threads := [th1], pending := [none], active_thread := 0 }) :
    ∀ (t : ITree (LangStepSig (BasicMem X86_64))
        (Except TerminationInfo (Thread (BasicMem X86_64))))
      (sh : SharedMem (BasicMem X86_64))
      (pendOpt : Option (PendingStep (BasicMem X86_64))),
      sh.mem.active_accesses = [] →
      LangDirectWp Post Amr t sh →
      SpecTreeWp
        (fun
          | .ok (outcome, sh1, pool1) =>
              AeneasMachineReach Stop (fun _ => Amr)
                (commitStepOutcome baseM.toGlobalEnv outcome sh1 pool1)
          | .error .Abort => Amr
          | .error _ => False)
        (stepUntilYield (expandNonAtomic t) sh
          { threads := [th], pending := [pendOpt], active_thread := 0, locks := baseM.locks }) := by
  intro t
  induction t with
  | ret r =>
      intro sh pendOpt hact hwp
      cases r with
      | ok th1 =>
          have hgoal := hPost th1 sh hwp hact
          cases baseM; exact hgoal
      | error e =>
          cases e with
          | Abort => exact hwp
          | _ => exact False.elim hwp
  | vis q k ih =>
      intro sh pendOpt hact hwp
      rcases q with ⟨mq | cq⟩ | ⟨memq | castq⟩
      · cases mq with
        | panic _ => exact False.elim hwp
        | write _ _ => exact False.elim hwp
        | pick _ _ _ => exact fun x => ih x sh pendOpt hact (hwp x)
        | predict _ _ =>
            rcases hwp with ⟨x, hx⟩
            exact ⟨x, ih x sh pendOpt hact hx⟩
      · exact False.elim hwp
      · cases memq with
        | allocate kind sz al =>
            rcases hwp with ⟨hvs, hk⟩
            exact stepUntilYield_allocate_wp kind sz al k sh _ hvs
              (fun addr hal => ih _ _ pendOpt hact (hk addr hal))
        | deallocate ptr kind sz al =>
            rcases hwp with ⟨mem', hde, hk⟩
            rw [stepUntilYield_expand_dealloc ptr kind sz al k sh _ hact hde]
            exact ih () _ pendOpt hact hk
        | endCall fe =>
            rw [stepUntilYield_expand_endCall fe k sh _]
            exact ih () sh pendOpt hact hwp
        | store ptr bs al atom =>
            cases atom with
            | Atomic => exact False.elim hwp
            | None =>
                rcases hwp with ⟨mem', hst, hprov, hk⟩
                cases hz : (bs.length == 0) with
                | true =>
                    rw [hz] at hk
                    rw [stepUntilYield_expand_store_zero ptr bs ⟨bs.length⟩ al k sh _ rfl hz hst]
                    exact ih () _ pendOpt hact hk
                | false =>
                    rw [hz] at hk
                    have hpos : 0 < bs.length := Nat.pos_of_ne_zero (by simpa using hz)
                    have hp := hprov hpos
                    cases hpr : ptr.provenance with
                    | none => rw [hpr] at hp; cases hp
                    | some prov =>
                        rw [stepUntilYield_expand_store_pos ptr bs ⟨bs.length⟩ al k sh _
                          hact rfl hz hpr hst]
                        apply AeneasMachineReach.step
                        let trEnd := mkEndAccessStep sh.mem.next_access_id (expandNonAtomic (k ()))
                        apply machineStepWp_single (th := th) (pendOpt := some trEnd) rfl hen rfl
                        dsimp only [Option.getD, commitStepOutcome, Machine.toGlobalEnv]
                        rw [stepUntilYield_endAccess_singleton]
                        exact ih () _ (some trEnd) rfl (by simpa [hact] using hk)
        | load ptr sz al atom =>
            cases atom with
            | Atomic => exact False.elim hwp
            | None =>
                rcases hwp with ⟨bs, mem', hld, hprov, hk⟩
                cases hz : sz.isZero with
                | true =>
                    have hraw : (sz.raw == 0) = true := hz
                    rw [hraw] at hk
                    rw [stepUntilYield_expand_load_zero ptr sz al k sh _ hz hld]
                    exact ih bs _ pendOpt hact hk
                | false =>
                    have hraw : (sz.raw == 0) = false := hz
                    rw [hraw] at hk
                    have hpos : 0 < sz.raw := Nat.pos_of_ne_zero (by simpa using hraw)
                    have hp := hprov hpos
                    cases hpr : ptr.provenance with
                    | none => rw [hpr] at hp; cases hp
                    | some prov =>
                        rw [stepUntilYield_expand_load_pos ptr sz al k sh _ hact hz hpr hld]
                        apply AeneasMachineReach.step
                        let trEnd := mkEndAccessStep sh.mem.next_access_id (expandNonAtomic (k bs))
                        apply machineStepWp_single (th := th) (pendOpt := some trEnd) rfl hen rfl
                        dsimp only [Option.getD, commitStepOutcome, Machine.toGlobalEnv]
                        rw [stepUntilYield_endAccess_singleton]
                        exact ih bs _ (some trEnd) rfl (by simpa [hact] using hk)
        | _ => exact False.elim hwp
      · exact False.elim hwp

/-- Execute a complete `Thread.stepLang` tree (including arbitrarily many split-step non-atomic
loads/stores and stack allocations/deallocations) into `AeneasMachineReach`. -/
theorem aeneasReach_of_langDirectWp
    {Stop : Machine (BasicMem X86_64) → Prop}
    {Amr : Prop}
    {m : Machine (BasicMem X86_64)}
    {th : Thread (BasicMem X86_64)}
    (hth : m.threads = [th])
    (hen : th.state = .Enabled)
    (hpend : m.pending = [none])
    (hact : m.mem.active_accesses = [])
    (hwp : LangDirectWp
      (fun th1 sh1 =>
        AeneasMachineReach Stop (fun _ => Amr)
          { m with mem := sh1.mem, intptrcast := sh1.intptrcast,
                   threads := [th1], pending := [none], active_thread := 0 })
      Amr
      (th.stepLang m.toGlobalEnv).run
      ⟨m.mem, m.intptrcast⟩) :
    AeneasMachineReach Stop (fun _ => Amr) m := by
  apply AeneasMachineReach.step
  apply machineStepWp_single hth hen hpend
  exact stepUntilYield_expand_wp m th hen (fun _ _ hp _ => hp)
    (th.stepLang m.toGlobalEnv).run ⟨m.mem, m.intptrcast⟩ none hact hwp

/-! ## 3. Stack-List, `PrefixPreserved`, `LocalSlotSim` & Scalar `BEq` Helpers -/

theorem list_getLast?_snoc {α : Type} :
    ∀ (pre : List α) (x : α), (pre ++ [x]).getLast? = some x
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: tl, x => list_getLast?_snoc (b :: tl) x

theorem list_dropLast_snoc {α : Type} :
    ∀ (pre : List α) (x : α), (pre ++ [x]).dropLast = pre
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: tl, x => congrArg (a :: ·) (list_dropLast_snoc (b :: tl) x)

private theorem list_getElem?_snoc_len {α : Type} :
    ∀ (pre : List α) (x : α), (pre ++ [x])[pre.length]? = some x
  | [], _ => rfl
  | _ :: tl, x => list_getElem?_snoc_len tl x

private theorem list_set_snoc_len {α : Type} :
    ∀ (pre : List α) (x y : α), (pre ++ [x]).set pre.length y = pre ++ [y]
  | [], _, _ => rfl
  | a :: tl, x, y => congrArg (a :: ·) (list_set_snoc_len tl x y)

theorem curFrame_snoc (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv)) :
    ({ stack := pre ++ [fr], state := st, unwind_payloads := up } :
      Thread (BasicMem X86_64)).curFrame = .ret fr := by
  unfold Thread.curFrame SpecList.last
  rw [list_getLast?_snoc]; rfl

theorem mutateCurFrame_snoc_panic {O : Type}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (f : StackFrame (BasicMem X86_64) → PanicM (O × StackFrame (BasicMem X86_64)))
    {out : O} {fr' : StackFrame (BasicMem X86_64)}
    (hf : f fr = .ret (out, fr')) :
    ({ stack := pre ++ [fr], state := st, unwind_payloads := up } :
      Thread (BasicMem X86_64)).mutateCurFrame (m := PanicM) f =
      .ret (out, { stack := pre ++ [fr'], state := st, unwind_payloads := up }) := by
  unfold Thread.mutateCurFrame SpecList.mutateAtM SpecList.indexAtM assertM Option.unwrapM
    SpecList.len
  have hne : (pre ++ [fr]).isEmpty = false := by cases pre <;> rfl
  have hlen : Int.ofNat (pre ++ [fr]).length - 1 = Int.ofNat pre.length := by
    rw [List.length_append]; simp only [List.length_singleton, Int.ofNat_eq_natCast]; omega
  have hnn : decide (Int.ofNat pre.length ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have hto : (Int.ofNat pre.length).toNat = pre.length := rfl
  rw [hne, hlen]
  simp only [Bool.false_eq_true, ↓reduceIte, hnn, hto, list_getElem?_snoc_len]
  change ITree.bind (ITree.bind (f fr) _) _ = _
  rw [hf]
  dsimp only [ITree.bind]
  rw [list_set_snoc_len]; rfl

theorem jumpToBlock_snoc
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv)) (b : BbName) :
    ({ stack := pre ++ [fr], state := st, unwind_payloads := up } :
      Thread (BasicMem X86_64)).jumpToBlock b =
      .ret { stack := pre ++ [fr.jumpToBlock b], state := st, unwind_payloads := up } := by
  unfold Thread.jumpToBlock
  dsimp only [Bind.bind, Pure.pure]
  rw [mutateCurFrame_snoc_panic pre fr st up _ rfl]; rfl

theorem mutateCurFrame_snoc_lang {O : Type}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (f : StackFrame (BasicMem X86_64) →
      LangStepM (BasicMem X86_64) (O × StackFrame (BasicMem X86_64))) :
    (({ stack := pre ++ [fr], state := st, unwind_payloads := up } :
      Thread (BasicMem X86_64)).mutateCurFrame (m := LangStepM (BasicMem X86_64)) f).run =
      (do
        let (out, fr') ← f fr
        pure (out, ({ stack := pre ++ [fr'], state := st, unwind_payloads := up } :
          Thread (BasicMem X86_64)))).run := by
  unfold Thread.mutateCurFrame SpecList.mutateAtM SpecList.indexAtM assertM Option.unwrapM
    SpecList.len
  have hne : (pre ++ [fr]).isEmpty = false := by cases pre <;> rfl
  have hlen : Int.ofNat (pre ++ [fr]).length - 1 = Int.ofNat pre.length := by
    rw [List.length_append]; simp only [List.length_singleton, Int.ofNat_eq_natCast]; omega
  have hnn : decide (Int.ofNat pre.length ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have hto : (Int.ofNat pre.length).toNat = pre.length := rfl
  rw [hne, hlen]
  simp only [Bool.false_eq_true, ↓reduceIte, hnn, hto, list_getElem?_snoc_len]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Pure.pure, ITree.pure, ITree.bind]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont, ExceptT.pure]
  rw [ITree.bind_assoc]
  congr 1
  funext r
  rcases r with _ | ⟨_, _⟩
  · rfl
  · dsimp only [ExceptT.bindCont, ITree.bind]
    rw [list_set_snoc_len]; rfl

theorem prefixPreserved_refl (mm0 : BasicMem X86_64) :
    PrefixPreserved mm0.allocations.length mm0 mm0 :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

private theorem prefixPreserved_push {N0 : Nat} {mm0 mm : BasicMem X86_64}
    (hpre : PrefixPreserved N0 mm0 mm) (alloc : Allocation Unit Unit) :
    PrefixPreserved N0 mm0 ⟨mm.allocations ++ [alloc]⟩ := by
  rcases hpre with ⟨h0, h1, heq⟩
  refine ⟨h0, by rw [List.length_append]; omega, fun i hi => ?_⟩
  have hilt : i < mm.allocations.length := Nat.lt_of_lt_of_le hi h1
  rw [List.getElem_append_left hilt]
  exact heq i hi

private theorem prefixPreserved_set {N0 k : Nat} {mm0 mm : BasicMem X86_64}
    (hpre : PrefixPreserved N0 mm0 mm) (hkN : N0 ≤ k)
    (alloc : Allocation Unit Unit) :
    PrefixPreserved N0 mm0 ⟨mm.allocations.set k alloc⟩ := by
  rcases hpre with ⟨h0, h1, heq⟩
  refine ⟨h0, by rw [List.length_set]; exact h1, fun i hi => ?_⟩
  rw [List.getElem_set_ne (by omega)]
  exact heq i hi

theorem layout_of_scalarRoundTrip {ty : Ty} {sz : Size} {al : Align}
    (hrt : ScalarRoundTrip ty) (hlay : ty.layout? X86_64 = some (.Sized sz al)) :
    ty.layout X86_64 = .ret (.Sized sz al) ∧ Target.validSize X86_64 sz = true := by
  rcases hrt.2 with ⟨sz', al', hlay', hlayM, _, _, hvs, _⟩
  rw [hlay] at hlay'
  injection hlay' with heq
  cases heq
  exact ⟨hlayM, hvs⟩

theorem scalarValOk_of_initLocalVal {ty : Ty} (hrt : ScalarRoundTrip ty)
    {v : Value BasicProv} (hv : initLocalVal ty = some v) :
    ScalarValOk ty v := by
  unfold initLocalVal at hv
  split at hv
  · rename_i heq
    cases hv
    rcases hrt.2 with ⟨_, _, _, _, _, _, _, hbeq, _⟩
    have hty : MiniRust.unitTy = ty := (hbeq MiniRust.unitTy).mp heq
    subst hty
    rfl
  · cases hv

theorem ty_beq_unit_right {t1 : Ty} (h : (t1 == MiniRust.unitTy) = true) :
    t1 = MiniRust.unitTy := by
  change MiniRust.Ty.beq t1 MiniRust.unitTy = true at h
  unfold MiniRust.unitTy at h ⊢
  cases t1 with
  | Tuple fs hd uf =>
      unfold MiniRust.Ty.beq at h
      cases fs with
      | cons _ _ => unfold MiniRust.Ty.beqFields at h; cases h
      | nil =>
          unfold MiniRust.Ty.beqFields at h
          cases uf with
          | some _ => unfold MiniRust.Ty.beqOpt at h; simp at h
          | none =>
              unfold MiniRust.Ty.beqOpt at h
              rcases hd with ⟨⟨sz⟩, ⟨al⟩, pa⟩
              cases pa with
              | some p =>
                  have hf : (({ «end» := ⟨sz⟩, align := ⟨al⟩, packed_align := some p } :
                      TupleHeadLayout) == ⟨Size.ZERO, Align.ONE, none⟩) =
                      ((sz == 0 && al == 0) && false) := rfl
                  rw [hf] at h; simp at h
              | none =>
                  have he : (({ «end» := ⟨sz⟩, align := ⟨al⟩, packed_align := none } :
                      TupleHeadLayout) == ⟨Size.ZERO, Align.ONE, none⟩) =
                      ((sz == 0 && al == 0) && true) := rfl
                  rw [he] at h
                  simp only [Bool.true_and, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
                  rcases h with ⟨rfl, rfl⟩
                  rfl
  | _ => unfold MiniRust.Ty.beq at h; cases h

theorem ty_beq_right_of_scalarRoundTrip {t1 ty : Ty}
    (hrt : ScalarRoundTrip ty) (h : (t1 == ty) = true) : t1 = ty := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · change MiniRust.Ty.beq t1 (.Int u64IntTy) = true at h
    cases t1 with
    | Int it1 =>
        unfold MiniRust.Ty.beq at h
        exact congrArg Ty.Int ((intType_beq_iff it1 _).mp h)
    | _ => unfold MiniRust.Ty.beq at h; cases h
  · change MiniRust.Ty.beq t1 (.Int u8IntTy) = true at h
    cases t1 with
    | Int it1 =>
        unfold MiniRust.Ty.beq at h
        exact congrArg Ty.Int ((intType_beq_iff it1 _).mp h)
    | _ => unfold MiniRust.Ty.beq at h; cases h
  · change MiniRust.Ty.beq t1 .Bool = true at h
    cases t1 with
    | Bool => rfl
    | _ => unfold MiniRust.Ty.beq at h; cases h
  · exact ty_beq_unit_right h

theorem localSlotSim_congr_rLocs
    {fn : Function} {N0 : Nat}
    {rLocs rLocs' : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hsort : LocalKeysSorted rLocs')
    (hget : ∀ nm, rLocs'.get nm = rLocs.get nm) :
    LocalSlotSim fn N0 rLocs' fLocs mm where
  n0_le := hsim.n0_le
  rSorted := hsort
  fSorted := hsim.fSorted
  hScalar := hsim.hScalar
  dom_none := fun nm => by rw [hget nm]; exact hsim.dom_none nm
  slots := fun nm optV h => by rw [hget nm] at h; exact hsim.slots nm optV h
  disjoint := hsim.disjoint

theorem localSlotSim_remove_none
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    {nm : LocalName} (hrNone : rLocs.get nm = none) :
    (fLocs.remove nm).1 = none ∧
    LocalSlotSim fn N0 (rLocs.remove nm).2 (fLocs.remove nm).2 mm := by
  have hfNone : fLocs.get nm = none := (hsim.dom_none nm).mp hrNone
  refine ⟨(specMap_remove_fst_eq_get hsim.fSorted nm).trans hfNone, ?_⟩
  refine {
    n0_le := hsim.n0_le
    rSorted := localKeysSorted_remove hsim.rSorted nm
    fSorted := localKeysSorted_remove hsim.fSorted nm
    hScalar := hsim.hScalar
    dom_none := fun nm' => by
      by_cases hne : nm' = nm
      · subst hne
        simp [specMap_get_remove_self hsim.rSorted, specMap_get_remove_self hsim.fSorted]
      · rw [specMap_get_remove_ne hsim.rSorted hne, specMap_get_remove_ne hsim.fSorted hne]
        exact hsim.dom_none nm'
    slots := fun nm' optV hr => by
      by_cases hne : nm' = nm
      · subst hne; rw [specMap_get_remove_self hsim.rSorted] at hr; cases hr
      · rw [specMap_get_remove_ne hsim.rSorted hne] at hr
        obtain ⟨ty, sz, al, k, hk, h1, h2, h3, hf, h4, h5, h6, h7, h8, h9, h10⟩ :=
          hsim.slots nm' optV hr
        refine ⟨ty, sz, al, k, hk, h1, h2, h3, ?_, h4, h5, h6, h7, h8, h9, h10⟩
        rw [specMap_get_remove_ne hsim.fSorted hne]; exact hf
    disjoint := fun nm1 nm2 p1 p2 hp1 hp2 hne =>
      hsim.disjoint nm1 nm2 p1 p2
        (specMap_get_remove_sub hsim.fSorted nm nm1 p1 hp1)
        (specMap_get_remove_sub hsim.fSorted nm nm2 p2 hp2) hne
  }

theorem localSlotSim_remove_some
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hpre : PrefixPreserved N0 mm0 mm)
    {nm : LocalName} {optV : Option (Value BasicProv)}
    (hrSome : rLocs.get nm = some optV) :
    ∃ ty sz al ptr mm',
      fn.locals.get nm = some ty ∧
      ty.layout X86_64 = .ret (.Sized sz al) ∧
      (fLocs.remove nm).1 = some ptr ∧
      (Memory.deallocate mm ptr .Stack sz al).run = .ret (.ok mm') ∧
      PrefixPreserved N0 mm0 mm' ∧
      LocalSlotSim fn N0 (rLocs.remove nm).2 (fLocs.remove nm).2 mm' := by
  obtain ⟨ty, sz, al, k, hk, hty, hlay, hkN, hfGet, hlive, hkind, halEq, halAl, hlen, _, _⟩ :=
    hsim.slots nm optV hrSome
  have hrt := hsim.hScalar nm ty hty
  obtain ⟨hlayM, _⟩ := layout_of_scalarRoundTrip hrt hlay
  let ptr : ThinPointer BasicProv := ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
  let mm' : BasicMem X86_64 := ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩
  have hde := basicMem_memDealloc_at_slot hk hlive hkind hlen halEq
  refine ⟨ty, sz, al, ptr, mm', hty, hlayM,
    (specMap_remove_fst_eq_get hsim.fSorted nm).trans hfGet,
    hde, prefixPreserved_set hpre hkN _, ?_⟩
  refine {
    n0_le := by show N0 ≤ (mm.allocations.set k _).length; rw [List.length_set]; exact hsim.n0_le
    rSorted := localKeysSorted_remove hsim.rSorted nm
    fSorted := localKeysSorted_remove hsim.fSorted nm
    hScalar := hsim.hScalar
    dom_none := fun nm' => by
      by_cases hne : nm' = nm
      · subst hne
        simp [specMap_get_remove_self hsim.rSorted, specMap_get_remove_self hsim.fSorted]
      · rw [specMap_get_remove_ne hsim.rSorted hne, specMap_get_remove_ne hsim.fSorted hne]
        exact hsim.dom_none nm'
    slots := fun nm' optV' hr' => by
      by_cases hne : nm' = nm
      · subst hne; rw [specMap_get_remove_self hsim.rSorted] at hr'; cases hr'
      · rw [specMap_get_remove_ne hsim.rSorted hne] at hr'
        obtain ⟨ty', sz', al', k', hk', h1, h2, h3, hf', h4, h5, h6, h7, h8, h9, h10⟩ :=
          hsim.slots nm' optV' hr'
        have hkNe : k' ≠ k := by
          intro heq; subst heq
          exact hsim.disjoint nm' nm _ _ hf' hfGet hne rfl
        have hk'2 : k' < mm'.allocations.length := by
          show k' < (mm.allocations.set k _).length; rw [List.length_set]; exact hk'
        have haEq : mm'.allocations[k']'hk'2 = mm.allocations[k']'hk' :=
          List.getElem_set_ne hkNe.symm hk'2
        refine ⟨ty', sz', al', k', hk'2, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h10⟩
        · rw [specMap_get_remove_ne hsim.fSorted hne, haEq]; exact hf'
        · rw [haEq]; exact h4
        · rw [haEq]; exact h5
        · rw [haEq]; exact h6
        · rw [haEq]; exact h7
        · rw [haEq]; exact h8
        · rw [haEq]; exact h9
    disjoint := fun nm1 nm2 p1 p2 hp1 hp2 hne =>
      hsim.disjoint nm1 nm2 p1 p2
        (specMap_get_remove_sub hsim.fSorted nm nm1 p1 hp1)
        (specMap_get_remove_sub hsim.fSorted nm nm2 p2 hp2) hne
  }

theorem localSlotSim_alloc_fresh
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hpre : PrefixPreserved N0 mm0 mm)
    {nm : LocalName} {ty : Ty} {sz : Size} {al : Align} {addr : Int}
    (hty : fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hal : al.isAligned addr = true) :
    let id : AllocId := ⟨Int.ofNat mm.allocations.length⟩
    let alloc : Allocation Unit Unit := {
      data := List.replicate sz.bytesNat .Uninit
      addr := addr, align := al, kind := .Stack, live := true, extra := ()
    }
    let ptr : ThinPointer BasicProv := ⟨addr, some (id, ())⟩
    let mm' : BasicMem X86_64 := ⟨mm.allocations ++ [alloc]⟩
    PrefixPreserved N0 mm0 mm' ∧
    LocalSlotSim fn N0 (rLocs.insertOnly nm (initLocalVal ty))
      (fLocs.insertOnly nm ptr) mm' := by
  intro id alloc ptr mm'
  have hrt := hsim.hScalar nm ty hty
  refine ⟨prefixPreserved_push hpre alloc, ?_⟩
  have hkNew : mm.allocations.length < mm'.allocations.length := by
    show mm.allocations.length < (mm.allocations ++ [alloc]).length
    rw [List.length_append]; simp
  have haNew : mm'.allocations[mm.allocations.length]'hkNew = alloc :=
    list_getElem?_snoc_len mm.allocations alloc |> Option.some.inj ∘
      ((List.getElem?_eq_getElem hkNew).symm.trans ·)
  refine {
    n0_le := Nat.le_trans hsim.n0_le (Nat.le_of_lt hkNew)
    rSorted := localKeysSorted_insertOnly hsim.rSorted nm (initLocalVal ty)
    fSorted := localKeysSorted_insertOnly hsim.fSorted nm ptr
    hScalar := hsim.hScalar
    dom_none := fun nm' => by
      by_cases hne : nm' = nm
      · subst hne
        simp [specMap_get_insertOnly_eq]
      · rw [specMap_get_insertOnly_ne _ hne, specMap_get_insertOnly_ne _ hne]
        exact hsim.dom_none nm'
    slots := fun nm' optV hr' => by
      by_cases hne : nm' = nm
      · subst hne
        rw [specMap_get_insertOnly_eq] at hr'
        cases hr'
        rcases hrt.2 with ⟨sz', al', hlay', _, _, _, _, _, _, _, hdecU⟩
        rw [hlay] at hlay'; injection hlay' with heq; cases heq
        refine ⟨ty, sz, al, mm.allocations.length, hkNew, hty, hlay, hsim.n0_le,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v hv => scalarValOk_of_initLocalVal hrt hv⟩
        · rw [specMap_get_insertOnly_eq, haNew]
        · rw [haNew]
        · rw [haNew]
        · rw [haNew]
        · rw [haNew]; exact hal
        · rw [haNew]; simp [alloc, Size.bytesNat]
        · rw [haNew]; exact hdecU
      · rw [specMap_get_insertOnly_ne _ hne] at hr'
        obtain ⟨ty', sz', al', k', hk', h1, h2, h3, hf', h4, h5, h6, h7, h8, h9, h10⟩ :=
          hsim.slots nm' optV hr'
        have hk'2 : k' < mm'.allocations.length := Nat.lt_trans hk' hkNew
        have haOld : mm'.allocations[k']'hk'2 = mm.allocations[k']'hk' :=
          List.getElem_append_left hk'
        refine ⟨ty', sz', al', k', hk'2, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h10⟩
        · rw [specMap_get_insertOnly_ne _ hne, haOld]; exact hf'
        · rw [haOld]; exact h4
        · rw [haOld]; exact h5
        · rw [haOld]; exact h6
        · rw [haOld]; exact h7
        · rw [haOld]; exact h8
        · rw [haOld]; exact h9
    disjoint := fun nm1 nm2 p1 p2 hp1 hp2 hne => by
      have provLt : ∀ nmX pX, nmX ≠ nm → fLocs.get nmX = some pX →
          ∃ kX, kX < mm.allocations.length ∧ pX.provenance = some (⟨Int.ofNat kX⟩, ()) := by
        intro nmX pX _ hfX
        cases hrX : rLocs.get nmX with
        | none => rw [(hsim.dom_none nmX).mp hrX] at hfX; cases hfX
        | some ov =>
            obtain ⟨_, _, _, kX, hkX, _, _, _, hfX', _⟩ := hsim.slots nmX ov hrX
            rw [hfX] at hfX'; cases hfX'
            exact ⟨kX, hkX, rfl⟩
      by_cases h1 : nm1 = nm
      · subst h1
        rw [specMap_get_insertOnly_eq] at hp1; cases hp1
        have h2 : nm2 ≠ nm1 := hne.symm
        rw [specMap_get_insertOnly_ne _ h2] at hp2
        obtain ⟨k2, hk2, hp2Eq⟩ := provLt nm2 p2 h2 hp2
        rw [hp2Eq]
        intro hEq
        injection hEq with hPair
        injection hPair with hId _
        injection hId with hInt
        have := Int.ofNat.inj hInt
        omega
      · rw [specMap_get_insertOnly_ne _ h1] at hp1
        by_cases h2 : nm2 = nm
        · subst h2
          rw [specMap_get_insertOnly_eq] at hp2; cases hp2
          obtain ⟨k1, hk1, hp1Eq⟩ := provLt nm1 p1 h1 hp1
          rw [hp1Eq]
          intro hEq
          injection hEq with hPair
          injection hPair with hId _
          injection hId with hInt
          have := Int.ofNat.inj hInt
          omega
        · rw [specMap_get_insertOnly_ne _ h2] at hp2
          exact hsim.disjoint nm1 nm2 p1 p2 hp1 hp2 hne
  }

theorem localSlotSim_update_bytes
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hpre : PrefixPreserved N0 mm0 mm)
    {nm : LocalName} {oldOptV newOptV : Option (Value BasicProv)}
    {ty : Ty} {sz : Size} {al : Align} {k : Nat} (hk : k < mm.allocations.length)
    (hrSome : rLocs.get nm = some oldOptV)
    (hty : fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hkN : N0 ≤ k)
    (hfGet : fLocs.get nm = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    {bs : List (AbstractByte BasicProv)}
    (hbsLen : bs.length = sz.raw)
    (hdec : (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret newOptV)
    (hok : ∀ v, newOptV = some v → ScalarValOk ty v) :
    let mm' : BasicMem X86_64 :=
      ⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩
    PrefixPreserved N0 mm0 mm' ∧
    LocalSlotSim fn N0 (rLocs.insertOnly nm newOptV) fLocs mm' := by
  intro mm'
  obtain ⟨ty0, sz0, al0, k0, hk0, hty0, hlay0, _, hfGet0,
          hlive0, hkind0, halEq0, halAl0, _, _, _⟩ := hsim.slots nm oldOptV hrSome
  rw [hty] at hty0; cases hty0
  rw [hlay] at hlay0; injection hlay0 with hls; cases hls
  rw [hfGet] at hfGet0
  injection hfGet0 with hpEq
  have hkEq : k0 = k := by
    have hprov : (some (⟨Int.ofNat k0⟩, ()) : Option BasicProv) = some (⟨Int.ofNat k⟩, ()) :=
      (congrArg ThinPointer.provenance hpEq).symm
    injection hprov with hpair
    injection hpair with hid _
    injection hid with hint
    exact Int.ofNat.inj hint
  subst hkEq
  refine ⟨prefixPreserved_set hpre hkN _, ?_⟩
  have hk2 : k0 < mm'.allocations.length := by
    show k0 < (mm.allocations.set k0 _).length; rw [List.length_set]; exact hk
  have haSelf : mm'.allocations[k0]'hk2 = { (mm.allocations[k0]'hk) with data := bs } :=
    List.getElem_set_self hk2
  refine {
    n0_le := by show N0 ≤ (mm.allocations.set k0 _).length; rw [List.length_set]; exact hsim.n0_le
    rSorted := localKeysSorted_insertOnly hsim.rSorted nm newOptV
    fSorted := hsim.fSorted
    hScalar := hsim.hScalar
    dom_none := fun nm' => by
      by_cases hne : nm' = nm
      · subst hne
        simp [specMap_get_insertOnly_eq, hfGet]
      · rw [specMap_get_insertOnly_ne _ hne]
        exact hsim.dom_none nm'
    slots := fun nm' optV' hr' => by
      by_cases hne : nm' = nm
      · subst hne
        rw [specMap_get_insertOnly_eq] at hr'; cases hr'
        refine ⟨ty, sz, al, k0, hk2, hty, hlay, hkN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hok⟩
        · rw [haSelf]; exact hfGet
        · rw [haSelf]; exact hlive0
        · rw [haSelf]; exact hkind0
        · rw [haSelf]; exact halEq0
        · rw [haSelf]; exact halAl0
        · rw [haSelf]; exact hbsLen
        · rw [haSelf]; exact hdec
      · rw [specMap_get_insertOnly_ne _ hne] at hr'
        obtain ⟨ty', sz', al', k', hk', h1, h2, h3, hf', h4, h5, h6, h7, h8, h9, h10⟩ :=
          hsim.slots nm' optV' hr'
        have hkNe : k' ≠ k0 := by
          intro heq; subst heq
          exact hsim.disjoint nm' nm _ _ hf' hfGet hne rfl
        have hk'2 : k' < mm'.allocations.length := by
          show k' < (mm.allocations.set k0 _).length; rw [List.length_set]; exact hk'
        have haEq : mm'.allocations[k']'hk'2 = mm.allocations[k']'hk' :=
          List.getElem_set_ne hkNe.symm hk'2
        refine ⟨ty', sz', al', k', hk'2, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h10⟩
        · rw [haEq]; exact hf'
        · rw [haEq]; exact h4
        · rw [haEq]; exact h5
        · rw [haEq]; exact h6
        · rw [haEq]; exact h7
        · rw [haEq]; exact h8
        · rw [haEq]; exact h9
    disjoint := hsim.disjoint
  }


end

end LeanQbe.T.Frontend.MiniRustSpec
