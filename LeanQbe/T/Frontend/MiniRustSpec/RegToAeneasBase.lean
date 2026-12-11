/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.ScalarLangKit

/-!
# Compositional `LangStepSig` WP & Local-Slot Simulation Invariants (`MiniRustSpec.RegToAeneasBase`)

Foundational weakest-precondition combinators and stack-slot invariants for the
`RegFrameState` → `MiniRust.Machine` operational simulation (`<= std3`, total correctness):
- **`LangDirectWp` & `aeneasReach_of_langDirectWp`**: compositional direct WP over
  `ITree (LangStepSig (BasicMem X86_64))` bridging `Thread.stepLang`, `expandNonAtomic`,
  and `stepUntilYield` into `AeneasMachineReach`.
- **`ArbMachineSim`**: full simulation invariant layered over shared `PrefixPreserved` and
  `LocalSlotSim` from `ScalarLangKit`.
- **Combinators & Stack-List Helpers**: `LangDirectWp.bind`, `list_getLast?_snoc`, and
  `list_dropLast_snoc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

@[expose] public section

/-! ## 1. Direct `LangStepSig` Weakest Precondition & Simulation Invariants -/

/-- Direct total-correctness WP over `ITree (LangStepSig (BasicMem X86_64))` against
`SharedMem (BasicMem X86_64)` (when `active_accesses = []`), handling demonic stack-address
`pick`, split-step non-atomic loads/stores, stack deallocation, and `.endCall`. -/
def LangDirectWp {α : Type}
    (Post : α → SharedMem (BasicMem X86_64) → Prop)
    (Amr : Prop)
    (t : ITree (LangStepSig (BasicMem X86_64)) (Except TerminationInfo α)) :
    SharedMem (BasicMem X86_64) → Prop :=
  ITree.rec
    (fun r sh =>
      match r with
      | .ok a => Post a sh
      | .error e =>
          match e with
          | .Abort => Amr
          | _ => False)
    (fun q _ ih sh =>
      match q with
      | .inl q12 =>
          match q12 with
          | .inl mq =>
              match mq with
              | .panic _ => False
              | .write _ _ => False
              | .pick _ _ _ => ∀ x, ih x sh
              | .predict _ _ => ∃ x, ih x sh
          | .inr _ => False
      | .inr q34 =>
          match q34 with
          | .inr _ => False
          | .inl memq =>
              match memq with
              | .allocate kind sz al =>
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
                      { sh with mem :=
                          { sh.mem with memory := ⟨sh.mem.memory.allocations ++ [alloc]⟩ } }
                    ih ptr sh'
              | .deallocate ptr kind sz al =>
                  ∃ mem',
                    (Memory.deallocate sh.mem.memory ptr kind sz al).run = .ret (.ok mem') ∧
                    ih () { sh with mem := { sh.mem with memory := mem' } }
              | .store ptr bs al atom =>
                  match atom with
                  | .None =>
                      ∃ mem',
                        (Memory.store sh.mem.memory ptr bs al).run = .ret (.ok mem') ∧
                        (0 < bs.length → ptr.provenance.isSome = true) ∧
                        let nextId :=
                          if bs.length == 0 then sh.mem.next_access_id
                          else sh.mem.next_access_id + 1
                        ih ()
                          { sh with mem :=
                              { sh.mem with memory := mem', next_access_id := nextId } }
                  | .Atomic => False
              | .load ptr sz al atom =>
                  match atom with
                  | .None =>
                      ∃ bs mem',
                        (Memory.load sh.mem.memory ptr sz al).run = .ret (.ok (bs, mem')) ∧
                        (0 < sz.raw → ptr.provenance.isSome = true) ∧
                        let nextId :=
                          if sz.raw == 0 then sh.mem.next_access_id
                          else sh.mem.next_access_id + 1
                        ih bs
                          { sh with mem :=
                              { sh.mem with memory := mem', next_access_id := nextId } }
                  | .Atomic => False
              | .endCall _ => ih () sh
              | _ => False)
    t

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
                    have hpos : 0 < bs.length :=
                      Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hz; cases hz)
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
                        dsimp only [Bool.false_eq_true, ↓reduceIte] at hk
                        rw [hact] at hk
                        exact ih () _ (some trEnd) rfl hk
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
                    have hpos : 0 < sz.raw :=
                      Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hraw; cases hraw)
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
                        dsimp only [Bool.false_eq_true, ↓reduceIte] at hk
                        rw [hact] at hk
                        exact ih bs _ (some trEnd) rfl hk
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

/-! ## 3. Stack-List Helpers -/

theorem list_getLast?_snoc {α : Type} (pre : List α) (x : α) :
    (pre ++ [x]).getLast? = some x := by
  induction pre with
  | nil => rfl
  | cons _ tl ih =>
      cases tl with
      | nil => rfl
      | cons _ _ => exact ih

theorem list_dropLast_snoc {α : Type} (pre : List α) (x : α) :
    (pre ++ [x]).dropLast = pre := by
  induction pre with
  | nil => rfl
  | cons a tl ih =>
      cases tl with
      | nil => rfl
      | cons _ _ => exact congrArg (a :: ·) ih

end

end LeanQbe.T.Frontend.MiniRustSpec
