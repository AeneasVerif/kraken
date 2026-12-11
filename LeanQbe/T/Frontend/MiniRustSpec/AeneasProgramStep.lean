/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.AeneasProgramSim

/-!
# Single-Thread `Machine.step` Helpers, Post-Call Harness Execution & `CalleeMachineSim`

Steps unmodified `MiniRust.Machine.step` across single-thread yields (`finSafeStepsIO_step_none`,
`finSafeStepsIO_step_endAccess`), proves post-call `PrintStdout` / `StorageDead` / `Exit`
termination, and lifts `AeneasMachineReach` across `CalleeMachineSim`
(`finSafeStepsIO_of_aeneasReach_sim`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

/-! ## 1. Single-Thread `Machine.step` Helpers & Post-Call `bb1`/`bb2` Execution -/

@[expose] public section

/-- Shorthand applying `commitStepOutcome` to a `(outcome, shared1, pool1)` triple on `m`. -/
def mkPostMachine (m : Machine (BasicMem X86_64))
    (res : (Thread (BasicMem X86_64) ⊕ PendingStep (BasicMem X86_64)) ×
      SharedMem (BasicMem X86_64) × SchedulerPool (BasicMem X86_64)) :
    Machine (BasicMem X86_64) :=
  commitStepOutcome m.toGlobalEnv res.1 res.2.1 res.2.2


/-- Exact caller stack frame shape of `harnessStartFn a b` at block `bb` (`stmt = stIdx`)
with live locals `harnessRetLocal` and `harnessResLocal`. -/
def mkCallerFr2Locs (a b : Nat) (retPtr resPtr : ThinPointer BasicProv)
    (bb : BbName) (stIdx : Int) : StackFrame (BasicMem X86_64) :=
  { func := harnessStartFn a b
    locals := ⟨[(harnessRetLocal, retPtr), (harnessResLocal, resPtr)]⟩
    stack_pop_action := .BottomOfStack
    next_block := bb
    next_stmt := stIdx
    extra := () }


end

public section

private theorem AeneasMachineReach.cases_of
    {Stop : Machine (BasicMem X86_64) → Prop}
    {AbortPost : BasicMem X86_64 → Prop}
    {m0 : Machine (BasicMem X86_64)}
    (h : AeneasMachineReach Stop AbortPost m0) :
    Stop m0 ∨ MachineStepWp (AeneasMachineReach Stop AbortPost) AbortPost m0 := by
  refine h (fun m => Stop m ∨ MachineStepWp (AeneasMachineReach Stop AbortPost) AbortPost m)
    (fun _ hs => Or.inl hs) fun _ hwp => Or.inr ?_
  refine SpecTreeWp.mono ?_ hwp
  intro r hr
  cases r with
  | ok _ =>
      rcases hr with hs | hst
      · exact AeneasMachineReach.here hs
      · exact AeneasMachineReach.step hst
  | error e => cases e <;> exact hr

private theorem machine_step_none_run (m : Machine (BasicMem X86_64))
    (th : Thread (BasicMem X86_64))
    (hth : m.threads = [th]) (hpend : m.pending = [none])
    (hact : m.active_thread = 0) (hen : th.state = .Enabled) :
    ∃ (pred : Int → Bool),
      (∀ id, pred id = match SpecList.get? m.threads id with
        | some thread => thread.state == .Enabled
        | none => false) ∧
      (Machine.step m).run =
        .vis (.pick .int (some { start := 0, «end» := SpecList.len m.threads, divisor := 1 }) pred)
          (fun _ =>
            ITree.bind
              (stepUntilYield (expandNonAtomic (th.stepLang m.toGlobalEnv).run)
                ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool)
              (fun
                | .ok res => .ret (.ok (mkPostMachine m res))
                | .error e => .ret (.error e))) := by
  obtain ⟨pred, hpred, hrun⟩ := machine_step_singleThread_run m th hth hen
  refine ⟨pred, hpred, hrun.trans (congrArg (ITree.vis _) (funext fun ⟨tid, htid⟩ => ?_))⟩
  have htid0 : tid = 0 :=
    pick_unique_tid_zero m.threads th hth tid (by
      have h := (hpred tid).symm.trans htid
      revert h; cases SpecList.get? m.threads tid <;> exact id)
  subst htid0
  have hmeq : ({ m with active_thread := 0 } : Machine (BasicMem X86_64)) = m := by
    cases m; dsimp at hact; subst hact; rfl
  dsimp only
  rw [hmeq]
  have hidxP : SpecList.indexAtM m.pending 0 = .ret none := by rw [hpend]; rfl
  have hidxT : SpecList.indexAtM m.threads 0 = .ret th := by rw [hth]; rfl
  rw [liftPanic_nd_bind_ret _ hidxP]
  dsimp only
  rw [liftPanic_nd_bind_ret _ hidxT, exceptT_pure_bind, exceptT_bind_run]
  exact congrArg (ITree.bind _) (funext fun r => by rcases r with _ | ⟨_, _, _⟩ <;> rfl)

private theorem machine_step_endAccess_run (m : Machine (BasicMem X86_64))
    (th : Thread (BasicMem X86_64))
    {mm : BasicMem X86_64} {tok : AccessId} {acc : Access} {next : AccessId}
    {tr : PendingStep (BasicMem X86_64)}
    (hth : m.threads = [th])
    (hpend : m.pending = [some (.vis (.inr (.inl (.endAccess tok))) (fun () => tr))])
    (hmem : m.mem = ⟨mm, [(tok, acc)], next⟩)
    (hact : m.active_thread = 0) (hen : th.state = .Enabled) :
    ∃ (pred : Int → Bool),
      (∀ id, pred id = match SpecList.get? m.threads id with
        | some thread => thread.state == .Enabled
        | none => false) ∧
      (Machine.step m).run =
        .vis (.pick .int (some { start := 0, «end» := SpecList.len m.threads, divisor := 1 }) pred)
          (fun _ =>
            ITree.bind
              (stepUntilYield tr ⟨⟨mm, [], next⟩, m.intptrcast⟩ m.toSchedulerPool)
              (fun
                | .ok res => .ret (.ok (mkPostMachine m res))
                | .error e => .ret (.error e))) := by
  obtain ⟨pred, hpred, hrun⟩ := machine_step_singleThread_run m th hth hen
  refine ⟨pred, hpred, hrun.trans (congrArg (ITree.vis _) (funext fun ⟨tid, htid⟩ => ?_))⟩
  have htid0 : tid = 0 :=
    pick_unique_tid_zero m.threads th hth tid (by
      have h := (hpred tid).symm.trans htid
      revert h; cases SpecList.get? m.threads tid <;> exact id)
  subst htid0
  have hmeq : ({ m with active_thread := 0 } : Machine (BasicMem X86_64)) = m := by
    cases m; dsimp at hact; subst hact; rfl
  dsimp only
  rw [hmeq]
  have hidxP : SpecList.indexAtM m.pending 0 = .ret (some (mkEndAccessStep tok tr)) := by
    rw [hpend]; rfl
  rw [liftPanic_nd_bind_ret _ hidxP]
  dsimp only
  rw [exceptT_pure_bind, exceptT_bind_run, hmem, stepUntilYield_endAccess_singleton]
  exact congrArg (ITree.bind _) (funext fun r => by rcases r with _ | ⟨_, _, _⟩ <;> rfl)

theorem finSafeStepsIO_step_none
    {TermOk : TerminationInfo → String → String → Prop}
    {out err : String}
    (m : Machine (BasicMem X86_64)) (th : Thread (BasicMem X86_64))
    (hth : m.threads = [th]) (hpend : m.pending = [none])
    (hact : m.active_thread = 0) (hen : th.state = .Enabled)
    (hrest : FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
      (ITree.bind
        (stepUntilYield (expandNonAtomic (th.stepLang m.toGlobalEnv).run)
          ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool)
        (fun
          | .ok res => .ret (.ok (mkPostMachine m res))
          | .error e => .ret (.error e)))) :
    FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err (Machine.step m).run := by
  obtain ⟨pred, hpred, hrun⟩ := machine_step_none_run m th hth hpend hact hen
  rw [hrun]
  exact .pick .int _ _ out err _ ⟨⟨0, by rw [hpred 0]; simp [hth, hen, SpecList.get?]; rfl⟩⟩
    fun _ => hrest

theorem finSafeStepsIO_step_endAccess
    {TermOk : TerminationInfo → String → String → Prop}
    {out err : String}
    (m : Machine (BasicMem X86_64)) (th : Thread (BasicMem X86_64))
    {mm : BasicMem X86_64} {tok : AccessId} {acc : Access} {next : AccessId}
    {tr : PendingStep (BasicMem X86_64)}
    (hth : m.threads = [th])
    (hpend : m.pending = [some (.vis (.inr (.inl (.endAccess tok))) (fun () => tr))])
    (hmem : m.mem = ⟨mm, [(tok, acc)], next⟩)
    (hact : m.active_thread = 0) (hen : th.state = .Enabled)
    (hrest : FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
      (ITree.bind
        (stepUntilYield tr ⟨⟨mm, [], next⟩, m.intptrcast⟩ m.toSchedulerPool)
        (fun
          | .ok res => .ret (.ok (mkPostMachine m res))
          | .error e => .ret (.error e)))) :
    FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err (Machine.step m).run := by
  obtain ⟨pred, hpred, hrun⟩ := machine_step_endAccess_run m th hth hpend hmem hact hen
  rw [hrun]
  exact .pick .int _ _ out err _ ⟨⟨0, by rw [hpred 0]; simp [hth, hen, SpecList.get?]; rfl⟩⟩
    fun _ => hrest

private theorem machineStepWp_elim_none
    {Next : Machine (BasicMem X86_64) → Prop}
    (m : Machine (BasicMem X86_64)) (th : Thread (BasicMem X86_64))
    (hth : m.threads = [th]) (hpend : m.pending = [none])
    (hact : m.active_thread = 0) (hen : th.state = .Enabled)
    (hWp : MachineStepWp Next (fun _ => False) m) :
    SpecTreeWp
      (fun
        | .ok res => Next (mkPostMachine m res)
        | .error _ => False)
      (stepUntilYield (expandNonAtomic (th.stepLang m.toGlobalEnv).run)
        ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool) := by
  obtain ⟨pred, hpred, hrun⟩ := machine_step_none_run m th hth hpend hact hen
  unfold MachineStepWp at hWp
  rw [hrun] at hWp
  have hWp0 := hWp ⟨0, by rw [hpred 0]; simp [hth, hen, SpecList.get?]; rfl⟩
  refine SpecTreeWp.mono ?_ ((SpecTreeWp.bind (t := _)).mp hWp0)
  rintro (e | res) hr
  · cases e <;> exact hr
  · exact hr

private theorem machineStepWp_elim_endAccess
    {Next : Machine (BasicMem X86_64) → Prop}
    (m : Machine (BasicMem X86_64)) (th : Thread (BasicMem X86_64))
    {mm : BasicMem X86_64} {tok : AccessId} {acc : Access} {next : AccessId}
    {tr : PendingStep (BasicMem X86_64)}
    (hth : m.threads = [th])
    (hpend : m.pending = [some (.vis (.inr (.inl (.endAccess tok))) (fun () => tr))])
    (hmem : m.mem = ⟨mm, [(tok, acc)], next⟩)
    (hact : m.active_thread = 0) (hen : th.state = .Enabled)
    (hWp : MachineStepWp Next (fun _ => False) m) :
    SpecTreeWp
      (fun
        | .ok res => Next (mkPostMachine m res)
        | .error _ => False)
      (stepUntilYield tr ⟨⟨mm, [], next⟩, m.intptrcast⟩ m.toSchedulerPool) := by
  obtain ⟨pred, hpred, hrun⟩ := machine_step_endAccess_run m th hth hpend hmem hact hen
  unfold MachineStepWp at hWp
  rw [hrun] at hWp
  have hWp0 := hWp ⟨0, by rw [hpred 0]; simp [hth, hen, SpecList.get?]; rfl⟩
  refine SpecTreeWp.mono ?_ ((SpecTreeWp.bind (t := _)).mp hWp0)
  rintro (e | res) hr
  · cases e <;> exact hr
  · exact hr

/-- Shared `bb1` (`PrintStdout`) `Thread.stepLang` reduction for both post-call termination
and `stop_of_aeneasReach_at_bb1`. -/
private theorem harness_bb1_stepLang {a b : Nat} (env : GlobalEnv (BasicMem X86_64))
    (retPtr resPtr : ThinPointer BasicProv) :
    let thBb1 : Thread (BasicMem X86_64) :=
      ⟨[mkCallerFr2Locs a b retPtr resPtr harnessBb1 0], .Enabled, []⟩
    let thBb2_0 : Thread (BasicMem X86_64) :=
      ⟨[mkCallerFr2Locs a b retPtr resPtr harnessBb2 0], .Enabled, []⟩
    ∃ k3B,
      (thBb1.stepLang env).run =
        .vis (.inr (.inl (.load resPtr (Size.mk 8) Align.ONE .None :
          (MemSig BasicProv Unit).Req))) k3B ∧
      (∀ bs, (Ty.decode X86_64 (Prov := BasicProv) (.Int u64IntTy) bs).run = .ret none →
        k3B bs = .ret (.error (.Ub
          ("load at type " ++ (Ty.Int u64IntTy).tagName ++
           " but the data in memory violates the language invariant")))) ∧
      (∀ bs iv,
        (Ty.decode X86_64 (Prov := BasicProv) (.Int u64IntTy) bs).run = .ret (some (.Int iv)) →
        ScalarValOk (.Int u64IntTy) (.Int iv) →
        k3B bs =
          .vis (.inl (.inl (.write env.stdout s!"{iv}\n" :
            (MiniRustSig BasicProv).Req))) (fun () =>
            .vis (.inr (.inl (.store retPtr [] Align.ONE .None :
              (MemSig BasicProv Unit).Req))) (fun () =>
              .ret (.ok thBb2_0)))) := by
  intro thBb1 thBb2_0
  let frBb1 := mkCallerFr2Locs a b retPtr resPtr harnessBb1 0
  unfold Thread.stepLang
  have hcur : thBb1.curFrame = .ret frBb1 := rfl
  have hblk : (harnessStartFn a b).blocks.indexAtM harnessBb1 = .ret harnessStartBb1 := rfl
  rw [liftPanic_lang_bind_ret _ hcur]
  dsimp only [frBb1, mkCallerFr2Locs]
  rw [liftPanic_lang_bind_ret _ hblk]
  dsimp only [harnessStartBb1]
  have hst0 : ((0 : Int) == SpecList.len ([] : List Statement)) = true := rfl
  simp only [hst0, ↓reduceIte]
  unfold Thread.evalTerminatorLang
  dsimp only
  have hplRet : thBb1.evalPlaceLang env (.Local harnessRetLocal) =
      pure ((⟨retPtr.widen none, true⟩, MiniRust.unitTy), thBb1) := rfl
  have hplRes : thBb1.evalPlaceLang env (.Local harnessResLocal) =
      pure ((⟨resPtr.widen none, true⟩, .Int u64IntTy), thBb1) := rfl
  rw [hplRet, pure_bind]
  dsimp only [SpecList.mapStateM]
  rw [evalValueLang_load_eq, hplRes, pure_bind]
  unfold GlobalEnv.placeLoadLang GlobalEnv.typedLoadLang
  have hlayU64 : (Ty.Int u64IntTy).layout (Memory.T (BasicMem X86_64)) =
      .ret (.Sized (Size.mk 8) (Align.mk 3)) := rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  rw [liftPanic_lang_bind_ret _ hlayU64,
    liftPanic_lang_bind_ret _ (rfl : (LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectSize _ =
      .ret (Size.mk 8))]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro bs hdecBs
    dsimp only [ITree.bind, ExceptT.bindCont, Memory.T, Memory.targetInst]
    change (Bind.bind (m := LangStepM (BasicMem X86_64)) _ _).run = _
    rw [liftPanic_lang_bind_ret _ ((ty_decode_beq_congr scalarRoundTrip_u64 _ _ bs).trans hdecBs)]
    rfl
  · intro bs iv hdecBs hvOk
    have hchkV := checkValue_of_scalarValOk env scalarRoundTrip_u64
      (ty := .Int u64IntTy) (v := .Int iv) hvOk
    have hchkUnit := checkValue_of_scalarValOk env scalarRoundTrip_unit
      (ty := MiniRust.unitTy) (v := MiniRust.unitValue) rfl
    have hencUnit : MiniRust.unitTy.encode X86_64 (Prov := BasicProv) MiniRust.unitValue =
        .ret [] := by
      unfold MiniRust.unitTy MiniRust.unitValue
      rw [MiniRust.Ty.encode.eq_def]; dsimp only
      rw [MiniRust.Ty.encodeTupleFields.eq_def]; rfl
    dsimp only [ITree.bind, ExceptT.bindCont, Memory.T, Memory.targetInst]
    change (Bind.bind (m := LangStepM (BasicMem X86_64)) _ _).run = _
    rw [liftPanic_lang_bind_ret _ ((ty_decode_beq_congr scalarRoundTrip_u64 _ _ bs).trans hdecBs)]
    dsimp only
    simp only [bind_assoc]
    rw [liftResult_lang_bind_ok _ hchkV.1, exceptT_bind_ok _ hchkV.2.2, exceptT_pure_bind]
    unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang GlobalEnv.evalPrint
    have hneUnitF : (MiniRust.unitTy != MiniRust.unitTy) = false := by
      show (!(MiniRust.Ty.beq MiniRust.unitTy MiniRust.unitTy)) = false
      unfold MiniRust.unitTy MiniRust.Ty.beq MiniRust.Ty.beqFields MiniRust.Ty.beqOpt; rfl
    simp only [hneUnitF, Bool.false_eq_true, ↓reduceIte,
      ForIn.forIn, List.forIn'_cons, List.forIn'_nil, pure_bind, bind_assoc]
    refine congrArg (ITree.vis (E := LangStepSig (BasicMem X86_64)) _) (funext fun u => ?_)
    cases u
    change (Bind.bind (m := LangStepM (BasicMem X86_64)) _ _).run = _
    unfold GlobalEnv.placeStoreLang GlobalEnv.typedStoreLang
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    dsimp only [Memory.T, Memory.targetInst]
    rw [liftPanic_lang_bind_ret _ hchkUnit.2.1,
      liftPanic_lang_bind_ret _ (by rfl : assertM true _ = .ret ()),
      liftPanic_lang_bind_ret _ hencUnit]
    rfl

/-- Post-call execution of `harnessStartFn a b` from `harnessBb1` (`PrintStdout` → `StorageDead`
→ `Exit`): deterministically prints `s!"{Int.ofNat expected}\n"` to `.Stdout` and terminates
cleanly with `.MachineStop`. -/
private theorem finSafeStepsIO_after_call_return
    {a b expected : Nat}
    {m : Machine (BasicMem X86_64)}
    {mm : BasicMem X86_64} {next : AccessId}
    {retPtr : ThinPointer BasicProv} {addr3 : Address}
    {bs : List (AbstractByte BasicProv)}
    (hact : m.active_thread = 0)
    (hout : m.stdout = .Stdout)
    (hmem : m.mem = ⟨mm, [], next⟩)
    (hpend : m.pending = [none])
    (hth : m.threads = [⟨[mkCallerFr2Locs a b retPtr ⟨addr3, some (⟨3⟩, ())⟩ harnessBb1 0],
                         .Enabled, []⟩])
    (hnoHeap : ∀ al ∈ mm.allocations, al.live = true → al.kind ≠ .Heap)
    (h3 : 3 < mm.allocations.length)
    (ha3 : (mm.allocations[3]'h3).addr = addr3)
    (hl3 : (mm.allocations[3]'h3).live = true)
    (hkd3 : (mm.allocations[3]'h3).kind = .Stack)
    (hal3 : (mm.allocations[3]'h3).align = Align.mk 3)
    (hd3 : (mm.allocations[3]'h3).data = bs)
    (henc : (Ty.Int u64IntTy).encode X86_64 (.Int (Int.ofNat expected)) = .ret bs) :
    FinSafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        info = .MachineStop ∧ out = s!"{Int.ofNat expected}\n" ∧ err = "")
      "" ""
      (Machine.step m).run := by
  obtain ⟨r, hrLt, hrvEq⟩ := encode_u64_inv henc
  have hexpEq : expected = r := Int.ofNat.inj (Value.Int.inj hrvEq)
  subst hexpEq
  have hrep : u64IntTy.canRepresent (Int.ofNat expected) = true :=
    canRepresent_ofNat_unsigned u64IntTy rfl validSize8 hrLt
  obtain ⟨bs', henc', hbsLen', hdec'⟩ := decode_encode_u64 hrep
  rw [henc] at henc'; injection henc' with hbsEq; subst hbsEq
  have hdl3 : (mm.allocations[3]'h3).data.length = 8 := by rw [hd3]; exact hbsLen'
  let resPtr : ThinPointer BasicProv := ⟨addr3, some (⟨3⟩, ())⟩
  have hp3 : resPtr = ⟨(mm.allocations[3]'h3).addr, some (⟨Int.ofNat 3⟩, ())⟩ := by
    dsimp only [resPtr]; rw [ha3]; rfl
  let frBb1 := mkCallerFr2Locs a b retPtr resPtr harnessBb1 0
  let thBb1 : Thread (BasicMem X86_64) := ⟨[frBb1], .Enabled, []⟩
  let frBb2_0 := mkCallerFr2Locs a b retPtr resPtr harnessBb2 0
  let thBb2_0 : Thread (BasicMem X86_64) := ⟨[frBb2_0], .Enabled, []⟩
  -- Step 3A: `bb1` loads `harnessResLocal` (8 bytes) and yields
  refine finSafeStepsIO_step_none m thBb1 hth hpend hact rfl ?_
  obtain ⟨k3B, hstep3A, _, hk3BSome⟩ := harness_bb1_stepLang (a := a) (b := b) m.toGlobalEnv
    retPtr resPtr
  have hld3 := basicMem_memLoad_at_slot h3 hl3 hdl3 (align_one_isAligned _)
  rw [← hp3, hd3] at hld3
  rw [hstep3A, hmem,
    stepUntilYield_expand_load_pos resPtr (prov := (⟨Int.ofNat 3⟩, ())) (Size.mk 8) Align.ONE k3B
      ⟨⟨mm, [], next⟩, m.intptrcast⟩ m.toSchedulerPool rfl rfl rfl hld3]
  refine .next _ "" "" ?_
  -- Step 3B: `endAccess`, decode `bs` to `expected`, `.write .Stdout`, store `unit`, jump `bb2`
  let accLoad : Access := ⟨.Load, .None, ⟨Int.ofNat 3⟩, addr3, Size.mk 8⟩
  let m3B := mkPostMachine m (.inr (mkEndAccessStep next (expandNonAtomic (k3B bs))),
    ⟨⟨mm, [(next, accLoad)], next + 1⟩, m.intptrcast⟩, m.toSchedulerPool)
  have hm3B_th : m3B.threads = [thBb1] := by
    dsimp only [m3B, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]; exact hth
  have hm3B_pend : m3B.pending = [some (mkEndAccessStep next (expandNonAtomic (k3B bs)))] := by
    dsimp only [m3B, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
    rw [hact, hpend]; rfl
  have hm3B_act : m3B.active_thread = 0 := by
    dsimp only [m3B, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]; exact hact
  refine finSafeStepsIO_step_endAccess m3B thBb1 hm3B_th hm3B_pend rfl hm3B_act rfl ?_
  have houtEnv : m.toGlobalEnv.stdout = .Stdout := hout
  rw [hk3BSome bs (Int.ofNat expected) hdec' hrep, houtEnv]
  refine .write .Stdout s!"{Int.ofNat expected}\n" "" "" _ ?_
  dsimp only [String.empty_append]
  have hstZ : (Memory.store mm retPtr [] Align.ONE).run = .ret (.ok mm) := by
    show (BasicMemory.store mm retPtr [] Align.ONE (fun () () _ => pure ())).run = _
    unfold BasicMemory.store; rw [align_one_isAligned retPtr.addr]; rfl
  have hsuStore := stepUntilYield_expand_store_zero retPtr [] Size.ZERO Align.ONE
    (fun () => .ret (.ok thBb2_0)) ⟨⟨mm, [], next + 1⟩, m3B.intptrcast⟩ m3B.toSchedulerPool
    rfl rfl hstZ
  refine hsuStore.symm ▸ ?_
  rw [expandNonAtomic_ret, stepUntilYield_ret_ok]
  refine .next _ _ "" ?_
  -- Step 4: `bb2` statement 0 (`StorageDead harnessResLocal`)
  let m4 := mkPostMachine m3B (.inl thBb2_0,
    ⟨⟨mm, [], next + 1⟩, m3B.intptrcast⟩, m3B.toSchedulerPool)
  have hm4_th : m4.threads = [thBb2_0] := by
    dsimp only [m4, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
    rw [hm3B_th, hm3B_act]; rfl
  have hm4_pend : m4.pending = [none] := by
    dsimp only [m4, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
    rw [hm3B_pend, hm3B_act]; rfl
  have hm4_act : m4.active_thread = 0 := by
    dsimp only [m4, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]; exact hm3B_act
  refine finSafeStepsIO_step_none m4 thBb2_0 hm4_th hm4_pend hm4_act rfl ?_
  let frBb2_1 : StackFrame (BasicMem X86_64) :=
    { func := harnessStartFn a b
      locals := ⟨[(harnessRetLocal, retPtr)]⟩
      stack_pop_action := .BottomOfStack
      next_block := harnessBb2
      next_stmt := 1
      extra := () }
  let thBb2_1 : Thread (BasicMem X86_64) := ⟨[frBb2_1], .Enabled, []⟩
  have hstep4 : (thBb2_0.stepLang m4.toGlobalEnv).run =
      .vis (.inr (.inl (.deallocate resPtr .Stack (Size.mk 8) (Align.mk 3) :
        (MemSig BasicProv Unit).Req)))
        (fun () => .ret (.ok thBb2_1)) := by
    unfold Thread.stepLang
    have hcur : thBb2_0.curFrame = .ret frBb2_0 := rfl
    have hblk : (harnessStartFn a b).blocks.indexAtM harnessBb2 = .ret harnessStartBb2 := rfl
    rw [liftPanic_lang_bind_ret _ hcur]
    dsimp only [frBb2_0, mkCallerFr2Locs]
    rw [liftPanic_lang_bind_ret _ hblk]
    dsimp only [harnessStartBb2]
    have hstF : ((0 : Int) == SpecList.len [Statement.StorageDead harnessResLocal]) = false := rfl
    have hidxS : SpecList.indexAtM [Statement.StorageDead harnessResLocal] 0 =
        .ret (.StorageDead harnessResLocal) := rfl
    simp only [hstF, Bool.false_eq_true, ↓reduceIte]
    rw [liftPanic_lang_bind_ret _ hidxS]
    unfold Thread.evalStatementLang Thread.mutateCurFrame SpecList.mutateAtM
      StackFrame.storageDeadLang
    have hidxF : SpecList.indexAtM [frBb2_0] (Int.ofNat (0 + 1) - 1) = .ret frBb2_0 := rfl
    dsimp only [thBb2_0, List.isEmpty, SpecList.len, List.length, Memory.T, Memory.targetInst]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
    rw [liftPanic_lang_bind_ret _ hidxF]
    dsimp only [frBb2_0, mkCallerFr2Locs]
    have hlTy : (harnessStartFn a b).locals.indexAtM harnessResLocal = .ret (.Int u64IntTy) := rfl
    have hlLay : (Ty.Int u64IntTy).layout X86_64 = .ret (.Sized (Size.mk 8) (Align.mk 3)) := rfl
    have hrem : (⟨[(harnessRetLocal, retPtr), (harnessResLocal, resPtr)]⟩ :
        SpecMap LocalName (ThinPointer BasicProv)).remove harnessResLocal =
        (some resPtr, ⟨[(harnessRetLocal, retPtr)]⟩) := rfl
    have hsz8 : (LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectSize
        "WF ensures all locals are sized" = .ret (Size.mk 8) := rfl
    have hal3 : (LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectAlign
        "WF ensures all locals are sized" = .ret (Align.mk 3) := rfl
    rw [liftPanic_lang_bind_ret _ hlTy, liftPanic_lang_bind_ret _ hlLay,
      liftPanic_lang_bind_ret _ hsz8, liftPanic_lang_bind_ret _ hal3, hrem]
    rfl
  let mm4 : BasicMem X86_64 :=
    ⟨mm.allocations.set 3 { (mm.allocations[3]'h3) with live := false }⟩
  have hde3 := basicMem_memDealloc_at_slot h3 hl3 hkd3 hdl3 hal3
  rw [← hp3] at hde3
  have hm4_mem : m4.mem = ⟨mm, [], next + 1⟩ := rfl
  have hsuDealloc := stepUntilYield_expand_dealloc resPtr .Stack (Size.mk 8) (Align.mk 3)
    (fun () => .ret (.ok thBb2_1)) ⟨⟨mm, [], next + 1⟩, m4.intptrcast⟩ m4.toSchedulerPool rfl hde3
  rw [hstep4, hm4_mem]
  refine hsuDealloc.symm ▸ ?_
  rw [expandNonAtomic_ret, stepUntilYield_ret_ok]
  refine .next _ _ "" ?_
  -- Step 5: `bb2` terminator (`Intrinsic .Exit`)
  let m5 := mkPostMachine m4 (.inl thBb2_1,
    ⟨⟨mm4, [], next + 1⟩, m4.intptrcast⟩, m4.toSchedulerPool)
  have hm5_th : m5.threads = [thBb2_1] := by
    dsimp only [m5, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
    rw [hm4_th, hm4_act]; rfl
  have hm5_pend : m5.pending = [none] := by
    dsimp only [m5, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
    rw [hm4_pend, hm4_act]; rfl
  have hm5_act : m5.active_thread = 0 := by
    dsimp only [m5, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]; exact hm4_act
  refine finSafeStepsIO_step_none m5 thBb2_1 hm5_th hm5_pend hm5_act rfl ?_
  have hstep5 : (thBb2_1.stepLang m5.toGlobalEnv).run =
      .vis (.inr (.inl (.leakCheck : (MemSig BasicProv Unit).Req)))
        (fun () => .ret (.error .MachineStop)) := by
    unfold Thread.stepLang
    have hcur : thBb2_1.curFrame = .ret frBb2_1 := rfl
    have hblk : (harnessStartFn a b).blocks.indexAtM harnessBb2 = .ret harnessStartBb2 := rfl
    rw [liftPanic_lang_bind_ret _ hcur]
    dsimp only [frBb2_1]
    rw [liftPanic_lang_bind_ret _ hblk]
    dsimp only [harnessStartBb2]
    have hstT : ((1 : Int) == SpecList.len [Statement.StorageDead harnessResLocal]) = true := rfl
    simp only [hstT, ↓reduceIte]
    unfold Thread.evalTerminatorLang
    dsimp only
    have hplRet : thBb2_1.evalPlaceLang m5.toGlobalEnv (.Local harnessRetLocal) =
        pure ((⟨retPtr.widen none, true⟩, MiniRust.unitTy), thBb2_1) := rfl
    rw [hplRet, pure_bind]; rfl
  have hnoHeap4 : ∀ al ∈ mm4.allocations, al.live = true → al.kind ≠ .Heap := by
    intro al hal hli
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hal
    by_cases hi3 : 3 = i
    · subst hi3; simp [mm4, List.getElem_set_self] at hli
    · simp only [mm4, List.getElem_set_ne hi3] at hli ⊢
      exact hnoHeap _ (List.getElem_mem _) hli
  have hlk4 : (⟨mm4, [], next + 1⟩ : ConcurrentMemory (BasicMem X86_64)).leakCheck.run =
      .ret (.ok ()) := basicMemory_leakCheck_noHeap hnoHeap4
  have hm5_mem : m5.mem = ⟨mm4, [], next + 1⟩ := rfl
  have hsuLeak : stepUntilYield (expandNonAtomic (thBb2_1.stepLang m5.toGlobalEnv).run)
      ⟨m5.mem, m5.intptrcast⟩ m5.toSchedulerPool = .ret (.error .MachineStop) := by
    rw [hstep5, hm5_mem]
    change stepUntilYield (.vis (.inr (.inl (.base .leakCheck))) _) _ _ = _
    rw [stepUntilYield_vis_inr, handleRaceMemCastReq_leakCheck_of_ok hlk4]; rfl
  rw [hsuLeak]
  exact FinSafeStepsIO.term TerminationInfo.MachineStop _ "" ⟨rfl, by simp, rfl⟩

/-- Once `m2` has returned to `[mkCallerFr2Locs a b retPtr2 resPtr2 harnessBb1 0]` with
`pending = [none]`, `AeneasMachineReach Stop_low (fun _ => False) m2` forces `Stop_low m2`
to hold immediately (because stepping into `bb1` either triggers decode `.Ub` or emits a
`.write` I/O event, both of which `MachineStepWp` maps to `False`). -/
private theorem stop_of_aeneasReach_at_bb1
    {a b : Nat}
    {Stop : Machine (BasicMem X86_64) → Prop}
    (hStopPend : ∀ m, Stop m → m.pending = [none])
    {m2 : Machine (BasicMem X86_64)}
    {mm2 : BasicMem X86_64} {next2 : AccessId}
    {retPtr2 : ThinPointer BasicProv} {addr3_2 : Address}
    (hact : m2.active_thread = 0)
    (hmem : m2.mem = ⟨mm2, [], next2⟩)
    (hpend : m2.pending = [none])
    (hth : m2.threads = [⟨[mkCallerFr2Locs a b retPtr2 ⟨addr3_2, some (⟨3⟩, ())⟩ harnessBb1 0],
                          .Enabled, []⟩])
    (h3 : 3 < mm2.allocations.length)
    (ha3 : (mm2.allocations[3]'h3).addr = addr3_2)
    (hl3 : (mm2.allocations[3]'h3).live = true)
    (hdl3 : (mm2.allocations[3]'h3).data.length = 8)
    (hReach : AeneasMachineReach Stop (fun _ => False) m2) :
    Stop m2 := by
  rcases AeneasMachineReach.cases_of hReach with hStop | hWp3A
  · exact hStop
  · exfalso
    let resPtr2 : ThinPointer BasicProv := ⟨addr3_2, some (⟨3⟩, ())⟩
    have hp3 : resPtr2 = ⟨(mm2.allocations[3]'h3).addr, some (⟨Int.ofNat 3⟩, ())⟩ := by
      dsimp only [resPtr2]; rw [ha3]; rfl
    let frBb1 := mkCallerFr2Locs a b retPtr2 resPtr2 harnessBb1 0
    let thBb1 : Thread (BasicMem X86_64) := ⟨[frBb1], .Enabled, []⟩
    let bs := (mm2.allocations[3]'h3).data
    have hwpA := machineStepWp_elim_none m2 thBb1 hth hpend hact rfl hWp3A
    obtain ⟨k3B, hstep3A, hk3BNone, hk3BSome⟩ := harness_bb1_stepLang (a := a) (b := b)
      m2.toGlobalEnv retPtr2 resPtr2
    have hld3 := basicMem_memLoad_at_slot h3 hl3 hdl3 (align_one_isAligned _)
    rw [← hp3] at hld3
    rw [hstep3A, hmem,
      stepUntilYield_expand_load_pos resPtr2 (prov := (⟨Int.ofNat 3⟩, ())) (Size.mk 8) Align.ONE
        k3B ⟨⟨mm2, [], next2⟩, m2.intptrcast⟩ m2.toSchedulerPool rfl rfl rfl hld3] at hwpA
    let accLoad : Access := ⟨.Load, .None, ⟨Int.ofNat 3⟩, addr3_2, Size.mk 8⟩
    let m3B := mkPostMachine m2 (.inr (mkEndAccessStep next2 (expandNonAtomic (k3B bs))),
      ⟨⟨mm2, [(next2, accLoad)], next2 + 1⟩, m2.intptrcast⟩, m2.toSchedulerPool)
    have hm3B_pend : m3B.pending = [some (mkEndAccessStep next2 (expandNonAtomic (k3B bs)))] := by
      dsimp only [m3B, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
      rw [hact, hpend]; rfl
    rcases AeneasMachineReach.cases_of hwpA with hStop3B | hWp3B
    · have hpNone := hStopPend m3B hStop3B
      rw [hm3B_pend] at hpNone; cases hpNone
    · have hm3B_th : m3B.threads = [thBb1] := by
        dsimp only [m3B, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]; exact hth
      have hm3B_act : m3B.active_thread = 0 := by
        dsimp only [m3B, mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]; exact hact
      have hwpB := machineStepWp_elim_endAccess m3B thBb1 hm3B_th hm3B_pend rfl hm3B_act rfl hWp3B
      obtain ⟨_, szU, _, hlayU, _, _, _, _, _, _, hdecTot, _⟩ := scalarRoundTrip_u64
      have hszU : szU = Size.mk 8 := by
        rw [show (Ty.Int u64IntTy).layout? X86_64 = some (.Sized (Size.mk 8) (Align.mk 3))
          from rfl] at hlayU
        injection hlayU with h; injection h with h1 _; exact h1.symm
      subst hszU
      obtain ⟨optV, hdecBs, hvalOk⟩ := hdecTot bs hdl3
      cases optV with
      | none =>
          rw [hk3BNone bs hdecBs, expandNonAtomic_ret, stepUntilYield_ret_error] at hwpB
          exact hwpB
      | some v =>
          have hvOk := hvalOk v rfl
          cases v with
          | Int iv =>
              rw [hk3BSome bs iv hdecBs hvOk] at hwpB
              exact hwpB
          | _ => exact False.elim hvOk

end

/-! ## 2. Machine-Level Callee Simulation (`CalleeMachineSim`) -/

@[expose] public section

/-- Machine-level simulation invariant between `m1` (actual harness execution) and `m2`
(shadow low-address `AeneasMachineCallWp` execution) throughout `pf.fn`'s execution. -/
def CalleeMachineSim (pf : ParsedFn) (a b : Nat)
    (retPtr1 retPtr2 : ThinPointer BasicProv) (addr3_1 addr3_2 : Address)
    (m1 m2 : Machine (BasicMem X86_64)) : Prop :=
  let callerFr1 := mkCallerFr2Locs a b retPtr1 ⟨addr3_1, some (⟨3⟩, ())⟩ harnessBb0 1
  let callerFr2 := mkCallerFr2Locs a b retPtr2 ⟨addr3_2, some (⟨3⟩, ())⟩ harnessBb0 1
  m1.active_thread = 0 ∧
  m2.active_thread = 0 ∧
  m1.stdout = .Stdout ∧
  ((∃ mm1 mm2 n1 n2 th1 th2,
      m1.mem = ⟨mm1, [], n1⟩ ∧
      m2.mem = ⟨mm2, [], n2⟩ ∧
      m1.pending = [none] ∧
      m2.pending = [none] ∧
      m1.threads = [th1] ∧
      m2.threads = [th2] ∧
      Nonempty (CalleeFramePair pf addr3_1 addr3_2 mm1 mm2 callerFr1 callerFr2 th1 th2)) ∨
   (∃ mm1 mm2 tok1 tok2 acc1 acc2 th1 th2 k1' k2',
      m1.mem = ⟨mm1, [(tok1, acc1)], tok1 + 1⟩ ∧
      m2.mem = ⟨mm2, [(tok2, acc2)], tok2 + 1⟩ ∧
      m1.pending = [some (.vis (.inr (.inl (.endAccess tok1))) (fun () => expandNonAtomic k1'))] ∧
      m2.pending = [some (.vis (.inr (.inl (.endAccess tok2))) (fun () => expandNonAtomic k2'))] ∧
      m1.threads = [th1] ∧
      m2.threads = [th2] ∧
      th1.state = .Enabled ∧
      th2.state = .Enabled ∧
      LangSim (OkRel (StepPostRel pf addr3_1 addr3_2 callerFr1 callerFr2)) mm1 mm2 k1' k2') ∨
   (∃ mm1 mm2 n1 n2, ∃ (h3 : 3 < mm2.allocations.length),
      m1.mem = ⟨mm1, [], n1⟩ ∧
      m2.mem = ⟨mm2, [], n2⟩ ∧
      m1.pending = [none] ∧
      m2.pending = [none] ∧
      m1.threads = [⟨[callerFr1.jumpToBlock harnessBb1], .Enabled, []⟩] ∧
      m2.threads = [⟨[callerFr2.jumpToBlock harnessBb1], .Enabled, []⟩] ∧
      RelList AllocShapeEq mm1.allocations mm2.allocations ∧
      ResAddrInv addr3_1 addr3_2 mm1 mm2 ∧
      (∀ al ∈ mm2.allocations, al.live = true → al.kind ≠ .Heap) ∧
      (mm2.allocations[3]'h3).live = true ∧
      (mm2.allocations[3]'h3).kind = .Stack ∧
      (mm2.allocations[3]'h3).align = Align.mk 3 ∧
      (mm2.allocations[3]'h3).data.length = 8))


end

public section

private theorem finSafeStepsIO_of_stop_and_sim
    {pf : ParsedFn} {a b : Nat} {rvGoal : Value BasicProv}
    {retPtr1 retPtr2 : ThinPointer BasicProv} {addr3_1 addr3_2 : Address}
    {m1 m2 : Machine (BasicMem X86_64)}
    (hSim : CalleeMachineSim pf a b retPtr1 retPtr2 addr3_1 addr3_2 m1 m2)
    (hStop :
      let callerFr2 := mkCallerFr2Locs a b retPtr2 ⟨addr3_2, some (⟨3⟩, ())⟩ harnessBb0 1
      m2.threads = [⟨[callerFr2.jumpToBlock harnessBb1], .Enabled, []⟩] ∧
      m2.pending = [none] ∧
      m2.mem.active_accesses = [] ∧
      ∃ rv bs,
        rv = rvGoal ∧
        (Ty.Int u64IntTy).encode X86_64 rv = .ret bs ∧
        (0 < (Size.mk 8).raw →
          ∃ (hk' : 3 < m2.mem.memory.allocations.length),
            (m2.mem.memory.allocations[3]'hk').live = true ∧
            (m2.mem.memory.allocations[3]'hk').data = bs)) :
    FinSafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        info = .MachineStop ∧ err = "" ∧
        ∃ r : Nat, rvGoal = .Int (Int.ofNat r) ∧ out = s!"{Int.ofNat r}\n")
      "" ""
      (Machine.step m1).run := by
  rcases hSim with ⟨hact1, _, hout1, hState⟩
  rcases hStop with ⟨hthStop2, hpendStop2, _, rv, bs, hrvEq, henc, hslot3⟩
  subst hrvEq
  obtain ⟨r, _, hrvInt⟩ := encode_u64_inv henc
  subst hrvInt
  rcases hState with hS1 | hS2 | hS3
  · obtain ⟨_, _, _, _, _, th2, _, _, _, _, _, hth2, ⟨hp⟩⟩ := hS1
    rw [hth2, hp.hth2] at hthStop2
    injection hthStop2 with hthEq
    injection hthEq with hstEq _ _
    injection hstEq with _ htlEq
    cases htlEq
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hp2, _⟩ := hS2
    rw [hp2] at hpendStop2; cases hpendStop2
  · obtain ⟨mm1, mm2, n1, n2, h3_2, hm1, hm2, hp1, _, hth1, _, hshape, hres, hnoHeap2,
      hl3_2, hkd3_2, hal3_2, _⟩ := hS3
    have hd3_2 : (mm2.allocations[3]'h3_2).data = bs := by
      obtain ⟨hk', _, hd⟩ := hslot3 (by decide)
      have hmemEq : m2.mem.memory = mm2 := by rw [hm2]
      cases hmemEq
      exact hd
    obtain ⟨h3_1, _, ha3_1, _⟩ := hres
    have h3Shape := forall2_getElem hshape 3 h3_1 h3_2
    have hnoHeap1 := forall2_allocShapeEq_noHeap hshape hnoHeap2
    have hl3_1 : (mm1.allocations[3]'h3_1).live = true := h3Shape.2.2.2.1.trans hl3_2
    have hkd3_1 : (mm1.allocations[3]'h3_1).kind = .Stack := h3Shape.2.2.1.trans hkd3_2
    have hal3_1 : (mm1.allocations[3]'h3_1).align = Align.mk 3 := h3Shape.2.1.trans hal3_2
    have hd3_1 : (mm1.allocations[3]'h3_1).data = bs := h3Shape.1.trans hd3_2
    refine FinSafeStepsIO.mono
      (fun info out err ⟨hi, ho, he⟩ => ⟨hi, he, r, rfl, ho⟩)
      (finSafeStepsIO_after_call_return hact1 hout1 hm1 hp1 hth1 hnoHeap1
        h3_1 ha3_1 hl3_1 hkd3_1 hal3_1 hd3_1 henc)

/-- Full multi-step `AeneasMachineReach` → `FinSafeStepsIO` bridge across `CalleeMachineSim`. -/
theorem finSafeStepsIO_of_aeneasReach_sim
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    (hretU64 : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    {a b : Nat} {rvGoal : Value BasicProv}
    {retPtr1 retPtr2 : ThinPointer BasicProv} {addr3_1 addr3_2 : Address}
    {m1 m2 : Machine (BasicMem X86_64)}
    (hSim0 : CalleeMachineSim pf a b retPtr1 retPtr2 addr3_1 addr3_2 m1 m2)
    (hReach0 :
      let callerFr2 := mkCallerFr2Locs a b retPtr2 ⟨addr3_2, some (⟨3⟩, ())⟩ harnessBb0 1
      AeneasMachineReach
        (fun mRet =>
          mRet.threads = [⟨[callerFr2.jumpToBlock harnessBb1], .Enabled, []⟩] ∧
          mRet.pending = [none] ∧
          mRet.mem.active_accesses = [] ∧
          ∃ rv bs,
            rv = rvGoal ∧
            (Ty.Int u64IntTy).encode X86_64 rv = .ret bs ∧
            (0 < (Size.mk 8).raw →
              ∃ (hk' : 3 < mRet.mem.memory.allocations.length),
                (mRet.mem.memory.allocations[3]'hk').live = true ∧
                (mRet.mem.memory.allocations[3]'hk').data = bs))
        (fun _ => False)
        m2) :
    FinSafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        info = .MachineStop ∧ err = "" ∧
        ∃ r : Nat, rvGoal = .Int (Int.ofNat r) ∧ out = s!"{Int.ofNat r}\n")
      "" ""
      (Machine.step m1).run := by
  let callerFr1 := mkCallerFr2Locs a b retPtr1 ⟨addr3_1, some (⟨3⟩, ())⟩ harnessBb0 1
  let callerFr2 := mkCallerFr2Locs a b retPtr2 ⟨addr3_2, some (⟨3⟩, ())⟩ harnessBb0 1
  let TermGoal : TerminationInfo → String → String → Prop := fun info out err =>
    info = .MachineStop ∧ err = "" ∧
    ∃ r : Nat, rvGoal = .Int (Int.ofNat r) ∧ out = s!"{Int.ofNat r}\n"
  let Stop : Machine (BasicMem X86_64) → Prop := fun mRet =>
    mRet.threads = [⟨[callerFr2.jumpToBlock harnessBb1], .Enabled, []⟩] ∧
    mRet.pending = [none] ∧
    mRet.mem.active_accesses = [] ∧
    ∃ rv bs,
      rv = rvGoal ∧
      (Ty.Int u64IntTy).encode X86_64 rv = .ret bs ∧
      (0 < (Size.mk 8).raw →
        ∃ (hk' : 3 < mRet.mem.memory.allocations.length),
          (mRet.mem.memory.allocations[3]'hk').live = true ∧
          (mRet.mem.memory.allocations[3]'hk').data = bs)
  let Inv : Machine (BasicMem X86_64) → Prop := fun s2 =>
    AeneasMachineReach Stop (fun _ => False) s2 ∧
    ∀ s1, CalleeMachineSim pf a b retPtr1 retPtr2 addr3_1 addr3_2 s1 s2 →
      FinSafeStepsIO (fun s => (Machine.step s).run) TermGoal "" "" (Machine.step s1).run
  have hMain : Inv m2 := by
    refine hReach0 Inv ?_ ?_
    · intro s2 hStop
      exact ⟨AeneasMachineReach.here hStop, fun s1 hs => finSafeStepsIO_of_stop_and_sim hs hStop⟩
    · intro s2 hWp
      have hReach2 : AeneasMachineReach Stop (fun _ => False) s2 := by
        refine AeneasMachineReach.step (SpecTreeWp.mono ?_ hWp)
        intro r hr
        cases r with
        | ok s2' => exact hr.1
        | error e => cases e <;> exact hr
      refine ⟨hReach2, fun s1 hSim => ?_⟩
      have hSimOrig := hSim
      rcases hSim with ⟨hact1, hact2, hout1, hState⟩
      have hPostDone : ∀ {mA mB : Machine (BasicMem X86_64)} {tA tB : Thread (BasicMem X86_64)}
          {pA pB : Option (PendingStep (BasicMem X86_64))},
          mA.active_thread = 0 → mB.active_thread = 0 → mA.stdout = .Stdout →
          mA.threads = [tA] → mB.threads = [tB] →
          mA.pending = [pA] → mB.pending = [pB] →
          ∀ mm1' mm2' n1' n2' th1' th2',
            StepPostRel pf addr3_1 addr3_2 callerFr1 callerFr2 mm1' mm2' th1' th2' →
            Inv (mkPostMachine mB (.inl th2', ⟨⟨mm2', [], n2'⟩, mB.intptrcast⟩,
              mB.toSchedulerPool)) →
            FinSafeStepsIO (fun s => (Machine.step s).run) TermGoal "" ""
              (Machine.step (mkPostMachine mA (.inl th1', ⟨⟨mm1', [], n1'⟩, mA.intptrcast⟩,
                mA.toSchedulerPool))).run := by
        intro mA mB tA tB pA pB haA haB hoA hthA hthB hpA hpB
          mm1' mm2' n1' n2' th1' th2' hPost hInv'
        refine hInv'.2 _ ⟨by dsimp only [mkPostMachine, commitStepOutcome,
            Machine.toSchedulerPool]; exact haA,
          by dsimp only [mkPostMachine, commitStepOutcome,
            Machine.toSchedulerPool]; exact haB, hoA, ?_⟩
        rcases hPost with hPair | ⟨h3', hth1', hth2', hsh', hres', hnh', hl3', hkd3', hal3', hdl3'⟩
        · exact Or.inl ⟨mm1', mm2', n1', n2', th1', th2', rfl, rfl,
            by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
               rw [hpA, haA]; rfl,
            by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
               rw [hpB, haB]; rfl,
            by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
               rw [hthA, haA]; rfl,
            by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
               rw [hthB, haB]; rfl, hPair⟩
        · exact Or.inr (Or.inr ⟨mm1', mm2', n1', n2', h3', rfl, rfl,
            by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
               rw [hpA, haA]; rfl,
            by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
               rw [hpB, haB]; rfl,
            by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
               rw [hthA, haA, hth1']; rfl,
            by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
               rw [hthB, haB, hth2']; rfl,
            hsh', hres', hnh', hl3', hkd3', hal3', hdl3'⟩)
      have hPostYield : ∀ {mA mB : Machine (BasicMem X86_64)} {tA tB : Thread (BasicMem X86_64)}
          {pA pB : Option (PendingStep (BasicMem X86_64))},
          mA.active_thread = 0 → mB.active_thread = 0 → mA.stdout = .Stdout →
          mA.threads = [tA] → mB.threads = [tB] →
          tA.state = .Enabled → tB.state = .Enabled →
          mA.pending = [pA] → mB.pending = [pB] →
          ∀ mm1' mm2' tok1 tok2 acc1 acc2 k1' k2',
            LangSim (OkRel (StepPostRel pf addr3_1 addr3_2 callerFr1 callerFr2))
              mm1' mm2' k1' k2' →
            Inv (mkPostMachine mB
              (.inr (.vis (.inr (.inl (.endAccess tok2))) (fun () => expandNonAtomic k2')),
               ⟨⟨mm2', [(tok2, acc2)], tok2 + 1⟩, mB.intptrcast⟩, mB.toSchedulerPool)) →
            FinSafeStepsIO (fun s => (Machine.step s).run) TermGoal "" ""
              (Machine.step (mkPostMachine mA
                (.inr (.vis (.inr (.inl (.endAccess tok1))) (fun () => expandNonAtomic k1')),
                 ⟨⟨mm1', [(tok1, acc1)], tok1 + 1⟩, mA.intptrcast⟩, mA.toSchedulerPool))).run := by
        intro mA mB tA tB pA pB haA haB hoA hthA hthB henA henB hpA hpB
          mm1' mm2' tok1 tok2 acc1 acc2 k1' k2' hLSim hInv'
        refine hInv'.2 _ ⟨by dsimp only [mkPostMachine, commitStepOutcome,
            Machine.toSchedulerPool]; exact haA,
          by dsimp only [mkPostMachine, commitStepOutcome,
            Machine.toSchedulerPool]; exact haB, hoA, Or.inr (Or.inl ?_)⟩
        exact ⟨mm1', mm2', tok1, tok2, acc1, acc2, tA, tB, k1', k2', rfl, rfl,
          by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
             rw [hpA, haA]; rfl,
          by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]
             rw [hpB, haB]; rfl,
          by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]; exact hthA,
          by dsimp only [mkPostMachine, commitStepOutcome, Machine.toSchedulerPool]; exact hthB,
          henA, henB, hLSim⟩
      rcases hState with hS1 | hS2 | hS3
      · obtain ⟨mm1, mm2, n1, n2, th1, th2, hm1, hm2, hp1, hp2, hth1, hth2, ⟨hpair⟩⟩ := hS1
        have hen1 : th1.state = .Enabled := by rw [hpair.hth1]
        have hen2 : th2.state = .Enabled := by rw [hpair.hth2]
        refine finSafeStepsIO_step_none s1 th1 hth1 hp1 hact1 hen1 ?_
        have hwp2 := machineStepWp_elim_none s2 th2 hth2 hp2 hact2 hen2 hWp
        rw [hm1]; rw [hm2] at hwp2
        exact stepUntilYield_of_langSim
          (langSim_stepLang hpure hretU64 s1.toGlobalEnv s2.toGlobalEnv hpair) hwp2
          (hPostDone hact1 hact2 hout1 hth1 hth2 hp1 hp2)
          (hPostYield hact1 hact2 hout1 hth1 hth2 hen1 hen2 hp1 hp2)
      · obtain ⟨mm1, mm2, tok1, tok2, acc1, acc2, th1, th2, k1', k2',
          hm1, hm2, hp1, hp2, hth1, hth2, hen1, hen2, hLSim⟩ := hS2
        refine finSafeStepsIO_step_endAccess s1 th1 hth1 hp1 hm1 hact1 hen1 ?_
        have hwp2 := machineStepWp_elim_endAccess s2 th2 hth2 hp2 hm2 hact2 hen2 hWp
        exact stepUntilYield_of_langSim hLSim hwp2
          (hPostDone hact1 hact2 hout1 hth1 hth2 hp1 hp2)
          (hPostYield hact1 hact2 hout1 hth1 hth2 hen1 hen2 hp1 hp2)
      · obtain ⟨mm1, mm2, n1, n2, h3_2, hm1, hm2, hp1, hp2, hth1, hth2,
          _, hres, _, hl3_2, _, _, hdl3_2⟩ := hS3
        obtain ⟨_, _, _, ha3_2⟩ := hres
        have hStop2 := stop_of_aeneasReach_at_bb1
          (Stop := Stop)
          (fun _ hm => hm.2.1)
          hact2 hm2 hp2 hth2 h3_2 ha3_2 hl3_2 hdl3_2 hReach2
        exact finSafeStepsIO_of_stop_and_sim hSimOrig hStop2
  exact hMain.2 m1 hSim0


end

end LeanQbe.T.Frontend.MiniRustSpec
