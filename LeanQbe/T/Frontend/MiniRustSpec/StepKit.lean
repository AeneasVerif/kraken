/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.UpstreamWp

/-!
# Shared ITree / Monad & `expandNonAtomic` Stepping Kit (`MiniRustSpec.StepKit`)

Compact operational stepping kit sitting directly above `UpstreamWp` (`<= std3`, `0` sorry,
`0` QBE IR imports) that consolidates the monadic and split-step reduction rules shared across
`BasicMemCodec`, `AeneasToReg*`, `RegToAeneas*`, and `AeneasProgram*`:

1. **`ITree` / `OptionT` / `ExceptT` / `liftM` / `NdResultMWp` laws**: constructor-level `bind`,
   `liftPanic`, `liftResult`, `ResultM.{unwrapM,isOk}`, `SpecMap.indexAtM`, and `Size.fromBytes`
   stepping rules without unfolding large matchers inside `simp`.
2. **`expandNonAtomic` + `ConcurrentMemory` + `stepUntilYield` rules**: zero-size vs.
   positive-size non-atomic load/store/yield/`endAccess`, `deallocate`, `endCall`, `leakCheck`,
   and `SharedMem.handleRaceMemCastReq` stepping lemmas.
3. **Single-thread `Machine.step` & `Thread.{evalPlaceLang,evalValueLang}` rules**: single-thread
   scheduler reduction (`pick_unique_tid_zero`, `machine_step_singleThread_run`) and
   `.eq_def`-free local-place / value-expression unfolding equations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

@[expose] public section

/-- Reconstruct a `Machine` after one `stepUntilYield` pass in `Machine.step`. -/
def commitStepOutcome (env : GlobalEnv (BasicMem X86_64))
    (outcome : Thread (BasicMem X86_64) ⊕ PendingStep (BasicMem X86_64))
    (shared1 : SharedMem (BasicMem X86_64))
    (pool1 : SchedulerPool (BasicMem X86_64)) : Machine (BasicMem X86_64) :=
  let (threads', pending') := match outcome with
    | .inl thread1 =>
      (pool1.threads.set pool1.active_thread.toNat thread1,
       pool1.pending.set pool1.active_thread.toNat none)
    | .inr k' =>
      (pool1.threads,
       pool1.pending.set pool1.active_thread.toNat (some k'))
  { prog := env.prog
    mem := shared1.mem
    intptrcast := shared1.intptrcast
    threads := threads'
    pending := pending'
    active_thread := pool1.active_thread
    locks := pool1.locks
    global_ptrs := env.global_ptrs
    fn_ptrs := env.fn_ptrs
    vtable_ptrs := env.vtable_ptrs
    stdout := env.stdout
    stderr := env.stderr }

/-- Shorthand applying `commitStepOutcome` to an `(outcome, shared1, pool1)` triple on `m`. -/
def mkPostMachine (m : Machine (BasicMem X86_64))
    (res : (Thread (BasicMem X86_64) ⊕ PendingStep (BasicMem X86_64)) ×
      SharedMem (BasicMem X86_64) × SchedulerPool (BasicMem X86_64)) :
    Machine (BasicMem X86_64) :=
  commitStepOutcome m.toGlobalEnv res.1 res.2.1 res.2.2

/-- Pending continuation emitted by `expandNonAtomic` after yielding on a positive-size
non-atomic load or store: releases access token `tok` and resumes `tr`. -/
def mkEndAccessStep (tok : AccessId) (tr : PendingStep (BasicMem X86_64)) :
    PendingStep (BasicMem X86_64) :=
  .vis (.inr (.inl (.endAccess tok))) (fun () => tr)

end

public section

/-! ## 1. `ITree`, `OptionT`, `ExceptT`, `liftM`, and `NdResultMWp` Stepping Laws -/

@[scoped grind =] theorem itree_bind_optionT_liftM_ret {E : EffectSig} {α β : Type} (a : α)
    (f : Option α → ITree E (Option β)) :
    ITree.bind (liftM (m := ITree E) (n := OptionT (ITree E)) (ITree.ret a) : ITree E (Option α))
      f = f (some a) := rfl

@[scoped grind =] theorem exceptT_pure_bind {E : EffectSig} {ε α β : Type} (a : α)
    (f : α → ExceptT ε (ITree E) β) :
    (pure a >>= f : ExceptT ε (ITree E) β).run = (f a).run := rfl

@[scoped grind =] theorem exceptT_bind_run {E : EffectSig} {ε α β : Type}
    (m : ExceptT ε (ITree E) α) (f : α → ExceptT ε (ITree E) β) :
    (m >>= f).run = ITree.bind m.run (ExceptT.bindCont f) := rfl

@[scoped grind =] theorem expectSize_sized (sz : Size) (al : Align) (msg : String) :
    (LayoutStrategy.Sized sz al).expectSize msg = .ret sz := rfl

@[scoped grind =] theorem expectAlign_sized (sz : Size) (al : Align) (msg : String) :
    (LayoutStrategy.Sized sz al).expectAlign msg = .ret al := rfl

@[scoped grind =] theorem assertM_true (msg : String) :
    assertM true msg = .ret () := rfl

@[scoped grind =] theorem ensureElseUb_true {m : Type → Type} [Monad m]
    [MonadExceptOf TerminationInfo m] (msg : String) :
    ensureElseUb (m := m) true msg = pure () := rfl

theorem exceptT_bind_ok {E : EffectSig} {ε α β : Type}
    {m : ExceptT ε (ITree E) α} {a : α} (f : α → ExceptT ε (ITree E) β)
    (hm : m.run = .ret (.ok a)) :
    (m >>= f).run = (f a).run := by
  rw [exceptT_bind_run, hm]; rfl

theorem exceptT_bind_error {E : EffectSig} {ε α β : Type}
    {m : ExceptT ε (ITree E) α} {e : ε} (f : α → ExceptT ε (ITree E) β)
    (hm : m.run = .ret (.error e)) :
    (m >>= f).run = .ret (.error e) := by
  rw [exceptT_bind_run, hm]; rfl

@[scoped grind =] theorem bind_liftPanic_lang_ret {M : Type} [Memory M] {α β : Type} (x : α)
    (f : Except TerminationInfo α →
      ITree (LangStepSig M) (Except TerminationInfo β)) :
    ITree.bind (liftM (m := PanicM) (n := LangStepM M) (ITree.ret x)) f =
      f (.ok x) := rfl

theorem liftPanic_res_bind_ret {α β : Type} {p : PanicM α} {a : α}
    (f : α → ResultPanicM β) (hp : p = .ret a) :
    (liftM p >>= f : ResultPanicM β).run = (f a).run := by
  rw [hp]; rfl

theorem liftPanic_nd_bind_ret {Prov α β : Type} {p : PanicM α} {a : α}
    (f : α → NdResultM Prov β) (hp : p = .ret a) :
    (liftM p >>= f : NdResultM Prov β).run = (f a).run := by
  rw [hp]; rfl

theorem liftPanic_lang_bind_ret {M : Type} [Memory M] {α β : Type} {p : PanicM α} {a : α}
    (f : α → LangStepM M β) (hp : p = .ret a) :
    (liftM p >>= f : LangStepM M β).run = (f a).run := by
  rw [hp]; rfl

theorem liftResult_nd_bind_ok {Prov α β : Type} {r : ResultPanicM α} {a : α}
    (f : α → NdResultM Prov β) (hr : r.run = .ret (.ok a)) :
    (liftM r >>= f : NdResultM Prov β).run = (f a).run := by
  change ITree.bind (ITree.liftPanic r.run) (ExceptT.bindCont f) = (f a).run
  rw [hr]; rfl

theorem liftResult_lang_bind_ok {M : Type} [Memory M] {α β : Type} {r : ResultPanicM α} {a : α}
    (f : α → LangStepM M β) (hr : r.run = .ret (.ok a)) :
    (liftM r >>= f : LangStepM M β).run = (f a).run := by
  change ITree.bind (ITree.liftPanic r.run) (ExceptT.bindCont f) = (f a).run
  rw [hr]; rfl

theorem resultPanicM_unwrapM_ok {α : Type} {r : ResultPanicM α} {a : α}
    (hr : r.run = .ret (.ok a)) :
    ResultPanicM.unwrapM r = .ret a := by
  unfold ResultPanicM.unwrapM ResultM.unwrapM
  change ITree.bind r.run _ = _
  rw [hr]; rfl

theorem specMap_indexAtM_of_get {K V : Type} [Ord K] {m : SpecMap K V} {k : K} {v : V}
    (h : m.get k = some v) : m.indexAtM k = .ret v := by
  unfold SpecMap.indexAtM; rw [h]; rfl

theorem specMap_indexAtM_of_none {K V : Type} [Ord K] {m : SpecMap K V} {k : K}
    (h : m.get k = none) : m.indexAtM k = specPanic "Map::index_at: missing key" := by
  unfold SpecMap.indexAtM; rw [h]; rfl

@[scoped grind =] theorem size_fromBytes_specList_len {α : Type} (xs : List α) (msg : String) :
    (Size.fromBytes (SpecList.len xs)).unwrapM msg = .ret ⟨xs.length⟩ := by
  have hfs : Size.fromBytes (SpecList.len xs) = some ⟨xs.length⟩ := by
    unfold Size.fromBytes SpecList.len
    have hnot : ¬ (Int.ofNat xs.length < 0) := by simp only [Int.ofNat_eq_natCast]; omega
    simp only [hnot, ↓reduceIte]; rfl
  rw [hfs]; rfl

private theorem size_fromBytes_specList_len_eq {α : Type} {xs : List α} {sz : Size}
    (h : xs.length = sz.raw) (msg : String) :
    (Size.fromBytes (SpecList.len xs)).unwrapM msg = .ret sz := by
  rw [size_fromBytes_specList_len]
  cases sz; dsimp only at h; subst h; rfl

theorem NdResultMWp.bind {Prov α β : Type} {Q : β → Prop} {A : Prop}
    {m : NdResultM Prov α} {f : α → NdResultM Prov β}
    (hm : NdResultMWp (fun a => NdResultMWp Q A (f a)) A m) :
    NdResultMWp Q A (m >>= f) := by
  unfold NdResultMWp at hm ⊢
  change SpecTreeWp _ (ITree.bind m.run (ExceptT.bindCont f))
  generalize m.run = t at hm ⊢
  induction t with
  | ret r =>
      cases r with
      | ok a => exact hm
      | error e => cases e <;> exact hm
  | vis q k ih =>
      cases q with
      | panic _ => exact False.elim hm
      | write _ _ => exact False.elim hm
      | pick _ _ _ => exact fun x => ih x (hm x)
      | predict _ _ =>
          rcases hm with ⟨x, hx⟩
          exact ⟨x, ih x hx⟩

/-! ## 2. `expandNonAtomic`, `ConcurrentMemory`, `handleRaceMemCastReq` & `stepUntilYield` -/

@[scoped grind =] theorem expandNonAtomic_ret {M : Type} [inst : Memory M] {α : Type} (a : α) :
    expandNonAtomic (M := M) (.ret a) = .ret a := rfl

@[scoped grind =] theorem expandNonAtomic_load_none {M : Type} [inst : Memory M] {α : Type}
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align)
    (k : SpecList (AbstractByte inst.Provenance) → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.load ptr len align .None))) k) =
      .vis (.inr (.inl (.beginNaLoad ptr len align))) (fun (bytes, tokOpt) =>
        match tokOpt with
        | some tok =>
          .vis (.inl (.inr .yield)) fun () =>
            .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k bytes)
        | none => expandNonAtomic (k bytes)) := rfl

@[scoped grind =] theorem expandNonAtomic_store_none {M : Type} [inst : Memory M] {α : Type}
    (ptr : ThinPointer inst.Provenance) (bytes : SpecList (AbstractByte inst.Provenance))
    (align : Align) (k : Unit → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.store ptr bytes align .None))) k) =
      .vis (.inr (.inl (.beginNaStore ptr bytes align))) (fun
        | some tok =>
          .vis (.inl (.inr .yield)) fun () =>
            .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k ())
        | none => expandNonAtomic (k ())) := rfl

private theorem expandNonAtomic_storeUnwrap_none {M : Type} [inst : Memory M] {α : Type}
    (ptr : ThinPointer inst.Provenance) (bytes : SpecList (AbstractByte inst.Provenance))
    (align : Align) (k : Unit → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.storeUnwrap ptr bytes align .None))) k) =
      .vis (.inr (.inl (.beginNaStoreUnwrap ptr bytes align))) (fun
        | some tok =>
          .vis (.inl (.inr .yield)) fun () =>
            .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k ())
        | none => expandNonAtomic (k ())) := rfl

@[scoped grind =] theorem expandNonAtomic_deallocate {M : Type} [inst : Memory M] {α : Type}
    (ptr : ThinPointer inst.Provenance) (kind : AllocationKind) (sz : Size) (al : Align)
    (k : Unit → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.deallocate ptr kind sz al))) k) =
      .vis (.inr (.inl (.base (.deallocate ptr kind sz al))))
        (fun r => expandNonAtomic (k r)) := rfl

@[scoped grind =] theorem expandNonAtomic_allocate {M : Type} [inst : Memory M] {α : Type}
    (kind : AllocationKind) (sz : Size) (al : Align)
    (k : ThinPointer inst.Provenance → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.allocate kind sz al))) k) =
      .vis (.inr (.inl (.base (.allocate kind sz al))))
        (fun r => expandNonAtomic (k r)) := rfl

@[scoped grind =] theorem expandNonAtomic_endCall {M : Type} [inst : Memory M] {α : Type}
    (ex : inst.FrameExtra) (k : Unit → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.endCall ex))) k) =
      .vis (.inr (.inl (.base (.endCall ex)))) (fun r => expandNonAtomic (k r)) := rfl

private theorem concurrentMemory_endAccess_singleton {M : Type} [Memory M]
    (mm : M) (tok : AccessId) (acc : Access) (nextId : AccessId) :
    (ConcurrentMemory.endAccess
      { memory := mm, active_accesses := [(tok, acc)], next_access_id := nextId } tok).run =
    .ret (.ok { memory := mm, active_accesses := [], next_access_id := nextId }) := by
  unfold ConcurrentMemory.endAccess
  have heq : (tok == tok) = true := beq_self_eq_true tok
  have hne : (tok != tok) = false := bne_self_eq_false tok
  simp only [ExceptT.run, List.any_cons, List.any_nil, List.filter_cons, List.filter_nil,
    heq, hne, Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem concurrentMemory_beginNaLoad_of_empty_zero
    {cm : ConcurrentMemory (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {sz : Size} {al : Align}
    {bs : List (AbstractByte BasicProv)} {mem' : BasicMem X86_64}
    (hsz : sz.isZero = true)
    (hload : (Memory.load cm.memory ptr sz al).run = .ret (.ok (bs, mem'))) :
    (cm.beginNaLoad ptr sz al).run = .ret (.ok (bs, none, { cm with memory := mem' })) := by
  unfold ConcurrentMemory.beginNaLoad
  rw [exceptT_bind_ok _ hload]
  dsimp only
  rw [hsz]; rfl

private theorem concurrentMemory_beginNaLoad_of_empty_pos
    {cm : ConcurrentMemory (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {prov : BasicProv} {sz : Size} {al : Align}
    {bs : List (AbstractByte BasicProv)} {mem' : BasicMem X86_64}
    (hact : cm.active_accesses = [])
    (hsz : sz.isZero = false)
    (hprov : ptr.provenance = some prov)
    (hload : (Memory.load cm.memory ptr sz al).run = .ret (.ok (bs, mem'))) :
    (cm.beginNaLoad ptr sz al).run =
      .ret (.ok (bs, some cm.next_access_id,
        { memory := mem'
          active_accesses := [(cm.next_access_id, ⟨.Load, .None, prov.1, ptr.addr, sz⟩)]
          next_access_id := cm.next_access_id + 1 })) := by
  unfold ConcurrentMemory.beginNaLoad
  rw [exceptT_bind_ok _ hload]
  dsimp only
  rw [hsz, hprov, hact]; rfl

private theorem concurrentMemory_beginNaStore_of_empty_zero
    {cm : ConcurrentMemory (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {bs : List (AbstractByte BasicProv)} {sz : Size} {al : Align}
    {mem' : BasicMem X86_64}
    (hbs : bs.length = sz.raw) (hsz : sz.isZero = true)
    (hstore : (Memory.store cm.memory ptr bs al).run = .ret (.ok mem')) :
    (cm.beginNaStore ptr bs al).run = .ret (.ok (none, { cm with memory := mem' })) := by
  unfold ConcurrentMemory.beginNaStore
  rw [liftPanic_res_bind_ret _ (size_fromBytes_specList_len_eq hbs _)]
  rw [exceptT_bind_ok _ hstore]
  dsimp only
  rw [hsz]; rfl

private theorem concurrentMemory_beginNaStore_of_empty_pos
    {cm : ConcurrentMemory (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {prov : BasicProv}
    {bs : List (AbstractByte BasicProv)} {sz : Size} {al : Align}
    {mem' : BasicMem X86_64}
    (hact : cm.active_accesses = [])
    (hbs : bs.length = sz.raw) (hsz : sz.isZero = false)
    (hprov : ptr.provenance = some prov)
    (hstore : (Memory.store cm.memory ptr bs al).run = .ret (.ok mem')) :
    (cm.beginNaStore ptr bs al).run =
      .ret (.ok (some cm.next_access_id,
        { memory := mem'
          active_accesses := [(cm.next_access_id, ⟨.Store, .None, prov.1, ptr.addr, sz⟩)]
          next_access_id := cm.next_access_id + 1 })) := by
  unfold ConcurrentMemory.beginNaStore
  rw [liftPanic_res_bind_ret _ (size_fromBytes_specList_len_eq hbs _)]
  rw [exceptT_bind_ok _ hstore]
  dsimp only
  rw [hsz, hprov, hact]; rfl

theorem concurrentMemory_atomicStore_of_empty
    {cm : ConcurrentMemory (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {bs : List (AbstractByte BasicProv)} {sz : Size} {al : Align}
    {mem' : BasicMem X86_64}
    (hact : cm.active_accesses = [])
    (hbs : bs.length = sz.raw)
    (hprov : sz.isZero = false → ptr.provenance.isSome = true)
    (hstore : (Memory.store cm.memory ptr bs al).run = .ret (.ok mem')) :
    (cm.atomicStore ptr bs al).run = .ret (.ok { cm with memory := mem' }) := by
  unfold ConcurrentMemory.atomicStore
  rw [liftPanic_res_bind_ret _ (size_fromBytes_specList_len_eq hbs _)]
  rw [exceptT_bind_ok _ hstore]
  dsimp only
  cases hsz : sz.isZero with
  | true => rfl
  | false =>
      have hp := hprov hsz
      cases hpr : ptr.provenance with
      | none => rw [hpr] at hp; cases hp
      | some prov => simp only [Bool.false_eq_true, ↓reduceIte, hact]; rfl

theorem concurrentMemory_deallocate_of_empty
    {cm : ConcurrentMemory (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {kind : AllocationKind} {sz : Size} {al : Align}
    {mem' : BasicMem X86_64}
    (hact : cm.active_accesses = [])
    (hde : (Memory.deallocate cm.memory ptr kind sz al).run = .ret (.ok mem')) :
    (cm.deallocate ptr kind sz al).run = .ret (.ok { cm with memory := mem' }) := by
  unfold ConcurrentMemory.deallocate
  rw [exceptT_bind_ok _ hde]
  dsimp only
  cases ptr.provenance <;> (simp only [hact, List.any_nil, Bool.false_eq_true, ↓reduceIte]; rfl)

theorem handleRaceMemCastReq_endAccess_singleton
    (mm : BasicMem X86_64) (tok : AccessId) (acc : Access) (nextId : AccessId)
    (ipc : IntPtrCast BasicProv) :
    (SharedMem.handleRaceMemCastReq (M := BasicMem X86_64)
      { mem := { memory := mm, active_accesses := [(tok, acc)], next_access_id := nextId },
        intptrcast := ipc }
      (.inl (.endAccess tok))).run =
    .ret (.ok ((),
      { mem := { memory := mm, active_accesses := [], next_access_id := nextId },
        intptrcast := ipc })) :=
  liftResult_nd_bind_ok _ (concurrentMemory_endAccess_singleton mm tok acc nextId)

theorem handleRaceMemCastReq_beginNaLoad_zero
    {sh : SharedMem (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {sz : Size} {al : Align}
    {bs : List (AbstractByte BasicProv)} {mem' : BasicMem X86_64}
    (hsz : sz.isZero = true)
    (hload : (Memory.load sh.mem.memory ptr sz al).run = .ret (.ok (bs, mem'))) :
    (sh.handleRaceMemCastReq (.inl (.beginNaLoad ptr sz al))).run =
      .ret (.ok ((bs, none), { sh with mem := { sh.mem with memory := mem' } })) :=
  liftResult_nd_bind_ok _ (concurrentMemory_beginNaLoad_of_empty_zero hsz hload)

theorem handleRaceMemCastReq_beginNaLoad_pos
    {sh : SharedMem (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {prov : BasicProv} {sz : Size} {al : Align}
    {bs : List (AbstractByte BasicProv)} {mem' : BasicMem X86_64}
    (hact : sh.mem.active_accesses = [])
    (hsz : sz.isZero = false) (hprov : ptr.provenance = some prov)
    (hload : (Memory.load sh.mem.memory ptr sz al).run = .ret (.ok (bs, mem'))) :
    (sh.handleRaceMemCastReq (.inl (.beginNaLoad ptr sz al))).run =
      .ret (.ok ((bs, some sh.mem.next_access_id),
        { sh with mem :=
            { memory := mem'
              active_accesses := [(sh.mem.next_access_id, ⟨.Load, .None, prov.1, ptr.addr, sz⟩)]
              next_access_id := sh.mem.next_access_id + 1 } })) :=
  liftResult_nd_bind_ok _ (concurrentMemory_beginNaLoad_of_empty_pos hact hsz hprov hload)

theorem handleRaceMemCastReq_beginNaStore_zero
    {sh : SharedMem (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {bs : List (AbstractByte BasicProv)} {sz : Size} {al : Align}
    {mem' : BasicMem X86_64}
    (hbs : bs.length = sz.raw) (hsz : sz.isZero = true)
    (hstore : (Memory.store sh.mem.memory ptr bs al).run = .ret (.ok mem')) :
    (sh.handleRaceMemCastReq (.inl (.beginNaStore ptr bs al))).run =
      .ret (.ok (none, { sh with mem := { sh.mem with memory := mem' } })) :=
  liftResult_nd_bind_ok _ (concurrentMemory_beginNaStore_of_empty_zero hbs hsz hstore)

theorem handleRaceMemCastReq_beginNaStore_pos
    {sh : SharedMem (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {prov : BasicProv}
    {bs : List (AbstractByte BasicProv)} {sz : Size} {al : Align}
    {mem' : BasicMem X86_64}
    (hact : sh.mem.active_accesses = [])
    (hbs : bs.length = sz.raw) (hsz : sz.isZero = false) (hprov : ptr.provenance = some prov)
    (hstore : (Memory.store sh.mem.memory ptr bs al).run = .ret (.ok mem')) :
    (sh.handleRaceMemCastReq (.inl (.beginNaStore ptr bs al))).run =
      .ret (.ok (some sh.mem.next_access_id,
        { sh with mem :=
            { memory := mem'
              active_accesses := [(sh.mem.next_access_id, ⟨.Store, .None, prov.1, ptr.addr, sz⟩)]
              next_access_id := sh.mem.next_access_id + 1 } })) :=
  liftResult_nd_bind_ok _ (concurrentMemory_beginNaStore_of_empty_pos hact hbs hsz hprov hstore)

private theorem handleRaceMemCastReq_beginNaStoreUnwrap_pos
    {sh : SharedMem (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {prov : BasicProv}
    {bs : List (AbstractByte BasicProv)} {sz : Size} {al : Align}
    {mem' : BasicMem X86_64}
    (hact : sh.mem.active_accesses = [])
    (hbs : bs.length = sz.raw) (hsz : sz.isZero = false) (hprov : ptr.provenance = some prov)
    (hstore : (Memory.store sh.mem.memory ptr bs al).run = .ret (.ok mem')) :
    (sh.handleRaceMemCastReq (.inl (.beginNaStoreUnwrap ptr bs al))).run =
      .ret (.ok (some sh.mem.next_access_id,
        { sh with mem :=
            { memory := mem'
              active_accesses := [(sh.mem.next_access_id, ⟨.Store, .None, prov.1, ptr.addr, sz⟩)]
              next_access_id := sh.mem.next_access_id + 1 } })) :=
  liftPanic_nd_bind_ret _
    (resultPanicM_unwrapM_ok
      (concurrentMemory_beginNaStore_of_empty_pos hact hbs hsz hprov hstore))

theorem handleRaceMemCastReq_deallocate_of_empty
    {sh : SharedMem (BasicMem X86_64)}
    {ptr : ThinPointer BasicProv} {kind : AllocationKind} {sz : Size} {al : Align}
    {mem' : BasicMem X86_64}
    (hact : sh.mem.active_accesses = [])
    (hde : (Memory.deallocate sh.mem.memory ptr kind sz al).run = .ret (.ok mem')) :
    (sh.handleRaceMemCastReq (.inl (.base (.deallocate ptr kind sz al)))).run =
      .ret (.ok ((), { sh with mem := { sh.mem with memory := mem' } })) :=
  liftResult_nd_bind_ok _ (concurrentMemory_deallocate_of_empty hact hde)

@[scoped grind =] theorem handleRaceMemCastReq_endCall (sh : SharedMem (BasicMem X86_64))
    (fe : Unit) :
    (sh.handleRaceMemCastReq (.inl (.base (.endCall fe)))).run = .ret (.ok ((), sh)) := rfl

theorem handleRaceMemCastReq_leakCheck_of_ok
    {sh : SharedMem (BasicMem X86_64)}
    (hlk : sh.mem.leakCheck.run = .ret (.ok ())) :
    (sh.handleRaceMemCastReq (.inl (.base .leakCheck))).run = .ret (.ok ((), sh)) :=
  liftResult_nd_bind_ok _ hlk

@[scoped grind =] theorem stepUntilYield_ret_ok (th : Thread (BasicMem X86_64))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64)) :
    stepUntilYield (.ret (.ok th)) sh pool = .ret (.ok (.inl th, sh, pool)) := rfl

@[scoped grind =] theorem stepUntilYield_ret_error (info : TerminationInfo)
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64)) :
    stepUntilYield (.ret (.error info)) sh pool = .ret (.error info) := rfl

theorem stepUntilYield_vis_inr
    (q : (RaceMemCastSig (BasicMem X86_64)).Req)
    (k : (RaceMemCastSig (BasicMem X86_64)).Resp q → PendingStep (BasicMem X86_64))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64)) :
    stepUntilYield (.vis (.inr q) k) sh pool =
      ITree.bind (sh.handleRaceMemCastReq q).run (fun
        | .ok (resp, sh') => stepUntilYield (k resp) sh' pool
        | .error info => .ret (.error info)) := by
  rw [stepUntilYield.eq_def]
  dsimp only [Bind.bind]
  congr 1; funext r; rcases r with _ | ⟨_, _⟩ <;> rfl

@[scoped grind =] theorem stepUntilYield_endAccess_singleton
    (mm : BasicMem X86_64) (tok : AccessId) (acc : Access) (nextId : AccessId)
    (ipc : IntPtrCast BasicProv)
    (tr : PendingStep (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64)) :
    stepUntilYield (mkEndAccessStep tok tr)
      { mem := { memory := mm, active_accesses := [(tok, acc)], next_access_id := nextId },
        intptrcast := ipc } pool =
    stepUntilYield tr
      { mem := { memory := mm, active_accesses := [], next_access_id := nextId },
        intptrcast := ipc } pool := by
  unfold mkEndAccessStep
  rw [stepUntilYield_vis_inr, handleRaceMemCastReq_endAccess_singleton]; rfl

theorem stepUntilYield_expand_load_zero
    (ptr : ThinPointer BasicProv) (sz : Size) (al : Align)
    (k : List (AbstractByte BasicProv) → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64))
    {bs : List (AbstractByte BasicProv)} {mem' : BasicMem X86_64}
    (hsz : sz.isZero = true)
    (hload : (Memory.load sh.mem.memory ptr sz al).run = .ret (.ok (bs, mem'))) :
    stepUntilYield (expandNonAtomic
      (ITree.vis (E := LangStepSig (BasicMem X86_64))
        (.inr (.inl (MemReq.load ptr sz al .None))) k)) sh pool =
    stepUntilYield (expandNonAtomic (k bs))
      { sh with mem := { sh.mem with memory := mem' } } pool := by
  rw [expandNonAtomic_load_none, stepUntilYield_vis_inr,
    handleRaceMemCastReq_beginNaLoad_zero hsz hload]; rfl

theorem stepUntilYield_expand_load_pos
    (ptr : ThinPointer BasicProv) {prov : BasicProv} (sz : Size) (al : Align)
    (k : List (AbstractByte BasicProv) → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64))
    {bs : List (AbstractByte BasicProv)} {mem' : BasicMem X86_64}
    (hact : sh.mem.active_accesses = [])
    (hsz : sz.isZero = false) (hprov : ptr.provenance = some prov)
    (hload : (Memory.load sh.mem.memory ptr sz al).run = .ret (.ok (bs, mem'))) :
    stepUntilYield (expandNonAtomic
      (ITree.vis (E := LangStepSig (BasicMem X86_64))
        (.inr (.inl (MemReq.load ptr sz al .None))) k)) sh pool =
    .ret (.ok (.inr (mkEndAccessStep sh.mem.next_access_id (expandNonAtomic (k bs))),
      { sh with mem :=
          { memory := mem'
            active_accesses := [(sh.mem.next_access_id, ⟨.Load, .None, prov.1, ptr.addr, sz⟩)]
            next_access_id := sh.mem.next_access_id + 1 } },
      pool)) := by
  rw [expandNonAtomic_load_none, stepUntilYield_vis_inr,
    handleRaceMemCastReq_beginNaLoad_pos hact hsz hprov hload]; rfl

theorem stepUntilYield_expand_store_zero
    (ptr : ThinPointer BasicProv) (bs : List (AbstractByte BasicProv)) (sz : Size) (al : Align)
    (k : Unit → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64))
    {mem' : BasicMem X86_64}
    (hbs : bs.length = sz.raw) (hsz : sz.isZero = true)
    (hstore : (Memory.store sh.mem.memory ptr bs al).run = .ret (.ok mem')) :
    stepUntilYield (expandNonAtomic
      (ITree.vis (E := LangStepSig (BasicMem X86_64))
        (.inr (.inl (MemReq.store ptr bs al .None))) k)) sh pool =
    stepUntilYield (expandNonAtomic (k ()))
      { sh with mem := { sh.mem with memory := mem' } } pool := by
  rw [expandNonAtomic_store_none, stepUntilYield_vis_inr,
    handleRaceMemCastReq_beginNaStore_zero hbs hsz hstore]; rfl

theorem stepUntilYield_expand_store_pos
    (ptr : ThinPointer BasicProv) {prov : BasicProv}
    (bs : List (AbstractByte BasicProv)) (sz : Size) (al : Align)
    (k : Unit → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64))
    {mem' : BasicMem X86_64}
    (hact : sh.mem.active_accesses = [])
    (hbs : bs.length = sz.raw) (hsz : sz.isZero = false) (hprov : ptr.provenance = some prov)
    (hstore : (Memory.store sh.mem.memory ptr bs al).run = .ret (.ok mem')) :
    stepUntilYield (expandNonAtomic
      (ITree.vis (E := LangStepSig (BasicMem X86_64))
        (.inr (.inl (MemReq.store ptr bs al .None))) k)) sh pool =
    .ret (.ok (.inr (mkEndAccessStep sh.mem.next_access_id (expandNonAtomic (k ()))),
      { sh with mem :=
          { memory := mem'
            active_accesses := [(sh.mem.next_access_id, ⟨.Store, .None, prov.1, ptr.addr, sz⟩)]
            next_access_id := sh.mem.next_access_id + 1 } },
      pool)) := by
  rw [expandNonAtomic_store_none, stepUntilYield_vis_inr,
    handleRaceMemCastReq_beginNaStore_pos hact hbs hsz hprov hstore]; rfl

theorem stepUntilYield_expand_storeUnwrap_pos
    (ptr : ThinPointer BasicProv) {prov : BasicProv}
    (bs : List (AbstractByte BasicProv)) (sz : Size) (al : Align)
    (k : Unit → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64))
    {mem' : BasicMem X86_64}
    (hact : sh.mem.active_accesses = [])
    (hbs : bs.length = sz.raw) (hsz : sz.isZero = false) (hprov : ptr.provenance = some prov)
    (hstore : (Memory.store sh.mem.memory ptr bs al).run = .ret (.ok mem')) :
    stepUntilYield (expandNonAtomic
      (ITree.vis (E := LangStepSig (BasicMem X86_64))
        (.inr (.inl (MemReq.storeUnwrap ptr bs al .None))) k)) sh pool =
    .ret (.ok (.inr (mkEndAccessStep sh.mem.next_access_id (expandNonAtomic (k ()))),
      { sh with mem :=
          { memory := mem'
            active_accesses := [(sh.mem.next_access_id, ⟨.Store, .None, prov.1, ptr.addr, sz⟩)]
            next_access_id := sh.mem.next_access_id + 1 } },
      pool)) := by
  rw [expandNonAtomic_storeUnwrap_none, stepUntilYield_vis_inr,
    handleRaceMemCastReq_beginNaStoreUnwrap_pos hact hbs hsz hprov hstore]; rfl

theorem stepUntilYield_expand_dealloc
    (ptr : ThinPointer BasicProv) (kind : AllocationKind) (sz : Size) (al : Align)
    (k : Unit → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64))
    {mem' : BasicMem X86_64}
    (hact : sh.mem.active_accesses = [])
    (hde : (Memory.deallocate sh.mem.memory ptr kind sz al).run = .ret (.ok mem')) :
    stepUntilYield (expandNonAtomic
      (ITree.vis (E := LangStepSig (BasicMem X86_64))
        (.inr (.inl (MemReq.deallocate ptr kind sz al))) k)) sh pool =
    stepUntilYield (expandNonAtomic (k ()))
      { sh with mem := { sh.mem with memory := mem' } } pool := by
  rw [expandNonAtomic_deallocate, stepUntilYield_vis_inr,
    handleRaceMemCastReq_deallocate_of_empty hact hde]; rfl

@[scoped grind =] theorem stepUntilYield_expand_endCall
    (fe : Unit)
    (k : Unit → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (sh : SharedMem (BasicMem X86_64)) (pool : SchedulerPool (BasicMem X86_64)) :
    stepUntilYield (expandNonAtomic
      (ITree.vis (E := LangStepSig (BasicMem X86_64)) (.inr (.inl (MemReq.endCall fe))) k))
      sh pool =
    stepUntilYield (expandNonAtomic (k ())) sh pool := by
  rw [expandNonAtomic_endCall, stepUntilYield_vis_inr, handleRaceMemCastReq_endCall]; rfl

theorem stepUntilYield_expand_allocate
    (kind : AllocationKind) (sz : Size) (al : Align)
    (k : ThinPointer BasicProv → ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))))
    (mm : BasicMem X86_64) (next : AccessId) (ipc : IntPtrCast BasicProv)
    (pool : SchedulerPool (BasicMem X86_64))
    (hv : Target.validSize X86_64 sz = true) :
    stepUntilYield (expandNonAtomic
      (ITree.vis (E := LangStepSig (BasicMem X86_64))
        (.inr (.inl (MemReq.allocate kind sz al))) k))
      ⟨⟨mm, [], next⟩, ipc⟩ pool =
    .vis (.pick .int (some {
        start := 1
        «end» := (2 : Int) ^ (Target.ptrSize X86_64).bits.toNat
        divisor := al.bytes })
        (fun addr =>
          if addr ≤ 0 then false
          else if !(al.isAligned addr) then false
          else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64))
            then false
          else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
          else true))
      (fun x =>
        let alloc : Allocation Unit Unit :=
          ⟨List.replicate sz.raw .Uninit, x.val, al, kind, true, ()⟩
        let ptr : ThinPointer BasicProv :=
          ⟨x.val, some (⟨Int.ofNat mm.allocations.length⟩, ())⟩
        stepUntilYield (expandNonAtomic (k ptr))
          ⟨⟨⟨mm.allocations ++ [alloc]⟩, [], next⟩, ipc⟩ pool) := by
  rw [expandNonAtomic_allocate, stepUntilYield_vis_inr]
  dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq, SharedMem.handleMemReq,
    ConcurrentMemory.allocate, Memory.allocate]
  unfold BasicMemory.allocate
  rw [hv]; rfl

theorem alloc_pick_isAligned {mm : BasicMem X86_64} {sz : Size} {al : Align} {addr : Int}
    (hp : (if addr ≤ 0 then false
           else if !(al.isAligned addr) then false
           else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64))
             then false
           else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
           else true) = true) :
    al.isAligned addr = true := by
  by_cases hle : addr ≤ 0
  · simp [hle] at hp
  · simp only [hle, ↓reduceIte] at hp
    cases hal : al.isAligned addr
    · simp [hal] at hp
    · rfl

/-! ## 3. Single-Thread `Machine.step` & `Thread.{evalPlaceLang,evalValueLang}` Stepping -/

theorem pick_unique_tid_zero {M : Type} [Memory M]
    (threads : SpecList (Thread M)) (th : Thread M)
    (hth : threads = [th]) (tid : Int)
    (htid : (match SpecList.get? threads tid with
      | some thread => thread.state == .Enabled
      | none => false) = true) :
    tid = 0 := by
  subst hth
  by_cases hneg : tid < 0
  · simp [SpecList.get?, hneg] at htid
  · cases hnat : tid.toNat with
    | zero =>
        have := Int.toNat_of_nonneg (Int.not_lt.mp hneg)
        omega
    | succ k => simp [SpecList.get?, hneg, hnat] at htid

theorem machine_step_singleThread_run (m : Machine (BasicMem X86_64))
    (th : Thread (BasicMem X86_64))
    (hth : m.threads = [th]) (hen : th.state = .Enabled) :
    ∃ (pred : Int → Bool),
      (∀ id, pred id = match SpecList.get? m.threads id with
        | some thread => thread.state == .Enabled
        | none => false) ∧
      (Machine.step m).run =
        .vis (.pick .int (some { start := 0, «end» := SpecList.len m.threads, divisor := 1 }) pred)
          (fun x =>
            let self1 : Machine (BasicMem X86_64) := { m with active_thread := x.val }
            (do
              let env := self1.toGlobalEnv
              let shared0 : SharedMem (BasicMem X86_64) :=
                { mem := self1.mem, intptrcast := self1.intptrcast }
              let pool0 := self1.toSchedulerPool
              let pendOpt ← liftM (SpecList.indexAtM self1.pending x.val)
              let tr : PendingStep (BasicMem X86_64) ← match pendOpt with
                | some k => pure k
                | none => do
                    let thread0 ← liftM (SpecList.indexAtM self1.threads x.val)
                    pure (expandNonAtomic (thread0.stepLang env).run)
              let (outcome, shared1, pool1) ← ExceptT.mk (stepUntilYield tr shared0 pool0)
              return commitStepOutcome env outcome shared1 pool1 :
                NdResultM BasicProv _).run) := by
  have hany : m.threads.any (fun t => t.state == .Enabled) = true := by
    rw [hth, List.any_cons, hen]; rfl
  unfold Machine.step
  simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [pickInt, ExceptT.bind, ExceptT.bindCont, ExceptT.lift, ExceptT.run, ExceptT.mk,
    Bind.bind, Monad.toBind, liftM, MonadLiftT.monadLift, MonadLift.monadLift, ITree.liftPanic,
    ITree.bind, ITree.pure, Pure.pure, ExceptT.pure, Functor.map, Function.comp]
  refine Exists.intro ?pred (And.intro ?hpred ?hrun)
  case hrun =>
    refine congrArg (ITree.vis (E := MiniRustSig BasicProv) _) (funext fun x => ?_)
    cases SpecList.indexAtM m.pending x.val with
    | vis q _ =>
        cases q with
        | panic _ =>
            dsimp only [ITree.bind]
            exact congrArg (ITree.vis (E := MiniRustSig BasicProv) _) (funext fun r => Empty.elim r)
    | ret pendOpt =>
        cases pendOpt with
        | some k =>
            dsimp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
            congr 1; funext r
            cases r with
            | error _ => rfl
            | ok triple => rcases triple with ⟨outc, sh1, pl1⟩; cases outc <;> rfl
        | none =>
            dsimp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
            cases SpecList.indexAtM m.threads x.val with
            | vis q _ =>
                cases q with
                | panic _ =>
                    dsimp only [Function.comp, ITree.pure, ITree.bind]
                    exact congrArg (ITree.vis (E := MiniRustSig BasicProv) _)
                      (funext fun r => Empty.elim r)
            | ret th0 =>
                dsimp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
                congr 1; funext r
                cases r with
                | error _ => rfl
                | ok triple => rcases triple with ⟨outc, sh1, pl1⟩; cases outc <;> rfl
  case hpred =>
    intro id
    cases SpecList.get? m.threads id <;> rfl

theorem machine_step_none_run (m : Machine (BasicMem X86_64))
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

theorem machine_step_endAccess_run (m : Machine (BasicMem X86_64))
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

@[scoped grind =] theorem evalPlaceLang_local_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (nm : LocalName) :
    th.evalPlaceLang env (.Local nm) = (do
      let cur ← liftM th.curFrame
      let ty ← liftM (cur.func.locals.indexAtM nm)
      let some ptr := cur.locals.get nm
        | throwUb "access to a dead local"
      return (({ ptr := ptr.widen none, aligned := true }, ty), th)) := rfl

@[scoped grind =] theorem evalValueLang_constant_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (c : Constant) (ty : Ty) :
    th.evalValueLang env (.Constant c ty) = (do
      let v ← liftM (env.evalConstant c)
      return ((v, ty), th)) := rfl

@[scoped grind =] theorem evalValueLang_tuple_nil_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (ty : Ty) :
    th.evalValueLang env (.Tuple [] ty) = pure ((.Tuple [], ty), th) := rfl

@[scoped grind =] theorem evalValueLang_load_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (pe : PlaceExpr) :
    th.evalValueLang env (.Load pe) = (do
      let ((place, ty), s1) ← th.evalPlaceLang env pe
      let v ← env.placeLoadLang place ty
      return ((v, ty), s1)) := rfl

@[scoped grind =] theorem evalValueLang_unOp_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (op : UnOp) (arg : ValueExpr) :
    th.evalValueLang env (.UnOp op arg) = (do
      let (ov, s1) ← th.evalValueLang env arg
      let res ← env.evalUnOpLang op ov
      return (res, s1)) := rfl

@[scoped grind =] theorem evalValueLang_binOp_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (op : BinOp) (l r : ValueExpr) :
    th.evalValueLang env (.BinOp op l r) = (do
      let (lv, s1) ← th.evalValueLang env l
      let (rv, s2) ← s1.evalValueLang env r
      let res ← env.evalBinOpLang op lv rv
      return (res, s2)) := rfl

/-- Normalize monad-transformer (`ExceptT` / `OptionT` / `ITree` / `liftM` / `Sized`) chains. -/
macro "mr_monad_norm" : tactic =>
  `(tactic| simp only [exceptT_pure_bind, exceptT_bind_run, itree_bind_optionT_liftM_ret,
    bind_liftPanic_lang_ret, expectSize_sized, expectAlign_sized, assertM_true, ensureElseUb_true,
    pure_bind, bind_assoc])

end

end LeanQbe.T.Frontend.MiniRustSpec
