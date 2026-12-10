/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.AeneasProgramHarness

/-!
# Split-Step `LangSim` & `Thread.stepLang` Address-Relocation Simulation

Proves address-relocation simulation (`LangSim`, `stepUntilYield_of_langSim`, and
`langSim_stepLang`) over unmodified AeneasBelt `MiniRust.Thread.stepLang`,
`MiniRust.expandNonAtomic`, and `MiniRust.stepUntilYield` (`<= std3`, `0` sorry, `0` axiom).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

/-! ## 1. State-Indexed `LangSim` & Split-Step `stepUntilYield (expandNonAtomic _)` Interpreter -/

@[expose] public section

inductive LangSim {α β : Type}
    (R : BasicMem X86_64 → BasicMem X86_64 → α → β → Prop) :
    BasicMem X86_64 → BasicMem X86_64 →
    ITree (LangStepSig (BasicMem X86_64)) α →
    ITree (LangStepSig (BasicMem X86_64)) β → Prop where
  | ret {mm1 mm2 a1 a2} :
      R mm1 mm2 a1 a2 → LangSim R mm1 mm2 (.ret a1) (.ret a2)
  | panic {mm1 mm2 msg k1 k2} :
      LangSim R mm1 mm2 (.vis (.inl (.inl (.panic msg))) k1)
        (.vis (.inl (.inl (.panic msg))) k2)
  | load {mm1 mm2 : BasicMem X86_64} {sz : Size} {al : Align}
      {p1 p2 : ThinPointer BasicProv} {k : Nat}
      (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
      {k1 : SpecList (AbstractByte BasicProv) → ITree (LangStepSig (BasicMem X86_64)) α}
      {k2 : SpecList (AbstractByte BasicProv) → ITree (LangStepSig (BasicMem X86_64)) β} :
      p1 = ⟨(mm1.allocations[k]'hk1).addr, some (⟨Int.ofNat k⟩, ())⟩ →
      p2 = ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩ →
      (mm1.allocations[k]'hk1).live = true →
      (mm2.allocations[k]'hk2).live = true →
      (mm1.allocations[k]'hk1).data = (mm2.allocations[k]'hk2).data →
      (mm2.allocations[k]'hk2).data.length = sz.raw →
      al.isAligned (mm1.allocations[k]'hk1).addr = true →
      al.isAligned (mm2.allocations[k]'hk2).addr = true →
      LangSim R mm1 mm2 (k1 (mm2.allocations[k]'hk2).data) (k2 (mm2.allocations[k]'hk2).data) →
      LangSim R mm1 mm2
        (.vis (.inr (.inl (.load p1 sz al .None))) k1)
        (.vis (.inr (.inl (.load p2 sz al .None))) k2)
  | store {mm1 mm2 : BasicMem X86_64} {sz : Size} {al : Align}
      {p1 p2 : ThinPointer BasicProv} {bs : List (AbstractByte BasicProv)} {k : Nat}
      (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
      {k1 : Unit → ITree (LangStepSig (BasicMem X86_64)) α}
      {k2 : Unit → ITree (LangStepSig (BasicMem X86_64)) β} :
      p1 = ⟨(mm1.allocations[k]'hk1).addr, some (⟨Int.ofNat k⟩, ())⟩ →
      p2 = ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩ →
      bs.length = sz.raw →
      (mm1.allocations[k]'hk1).live = true →
      (mm2.allocations[k]'hk2).live = true →
      (mm1.allocations[k]'hk1).data.length = sz.raw →
      (mm2.allocations[k]'hk2).data.length = sz.raw →
      al.isAligned (mm1.allocations[k]'hk1).addr = true →
      al.isAligned (mm2.allocations[k]'hk2).addr = true →
      LangSim R
        ⟨mm1.allocations.set k { (mm1.allocations[k]'hk1) with data := bs }⟩
        ⟨mm2.allocations.set k { (mm2.allocations[k]'hk2) with data := bs }⟩
        (k1 ()) (k2 ()) →
      LangSim R mm1 mm2
        (.vis (.inr (.inl (.store p1 bs al .None))) k1)
        (.vis (.inr (.inl (.store p2 bs al .None))) k2)
  | deallocStack {mm1 mm2 : BasicMem X86_64} {sz : Size} {al : Align}
      {p1 p2 : ThinPointer BasicProv} {k : Nat}
      (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
      {k1 : Unit → ITree (LangStepSig (BasicMem X86_64)) α}
      {k2 : Unit → ITree (LangStepSig (BasicMem X86_64)) β} :
      p1 = ⟨(mm1.allocations[k]'hk1).addr, some (⟨Int.ofNat k⟩, ())⟩ →
      p2 = ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩ →
      (mm1.allocations[k]'hk1).live = true →
      (mm2.allocations[k]'hk2).live = true →
      (mm1.allocations[k]'hk1).kind = .Stack →
      (mm2.allocations[k]'hk2).kind = .Stack →
      (mm1.allocations[k]'hk1).data.length = sz.raw →
      (mm2.allocations[k]'hk2).data.length = sz.raw →
      (mm1.allocations[k]'hk1).align = al →
      (mm2.allocations[k]'hk2).align = al →
      LangSim R
        ⟨mm1.allocations.set k { (mm1.allocations[k]'hk1) with live := false }⟩
        ⟨mm2.allocations.set k { (mm2.allocations[k]'hk2) with live := false }⟩
        (k1 ()) (k2 ()) →
      LangSim R mm1 mm2
        (.vis (.inr (.inl (.deallocate p1 .Stack sz al))) k1)
        (.vis (.inr (.inl (.deallocate p2 .Stack sz al))) k2)
  | allocStack {mm1 mm2 : BasicMem X86_64} {idx : Nat} {sz : Size} {al : Align}
      {k1 : ThinPointer BasicProv → ITree (LangStepSig (BasicMem X86_64)) α}
      {k2 : ThinPointer BasicProv → ITree (LangStepSig (BasicMem X86_64)) β} :
      sz.raw ≤ 8 →
      al.log2 ≤ 3 →
      Target.validSize X86_64 sz = true →
      (∀ a ∈ mm1.allocations, a.live = true → a.data.length ≤ 8) →
      (mm1.allocations.filter (·.live)).length ≤ 1028 →
      (let addr2 := slotAddr 64 idx
       (if addr2 ≤ 0 then false
        else if !(al.isAligned addr2) then false
        else if !(SpecInt.inBounds (addr2 + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
        else if mm2.allocations.any (fun a => a.live && a.overlaps addr2 sz) then false
        else true) = true) →
      (∀ (addr1 : Int), al.isAligned addr1 = true →
        let alloc1 : Allocation Unit Unit :=
          ⟨List.replicate sz.raw .Uninit, addr1, al, .Stack, true, ()⟩
        let alloc2 : Allocation Unit Unit :=
          ⟨List.replicate sz.raw .Uninit, slotAddr 64 idx, al, .Stack, true, ()⟩
        let p1 : ThinPointer BasicProv :=
          ⟨addr1, some (⟨Int.ofNat mm1.allocations.length⟩, ())⟩
        let p2 : ThinPointer BasicProv :=
          ⟨slotAddr 64 idx, some (⟨Int.ofNat mm2.allocations.length⟩, ())⟩
        LangSim R ⟨mm1.allocations ++ [alloc1]⟩ ⟨mm2.allocations ++ [alloc2]⟩ (k1 p1) (k2 p2)) →
      LangSim R mm1 mm2
        (.vis (.inr (.inl (.allocate .Stack sz al))) k1)
        (.vis (.inr (.inl (.allocate .Stack sz al))) k2)
  | endCall {mm1 mm2 : BasicMem X86_64}
      {k1 : Unit → ITree (LangStepSig (BasicMem X86_64)) α}
      {k2 : Unit → ITree (LangStepSig (BasicMem X86_64)) β} :
      LangSim R mm1 mm2 (k1 ()) (k2 ()) →
      LangSim R mm1 mm2
        (.vis (.inr (.inl (.endCall ()))) k1)
        (.vis (.inr (.inl (.endCall ()))) k2)


def OkRel {α β : Type}
    (R : BasicMem X86_64 → BasicMem X86_64 → α → β → Prop)
    (m1 m2 : BasicMem X86_64)
    (r1 : Except TerminationInfo α) (r2 : Except TerminationInfo β) : Prop :=
  match r1, r2 with
  | .ok a1, .ok a2 => R m1 m2 a1 a2
  | .error e1, .error e2 => e1 = e2
  | _, _ => False

end

public section

private theorem LangSim.bind {α₁ β₁ α₂ β₂ : Type}
    {R₁ : BasicMem X86_64 → BasicMem X86_64 → α₁ → β₁ → Prop}
    {R₂ : BasicMem X86_64 → BasicMem X86_64 → α₂ → β₂ → Prop}
    {mm1 mm2 : BasicMem X86_64}
    {t1 : ITree (LangStepSig (BasicMem X86_64)) α₁}
    {t2 : ITree (LangStepSig (BasicMem X86_64)) β₁}
    {f1 : α₁ → ITree (LangStepSig (BasicMem X86_64)) α₂}
    {f2 : β₁ → ITree (LangStepSig (BasicMem X86_64)) β₂}
    (ht : LangSim R₁ mm1 mm2 t1 t2)
    (hf : ∀ m1 m2 a1 a2, R₁ m1 m2 a1 a2 → LangSim R₂ m1 m2 (f1 a1) (f2 a2)) :
    LangSim R₂ mm1 mm2 (ITree.bind t1 f1) (ITree.bind t2 f2) := by
  induction ht with
  | ret hr => exact hf _ _ _ _ hr
  | panic => exact .panic
  | load hk1 hk2 hp1 hp2 hl1 hl2 hd hdl hal1 hal2 _ ih =>
      exact .load hk1 hk2 hp1 hp2 hl1 hl2 hd hdl hal1 hal2 ih
  | store hk1 hk2 hp1 hp2 hbs hl1 hl2 hdl1 hdl2 hal1 hal2 _ ih =>
      exact .store hk1 hk2 hp1 hp2 hbs hl1 hl2 hdl1 hdl2 hal1 hal2 ih
  | deallocStack hk1 hk2 hp1 hp2 hl1 hl2 hkd1 hkd2 hdl1 hdl2 ha1 ha2 _ ih =>
      exact .deallocStack hk1 hk2 hp1 hp2 hl1 hl2 hkd1 hkd2 hdl1 hdl2 ha1 ha2 ih
  | allocStack hsz hal hv hl8 hcnt hv2 _ ih =>
      exact .allocStack hsz hal hv hl8 hcnt hv2 ih
  | endCall _ ih =>
      exact .endCall ih


private theorem LangSim.bindExcept {α₁ β₁ α₂ β₂ : Type}
    {R₁ : BasicMem X86_64 → BasicMem X86_64 → α₁ → β₁ → Prop}
    {R₂ : BasicMem X86_64 → BasicMem X86_64 → α₂ → β₂ → Prop}
    {mm1 mm2 : BasicMem X86_64}
    {m1 : LangStepM (BasicMem X86_64) α₁}
    {m2 : LangStepM (BasicMem X86_64) β₁}
    {f1 : α₁ → LangStepM (BasicMem X86_64) α₂}
    {f2 : β₁ → LangStepM (BasicMem X86_64) β₂}
    (hm : LangSim (OkRel R₁) mm1 mm2 m1.run m2.run)
    (hf : ∀ m1' m2' a1 a2, R₁ m1' m2' a1 a2 →
      LangSim (OkRel R₂) m1' m2' (f1 a1).run (f2 a2).run) :
    LangSim (OkRel R₂) mm1 mm2 (m1 >>= f1).run (m2 >>= f2).run := by
  change LangSim _ mm1 mm2 (ITree.bind m1.run (ExceptT.bindCont f1))
    (ITree.bind m2.run (ExceptT.bindCont f2))
  refine LangSim.bind hm fun m1' m2' r1 r2 hr => ?_
  cases r1 <;> cases r2
  · cases hr; exact .ret rfl
  · exact False.elim hr
  · exact False.elim hr
  · exact hf m1' m2' _ _ hr

theorem beginNaStore_at_slot {mm : BasicMem X86_64} {next : AccessId}
    {k : Nat} {sz : Size} {al : Align} {bs : List (AbstractByte BasicProv)}
    {p : ThinPointer BasicProv}
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hbs : bs.length = sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (ConcurrentMemory.beginNaStore (M := BasicMem X86_64) ⟨mm, [], next⟩ p bs al).run =
      let mm' : BasicMem X86_64 :=
        ⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩
      if sz.isZero then
        .ret (.ok (none, ⟨mm', [], next⟩))
      else
        let acc : Access := ⟨.Store, .None, ⟨Int.ofNat k⟩, (mm.allocations[k]'hk).addr, sz⟩
        .ret (.ok (some next, ⟨mm', [(next, acc)], next + 1⟩)) := by
  have hmStore := basicMem_memStore_at_slot hk hbs hlive hlen hal
  subst hp
  have hfrom : (Size.fromBytes (SpecList.len bs)).unwrapM
      "ConcurrentMemory.beginNaStore: negative bytes length" = .ret sz := by
    have hfs : Size.fromBytes (SpecList.len bs) = some sz := by
      unfold Size.fromBytes SpecList.len
      have hnot : ¬ (Int.ofNat bs.length < 0) := by simp only [Int.ofNat_eq_natCast]; omega
      simp only [hnot, ↓reduceIte]
      cases sz; dsimp only at hbs; subst hbs; rfl
    rw [hfs]; rfl
  unfold ConcurrentMemory.beginNaStore
  rw [hfrom]
  dsimp only [MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
    Pure.pure, ExceptT.pure, ITree.bind, ITree.pure]
  change ITree.bind (Memory.store mm _ bs al).run _ = _
  rw [hmStore]
  dsimp only [ITree.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
  cases hszZ : sz.isZero <;> rfl

private theorem beginNaLoad_at_slot {mm : BasicMem X86_64} {next : AccessId}
    {k : Nat} {sz : Size} {al : Align} {p : ThinPointer BasicProv}
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (ConcurrentMemory.beginNaLoad (M := BasicMem X86_64) ⟨mm, [], next⟩ p sz al).run =
      if sz.isZero then
        .ret (.ok ((mm.allocations[k]'hk).data, none, ⟨mm, [], next⟩))
      else
        let acc : Access := ⟨.Load, .None, ⟨Int.ofNat k⟩, (mm.allocations[k]'hk).addr, sz⟩
        .ret (.ok ((mm.allocations[k]'hk).data, some next, ⟨mm, [(next, acc)], next + 1⟩)) := by
  have hmLoad := basicMem_memLoad_at_slot hk hlive hlen hal
  subst hp
  unfold ConcurrentMemory.beginNaLoad
  change ITree.bind (Memory.load mm _ sz al).run _ = _
  rw [hmLoad]
  dsimp only [ITree.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
  cases hszZ : sz.isZero <;> rfl

theorem handleRaceMemCastReq_beginNaLoad {mm : BasicMem X86_64} {next : AccessId}
    {ipc : IntPtrCast BasicProv} {k : Nat} {sz : Size} {al : Align} {p : ThinPointer BasicProv}
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (SharedMem.handleRaceMemCastReq (M := BasicMem X86_64) ⟨⟨mm, [], next⟩, ipc⟩
      (.inl (.beginNaLoad p sz al))).run =
      if sz.isZero then
        .ret (.ok (((mm.allocations[k]'hk).data, none), ⟨⟨mm, [], next⟩, ipc⟩))
      else
        let acc : Access := ⟨.Load, .None, ⟨Int.ofNat k⟩, (mm.allocations[k]'hk).addr, sz⟩
        .ret (.ok (((mm.allocations[k]'hk).data, some next),
          ⟨⟨mm, [(next, acc)], next + 1⟩, ipc⟩)) := by
  have hna := beginNaLoad_at_slot (next := next) hk hp hlive hlen hal
  dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
    Pure.pure, ExceptT.pure]
  change ITree.bind
    (ITree.liftPanic
      (ConcurrentMemory.beginNaLoad (M := BasicMem X86_64) ⟨mm, [], next⟩ p sz al).run)
    _ = _
  rw [hna]
  cases sz.isZero <;> rfl

theorem handleRaceMemCastReq_beginNaStore {mm : BasicMem X86_64} {next : AccessId}
    {ipc : IntPtrCast BasicProv} {k : Nat} {sz : Size} {al : Align}
    {bs : List (AbstractByte BasicProv)} {p : ThinPointer BasicProv}
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hbs : bs.length = sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (SharedMem.handleRaceMemCastReq (M := BasicMem X86_64) ⟨⟨mm, [], next⟩, ipc⟩
      (.inl (.beginNaStore p bs al))).run =
      if sz.isZero then
        .ret (.ok (none,
          ⟨⟨⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩, [], next⟩, ipc⟩))
      else
        let acc : Access := ⟨.Store, .None, ⟨Int.ofNat k⟩, (mm.allocations[k]'hk).addr, sz⟩
        .ret (.ok (some next,
          ⟨⟨⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩,
            [(next, acc)], next + 1⟩, ipc⟩)) := by
  have hna := beginNaStore_at_slot (next := next) hk hp hbs hlive hlen hal
  dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
    Pure.pure, ExceptT.pure]
  change ITree.bind
    (ITree.liftPanic
      (ConcurrentMemory.beginNaStore (M := BasicMem X86_64) ⟨mm, [], next⟩ p bs al).run)
    _ = _
  rw [hna]
  cases sz.isZero <;> rfl

theorem handleRaceMemCastReq_deallocate {mm : BasicMem X86_64} {next : AccessId}
    {ipc : IntPtrCast BasicProv} {k : Nat} {sz : Size} {al : Align} {p : ThinPointer BasicProv}
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hkind : (mm.allocations[k]'hk).kind = .Stack)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : (mm.allocations[k]'hk).align = al) :
    (SharedMem.handleRaceMemCastReq (M := BasicMem X86_64) ⟨⟨mm, [], next⟩, ipc⟩
      (.inl (.base (.deallocate p .Stack sz al)))).run =
      .ret (.ok ((),
        ⟨⟨⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩,
          [], next⟩, ipc⟩)) := by
  have hmd := basicMem_memDealloc_at_slot hk hlive hkind hlen hal
  subst hp
  dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq,
    SharedMem.handleMemReq,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
    Pure.pure, ExceptT.pure]
  change ITree.bind
    (ITree.liftPanic (ConcurrentMemory.deallocate (M := BasicMem X86_64)
      ⟨mm, [], next⟩ _ .Stack sz al).run) _ = _
  unfold ConcurrentMemory.deallocate
  change ITree.bind
    (ITree.liftPanic (ITree.bind (Memory.deallocate mm _ .Stack sz al).run _)) _ = _
  rw [hmd]
  rfl

private theorem expandNonAtomic_ret {M : Type} [inst : Memory M] {α : Type} (a : α) :
    expandNonAtomic (M := M) (.ret a) = .ret a := rfl

private theorem expandNonAtomic_load {M : Type} [inst : Memory M] {α : Type}
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align)
    (k : SpecList (AbstractByte inst.Provenance) → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.load ptr len align .None))) k) =
      .vis (.inr (.inl (.beginNaLoad ptr len align))) (fun (bytes, tokOpt) =>
        match tokOpt with
        | some tok =>
          .vis (.inl (.inr .yield)) fun () =>
            .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k bytes)
        | none => expandNonAtomic (k bytes)) := rfl

private theorem expandNonAtomic_store {M : Type} [inst : Memory M] {α : Type}
    (ptr : ThinPointer inst.Provenance) (bytes : SpecList (AbstractByte inst.Provenance))
    (align : Align) (k : Unit → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.store ptr bytes align .None))) k) =
      .vis (.inr (.inl (.beginNaStore ptr bytes align))) (fun
        | some tok =>
          .vis (.inl (.inr .yield)) fun () =>
            .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k ())
        | none => expandNonAtomic (k ())) := rfl

private theorem expandNonAtomic_deallocate {M : Type} [inst : Memory M] {α : Type}
    (ptr : ThinPointer inst.Provenance) (kind : AllocationKind) (sz : Size) (al : Align)
    (k : Unit → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.deallocate ptr kind sz al))) k) =
      .vis (.inr (.inl (.base (.deallocate ptr kind sz al))))
        (fun r => expandNonAtomic (k r)) := rfl

private theorem expandNonAtomic_allocate {M : Type} [inst : Memory M] {α : Type}
    (kind : AllocationKind) (sz : Size) (al : Align)
    (k : ThinPointer inst.Provenance → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.allocate kind sz al))) k) =
      .vis (.inr (.inl (.base (.allocate kind sz al))))
        (fun r => expandNonAtomic (k r)) := rfl

private theorem expandNonAtomic_endCall {M : Type} [inst : Memory M] {α : Type}
    (ex : inst.FrameExtra) (k : Unit → ITree (LangStepSig M) α) :
    expandNonAtomic (.vis (.inr (.inl (.endCall ex))) k) =
      .vis (.inr (.inl (.base (.endCall ex)))) (fun r => expandNonAtomic (k r)) := rfl

/-- Core split-step interpreter bridge: whenever `LangSim R mm1 mm2 t1 t2` holds with empty
`active_accesses` and `SpecTreeWp` holds on `m2`'s `stepUntilYield (expandNonAtomic t2)`
continuation, `m1`'s `stepUntilYield (expandNonAtomic t1)` satisfies `FinSafeStepsIO`
whenever every terminal/yielded post-state pair does. -/
theorem stepUntilYield_of_langSim
    {R : BasicMem X86_64 → BasicMem X86_64 →
      Thread (BasicMem X86_64) → Thread (BasicMem X86_64) → Prop}
    {TermOk : TerminationInfo → String → String → Prop}
    {out err : String}
    {mm1 mm2 : BasicMem X86_64}
    {t1 t2 : ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64)))}
    (hSim : LangSim (OkRel R) mm1 mm2 t1 t2)
    {next1 next2 : AccessId}
    {ipc1 ipc2 : IntPtrCast BasicProv}
    {pool1 pool2 : SchedulerPool (BasicMem X86_64)}
    {post1 : (Thread (BasicMem X86_64) ⊕ PendingStep (BasicMem X86_64)) ×
      SharedMem (BasicMem X86_64) × SchedulerPool (BasicMem X86_64) → Machine (BasicMem X86_64)}
    {post2 : (Thread (BasicMem X86_64) ⊕ PendingStep (BasicMem X86_64)) ×
      SharedMem (BasicMem X86_64) × SchedulerPool (BasicMem X86_64) → Machine (BasicMem X86_64)}
    {Next2 : Machine (BasicMem X86_64) → Prop}
    (hWp2 : SpecTreeWp
      (fun
        | .ok res2 => Next2 (post2 res2)
        | .error _ => False)
      (stepUntilYield (expandNonAtomic t2)
        ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2))
    (hDone : ∀ mm1' mm2' n1' n2' th1 th2,
      R mm1' mm2' th1 th2 →
      Next2 (post2 (.inl th2, ⟨⟨mm2', [], n2'⟩, ipc2⟩, pool2)) →
      FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
        (Machine.step (post1 (.inl th1, ⟨⟨mm1', [], n1'⟩, ipc1⟩, pool1))).run)
    (hYield : ∀ mm1' mm2' tok1 tok2 acc1 acc2
      (k1' k2' : ITree (LangStepSig (BasicMem X86_64))
        (Except TerminationInfo (Thread (BasicMem X86_64)))),
      LangSim (OkRel R) mm1' mm2' k1' k2' →
      Next2 (post2 (.inr (.vis (.inr (.inl (.endAccess tok2))) (fun () => expandNonAtomic k2')),
        ⟨⟨mm2', [(tok2, acc2)], tok2 + 1⟩, ipc2⟩, pool2)) →
      FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
        (Machine.step
          (post1 (.inr (.vis (.inr (.inl (.endAccess tok1))) (fun () => expandNonAtomic k1')),
            ⟨⟨mm1', [(tok1, acc1)], tok1 + 1⟩, ipc1⟩, pool1))).run) :
    FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
      (ITree.bind
        (stepUntilYield (expandNonAtomic t1) ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1)
        (fun
          | .ok res1 => .ret (.ok (post1 res1))
          | .error e => .ret (.error e))) := by
  induction hSim generalizing next1 next2 with
  | ret hr =>
      rename_i a1 a2
      cases a1 <;> cases a2
      · rw [expandNonAtomic_ret, stepUntilYield.eq_def] at hWp2
        exact False.elim hWp2
      · exact False.elim hr
      · exact False.elim hr
      · rw [expandNonAtomic_ret, stepUntilYield.eq_def] at hWp2 ⊢
        dsimp only [ITree.bind] at hWp2 ⊢
        exact .next _ out err (hDone _ _ next1 next2 _ _ hr hWp2)
  | panic =>
      exact False.elim hWp2
  | @load mm1 mm2 sz al p1 p2 k hk1 hk2 k1 k2 hp1 hp2 hl1 hl2 hd hdl hal1 hal2 hcont ih =>
      have hdl1 : (mm1.allocations[k]'hk1).data.length = sz.raw := by rw [hd]; exact hdl
      have hreq1 := handleRaceMemCastReq_beginNaLoad (next := next1) (ipc := ipc1)
        hk1 hp1 hl1 hdl1 hal1
      have hreq2 := handleRaceMemCastReq_beginNaLoad (next := next2) (ipc := ipc2)
        hk2 hp2 hl2 hdl hal2
      by_cases hsz0 : sz.raw = 0
      · have hszZ : sz.isZero = true := by unfold Size.isZero; simp [hsz0]
        rw [hszZ] at hreq1 hreq2; dsimp only [↓reduceIte] at hreq1 hreq2
        have hstep1 : stepUntilYield
            (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.load p1 sz al .None))) k1))
            ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 =
            stepUntilYield (expandNonAtomic (k1 (mm2.allocations[k]'hk2).data))
              ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 := by
          rw [expandNonAtomic_load, stepUntilYield.eq_def]; dsimp only
          rw [hreq1, hd]; rfl
        have hstep2 : stepUntilYield
            (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.load p2 sz al .None))) k2))
            ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 =
            stepUntilYield (expandNonAtomic (k2 (mm2.allocations[k]'hk2).data))
              ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 := by
          rw [expandNonAtomic_load, stepUntilYield.eq_def]; dsimp only
          rw [hreq2]; rfl
        exact hstep1.symm ▸ ih (hstep2 ▸ hWp2)
      · have hszZ : sz.isZero = false := by
          unfold Size.isZero; exact beq_eq_false_iff_ne.mpr hsz0
        simp only [hszZ, Bool.false_eq_true, ↓reduceIte] at hreq1 hreq2
        let acc1 : Access := ⟨.Load, .None, ⟨Int.ofNat k⟩, (mm1.allocations[k]'hk1).addr, sz⟩
        let acc2 : Access := ⟨.Load, .None, ⟨Int.ofNat k⟩, (mm2.allocations[k]'hk2).addr, sz⟩
        have hstep1 : stepUntilYield
            (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.load p1 sz al .None))) k1))
            ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 =
            .ret (.ok (.inr (.vis (.inr (.inl (.endAccess next1)))
              (fun () => expandNonAtomic (k1 (mm2.allocations[k]'hk2).data))),
              ⟨⟨mm1, [(next1, acc1)], next1 + 1⟩, ipc1⟩, pool1)) := by
          rw [expandNonAtomic_load, stepUntilYield.eq_def]; dsimp only
          rw [hreq1, hd]; dsimp only [Bind.bind, ITree.bind]
          rw [stepUntilYield.eq_def]
        have hstep2 : stepUntilYield
            (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.load p2 sz al .None))) k2))
            ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 =
            .ret (.ok (.inr (.vis (.inr (.inl (.endAccess next2)))
              (fun () => expandNonAtomic (k2 (mm2.allocations[k]'hk2).data))),
              ⟨⟨mm2, [(next2, acc2)], next2 + 1⟩, ipc2⟩, pool2)) := by
          rw [expandNonAtomic_load, stepUntilYield.eq_def]; dsimp only
          rw [hreq2]; dsimp only [Bind.bind, ITree.bind]
          rw [stepUntilYield.eq_def]
        have hWp2' := hstep2 ▸ hWp2
        dsimp only [SpecTreeWp] at hWp2'
        exact hstep1.symm ▸ .next _ out err (hYield mm1 mm2 next1 next2 acc1 acc2 _ _ hcont hWp2')
  | @store mm1 mm2 sz al p1 p2 bs k hk1 hk2 k1 k2
      hp1 hp2 hbs hl1 hl2 hdl1 hdl2 hal1 hal2 hcont ih =>
      have hreq1 := handleRaceMemCastReq_beginNaStore (next := next1) (ipc := ipc1)
        hk1 hp1 hbs hl1 hdl1 hal1
      have hreq2 := handleRaceMemCastReq_beginNaStore (next := next2) (ipc := ipc2)
        hk2 hp2 hbs hl2 hdl2 hal2
      let mm1' : BasicMem X86_64 :=
        ⟨mm1.allocations.set k { (mm1.allocations[k]'hk1) with data := bs }⟩
      let mm2' : BasicMem X86_64 :=
        ⟨mm2.allocations.set k { (mm2.allocations[k]'hk2) with data := bs }⟩
      by_cases hsz0 : sz.raw = 0
      · have hszZ : sz.isZero = true := by unfold Size.isZero; simp [hsz0]
        rw [hszZ] at hreq1 hreq2; dsimp only [↓reduceIte] at hreq1 hreq2
        have hstep1 : stepUntilYield
            (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.store p1 bs al .None))) k1))
            ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 =
            stepUntilYield (expandNonAtomic (k1 ())) ⟨⟨mm1', [], next1⟩, ipc1⟩ pool1 := by
          rw [expandNonAtomic_store, stepUntilYield.eq_def]; dsimp only
          rw [hreq1]; rfl
        have hstep2 : stepUntilYield
            (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.store p2 bs al .None))) k2))
            ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 =
            stepUntilYield (expandNonAtomic (k2 ())) ⟨⟨mm2', [], next2⟩, ipc2⟩ pool2 := by
          rw [expandNonAtomic_store, stepUntilYield.eq_def]; dsimp only
          rw [hreq2]; rfl
        exact hstep1.symm ▸ ih (hstep2 ▸ hWp2)
      · have hszZ : sz.isZero = false := by
          unfold Size.isZero; exact beq_eq_false_iff_ne.mpr hsz0
        simp only [hszZ, Bool.false_eq_true, ↓reduceIte] at hreq1 hreq2
        let acc1 : Access := ⟨.Store, .None, ⟨Int.ofNat k⟩, (mm1.allocations[k]'hk1).addr, sz⟩
        let acc2 : Access := ⟨.Store, .None, ⟨Int.ofNat k⟩, (mm2.allocations[k]'hk2).addr, sz⟩
        have hstep1 : stepUntilYield
            (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.store p1 bs al .None))) k1))
            ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 =
            .ret (.ok (.inr (.vis (.inr (.inl (.endAccess next1)))
              (fun () => expandNonAtomic (k1 ()))),
              ⟨⟨mm1', [(next1, acc1)], next1 + 1⟩, ipc1⟩, pool1)) := by
          rw [expandNonAtomic_store, stepUntilYield.eq_def]; dsimp only
          rw [hreq1]; dsimp only [Bind.bind, ITree.bind]
          rw [stepUntilYield.eq_def]
        have hstep2 : stepUntilYield
            (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.store p2 bs al .None))) k2))
            ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 =
            .ret (.ok (.inr (.vis (.inr (.inl (.endAccess next2)))
              (fun () => expandNonAtomic (k2 ()))),
              ⟨⟨mm2', [(next2, acc2)], next2 + 1⟩, ipc2⟩, pool2)) := by
          rw [expandNonAtomic_store, stepUntilYield.eq_def]; dsimp only
          rw [hreq2]; dsimp only [Bind.bind, ITree.bind]
          rw [stepUntilYield.eq_def]
        have hWp2' := hstep2 ▸ hWp2
        dsimp only [SpecTreeWp] at hWp2'
        exact hstep1.symm ▸ .next _ out err (hYield mm1' mm2' next1 next2 acc1 acc2 _ _ hcont hWp2')
  | @deallocStack mm1 mm2 sz al p1 p2 k hk1 hk2 k1 k2
      hp1 hp2 hl1 hl2 hkd1 hkd2 hdl1 hdl2 ha1 ha2 _ ih =>
      have hreq1 := handleRaceMemCastReq_deallocate (next := next1) (ipc := ipc1)
        hk1 hp1 hl1 hkd1 hdl1 ha1
      have hreq2 := handleRaceMemCastReq_deallocate (next := next2) (ipc := ipc2)
        hk2 hp2 hl2 hkd2 hdl2 ha2
      have hstep1 : stepUntilYield
          (expandNonAtomic (M := BasicMem X86_64)
            (.vis (.inr (.inl (.deallocate p1 .Stack sz al))) k1))
          ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 =
          stepUntilYield (expandNonAtomic (k1 ()))
            ⟨⟨⟨mm1.allocations.set k { (mm1.allocations[k]'hk1) with live := false }⟩,
              [], next1⟩, ipc1⟩ pool1 := by
        rw [expandNonAtomic_deallocate, stepUntilYield.eq_def]; dsimp only
        rw [hreq1]; rfl
      have hstep2 : stepUntilYield
          (expandNonAtomic (M := BasicMem X86_64)
            (.vis (.inr (.inl (.deallocate p2 .Stack sz al))) k2))
          ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 =
          stepUntilYield (expandNonAtomic (k2 ()))
            ⟨⟨⟨mm2.allocations.set k { (mm2.allocations[k]'hk2) with live := false }⟩,
              [], next2⟩, ipc2⟩ pool2 := by
        rw [expandNonAtomic_deallocate, stepUntilYield.eq_def]; dsimp only
        rw [hreq2]; rfl
      exact hstep1.symm ▸ ih (hstep2 ▸ hWp2)
  | @allocStack mm1 mm2 idx sz al k1 k2 hsz hal hv hl8 hcnt hv2 _ ih =>
      have hne1 := basicMem_allocate_nonempty_le8 hsz hal hl8 hcnt
      let distr : IntDistribution := {
        start := 1
        «end» := (2 : Int) ^ (Target.ptrSize X86_64).bits.toNat
        divisor := al.bytes
      }
      let pred (mm : BasicMem X86_64) (addr : Int) : Bool :=
        if addr ≤ 0 then false
        else if !(al.isAligned addr) then false
        else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
        else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
        else true
      have hstep1 : stepUntilYield
          (expandNonAtomic (M := BasicMem X86_64)
            (.vis (.inr (.inl (.allocate .Stack sz al))) k1))
          ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 =
          .vis (.pick .int (some distr) (pred mm1)) (fun x =>
            let alloc1 : Allocation Unit Unit :=
              ⟨List.replicate sz.raw .Uninit, x.val, al, .Stack, true, ()⟩
            let p1 : ThinPointer BasicProv :=
              ⟨x.val, some (⟨Int.ofNat mm1.allocations.length⟩, ())⟩
            stepUntilYield (expandNonAtomic (k1 p1))
              ⟨⟨⟨mm1.allocations ++ [alloc1]⟩, [], next1⟩, ipc1⟩ pool1) := by
        rw [expandNonAtomic_allocate, stepUntilYield.eq_def]
        dsimp only [SharedMem.handleRaceMemCastReq,
          SharedMem.handleRaceMemReq, SharedMem.handleMemReq, ConcurrentMemory.allocate,
          Memory.allocate]
        unfold BasicMemory.allocate
        rw [hv]; rfl
      have hstep2 : stepUntilYield
          (expandNonAtomic (M := BasicMem X86_64)
            (.vis (.inr (.inl (.allocate .Stack sz al))) k2))
          ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 =
          .vis (.pick .int (some distr) (pred mm2)) (fun x =>
            let alloc2 : Allocation Unit Unit :=
              ⟨List.replicate sz.raw .Uninit, x.val, al, .Stack, true, ()⟩
            let p2 : ThinPointer BasicProv :=
              ⟨x.val, some (⟨Int.ofNat mm2.allocations.length⟩, ())⟩
            stepUntilYield (expandNonAtomic (k2 p2))
              ⟨⟨⟨mm2.allocations ++ [alloc2]⟩, [], next2⟩, ipc2⟩ pool2) := by
        rw [expandNonAtomic_allocate, stepUntilYield.eq_def]
        dsimp only [SharedMem.handleRaceMemCastReq,
          SharedMem.handleRaceMemReq, SharedMem.handleMemReq, ConcurrentMemory.allocate,
          Memory.allocate]
        unfold BasicMemory.allocate
        rw [hv]; rfl
      have hWp2' := hstep2 ▸ hWp2
      refine hstep1.symm ▸
        .pick .int (some distr) (pred mm1) out err _ hne1 fun ⟨addr1, hp1⟩ => ?_
      have hal1 : al.isAligned addr1 = true := by
        dsimp only [pred] at hp1
        split at hp1
        · cases hp1
        · split at hp1
          · cases hp1
          · rename_i hna
            cases h : al.isAligned addr1
            · exact False.elim (hna (by simp [h]))
            · rfl
      exact ih addr1 hal1 (hWp2' ⟨slotAddr 64 idx, hv2⟩)
  | @endCall mm1 mm2 k1 k2 _ ih =>
      have hstep1 : stepUntilYield
          (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.endCall ()))) k1))
          ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 =
          stepUntilYield (expandNonAtomic (k1 ())) ⟨⟨mm1, [], next1⟩, ipc1⟩ pool1 := by
        rw [expandNonAtomic_endCall, stepUntilYield.eq_def]; rfl
      have hstep2 : stepUntilYield
          (expandNonAtomic (M := BasicMem X86_64) (.vis (.inr (.inl (.endCall ()))) k2))
          ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 =
          stepUntilYield (expandNonAtomic (k2 ())) ⟨⟨mm2, [], next2⟩, ipc2⟩ pool2 := by
        rw [expandNonAtomic_endCall, stepUntilYield.eq_def]; rfl
      exact hstep1.symm ▸ ih (hstep2 ▸ hWp2)


end

/-! ## 2. `Thread.stepLang` Address-Relocation Simulation for `PureLocalScalarFn` -/

@[expose] public section

def ResAddrInv (addr1 addr2 : Address) (mm1 mm2 : BasicMem X86_64) : Prop :=
  ∃ (h1 : 3 < mm1.allocations.length) (h2 : 3 < mm2.allocations.length),
    (mm1.allocations[3]'h1).addr = addr1 ∧
    (mm2.allocations[3]'h2).addr = addr2


end

public section

private theorem resAddrInv_set {addr1 addr2 : Address} {mm1 mm2 : BasicMem X86_64}
    (hres : ResAddrInv addr1 addr2 mm1 mm2)
    {k : Nat} (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
    (a1 a2 : Allocation Unit Unit)
    (ha1 : a1.addr = (mm1.allocations[k]'hk1).addr)
    (ha2 : a2.addr = (mm2.allocations[k]'hk2).addr) :
    ResAddrInv addr1 addr2 ⟨mm1.allocations.set k a1⟩ ⟨mm2.allocations.set k a2⟩ := by
  obtain ⟨h1, h2, hr1, hr2⟩ := hres
  refine ⟨by simpa using h1, by simpa using h2, ?_, ?_⟩
  · by_cases hk3 : k = 3
    · subst hk3; simp [List.getElem_set_self, ha1, hr1]
    · simpa [List.getElem_set_ne hk3] using hr1
  · by_cases hk3 : k = 3
    · subst hk3; simp [List.getElem_set_self, ha2, hr2]
    · simpa [List.getElem_set_ne hk3] using hr2

private theorem resAddrInv_append {addr1 addr2 : Address} {mm1 mm2 : BasicMem X86_64}
    (hres : ResAddrInv addr1 addr2 mm1 mm2) (a1 a2 : Allocation Unit Unit) :
    ResAddrInv addr1 addr2 ⟨mm1.allocations ++ [a1]⟩ ⟨mm2.allocations ++ [a2]⟩ := by
  obtain ⟨h1, h2, hr1, hr2⟩ := hres
  refine ⟨Nat.lt_trans h1 (by simp), Nat.lt_trans h2 (by simp), ?_, ?_⟩
  · simpa [List.getElem_append_left h1] using hr1
  · simpa [List.getElem_append_left h2] using hr2

private theorem langSim_noMem_refl {α : Type} (mm1 mm2 : BasicMem X86_64)
    (m : LangStepM (BasicMem X86_64) α)
    (hnoMem : (∃ r, m.run = .ret r) ∨ (∃ msg k, m.run = .vis (.inl (.inl (.panic msg))) k)) :
    LangSim (OkRel fun m1' m2' a1 a2 => m1' = mm1 ∧ m2' = mm2 ∧ a1 = a2) mm1 mm2 m.run m.run := by
  rcases hnoMem with ⟨r, hr⟩ | ⟨msg, k, hp⟩
  · rw [hr]
    cases r with
    | ok a => exact .ret ⟨rfl, rfl, rfl⟩
    | error e => exact .ret rfl
  · rw [hp]; exact .panic

private theorem checkValueDerefLang_noMem_of_scalarRoundTrip
    (env : GlobalEnv (BasicMem X86_64)) {ty : Ty} (hrt : ScalarRoundTrip ty)
    (v : Value BasicProv) :
    (∃ r, (env.checkValueDerefLang v ty).run = .ret r) ∨
    (∃ msg k, (env.checkValueDerefLang v ty).run = .vis (.inl (.inl (.panic msg))) k) := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · rw [GlobalEnv.checkValueDerefLang.eq_def]
    cases v
    · exact Or.inl ⟨.ok (), rfl⟩
    all_goals exact Or.inr ⟨_, _, rfl⟩
  · rw [GlobalEnv.checkValueDerefLang.eq_def]
    cases v
    · exact Or.inl ⟨.ok (), rfl⟩
    all_goals exact Or.inr ⟨_, _, rfl⟩
  · rw [GlobalEnv.checkValueDerefLang.eq_def]
    cases v
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl ⟨.ok (), rfl⟩
    all_goals exact Or.inr ⟨_, _, rfl⟩
  · unfold MiniRust.unitTy
    rw [GlobalEnv.checkValueDerefLang.eq_def]
    cases v with
    | Tuple vs =>
        dsimp only
        rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]
        cases vs <;> exact Or.inl ⟨.ok (), rfl⟩
    | _ => exact Or.inr ⟨_, _, rfl⟩

private theorem langSim_bindLiftPanic {α β₁ β₂ : Type}
    {R : BasicMem X86_64 → BasicMem X86_64 →
      Except TerminationInfo β₁ → Except TerminationInfo β₂ → Prop}
    {mm1 mm2 : BasicMem X86_64}
    (t : PanicM α)
    {f1 : α → LangStepM (BasicMem X86_64) β₁}
    {f2 : α → LangStepM (BasicMem X86_64) β₂}
    (hf : ∀ a, LangSim R mm1 mm2 (f1 a).run (f2 a).run) :
    LangSim R mm1 mm2
      ((liftM (m := PanicM) (n := LangStepM (BasicMem X86_64)) t) >>= f1).run
      ((liftM (m := PanicM) (n := LangStepM (BasicMem X86_64)) t) >>= f2).run := by
  cases t with
  | ret a => exact hf a
  | vis q _ => cases q with | panic msg => exact .panic

private theorem langSim_bindLiftResultPanic {α β₁ β₂ : Type}
    {R : BasicMem X86_64 → BasicMem X86_64 →
      Except TerminationInfo β₁ → Except TerminationInfo β₂ → Prop}
    {mm1 mm2 : BasicMem X86_64}
    (hErr : ∀ e, R mm1 mm2 (.error e) (.error e))
    (t : ResultPanicM α)
    {f1 : α → LangStepM (BasicMem X86_64) β₁}
    {f2 : α → LangStepM (BasicMem X86_64) β₂}
    (hf : ∀ a, LangSim R mm1 mm2 (f1 a).run (f2 a).run) :
    LangSim R mm1 mm2
      ((liftM (m := ResultPanicM) (n := LangStepM (BasicMem X86_64)) t) >>= f1).run
      ((liftM (m := ResultPanicM) (n := LangStepM (BasicMem X86_64)) t) >>= f2).run := by
  change LangSim R mm1 mm2
    (ITree.bind (ITree.liftPanic t.run) (ExceptT.bindCont f1))
    (ITree.bind (ITree.liftPanic t.run) (ExceptT.bindCont f2))
  cases t.run with
  | ret r =>
      cases r with
      | ok a => exact hf a
      | error e => exact .ret (hErr e)
  | vis q _ => cases q with | panic msg => exact .panic

private theorem langSim_typedLoad
    (env1 env2 : GlobalEnv (BasicMem X86_64))
    {mm1 mm2 : BasicMem X86_64} {p1 p2 : ThinPointer BasicProv}
    {ty : Ty} {sz : Size} {al alReq : Align} {k : Nat}
    (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout X86_64 = .ret (.Sized sz al))
    (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
    (hp1 : p1 = ⟨(mm1.allocations[k]'hk1).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hp2 : p2 = ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hl1 : (mm1.allocations[k]'hk1).live = true)
    (hl2 : (mm2.allocations[k]'hk2).live = true)
    (hd : (mm1.allocations[k]'hk1).data = (mm2.allocations[k]'hk2).data)
    (hdl2 : (mm2.allocations[k]'hk2).data.length = sz.raw)
    (hal1 : alReq.isAligned (mm1.allocations[k]'hk1).addr = true)
    (hal2 : alReq.isAligned (mm2.allocations[k]'hk2).addr = true) :
    LangSim (OkRel fun m1' m2' v1 v2 => m1' = mm1 ∧ m2' = mm2 ∧ v1 = v2) mm1 mm2
      (env1.typedLoadLang p1 ty alReq .None).run
      (env2.typedLoadLang p2 ty alReq .None).run := by
  unfold GlobalEnv.typedLoadLang
  dsimp only [Memory.T, Memory.targetInst]
  rw [hlay]
  have hliftLay : (liftM (ITree.ret (LayoutStrategy.Sized sz al) : PanicM _) :
      LangStepM (BasicMem X86_64) _) = pure (.Sized sz al) := rfl
  simp only [hliftLay, pure_bind]
  have hliftSz : (liftM ((LayoutStrategy.Sized sz al).expectSize
      "the callers ensure `ty` is sized") : LangStepM (BasicMem X86_64) _) = pure sz := rfl
  simp only [hliftSz, pure_bind]
  have hloadStep :
      LangSim (OkRel fun m1' m2' b1 b2 => m1' = mm1 ∧ m2' = mm2 ∧ b1 = b2) mm1 mm2
        (triggerMem (M := BasicMem X86_64) (.load p1 sz alReq .None)).run
        (triggerMem (M := BasicMem X86_64) (.load p2 sz alReq .None)).run :=
    .load hk1 hk2 hp1 hp2 hl1 hl2 hd hdl2 hal1 hal2
      (.ret (show OkRel _ _ _ (.ok _) (.ok _) from ⟨rfl, rfl, rfl⟩))
  refine LangSim.bindExcept hloadStep ?_
  rintro m1' m2' bytes _ ⟨hm1, hm2, rfl⟩
  subst m1' m2'
  refine langSim_bindLiftPanic _ fun optV => ?_
  cases optV with
  | none => exact .ret rfl
  | some val =>
      dsimp only
      have hirr := checkValue_env_irrel_of_scalarRoundTrip env1 env2 hrt val
      rw [hirr.1, hirr.2]
      refine langSim_bindLiftResultPanic (fun _ => rfl) _ fun _ => ?_
      refine LangSim.bindExcept
        (langSim_noMem_refl mm1 mm2 _ (checkValueDerefLang_noMem_of_scalarRoundTrip env2 hrt val))
        ?_
      rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
      exact .ret ⟨rfl, rfl, rfl⟩

private theorem langSim_typedStore
    (env1 env2 : GlobalEnv (BasicMem X86_64))
    {mm1 mm2 : BasicMem X86_64} {p1 p2 : ThinPointer BasicProv}
    {val : Value BasicProv} {ty : Ty} {sz : Size} {al alReq : Align} {k : Nat}
    (hrt : ScalarRoundTrip ty)
    (hlay? : ty.layout? X86_64 = some (.Sized sz al))
    (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
    (hp1 : p1 = ⟨(mm1.allocations[k]'hk1).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hp2 : p2 = ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hl1 : (mm1.allocations[k]'hk1).live = true)
    (hl2 : (mm2.allocations[k]'hk2).live = true)
    (hdl1 : (mm1.allocations[k]'hk1).data.length = sz.raw)
    (hdl2 : (mm2.allocations[k]'hk2).data.length = sz.raw)
    (hal1 : alReq.isAligned (mm1.allocations[k]'hk1).addr = true)
    (hal2 : alReq.isAligned (mm2.allocations[k]'hk2).addr = true) :
    LangSim (OkRel fun m1' m2' _ _ =>
      ∃ bs, bs.length = sz.raw ∧
        m1' = ⟨mm1.allocations.set k { (mm1.allocations[k]'hk1) with data := bs }⟩ ∧
        m2' = ⟨mm2.allocations.set k { (mm2.allocations[k]'hk2) with data := bs }⟩) mm1 mm2
      (env1.typedStoreLang p1 val ty alReq .None).run
      (env2.typedStoreLang p2 val ty alReq .None).run := by
  unfold GlobalEnv.typedStoreLang
  dsimp only [Memory.T, Memory.targetInst]
  have hirr := (checkValue_env_irrel_of_scalarRoundTrip env1 env2 hrt val).1
  rw [hirr]
  refine langSim_bindLiftPanic _ fun _ => ?_
  refine langSim_bindLiftPanic _ fun _ => ?_
  cases henc : ty.encode X86_64 (Prov := BasicProv) val with
  | vis q _ =>
      cases q with
      | panic msg => exact .panic
  | ret bs =>
      have hbs : bs.length = sz.raw := encode_length_of_scalarRoundTrip hrt hlay? henc
      have hlift : (liftM (ITree.ret bs : PanicM _) : LangStepM (BasicMem X86_64) _) =
          pure bs := rfl
      simp only [hlift, pure_bind]
      exact .store hk1 hk2 hp1 hp2 hbs hl1 hl2 hdl1 hdl2 hal1 hal2
        (.ret (show OkRel _ _ _ (.ok ()) (.ok ()) from ⟨bs, hbs, rfl, rfl⟩))

private theorem evalPlaceLang_local_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (nm : LocalName) :
    th.evalPlaceLang env (.Local nm) = (do
      let cur ← liftM th.curFrame
      let ty ← liftM (cur.func.locals.indexAtM nm)
      let some ptr := cur.locals.get nm
        | throwUb "access to a dead local"
      return (({ ptr := ptr.widen none, aligned := true }, ty), th)) := rfl

theorem evalValueLang_constant_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (c : Constant) (ty : Ty) :
    th.evalValueLang env (.Constant c ty) = (do
      let v ← liftM (env.evalConstant c)
      return ((v, ty), th)) := rfl

theorem evalValueLang_tuple_nil_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (ty : Ty) :
    th.evalValueLang env (.Tuple [] ty) = pure ((.Tuple [], ty), th) := rfl

theorem evalValueLang_load_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (pe : PlaceExpr) :
    th.evalValueLang env (.Load pe) = (do
      let ((place, ty), s1) ← th.evalPlaceLang env pe
      let v ← env.placeLoadLang place ty
      return ((v, ty), s1)) := rfl

theorem evalValueLang_unOp_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (op : UnOp) (arg : ValueExpr) :
    th.evalValueLang env (.UnOp op arg) = (do
      let (ov, s1) ← th.evalValueLang env arg
      let res ← env.evalUnOpLang op ov
      return (res, s1)) := rfl

theorem evalValueLang_binOp_eq {M : Type} [inst : Memory M]
    (th : Thread M) (env : GlobalEnv M) (op : BinOp) (l r : ValueExpr) :
    th.evalValueLang env (.BinOp op l r) = (do
      let (lv, s1) ← th.evalValueLang env l
      let (rv, s2) ← s1.evalValueLang env r
      let res ← env.evalBinOpLang op lv rv
      return (res, s2)) := rfl

private theorem langSim_evalPlace_local
    {pf : ParsedFn} {mm1 mm2 : BasicMem X86_64}
    {callerFr1 callerFr2 fr1 fr2 : StackFrame (BasicMem X86_64)}
    (env1 env2 : GlobalEnv (BasicMem X86_64))
    (hfn1 : fr1.func = pf.fn) (hfn2 : fr2.func = pf.fn)
    (hinv : MemFrameInv pf mm1 mm2 fr1.locals fr2.locals)
    (nm : LocalName) :
    let th1 : Thread (BasicMem X86_64) := ⟨[callerFr1, fr1], .Enabled, []⟩
    let th2 : Thread (BasicMem X86_64) := ⟨[callerFr2, fr2], .Enabled, []⟩
    LangSim (OkRel fun m1' m2' ((pl1, ty1), t1') ((pl2, ty2), t2') =>
      m1' = mm1 ∧ m2' = mm2 ∧ t1' = th1 ∧ t2' = th2 ∧
      ty1 = ty2 ∧ pl1.aligned = true ∧ pl2.aligned = true ∧
      ∃ (sz : Size) (al : Align) (idx : Nat) (s : STy)
        (k : Nat) (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length),
        4 ≤ k ∧
        pf.fn.locals.get nm = some ty1 ∧
        ty1.layout? X86_64 = some (.Sized sz al) ∧
        findLocalIdx pf.localEntries nm = some (idx, s) ∧
        pl1.ptr.thin_pointer = ⟨(mm1.allocations[k]'hk1).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
        pl2.ptr.thin_pointer = ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
        (mm2.allocations[k]'hk2).addr = slotAddr 64 idx ∧
        (mm2.allocations[k]'hk2).live = true ∧
        (mm2.allocations[k]'hk2).kind = .Stack ∧
        (mm2.allocations[k]'hk2).align = al ∧
        (mm2.allocations[k]'hk2).data.length = sz.raw) mm1 mm2
      ((⟨[callerFr1, fr1], .Enabled, []⟩ : Thread (BasicMem X86_64)).evalPlaceLang
        env1 (.Local nm)).run
      ((⟨[callerFr2, fr2], .Enabled, []⟩ : Thread (BasicMem X86_64)).evalPlaceLang
        env2 (.Local nm)).run := by
  intro th1 th2
  rw [evalPlaceLang_local_eq, evalPlaceLang_local_eq]
  have hcur1 : (liftM (⟨[callerFr1, fr1], .Enabled, []⟩ : Thread (BasicMem X86_64)).curFrame :
      LangStepM (BasicMem X86_64) _) = pure fr1 := rfl
  have hcur2 : (liftM (⟨[callerFr2, fr2], .Enabled, []⟩ : Thread (BasicMem X86_64)).curFrame :
      LangStepM (BasicMem X86_64) _) = pure fr2 := rfl
  simp only [hcur1, hcur2, pure_bind, hfn1, hfn2]
  unfold SpecMap.indexAtM Option.unwrapM
  cases htyGet : pf.fn.locals.get nm with
  | none => exact .panic
  | some ty =>
      have hliftTy : (liftM (pure ty : PanicM _) : LangStepM (BasicMem X86_64) _) = pure ty := rfl
      simp only [hliftTy, pure_bind]
      have hrel := hinv.locsRel nm
      cases hg1 : fr1.locals.get nm <;> cases hg2 : fr2.locals.get nm <;> rw [hg1, hg2] at hrel
      · exact .ret rfl
      · exact False.elim hrel
      · exact False.elim hrel
      · obtain ⟨ty', sz, al, idx, s, k, hk1, hk2, hk4, hty', hlay, hfind, hp1, hp2,
          haddr, hlive, hkind, hal, hdl⟩ := hrel
        rw [htyGet] at hty'; injection hty' with htyEq; subst htyEq
        exact .ret (show OkRel _ _ _ (.ok _) (.ok _) from
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, sz, al, idx, s, k, hk1, hk2, hk4,
           rfl, hlay, hfind, hp1, hp2, haddr, hlive, hkind, hal, hdl⟩)

private theorem langSim_evalUnOp_intNeg (env1 env2 : GlobalEnv (BasicMem X86_64))
    (mm1 mm2 : BasicMem X86_64) (vt : Value BasicProv × Ty) :
    LangSim (OkRel fun m1' m2' a1 a2 => m1' = mm1 ∧ m2' = mm2 ∧ a1 = a2) mm1 mm2
      (env1.evalUnOpLang (.Int .Neg) vt).run
      (env2.evalUnOpLang (.Int .Neg) vt).run := by
  rcases vt with ⟨v, opTy⟩
  unfold GlobalEnv.evalUnOpLang
  cases opTy with
  | Int it =>
      cases v with
      | Int i =>
          dsimp only
          refine langSim_bindLiftResultPanic (fun _ => rfl) _ fun resInt => ?_
          have hchk : env1.checkValue (.Int resInt) (.Int it) =
              env2.checkValue (.Int resInt) (.Int it) := by
            rw [GlobalEnv.checkValue.eq_def, GlobalEnv.checkValue.eq_def]
          rw [hchk]
          refine langSim_bindLiftPanic _ fun _ => .ret ⟨rfl, rfl, rfl⟩
      | _ => dsimp only; exact .panic
  | _ => dsimp only; exact .panic

private theorem langSim_evalUnOp_transmuteInt (env1 env2 : GlobalEnv (BasicMem X86_64))
    (mm1 mm2 : BasicMem X86_64) (dst : IntType) (vt : Value BasicProv × Ty) :
    LangSim (OkRel fun m1' m2' a1 a2 => m1' = mm1 ∧ m2' = mm2 ∧ a1 = a2) mm1 mm2
      (env1.evalUnOpLang (.Cast (.Transmute (.Int dst))) vt).run
      (env2.evalUnOpLang (.Cast (.Transmute (.Int dst))) vt).run := by
  rcases vt with ⟨v, oldTy⟩
  unfold GlobalEnv.evalUnOpLang GlobalEnv.evalCastOpLang
  refine langSim_bindLiftPanic _ fun oldLay => ?_
  refine langSim_bindLiftPanic _ fun newLay => ?_
  refine langSim_bindLiftPanic _ fun oldSz => ?_
  refine langSim_bindLiftPanic _ fun newSz => ?_
  by_cases hne : (oldSz != newSz) = true
  · simp only [hne, ↓reduceIte]; exact .ret rfl
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    unfold GlobalEnv.transmuteLang
    refine LangSim.bindExcept (R₁ := fun m1' m2' a1 a2 => m1' = mm1 ∧ m2' = mm2 ∧ a1 = a2) ?_ ?_
    · refine langSim_bindLiftPanic _ fun _ => ?_
      refine langSim_bindLiftPanic _ fun _ => ?_
      refine langSim_bindLiftPanic _ fun _ => ?_
      refine langSim_bindLiftPanic _ fun _ => ?_
      refine langSim_bindLiftPanic _ fun _ => ?_
      refine langSim_bindLiftPanic _ fun _ => ?_
      refine langSim_bindLiftPanic _ fun optV => ?_
      cases optV with
      | none => exact .ret rfl
      | some rv =>
          dsimp only
          have hchk : env1.checkValue rv (.Int dst) = env2.checkValue rv (.Int dst) := by
            rw [GlobalEnv.checkValue.eq_def, GlobalEnv.checkValue.eq_def]; cases rv <;> rfl
          rw [hchk]
          refine langSim_bindLiftResultPanic (fun _ => rfl) _ fun _ => ?_
          have hderef : (∃ r, (env2.checkValueDerefLang rv (.Int dst)).run = .ret r) ∨
              (∃ msg k, (env2.checkValueDerefLang rv (.Int dst)).run =
                .vis (.inl (.inl (.panic msg))) k) := by
            rw [GlobalEnv.checkValueDerefLang.eq_def]
            cases rv
            · exact Or.inl ⟨.ok (), rfl⟩
            all_goals exact Or.inr ⟨_, _, rfl⟩
          have hdEq : env1.checkValueDerefLang rv (.Int dst) =
              env2.checkValueDerefLang rv (.Int dst) := by
            rw [GlobalEnv.checkValueDerefLang.eq_def, GlobalEnv.checkValueDerefLang.eq_def]
            cases rv <;> rfl
          rw [hdEq]
          refine LangSim.bindExcept (langSim_noMem_refl mm1 mm2 _ hderef) ?_
          rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
          exact .ret ⟨rfl, rfl, rfl⟩
    · rintro _ _ val _ ⟨rfl, rfl, rfl⟩
      exact .ret ⟨rfl, rfl, rfl⟩

private theorem langSim_evalBinOp_int (env1 env2 : GlobalEnv (BasicMem X86_64))
    (mm1 mm2 : BasicMem X86_64) (op : IntBinOp)
    (lv rv : Value BasicProv × Ty) :
    LangSim (OkRel fun m1' m2' a1 a2 => m1' = mm1 ∧ m2' = mm2 ∧ a1 = a2) mm1 mm2
      (env1.evalBinOpLang (.Int op) lv rv).run
      (env2.evalBinOpLang (.Int op) lv rv).run := by
  rcases lv with ⟨l, lty⟩; rcases rv with ⟨r, rty⟩
  unfold GlobalEnv.evalBinOpLang
  cases lty with
  | Int it =>
      cases l with
      | Int li =>
          cases r with
          | Int ri =>
              dsimp only
              refine langSim_bindLiftResultPanic (fun _ => rfl) _ fun res => ?_
              exact .ret ⟨rfl, rfl, rfl⟩
          | _ => dsimp only; exact .panic
      | _ => dsimp only; exact .panic
  | _ => dsimp only; exact .panic

private theorem langSim_evalBinOp_rel (env1 env2 : GlobalEnv (BasicMem X86_64))
    (mm1 mm2 : BasicMem X86_64) (rop : RelOp)
    (lv rv : Value BasicProv × Ty) :
    LangSim (OkRel fun m1' m2' a1 a2 => m1' = mm1 ∧ m2' = mm2 ∧ a1 = a2) mm1 mm2
      (env1.evalBinOpLang (.Rel rop) lv rv).run
      (env2.evalBinOpLang (.Rel rop) lv rv).run := by
  rcases lv with ⟨l, lty⟩; rcases rv with ⟨r, rty⟩
  unfold GlobalEnv.evalBinOpLang
  dsimp only
  split
  · exact .ret ⟨rfl, rfl, rfl⟩
  · exact .ret ⟨rfl, rfl, rfl⟩
  · refine langSim_bindLiftPanic _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  · exact .panic

private theorem langSim_evalValue
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    (env1 env2 : GlobalEnv (BasicMem X86_64)) :
    ∀ (fuel : Nat) {ve : ValueExpr} {exprTy : Ty}
      {mm1 mm2 : BasicMem X86_64}
      {callerFr1 callerFr2 fr1 fr2 : StackFrame (BasicMem X86_64)},
      fr1.func = pf.fn → fr2.func = pf.fn →
      MemFrameInv pf mm1 mm2 fr1.locals fr2.locals →
      inferCoreExprTy pf.fn fuel ve = some exprTy →
      let th1 : Thread (BasicMem X86_64) := ⟨[callerFr1, fr1], .Enabled, []⟩
      let th2 : Thread (BasicMem X86_64) := ⟨[callerFr2, fr2], .Enabled, []⟩
      LangSim (OkRel fun m1' m2' (vt1, t1') (vt2, t2') =>
        m1' = mm1 ∧ m2' = mm2 ∧ vt1 = vt2 ∧ t1' = th1 ∧ t2' = th2) mm1 mm2
        (th1.evalValueLang env1 ve).run
        (th2.evalValueLang env2 ve).run
  | 0, _, _, _, _, _, _, _, _, _, _, _, hinf => nomatch hinf
  | fuel + 1, ve, exprTy, mm1, mm2, callerFr1, callerFr2, fr1, fr2, hfn1, hfn2, hinv, hinf => by
      intro th1 th2
      cases ve with
      | Constant c ty =>
          cases c <;> cases ty <;> dsimp only [inferCoreExprTy] at hinf <;> try cases hinf
          · rw [evalValueLang_constant_eq, evalValueLang_constant_eq]
            exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
          · rw [evalValueLang_constant_eq, evalValueLang_constant_eq]
            exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
          · rw [evalValueLang_constant_eq, evalValueLang_constant_eq]
            exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
      | Tuple es ty =>
          cases es with
          | nil =>
              rw [evalValueLang_tuple_nil_eq, evalValueLang_tuple_nil_eq]
              exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
          | cons _ _ => exact nomatch hinf
      | Union _ _ _ => exact nomatch hinf
      | Variant _ _ _ => exact nomatch hinf
      | GetDiscriminant _ => exact nomatch hinf
      | AddrOf _ _ => exact nomatch hinf
      | Load pe =>
          cases pe with
          | Local nm =>
              rw [evalValueLang_load_eq, evalValueLang_load_eq]
              refine LangSim.bindExcept (langSim_evalPlace_local env1 env2 hfn1 hfn2 hinv nm) ?_
              rintro m1' m2' ⟨⟨pl1, ty1⟩, _⟩ ⟨⟨pl2, ty2⟩, _⟩
                ⟨hm1, hm2, rfl, rfl, rfl, halPl1, halPl2,
                 sz, al, idx, s, k, hk1, hk2, _, hty, hlay?, _, hp1, hp2,
                 _, hl2, _, _, hdl2⟩
              subst m1' m2'
              dsimp only
              unfold GlobalEnv.placeLoadLang
              rw [halPl1, halPl2]
              dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hrt := hpure.2.2.2.2.2 nm ty1 hty
              obtain ⟨_, sz', al', hlay?', hlay', _⟩ := hpure.2.2.2.2.2 nm ty1 hty
              rw [hlay?] at hlay?'; injection hlay?' with hls
              injection hls with hszEq halEq; subst hszEq halEq
              have hkShape := forall2_getElem hinv.shape k hk1 hk2
              have hl1 : (mm1.allocations[k]'hk1).live = true := hkShape.2.2.2.1.trans hl2
              refine LangSim.bindExcept
                (langSim_typedLoad env1 env2 hrt hlay' hk1 hk2 hp1 hp2 hl1 hl2 hkShape.1 hdl2
                  (align_one_isAligned _) (align_one_isAligned _)) ?_
              rintro _ _ v _ ⟨rfl, rfl, rfl⟩
              exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
          | _ => exact nomatch hinf
      | UnOp op arg =>
          cases op with
          | Int iop =>
              cases iop with
              | Neg =>
                  dsimp only [inferCoreExprTy, Bind.bind, Option.bind] at hinf
                  cases harg : inferCoreExprTy pf.fn fuel arg <;> rw [harg] at hinf
                  · exact nomatch hinf
                  · rename_i argTy
                    rw [evalValueLang_unOp_eq, evalValueLang_unOp_eq]
                    refine LangSim.bindExcept
                      (langSim_evalValue hpure env1 env2 fuel hfn1 hfn2 hinv harg) ?_
                    rintro m1' m2' ⟨vt1, _⟩ ⟨_, _⟩ ⟨hm1, hm2, rfl, rfl, rfl⟩
                    subst m1' m2'
                    refine LangSim.bindExcept (langSim_evalUnOp_intNeg env1 env2 mm1 mm2 vt1) ?_
                    rintro _ _ res _ ⟨rfl, rfl, rfl⟩
                    exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
              | _ => exact nomatch hinf
          | Cast cop =>
              cases cop with
              | Transmute dstTy =>
                  cases dstTy with
                  | Int dst =>
                      dsimp only [inferCoreExprTy, Bind.bind, Option.bind] at hinf
                      cases harg : inferCoreExprTy pf.fn fuel arg <;> rw [harg] at hinf
                      · exact nomatch hinf
                      · rename_i argTy
                        rw [evalValueLang_unOp_eq, evalValueLang_unOp_eq]
                        refine LangSim.bindExcept
                          (langSim_evalValue hpure env1 env2 fuel hfn1 hfn2 hinv harg) ?_
                        rintro m1' m2' ⟨vt1, _⟩ ⟨_, _⟩ ⟨hm1, hm2, rfl, rfl, rfl⟩
                        subst m1' m2'
                        refine LangSim.bindExcept
                          (langSim_evalUnOp_transmuteInt env1 env2 mm1 mm2 dst vt1) ?_
                        rintro _ _ res _ ⟨rfl, rfl, rfl⟩
                        exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
                  | _ => exact nomatch hinf
              | _ => exact nomatch hinf
          | _ => exact nomatch hinf
      | BinOp op lhs rhs =>
          cases op with
          | Int iop =>
              dsimp only [inferCoreExprTy, Bind.bind, Option.bind] at hinf
              cases hl : inferCoreExprTy pf.fn fuel lhs <;> rw [hl] at hinf
              · exact nomatch hinf
              · rename_i lty
                cases lty with
                | Int _ =>
                    cases hr : inferCoreExprTy pf.fn fuel rhs <;> rw [hr] at hinf
                    · exact nomatch hinf
                    · rw [evalValueLang_binOp_eq, evalValueLang_binOp_eq]
                      refine LangSim.bindExcept
                        (langSim_evalValue hpure env1 env2 fuel hfn1 hfn2 hinv hl) ?_
                      rintro m1' m2' ⟨lvt, _⟩ ⟨_, _⟩ ⟨hm1, hm2, rfl, rfl, rfl⟩
                      subst m1' m2'
                      refine LangSim.bindExcept
                        (langSim_evalValue hpure env1 env2 fuel hfn1 hfn2 hinv hr) ?_
                      rintro m1'' m2'' ⟨rvt, _⟩ ⟨_, _⟩ ⟨hm1', hm2', rfl, rfl, rfl⟩
                      subst m1'' m2''
                      refine LangSim.bindExcept
                        (langSim_evalBinOp_int env1 env2 mm1 mm2 iop lvt rvt) ?_
                      rintro _ _ res _ ⟨rfl, rfl, rfl⟩
                      exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
                | _ => exact nomatch hinf
          | Rel rop =>
              dsimp only [inferCoreExprTy, Bind.bind, Option.bind] at hinf
              by_cases hcmp : (rop == .Cmp) = true
              · rw [hcmp] at hinf; exact nomatch hinf
              · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hinf
                cases hl : inferCoreExprTy pf.fn fuel lhs <;> rw [hl] at hinf
                · exact nomatch hinf
                · cases hr : inferCoreExprTy pf.fn fuel rhs <;> rw [hr] at hinf
                  · exact nomatch hinf
                  · rw [evalValueLang_binOp_eq, evalValueLang_binOp_eq]
                    refine LangSim.bindExcept
                      (langSim_evalValue hpure env1 env2 fuel hfn1 hfn2 hinv hl) ?_
                    rintro m1' m2' ⟨lvt, _⟩ ⟨_, _⟩ ⟨hm1, hm2, rfl, rfl, rfl⟩
                    subst m1' m2'
                    refine LangSim.bindExcept
                      (langSim_evalValue hpure env1 env2 fuel hfn1 hfn2 hinv hr) ?_
                    rintro m1'' m2'' ⟨rvt, _⟩ ⟨_, _⟩ ⟨hm1', hm2', rfl, rfl, rfl⟩
                    subst m1'' m2''
                    refine LangSim.bindExcept
                      (langSim_evalBinOp_rel env1 env2 mm1 mm2 rop lvt rvt) ?_
                    rintro _ _ res _ ⟨rfl, rfl, rfl⟩
                    exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
          | _ => exact nomatch hinf

private theorem langSim_storageDead
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    {addr3_1 addr3_2 : Address}
    {mm1 mm2 : BasicMem X86_64}
    {fr1 fr2 : StackFrame (BasicMem X86_64)}
    (hfn1 : fr1.func = pf.fn) (hfn2 : fr2.func = pf.fn)
    (hinv : MemFrameInv pf mm1 mm2 fr1.locals fr2.locals)
    (hres : ResAddrInv addr3_1 addr3_2 mm1 mm2)
    (nm : LocalName) :
    LangSim (OkRel fun m1' m2' f1' f2' =>
      f1' = { fr1 with locals := (fr1.locals.remove nm).2 } ∧
      f2' = { fr2 with locals := (fr2.locals.remove nm).2 } ∧
      MemFrameInv pf m1' m2' f1'.locals f2'.locals ∧
      ResAddrInv addr3_1 addr3_2 m1' m2' ∧
      f2'.locals.get nm = none) mm1 mm2
      (fr1.storageDeadLang nm).run
      (fr2.storageDeadLang nm).run := by
  unfold StackFrame.storageDeadLang
  dsimp only [Memory.T, Memory.targetInst]
  rw [hfn1, hfn2]
  unfold SpecMap.indexAtM Option.unwrapM
  cases htyGet : pf.fn.locals.get nm with
  | none => exact .panic
  | some ty =>
      have hrt := hpure.2.2.2.2.2 nm ty htyGet
      obtain ⟨_, sz, al, hlay?, hlay, _⟩ := hrt
      have hliftTy : (liftM (pure ty : PanicM _) : LangStepM (BasicMem X86_64) _) = pure ty := rfl
      simp only [hliftTy, pure_bind, hlay]
      have hliftLay : (liftM (ITree.ret (LayoutStrategy.Sized sz al) : PanicM _) :
          LangStepM (BasicMem X86_64) _) = pure (.Sized sz al) := rfl
      simp only [hliftLay, pure_bind]
      have hliftSz : (liftM ((LayoutStrategy.Sized sz al).expectSize
          "WF ensures all locals are sized") : LangStepM (BasicMem X86_64) _) = pure sz := rfl
      have hliftAl : (liftM ((LayoutStrategy.Sized sz al).expectAlign
          "WF ensures all locals are sized") : LangStepM (BasicMem X86_64) _) = pure al := rfl
      simp only [hliftSz, hliftAl, pure_bind]
      have hr1 := specMap_remove_fst_eq_get hinv.sorted1 nm
      have hr2 := specMap_remove_fst_eq_get hinv.sorted2 nm
      have hrel := hinv.locsRel nm
      have hrem1 : fr1.locals.remove nm = (fr1.locals.get nm, (fr1.locals.remove nm).2) :=
        Prod.ext hr1 rfl
      have hrem2 : fr2.locals.remove nm = (fr2.locals.get nm, (fr2.locals.remove nm).2) :=
        Prod.ext hr2 rfl
      rw [hrem1, hrem2]
      dsimp only
      cases hg1 : fr1.locals.get nm <;> cases hg2 : fr2.locals.get nm <;> rw [hg1, hg2] at hrel
      · dsimp only [pure_bind]
        refine .ret ⟨rfl, rfl, ?_, hres, specMap_get_remove_self hinv.sorted2 nm⟩
        refine {
          shape := hinv.shape
          len4 := hinv.len4
          noHeap2 := hinv.noHeap2
          resSlot := hinv.resSlot
          init4 := hinv.init4
          sorted1 := localKeysSorted_remove hinv.sorted1 nm
          sorted2 := localKeysSorted_remove hinv.sorted2 nm
          keysEq := specMap_remove_keys_eq hinv.keysEq nm
          locsRel := fun nm' => by
            by_cases hEq : nm' = nm
            · subst hEq
              rw [specMap_get_remove_self hinv.sorted1 nm',
                  specMap_get_remove_self hinv.sorted2 nm']
              trivial
            · rw [specMap_get_remove_ne hinv.sorted1 hEq, specMap_get_remove_ne hinv.sorted2 hEq]
              exact hinv.locsRel nm'
          liveAbove4 := fun i hi hi4 hli => by
            obtain ⟨nm', hg'⟩ := hinv.liveAbove4 i hi hi4 hli
            have hne : nm' ≠ nm := fun hEq => by subst hEq; rw [hg2] at hg'; cases hg'
            exact ⟨nm', by rwa [specMap_get_remove_ne hinv.sorted2 hne]⟩
          disjLive2 := hinv.disjLive2
        }
      · exact False.elim hrel
      · exact False.elim hrel
      · obtain ⟨ty', sz', al', idx, s, k, hk1, hk2, hk4, hty', hlay?', _, hp1, hp2,
          _, hl2, hkd2, hal2, hdl2⟩ := hrel
        rw [htyGet] at hty'; injection hty' with htyEq; subst htyEq
        rw [hlay?] at hlay?'; injection hlay?' with hls
        injection hls with hszEq halEq; subst hszEq halEq
        have hkShape := forall2_getElem hinv.shape k hk1 hk2
        have hl1 : (mm1.allocations[k]'hk1).live = true := hkShape.2.2.2.1.trans hl2
        have hkd1 : (mm1.allocations[k]'hk1).kind = .Stack := hkShape.2.2.1.trans hkd2
        have hdl1 : (mm1.allocations[k]'hk1).data.length = sz.raw := by
          rw [hkShape.1]; exact hdl2
        have hal1 : (mm1.allocations[k]'hk1).align = al := hkShape.2.1.trans hal2
        have hinv' := memFrameInv_dealloc_remove hinv hk1 hk2 hk4 (hp2 ▸ hg2)
        have hres' := resAddrInv_set hres hk1 hk2
          { (mm1.allocations[k]'hk1) with live := false }
          { (mm2.allocations[k]'hk2) with live := false } rfl rfl
        exact .deallocStack hk1 hk2 hp1 hp2 hl1 hl2 hkd1 hkd2 hdl1 hdl2 hal1 hal2
          (.ret (show OkRel _ _ _ (.ok _) (.ok _) from
            ⟨rfl, rfl, hinv', hres', specMap_get_remove_self hinv.sorted2 nm⟩))

private theorem langSim_storageLive
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    {addr3_1 addr3_2 : Address}
    {mm1 mm2 : BasicMem X86_64}
    {fr1 fr2 : StackFrame (BasicMem X86_64)}
    (hfn1 : fr1.func = pf.fn) (hfn2 : fr2.func = pf.fn)
    (hinv : MemFrameInv pf mm1 mm2 fr1.locals fr2.locals)
    (hres : ResAddrInv addr3_1 addr3_2 mm1 mm2)
    (nm : LocalName) :
    LangSim (OkRel fun m1' m2' f1' f2' =>
      f1'.func = pf.fn ∧ f2'.func = pf.fn ∧
      f1'.stack_pop_action = fr1.stack_pop_action ∧
      f2'.stack_pop_action = fr2.stack_pop_action ∧
      f1'.next_block = fr1.next_block ∧ f2'.next_block = fr2.next_block ∧
      f1'.next_stmt = fr1.next_stmt ∧ f2'.next_stmt = fr2.next_stmt ∧
      MemFrameInv pf m1' m2' f1'.locals f2'.locals ∧
      ResAddrInv addr3_1 addr3_2 m1' m2' ) mm1 mm2
      (fr1.storageLiveLang nm).run
      (fr2.storageLiveLang nm).run := by
  unfold StackFrame.storageLiveLang
  dsimp only [Memory.T, Memory.targetInst]
  refine LangSim.bindExcept (langSim_storageDead hpure hfn1 hfn2 hinv hres nm) ?_
  rintro m1' m2' f1 f2 ⟨hf1Eq, hf2Eq, hinv1, hres1, hnone2⟩
  have hfn1' : f1.func = pf.fn := by rw [hf1Eq]; exact hfn1
  have hfn2' : f2.func = pf.fn := by rw [hf2Eq]; exact hfn2
  rw [hfn1', hfn2']
  unfold SpecMap.indexAtM Option.unwrapM
  cases htyGet : pf.fn.locals.get nm with
  | none => exact .panic
  | some ty =>
      obtain ⟨idx, s, hfind, _⟩ := hpure.1.1 nm ty htyGet
      have hrt := hpure.2.2.2.2.2 nm ty htyGet
      obtain ⟨_, sz, al, hlay?, hlay, hsz8, hal3, hvSz, _⟩ := hrt
      have hliftTy : (liftM (pure ty : PanicM _) : LangStepM (BasicMem X86_64) _) = pure ty := rfl
      simp only [hliftTy, pure_bind, hlay]
      have hliftLay : (liftM (ITree.ret (LayoutStrategy.Sized sz al) : PanicM _) :
          LangStepM (BasicMem X86_64) _) = pure (.Sized sz al) := rfl
      simp only [hliftLay, pure_bind]
      have hliftSz : (liftM ((LayoutStrategy.Sized sz al).expectSize
          "WF ensures all locals are sized") : LangStepM (BasicMem X86_64) _) = pure sz := rfl
      have hliftAl : (liftM ((LayoutStrategy.Sized sz al).expectAlign
          "WF ensures all locals are sized") : LangStepM (BasicMem X86_64) _) = pure al := rfl
      simp only [hliftSz, hliftAl, pure_bind]
      obtain ⟨hl8, hcnt⟩ := memFrameInv_live_bounds hpure hinv1
      have hv2 := memFrameInv_slotAddr_valid hpure hinv1 hnone2 hfind hsz8 hal3
      refine .allocStack hsz8 hal3 hvSz hl8 hcnt hv2 fun addr1 hal1 => ?_
      have hinv2 := memFrameInv_alloc_insert hpure hinv1 hnone2 htyGet hlay? hfind hsz8 hal3 hal1
      have hres2 := resAddrInv_append hres1
        ⟨List.replicate sz.raw .Uninit, addr1, al, .Stack, true, ()⟩
        ⟨List.replicate sz.raw .Uninit, slotAddr 64 idx, al, .Stack, true, ()⟩
      exact .ret (show OkRel _ _ _ (.ok _) (.ok _) from
        ⟨rfl, rfl,
         by simp [hf1Eq], by simp [hf2Eq], by simp [hf1Eq], by simp [hf2Eq],
         by simp [hf1Eq], by simp [hf2Eq], hinv2, hres2⟩)

private theorem langSim_teardownLocals
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    {addr3_1 addr3_2 : Address}
    {mm1 mm2 : BasicMem X86_64}
    {fr1 fr2 : StackFrame (BasicMem X86_64)}
    (hfn1 : fr1.func = pf.fn) (hfn2 : fr2.func = pf.fn)
    (hinv : MemFrameInv pf mm1 mm2 fr1.locals fr2.locals)
    (hres : ResAddrInv addr3_1 addr3_2 mm1 mm2) :
    LangSim (OkRel fun m1' m2' _ _ =>
      ∃ locs1' locs2',
        MemFrameInv pf m1' m2' locs1' locs2' ∧
        ResAddrInv addr3_1 addr3_2 m1' m2') mm1 mm2
      (fr1.teardownLocalsLang).run
      (fr2.teardownLocalsLang).run := by
  unfold StackFrame.teardownLocalsLang
  rw [hinv.keysEq]
  have go : ∀ (ks : List LocalName) {m1 m2 : BasicMem X86_64}
      {f1 f2 : StackFrame (BasicMem X86_64)},
      f1.func = pf.fn → f2.func = pf.fn →
      MemFrameInv pf m1 m2 f1.locals f2.locals →
      ResAddrInv addr3_1 addr3_2 m1 m2 →
      LangSim (OkRel fun m1' m2' f1' f2' =>
        f1'.func = pf.fn ∧ f2'.func = pf.fn ∧
        MemFrameInv pf m1' m2' f1'.locals f2'.locals ∧
        ResAddrInv addr3_1 addr3_2 m1' m2') m1 m2
        (forIn' ks f1 fun loc _ f => do
          let f' ← f.storageDeadLang loc
          pure (ForInStep.yield f') : LangStepM (BasicMem X86_64) _).run
        (forIn' ks f2 fun loc _ f => do
          let f' ← f.storageDeadLang loc
          pure (ForInStep.yield f') : LangStepM (BasicMem X86_64) _).run := by
    intro ks
    induction ks with
    | nil =>
        intro m1 m2 f1 f2 hf1 hf2 hi hr
        exact .ret ⟨hf1, hf2, hi, hr⟩
    | cons loc rest ih =>
        intro m1 m2 f1 f2 hf1 hf2 hi hr
        simp only [List.forIn'_cons, bind_assoc, pure_bind]
        refine LangSim.bindExcept (langSim_storageDead hpure hf1 hf2 hi hr loc) ?_
        rintro m1' m2' f1' f2' ⟨hf1', hf2', hi', hr', _⟩
        have hfn1' : f1'.func = pf.fn := by rw [hf1']; exact hf1
        have hfn2' : f2'.func = pf.fn := by rw [hf2']; exact hf2
        exact ih hfn1' hfn2' hi' hr'
  change LangSim _ mm1 mm2
    ((do
      let fr ← forIn' fr2.locals.keys fr1 fun loc _ f => do
        let f' ← f.storageDeadLang loc
        pure (ForInStep.yield f')
      triggerMem (.endCall fr.extra) : LangStepM (BasicMem X86_64) Unit)).run
    ((do
      let fr ← forIn' fr2.locals.keys fr2 fun loc _ f => do
        let f' ← f.storageDeadLang loc
        pure (ForInStep.yield f')
      triggerMem (.endCall fr.extra) : LangStepM (BasicMem X86_64) Unit)).run
  refine LangSim.bindExcept (go fr2.locals.keys hfn1 hfn2 hinv hres) ?_
  rintro m1' m2' f1' f2' ⟨_, _, hi', hr'⟩
  exact .endCall (.ret (show OkRel _ _ _ (.ok ()) (.ok ()) from ⟨f1'.locals, f2'.locals, hi', hr'⟩))


end

@[expose] public section

/-- Callee-frame pair witness during `pf.fn` execution on `[callerFr, fr]`. -/
structure CalleeFramePair (pf : ParsedFn) (addr3_1 addr3_2 : Address)
    (mm1 mm2 : BasicMem X86_64)
    (callerFr1 callerFr2 : StackFrame (BasicMem X86_64))
    (th1 th2 : Thread (BasicMem X86_64)) where
  fr1 : StackFrame (BasicMem X86_64)
  fr2 : StackFrame (BasicMem X86_64)
  hth1 : th1 = ⟨[callerFr1, fr1], .Enabled, []⟩
  hth2 : th2 = ⟨[callerFr2, fr2], .Enabled, []⟩
  hfn1 : fr1.func = pf.fn
  hfn2 : fr2.func = pf.fn
  hblk : fr1.next_block = fr2.next_block
  hstmt : fr1.next_stmt = fr2.next_stmt
  hpop1 : fr1.stack_pop_action = .BackToCaller (some harnessBb1) none ⟨addr3_1, some (⟨3⟩, ())⟩
  hpop2 : fr2.stack_pop_action = .BackToCaller (some harnessBb1) none ⟨addr3_2, some (⟨3⟩, ())⟩
  hmem : MemFrameInv pf mm1 mm2 fr1.locals fr2.locals
  hres : ResAddrInv addr3_1 addr3_2 mm1 mm2

/-- Post-step outcome relation for `pf.fn`: either still executing inside `pf.fn`
(`CalleeFramePair`), or just returned to `callerFr.jumpToBlock harnessBb1` with matching
8-byte return payload stored in slot `3` and no `.Heap` allocations! -/
def StepPostRel (pf : ParsedFn) (addr3_1 addr3_2 : Address)
    (callerFr1 callerFr2 : StackFrame (BasicMem X86_64))
    (mm1' mm2' : BasicMem X86_64)
    (th1' th2' : Thread (BasicMem X86_64)) : Prop :=
  Nonempty (CalleeFramePair pf addr3_1 addr3_2 mm1' mm2' callerFr1 callerFr2 th1' th2') ∨
  ∃ (h3 : 3 < mm2'.allocations.length),
    th1' = ⟨[callerFr1.jumpToBlock harnessBb1], .Enabled, []⟩ ∧
    th2' = ⟨[callerFr2.jumpToBlock harnessBb1], .Enabled, []⟩ ∧
    RelList AllocShapeEq mm1'.allocations mm2'.allocations ∧
    ResAddrInv addr3_1 addr3_2 mm1' mm2' ∧
    (∀ a ∈ mm2'.allocations, a.live = true → a.kind ≠ .Heap) ∧
    (mm2'.allocations[3]'h3).live = true ∧
    (mm2'.allocations[3]'h3).kind = .Stack ∧
    (mm2'.allocations[3]'h3).align = Align.mk 3 ∧
    (mm2'.allocations[3]'h3).data.length = 8


end

public section

private theorem langSim_evalStatement
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    (env1 env2 : GlobalEnv (BasicMem X86_64))
    {addr3_1 addr3_2 : Address}
    {mm1 mm2 : BasicMem X86_64}
    {callerFr1 callerFr2 : StackFrame (BasicMem X86_64)}
    {th1 th2 : Thread (BasicMem X86_64)}
    (hpair : CalleeFramePair pf addr3_1 addr3_2 mm1 mm2 callerFr1 callerFr2 th1 th2)
    {stmt : Statement} (hswf : CoreStmtWf pf.fn stmt = true) :
    LangSim (OkRel fun m1' m2' t1' t2' =>
      Nonempty (CalleeFramePair pf addr3_1 addr3_2 m1' m2' callerFr1 callerFr2 t1' t2')) mm1 mm2
      (th1.evalStatementLang env1 stmt).run
      (th2.evalStatementLang env2 stmt).run := by
  rcases hpair with ⟨fr1, fr2, rfl, rfl, hfn1, hfn2, hblk, hstmt, hpop1, hpop2, hinv, hres⟩
  cases stmt with
  | SetDiscriminant _ _ => exact nomatch hswf
  | StorageLive nm =>
      unfold Thread.evalStatementLang Thread.mutateCurFrame SpecList.mutateAtM
      have hidx1 : (liftM (SpecList.indexAtM [callerFr1, fr1] (Int.ofNat 2 - 1)) :
          LangStepM (BasicMem X86_64) _) = pure fr1 := rfl
      have hidx2 : (liftM (SpecList.indexAtM [callerFr2, fr2] (Int.ofNat 2 - 1)) :
          LangStepM (BasicMem X86_64) _) = pure fr2 := rfl
      simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, SpecList.len, List.length,
        hidx1, hidx2, pure_bind, bind_assoc]
      refine LangSim.bindExcept (langSim_storageLive hpure hfn1 hfn2 hinv hres nm) ?_
      rintro m1' m2' f1' f2' ⟨hfn1', hfn2', hp1', hp2', hb1', hb2', hs1', hs2', hinv', hres'⟩
      refine .ret (show OkRel _ _ _ (.ok _) (.ok _) from
        ⟨⟨f1', f2', rfl, rfl, hfn1', hfn2',
          hb1'.trans (hblk.trans hb2'.symm), hs1'.trans (hstmt.trans hs2'.symm),
          hp1'.trans hpop1, hp2'.trans hpop2, hinv', hres'⟩⟩)
  | StorageDead nm =>
      unfold Thread.evalStatementLang Thread.mutateCurFrame SpecList.mutateAtM
      have hidx1 : (liftM (SpecList.indexAtM [callerFr1, fr1] (Int.ofNat 2 - 1)) :
          LangStepM (BasicMem X86_64) _) = pure fr1 := rfl
      have hidx2 : (liftM (SpecList.indexAtM [callerFr2, fr2] (Int.ofNat 2 - 1)) :
          LangStepM (BasicMem X86_64) _) = pure fr2 := rfl
      simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, SpecList.len, List.length,
        hidx1, hidx2, pure_bind, bind_assoc]
      refine LangSim.bindExcept (langSim_storageDead hpure hfn1 hfn2 hinv hres nm) ?_
      rintro m1' m2' f1' f2' ⟨hf1', hf2', hinv', hres', _⟩
      refine .ret (show OkRel _ _ _ (.ok _) (.ok _) from
        ⟨⟨f1', f2', rfl, rfl, by rw [hf1']; exact hfn1, by rw [hf2']; exact hfn2,
          by rw [hf1', hf2']; exact hblk, by rw [hf1', hf2']; exact hstmt,
          by rw [hf1']; exact hpop1, by rw [hf2']; exact hpop2, hinv', hres'⟩⟩)
  | PlaceMention pe =>
      cases pe with
      | Local nm =>
          unfold Thread.evalStatementLang
          refine LangSim.bindExcept (langSim_evalPlace_local env1 env2 hfn1 hfn2 hinv nm) ?_
          rintro _ _ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, _⟩
          exact .ret (show OkRel _ _ _ (.ok _) (.ok _) from
            ⟨⟨fr1, fr2, rfl, rfl, hfn1, hfn2, hblk, hstmt, hpop1, hpop2, hinv, hres⟩⟩)
      | _ => exact nomatch hswf
  | Deinit pe =>
      cases pe with
      | Local nm =>
          unfold Thread.evalStatementLang
          refine LangSim.bindExcept (langSim_evalPlace_local env1 env2 hfn1 hfn2 hinv nm) ?_
          rintro m1' m2' ⟨⟨pl1, ty⟩, _⟩ ⟨⟨pl2, _⟩, _⟩
            ⟨hm1, hm2, rfl, rfl, rfl, halPl1, halPl2,
             sz, al, idx, s, k, hk1, hk2, _, hty, hlay?, _, hp1, hp2,
             _, hl2, _, _, hdl2⟩
          subst m1' m2'
          dsimp only
          rw [halPl1, halPl2]
          dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Memory.T, Memory.targetInst]
          have hrt := hpure.2.2.2.2.2 nm ty hty
          obtain ⟨_, sz', al', hlay?', hlay', _⟩ := hpure.2.2.2.2.2 nm ty hty
          rw [hlay?] at hlay?'; injection hlay?' with hls
          injection hls with hszEq halEq; subst hszEq halEq
          rw [hlay']
          have hlLay : (liftM (ITree.ret (LayoutStrategy.Sized sz al) : PanicM _) :
              LangStepM (BasicMem X86_64) _) = pure (.Sized sz al) := rfl
          have hlSz : (liftM ((LayoutStrategy.Sized sz al).expectSize
              "WF ensures deinits are sized") : LangStepM (BasicMem X86_64) _) = pure sz := rfl
          simp only [hlLay, hlSz, pure_bind]
          unfold deinitLang
          have hkShape := forall2_getElem hinv.shape k hk1 hk2
          have hl1 : (mm1.allocations[k]'hk1).live = true := hkShape.2.2.2.1.trans hl2
          have hdl1 : (mm1.allocations[k]'hk1).data.length = sz.raw := by
            rw [hkShape.1]; exact hdl2
          let bs : List (AbstractByte BasicProv) := List.replicate sz.bytesNat .Uninit
          have hbs : bs.length = sz.raw := List.length_replicate
          have hinv' := memFrameInv_store hinv hk1 hk2 (hbs.trans hdl2.symm)
          have hres' := resAddrInv_set hres hk1 hk2
            { (mm1.allocations[k]'hk1) with data := bs }
            { (mm2.allocations[k]'hk2) with data := bs } rfl rfl
          exact .store hk1 hk2 hp1 hp2 hbs hl1 hl2 hdl1 hdl2
            (align_one_isAligned _) (align_one_isAligned _)
            (.ret (show OkRel _ _ _ (.ok _) (.ok _) from
              ⟨⟨fr1, fr2, rfl, rfl, hfn1, hfn2, hblk, hstmt, hpop1, hpop2, hinv', hres'⟩⟩))
      | _ => exact nomatch hswf
  | Validate pe fnEntry =>
      cases pe with
      | Local nm =>
          unfold Thread.evalStatementLang
          refine LangSim.bindExcept (langSim_evalPlace_local env1 env2 hfn1 hfn2 hinv nm) ?_
          rintro m1' m2' ⟨⟨pl1, ty⟩, _⟩ ⟨⟨pl2, _⟩, _⟩
            ⟨hm1, hm2, rfl, rfl, rfl, halPl1, halPl2,
             sz, al, idx, s, k, hk1, hk2, _, hty, hlay?, _, hp1, hp2,
             _, hl2, _, _, hdl2⟩
          subst m1' m2'
          dsimp only
          unfold GlobalEnv.placeLoadLang GlobalEnv.placeStoreLang
          rw [halPl1, halPl2]
          dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hrt := hpure.2.2.2.2.2 nm ty hty
          obtain ⟨_, sz', al', hlay?', hlay', _⟩ := hpure.2.2.2.2.2 nm ty hty
          rw [hlay?] at hlay?'; injection hlay?' with hls
          injection hls with hszEq halEq; subst hszEq halEq
          have hkShape := forall2_getElem hinv.shape k hk1 hk2
          have hl1 : (mm1.allocations[k]'hk1).live = true := hkShape.2.2.2.1.trans hl2
          have hdl1 : (mm1.allocations[k]'hk1).data.length = sz.raw := by
            rw [hkShape.1]; exact hdl2
          refine LangSim.bindExcept
            (langSim_typedLoad env1 env2 hrt hlay' hk1 hk2 hp1 hp2 hl1 hl2 hkShape.1 hdl2
              (align_one_isAligned _) (align_one_isAligned _)) ?_
          rintro m1'' m2'' val0 _ ⟨hm1', hm2', rfl⟩
          subst m1'' m2''
          have hretagSim : LangSim (OkRel fun m1' m2' (v1, t1') (v2, t2') =>
              m1' = mm1 ∧ m2' = mm2 ∧ v1 = v2 ∧
              t1' = ⟨[callerFr1, fr1], .Enabled, []⟩ ∧
              t2' = ⟨[callerFr2, fr2], .Enabled, []⟩) mm1 mm2
              ((⟨[callerFr1, fr1], .Enabled, []⟩ : Thread (BasicMem X86_64)).retagValLang
                env1 val0 ty fnEntry).run
              ((⟨[callerFr2, fr2], .Enabled, []⟩ : Thread (BasicMem X86_64)).retagValLang
                env2 val0 ty fnEntry).run := by
            rcases hrt.1 with rfl | rfl | rfl | rfl
            · rw [Thread.retagValLang.eq_def, Thread.retagValLang.eq_def]
              cases val0 <;> first | exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact .panic
            · rw [Thread.retagValLang.eq_def, Thread.retagValLang.eq_def]
              cases val0 <;> first | exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact .panic
            · rw [Thread.retagValLang.eq_def, Thread.retagValLang.eq_def]
              cases val0 <;> first | exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact .panic
            · unfold MiniRust.unitTy
              rw [Thread.retagValLang.eq_def, Thread.retagValLang.eq_def]
              cases val0 with
              | Tuple vs =>
                  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
                    Pure.pure, ExceptT.pure, ITree.bind, ITree.pure]
                  rw [Thread.retagTupleFieldsLang.eq_def, Thread.retagTupleFieldsLang.eq_def]
                  cases vs <;> exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
              | _ => first | exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact .panic
          refine LangSim.bindExcept hretagSim ?_
          rintro m1''' m2''' ⟨val1, _⟩ ⟨_, _⟩ ⟨hm1'', hm2'', rfl, rfl, rfl⟩
          subst m1''' m2'''
          dsimp only
          refine LangSim.bindExcept
            (langSim_typedStore env1 env2 hrt hlay? hk1 hk2 hp1 hp2 hl1 hl2 hdl1 hdl2
              (align_one_isAligned _) (align_one_isAligned _)) ?_
          rintro _ _ _ _ ⟨bs, hbs, rfl, rfl⟩
          exact .ret (show OkRel _ _ _ (.ok _) (.ok _) from
            ⟨⟨fr1, fr2, rfl, rfl, hfn1, hfn2, hblk, hstmt, hpop1, hpop2,
              memFrameInv_store hinv hk1 hk2 (hbs.trans hdl2.symm),
              resAddrInv_set hres hk1 hk2
                { (mm1.allocations[k]'hk1) with data := bs }
                { (mm2.allocations[k]'hk2) with data := bs } rfl rfl⟩⟩)
      | _ => exact nomatch hswf
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [CoreStmtWf] at hswf
          cases htyGet : pf.fn.locals.get nm <;> rw [htyGet] at hswf
          · exact nomatch hswf
          · cases hrhs : inferCoreExprTy pf.fn 32 rhs <;> rw [hrhs] at hswf
            · exact nomatch hswf
            · unfold Thread.evalStatementLang
              refine LangSim.bindExcept (langSim_evalPlace_local env1 env2 hfn1 hfn2 hinv nm) ?_
              rintro m1' m2' ⟨⟨pl1, ty⟩, _⟩ ⟨⟨pl2, _⟩, _⟩
                ⟨hm1, hm2, rfl, rfl, rfl, halPl1, halPl2,
                 sz, al, idx, s, k, hk1, hk2, _, hty, hlay?, _, hp1, hp2,
                 _, hl2, _, _, hdl2⟩
              subst m1' m2'
              dsimp only
              refine LangSim.bindExcept
                (langSim_evalValue hpure env1 env2 32 hfn1 hfn2 hinv hrhs) ?_
              rintro m1'' m2'' ⟨⟨val, _⟩, _⟩ ⟨_, _⟩ ⟨hm1', hm2', rfl, rfl, rfl⟩
              subst m1'' m2''
              dsimp only
              unfold GlobalEnv.placeStoreLang
              rw [halPl1, halPl2]
              dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hrt := hpure.2.2.2.2.2 nm ty hty
              have hkShape := forall2_getElem hinv.shape k hk1 hk2
              have hl1 : (mm1.allocations[k]'hk1).live = true := hkShape.2.2.2.1.trans hl2
              have hdl1 : (mm1.allocations[k]'hk1).data.length = sz.raw := by
                rw [hkShape.1]; exact hdl2
              refine LangSim.bindExcept
                (langSim_typedStore env1 env2 hrt hlay? hk1 hk2 hp1 hp2 hl1 hl2 hdl1 hdl2
                  (align_one_isAligned _) (align_one_isAligned _)) ?_
              rintro _ _ _ _ ⟨bs, hbs, rfl, rfl⟩
              exact .ret (show OkRel _ _ _ (.ok _) (.ok _) from
                ⟨⟨fr1, fr2, rfl, rfl, hfn1, hfn2, hblk, hstmt, hpop1, hpop2,
                  memFrameInv_store hinv hk1 hk2 (hbs.trans hdl2.symm),
                  resAddrInv_set hres hk1 hk2
                    { (mm1.allocations[k]'hk1) with data := bs }
                    { (mm2.allocations[k]'hk2) with data := bs } rfl rfl⟩⟩)
      | _ => exact nomatch hswf

private theorem langSim_evalTerminator
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    (hretU64 : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    (env1 env2 : GlobalEnv (BasicMem X86_64))
    {addr3_1 addr3_2 : Address}
    {mm1 mm2 : BasicMem X86_64}
    {callerFr1 callerFr2 : StackFrame (BasicMem X86_64)}
    {th1 th2 : Thread (BasicMem X86_64)}
    (hpair : CalleeFramePair pf addr3_1 addr3_2 mm1 mm2 callerFr1 callerFr2 th1 th2)
    {term : Terminator} (htwf : CoreTermWf pf.fn term = true) :
    LangSim (OkRel (StepPostRel pf addr3_1 addr3_2 callerFr1 callerFr2)) mm1 mm2
      (th1.evalTerminatorLang env1 term).run
      (th2.evalTerminatorLang env2 term).run := by
  rcases hpair with ⟨fr1, fr2, rfl, rfl, hfn1, hfn2, hblk, hstmt, hpop1, hpop2, hinv, hres⟩
  cases term with
  | Call _ _ _ _ _ _ | StartUnwind _ _ | StopUnwind _ | ResumeUnwind =>
      exact nomatch htwf
  | Goto target =>
      unfold Thread.evalTerminatorLang
      exact .ret (Or.inl ⟨⟨fr1.jumpToBlock target, fr2.jumpToBlock target,
        rfl, rfl, hfn1, hfn2, rfl, rfl, hpop1, hpop2, hinv, hres⟩⟩)
  | Unreachable =>
      unfold Thread.evalTerminatorLang
      exact .ret rfl
  | Switch val cases fallback =>
      dsimp only [CoreTermWf] at htwf
      cases hval : inferCoreExprTy pf.fn 32 val <;> rw [hval] at htwf
      · exact nomatch htwf
      · unfold Thread.evalTerminatorLang
        refine LangSim.bindExcept (langSim_evalValue hpure env1 env2 32 hfn1 hfn2 hinv hval) ?_
        rintro _ _ ⟨⟨v, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
        cases v with
        | Int i =>
            dsimp only
            let nxt := (cases.get i).getD fallback
            exact .ret (Or.inl ⟨⟨fr1.jumpToBlock nxt, fr2.jumpToBlock nxt,
              rfl, rfl, hfn1, hfn2, rfl, rfl, hpop1, hpop2, hinv, hres⟩⟩)
        | _ => dsimp only; exact .panic
  | Intrinsic op args retExpr nb =>
      cases op with
      | Abort =>
          cases args with
          | nil =>
              cases retExpr with
              | Local retLoc =>
                  unfold Thread.evalTerminatorLang
                  refine LangSim.bindExcept
                    (langSim_evalPlace_local env1 env2 hfn1 hfn2 hinv retLoc) ?_
                  rintro _ _ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, _⟩
                  exact .ret rfl
              | _ => exact nomatch htwf
          | cons _ _ => exact nomatch htwf
      | Assume =>
          cases args with
          | nil => exact nomatch htwf
          | cons cond rest =>
              cases rest with
              | cons _ _ => exact nomatch htwf
              | nil =>
                  cases retExpr with
                  | Local retLoc =>
                      cases nb with
                      | none => exact nomatch htwf
                      | some nextBb =>
                          dsimp only [CoreTermWf] at htwf
                          rw [Bool.and_eq_true] at htwf
                          have hcondTy : inferCoreExprTy pf.fn 32 cond = some .Bool := by
                            have hc : (inferCoreExprTy pf.fn 32 cond == some .Bool) = true := htwf.2
                            cases hinf : inferCoreExprTy pf.fn 32 cond <;> rw [hinf] at hc
                            · cases hc
                            · rename_i t
                              change MiniRust.Ty.beq t .Bool = true at hc
                              cases t <;> unfold MiniRust.Ty.beq at hc <;>
                                first | rfl | cases hc
                          unfold Thread.evalTerminatorLang
                          refine LangSim.bindExcept
                            (langSim_evalPlace_local env1 env2 hfn1 hfn2 hinv retLoc) ?_
                          rintro m1' m2' ⟨⟨pl1, retTy⟩, _⟩ ⟨⟨pl2, _⟩, _⟩
                            ⟨hm1, hm2, rfl, rfl, rfl, halPl1, halPl2,
                             sz, al, idx, s, k, hk1, hk2, _, hty, hlay?, _, hp1, hp2,
                             _, hl2, _, _, hdl2⟩
                          subst m1' m2'
                          dsimp only [SpecList.mapStateM]
                          simp only [pure_bind, bind_assoc]
                          refine LangSim.bindExcept
                            (langSim_evalValue hpure env1 env2 32 hfn1 hfn2 hinv hcondTy) ?_
                          rintro m1'' m2'' ⟨vt, _⟩ ⟨_, _⟩ ⟨hm1', hm2', rfl, rfl, rfl⟩
                          subst m1'' m2''
                          dsimp only
                          rcases vt with ⟨cval, cty⟩
                          let thA1 : Thread (BasicMem X86_64) := ⟨[callerFr1, fr1], .Enabled, []⟩
                          let thA2 : Thread (BasicMem X86_64) := ⟨[callerFr2, fr2], .Enabled, []⟩
                          have hAssNoMem :
                              LangSim (OkRel fun m1' m2' (v1, t1') (v2, t2') =>
                                m1' = mm1 ∧ m2' = mm2 ∧ v1 = v2 ∧
                                t1' = thA1 ∧ t2' = thA2) mm1 mm2
                                (thA1.evalIntrinsicLang env1 .Assume [(cval, cty)] retTy).run
                                (thA2.evalIntrinsicLang env2 .Assume [(cval, cty)] retTy).run :=
                            by
                            unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
                            have hlen1 : (SpecList.len [(cval, cty)] != 1) = false := rfl
                            have hidx0 : (liftM (SpecList.indexAtM [(cval, cty)] 0) :
                                LangStepM (BasicMem X86_64) _) = pure (cval, cty) := rfl
                            simp only [hlen1, Bool.false_eq_true, ↓reduceIte, hidx0, pure_bind]
                            cases cval with
                            | Bool b =>
                                by_cases hrtNe : (retTy != MiniRust.unitTy) = true
                                · simp only [hrtNe, ↓reduceIte]; exact .ret rfl
                                · simp only [hrtNe, Bool.false_eq_true, ↓reduceIte]
                                  cases b
                                  · exact .ret rfl
                                  · exact .ret ⟨rfl, rfl, rfl, rfl, rfl⟩
                            | _ => exact .ret rfl
                          refine LangSim.bindExcept hAssNoMem ?_
                          rintro m1''' m2''' ⟨vAss, _⟩ ⟨_, _⟩ ⟨hm1'', hm2'', rfl, rfl, rfl⟩
                          subst m1''' m2'''
                          dsimp only
                          unfold GlobalEnv.placeStoreLang
                          rw [halPl1, halPl2]
                          dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          have hrt := hpure.2.2.2.2.2 retLoc retTy hty
                          have hkShape := forall2_getElem hinv.shape k hk1 hk2
                          have hl1 : (mm1.allocations[k]'hk1).live = true :=
                            hkShape.2.2.2.1.trans hl2
                          have hdl1 : (mm1.allocations[k]'hk1).data.length = sz.raw := by
                            rw [hkShape.1]; exact hdl2
                          refine LangSim.bindExcept
                            (langSim_typedStore env1 env2 hrt hlay? hk1 hk2 hp1 hp2
                              hl1 hl2 hdl1 hdl2
                              (align_one_isAligned _) (align_one_isAligned _)) ?_
                          rintro _ _ _ _ ⟨bs, hbs, rfl, rfl⟩
                          exact .ret (show OkRel _ _ _ (.ok _) (.ok _) from
                            Or.inl ⟨⟨fr1.jumpToBlock nextBb, fr2.jumpToBlock nextBb,
                              rfl, rfl, hfn1, hfn2, rfl, rfl, hpop1, hpop2,
                              memFrameInv_store hinv hk1 hk2 (hbs.trans hdl2.symm),
                              resAddrInv_set hres hk1 hk2
                                { (mm1.allocations[k]'hk1) with data := bs }
                                { (mm2.allocations[k]'hk2) with data := bs } rfl rfl⟩⟩)
                  | _ => exact nomatch htwf
      | _ => exact nomatch htwf
  | Return =>
      unfold Thread.evalTerminatorLang
      dsimp only [Memory.T, Memory.targetInst]
      have hmut1 : (⟨[callerFr1, fr1], .Enabled, []⟩ : Thread (BasicMem X86_64)).mutateCurStack
          (m := LangStepM (BasicMem X86_64)) (fun stack => do
            let (popped, rest) := SpecList.pop stack
            let fr ← liftM (popped.unwrapM "evalTerminator Return: empty stack")
            pure (fr, rest)) = pure (fr1, ⟨[callerFr1], .Enabled, []⟩) := rfl
      have hmut2 : (⟨[callerFr2, fr2], .Enabled, []⟩ : Thread (BasicMem X86_64)).mutateCurStack
          (m := LangStepM (BasicMem X86_64)) (fun stack => do
            let (popped, rest) := SpecList.pop stack
            let fr ← liftM (popped.unwrapM "evalTerminator Return: empty stack")
            pure (fr, rest)) = pure (fr2, ⟨[callerFr2], .Enabled, []⟩) := rfl
      simp only [hmut1, hmut2, pure_bind, hfn1, hfn2, hpop1, hpop2]
      unfold SpecMap.indexAtM Option.unwrapM
      cases hretTy : pf.fn.locals.get pf.fn.ret with
      | none => exact .panic
      | some retTy =>
          rw [hretU64] at hretTy
          injection hretTy with hretEq; subst hretEq
          have hu64Lay : (Ty.Int u64IntTy).layout? X86_64 =
              some (.Sized (Size.mk 8) (Align.mk 3)) := rfl
          have hu64LayM : (Ty.Int u64IntTy).layout X86_64 =
              .ret (.Sized (Size.mk 8) (Align.mk 3)) := rfl
          have hlTy : (liftM (pure (Ty.Int u64IntTy) : PanicM _) :
              LangStepM (BasicMem X86_64) _) = pure (Ty.Int u64IntTy) := rfl
          have hlLay : (liftM (ITree.ret (LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)) :
              PanicM _) : LangStepM (BasicMem X86_64) _) =
              pure (.Sized (Size.mk 8) (Align.mk 3)) := rfl
          have hlAl : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectAlign
              "the return value is a local and thus sized") : LangStepM (BasicMem X86_64) _) =
              pure (Align.mk 3) := rfl
          simp only [hlTy, hu64LayM, hlLay, hlAl, pure_bind]
          have hrel := hinv.locsRel pf.fn.ret
          cases hg1 : fr1.locals.get pf.fn.ret with
          | none =>
              cases hg2 : fr2.locals.get pf.fn.ret <;> rw [hg1, hg2] at hrel
              · exact .panic
              · exact False.elim hrel
          | some p1Loc =>
              cases hg2 : fr2.locals.get pf.fn.ret with
              | none => rw [hg1, hg2] at hrel; exact False.elim hrel
              | some p2Loc =>
                  rw [hg1, hg2] at hrel
                  obtain ⟨ty', sz', al', _, _, k, hk1, hk2, _, hty', hlay?', _, hp1, hp2,
                    _, hl2, _, hal2, hdl2⟩ := hrel
                  rw [hretU64] at hty'; injection hty' with htyEq; subst htyEq
                  rw [hu64Lay] at hlay?'; injection hlay?' with hls
                  injection hls with hszEq halEq; subst hszEq halEq
                  have hlPtr1 : (liftM (pure p1Loc : PanicM _) : LangStepM (BasicMem X86_64) _) =
                      pure p1Loc := rfl
                  have hlPtr2 : (liftM (pure p2Loc : PanicM _) : LangStepM (BasicMem X86_64) _) =
                      pure p2Loc := rfl
                  simp only [hlPtr1, hlPtr2, pure_bind]
                  have hkShape := forall2_getElem hinv.shape k hk1 hk2
                  have hl1 : (mm1.allocations[k]'hk1).live = true := hkShape.2.2.2.1.trans hl2
                  have halA1 : (Align.mk 3).isAligned (mm1.allocations[k]'hk1).addr = true := by
                    have := hkShape.2.2.2.2.1; rwa [hkShape.2.1, hal2] at this
                  have halA2 : (Align.mk 3).isAligned (mm2.allocations[k]'hk2).addr = true := by
                    have := hkShape.2.2.2.2.2; rwa [hal2] at this
                  refine LangSim.bindExcept
                    (langSim_typedLoad env1 env2 scalarRoundTrip_u64 hu64LayM
                      hk1 hk2 hp1 hp2 hl1 hl2 hkShape.1 hdl2 halA1 halA2) ?_
                  rintro _ _ retVal _ ⟨rfl, rfl, rfl⟩
                  refine LangSim.bindExcept (langSim_teardownLocals hpure hfn1 hfn2 hinv hres) ?_
                  rintro m1' m2' _ _ ⟨locs1', locs2', hinvT, hresT⟩
                  have hAss1 : (liftM (assertM (![callerFr1].isEmpty)
                      "evalTerminator Return: empty caller stack") :
                      LangStepM (BasicMem X86_64) _) = pure () := rfl
                  have hAss2 : (liftM (assertM (![callerFr2].isEmpty)
                      "evalTerminator Return: empty caller stack") :
                      LangStepM (BasicMem X86_64) _) = pure () := rfl
                  simp only [hAss1, hAss2, pure_bind]
                  obtain ⟨h3_1, h3_2, ha3_1, ha3_2⟩ := hresT
                  have h3Shape := forall2_getElem hinvT.shape 3 h3_1 h3_2
                  have hl3_2 := hinvT.resSlot.1
                  have hl3_1 : (m1'.allocations[3]'h3_1).live = true := h3Shape.2.2.2.1.trans hl3_2
                  have hdl3_2 : (m2'.allocations[3]'h3_2).data.length = (Size.mk 8).raw :=
                    hinvT.resSlot.2.2.2
                  have hdl3_1 : (m1'.allocations[3]'h3_1).data.length = (Size.mk 8).raw := by
                    rw [h3Shape.1]; exact hdl3_2
                  have hal3_2 : (Align.mk 3).isAligned (m2'.allocations[3]'h3_2).addr = true := by
                    have := h3Shape.2.2.2.2.2; rwa [hinvT.resSlot.2.2.1] at this
                  have hal3_1 : (Align.mk 3).isAligned (m1'.allocations[3]'h3_1).addr = true := by
                    have := h3Shape.2.2.2.2.1; rwa [h3Shape.2.1, hinvT.resSlot.2.2.1] at this
                  have hp3_1 : (⟨addr3_1, some (⟨3⟩, ())⟩ : ThinPointer BasicProv) =
                      ⟨(m1'.allocations[3]'h3_1).addr, some (⟨Int.ofNat 3⟩, ())⟩ := by
                    rw [ha3_1]; rfl
                  have hp3_2 : (⟨addr3_2, some (⟨3⟩, ())⟩ : ThinPointer BasicProv) =
                      ⟨(m2'.allocations[3]'h3_2).addr, some (⟨Int.ofNat 3⟩, ())⟩ := by
                    rw [ha3_2]; rfl
                  refine LangSim.bindExcept
                    (langSim_typedStore env1 env2 scalarRoundTrip_u64 hu64Lay h3_1 h3_2 hp3_1 hp3_2
                      hl3_1 hl3_2 hdl3_1 hdl3_2 hal3_1 hal3_2) ?_
                  rintro _ _ _ _ ⟨bs, hbs, rfl, rfl⟩
                  have hinvF := memFrameInv_store hinvT h3_1 h3_2 (hbs.trans hdl3_2.symm)
                  have hresF := resAddrInv_set ⟨h3_1, h3_2, ha3_1, ha3_2⟩ h3_1 h3_2
                    { (m1'.allocations[3]'h3_1) with data := bs }
                    { (m2'.allocations[3]'h3_2) with data := bs } rfl rfl
                  have h3F : 3 < (m2'.allocations.set 3
                      { (m2'.allocations[3]'h3_2) with data := bs }).length := by
                    simpa using h3_2
                  exact .ret (show OkRel _ _ _ (.ok _) (.ok _) from
                    Or.inr ⟨h3F, rfl, rfl, hinvF.shape, hresF, hinvF.noHeap2,
                      hinvF.resSlot.1, hinvF.resSlot.2.1, hinvF.resSlot.2.2.1,
                      hinvF.resSlot.2.2.2⟩)

theorem langSim_stepLang
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    (hretU64 : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    (env1 env2 : GlobalEnv (BasicMem X86_64))
    {addr3_1 addr3_2 : Address}
    {mm1 mm2 : BasicMem X86_64}
    {callerFr1 callerFr2 : StackFrame (BasicMem X86_64)}
    {th1 th2 : Thread (BasicMem X86_64)}
    (hpair : CalleeFramePair pf addr3_1 addr3_2 mm1 mm2 callerFr1 callerFr2 th1 th2) :
    LangSim (OkRel (StepPostRel pf addr3_1 addr3_2 callerFr1 callerFr2)) mm1 mm2
      (th1.stepLang env1).run
      (th2.stepLang env2).run := by
  have hpairOrig := hpair
  rcases hpair with ⟨fr1, fr2, hth1, hth2, hfn1, hfn2, hblk, hstmt, hpop1, hpop2, hinv, hres⟩
  subst hth1 hth2
  unfold Thread.stepLang
  have hcur1 : (liftM (⟨[callerFr1, fr1], .Enabled, []⟩ : Thread (BasicMem X86_64)).curFrame :
      LangStepM (BasicMem X86_64) _) = pure fr1 := rfl
  have hcur2 : (liftM (⟨[callerFr2, fr2], .Enabled, []⟩ : Thread (BasicMem X86_64)).curFrame :
      LangStepM (BasicMem X86_64) _) = pure fr2 := rfl
  simp only [hcur1, hcur2, pure_bind, hfn1, hfn2, hblk, hstmt]
  unfold SpecMap.indexAtM Option.unwrapM
  cases hblkGet : pf.fn.blocks.get fr2.next_block with
  | none => exact .panic
  | some blk =>
      obtain ⟨bbIdx, _, hbbElem⟩ := hpure.1.2.1 fr2.next_block blk hblkGet
      have hbbMem : (fr2.next_block, blk) ∈ pf.bbEntries := List.mem_of_getElem? hbbElem
      have hblkWf := hpure.1.2.2 (fr2.next_block, blk) hbbMem
      have hlBlk : (liftM (pure blk : PanicM _) : LangStepM (BasicMem X86_64) _) = pure blk := rfl
      simp only [hlBlk, pure_bind]
      by_cases hend : (fr2.next_stmt == SpecList.len blk.statements) = true
      · simp only [hend, ↓reduceIte]
        exact langSim_evalTerminator hpure hretU64 env1 env2 hpairOrig hblkWf.2
      · simp only [hend, Bool.false_eq_true, ↓reduceIte]
        unfold SpecList.indexAtM assertM Option.unwrapM
        by_cases hnn : decide (fr2.next_stmt ≥ 0) = true
        · simp only [hnn, ↓reduceIte, pure_bind]
          cases hstGet : blk.statements[fr2.next_stmt.toNat]? with
          | none => dsimp only [pure_bind]; exact .panic
          | some stmt =>
              have hstMem : stmt ∈ blk.statements := List.mem_of_getElem? hstGet
              have hswf : CoreStmtWf pf.fn stmt = true := hblkWf.1 stmt hstMem
              have hlSt : (liftM (pure stmt : PanicM _) : LangStepM (BasicMem X86_64) _) =
                  pure stmt := rfl
              simp only [hlSt, pure_bind]
              refine LangSim.bindExcept
                (langSim_evalStatement hpure env1 env2 hpairOrig hswf) ?_
              rintro m1' m2' t1' t2' ⟨⟨f1', f2', rfl, rfl, hf1', hf2', hb', hs', hp1', hp2',
                hi', hr'⟩⟩
              exact .ret (show OkRel _ _ _ (.ok _) (.ok _) from
                Or.inl ⟨⟨{ f1' with next_stmt := f1'.next_stmt + 1 },
                  { f2' with next_stmt := f2'.next_stmt + 1 },
                  rfl, rfl, hf1', hf2', hb', by dsimp only; rw [hs'], hp1', hp2', hi', hr'⟩⟩)
        · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
          exact .panic


end

end LeanQbe.T.Frontend.MiniRustSpec
