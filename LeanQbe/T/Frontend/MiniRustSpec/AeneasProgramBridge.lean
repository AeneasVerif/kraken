/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.AeneasProgramStep

/-!
# Bidirectional Whole-Program `SafeStepsIO` / `SafeProgram` Bridge (`AeneasProgramBridge`)

Connects function-level `AeneasMachineCallWp` and `RegFuncWp` in both directions to unmodified
whole-program AeneasBelt `MiniRust.Machine.new` + `MiniRust.Machine.step` coinductive
`Specr.SafeStepsIO` and `MiniRust.Machine.SafeProgram` / `SafeProgramModLeak`
(`<= std3`, `0` sorry, `0` axiom):

1. **Forward Whole-Program Adequacy (Direction A)**:
   - `finSafeStepsIO_of_aeneasCallWp_parsed_u64_bin` and `finSafeStepsIO_of_aeneasCallWp_u64_bin`
   - `safeStepsIO_of_aeneasCallWp_parsed_u64_bin` and `safeStepsIO_of_aeneasCallWp_u64_bin`
   - `safeProgramModLeak_of_aeneasCallWp_u64_bin` and `safeProgram_of_aeneasCallWp_u64_bin`
2. **Converse Whole-Program Extraction (Direction B)**:
   - `aeneasCallWp_of_safeStepsIO_u64_bin`
   - `regFuncWp_of_safeStepsIO_u64_bin`
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

public section

/-! ## 1. Initial 4-Slot `MemFrameInv` & `createFrame` Argument Extraction -/

private def lowInitAllocs : List (Allocation Unit Unit) :=
  [ ⟨[], 8, Align.ONE, .Function, true, ()⟩,
    ⟨[], 24, Align.ONE, .Function, true, ()⟩,
    ⟨[], 40, Align.ONE, .Stack, true, ()⟩,
    ⟨List.replicate 8 .Uninit, 56, Align.mk 3, .Stack, true, ()⟩ ]

private theorem hasFreeAddr_lowInit : HasFreeAddr ⟨lowInitAllocs⟩ := by
  refine ⟨64, by decide, by decide, ?_⟩
  intro a ha _
  simp only [lowInitAllocs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide

private theorem memFrameInv_init4 {pf : ParsedFn}
    (addr0 addr1 addr2 addr3_1 : Address)
    (hal3_1 : (Align.mk 3).isAligned addr3_1 = true) :
    let mm1 : BasicMem X86_64 :=
      ⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
         ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
         ⟨[], addr2, Align.ONE, .Stack, true, ()⟩,
         ⟨List.replicate 8 .Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩ ]⟩
    MemFrameInv pf mm1 ⟨lowInitAllocs⟩ SpecMap.empty SpecMap.empty := by
  intro mm1
  have hs0 : AllocShapeEq
      ⟨[], addr0, Align.ONE, .Function, true, ()⟩
      ⟨[], 8, Align.ONE, .Function, true, ()⟩ :=
    ⟨rfl, rfl, rfl, rfl, align_one_isAligned _, align_one_isAligned _⟩
  have hs1 : AllocShapeEq
      ⟨[], addr1, Align.ONE, .Function, true, ()⟩
      ⟨[], 24, Align.ONE, .Function, true, ()⟩ :=
    ⟨rfl, rfl, rfl, rfl, align_one_isAligned _, align_one_isAligned _⟩
  have hs2' : AllocShapeEq
      ⟨[], addr2, Align.ONE, .Stack, true, ()⟩
      ⟨[], 40, Align.ONE, .Stack, true, ()⟩ :=
    ⟨rfl, rfl, rfl, rfl, align_one_isAligned _, align_one_isAligned _⟩
  have hs3 : AllocShapeEq
      ⟨List.replicate 8 .Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩
      ⟨List.replicate 8 .Uninit, 56, Align.mk 3, .Stack, true, ()⟩ :=
    ⟨rfl, rfl, rfl, rfl, hal3_1, by decide⟩
  refine {
    shape := .cons hs0 (.cons hs1 (.cons hs2' (.cons hs3 .nil)))
    len4 := by decide +revert
    noHeap2 := by
      intro a ha _
      simp only [lowInitAllocs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> decide
    resSlot := ⟨rfl, rfl, rfl, rfl⟩
    init4 := fun k hk => by
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl <;> decide +revert
    sorted1 := localKeysSorted_empty
    sorted2 := localKeysSorted_empty
    keysEq := rfl
    locsRel := fun _ => trivial
    liveAbove4 := fun k hk hk4 => by
      have hlen4 :
          ({ allocations := lowInitAllocs } : BasicMem X86_64).allocations.length = 4 := rfl
      omega
    disjLive2 := fun i j hi hj hne => by
      have hlen4 :
          ({ allocations := lowInitAllocs } : BasicMem X86_64).allocations.length = 4 := rfl
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;>
        rcases hj4 with rfl | rfl | rfl | rfl <;>
        (intro _ _; first | exact False.elim (hne rfl) | decide +revert)
  }

private theorem checkAbi_u64_of_scalarRoundTrip {ty : Ty}
    (hrt : ScalarRoundTrip ty) :
    checkAbiCompatibility (.Int u64IntTy) ty = .ret (ty == .Int u64IntTy) := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · rw [checkAbiCompatibility.eq_def]
    show ITree.ret _ = ITree.ret (MiniRust.Ty.beq (.Int u64IntTy) (.Int u64IntTy))
    unfold MiniRust.Ty.beq; rfl
  · rw [checkAbiCompatibility.eq_def]
    show ITree.ret _ = ITree.ret (MiniRust.Ty.beq (.Int u8IntTy) (.Int u64IntTy))
    unfold MiniRust.Ty.beq; rfl
  · rw [checkAbiCompatibility.eq_def]
    show ITree.ret _ = ITree.ret (MiniRust.Ty.beq .Bool (.Int u64IntTy))
    unfold MiniRust.Ty.beq; rfl
  · unfold MiniRust.unitTy
    rw [checkAbiCompatibility.eq_def]
    show ITree.ret _ = ITree.ret (MiniRust.Ty.beq _ (.Int u64IntTy))
    unfold MiniRust.Ty.beq; rfl

private theorem storageLive_low_wp_step {α : Type}
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    {Q : α → Prop}
    {mm1 mm2 : BasicMem X86_64}
    {locs1 : SpecMap LocalName (ThinPointer BasicProv)}
    {fr : StackFrame (BasicMem X86_64)}
    {nm : LocalName}
    {cont : StackFrame (BasicMem X86_64) × ConcurrentMemory (BasicMem X86_64) →
      NdResultM BasicProv α}
    (hfn : fr.func = pf.fn)
    (hinv : MemFrameInv pf mm1 mm2 locs1 fr.locals)
    (hnone : fr.locals.get nm = none)
    (hWp : NdResultMWp Q False (fr.storageLive ⟨mm2, [], 0⟩ nm >>= cont)) :
    ∃ (ty : Ty) (sz : Size) (al : Align) (idx : Nat) (s : STy),
      pf.fn.locals.get nm = some ty ∧
      ty.layout? X86_64 = some (.Sized sz al) ∧
      findLocalIdx pf.localEntries nm = some (idx, s) ∧
      let alloc2 : Allocation Unit Unit :=
        ⟨List.replicate sz.raw .Uninit, slotAddr 64 idx, al, .Stack, true, ()⟩
      let p2 : ThinPointer BasicProv :=
        ⟨slotAddr 64 idx, some (⟨Int.ofNat mm2.allocations.length⟩, ())⟩
      let fr' : StackFrame (BasicMem X86_64) :=
        { fr with locals := ((fr.locals.remove nm).2).insertOnly nm p2 }
      MemFrameInv pf ⟨mm1.allocations ++ [alloc2]⟩ ⟨mm2.allocations ++ [alloc2]⟩
        ((locs1.remove nm).2.insertOnly nm
          ⟨slotAddr 64 idx, some (⟨Int.ofNat mm1.allocations.length⟩, ())⟩)
        fr'.locals ∧
      NdResultMWp Q False (cont (fr', ⟨⟨mm2.allocations ++ [alloc2]⟩, [], 0⟩)) := by
  cases htyGet : pf.fn.locals.get nm with
  | none =>
      unfold NdResultMWp StackFrame.storageLive StackFrame.storageDead at hWp
      dsimp only [Memory.T, Memory.targetInst] at hWp
      rw [hfn] at hWp
      unfold SpecMap.indexAtM Option.unwrapM at hWp
      rw [htyGet] at hWp
      exact False.elim hWp
  | some ty =>
      obtain ⟨idx, s, hfind, _⟩ := hpure.1.1 nm ty htyGet
      obtain ⟨_, sz, al, hlay?, hlay, hsz8, hal3, hvSz, _⟩ := hpure.2.2.2.2.2 nm ty htyGet
      have hr2 := specMap_remove_fst_eq_get hinv.sorted2 nm
      have hrem2 : fr.locals.remove nm = (none, (fr.locals.remove nm).2) :=
        Prod.ext (hr2.trans hnone) rfl
      have hinvRem : MemFrameInv pf mm1 mm2 (locs1.remove nm).2 (fr.locals.remove nm).2 := {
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
          have hne : nm' ≠ nm := fun hEq => by subst hEq; rw [hnone] at hg'; cases hg'
          exact ⟨nm', by rwa [specMap_get_remove_ne hinv.sorted2 hne]⟩
        disjLive2 := hinv.disjLive2
      }
      have hnoneRem : (fr.locals.remove nm).2.get nm = none :=
        specMap_get_remove_self hinv.sorted2 nm
      have hvalid2 := memFrameInv_slotAddr_valid hpure hinvRem hnoneRem hfind hsz8 hal3
      have hal2 : al.isAligned (slotAddr 64 idx) = true := slotAddr_aligned 64 idx al hal3
      have hinvIns := memFrameInv_alloc_insert hpure hinvRem hnoneRem htyGet hlay? hfind
        hsz8 hal3 hal2
      have hsd : fr.storageDead ⟨mm2, [], 0⟩ nm =
          pure ({ fr with locals := (fr.locals.remove nm).2 }, ⟨mm2, [], 0⟩) := by
        unfold StackFrame.storageDead
        dsimp only [Memory.T, Memory.targetInst]
        rw [hfn]
        unfold SpecMap.indexAtM Option.unwrapM
        rw [htyGet]
        have hl1 : (liftM (pure ty : PanicM Ty) : ResultPanicM Ty) = pure ty := rfl
        rw [hl1, pure_bind, hlay]
        have hl2 : (liftM (ITree.ret (LayoutStrategy.Sized sz al) : PanicM _) :
            ResultPanicM _) = pure (.Sized sz al) := rfl
        rw [hl2, pure_bind]
        have hl3 : (liftM ((LayoutStrategy.Sized sz al).expectSize
            "WF ensures all locals are sized") : ResultPanicM _) = pure sz := rfl
        have hl4 : (liftM ((LayoutStrategy.Sized sz al).expectAlign
            "WF ensures all locals are sized") : ResultPanicM _) = pure al := rfl
        rw [hl3, pure_bind, hl4, pure_bind, hrem2]
        rfl
      unfold NdResultMWp StackFrame.storageLive at hWp
      rw [hsd] at hWp
      have hlSd : (liftM (pure ({ fr with locals := (fr.locals.remove nm).2 },
          (⟨mm2, [], 0⟩ : ConcurrentMemory (BasicMem X86_64))) : ResultPanicM _) :
          NdResultM BasicProv _) =
          pure ({ fr with locals := (fr.locals.remove nm).2 }, ⟨mm2, [], 0⟩) := rfl
      dsimp only [Memory.T, Memory.targetInst] at hWp
      rw [hlSd, pure_bind] at hWp
      dsimp only at hWp
      have hfloc : fr.func.locals = pf.fn.locals := by rw [hfn]
      rw [hfloc] at hWp
      unfold SpecMap.indexAtM Option.unwrapM at hWp
      rw [htyGet] at hWp
      have hlTy2 : (liftM (pure ty : PanicM Ty) : NdResultM BasicProv Ty) = pure ty := rfl
      rw [hlTy2, pure_bind, hlay] at hWp
      have hlLay2 : (liftM (ITree.ret (LayoutStrategy.Sized sz al) : PanicM _) :
          NdResultM BasicProv _) = pure (.Sized sz al) := rfl
      have hlSz2 : (liftM ((LayoutStrategy.Sized sz al).expectSize
          "WF ensures all locals are sized") : NdResultM BasicProv _) = pure sz := rfl
      have hlAl2 : (liftM ((LayoutStrategy.Sized sz al).expectAlign
          "WF ensures all locals are sized") : NdResultM BasicProv _) = pure al := rfl
      simp only [hlLay2, hlSz2, hlAl2, pure_bind] at hWp
      unfold ConcurrentMemory.allocate Memory.allocate instMemoryBasicMemOfTarget at hWp
      dsimp only at hWp
      unfold BasicMemory.allocate at hWp
      rw [hvSz] at hWp
      dsimp only [Memory.Provenance, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pickInt,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.lift, ExceptT.mk, ExceptT.run,
        MonadLift.monadLift, MonadLiftT.monadLift, Pure.pure, ExceptT.pure,
        ITree.bind, ITree.pure, Functor.map, Function.comp, SpecList.len, SpecList.push,
        Size.bytesNat, SpecTreeWp] at hWp
      have hWpPick := hWp ⟨slotAddr 64 idx, hvalid2⟩
      exact ⟨ty, sz, al, idx, s, rfl, hlay?, hfind, hinvIns, hWpPick⟩

private theorem storageLive_forIn_low_wp {α : Type}
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    {Q : α → Prop} :
    ∀ (args : List LocalName)
      {mm1 mm2 : BasicMem X86_64}
      {locs1 : SpecMap LocalName (ThinPointer BasicProv)}
      {fr : StackFrame (BasicMem X86_64)}
      {cont : StackFrame (BasicMem X86_64) × ConcurrentMemory (BasicMem X86_64) →
        NdResultM BasicProv α},
      args.Nodup →
      (∀ x ∈ args, fr.locals.get x = none) →
      fr.func = pf.fn →
      MemFrameInv pf mm1 mm2 locs1 fr.locals →
      NdResultMWp Q False
        ((forIn' args (fr, (⟨mm2, [], 0⟩ : ConcurrentMemory (BasicMem X86_64)))
          fun arg _ st => do
            let st' ← st.1.storageLive st.2 arg
            pure (ForInStep.yield st')) >>= cont) →
      ∃ mm1' mm2' locs1' fr',
        fr'.func = pf.fn ∧
        MemFrameInv pf mm1' mm2' locs1' fr'.locals ∧
        NdResultMWp Q False (cont (fr', ⟨mm2', [], 0⟩))
  | [], mm1, mm2, locs1, fr, _, _, _, hfn, hinv, hWp =>
      ⟨mm1, mm2, locs1, fr, hfn, hinv, hWp⟩
  | arg :: tl, mm1, mm2, locs1, fr, cont, hnd, hnoneAll, hfn, hinv, hWp => by
      unfold List.Nodup at hnd
      rw [List.pairwise_cons] at hnd
      simp only [List.forIn'_cons, bind_assoc, pure_bind] at hWp
      obtain ⟨_, _, _, _, _, _, _, _, hinv1, hWp1⟩ :=
        storageLive_low_wp_step hpure hfn hinv (hnoneAll arg (List.mem_cons_self ..)) hWp
      refine storageLive_forIn_low_wp hpure tl hnd.2 ?_ (fr := _) (by dsimp; exact hfn) hinv1 hWp1
      intro y hy
      have hne : y ≠ arg := fun hEq => hnd.1 y hy hEq.symm
      dsimp only
      rw [specMap_get_insertOnly_ne _ hne, specMap_get_remove_ne hinv.sorted2 hne]
      exact hnoneAll y (List.mem_cons_of_mem _ hy)

private theorem atomicStore_at_slot {mm : BasicMem X86_64}
    {k : Nat} {sz : Size} {al : Align} {bs : List (AbstractByte BasicProv)}
    {p : ThinPointer BasicProv}
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hbs : bs.length = sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (ConcurrentMemory.atomicStore (M := BasicMem X86_64) ⟨mm, [], 0⟩ p bs al).run =
      .ret (.ok ⟨⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩, [], 0⟩) := by
  have hmStore := basicMem_memStore_at_slot hk hbs hlive hlen hal
  subst hp
  have hfrom : (Size.fromBytes (SpecList.len bs)).unwrapM
      "ConcurrentMemory.atomicStore: negative bytes length" = .ret sz := by
    have hfs : Size.fromBytes (SpecList.len bs) = some sz := by
      unfold Size.fromBytes SpecList.len
      have hnot : ¬ (Int.ofNat bs.length < 0) := by simp only [Int.ofNat_eq_natCast]; omega
      simp only [hnot, ↓reduceIte]
      cases sz; dsimp only at hbs; subst hbs; rfl
    rw [hfs]; rfl
  unfold ConcurrentMemory.atomicStore
  rw [hfrom]
  dsimp only [MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
    Pure.pure, ExceptT.pure, ITree.bind, ITree.pure]
  change ITree.bind (Memory.store mm _ bs al).run _ = _
  rw [hmStore]
  dsimp only [ITree.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
  cases sz.isZero <;> rfl

private theorem handleRaceMemCastReq_beginNaStoreUnwrap {mm : BasicMem X86_64} {next : AccessId}
    {ipc : IntPtrCast BasicProv} {k : Nat} {al : Align}
    {bs : List (AbstractByte BasicProv)} {p : ThinPointer BasicProv}
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hbs : bs.length = 8)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = 8)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (SharedMem.handleRaceMemCastReq (M := BasicMem X86_64) ⟨⟨mm, [], next⟩, ipc⟩
      (.inl (.beginNaStoreUnwrap p bs al))).run =
      let acc : Access := ⟨.Store, .None, ⟨Int.ofNat k⟩, (mm.allocations[k]'hk).addr, Size.mk 8⟩
      .ret (.ok (some next,
        ⟨⟨⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩,
          [(next, acc)], next + 1⟩, ipc⟩)) := by
  have hna := beginNaStore_at_slot (next := next) (sz := Size.mk 8) hk hp hbs hlive hlen hal
  have hszF : (Size.mk 8).isZero = false := rfl
  simp only [hszF, Bool.false_eq_true, ↓reduceIte] at hna
  unfold ExceptT.run at hna
  dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq,
    ResultPanicM.unwrapM, ResultM.unwrapM,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
    Pure.pure, ExceptT.pure]
  rw [hna]
  rfl

private theorem typedStore_u64_unwrap_eq (env : GlobalEnv (BasicMem X86_64))
    {mm : BasicMem X86_64} {k : Nat} {p : ThinPointer BasicProv}
    {x : Nat} {bs : List (AbstractByte BasicProv)}
    (hx : x < 2 ^ 64)
    (henc : (Ty.Int u64IntTy).encode X86_64 (.Int (Int.ofNat x)) = .ret bs)
    (hbs : bs.length = 8)
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = 8)
    (hal : (Align.mk 3).isAligned (mm.allocations[k]'hk).addr = true) :
    ResultPanicM.unwrapM
      (env.typedStore ⟨mm, [], 0⟩ p (.Int (Int.ofNat x)) (.Int u64IntTy) (Align.mk 3) .None) =
      .ret ⟨⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩, [], 0⟩ := by
  have hrep : u64IntTy.canRepresent (Int.ofNat x) = true :=
    canRepresent_ofNat_unsigned u64IntTy rfl validSize8 hx
  have hchk := checkValue_of_scalarValOk env scalarRoundTrip_u64
    (ty := .Int u64IntTy) (v := .Int (Int.ofNat x)) hrep
  have hat := atomicStore_at_slot (sz := Size.mk 8) hk hp hbs hlive hlen hal
  have hts : (env.typedStore ⟨mm, [], 0⟩ p (.Int (Int.ofNat x))
      (.Int u64IntTy) (Align.mk 3) .None).run =
      .ret (.ok ⟨⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩, [], 0⟩) := by
    unfold GlobalEnv.typedStore ConcurrentMemory.store
    dsimp only [Memory.T, Memory.targetInst]
    rw [hchk.2.1, henc]
    have hlT : (liftM (ITree.ret true : PanicM Bool) : ResultPanicM Bool) = pure true := rfl
    have hlB : (liftM (ITree.ret bs : PanicM _) : ResultPanicM _) = pure bs := rfl
    simp only [hlT, hlB, assertM, ↓reduceIte, pure_bind]
    exact hat
  unfold ResultPanicM.unwrapM ResultM.unwrapM
  unfold ExceptT.run at hts
  rw [hts]
  rfl

private theorem specMap_three_insertOnly_clean {V : Type}
    {r a0 a1 : LocalName} (pR p0 p1 : V)
    (hne01 : a0 ≠ a1) (hneR0 : r ≠ a0) (hneR1 : r ≠ a1) :
    ((((((SpecMap.empty.remove r).2.insertOnly r pR).remove a0).2).insertOnly a0 p0).remove
      a1).2.insertOnly a1 p1 =
      ((SpecMap.empty.insertOnly r pR).insertOnly a0 p0).insertOnly a1 p1 := by
  have hrem0 : (SpecMap.empty (K := LocalName) (V := V)).remove r = (none, SpecMap.empty) := rfl
  have hrem1 : ((SpecMap.empty.insertOnly r pR).remove a0).2 =
      SpecMap.empty.insertOnly r pR := by
    unfold SpecMap.insertOnly SpecMap.insert SpecMap.remove SpecMap.empty
    dsimp only [SpecMap.insertSorted, SpecMap.removeSorted]
    cases hc : compare a0 r
    · rfl
    · exact False.elim (hneR0 ((localName_compare_eq_iff _ _).mp hc).symm)
    · rfl
  have hrem2 : (((SpecMap.empty.insertOnly r pR).insertOnly a0 p0).remove a1).2 =
      (SpecMap.empty.insertOnly r pR).insertOnly a0 p0 := by
    have go : ∀ (xs : List (LocalName × V)),
        (∀ p ∈ xs, p.1 ≠ a1) → (SpecMap.removeSorted a1 xs).2 = xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hall
          rcases hd with ⟨ek, ev⟩
          dsimp only [SpecMap.removeSorted]
          cases hc : compare a1 ek
          · rfl
          · exact False.elim (hall (ek, ev) (List.mem_cons_self ..)
              ((localName_compare_eq_iff _ _).mp hc).symm)
          · rw [ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))]
    unfold SpecMap.remove
    apply congrArg SpecMap.mk
    refine go _ fun p hp => ?_
    unfold SpecMap.insertOnly SpecMap.insert SpecMap.empty at hp
    dsimp only [SpecMap.insertSorted] at hp
    split at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    · rcases hp with rfl | rfl
      · exact hne01
      · exact hneR1
    · rcases hp with rfl
      · exact hne01
    · rcases hp with rfl | rfl
      · exact hneR1
      · exact hne01
  rw [hrem0, hrem1, hrem2]

private theorem ty_eq_u64_of_scalarRoundTrip_beq {ty : Ty}
    (hrt : ScalarRoundTrip ty) (hb : (ty == .Int u64IntTy) = true) :
    ty = .Int u64IntTy := by
  rcases hrt.1 with hEq | hEq | hEq | hEq
  · exact hEq
  · exfalso; rw [hEq] at hb
    change MiniRust.Ty.beq (.Int u8IntTy) (.Int u64IntTy) = true at hb
    unfold MiniRust.Ty.beq at hb; cases hb
  · exfalso; rw [hEq] at hb
    change MiniRust.Ty.beq .Bool (.Int u64IntTy) = true at hb
    unfold MiniRust.Ty.beq at hb; cases hb
  · exfalso; rw [hEq] at hb
    unfold MiniRust.unitTy at hb
    change MiniRust.Ty.beq _ (.Int u64IntTy) = true at hb
    unfold MiniRust.Ty.beq at hb; cases hb

private theorem args_length_two_of_createFrame_wp
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    (hcc : pf.fn.calling_convention = .Rust)
    (hret : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    {a b : Nat}
    {m0_low : Machine (BasicMem X86_64)}
    (hm0Mem : m0_low.mem = ⟨⟨lowInitAllocs⟩, [], 0⟩)
    {spa2 : StackPopAction BasicProv}
    {Q : StackFrame (BasicMem X86_64) × Machine (BasicMem X86_64) → Prop}
    (hWp : NdResultMWp Q False
      (m0_low.createFrame pf.fn spa2 pf.fn.calling_convention (.Int u64IntTy)
        [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)])) :
    ∃ arg0 arg1,
      pf.fn.args = [arg0, arg1] ∧
      arg0 ≠ arg1 ∧ pf.fn.ret ≠ arg0 ∧ pf.fn.ret ≠ arg1 := by
  have hinv0 : MemFrameInv pf ⟨lowInitAllocs⟩ ⟨lowInitAllocs⟩ SpecMap.empty SpecMap.empty :=
    memFrameInv_init4 8 24 40 56 (by decide)
  unfold Machine.createFrame GlobalEnv.createFrame at hWp
  rw [hm0Mem, hcc] at hWp
  simp only [ForIn.forIn, bind_assoc] at hWp
  obtain ⟨_, _, _, retIdx, _, _, _, _, hinv1, hWp1⟩ :=
    storageLive_low_wp_step hpure
      (fr := { func := pf.fn, locals := SpecMap.empty,
               stack_pop_action := spa2, next_block := pf.fn.start, next_stmt := 0, extra := () })
      rfl hinv0 rfl hWp
  have hnoneArgs : ∀ x ∈ pf.fn.args,
      ((SpecMap.empty.remove pf.fn.ret).2.insertOnly pf.fn.ret
        (⟨slotAddr 64 retIdx, some (⟨4⟩, ())⟩ : ThinPointer BasicProv)).get x = none := by
    intro x hx
    have hne : x ≠ pf.fn.ret := fun hEq => hpure.2.2.2.2.1 (hEq ▸ hx)
    rw [specMap_get_insertOnly_ne _ hne]; rfl
  obtain ⟨_, _, _, _, _, _, hWpArgs⟩ :=
    storageLive_forIn_low_wp hpure pf.fn.args hpure.2.2.2.1 hnoneArgs rfl hinv1 hWp1
  have hccF : (CallingConvention.Rust != CallingConvention.Rust) = false := rfl
  have hlRet : (liftM (pf.fn.locals.indexAtM pf.fn.ret) : NdResultM BasicProv Ty) =
      pure (.Int u64IntTy) := by
    unfold SpecMap.indexAtM Option.unwrapM; rw [hret]; rfl
  have hlCompatR : (liftM (checkAbiCompatibility (.Int u64IntTy) (.Int u64IntTy)) :
      NdResultM BasicProv Bool) = pure true := by
    rw [checkAbiCompatibility.eq_def]; rfl
  simp only [hccF, Bool.false_eq_true, ↓reduceIte, hlRet, hlCompatR, Bool.not_true,
    pure_bind] at hWpArgs
  have hlenArgs : pf.fn.args.length = 2 := by
    by_cases hne2 : (SpecList.len pf.fn.args !=
        SpecList.len ([(Value.Int (Int.ofNat a), Ty.Int u64IntTy),
                       (Value.Int (Int.ofNat b), Ty.Int u64IntTy)] :
          List (Value BasicProv × Ty))) = true
    · simp only [hne2, ↓reduceIte] at hWpArgs; exact False.elim hWpArgs
    · unfold SpecList.len at hne2
      simp only [List.length, bne_iff_ne, Classical.not_not] at hne2
      exact Int.ofNat.inj hne2
  rcases hargsEq : pf.fn.args with _ | ⟨arg0, _ | ⟨arg1, _ | _⟩⟩
  · rw [hargsEq] at hlenArgs; cases hlenArgs
  · rw [hargsEq] at hlenArgs; cases hlenArgs
  · have hndArgs := hpure.2.2.2.1
    rw [hargsEq] at hndArgs
    unfold List.Nodup at hndArgs
    rw [List.pairwise_cons, List.pairwise_cons] at hndArgs
    have hnotRet := hpure.2.2.2.2.1
    rw [hargsEq] at hnotRet
    exact ⟨arg0, arg1, rfl, hndArgs.1 arg1 (List.mem_cons_self ..),
      fun h => hnotRet (List.mem_cons.mpr (Or.inl h)),
      fun h => hnotRet (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))⟩
  · rw [hargsEq] at hlenArgs; simp at hlenArgs

/-- From `NdResultMWp Q False (m0_low.createFrame pf.fn ...)`, extracts that `pf.fn.args` has
exact shape `[arg0, arg1]` with both parameter types equal to `.Int u64IntTy`, and evaluates
`createFrame` along the canonical `slotAddr 64` allocation witnesses to yield
`Q (calleeFr2, m1_low)`. -/
private theorem extract_two_u64_args_of_createFrame_wp
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    (hcc : pf.fn.calling_convention = .Rust)
    (hret : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    {m0_low : Machine (BasicMem X86_64)}
    (hm0Mem : m0_low.mem = ⟨⟨lowInitAllocs⟩, [], 0⟩)
    {spa2 : StackPopAction BasicProv}
    {Q : StackFrame (BasicMem X86_64) × Machine (BasicMem X86_64) → Prop}
    (hWp : NdResultMWp Q False
      (m0_low.createFrame pf.fn spa2 pf.fn.calling_convention (.Int u64IntTy)
        [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)])) :
    ∃ (arg0 arg1 : LocalName) (retIdx idx0 idx1 : Nat) (sRet s0 s1 : STy)
      (bsA bsB : List (AbstractByte BasicProv)),
      pf.fn.args = [arg0, arg1] ∧
      pf.fn.locals.get arg0 = some (.Int u64IntTy) ∧
      pf.fn.locals.get arg1 = some (.Int u64IntTy) ∧
      arg0 ≠ arg1 ∧ pf.fn.ret ≠ arg0 ∧ pf.fn.ret ≠ arg1 ∧
      findLocalIdx pf.localEntries pf.fn.ret = some (retIdx, sRet) ∧
      findLocalIdx pf.localEntries arg0 = some (idx0, s0) ∧
      findLocalIdx pf.localEntries arg1 = some (idx1, s1) ∧
      (Ty.Int u64IntTy).encode X86_64 (.Int (Int.ofNat a)) = .ret bsA ∧ bsA.length = 8 ∧
      (Ty.Int u64IntTy).encode X86_64 (.Int (Int.ofNat b)) = .ret bsB ∧ bsB.length = 8 ∧
      let u8Uninit := List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProv)
      let alRet : Allocation Unit Unit :=
        ⟨u8Uninit, slotAddr 64 retIdx, Align.mk 3, .Stack, true, ()⟩
      let al0 : Allocation Unit Unit :=
        ⟨bsA, slotAddr 64 idx0, Align.mk 3, .Stack, true, ()⟩
      let al1 : Allocation Unit Unit :=
        ⟨bsB, slotAddr 64 idx1, Align.mk 3, .Stack, true, ()⟩
      let pRet2 : ThinPointer BasicProv := ⟨slotAddr 64 retIdx, some (⟨4⟩, ())⟩
      let p0_2 : ThinPointer BasicProv := ⟨slotAddr 64 idx0, some (⟨5⟩, ())⟩
      let p1_2 : ThinPointer BasicProv := ⟨slotAddr 64 idx1, some (⟨6⟩, ())⟩
      let locs2 := ((SpecMap.empty.insertOnly pf.fn.ret pRet2).insertOnly arg0 p0_2).insertOnly
        arg1 p1_2
      let calleeFr2 : StackFrame (BasicMem X86_64) :=
        { func := pf.fn, locals := locs2, stack_pop_action := spa2,
          next_block := pf.fn.start, next_stmt := 0, extra := () }
      Q (calleeFr2, { m0_low with mem := ⟨⟨lowInitAllocs ++ [alRet, al0, al1]⟩, [], 0⟩ }) := by
  obtain ⟨arg0, arg1, hargsEq, hne01, hneR0, hneR1⟩ :=
    args_length_two_of_createFrame_wp hpure hcc hret hm0Mem hWp
  have hinv0 : MemFrameInv pf ⟨lowInitAllocs⟩ ⟨lowInitAllocs⟩ SpecMap.empty SpecMap.empty :=
    memFrameInv_init4 8 24 40 56 (by decide)
  unfold Machine.createFrame GlobalEnv.createFrame at hWp
  rw [hm0Mem, hcc, hargsEq] at hWp
  simp only [ForIn.forIn, List.forIn'_cons, List.forIn'_nil, bind_assoc, pure_bind] at hWp
  obtain ⟨tyR', szR', alR', retIdx', sRet', htyR', hlayR', hfindR', hinvA, hWpA⟩ :=
    storageLive_low_wp_step hpure
      (fr := { func := pf.fn, locals := SpecMap.empty,
               stack_pop_action := spa2, next_block := pf.fn.start, next_stmt := 0, extra := () })
      rfl hinv0 rfl hWp
  rw [hret] at htyR'; injection htyR' with h1; subst h1
  have hu64L : (Ty.Int u64IntTy).layout? X86_64 = some (.Sized (Size.mk 8) (Align.mk 3)) := rfl
  rw [hu64L] at hlayR'; injection hlayR' with h2; injection h2 with hsR haR; subst hsR haR
  have hnone0 : ((SpecMap.empty.remove pf.fn.ret).2.insertOnly pf.fn.ret
      (⟨slotAddr 64 retIdx', some (⟨4⟩, ())⟩ : ThinPointer BasicProv)).get arg0 = none := by
    rw [specMap_get_insertOnly_ne _ hneR0.symm]; rfl
  obtain ⟨ty0, sz0, al0, idx0, s0, hty0, hlay0, hfind0, hinvB, hWpB⟩ :=
    storageLive_low_wp_step hpure rfl hinvA hnone0 hWpA
  have hnone1 : (((((SpecMap.empty.remove pf.fn.ret).2.insertOnly pf.fn.ret
      (⟨slotAddr 64 retIdx', some (⟨4⟩, ())⟩ : ThinPointer BasicProv)).remove arg0).2).insertOnly
      arg0 (⟨slotAddr 64 idx0, some (⟨5⟩, ())⟩ : ThinPointer BasicProv)).get arg1 = none := by
    rw [specMap_get_insertOnly_ne _ hne01.symm,
        specMap_get_remove_ne
          (localKeysSorted_insertOnly (localKeysSorted_remove localKeysSorted_empty _) _ _)
          hne01.symm,
        specMap_get_insertOnly_ne _ hneR1.symm]
    rfl
  obtain ⟨ty1, sz1, al1, idx1, s1, hty1, hlay1, hfind1, _, hWpC⟩ :=
    storageLive_low_wp_step hpure rfl hinvB hnone1 hWpB
  have hccF : (CallingConvention.Rust != CallingConvention.Rust) = false := rfl
  have hlRet : (liftM (pf.fn.locals.indexAtM pf.fn.ret) : NdResultM BasicProv Ty) =
      pure (.Int u64IntTy) := by
    unfold SpecMap.indexAtM Option.unwrapM; rw [hret]; rfl
  have hlCompatR : (liftM (checkAbiCompatibility (.Int u64IntTy) (.Int u64IntTy)) :
      NdResultM BasicProv Bool) = pure true := by
    rw [checkAbiCompatibility.eq_def]; rfl
  have hlenF : (SpecList.len [arg0, arg1] !=
      SpecList.len ([(Value.Int (Int.ofNat a), Ty.Int u64IntTy),
                     (Value.Int (Int.ofNat b), Ty.Int u64IntTy)] :
        List (Value BasicProv × Ty))) = false := rfl
  simp only [hccF, hlenF, Bool.false_eq_true, ↓reduceIte, hlRet, hlCompatR, Bool.not_true,
    List.zip, List.zipWith, List.forIn'_cons, List.forIn'_nil,
    bind_assoc, pure_bind] at hWpC
  have hrt0 := hpure.2.2.2.2.2 arg0 ty0 hty0
  have hlTy0 : (liftM (pf.fn.locals.indexAtM arg0) : NdResultM BasicProv Ty) = pure ty0 := by
    unfold SpecMap.indexAtM Option.unwrapM; rw [hty0]; rfl
  have hlAb0 : (liftM (checkAbiCompatibility (.Int u64IntTy) ty0) :
      NdResultM BasicProv Bool) = pure (ty0 == .Int u64IntTy) := by
    rw [checkAbi_u64_of_scalarRoundTrip hrt0]; rfl
  simp only [hlTy0, hlAb0, pure_bind] at hWpC
  have hty0Eq : ty0 = .Int u64IntTy := by
    by_cases hb0 : (ty0 == .Int u64IntTy) = true
    · exact ty_eq_u64_of_scalarRoundTrip_beq hrt0 hb0
    · have hb0F := Bool.eq_false_iff.mpr hb0
      simp only [hb0F, Bool.not_false, ↓reduceIte] at hWpC; exact False.elim hWpC
  subst hty0Eq
  rw [hu64L] at hlay0; injection hlay0 with h3; injection h3 with hs0 ha0; subst hs0 ha0
  let pRet2 : ThinPointer BasicProv := ⟨slotAddr 64 retIdx', some (⟨Int.ofNat 4⟩, ())⟩
  let p0_2 : ThinPointer BasicProv := ⟨slotAddr 64 idx0, some (⟨Int.ofNat 5⟩, ())⟩
  let p1_2 : ThinPointer BasicProv := ⟨slotAddr 64 idx1, some (⟨Int.ofNat 6⟩, ())⟩
  let locsClean := ((SpecMap.empty.insertOnly pf.fn.ret pRet2).insertOnly arg0 p0_2).insertOnly
    arg1 p1_2
  have hu64Self : (Ty.Int u64IntTy == Ty.Int u64IntTy) = true := by
    show MiniRust.Ty.beq (.Int u64IntTy) (.Int u64IntTy) = true; unfold MiniRust.Ty.beq; rfl
  have hlenLow : lowInitAllocs.length = 4 := rfl
  simp only [hu64Self, List.length_append, List.length_cons, List.length_nil,
    hlenLow, Nat.reduceAdd] at hWpC
  have hlocsEq :
      ((((((SpecMap.empty.remove pf.fn.ret).2.insertOnly pf.fn.ret
          { addr := slotAddr 64 retIdx', provenance := some ({ id := Int.ofNat 4 }, ()) }).remove
        arg0).2).insertOnly arg0
          { addr := slotAddr 64 idx0, provenance := some ({ id := Int.ofNat 5 }, ()) }).remove
        arg1).2.insertOnly arg1
          { addr := slotAddr 64 idx1, provenance := some ({ id := Int.ofNat 6 }, ()) } =
      locsClean :=
    specMap_three_insertOnly_clean pRet2 p0_2 p1_2 hne01 hneR0 hneR1
  rw [hlocsEq] at hWpC
  have hlGet0 : (liftM (locsClean.indexAtM arg0) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) _) = pure p0_2 := by
    unfold SpecMap.indexAtM Option.unwrapM
    have hg0 : locsClean.get arg0 = some p0_2 := by
      dsimp only [locsClean]; rw [specMap_get_insertOnly_ne _ hne01, specMap_get_insertOnly_eq]
    rw [hg0]; rfl
  have hlLayU : (liftM ((Ty.Int u64IntTy).layout (Memory.T (BasicMem X86_64))) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) _) =
      pure (.Sized (Size.mk 8) (Align.mk 3)) := rfl
  have hlAlU : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectAlign
      "WF ensures function arguments are sized") :
      NdResultM (Memory.Provenance (BasicMem X86_64)) _) =
      pure (Align.mk 3) := rfl
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true,
    hlLayU, hlAlU, hlGet0, pure_bind] at hWpC
  obtain ⟨bsA, hencA, hbsALen, _⟩ :=
    decode_encode_u64 (canRepresent_ofNat_unsigned u64IntTy rfl validSize8 ha)
  let u8Uninit := List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProv)
  let alRet2 : Allocation Unit Unit :=
    ⟨u8Uninit, slotAddr 64 retIdx', Align.mk 3, .Stack, true, ()⟩
  let al0Init2 : Allocation Unit Unit :=
    ⟨u8Uninit, slotAddr 64 idx0, Align.mk 3, .Stack, true, ()⟩
  have hmmEq : (((lowInitAllocs ++ [alRet2]) ++ [al0Init2]) ++
      [⟨List.replicate sz1.raw .Uninit, slotAddr 64 idx1, al1, .Stack, true, ()⟩]) =
      lowInitAllocs ++ [alRet2, al0Init2,
        ⟨List.replicate sz1.raw .Uninit, slotAddr 64 idx1, al1, .Stack, true, ()⟩] := by
    simp [List.append_assoc]
  rw [hmmEq] at hWpC
  have h5 : 5 < (lowInitAllocs ++ [alRet2, al0Init2,
      (⟨List.replicate sz1.raw .Uninit, slotAddr 64 idx1, al1, .Stack, true, ()⟩ :
        Allocation Unit Unit)]).length := by simp [hlenLow]
  have hal5 : (Align.mk 3).isAligned (slotAddr 64 idx0) = true :=
    slotAddr_aligned 64 idx0 (Align.mk 3) (by decide)
  have htsA := typedStore_u64_unwrap_eq m0_low.toGlobalEnv
    (mm := ⟨lowInitAllocs ++ [alRet2, al0Init2,
      ⟨List.replicate sz1.raw .Uninit, slotAddr 64 idx1, al1, .Stack, true, ()⟩]⟩)
    ha hencA hbsALen h5 (p := p0_2) rfl rfl rfl hal5
  have hlTsA : (liftM (ResultPanicM.unwrapM
      (m0_low.toGlobalEnv.typedStore
        ⟨⟨lowInitAllocs ++ [alRet2, al0Init2,
          ⟨List.replicate sz1.raw .Uninit, slotAddr 64 idx1, al1, .Stack, true, ()⟩]⟩, [], 0⟩
        p0_2 (.Int (Int.ofNat a)) (.Int u64IntTy) (Align.mk 3) .None)) :
        NdResultM (Memory.Provenance (BasicMem X86_64)) _) =
      pure ⟨⟨lowInitAllocs ++ [alRet2,
        ⟨bsA, slotAddr 64 idx0, Align.mk 3, .Stack, true, ()⟩,
        ⟨List.replicate sz1.raw .Uninit, slotAddr 64 idx1, al1, .Stack, true, ()⟩]⟩, [], 0⟩ := by
    rw [htsA]; rfl
  rw [hlTsA, pure_bind] at hWpC
  clear hlTsA htsA h5 hmmEq
  have hrt1 := hpure.2.2.2.2.2 arg1 ty1 hty1
  have hlTy1 : (liftM (pf.fn.locals.indexAtM arg1) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) Ty) = pure ty1 := by
    unfold SpecMap.indexAtM Option.unwrapM; rw [hty1]; rfl
  have hlAb1 : (liftM (checkAbiCompatibility (.Int u64IntTy) ty1) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) Bool) = pure (ty1 == .Int u64IntTy) := by
    rw [checkAbi_u64_of_scalarRoundTrip hrt1]; rfl
  simp only [hlTy1, hlAb1, pure_bind] at hWpC
  have hty1Eq : ty1 = .Int u64IntTy := by
    by_cases hb1 : (ty1 == .Int u64IntTy) = true
    · exact ty_eq_u64_of_scalarRoundTrip_beq hrt1 hb1
    · have hb1F := Bool.eq_false_iff.mpr hb1
      simp only [hb1F, Bool.not_false, ↓reduceIte] at hWpC; exact False.elim hWpC
  subst hty1Eq
  rw [hu64L] at hlay1; injection hlay1 with h4; injection h4 with hs1 ha1; subst hs1 ha1
  obtain ⟨bsB, hencB, hbsBLen, _⟩ :=
    decode_encode_u64 (canRepresent_ofNat_unsigned u64IntTy rfl validSize8 hb)
  have hlGet1 : (liftM (locsClean.indexAtM arg1) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) _) = pure p1_2 := by
    unfold SpecMap.indexAtM Option.unwrapM
    have hg1 : locsClean.get arg1 = some p1_2 := specMap_get_insertOnly_eq _ _ _
    rw [hg1]; rfl
  simp only [hu64Self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlGet1, pure_bind] at hWpC
  let al1Init2 : Allocation Unit Unit :=
    ⟨u8Uninit, slotAddr 64 idx1, Align.mk 3, .Stack, true, ()⟩
  let mmMidStore : BasicMem X86_64 :=
    ⟨lowInitAllocs ++ [alRet2,
      ⟨bsA, slotAddr 64 idx0, Align.mk 3, .Stack, true, ()⟩, al1Init2]⟩
  have h6 : 6 < mmMidStore.allocations.length := by simp [mmMidStore, hlenLow]
  have hal6 : (Align.mk 3).isAligned (slotAddr 64 idx1) = true :=
    slotAddr_aligned 64 idx1 (Align.mk 3) (by decide)
  have htsB := typedStore_u64_unwrap_eq m0_low.toGlobalEnv (mm := mmMidStore)
    hb hencB hbsBLen h6 (p := p1_2) rfl rfl rfl hal6
  have hlTsB : (liftM (ResultPanicM.unwrapM
      (m0_low.toGlobalEnv.typedStore ⟨mmMidStore, [], 0⟩ p1_2 (.Int (Int.ofNat b))
        (.Int u64IntTy) (Align.mk 3) .None)) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) _) =
      pure ⟨⟨lowInitAllocs ++ [alRet2,
        ⟨bsA, slotAddr 64 idx0, Align.mk 3, .Stack, true, ()⟩,
        ⟨bsB, slotAddr 64 idx1, Align.mk 3, .Stack, true, ()⟩]⟩, [], 0⟩ := by
    rw [htsB]; rfl
  rw [hlTsB, pure_bind] at hWpC
  dsimp only [NdResultMWp, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    ITree.bind, ITree.pure, Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run,
    SpecTreeWp] at hWpC
  exact ⟨arg0, arg1, retIdx', idx0, idx1, sRet', s0, s1, bsA, bsB,
    hargsEq, hty0, hty1, hne01, hneR0, hneR1, hfindR', hfind0, hfind1,
    hencA, hbsALen, hencB, hbsBLen, hWpC⟩

/-! ## 2. Harness Initialization & `bb0` Call-Entry Stepping (`FinSafeStepsIO`) -/

private theorem aligned_of_alloc_pick_pred {al : Align} {sz : Size}
    {mm : BasicMem X86_64} {addr : Address}
    (hpred :
      (if addr ≤ 0 then false
       else if !(al.isAligned addr) then false
       else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
       else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
       else true) = true) :
    al.isAligned addr = true := by
  split at hpred
  · cases hpred
  · cases halB : al.isAligned addr
    · simp [halB] at hpred
    · rfl

private theorem finSafeStepsIO_nd_alloc
    {TermOk : TerminationInfo → String → String → Prop}
    {out err : String}
    {mm : BasicMem X86_64} {kind : AllocationKind} {sz : Size} {al : Align}
    {cont : ThinPointer (Memory.Provenance (BasicMem X86_64)) ×
      ConcurrentMemory (BasicMem X86_64) →
      NdResultM (Memory.Provenance (BasicMem X86_64)) (Machine (BasicMem X86_64))}
    (hvSz : Target.validSize X86_64 sz = true)
    (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3)
    (hlenAll : ∀ a ∈ mm.allocations, a.live = true → a.data.length ≤ 8)
    (hcnt : (mm.allocations.filter (·.live)).length ≤ 1028)
    (hCont : ∀ (addr : Address),
      al.isAligned addr = true →
      let alloc : Allocation Unit Unit :=
        ⟨List.replicate sz.raw .Uninit, addr, al, kind, true, ()⟩
      let ptr : ThinPointer BasicProv :=
        ⟨addr, some (⟨Int.ofNat mm.allocations.length⟩, ())⟩
      FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
        (cont (ptr, ⟨⟨mm.allocations ++ [alloc]⟩, [], 0⟩)).run) :
    FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
      (((⟨mm, [], 0⟩ : ConcurrentMemory (BasicMem X86_64)).allocate kind sz al) >>= cont).run := by
  unfold ConcurrentMemory.allocate Memory.allocate instMemoryBasicMemOfTarget
  dsimp only
  unfold BasicMemory.allocate
  rw [hvSz]
  dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pickInt,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.lift, ExceptT.mk, ExceptT.run,
    MonadLift.monadLift, MonadLiftT.monadLift, Pure.pure, ExceptT.pure,
    ITree.bind, ITree.pure, Functor.map, Function.comp, SpecList.len, SpecList.push,
    Size.bytesNat]
  refine .pick .int _ _ out err _ (basicMem_allocate_nonempty_le8 hsz hal hlenAll hcnt)
    fun ⟨addr, hpred⟩ => ?_
  exact hCont addr (aligned_of_alloc_pick_pred hpred)

private theorem finSafeStepsIO_stepUntilYield_alloc
    {TermOk : TerminationInfo → String → String → Prop}
    {out err : String}
    {mm : BasicMem X86_64} {next : AccessId} {ipc : IntPtrCast BasicProv}
    {pool : SchedulerPool (BasicMem X86_64)}
    {sz : Size} {al : Align}
    {k : ThinPointer (Memory.Provenance (BasicMem X86_64)) →
      ITree (LangStepSig (BasicMem X86_64))
        (Except TerminationInfo (Thread (BasicMem X86_64)))}
    {post : Except TerminationInfo
      ((Thread (BasicMem X86_64) ⊕ PendingStep (BasicMem X86_64)) ×
        SharedMem (BasicMem X86_64) × SchedulerPool (BasicMem X86_64)) →
      SpecTree BasicProv (Except TerminationInfo (Machine (BasicMem X86_64)))}
    (hvSz : Target.validSize X86_64 sz = true)
    (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3)
    (hlenAll : ∀ a ∈ mm.allocations, a.live = true → a.data.length ≤ 8)
    (hcnt : (mm.allocations.filter (·.live)).length ≤ 1028)
    (hCont : ∀ (addr : Address),
      al.isAligned addr = true →
      let alloc : Allocation Unit Unit :=
        ⟨List.replicate sz.raw .Uninit, addr, al, .Stack, true, ()⟩
      let ptr : ThinPointer BasicProv :=
        ⟨addr, some (⟨Int.ofNat mm.allocations.length⟩, ())⟩
      FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
        (ITree.bind
          (stepUntilYield (expandNonAtomic (k ptr))
            ⟨⟨⟨mm.allocations ++ [alloc]⟩, [], next⟩, ipc⟩ pool)
          post)) :
    FinSafeStepsIO (fun s => (Machine.step s).run) TermOk out err
      (ITree.bind
        (stepUntilYield
          (expandNonAtomic
            (.vis (.inr (.inl (.allocate .Stack sz al :
              (MemSig (Memory.Provenance (BasicMem X86_64))
                (Memory.FrameExtra (BasicMem X86_64))).Req))) k))
          ⟨⟨mm, [], next⟩, ipc⟩ pool)
        post) := by
  rw [expandNonAtomic.eq_def]; dsimp only
  rw [stepUntilYield.eq_def]
  dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq, SharedMem.handleMemReq]
  unfold ConcurrentMemory.allocate Memory.allocate instMemoryBasicMemOfTarget
  dsimp only
  unfold BasicMemory.allocate
  rw [hvSz]
  dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pickInt,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.lift, ExceptT.mk, ExceptT.run,
    MonadLift.monadLift, MonadLiftT.monadLift, Pure.pure, ExceptT.pure,
    ITree.bind, ITree.pure, Functor.map, Function.comp, SpecList.len, SpecList.push,
    Size.bytesNat]
  refine .pick .int _ _ out err _ (basicMem_allocate_nonempty_le8 hsz hal hlenAll hcnt)
    fun ⟨addr, hpred⟩ => ?_
  exact hCont addr (aligned_of_alloc_pick_pred hpred)

private def mkHarnessFnPtrs (addr0 addr1 : Address) :
    SpecMap FnName (ThinPointer BasicProv) :=
  ((SpecMap.empty.insertOnly harnessStartName ⟨addr0, some (⟨0⟩, ())⟩).insertOnly
    harnessTargetName ⟨addr1, some (⟨1⟩, ())⟩)

private def mkHarnessInitMachine (targetFn : Function) (a b : Nat)
    (addr0 addr1 addr2 : Address) : Machine (BasicMem X86_64) :=
  let retPtr : ThinPointer BasicProv := ⟨addr2, some (⟨2⟩, ())⟩
  let initFr : StackFrame (BasicMem X86_64) :=
    { func := harnessStartFn a b
      locals := ⟨[(harnessRetLocal, retPtr)]⟩
      stack_pop_action := .BottomOfStack
      next_block := harnessBb0
      next_stmt := 0
      extra := () }
  { prog := mkU64BinHarnessProg targetFn a b
    mem := ⟨⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
               ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
               ⟨[], addr2, Align.ONE, .Stack, true, ()⟩ ]⟩, [], 0⟩
    intptrcast := IntPtrCast.new
    global_ptrs := SpecMap.empty
    fn_ptrs := mkHarnessFnPtrs addr0 addr1
    vtable_ptrs := SpecMap.empty
    threads := [⟨[initFr], .Enabled, []⟩]
    pending := [none]
    locks := []
    active_thread := 0
    stdout := .Stdout
    stderr := .Stderr }

private def mkHarnessAtCallMachine (targetFn : Function) (a b : Nat)
    (addr0 addr1 addr2 addr3_1 : Address) : Machine (BasicMem X86_64) :=
  let retPtr : ThinPointer BasicProv := ⟨addr2, some (⟨2⟩, ())⟩
  let resPtr : ThinPointer BasicProv := ⟨addr3_1, some (⟨3⟩, ())⟩
  { prog := mkU64BinHarnessProg targetFn a b
    mem := ⟨⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
               ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
               ⟨[], addr2, Align.ONE, .Stack, true, ()⟩,
               ⟨List.replicate 8 .Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩ ]⟩, [], 0⟩
    intptrcast := IntPtrCast.new
    global_ptrs := SpecMap.empty
    fn_ptrs := mkHarnessFnPtrs addr0 addr1
    vtable_ptrs := SpecMap.empty
    threads := [⟨[mkCallerFr2Locs a b retPtr resPtr harnessBb0 1], .Enabled, []⟩]
    pending := [none]
    locks := []
    active_thread := 0
    stdout := .Stdout
    stderr := .Stderr }

private theorem finSafeStepsIO_machine_new_harness
    {TermOk : TerminationInfo → String → String → Prop}
    {targetFn : Function} {a b : Nat}
    (hwf : (mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok ())
    (hCont : ∀ addr0 addr1 addr2,
      FinSafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
        (Machine.step (mkHarnessInitMachine targetFn a b addr0 addr1 addr2)).run) :
    FinSafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem X86_64)
        (mkU64BinHarnessProg targetFn a b) () .Stdout .Stderr).run := by
  have hwfT : (mkU64BinHarnessProg targetFn a b).checkWf (Memory.T (BasicMem X86_64)) = .ok () :=
    hwf
  unfold Machine.new
  rw [hwfT]
  have hempG : (mkU64BinHarnessProg targetFn a b).globals.entries = [] := rfl
  have hempV : (mkU64BinHarnessProg targetFn a b).vtables.entries = [] := rfl
  have hfns : (mkU64BinHarnessProg targetFn a b).functions.entries =
      [(harnessStartName, harnessStartFn a b), (harnessTargetName, targetFn)] := rfl
  have hstartFn : (liftM ((mkU64BinHarnessProg targetFn a b).functions.indexAtM
      (mkU64BinHarnessProg targetFn a b).start) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) Function) =
      pure (harnessStartFn a b) := rfl
  simp only [hempG, hempV, hfns, ForIn.forIn, List.forIn'_cons, List.forIn'_nil,
    bind_assoc, pure_bind]
  have hnewMem : (ConcurrentMemory.new (M := BasicMem X86_64) ()) = ⟨⟨[]⟩, [], 0⟩ := rfl
  rw [hnewMem]
  refine finSafeStepsIO_nd_alloc rfl (by decide) (by decide)
    (fun _ h _ => nomatch h) (by decide) fun addr0 _ => ?_
  dsimp only [Size.ZERO, List.nil_append, List.replicate, List.length]
  refine finSafeStepsIO_nd_alloc rfl (by decide) (by decide)
    (fun x hx _ => by simp at hx; subst hx; exact Nat.zero_le 8)
    (by simp [List.filter]) fun addr1 _ => ?_
  dsimp only [Size.ZERO, List.cons_append, List.nil_append, List.replicate, List.length]
  simp only [pure_bind, hstartFn]
  unfold Machine.newThread Machine.createFrame GlobalEnv.createFrame
    StackFrame.storageLive
  dsimp only
  have hlLoc0 : (liftM ((harnessStartFn a b).locals.indexAtM (harnessStartFn a b).ret) :
      ResultPanicM Ty) = pure MiniRust.unitTy := rfl
  have hlLay0 : (liftM (MiniRust.unitTy.layout (Memory.T (BasicMem X86_64))) :
      ResultPanicM LayoutStrategy) = pure (.Sized Size.ZERO Align.ONE) := by
    unfold MiniRust.unitTy; rw [MiniRust.Ty.layout.eq_def]; rfl
  have hlSz0 : (liftM ((LayoutStrategy.Sized Size.ZERO Align.ONE).expectSize
      "WF ensures all locals are sized") : ResultPanicM Size) = pure Size.ZERO := rfl
  have hlAl0 : (liftM ((LayoutStrategy.Sized Size.ZERO Align.ONE).expectAlign
      "WF ensures all locals are sized") : ResultPanicM Align) = pure Align.ONE := rfl
  have hrem0 : (SpecMap.empty : SpecMap LocalName
      (ThinPointer (Memory.Provenance (BasicMem X86_64)))).remove (harnessStartFn a b).ret =
      (none, SpecMap.empty) := rfl
  have hsd0 : StackFrame.storageDead
      ({ func := harnessStartFn a b, locals := SpecMap.empty,
         stack_pop_action := .BottomOfStack, next_block := (harnessStartFn a b).start,
         next_stmt := 0, extra := Memory.new_call } : StackFrame (BasicMem X86_64))
      ⟨⟨[⟨[], addr0, Align.ONE, .Function, true, ()⟩,
         ⟨[], addr1, Align.ONE, .Function, true, ()⟩]⟩, [], 0⟩
      (harnessStartFn a b).ret =
      pure ({ func := harnessStartFn a b, locals := SpecMap.empty,
              stack_pop_action := .BottomOfStack, next_block := harnessBb0,
              next_stmt := 0, extra := () },
            ⟨⟨[⟨[], addr0, Align.ONE, .Function, true, ()⟩,
               ⟨[], addr1, Align.ONE, .Function, true, ()⟩]⟩, [], 0⟩) := by
    unfold StackFrame.storageDead
    simp only [hlLoc0, hlLay0, hlSz0, hlAl0, hrem0, pure_bind]
    rfl
  rw [hsd0]
  have hlSd0 :
      (liftM (pure (({ func := harnessStartFn a b, locals := SpecMap.empty,
                       stack_pop_action := .BottomOfStack, next_block := harnessBb0,
                       next_stmt := 0, extra := () } : StackFrame (BasicMem X86_64)),
                    (⟨⟨[⟨[], addr0, Align.ONE, .Function, true, ()⟩,
                        ⟨[], addr1, Align.ONE, .Function, true, ()⟩]⟩, [], 0⟩ :
                      ConcurrentMemory (BasicMem X86_64))) : ResultPanicM _) :
        NdResultM (Memory.Provenance (BasicMem X86_64)) _) =
      pure ({ func := harnessStartFn a b, locals := SpecMap.empty,
              stack_pop_action := .BottomOfStack, next_block := harnessBb0,
              next_stmt := 0, extra := () },
            ⟨⟨[⟨[], addr0, Align.ONE, .Function, true, ()⟩,
               ⟨[], addr1, Align.ONE, .Function, true, ()⟩]⟩, [], 0⟩) := rfl
  have hlLoc1 : (liftM ((harnessStartFn a b).locals.indexAtM (harnessStartFn a b).ret) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) Ty) = pure MiniRust.unitTy := rfl
  have hlLay1 : (liftM (MiniRust.unitTy.layout (Memory.T (BasicMem X86_64))) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) LayoutStrategy) =
      pure (.Sized Size.ZERO Align.ONE) := by
    unfold MiniRust.unitTy; rw [MiniRust.Ty.layout.eq_def]; rfl
  have hlSz1 : (liftM ((LayoutStrategy.Sized Size.ZERO Align.ONE).expectSize
      "WF ensures all locals are sized") :
      NdResultM (Memory.Provenance (BasicMem X86_64)) Size) = pure Size.ZERO := rfl
  have hlAl1 : (liftM ((LayoutStrategy.Sized Size.ZERO Align.ONE).expectAlign
      "WF ensures all locals are sized") :
      NdResultM (Memory.Provenance (BasicMem X86_64)) Align) = pure Align.ONE := rfl
  have hlAbiU : (liftM (checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy) :
      NdResultM (Memory.Provenance (BasicMem X86_64)) Bool) = pure true := by
    unfold MiniRust.unitTy
    rw [checkAbiCompatibility.eq_def]; dsimp only
    rw [checkFieldsAbi.eq_def]; rfl
  rw [hlSd0, pure_bind]
  dsimp only
  simp only [hlLoc1, hlLay1, hlSz1, hlAl1, pure_bind, bind_assoc]
  refine finSafeStepsIO_nd_alloc rfl (by decide) (by decide)
    (fun x hx _ => by simp at hx; rcases hx with rfl | rfl <;> exact Nat.zero_le 8)
    (by simp [List.filter]) fun addr2 _ => ?_
  dsimp only [Size.ZERO, List.cons_append, List.nil_append, List.replicate, List.length]
  have hargsNil : (harnessStartFn a b).args = [] := rfl
  have hccF : (CallingConvention.C != (harnessStartFn a b).calling_convention) = false := rfl
  have hlenF : (SpecList.len ([] : List LocalName) !=
      SpecList.len ([] : List (Value (Memory.Provenance (BasicMem X86_64)) × Ty))) = false := rfl
  simp only [hargsNil, ForIn.forIn, List.forIn'_nil, hccF, hlenF, hlAbiU,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte, List.zip, List.zipWith, pure_bind]
  exact FinSafeStepsIO.next (mkHarnessInitMachine targetFn a b addr0 addr1 addr2) "" ""
    (hCont addr0 addr1 addr2)

private theorem finSafeStepsIO_harness_bb0_storageLive
    {TermOk : TerminationInfo → String → String → Prop}
    {targetFn : Function} {a b : Nat}
    (addr0 addr1 addr2 : Address)
    (hCont : ∀ addr3_1,
      (Align.mk 3).isAligned addr3_1 = true →
      FinSafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
        (Machine.step (mkHarnessAtCallMachine targetFn a b addr0 addr1 addr2 addr3_1)).run) :
    FinSafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.step (mkHarnessInitMachine targetFn a b addr0 addr1 addr2)).run := by
  let mInit := mkHarnessInitMachine targetFn a b addr0 addr1 addr2
  let retPtr : ThinPointer BasicProv := ⟨addr2, some (⟨2⟩, ())⟩
  let initFr : StackFrame (BasicMem X86_64) :=
    { func := harnessStartFn a b
      locals := ⟨[(harnessRetLocal, retPtr)]⟩
      stack_pop_action := .BottomOfStack
      next_block := harnessBb0
      next_stmt := 0
      extra := () }
  let th0 : Thread (BasicMem X86_64) := ⟨[initFr], .Enabled, []⟩
  refine finSafeStepsIO_step_none mInit th0 rfl rfl rfl rfl ?_
  have hstep1 : (th0.stepLang mInit.toGlobalEnv).run =
      .vis (.inr (.inl (.allocate .Stack (Size.mk 8) (Align.mk 3) :
        (MemSig (Memory.Provenance (BasicMem X86_64))
          (Memory.FrameExtra (BasicMem X86_64))).Req)))
        (fun resPtr =>
          .ret (.ok ⟨[mkCallerFr2Locs a b retPtr resPtr harnessBb0 1], .Enabled, []⟩)) := by
    unfold Thread.stepLang
    have hcur : (liftM th0.curFrame : LangStepM (BasicMem X86_64) _) = pure initFr := rfl
    have hblk : (liftM ((harnessStartFn a b).blocks.indexAtM harnessBb0) :
        LangStepM (BasicMem X86_64) _) = pure (harnessStartBb0 a b) := rfl
    rw [hcur, pure_bind]; dsimp only [initFr]
    rw [hblk, pure_bind]; dsimp only [harnessStartBb0]
    have hstF : ((0 : Int) ==
        SpecList.len [Statement.StorageLive harnessResLocal]) = false := rfl
    have hidxS : (liftM (SpecList.indexAtM [Statement.StorageLive harnessResLocal] 0) :
        LangStepM (BasicMem X86_64) _) = pure (.StorageLive harnessResLocal) := rfl
    simp only [hstF, Bool.false_eq_true, ↓reduceIte, hidxS, pure_bind]
    unfold Thread.evalStatementLang Thread.mutateCurFrame SpecList.mutateAtM
      StackFrame.storageLiveLang StackFrame.storageDeadLang
    have hidxF : (liftM (SpecList.indexAtM [initFr] (Int.ofNat 1 - 1)) :
        LangStepM (BasicMem X86_64) _) = pure initFr := rfl
    dsimp only [th0, List.isEmpty, SpecList.len, List.length]
    rw [hidxF, pure_bind]
    dsimp only [initFr]
    have hlTy : (liftM ((harnessStartFn a b).locals.indexAtM harnessResLocal) :
        LangStepM (BasicMem X86_64) _) = pure (.Int u64IntTy) := rfl
    have hlLay : (liftM ((Ty.Int u64IntTy).layout (Memory.T (BasicMem X86_64))) :
        LangStepM (BasicMem X86_64) _) = pure (.Sized (Size.mk 8) (Align.mk 3)) := rfl
    have hlSz : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectSize
        "WF ensures all locals are sized") : LangStepM (BasicMem X86_64) _) =
        pure (Size.mk 8) := rfl
    have hlAl : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectAlign
        "WF ensures all locals are sized") : LangStepM (BasicMem X86_64) _) =
        pure (Align.mk 3) := rfl
    have hrem : (⟨[(harnessRetLocal, retPtr)]⟩ :
        SpecMap LocalName (ThinPointer (Memory.Provenance (BasicMem X86_64)))).remove
        harnessResLocal = (none, ⟨[(harnessRetLocal, retPtr)]⟩) := rfl
    simp only [hlTy, hlLay, hlSz, hlAl, hrem, pure_bind, bind_assoc]
    rfl
  rw [hstep1]
  refine finSafeStepsIO_stepUntilYield_alloc rfl (by decide) (by decide)
    (fun x hx _ => by simp at hx; rcases hx with rfl | rfl | rfl <;> (dsimp; omega))
    (by simp [List.filter]) fun addr3_1 hal3_1 => ?_
  dsimp only [List.cons_append, List.nil_append, List.length]
  rw [expandNonAtomic.eq_def, stepUntilYield.eq_def]
  dsimp only [ITree.bind]
  exact FinSafeStepsIO.next
    (mkHarnessAtCallMachine targetFn a b addr0 addr1 addr2 addr3_1) "" ""
    (hCont addr3_1 hal3_1)

private theorem fnFromPtr_harnessTarget {targetFn : Function} {a b : Nat}
    (addr0 addr1 : Address) :
    let m := mkHarnessAtCallMachine targetFn a b addr0 addr1 0 0
    let fnPtr1 : ThinPointer (Memory.Provenance (BasicMem X86_64)) :=
      ⟨addr1, some (⟨1⟩, ())⟩
    m.toGlobalEnv.fnFromPtr (.Ptr (fnPtr1.widen none)) = pure targetFn := by
  intro m fnPtr1
  unfold GlobalEnv.fnFromPtr
  have h01 : ((⟨addr0, some (⟨0⟩, ())⟩ :
      ThinPointer (Memory.Provenance (BasicMem X86_64))) == fnPtr1) = false := by
    change ((addr0 == addr1) &&
      ((some (⟨0⟩, ()) : Option BasicProv) == some (⟨1⟩, ()))) = false
    cases (addr0 == addr1) <;> rfl
  have h11 : ((⟨addr1, some (⟨1⟩, ())⟩ :
      ThinPointer (Memory.Provenance (BasicMem X86_64))) == fnPtr1) = true := by
    change ((addr1 == addr1) &&
      ((some (⟨1⟩, ()) : Option BasicProv) == some (⟨1⟩, ()))) = true
    rw [beq_self_eq_true addr1]; rfl
  have hcmpFn : compare harnessTargetName harnessStartName = .gt := rfl
  dsimp only [m, mkHarnessAtCallMachine, Machine.toGlobalEnv, mkHarnessFnPtrs,
    SpecMap.insertOnly, SpecMap.insert, SpecMap.empty, SpecMap.insertSorted,
    ThinPointer.widen, Option.isSome]
  rw [hcmpFn]
  dsimp only [List.find?]
  simp only [Bool.false_eq_true, ↓reduceIte, h01, h11]
  rfl

private theorem memFrameInv_callee_init {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    (hret : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    {arg0 arg1 : LocalName}
    (hty0 : pf.fn.locals.get arg0 = some (.Int u64IntTy))
    (hty1 : pf.fn.locals.get arg1 = some (.Int u64IntTy))
    (hne01 : arg0 ≠ arg1) (hneR0 : pf.fn.ret ≠ arg0) (hneR1 : pf.fn.ret ≠ arg1)
    {retIdx idx0 idx1 : Nat} {sRet s0 s1 : STy}
    (hfindR : findLocalIdx pf.localEntries pf.fn.ret = some (retIdx, sRet))
    (hfind0 : findLocalIdx pf.localEntries arg0 = some (idx0, s0))
    (hfind1 : findLocalIdx pf.localEntries arg1 = some (idx1, s1))
    {addr0 addr1 addr2 addr3_1 addrRet addrArg0 addrArg1 : Address}
    (hal3_1 : (Align.mk 3).isAligned addr3_1 = true)
    (halRet : (Align.mk 3).isAligned addrRet = true)
    (halArg0 : (Align.mk 3).isAligned addrArg0 = true)
    (halArg1 : (Align.mk 3).isAligned addrArg1 = true)
    {bsA bsB : List (AbstractByte BasicProv)}
    (hbsALen : bsA.length = 8) (hbsBLen : bsB.length = 8) :
    let u8Uninit := List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProv)
    let mmCall1 : BasicMem X86_64 :=
      ⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
         ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
         ⟨[], addr2, Align.ONE, .Stack, true, ()⟩,
         ⟨u8Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩,
         ⟨u8Uninit, addrRet, Align.mk 3, .Stack, true, ()⟩,
         ⟨bsA, addrArg0, Align.mk 3, .Stack, true, ()⟩,
         ⟨bsB, addrArg1, Align.mk 3, .Stack, true, ()⟩ ]⟩
    let mmCall2 : BasicMem X86_64 :=
      ⟨lowInitAllocs ++
        [ ⟨u8Uninit, slotAddr 64 retIdx, Align.mk 3, .Stack, true, ()⟩,
          ⟨bsA, slotAddr 64 idx0, Align.mk 3, .Stack, true, ()⟩,
          ⟨bsB, slotAddr 64 idx1, Align.mk 3, .Stack, true, ()⟩ ]⟩
    let locs1 :=
      ((SpecMap.empty.insertOnly pf.fn.ret ⟨addrRet, some (⟨4⟩, ())⟩).insertOnly
        arg0 ⟨addrArg0, some (⟨5⟩, ())⟩).insertOnly
        arg1 ⟨addrArg1, some (⟨6⟩, ())⟩
    let locs2 :=
      ((SpecMap.empty.insertOnly pf.fn.ret ⟨slotAddr 64 retIdx, some (⟨4⟩, ())⟩).insertOnly
        arg0 ⟨slotAddr 64 idx0, some (⟨5⟩, ())⟩).insertOnly
        arg1 ⟨slotAddr 64 idx1, some (⟨6⟩, ())⟩
    MemFrameInv pf mmCall1 mmCall2 locs1 locs2 := by
  intro u8Uninit mmCall1 mmCall2 locs1 locs2
  have hu64L : (Ty.Int u64IntTy).layout? X86_64 = some (.Sized (Size.mk 8) (Align.mk 3)) := rfl
  have h0 := memFrameInv_init4 (pf := pf) addr0 addr1 addr2 addr3_1 hal3_1
  have h1 := memFrameInv_alloc_insert hpure h0 rfl hret hu64L hfindR
    (by decide) (by decide) halRet
  have hnone0 : (SpecMap.empty.insertOnly pf.fn.ret
      (⟨slotAddr 64 retIdx, some (⟨4⟩, ())⟩ : ThinPointer BasicProv)).get arg0 = none := by
    rw [specMap_get_insertOnly_ne _ hneR0.symm]; rfl
  have h2 := memFrameInv_alloc_insert hpure h1 hnone0 hty0 hu64L hfind0
    (by decide) (by decide) halArg0
  have hnone1 : ((SpecMap.empty.insertOnly pf.fn.ret
      (⟨slotAddr 64 retIdx, some (⟨4⟩, ())⟩ : ThinPointer BasicProv)).insertOnly
      arg0 ⟨slotAddr 64 idx0, some (⟨5⟩, ())⟩).get arg1 = none := by
    rw [specMap_get_insertOnly_ne _ hne01.symm, specMap_get_insertOnly_ne _ hneR1.symm]; rfl
  have h3 := memFrameInv_alloc_insert hpure h2 hnone1 hty1 hu64L hfind1
    (by decide) (by decide) halArg1
  have hlenLow : lowInitAllocs.length = 4 := rfl
  have hsA := memFrameInv_store h3 (k := 5)
    (by simp) (by simp [hlenLow]) (bs := bsA) (by simpa [lowInitAllocs] using hbsALen)
  have hsB := memFrameInv_store hsA (k := 6)
    (by simp) (by simp [hlenLow]) (bs := bsB) (by simpa [lowInitAllocs] using hbsBLen)
  exact hsB

private theorem harness_bb0_call_stepLang
    {pf : ParsedFn} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hcc : pf.fn.calling_convention = .Rust)
    (hret : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    {arg0 arg1 : LocalName}
    (hargs : pf.fn.args = [arg0, arg1])
    (hty0 : pf.fn.locals.get arg0 = some (.Int u64IntTy))
    (hty1 : pf.fn.locals.get arg1 = some (.Int u64IntTy))
    (hne01 : arg0 ≠ arg1) (hneR0 : pf.fn.ret ≠ arg0) (hneR1 : pf.fn.ret ≠ arg1)
    {bsA bsB : List (AbstractByte BasicProv)}
    (hencA : (Ty.Int u64IntTy).encode X86_64 (.Int (Int.ofNat a)) = .ret bsA)
    (hencB : (Ty.Int u64IntTy).encode X86_64 (.Int (Int.ofNat b)) = .ret bsB)
    (addr0 addr1 addr2 addr3_1 : Address) :
    let mAt := mkHarnessAtCallMachine pf.fn a b addr0 addr1 addr2 addr3_1
    let u8Uninit := List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProv)
    let retPtr1 : ThinPointer BasicProv := ⟨addr2, some (⟨2⟩, ())⟩
    let resPtr1 : ThinPointer BasicProv := ⟨addr3_1, some (⟨3⟩, ())⟩
    let callerFr1 := mkCallerFr2Locs a b retPtr1 resPtr1 harnessBb0 1
    let thAt : Thread (BasicMem X86_64) := ⟨[callerFr1], .Enabled, []⟩
    ∃ k2B,
      (thAt.stepLang mAt.toGlobalEnv).run =
        .vis (.inr (.inl (.store resPtr1 u8Uninit (Align.mk 3) .None :
          (MemSig (Memory.Provenance (BasicMem X86_64))
            (Memory.FrameExtra (BasicMem X86_64))).Req))) k2B ∧
      k2B () =
        .vis (.inr (.inl (.allocate .Stack (Size.mk 8) (Align.mk 3) :
          (MemSig (Memory.Provenance (BasicMem X86_64))
            (Memory.FrameExtra (BasicMem X86_64))).Req))) (fun pRet1 =>
        .vis (.inr (.inl (.allocate .Stack (Size.mk 8) (Align.mk 3) :
          (MemSig (Memory.Provenance (BasicMem X86_64))
            (Memory.FrameExtra (BasicMem X86_64))).Req))) (fun p0_1 =>
        .vis (.inr (.inl (.allocate .Stack (Size.mk 8) (Align.mk 3) :
          (MemSig (Memory.Provenance (BasicMem X86_64))
            (Memory.FrameExtra (BasicMem X86_64))).Req))) (fun p1_1 =>
        .vis (.inr (.inl (.storeUnwrap p0_1 bsA (Align.mk 3) .None :
          (MemSig (Memory.Provenance (BasicMem X86_64))
            (Memory.FrameExtra (BasicMem X86_64))).Req))) (fun () =>
        .vis (.inr (.inl (.storeUnwrap p1_1 bsB (Align.mk 3) .None :
          (MemSig (Memory.Provenance (BasicMem X86_64))
            (Memory.FrameExtra (BasicMem X86_64))).Req))) (fun () =>
        .ret (.ok ⟨[callerFr1,
          { func := pf.fn
            locals :=
              ((SpecMap.empty.insertOnly pf.fn.ret pRet1).insertOnly
                arg0 p0_1).insertOnly arg1 p1_1
            stack_pop_action := .BackToCaller (some harnessBb1) none resPtr1
            next_block := pf.fn.start
            next_stmt := 0
            extra := () }], .Enabled, []⟩)))))) := by
  intro mAt u8Uninit retPtr1 resPtr1 callerFr1 thAt
  have hrepA : u64IntTy.canRepresent (Int.ofNat a) = true :=
    canRepresent_ofNat_unsigned u64IntTy rfl validSize8 ha
  have hrepB : u64IntTy.canRepresent (Int.ofNat b) = true :=
    canRepresent_ofNat_unsigned u64IntTy rfl validSize8 hb
  have hchkA := checkValue_of_scalarValOk mAt.toGlobalEnv scalarRoundTrip_u64
    (ty := .Int u64IntTy) (v := .Int (Int.ofNat a)) hrepA
  have hchkB := checkValue_of_scalarValOk mAt.toGlobalEnv scalarRoundTrip_u64
    (ty := .Int u64IntTy) (v := .Int (Int.ofNat b)) hrepB
  unfold Thread.stepLang
  have hcur : (liftM thAt.curFrame : LangStepM (BasicMem X86_64) _) = pure callerFr1 := rfl
  have hblk : (liftM ((harnessStartFn a b).blocks.indexAtM harnessBb0) :
      LangStepM (BasicMem X86_64) _) = pure (harnessStartBb0 a b) := rfl
  rw [hcur, pure_bind]; dsimp only [callerFr1, mkCallerFr2Locs]
  rw [hblk, pure_bind]; dsimp only [harnessStartBb0]
  have hstT : ((1 : Int) ==
      SpecList.len [Statement.StorageLive harnessResLocal]) = true := rfl
  simp only [hstT, ↓reduceIte]
  unfold Thread.evalTerminatorLang
  dsimp only
  have hplRes : thAt.evalPlaceLang mAt.toGlobalEnv (.Local harnessResLocal) =
      pure ((⟨resPtr1.widen none, true⟩, .Int u64IntTy), thAt) := rfl
  rw [hplRes, pure_bind]; dsimp only
  unfold GlobalEnv.prepareForInplacePassingLang deinitLang
  have hlLay : (liftM ((Ty.Int u64IntTy).layout (Memory.T (BasicMem X86_64))) :
      LangStepM (BasicMem X86_64) _) = pure (.Sized (Size.mk 8) (Align.mk 3)) := rfl
  have hlSz : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectSize
      "WF ensures arguments and return types are sized") :
      LangStepM (BasicMem X86_64) _) = pure (Size.mk 8) := rfl
  have hlAl : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectAlign
      "WF ensures arguments and return types are sized") :
      LangStepM (BasicMem X86_64) _) = pure (Align.mk 3) := rfl
  simp only [hlLay, hlSz, hlAl, pure_bind]
  refine ⟨_, rfl, ?_⟩
  dsimp only [ITree.bind, ExceptT.bindCont]
  change (Bind.bind (m := LangStepM (BasicMem X86_64)) _ _).run = _
  have hevCallee : thAt.evalValueLang mAt.toGlobalEnv
      (.Constant (.FnPointer harnessTargetName) (.Ptr .FnPtr)) =
      pure ((.Ptr ((⟨addr1, some (⟨1⟩, ())⟩ :
        ThinPointer (Memory.Provenance (BasicMem X86_64))).widen none), .Ptr .FnPtr), thAt) :=
    rfl
  rw [hevCallee, pure_bind]; dsimp only
  have hfnLookup : (liftM (mAt.toGlobalEnv.fnFromPtr
      (.Ptr ((⟨addr1, some (⟨1⟩, ())⟩ :
        ThinPointer (Memory.Provenance (BasicMem X86_64))).widen none))) :
      LangStepM (BasicMem X86_64) Function) = pure pf.fn := by
    have hfp : mAt.toGlobalEnv.fnFromPtr
        (.Ptr ((⟨addr1, some (⟨1⟩, ())⟩ :
          ThinPointer (Memory.Provenance (BasicMem X86_64))).widen none)) =
        pure pf.fn := fnFromPtr_harnessTarget addr0 addr1
    rw [hfp]; rfl
  rw [hfnLookup, pure_bind]
  dsimp only [SpecList.mapStateM, Thread.evalArgumentLang]
  have hevA : thAt.evalValueLang mAt.toGlobalEnv
      (.Constant (.Int (Int.ofNat a)) (.Int u64IntTy)) =
      pure ((.Int (Int.ofNat a), .Int u64IntTy), thAt) := rfl
  have hevB : thAt.evalValueLang mAt.toGlobalEnv
      (.Constant (.Int (Int.ofNat b)) (.Int u64IntTy)) =
      pure ((.Int (Int.ofNat b), .Int u64IntTy), thAt) := rfl
  simp only [hevA, hevB, pure_bind]
  unfold Thread.evalCallLang GlobalEnv.createFrameLang
  rw [hcc, hargs]
  simp only [ForIn.forIn, List.forIn'_cons, List.forIn'_nil, bind_assoc, pure_bind]
  unfold StackFrame.storageLiveLang StackFrame.storageDeadLang
  have hlTyR : (liftM (pf.fn.locals.indexAtM pf.fn.ret) :
      LangStepM (BasicMem X86_64) Ty) = pure (.Int u64IntTy) := by
    unfold SpecMap.indexAtM Option.unwrapM; rw [hret]; rfl
  have hlTy0 : (liftM (pf.fn.locals.indexAtM arg0) :
      LangStepM (BasicMem X86_64) Ty) = pure (.Int u64IntTy) := by
    unfold SpecMap.indexAtM Option.unwrapM; rw [hty0]; rfl
  have hlTy1 : (liftM (pf.fn.locals.indexAtM arg1) :
      LangStepM (BasicMem X86_64) Ty) = pure (.Int u64IntTy) := by
    unfold SpecMap.indexAtM Option.unwrapM; rw [hty1]; rfl
  have hlSzL : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectSize
      "WF ensures all locals are sized") : LangStepM (BasicMem X86_64) _) =
      pure (Size.mk 8) := rfl
  have hlAlL : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectAlign
      "WF ensures all locals are sized") : LangStepM (BasicMem X86_64) _) =
      pure (Align.mk 3) := rfl
  have hremEmpty : (SpecMap.empty : SpecMap LocalName
      (ThinPointer (Memory.Provenance (BasicMem X86_64)))).remove pf.fn.ret =
      (none, SpecMap.empty) := rfl
  simp only [hlTyR, hlLay, hlSzL, hlAlL, hremEmpty, pure_bind, bind_assoc]
  refine congrArg (ITree.vis (E := LangStepSig (BasicMem X86_64)) _)
    (funext fun (pRet1 : ThinPointer (Memory.Provenance (BasicMem X86_64))) => ?_)
  dsimp only [ITree.bind, ExceptT.bindCont]
  change (Bind.bind (m := LangStepM (BasicMem X86_64)) _ _).run = _
  have hrem0 : ((SpecMap.empty.insertOnly pf.fn.ret pRet1).remove arg0).1 = none := by
    have hs := localKeysSorted_insertOnly localKeysSorted_empty pf.fn.ret pRet1
    rw [specMap_remove_fst_eq_get hs, specMap_get_insertOnly_ne _ hneR0.symm]; rfl
  simp only [hlTy0, hlLay, hlSzL, hlAlL, hrem0, pure_bind]
  refine congrArg (ITree.vis (E := LangStepSig (BasicMem X86_64)) _)
    (funext fun (p0_1 : ThinPointer (Memory.Provenance (BasicMem X86_64))) => ?_)
  dsimp only [ITree.bind, ExceptT.bindCont]
  change (Bind.bind (m := LangStepM (BasicMem X86_64)) _ _).run = _
  have hrem1 : ((((SpecMap.empty.insertOnly pf.fn.ret pRet1).remove arg0).2.insertOnly
      arg0 p0_1).remove arg1).1 = none := by
    have hs0 := localKeysSorted_remove
      (localKeysSorted_insertOnly localKeysSorted_empty pf.fn.ret pRet1) arg0
    have hs1 := localKeysSorted_insertOnly hs0 arg0 p0_1
    rw [specMap_remove_fst_eq_get hs1, specMap_get_insertOnly_ne _ hne01.symm,
        specMap_get_remove_ne
          (localKeysSorted_insertOnly localKeysSorted_empty pf.fn.ret pRet1) hne01.symm,
        specMap_get_insertOnly_ne _ hneR1.symm]
    rfl
  simp only [hlTy1, hlLay, hlSzL, hlAlL, hrem1, pure_bind]
  refine congrArg (ITree.vis (E := LangStepSig (BasicMem X86_64)) _)
    (funext fun (p1_1 : ThinPointer (Memory.Provenance (BasicMem X86_64))) => ?_)
  dsimp only [ITree.bind, ExceptT.bindCont]
  change (Bind.bind (m := LangStepM (BasicMem X86_64)) _ _).run = _
  let locs1 := ((SpecMap.empty.insertOnly pf.fn.ret pRet1).insertOnly
    arg0 p0_1).insertOnly arg1 p1_1
  have hlocsClean :
      (((((SpecMap.empty.insertOnly pf.fn.ret pRet1).remove arg0).2.insertOnly
        arg0 p0_1).remove arg1).2.insertOnly arg1 p1_1) = locs1 :=
    specMap_three_insertOnly_clean pRet1 p0_1 p1_1 hne01 hneR0 hneR1
  rw [hlocsClean]
  have hccF : (CallingConvention.Rust != CallingConvention.Rust) = false := rfl
  have hlAbi : (liftM (checkAbiCompatibility (.Int u64IntTy) (.Int u64IntTy)) :
      LangStepM (BasicMem X86_64) Bool) = pure true := by
    rw [checkAbiCompatibility.eq_def]; rfl
  have hlenF : (SpecList.len [arg0, arg1] !=
      SpecList.len [((.Int (Int.ofNat a) :
                      Value (Memory.Provenance (BasicMem X86_64))), Ty.Int u64IntTy),
                    ((.Int (Int.ofNat b) :
                      Value (Memory.Provenance (BasicMem X86_64))), Ty.Int u64IntTy)]) =
      false := rfl
  have hlAlA : (liftM ((LayoutStrategy.Sized (Size.mk 8) (Align.mk 3)).expectAlign
      "WF ensures function arguments are sized") :
      LangStepM (BasicMem X86_64) _) = pure (Align.mk 3) := rfl
  have hlGet0 : (liftM (locs1.indexAtM arg0) : LangStepM (BasicMem X86_64) _) =
      pure p0_1 := by
    unfold SpecMap.indexAtM Option.unwrapM
    have hg0 : locs1.get arg0 = some p0_1 := by
      dsimp only [locs1]; rw [specMap_get_insertOnly_ne _ hne01, specMap_get_insertOnly_eq]
    rw [hg0]; rfl
  have hlGet1 : (liftM (locs1.indexAtM arg1) : LangStepM (BasicMem X86_64) _) =
      pure p1_1 := by
    unfold SpecMap.indexAtM Option.unwrapM
    have hg1 : locs1.get arg1 = some p1_1 := specMap_get_insertOnly_eq _ _ _
    rw [hg1]; rfl
  simp only [hccF, hlenF, Bool.false_eq_true, ↓reduceIte, hlAbi, Bool.not_true,
    List.zip, List.zipWith, List.forIn'_cons, List.forIn'_nil,
    hlTy0, hlTy1, hlLay, hlAlA, hlGet0, hlGet1, pure_bind, bind_assoc]
  unfold GlobalEnv.typedStoreUnwrapLang
  have hlOkA : (liftM (ResultPanicM.isOk
      (mAt.toGlobalEnv.checkValue (.Int (Int.ofNat a)) (.Int u64IntTy))) :
      LangStepM (BasicMem X86_64) Bool) = pure true := by
    rw [hchkA.2.1]; rfl
  have hlEncA : (liftM ((Ty.Int u64IntTy).encode (Memory.T (BasicMem X86_64))
      (Prov := Memory.Provenance (BasicMem X86_64)) (.Int (Int.ofNat a))) :
      LangStepM (BasicMem X86_64) _) = pure bsA :=
    congrArg (liftM : PanicM _ → LangStepM (BasicMem X86_64) _) hencA
  have hlOkB : (liftM (ResultPanicM.isOk
      (mAt.toGlobalEnv.checkValue (.Int (Int.ofNat b)) (.Int u64IntTy))) :
      LangStepM (BasicMem X86_64) Bool) = pure true := by
    rw [hchkB.2.1]; rfl
  have hlEncB : (liftM ((Ty.Int u64IntTy).encode (Memory.T (BasicMem X86_64))
      (Prov := Memory.Provenance (BasicMem X86_64)) (.Int (Int.ofNat b))) :
      LangStepM (BasicMem X86_64) _) = pure bsB :=
    congrArg (liftM : PanicM _ → LangStepM (BasicMem X86_64) _) hencB
  have hlPureU : (liftM (pure () : PanicM Unit) : LangStepM (BasicMem X86_64) Unit) =
      pure () := rfl
  simp only [hlOkA, hlEncA, hlOkB, hlEncB, assertM, ↓reduceIte, hlPureU,
    Thread.mutateCurStack, pure_bind]
  rfl

private theorem finSafeStepsIO_harness_bb0_call
    {TermOk : TerminationInfo → String → String → Prop}
    {pf : ParsedFn} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hcc : pf.fn.calling_convention = .Rust)
    (hret : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    {arg0 arg1 : LocalName}
    (hargs : pf.fn.args = [arg0, arg1])
    (hty0 : pf.fn.locals.get arg0 = some (.Int u64IntTy))
    (hty1 : pf.fn.locals.get arg1 = some (.Int u64IntTy))
    (hne01 : arg0 ≠ arg1) (hneR0 : pf.fn.ret ≠ arg0) (hneR1 : pf.fn.ret ≠ arg1)
    {bsA bsB : List (AbstractByte BasicProv)}
    (hencA : (Ty.Int u64IntTy).encode X86_64 (.Int (Int.ofNat a)) = .ret bsA)
    (hbsALen : bsA.length = 8)
    (hencB : (Ty.Int u64IntTy).encode X86_64 (.Int (Int.ofNat b)) = .ret bsB)
    (hbsBLen : bsB.length = 8)
    (addr0 addr1 addr2 addr3_1 : Address)
    (hal3_1 : (Align.mk 3).isAligned addr3_1 = true)
    (hCont : ∀ addrRet addrArg0 addrArg1,
      (Align.mk 3).isAligned addrRet = true →
      (Align.mk 3).isAligned addrArg0 = true →
      (Align.mk 3).isAligned addrArg1 = true →
      let u8Uninit := List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProv)
      let retPtr1 : ThinPointer BasicProv := ⟨addr2, some (⟨2⟩, ())⟩
      let resPtr1 : ThinPointer BasicProv := ⟨addr3_1, some (⟨3⟩, ())⟩
      let callerFr1 := mkCallerFr2Locs a b retPtr1 resPtr1 harnessBb0 1
      let locs1 :=
        ((SpecMap.empty.insertOnly pf.fn.ret ⟨addrRet, some (⟨4⟩, ())⟩).insertOnly
          arg0 ⟨addrArg0, some (⟨5⟩, ())⟩).insertOnly
          arg1 ⟨addrArg1, some (⟨6⟩, ())⟩
      let calleeFr1 : StackFrame (BasicMem X86_64) :=
        { func := pf.fn
          locals := locs1
          stack_pop_action := .BackToCaller (some harnessBb1) none resPtr1
          next_block := pf.fn.start
          next_stmt := 0
          extra := () }
      let mmCall1 : BasicMem X86_64 :=
        ⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
           ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
           ⟨[], addr2, Align.ONE, .Stack, true, ()⟩,
           ⟨u8Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩,
           ⟨u8Uninit, addrRet, Align.mk 3, .Stack, true, ()⟩,
           ⟨bsA, addrArg0, Align.mk 3, .Stack, true, ()⟩,
           ⟨bsB, addrArg1, Align.mk 3, .Stack, true, ()⟩ ]⟩
      let mCall1 : Machine (BasicMem X86_64) :=
        { (mkHarnessAtCallMachine pf.fn a b addr0 addr1 addr2 addr3_1) with
          mem := ⟨mmCall1, [], 3⟩
          threads := [⟨[callerFr1, calleeFr1], .Enabled, []⟩]
          pending := [none] }
      FinSafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
        (Machine.step mCall1).run) :
    FinSafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.step (mkHarnessAtCallMachine pf.fn a b addr0 addr1 addr2 addr3_1)).run := by
  let mAt := mkHarnessAtCallMachine pf.fn a b addr0 addr1 addr2 addr3_1
  let u8Uninit := List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProv)
  let retPtr1 : ThinPointer BasicProv := ⟨addr2, some (⟨2⟩, ())⟩
  let resPtr1 : ThinPointer BasicProv := ⟨addr3_1, some (⟨3⟩, ())⟩
  let callerFr1 := mkCallerFr2Locs a b retPtr1 resPtr1 harnessBb0 1
  let thAt : Thread (BasicMem X86_64) := ⟨[callerFr1], .Enabled, []⟩
  -- Step 2A: `prepareForInplacePassingLang` (`deinitLang` on slot 3) -> yield 1
  refine finSafeStepsIO_step_none mAt thAt rfl rfl rfl rfl ?_
  obtain ⟨k2B, hstep2A, hk2B⟩ := harness_bb0_call_stepLang ha hb hcc hret hargs hty0 hty1
    hne01 hneR0 hneR1 hencA hencB addr0 addr1 addr2 addr3_1
  let mmAt := mAt.mem.memory
  have h3At : 3 < mmAt.allocations.length := by simp [mmAt, mAt, mkHarnessAtCallMachine]
  have hreqDeinit := handleRaceMemCastReq_beginNaStore (mm := mmAt) (next := 0)
    (ipc := mAt.intptrcast) (sz := Size.mk 8) (al := Align.mk 3) (bs := u8Uninit)
    h3At (p := resPtr1) rfl rfl rfl rfl hal3_1
  have hsz8F : (Size.mk 8).isZero = false := rfl
  simp only [hsz8F, Bool.false_eq_true, ↓reduceIte] at hreqDeinit
  let accDeinit : Access := ⟨.Store, .None, ⟨3⟩, addr3_1, Size.mk 8⟩
  have hset3Id : mmAt.allocations.set 3 { (mmAt.allocations[3]'h3At) with data := u8Uninit } =
      mmAt.allocations := rfl
  have hsu2A : stepUntilYield (expandNonAtomic (thAt.stepLang mAt.toGlobalEnv).run)
      ⟨mAt.mem, mAt.intptrcast⟩ mAt.toSchedulerPool =
      .ret (.ok (.inr (.vis (.inr (.inl (.endAccess 0))) (fun () => expandNonAtomic (k2B ()))),
        ⟨⟨mmAt, [(0, accDeinit)], 1⟩, mAt.intptrcast⟩, mAt.toSchedulerPool)) := by
    rw [hstep2A, expandNonAtomic.eq_def]; dsimp only
    rw [stepUntilYield.eq_def]; dsimp only
    change ITree.bind
      (SharedMem.handleRaceMemCastReq ⟨⟨mmAt, [], 0⟩, mAt.intptrcast⟩ _).run _ = _
    rw [hreqDeinit]; dsimp only [Bind.bind, ITree.bind]
    rw [hset3Id, stepUntilYield.eq_def]; rfl
  refine hsu2A.symm ▸ .next _ "" "" ?_
  -- Step 2B: `endAccess 0`, allocate `pf.fn.ret`, `arg0`, `arg1`, store `bsA` -> yield 2
  let m2B := mkPostMachine mAt
    (.inr (.vis (.inr (.inl (.endAccess 0))) (fun () => expandNonAtomic (k2B ()))),
     ⟨⟨mmAt, [(0, accDeinit)], 1⟩, mAt.intptrcast⟩, mAt.toSchedulerPool)
  refine finSafeStepsIO_step_endAccess m2B thAt rfl rfl rfl rfl rfl ?_
  rw [hk2B]
  refine finSafeStepsIO_stepUntilYield_alloc rfl (by decide) (by decide)
    (fun x hx _ => by
      simp [mmAt, mAt, mkHarnessAtCallMachine] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> (dsimp [u8Uninit]; omega))
    (by simp [mmAt, mAt, mkHarnessAtCallMachine, List.filter]) fun addrRet halRet => ?_
  dsimp only [mmAt, mAt, mkHarnessAtCallMachine, List.cons_append, List.nil_append, List.length]
  refine finSafeStepsIO_stepUntilYield_alloc rfl (by decide) (by decide)
    (fun x hx _ => by
      simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> (dsimp [u8Uninit]; omega))
    (by simp [List.filter]) fun addrArg0 halArg0 => ?_
  dsimp only [List.cons_append, List.nil_append, List.length]
  refine finSafeStepsIO_stepUntilYield_alloc rfl (by decide) (by decide)
    (fun x hx _ => by
      simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [u8Uninit]; omega))
    (by simp [List.filter]) fun addrArg1 halArg1 => ?_
  dsimp only [List.cons_append, List.nil_append, List.length]
  let pRet1 : ThinPointer BasicProv := ⟨addrRet, some (⟨4⟩, ())⟩
  let p0_1 : ThinPointer BasicProv := ⟨addrArg0, some (⟨5⟩, ())⟩
  let p1_1 : ThinPointer BasicProv := ⟨addrArg1, some (⟨6⟩, ())⟩
  let mmPreA : BasicMem X86_64 :=
    ⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
       ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
       ⟨[], addr2, Align.ONE, .Stack, true, ()⟩,
       ⟨u8Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩,
       ⟨u8Uninit, addrRet, Align.mk 3, .Stack, true, ()⟩,
       ⟨u8Uninit, addrArg0, Align.mk 3, .Stack, true, ()⟩,
       ⟨u8Uninit, addrArg1, Align.mk 3, .Stack, true, ()⟩ ]⟩
  let mmMidA : BasicMem X86_64 :=
    ⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
       ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
       ⟨[], addr2, Align.ONE, .Stack, true, ()⟩,
       ⟨u8Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩,
       ⟨u8Uninit, addrRet, Align.mk 3, .Stack, true, ()⟩,
       ⟨bsA, addrArg0, Align.mk 3, .Stack, true, ()⟩,
       ⟨u8Uninit, addrArg1, Align.mk 3, .Stack, true, ()⟩ ]⟩
  let mmCall1 : BasicMem X86_64 :=
    ⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
       ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
       ⟨[], addr2, Align.ONE, .Stack, true, ()⟩,
       ⟨u8Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩,
       ⟨u8Uninit, addrRet, Align.mk 3, .Stack, true, ()⟩,
       ⟨bsA, addrArg0, Align.mk 3, .Stack, true, ()⟩,
       ⟨bsB, addrArg1, Align.mk 3, .Stack, true, ()⟩ ]⟩
  let calleeFr1 : StackFrame (BasicMem X86_64) :=
    { func := pf.fn
      locals := ((SpecMap.empty.insertOnly pf.fn.ret pRet1).insertOnly
                  arg0 p0_1).insertOnly arg1 p1_1
      stack_pop_action := .BackToCaller (some harnessBb1) none resPtr1
      next_block := pf.fn.start
      next_stmt := 0
      extra := () }
  have h5Pre : 5 < mmPreA.allocations.length := by simp [mmPreA]
  have hreqStoreA := handleRaceMemCastReq_beginNaStoreUnwrap (mm := mmPreA) (next := 1)
    (ipc := m2B.intptrcast) (al := Align.mk 3) (bs := bsA)
    h5Pre (p := p0_1) rfl hbsALen rfl rfl halArg0
  let accStoreA : Access := ⟨.Store, .None, ⟨5⟩, addrArg0, Size.mk 8⟩
  let k2C : ITree (LangStepSig (BasicMem X86_64))
      (Except TerminationInfo (Thread (BasicMem X86_64))) :=
    .vis (.inr (.inl (.storeUnwrap p1_1 bsB (Align.mk 3) .None :
      (MemSig (Memory.Provenance (BasicMem X86_64))
        (Memory.FrameExtra (BasicMem X86_64))).Req)))
      (fun () => .ret (.ok ⟨[callerFr1, calleeFr1], .Enabled, []⟩))
  have hsu2B : stepUntilYield (expandNonAtomic
      (.vis (.inr (.inl (.storeUnwrap p0_1 bsA (Align.mk 3) .None :
        (MemSig (Memory.Provenance (BasicMem X86_64))
          (Memory.FrameExtra (BasicMem X86_64))).Req))) (fun () => k2C)))
      ⟨⟨mmPreA, [], 1⟩, m2B.intptrcast⟩ m2B.toSchedulerPool =
      .ret (.ok (.inr (.vis (.inr (.inl (.endAccess 1))) (fun () => expandNonAtomic k2C)),
        ⟨⟨mmMidA, [(1, accStoreA)], 2⟩, m2B.intptrcast⟩, m2B.toSchedulerPool)) := by
    rw [expandNonAtomic.eq_def]; dsimp only
    rw [stepUntilYield.eq_def]; dsimp only
    rw [hreqStoreA]; dsimp only [Bind.bind, ITree.bind]
    rw [stepUntilYield.eq_def]; rfl
  refine hsu2B.symm ▸ .next _ "" "" ?_
  -- Step 2C: `endAccess 1`, store `bsB` -> yield 3
  let m2C := mkPostMachine m2B
    (.inr (.vis (.inr (.inl (.endAccess 1))) (fun () => expandNonAtomic k2C)),
     ⟨⟨mmMidA, [(1, accStoreA)], 2⟩, m2B.intptrcast⟩, m2B.toSchedulerPool)
  refine finSafeStepsIO_step_endAccess m2C thAt rfl rfl rfl rfl rfl ?_
  have h6Mid : 6 < mmMidA.allocations.length := by simp [mmMidA]
  have hreqStoreB := handleRaceMemCastReq_beginNaStoreUnwrap (mm := mmMidA) (next := 2)
    (ipc := m2C.intptrcast) (al := Align.mk 3) (bs := bsB)
    h6Mid (p := p1_1) rfl hbsBLen rfl rfl halArg1
  let accStoreB : Access := ⟨.Store, .None, ⟨6⟩, addrArg1, Size.mk 8⟩
  have hsu2C : stepUntilYield (expandNonAtomic k2C)
      ⟨⟨mmMidA, [], 2⟩, m2C.intptrcast⟩ m2C.toSchedulerPool =
      .ret (.ok (.inr (.vis (.inr (.inl (.endAccess 2)))
        (fun () => expandNonAtomic (.ret (.ok ⟨[callerFr1, calleeFr1], .Enabled, []⟩)))),
        ⟨⟨mmCall1, [(2, accStoreB)], 3⟩, m2C.intptrcast⟩, m2C.toSchedulerPool)) := by
    dsimp only [k2C]
    rw [expandNonAtomic.eq_def]; dsimp only
    rw [stepUntilYield.eq_def]; dsimp only
    rw [hreqStoreB]; dsimp only [Bind.bind, ITree.bind]
    rw [stepUntilYield.eq_def]; rfl
  refine hsu2C.symm ▸ .next _ "" "" ?_
  -- Step 2D: `endAccess 2`, push `calleeFr1` onto `[callerFr1]` -> `mCall1`
  let m2D := mkPostMachine m2C
    (.inr (.vis (.inr (.inl (.endAccess 2)))
      (fun () => expandNonAtomic (.ret (.ok ⟨[callerFr1, calleeFr1], .Enabled, []⟩)))),
     ⟨⟨mmCall1, [(2, accStoreB)], 3⟩, m2C.intptrcast⟩, m2C.toSchedulerPool)
  refine finSafeStepsIO_step_endAccess m2D thAt rfl rfl rfl rfl rfl ?_
  rw [expandNonAtomic.eq_def, stepUntilYield.eq_def]
  dsimp only [ITree.bind]
  exact FinSafeStepsIO.next _ "" ""
    (hCont addrRet addrArg0 addrArg1 halRet halArg0 halArg1)

/-- Core end-to-end `AeneasMachineCallWp` → `FinSafeStepsIO` bridge for any `PureLocalScalarFn`
with a specific return value `rvGoal` (`Qmr := fun rv => rv = rvGoal`). -/
private theorem finSafeStepsIO_of_aeneasCallWp_parsed_rv
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg pf.fn a b).checkWf X86_64 = .ok ())
    (hcc : pf.fn.calling_convention = .Rust)
    (hret : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    {rvGoal : Value BasicProv}
    (hCall : AeneasMachineCallWp pf.fn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun rv => rv = rvGoal) False) :
    FinSafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        info = .MachineStop ∧ err = "" ∧
        ∃ r : Nat, rvGoal = .Int (Int.ofNat r) ∧ out = s!"{Int.ofNat r}\n")
      "" ""
      (Machine.new (BasicMem X86_64) (mkU64BinHarnessProg pf.fn a b) () .Stdout .Stderr).run := by
  let m0_low := mkHarnessAtCallMachine pf.fn a b 8 24 40 56
  let retPtr2 : ThinPointer BasicProv := ⟨40, some (⟨2⟩, ())⟩
  let resPtr2 : ThinPointer BasicProv := ⟨56, some (⟨3⟩, ())⟩
  let callerFr2 := mkCallerFr2Locs a b retPtr2 resPtr2 harnessBb0 1
  have hCallLow := hCall.2.2 m0_low [] callerFr2 [] harnessBb1 resPtr2 3 (Size.mk 8) (Align.mk 3)
    rfl rfl rfl rfl rfl (by decide)
    (fun _ => ⟨by simp [m0_low, mkHarnessAtCallMachine], rfl, rfl, rfl⟩)
    hasFreeAddr_lowInit
  obtain ⟨arg0, arg1, retIdx, idx0, idx1, sRet, s0, s1, bsA, bsB,
    hargsEq, hty0, hty1, hne01, hneR0, hneR1, hfindR, hfind0, hfind1,
    hencA, hbsALen, hencB, hbsBLen, hReachLow⟩ :=
    extract_two_u64_args_of_createFrame_wp hpure hcc hret ha hb rfl hCallLow
  refine finSafeStepsIO_machine_new_harness hwf fun addr0 addr1 addr2 => ?_
  refine finSafeStepsIO_harness_bb0_storageLive addr0 addr1 addr2 fun addr3_1 hal3_1 => ?_
  refine finSafeStepsIO_harness_bb0_call ha hb hcc hret hargsEq hty0 hty1
    hne01 hneR0 hneR1 hencA hbsALen hencB hbsBLen addr0 addr1 addr2 addr3_1 hal3_1
    fun addrRet addrArg0 addrArg1 halRet halArg0 halArg1 => ?_
  have hinvInit := memFrameInv_callee_init (addr0 := addr0) (addr1 := addr1) (addr2 := addr2)
    hpure hret hty0 hty1 hne01 hneR0 hneR1
    hfindR hfind0 hfind1 hal3_1 halRet halArg0 halArg1 hbsALen hbsBLen
  have hresInit : ResAddrInv addr3_1 56
      ⟨[ ⟨[], addr0, Align.ONE, .Function, true, ()⟩,
         ⟨[], addr1, Align.ONE, .Function, true, ()⟩,
         ⟨[], addr2, Align.ONE, .Stack, true, ()⟩,
         ⟨List.replicate 8 .Uninit, addr3_1, Align.mk 3, .Stack, true, ()⟩,
         ⟨List.replicate 8 .Uninit, addrRet, Align.mk 3, .Stack, true, ()⟩,
         ⟨bsA, addrArg0, Align.mk 3, .Stack, true, ()⟩,
         ⟨bsB, addrArg1, Align.mk 3, .Stack, true, ()⟩ ]⟩
      ⟨lowInitAllocs ++
        [ ⟨List.replicate 8 .Uninit, slotAddr 64 retIdx, Align.mk 3, .Stack, true, ()⟩,
          ⟨bsA, slotAddr 64 idx0, Align.mk 3, .Stack, true, ()⟩,
          ⟨bsB, slotAddr 64 idx1, Align.mk 3, .Stack, true, ()⟩ ]⟩ :=
    ⟨by simp, by simp [lowInitAllocs], rfl, rfl⟩
  refine finSafeStepsIO_of_aeneasReach_sim hpure hret
    (retPtr1 := ⟨addr2, some (⟨2⟩, ())⟩) (retPtr2 := retPtr2)
    (addr3_1 := addr3_1) (addr3_2 := 56) ?_
    (AeneasMachineReach.mono
      (fun _ ⟨h1, h2, h3, _, _, _, h4⟩ => ⟨h1, h2, h3, h4⟩) (fun _ h => h) hReachLow)
  exact ⟨rfl, rfl, rfl, Or.inl ⟨_, _, 3, 0, _, _, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hinvInit, hresInit⟩⟩⟩⟩

/-! ## 3. Public Bidirectional Whole-Program `SafeStepsIO` & `SafeProgram` Bridges -/

/-- Forward whole-program `FinSafeStepsIO` bridge for a `ParsedFn` (`PureLocalScalarFn pf`):
`AeneasMachineCallWp` implies finite, `.predict`-free whole-program `FinSafeStepsIO` starting
from `Machine.new (BasicMem X86_64) (mkU64BinHarnessProg pf.fn a b) () .Stdout .Stderr`,
terminating with `.MachineStop`, `stdout = s!"{Int.ofNat expected}\n"`, and `stderr = ""`. -/
theorem finSafeStepsIO_of_aeneasCallWp_parsed_u64_bin
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    {a b expected : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg pf.fn a b).checkWf X86_64 = .ok ())
    (hcc : pf.fn.calling_convention = .Rust)
    (hret : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    (hCall : AeneasMachineCallWp pf.fn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun rv => rv = .Int (Int.ofNat expected)) False) :
    FinSafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        info = .MachineStop ∧ out = s!"{Int.ofNat expected}\n" ∧ err = "")
      "" ""
      (Machine.new (BasicMem X86_64) (mkU64BinHarnessProg pf.fn a b) () .Stdout .Stderr).run := by
  refine FinSafeStepsIO.mono ?_
    (finSafeStepsIO_of_aeneasCallWp_parsed_rv hpure ha hb hwf hcc hret hCall)
  rintro info out err ⟨hinfo, herr, r, hrvEq, hout⟩
  have hrEq : expected = r := Int.ofNat.inj (Value.Int.inj hrvEq)
  subst hrEq
  exact ⟨hinfo, hout, herr⟩

/-- Forward whole-program `FinSafeStepsIO` bridge directly on `targetFn : Function`. -/
theorem finSafeStepsIO_of_aeneasCallWp_u64_bin
    {targetFn : Function}
    (hpure : ∃ pf : ParsedFn, pf.fn = targetFn ∧ PureLocalScalarFn pf)
    {a b expected : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok ())
    (hcc : targetFn.calling_convention = .Rust)
    (hret : targetFn.locals.get targetFn.ret = some (.Int u64IntTy))
    (hCall : AeneasMachineCallWp targetFn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun rv => rv = .Int (Int.ofNat expected)) False) :
    FinSafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        info = .MachineStop ∧ out = s!"{Int.ofNat expected}\n" ∧ err = "")
      "" ""
      (Machine.new (BasicMem X86_64)
        (mkU64BinHarnessProg targetFn a b) () .Stdout .Stderr).run := by
  rcases hpure with ⟨pf, rfl, hp⟩
  exact finSafeStepsIO_of_aeneasCallWp_parsed_u64_bin hp ha hb hwf hcc hret hCall

/-- Direction A (`ParsedFn` variant): function-level `AeneasMachineCallWp` implies whole-program
AeneasBelt coinductive `Specr.SafeStepsIO` (matching `Proofs/LLBC/Adequacy.lean:1443`). -/
theorem safeStepsIO_of_aeneasCallWp_parsed_u64_bin
    {pf : ParsedFn} (hpure : PureLocalScalarFn pf)
    {a b expected : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg pf.fn a b).checkWf X86_64 = .ok ())
    (hcc : pf.fn.calling_convention = .Rust)
    (hret : pf.fn.locals.get pf.fn.ret = some (.Int u64IntTy))
    (hCall : AeneasMachineCallWp pf.fn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun rv => rv = .Int (Int.ofNat expected)) False) :
    SafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        (info = .MachineStop ∨ info = .MemoryLeak) ∧
        out = s!"{Int.ofNat expected}\n" ∧ err = "")
      "" ""
      (Machine.new (BasicMem X86_64) (mkU64BinHarnessProg pf.fn a b) () .Stdout .Stderr).run :=
  ((finSafeStepsIO_of_aeneasCallWp_parsed_u64_bin hpure ha hb hwf hcc hret hCall).mono
    (fun _ _ _ ⟨hi, ho, he⟩ => ⟨Or.inl hi, ho, he⟩)).toSafeStepsIO

/-- Direction A: function-level `AeneasMachineCallWp` on `targetFn` implies unmodified
whole-program AeneasBelt coinductive `Specr.SafeStepsIO` on
`Machine.new (BasicMem X86_64) (mkU64BinHarnessProg targetFn a b) () .Stdout .Stderr`
(the exact theorem type of `minirust-lean/Proofs/LLBC/Adequacy.lean:1443`). -/
theorem safeStepsIO_of_aeneasCallWp_u64_bin
    {targetFn : Function}
    (hpure : ∃ pf : ParsedFn, pf.fn = targetFn ∧ PureLocalScalarFn pf)
    {a b expected : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok ())
    (hcc : targetFn.calling_convention = .Rust)
    (hret : targetFn.locals.get targetFn.ret = some (.Int u64IntTy))
    (hCall : AeneasMachineCallWp targetFn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun rv => rv = .Int (Int.ofNat expected)) False) :
    SafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        (info = .MachineStop ∨ info = .MemoryLeak) ∧
        out = s!"{Int.ofNat expected}\n" ∧ err = "")
      "" ""
      (Machine.new (BasicMem X86_64)
        (mkU64BinHarnessProg targetFn a b) () .Stdout .Stderr).run := by
  rcases hpure with ⟨pf, rfl, hp⟩
  exact safeStepsIO_of_aeneasCallWp_parsed_u64_bin hp ha hb hwf hcc hret hCall

/-- Corollary of `safeStepsIO_of_aeneasCallWp_u64_bin`: whole-program `Machine.SafeProgramModLeak`
(target of affine Iris adequacy in AeneasBelt). -/
theorem safeProgramModLeak_of_aeneasCallWp_u64_bin
    {targetFn : Function}
    (hpure : ∃ pf : ParsedFn, pf.fn = targetFn ∧ PureLocalScalarFn pf)
    {a b expected : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok ())
    (hcc : targetFn.calling_convention = .Rust)
    (hret : targetFn.locals.get targetFn.ret = some (.Int u64IntTy))
    (hCall : AeneasMachineCallWp targetFn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun rv => rv = .Int (Int.ofNat expected)) False) :
    Machine.SafeProgramModLeak (BasicMem X86_64) (mkU64BinHarnessProg targetFn a b) () := by
  have hFin := finSafeStepsIO_of_aeneasCallWp_u64_bin hpure ha hb hwf hcc hret hCall
  refine (hFin.mono ?_).toSafeSteps
  rintro _ _ _ ⟨rfl, _, _⟩
  trivial

/-- Strict leak-free whole-program `Machine.SafeProgram` corollary on `BasicMem X86_64`. -/
theorem safeProgram_of_aeneasCallWp_u64_bin
    {targetFn : Function}
    (hpure : ∃ pf : ParsedFn, pf.fn = targetFn ∧ PureLocalScalarFn pf)
    {a b expected : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok ())
    (hcc : targetFn.calling_convention = .Rust)
    (hret : targetFn.locals.get targetFn.ret = some (.Int u64IntTy))
    (hCall : AeneasMachineCallWp targetFn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun rv => rv = .Int (Int.ofNat expected)) False) :
    Machine.SafeProgram (BasicMem X86_64) (mkU64BinHarnessProg targetFn a b) () := by
  have hFin := finSafeStepsIO_of_aeneasCallWp_u64_bin hpure ha hb hwf hcc hret hCall
  refine (hFin.mono ?_).toSafeSteps
  rintro _ _ _ ⟨rfl, _, _⟩
  trivial

/-- Direction B (`AeneasMachineCallWp` Converse Extraction):
Intersects an unmodified whole-program AeneasBelt coinductive `SafeStepsIO` theorem (specifying
`stdout = s!"{Int.ofNat expected}\n"`) with call termination (`∃ rv, AeneasMachineCallWp ...`)
to deduce `rv = .Int (Int.ofNat expected)` via `finSafeStepsIO_intersect_safeStepsIO` and
`nat_print_line_inj`. -/
theorem aeneasCallWp_of_safeStepsIO_u64_bin
    {targetFn : Function}
    (hpure : ∃ pf : ParsedFn, pf.fn = targetFn ∧ PureLocalScalarFn pf)
    {a b expected : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok ())
    (hcc : targetFn.calling_convention = .Rust)
    (hret : targetFn.locals.get targetFn.ret = some (.Int u64IntTy))
    {TermOk : TerminationInfo → String → String → Prop}
    (hSafeIO : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem X86_64)
        (mkU64BinHarnessProg targetFn a b) () .Stdout .Stderr).run)
    (hTermOk : ∀ info out err, TermOk info out err →
      (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = s!"{Int.ofNat expected}\n")
    (hTerm : ∃ rv, AeneasMachineCallWp targetFn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun v => v = rv) False) :
    AeneasMachineCallWp targetFn
      [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
      (.Int u64IntTy) (fun v => v = .Int (Int.ofNat expected)) False := by
  rcases hpure with ⟨pf, rfl, hp⟩
  rcases hTerm with ⟨rv, hCallRv⟩
  have hFin := finSafeStepsIO_of_aeneasCallWp_parsed_rv hp ha hb hwf hcc hret hCallRv
  obtain ⟨e, out', err', ⟨_, _, r, hrvEq, hout1⟩, htok2⟩ :=
    finSafeStepsIO_intersect_safeStepsIO hFin hSafeIO
  have hout2 := (hTermOk e out' err' htok2).2
  have hrEq : r = expected := nat_print_line_inj (hout1.symm.trans hout2)
  subst hrEq hrvEq
  exact hCallRv

/-- Direction B (`RegFuncWp` Converse Extraction):
Combines an unmodified whole-program AeneasBelt coinductive `SafeStepsIO` theorem with
`RegFuncWp` termination (`hRegTerm`, e.g. from `regFuncWp_of_runRegSteps`) and the
`RegFuncWp → AeneasMachineCallWp` lifting (`hRegToCall`) to prove exact `RegFuncWp` functional
correctness for `expected`, feeding directly into `LeanQbe.T` compiler correctness. -/
theorem regFuncWp_of_safeStepsIO_u64_bin
    {targetFn : Function}
    (hpure : ∃ pf : ParsedFn, pf.fn = targetFn ∧ PureLocalScalarFn pf)
    {a b expected : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hwf : (mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok ())
    (hcc : targetFn.calling_convention = .Rust)
    (hret : targetFn.locals.get targetFn.ret = some (.Int u64IntTy))
    {TermOk : TerminationInfo → String → String → Prop}
    (hSafeIO : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem X86_64)
        (mkU64BinHarnessProg targetFn a b) () .Stdout .Stderr).run)
    (hTermOk : ∀ info out err, TermOk info out err →
      (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = s!"{Int.ofNat expected}\n")
    (hRegTerm : ∃ rv, RegFuncWp (FnSpecEnv.empty X86_64) targetFn
      [.Int (Int.ofNat a), .Int (Int.ofNat b)] BasicMemory.new
      (fun v _ => v = rv) (fun _ => False))
    (hRegToCall : ∀ rv,
      RegFuncWp (FnSpecEnv.empty X86_64) targetFn
        [.Int (Int.ofNat a), .Int (Int.ofNat b)] BasicMemory.new
        (fun v _ => v = rv) (fun _ => False) →
      AeneasMachineCallWp targetFn
        [(.Int (Int.ofNat a), .Int u64IntTy), (.Int (Int.ofNat b), .Int u64IntTy)]
        (.Int u64IntTy) (fun v => v = rv) False) :
    RegFuncWp (FnSpecEnv.empty X86_64) targetFn
      [.Int (Int.ofNat a), .Int (Int.ofNat b)] BasicMemory.new
      (fun v _ => v = .Int (Int.ofNat expected)) (fun _ => False) := by
  rcases hpure with ⟨pf, rfl, hp⟩
  rcases hRegTerm with ⟨rv, hRegRv⟩
  have hFin :=
    finSafeStepsIO_of_aeneasCallWp_parsed_rv hp ha hb hwf hcc hret (hRegToCall rv hRegRv)
  obtain ⟨e, out', err', ⟨_, _, r, hrvEq, hout1⟩, htok2⟩ :=
    finSafeStepsIO_intersect_safeStepsIO hFin hSafeIO
  have hout2 := (hTermOk e out' err' htok2).2
  have hrEq : r = expected := nat_print_line_inj (hout1.symm.trans hout2)
  subst hrEq hrvEq
  exact hRegRv

end

end LeanQbe.T.Frontend.MiniRustSpec
