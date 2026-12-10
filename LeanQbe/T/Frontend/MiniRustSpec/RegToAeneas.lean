/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.RegToAeneasStmt

/-!
# `RegFuncWp → AeneasMachineCallWp` Equivalence (`MiniRustSpec.RegToAeneas`)

Proves that promoted-local `RegFuncWp` on `PureLocalScalarFn` implies the verbatim
AeneasBelt `MiniRust.Machine.createFrame` + `MiniRust.Machine.step` total-correctness
call specification `AeneasMachineCallWp` (`<= std3`, total correctness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Tup Sym)

public section

/-! ## 1. Frame Teardown, Return Store & Terminator Simulation -/

private theorem specMap_get_eq_some_of_mem_entries {V : Type}
    {m : SpecMap LocalName V} (hs : LocalKeysSorted m)
    {nm : LocalName} {v : V} (hmem : (nm, v) ∈ m.entries) :
    m.get nm = some v := by
  unfold LocalKeysSorted at hs
  unfold SpecMap.get
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      (nm, v) ∈ xs →
      xs.find? (fun (ek, _) => compare ek nm == .eq) = some (nm, v) := by
    intro xs
    induction xs with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
        intro hpw hm
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        rcases List.mem_cons.mp hm with heq | htl
        · cases heq
          have hself : (compare nm nm == .eq) = true :=
            beq_iff_eq.mpr ((localName_compare_eq_iff nm nm).mpr rfl)
          simp [List.find?, hself]
        · have hlt : lnNat ek < lnNat nm :=
            hpw.1 nm (List.mem_map.mpr ⟨(nm, v), htl, rfl⟩)
          have hne : (compare ek nm == .eq) = false :=
            Bool.eq_false_iff.mpr fun hb => by
              have he := (localName_compare_eq_iff ek nm).mp (beq_iff_eq.mp hb)
              subst he; exact Nat.lt_irrefl _ hlt
          simp only [List.find?, hne]
          exact ih hpw.2 htl
  rw [go m.entries hs hmem]

private theorem teardownLocals_loop_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {Post : StackFrame (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop} :
    ∀ (locs : List LocalName)
      (rLocs : SpecMap LocalName (Option (Value BasicProv)))
      (fr : StackFrame (BasicMem X86_64))
      (sh : SharedMem (BasicMem X86_64)),
      (∀ nm ∈ locs, ∃ ty, fn.locals.get nm = some ty) →
      LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory →
      PrefixPreserved N0 mm0 sh.mem.memory →
      fr.func = fn →
      (∀ fr' sh',
        sh'.mem.active_accesses = sh.mem.active_accesses →
        sh'.intptrcast = sh.intptrcast →
        PrefixPreserved N0 mm0 sh'.mem.memory →
        Post fr' sh') →
      LangDirectWp Post Amr
        (ForIn.forIn (m := LangStepM (BasicMem X86_64)) locs fr
          (fun loc curFr => do
            let nextFr ← curFr.storageDeadLang loc
            pure (ForInStep.yield nextFr))).run
        sh
  | [], _, fr, sh, _, _, hpre, _, hPost => hPost fr sh rfl rfl hpre
  | nm :: rest, rLocs, fr, sh, hdecl, hsim, hpre, hfunc, hPost => by
      obtain ⟨ty, hty⟩ := hdecl nm (List.mem_cons_self ..)
      simp only [ForIn.forIn, List.forIn'_cons]
      apply LangDirectWp.bind
      apply LangDirectWp.bind
      refine storageDeadLang_wp hsim hpre hfunc hty fun sh1 ha1 hi1 hpre1 hsim1 => ?_
      exact teardownLocals_loop_wp rest (rLocs.remove nm).2 _ sh1
        (fun nm' hmem => hdecl nm' (List.mem_cons_of_mem _ hmem))
        hsim1 hpre1 hfunc
        (fun fr' sh' ha' hi' hpre' =>
          hPost fr' sh' (ha'.trans ha1) (hi'.trans hi1) hpre')

private theorem teardownLocalsLang_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fr : StackFrame (BasicMem X86_64)}
    {sh : SharedMem (BasicMem X86_64)}
    {Post : Unit → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (hsim : LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : fr.func = fn)
    (hPost : ∀ sh',
      sh'.mem.active_accesses = sh.mem.active_accesses →
      sh'.intptrcast = sh.intptrcast →
      PrefixPreserved N0 mm0 sh'.mem.memory →
      Post () sh') :
    LangDirectWp Post Amr fr.teardownLocalsLang.run sh := by
  unfold StackFrame.teardownLocalsLang
  apply LangDirectWp.bind
  refine teardownLocals_loop_wp fr.locals.keys rLocs fr sh ?_ hsim hpre hfunc ?_
  · intro nm hmem
    unfold SpecMap.keys at hmem
    rcases List.mem_map.mp hmem with ⟨⟨nm', ptr⟩, hent, hfst⟩
    dsimp only at hfst; subst hfst
    have hfGet := specMap_get_eq_some_of_mem_entries hsim.fSorted hent
    cases hr : rLocs.get nm' with
    | none => rw [(hsim.dom_none nm').mp hr] at hfGet; cases hfGet
    | some optV =>
        obtain ⟨ty, _, _, _, _, hty, _⟩ := hsim.slots nm' optV hr
        exact ⟨ty, hty⟩
  · intro fr' sh' ha' hi' hpre'
    exact hPost sh' ha' hi' hpre'

private theorem basicMem_memStore_zst (mm : BasicMem X86_64)
    (ptr : ThinPointer BasicProv) (al : Align)
    (hal : al.isAligned ptr.addr = true) :
    (Memory.store mm ptr [] al).run = .ret (.ok mm) := by
  show (mm.store ptr [] al (fun () () _ => pure ())).run = .ret (.ok mm)
  unfold BasicMemory.store
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hlift0 :
      (liftM (m := PanicM) (n := ResultPanicM)
        ((Size.fromBytes (SpecList.len ([] : List (AbstractByte BasicProv)))).unwrapM
          "BasicMemory.store: negative bytes length") :
        ITree PanicSig (Except TerminationInfo Size)) =
      .ret (.ok ⟨0⟩) := rfl
  have hchk :
      (mm.checkPtr ptr ⟨0⟩ : ITree PanicSig (Except TerminationInfo _)) =
      .ret (.ok none) := rfl
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  rw [hlift0]
  dsimp only [ITree.bind, ExceptT.bindCont]
  rw [hchk]
  rfl

private theorem typedStoreLang_callerRet_wp
    {Post : Unit → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (env : GlobalEnv (BasicMem X86_64))
    {mm0 : BasicMem X86_64}
    {sh : SharedMem (BasicMem X86_64)}
    (hpre : PrefixPreserved mm0.allocations.length mm0 sh.mem.memory)
    {callerRetPtr : ThinPointer BasicProv}
    {retId : Nat} {retTy : Ty} {retSz : Size} {retAl : Align}
    (hrt : ScalarRoundTrip retTy)
    (hlay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hal : retAl.isAligned callerRetPtr.addr = true)
    (hRetSlot : 0 < retSz.raw →
      ∃ (hk0 : retId < mm0.allocations.length),
        callerRetPtr = ⟨(mm0.allocations[retId]'hk0).addr, some (⟨Int.ofNat retId⟩, ())⟩ ∧
        (mm0.allocations[retId]'hk0).live = true ∧
        (mm0.allocations[retId]'hk0).data.length = retSz.raw)
    {rv : Value BasicProv}
    (hrv : ScalarValOk retTy rv)
    (hPost : ∀ bs sh1,
      sh1.mem.active_accesses = sh.mem.active_accesses →
      Ty.encode X86_64 (Prov := BasicProv) retTy rv = .ret bs →
      (∀ i (hi0 : i < mm0.allocations.length),
        i ≠ retId →
        ∃ (hi1 : i < sh1.mem.memory.allocations.length),
          sh1.mem.memory.allocations[i]'hi1 = mm0.allocations[i]'hi0) →
      (0 < retSz.raw →
        ∃ (hk' : retId < sh1.mem.memory.allocations.length),
          (sh1.mem.memory.allocations[retId]'hk').live = true ∧
          (sh1.mem.memory.allocations[retId]'hk').data = bs) →
      Post () sh1) :
    LangDirectWp Post Amr
      (env.typedStoreLang callerRetPtr rv retTy retAl .None).run sh := by
  rcases hpre with ⟨_, hN1, hpreEq⟩
  by_cases hpos : 0 < retSz.raw
  · obtain ⟨hk0, hptrEq, hlive0, hlen0⟩ := hRetSlot hpos
    have hk : retId < sh.mem.memory.allocations.length := Nat.lt_of_lt_of_le hk0 hN1
    have haEq : sh.mem.memory.allocations[retId]'hk = mm0.allocations[retId]'hk0 :=
      hpreEq retId hk0
    have hptr : callerRetPtr =
        ⟨(sh.mem.memory.allocations[retId]'hk).addr, some (⟨Int.ofNat retId⟩, ())⟩ := by
      rw [haEq]; exact hptrEq
    have hlive : (sh.mem.memory.allocations[retId]'hk).live = true := by
      rw [haEq]; exact hlive0
    have hlen : (sh.mem.memory.allocations[retId]'hk).data.length = retSz.raw := by
      rw [haEq]; exact hlen0
    have halSlot : retAl.isAligned (sh.mem.memory.allocations[retId]'hk).addr = true := by
      rw [hptr] at hal; exact hal
    rw [hptr]
    refine typedStoreLang_wp_of_slot env hk hrt hlay hlive hlen halSlot hrv
      fun bs nextId henc _ _ => ?_
    refine hPost bs _ rfl henc (fun i hi0 hne => ?_) (fun _ => ?_)
    · have hiSh : i < sh.mem.memory.allocations.length := Nat.lt_of_lt_of_le hi0 hN1
      have hi1 : i < (sh.mem.memory.allocations.set retId
          { (sh.mem.memory.allocations[retId]'hk) with data := bs }).length := by
        rw [List.length_set]; exact hiSh
      refine ⟨hi1, ?_⟩
      rw [List.getElem_set_ne hne.symm hi1]
      exact hpreEq i hi0
    · have hk' : retId < (sh.mem.memory.allocations.set retId
          { (sh.mem.memory.allocations[retId]'hk) with data := bs }).length := by
        rw [List.length_set]; exact hk
      refine ⟨hk', ?_, ?_⟩
      · rw [List.getElem_set_self hk']; exact hlive
      · rw [List.getElem_set_self hk']
  · have hsz0 : retSz.raw = 0 := Nat.eq_zero_of_not_pos hpos
    obtain ⟨_, hisOk, _⟩ := checkValue_of_scalarValOk env hrt hrv
    rcases hrt.2 with ⟨sz', al', hlay', _, _, _, _, _, hencFn, _, _⟩
    rw [hlay] at hlay'; injection hlay' with hls; cases hls
    obtain ⟨bs, henc, hbsLen, _⟩ := hencFn rv hrv
    have hbsNil : bs = [] := List.eq_nil_of_length_eq_zero (hbsLen.trans hsz0)
    subst hbsNil
    unfold GlobalEnv.typedStoreLang
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
    simp only [hisOk, henc, bind_liftPanic_ret, ExceptT.bindCont, assertM,
      Pure.pure, ITree.pure, triggerMem]
    refine ⟨sh.mem.memory, basicMem_memStore_zst sh.mem.memory callerRetPtr retAl hal,
      (fun h => nomatch h), ?_⟩
    exact hPost [] _ rfl henc
      (fun i hi0 _ => ⟨Nat.lt_of_lt_of_le hi0 hN1, hpreEq i hi0⟩)
      (fun h => False.elim (hpos h))

private theorem opt_ty_beq_some_unit {o : Option Ty}
    (h : (o == some MiniRust.unitTy) = true) :
    o = some MiniRust.unitTy := by
  cases o with
  | none => cases h
  | some ty =>
      have hty : (ty == MiniRust.unitTy) = true := h
      exact congrArg some (ty_beq_unit_right hty)

private theorem langDirectWp_liftPanic_ret {α : Type}
    {Post : α → SharedMem (BasicMem X86_64) → Prop} {Amr : Prop}
    {p : PanicM α} {a : α} (hp : p = .ret a)
    {sh : SharedMem (BasicMem X86_64)} (h : Post a sh) :
    LangDirectWp Post Amr
      (liftM (m := PanicM) (n := LangStepM (BasicMem X86_64)) p).run sh := by
  rw [hp]; exact h

private theorem evalTerm_return_run_eq
    (pre : List (StackFrame (BasicMem X86_64)))
    (calleeFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {nextBb : BbName} {callerRetPtr retLocalPtr : ThinPointer BasicProv}
    {retTy : Ty} {retSz : Size} {retAl : Align}
    (hidxRetTy : calleeFr.func.locals.indexAtM calleeFr.func.ret = .ret retTy)
    (hlayM : retTy.layout X86_64 = .ret (.Sized retSz retAl))
    (hidxRetPtr : calleeFr.locals.indexAtM calleeFr.func.ret = .ret retLocalPtr)
    (hpopEq : calleeFr.stack_pop_action = .BackToCaller (some nextBb) none callerRetPtr)
    (hassPre : assertM (!pre.isEmpty) "evalTerminator Return: empty caller stack" = .ret ()) :
    (Thread.evalTerminatorLang
      { stack := pre ++ [calleeFr], state := .Enabled, unwind_payloads := up }
      env .Return).run =
    (do
      let ret_val ← env.typedLoadLang retLocalPtr retTy retAl .None
      calleeFr.teardownLocalsLang
      env.typedStoreLang callerRetPtr ret_val retTy retAl .None
      liftM (({ stack := pre, state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem X86_64)).jumpToBlock nextBb)).run := by
  have hpop : SpecList.pop (pre ++ [calleeFr]) = (some calleeFr, pre) := by
    unfold SpecList.pop
    rw [list_getLast?_snoc, list_dropLast_snoc]
  have hmcs :
      Thread.mutateCurStack (m := LangStepM (BasicMem X86_64))
        { stack := pre ++ [calleeFr], state := .Enabled, unwind_payloads := up }
        (fun stack => do
          let (popped, rest) := SpecList.pop stack
          let fr ← liftM (popped.unwrapM "evalTerminator Return: empty stack")
          pure (fr, rest)) =
      ExceptT.mk (.ret (.ok (calleeFr, { stack := pre, state := .Enabled,
                                         unwind_payloads := up }))) := by
    apply ExceptT.ext
    unfold Thread.mutateCurStack
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
    rw [hpop]
    rfl
  unfold Thread.evalTerminatorLang
  rw [hmcs]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T, ITree.bind,
    ExceptT.bindCont]
  simp only [hidxRetTy, bind_liftPanic_ret, ExceptT.bindCont, hlayM,
    LayoutStrategy.expectAlign, Pure.pure, ITree.pure, hidxRetPtr, hpopEq]
  congr 1; funext r1
  cases r1 with
  | error _ => rfl
  | ok rv =>
      dsimp only [ExceptT.bindCont]
      congr 1; funext r2
      cases r2 with
      | error _ => rfl
      | ok _ =>
          dsimp only [ExceptT.bindCont]
          rw [hassPre, bind_liftPanic_ret]
          rfl

private def CallRetStop
    (m0 : Machine (BasicMem X86_64))
    (callers : List (StackFrame (BasicMem X86_64)))
    (callerFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (nextBb : BbName)
    (retId : Nat) (retTy : Ty) (retSz : Size)
    (Qmr : Value BasicProv → Prop)
    (mRet : Machine (BasicMem X86_64)) : Prop :=
  mRet.threads = [{ stack := callers ++ [callerFr.jumpToBlock nextBb],
                    state := .Enabled, unwind_payloads := up }] ∧
  mRet.pending = [none] ∧
  mRet.mem.active_accesses = [] ∧
  mRet.toGlobalEnv = m0.toGlobalEnv ∧
  mRet.locks = m0.locks ∧
  (∀ i (hi0 : i < m0.mem.memory.allocations.length),
    i ≠ retId →
    ∃ (hi1 : i < mRet.mem.memory.allocations.length),
      mRet.mem.memory.allocations[i]'hi1 = m0.mem.memory.allocations[i]'hi0) ∧
  ∃ rv bs,
    Qmr rv ∧
    retTy.encode X86_64 rv = .ret bs ∧
    (0 < retSz.raw →
      ∃ (hk' : retId < mRet.mem.memory.allocations.length),
        (mRet.mem.memory.allocations[retId]'hk').live = true ∧
        (mRet.mem.memory.allocations[retId]'hk').data = bs)

private theorem evalTerm_return_wp
    {pf : ParsedFn} {m0 : Machine (BasicMem X86_64)}
    {callers : List (StackFrame (BasicMem X86_64))}
    {callerFr calleeFr : StackFrame (BasicMem X86_64)}
    {up : List (ThinPointer BasicProv)}
    {nextBb : BbName}
    {callerRetPtr : ThinPointer BasicProv}
    {retId : Nat} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Stop : Machine (BasicMem X86_64) → Prop} {Amr : Prop}
    {stR : RegFrameState} {m : Machine (BasicMem X86_64)}
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hretLay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hretAlign : retAl.isAligned callerRetPtr.addr = true)
    (hRetSlot : 0 < retSz.raw →
      ∃ (hk0 : retId < m0.mem.memory.allocations.length),
        callerRetPtr = ⟨(m0.mem.memory.allocations[retId]'hk0).addr,
                        some (⟨Int.ofNat retId⟩, ())⟩ ∧
        (m0.mem.memory.allocations[retId]'hk0).live = true ∧
        (m0.mem.memory.allocations[retId]'hk0).data.length = retSz.raw)
    (hsim : ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr stR m calleeFr)
    {rv : Value BasicProv}
    (hr : stR.locals.get pf.fn.ret = some (some rv))
    (hStop : ∀ (mRet : Machine (BasicMem X86_64)) (bs : List (AbstractByte BasicProv)),
      mRet.threads = [{ stack := callers ++ [callerFr.jumpToBlock nextBb],
                        state := .Enabled, unwind_payloads := up }] →
      mRet.pending = [none] →
      mRet.mem.active_accesses = [] →
      mRet.toGlobalEnv = m0.toGlobalEnv →
      mRet.locks = m0.locks →
      (∀ i (hi0 : i < m0.mem.memory.allocations.length),
        i ≠ retId →
        ∃ (hi1 : i < mRet.mem.memory.allocations.length),
          mRet.mem.memory.allocations[i]'hi1 = m0.mem.memory.allocations[i]'hi0) →
      retTy.encode X86_64 rv = .ret bs →
      (0 < retSz.raw →
        ∃ (hk' : retId < mRet.mem.memory.allocations.length),
          (mRet.mem.memory.allocations[retId]'hk').live = true ∧
          (mRet.mem.memory.allocations[retId]'hk').data = bs) →
      Stop mRet) :
    LangDirectWp
      (fun th1 sh1 =>
        AeneasMachineReach Stop (fun _ => Amr)
          { m with mem := sh1.mem, intptrcast := sh1.intptrcast,
                   threads := [th1], pending := [none], active_thread := 0 })
      Amr
      (Thread.evalTerminatorLang
        { stack := (callers ++ [callerFr]) ++ [calleeFr], state := .Enabled,
          unwind_payloads := up }
        m.toGlobalEnv .Return).run
      ⟨m.mem, m.intptrcast⟩ := by
  let pre := callers ++ [callerFr]
  obtain ⟨ty', sz, al, k, hk, hty', hlay', _, hfGet,
          hlive, _, _, halSlot, hlen, hdec, hok⟩ :=
    hsim.locals_ok.slots pf.fn.ret (some rv) hr
  have htyEq : ty' = retTy := Option.some.inj (hty'.symm.trans hretTy)
  rw [htyEq] at hlay' hdec hok
  have hlsEq : LayoutStrategy.Sized sz al = LayoutStrategy.Sized retSz retAl :=
    Option.some.inj (hlay'.symm.trans hretLay)
  injection hlsEq with hszEq halEq
  rw [hszEq] at hlen
  rw [halEq] at halSlot
  have hrt := hsim.locals_ok.hScalar pf.fn.ret retTy hretTy
  obtain ⟨hlayM, _⟩ := layout_of_scalarRoundTrip hrt hretLay
  have hrvOk : ScalarValOk retTy rv := hok rv rfl
  have hidxRetTy : calleeFr.func.locals.indexAtM calleeFr.func.ret = .ret retTy := by
    unfold SpecMap.indexAtM; rw [hsim.func_eq, hretTy]; rfl
  have hidxRetPtr : calleeFr.locals.indexAtM calleeFr.func.ret =
      .ret ⟨(m.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ := by
    unfold SpecMap.indexAtM; rw [hsim.func_eq, hfGet]; rfl
  have hassPre : assertM (!pre.isEmpty) "evalTerminator Return: empty caller stack" = .ret () := by
    unfold pre assertM; cases callers <;> rfl
  rw [evalTerm_return_run_eq pre calleeFr up m.toGlobalEnv
    hidxRetTy hlayM hidxRetPtr hsim.pop_eq hassPre]
  apply LangDirectWp.bind
  refine typedLoadLang_wp_of_slot m.toGlobalEnv (sh := ⟨m.mem, m.intptrcast⟩)
    hk hrt hretLay hlive hlen halSlot hdec hrvOk fun nextId1 => ?_
  apply LangDirectWp.bind
  refine teardownLocalsLang_wp
    (sh := { mem := { m.mem with next_access_id := nextId1 },
             intptrcast := m.intptrcast })
    hsim.locals_ok hsim.prefix_ok hsim.func_eq
    fun sh_td ha_td _ hpre_td => ?_
  apply LangDirectWp.bind
  refine typedStoreLang_callerRet_wp m.toGlobalEnv (sh := sh_td) hpre_td hrt hretLay
    hretAlign hRetSlot hrvOk fun bs sh_fin ha_fin henc hPresFin hSlotFin => ?_
  apply langDirectWp_liftPanic_ret (jumpToBlock_snoc callers callerFr .Enabled up nextBb)
  apply AeneasMachineReach.here
  exact hStop _ bs rfl rfl (ha_fin.trans (ha_td.trans hsim.active_empty))
    hsim.env_eq hsim.locks_eq hPresFin henc hSlotFin

private theorem evalTerm_assume_wp
    {pf : ParsedFn} {m0 : Machine (BasicMem X86_64)}
    {callers : List (StackFrame (BasicMem X86_64))}
    {callerFr calleeFr : StackFrame (BasicMem X86_64)}
    {up : List (ThinPointer BasicProv)}
    {nextBb : BbName}
    {callerRetPtr : ThinPointer BasicProv}
    {Stop : Machine (BasicMem X86_64) → Prop} {Amr : Prop}
    {stR : RegFrameState} {m : Machine (BasicMem X86_64)}
    {condExpr : ValueExpr} {retLoc : LocalName} {nb : BbName}
    (hsim : ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr stR m calleeFr)
    (hTermWf : CoreTermWf pf.fn (.Intrinsic .Assume [condExpr] (.Local retLoc) (some nb)) = true)
    (hStepBody :
      match regStepTerm pf.fn stR (.Intrinsic .Assume [condExpr] (.Local retLoc) (some nb)) with
      | .next stR' =>
          ∀ m' calleeFr',
            ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr stR' m' calleeFr' →
            AeneasMachineReach Stop (fun _ => Amr) m'
      | .call callee cargs _ _ _ mem =>
          ∃ P E, FnSpecEnv.empty X86_64 callee cargs mem P E ∧
            (∀ rv mem', P rv mem' → True) ∧ (∀ mem', E mem' → Amr)
      | .returned _ _ => False
      | .abort _ => Amr
      | .ub => False) :
    LangDirectWp
      (fun th1 sh1 =>
        AeneasMachineReach Stop (fun _ => Amr)
          { m with mem := sh1.mem, intptrcast := sh1.intptrcast,
                   threads := [th1], pending := [none], active_thread := 0 })
      Amr
      (Thread.evalTerminatorLang
        { stack := (callers ++ [callerFr]) ++ [calleeFr], state := .Enabled,
          unwind_payloads := up }
        m.toGlobalEnv (.Intrinsic .Assume [condExpr] (.Local retLoc) (some nb))).run
      ⟨m.mem, m.intptrcast⟩ := by
  let pre := callers ++ [callerFr]
  let th : Thread (BasicMem X86_64) :=
    { stack := pre ++ [calleeFr], state := .Enabled, unwind_payloads := up }
  dsimp only [CoreTermWf] at hTermWf
  simp only [Bool.and_eq_true] at hTermWf
  rcases hTermWf with ⟨⟨hretUnitB, hnbSome⟩, hcondInfB⟩
  have hty : pf.fn.locals.get retLoc = some MiniRust.unitTy := opt_ty_beq_some_unit hretUnitB
  have hinfer : inferCoreExprTy pf.fn 32 condExpr = some .Bool := by
    cases hi : inferCoreExprTy pf.fn 32 condExpr <;> rw [hi] at hcondInfB
    · cases hcondInfB
    · rename_i cty
      have hcb : (cty == .Bool) = true := hcondInfB
      exact congrArg some (ty_beq_right_of_scalarRoundTrip scalarRoundTrip_bool hcb)
  unfold regStepTerm SpecMap.containsKey at hStepBody
  simp only [hretUnitB, hnbSome, Bool.true_and, Bool.and_true] at hStepBody
  cases hr : stR.locals.get retLoc with
  | none => simp only [hr] at hStepBody; exact False.elim hStepBody
  | some oldOptV =>
    simp only [hr, Option.isSome_some, ↓reduceIte] at hStepBody
    cases heval : regEvalVal pf.fn stR.locals condExpr <;> rw [heval] at hStepBody
    · exact False.elim hStepBody
    · rename_i tv
      obtain ⟨htvTy, hvalFn⟩ :=
        evalValueLang_wp pre calleeFr .Enabled up m.toGlobalEnv
          hsim.func_eq 32 condExpr .Bool tv hinfer heval
      rcases tv with ⟨cval, cty⟩
      dsimp only at htvTy; subst htvTy
      cases cval with
      | Bool cb =>
          cases cb with
          | false => exact False.elim hStepBody
          | true =>
              dsimp only at hStepBody
              obtain ⟨ty', sz, al, k, hk, hty', hlay, hkN, hfGet,
                      hlive, _, _, _, hlen, _, _⟩ :=
                hsim.locals_ok.slots retLoc oldOptV hr
              rw [hty] at hty'; cases hty'
              obtain ⟨_, hwpVal⟩ :=
                hvalFn (sh := ⟨m.mem, m.intptrcast⟩) hsim.locals_ok
              unfold Thread.evalTerminatorLang
              apply LangDirectWp.bind
              rw [evalPlaceLang_local_eq pre calleeFr .Enabled up
                m.toGlobalEnv (hsim.func_eq.symm ▸ hty) hfGet]
              show LangDirectWp _ _ ((do
                let (evalArgs, self2) ←
                  SpecList.mapStateM [condExpr] th fun arg th0 =>
                    th0.evalValueLang m.toGlobalEnv arg
                let (value, self3) ←
                  self2.evalIntrinsicLang m.toGlobalEnv .Assume evalArgs MiniRust.unitTy
                m.toGlobalEnv.placeStoreLang
                  { ptr := ThinPointer.widen _ none, aligned := true } value MiniRust.unitTy
                liftM (self3.jumpToBlock nb) :
                LangStepM (BasicMem X86_64) _)).run ⟨m.mem, m.intptrcast⟩
              dsimp only [SpecList.mapStateM]
              apply LangDirectWp.bind
              apply LangDirectWp.bind
              refine hwpVal fun sh1 hm1 ha1 _ => ?_
              have hAssm : (th.evalIntrinsicLang m.toGlobalEnv .Assume
                  [(.Bool true, .Bool)] MiniRust.unitTy).run =
                  .ret (.ok (MiniRust.unitValue, th)) := by
                unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
                have hlenNe :
                    (SpecList.len [(Value.Bool (Prov := BasicProv) true, Ty.Bool)] != 1) =
                    false := rfl
                have hidx0 :
                    SpecList.indexAtM [(Value.Bool (Prov := BasicProv) true, Ty.Bool)] 0 =
                    .ret (Value.Bool true, Ty.Bool) := rfl
                have huNe : (MiniRust.unitTy != MiniRust.unitTy) = false := by
                  unfold bne
                  have huEq : (MiniRust.unitTy == MiniRust.unitTy) = true := by
                    show MiniRust.Ty.beq MiniRust.unitTy MiniRust.unitTy = true
                    unfold MiniRust.unitTy MiniRust.Ty.beq MiniRust.Ty.beqFields
                      MiniRust.Ty.beqOpt
                    rfl
                  rw [huEq]; rfl
                dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
                simp only [hlenNe, Bool.false_eq_true, ↓reduceIte, hidx0, bind_liftPanic_ret,
                  ExceptT.bindCont, huNe, Bool.not_true, Pure.pure, ExceptT.pure, ITree.pure]
                rfl
              show LangDirectWp _ _ ((do
                let (value, self3) ←
                  th.evalIntrinsicLang m.toGlobalEnv .Assume
                    [(.Bool true, .Bool)] MiniRust.unitTy
                m.toGlobalEnv.placeStoreLang
                  { ptr := ThinPointer.widen _ none, aligned := true } value MiniRust.unitTy
                liftM (self3.jumpToBlock nb) :
                LangStepM (BasicMem X86_64) _)).run sh1
              apply LangDirectWp.bind
              rw [hAssm]
              unfold GlobalEnv.placeStoreLang
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              apply LangDirectWp.bind
              have hk1 : k < sh1.mem.memory.allocations.length := hm1.symm ▸ hk
              have hlive1 : (sh1.mem.memory.allocations[k]'hk1).live = true := by
                simp only [hm1]; exact hlive
              have hlen1 : (sh1.mem.memory.allocations[k]'hk1).data.length = sz.raw := by
                simp only [hm1]; exact hlen
              have haddr1 : (sh1.mem.memory.allocations[k]'hk1).addr =
                  (m.mem.memory.allocations[k]'hk).addr := by
                simp only [hm1]
              rw [← haddr1]
              have huOk : ScalarValOk MiniRust.unitTy MiniRust.unitValue := rfl
              refine typedStoreLang_wp_of_slot m.toGlobalEnv (sh := sh1)
                hk1 scalarRoundTrip_unit hlay hlive1 hlen1
                (align_one_isAligned _) huOk
                fun bs nextId2 _ hbsLen hdecBs => ?_
              rw [jumpToBlock_snoc pre calleeFr .Enabled up nb]
              dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
              show LangDirectWp _ _ (ITree.ret (Except.ok _)) _
              have hsim1 : LocalSlotSim pf.fn m0.mem.memory.allocations.length
                  stR.locals calleeFr.locals sh1.mem.memory :=
                hm1.symm ▸ hsim.locals_ok
              have hpre1 :
                  PrefixPreserved m0.mem.memory.allocations.length m0.mem.memory sh1.mem.memory :=
                hm1.symm ▸ hsim.prefix_ok
              have hfGet1 : calleeFr.locals.get retLoc =
                  some ⟨(sh1.mem.memory.allocations[k]'hk1).addr, some (⟨Int.ofNat k⟩, ())⟩ := by
                rw [haddr1]; exact hfGet
              obtain ⟨hpre2, hsim2⟩ :=
                localSlotSim_update_bytes hsim1 hpre1 hk1 hr hty hlay hkN hfGet1 hbsLen hdecBs
                  (fun v' hv' => by cases hv'; exact huOk)
              refine hStepBody _ (calleeFr.jumpToBlock nb) ?_
              exact {
                threads_eq := rfl
                pending_eq := rfl
                active_empty := ha1.trans hsim.active_empty
                env_eq := hsim.env_eq
                locks_eq := hsim.locks_eq
                func_eq := hsim.func_eq
                pop_eq := hsim.pop_eq
                bb_eq := rfl
                stmt_eq := rfl
                stmt_le := fun _ _ => Nat.zero_le _
                prefix_ok := hpre2
                locals_ok := hsim2
              }
      | _ => exact False.elim hStepBody

private theorem evalTerminatorLang_wp
    {pf : ParsedFn} {m0 : Machine (BasicMem X86_64)}
    {callers : List (StackFrame (BasicMem X86_64))}
    {callerFr calleeFr : StackFrame (BasicMem X86_64)}
    {up : List (ThinPointer BasicProv)}
    {nextBb : BbName}
    {callerRetPtr : ThinPointer BasicProv}
    {retId : Nat} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {stR : RegFrameState} {m : Machine (BasicMem X86_64)}
    {term : Terminator}
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hretLay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hretAlign : retAl.isAligned callerRetPtr.addr = true)
    (hRetSlot : 0 < retSz.raw →
      ∃ (hk0 : retId < m0.mem.memory.allocations.length),
        callerRetPtr = ⟨(m0.mem.memory.allocations[retId]'hk0).addr,
                        some (⟨Int.ofNat retId⟩, ())⟩ ∧
        (m0.mem.memory.allocations[retId]'hk0).live = true ∧
        (m0.mem.memory.allocations[retId]'hk0).data.length = retSz.raw)
    (hsim : ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr stR m calleeFr)
    (hTermWf : CoreTermWf pf.fn term = true)
    (hStepBody :
      let Stop := CallRetStop m0 callers callerFr up nextBb retId retTy retSz Qmr
      match regStepTerm pf.fn stR term with
      | .next stR' =>
          ∀ m' calleeFr',
            ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr stR' m' calleeFr' →
            AeneasMachineReach Stop (fun _ => Amr) m'
      | .call callee cargs _ _ _ mem =>
          ∃ P E, FnSpecEnv.empty X86_64 callee cargs mem P E ∧
            (∀ rv mem', P rv mem' → True) ∧ (∀ mem', E mem' → Amr)
      | .returned v _ => Qmr v
      | .abort _ => Amr
      | .ub => False) :
    let Stop := CallRetStop m0 callers callerFr up nextBb retId retTy retSz Qmr
    LangDirectWp
      (fun th1 sh1 =>
        AeneasMachineReach Stop (fun _ => Amr)
          { m with mem := sh1.mem, intptrcast := sh1.intptrcast,
                   threads := [th1], pending := [none], active_thread := 0 })
      Amr
      (Thread.evalTerminatorLang
        { stack := (callers ++ [callerFr]) ++ [calleeFr], state := .Enabled,
          unwind_payloads := up }
        m.toGlobalEnv term).run
      ⟨m.mem, m.intptrcast⟩ := by
  intro Stop
  dsimp only at hStepBody
  let pre := callers ++ [callerFr]
  cases term with
  | Goto target =>
      dsimp only [regStepTerm] at hStepBody
      cases hgt : (pf.fn.blocks.get target).isSome <;> rw [hgt] at hStepBody
      · exact False.elim hStepBody
      · unfold Thread.evalTerminatorLang
        dsimp only
        rw [jumpToBlock_snoc pre calleeFr .Enabled up target]
        show LangDirectWp _ _ (ITree.ret (Except.ok _)) _
        refine hStepBody _ (calleeFr.jumpToBlock target) ?_
        exact {
          threads_eq := rfl
          pending_eq := rfl
          active_empty := hsim.active_empty
          env_eq := hsim.env_eq
          locks_eq := hsim.locks_eq
          func_eq := hsim.func_eq
          pop_eq := hsim.pop_eq
          bb_eq := rfl
          stmt_eq := rfl
          stmt_le := fun _ _ => Nat.zero_le _
          prefix_ok := hsim.prefix_ok
          locals_ok := hsim.locals_ok
        }
  | Switch val cases fallback =>
      dsimp only [CoreTermWf] at hTermWf
      dsimp only [regStepTerm] at hStepBody
      cases hinfer : inferCoreExprTy pf.fn 32 val <;> rw [hinfer] at hTermWf
      · cases hTermWf
      · rename_i valTy
        cases valTy with
        | Int it =>
            cases heval : regEvalVal pf.fn stR.locals val <;> rw [heval] at hStepBody
            · exact False.elim hStepBody
            · rename_i tv
              obtain ⟨htvTy, hvalFn⟩ :=
                evalValueLang_wp pre calleeFr .Enabled up m.toGlobalEnv hsim.func_eq
                  32 val (.Int it) tv hinfer heval
              rcases tv with ⟨v, vty⟩
              dsimp only at htvTy; subst htvTy
              cases v with
              | Int i =>
                  dsimp only at hStepBody
                  cases hgt : (pf.fn.blocks.get ((cases.get i).getD fallback)).isSome <;>
                    rw [hgt] at hStepBody
                  · exact False.elim hStepBody
                  · obtain ⟨_, hwpVal⟩ :=
                      hvalFn (sh := ⟨m.mem, m.intptrcast⟩) hsim.locals_ok
                    unfold Thread.evalTerminatorLang
                    apply LangDirectWp.bind
                    refine hwpVal fun sh1 hm1 ha1 _ => ?_
                    dsimp only
                    rw [jumpToBlock_snoc pre calleeFr .Enabled up ((cases.get i).getD fallback)]
                    show LangDirectWp _ _ (ITree.ret (Except.ok _)) sh1
                    refine hStepBody _ (calleeFr.jumpToBlock ((cases.get i).getD fallback)) ?_
                    exact {
                      threads_eq := rfl
                      pending_eq := rfl
                      active_empty := ha1.trans hsim.active_empty
                      env_eq := hsim.env_eq
                      locks_eq := hsim.locks_eq
                      func_eq := hsim.func_eq
                      pop_eq := hsim.pop_eq
                      bb_eq := rfl
                      stmt_eq := rfl
                      stmt_le := fun _ _ => Nat.zero_le _
                      prefix_ok := hm1.symm ▸ hsim.prefix_ok
                      locals_ok := hm1.symm ▸ hsim.locals_ok
                    }
              | _ => exact False.elim hStepBody
        | _ => exact nomatch hTermWf
  | Unreachable => exact False.elim hStepBody
  | Call _ _ _ _ _ _ => exact False.elim hStepBody
  | StartUnwind _ _ => exact False.elim hStepBody
  | StopUnwind _ => exact False.elim hStepBody
  | ResumeUnwind => exact False.elim hStepBody
  | Intrinsic op iargs retExpr nextOpt =>
      cases op with
      | Abort =>
          cases iargs with
          | nil =>
              cases retExpr with
              | Local retLoc =>
                  unfold regStepTerm SpecMap.containsKey at hStepBody
                  cases hty : pf.fn.locals.get retLoc <;> simp only [hty] at hStepBody
                  · exact False.elim hStepBody
                  · rename_i rty
                    cases hr : stR.locals.get retLoc <;> simp only [hr] at hStepBody
                    · exact False.elim hStepBody
                    · rename_i optV
                      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte] at hStepBody
                      obtain ⟨_, _, _, _, _, _, _, _, hfGet, _⟩ :=
                        hsim.locals_ok.slots retLoc optV hr
                      unfold Thread.evalTerminatorLang
                      apply LangDirectWp.bind
                      rw [evalPlaceLang_local_eq pre calleeFr .Enabled up m.toGlobalEnv
                        (hsim.func_eq.symm ▸ hty) hfGet]
                      dsimp only [SpecList.mapStateM, Pure.pure, Bind.bind, ExceptT.bind,
                        ExceptT.pure, ExceptT.mk, ExceptT.run, ITree.bind, ITree.pure,
                        ExceptT.bindCont, Thread.evalIntrinsicLang,
                        GlobalEnv.evalSharedIntrinsicLang, throwAbort, MonadExceptOf.throw]
                      exact hStepBody
              | _ => exact False.elim hStepBody
          | cons _ _ => exact False.elim hStepBody
      | Assume =>
          cases iargs with
          | nil => exact False.elim hStepBody
          | cons condExpr restArgs =>
              cases restArgs with
              | cons _ _ => exact False.elim hStepBody
              | nil =>
                  cases retExpr with
                  | Local retLoc =>
                      cases nextOpt with
                      | none => exact False.elim hStepBody
                      | some nb =>
                          refine evalTerm_assume_wp (Stop := Stop) hsim hTermWf ?_
                          cases hs : regStepTerm pf.fn stR
                              (.Intrinsic .Assume [condExpr] (.Local retLoc) (some nb)) <;>
                            rw [hs] at hStepBody
                          · exact hStepBody
                          · exact hStepBody
                          · dsimp only [regStepTerm] at hs
                            cases hc : (pf.fn.locals.get retLoc == some MiniRust.unitTy &&
                                stR.locals.containsKey retLoc &&
                                (pf.fn.blocks.get nb).isSome) <;>
                              rw [hc] at hs
                            · cases hs
                            · cases hev : regEvalVal pf.fn stR.locals condExpr <;> rw [hev] at hs
                              · cases hs
                              · rename_i tv
                                rcases tv with ⟨cv, ct⟩
                                cases cv with
                                | Bool cb =>
                                    cases cb <;> cases ct <;> cases hs
                                | _ => cases hs
                          · exact hStepBody
                          · exact hStepBody
                  | _ => exact False.elim hStepBody
      | _ => exact False.elim hStepBody
  | Return =>
      dsimp only [regStepTerm] at hStepBody
      rw [hretTy] at hStepBody
      cases hr : stR.locals.get pf.fn.ret <;> rw [hr] at hStepBody
      · exact False.elim hStepBody
      · rename_i optV
        cases optV with
        | none => exact False.elim hStepBody
        | some rv =>
            exact evalTerm_return_wp (Stop := Stop) hretTy hretLay hretAlign hRetSlot hsim hr
              (fun _ bs h1 h2 h3 h4 h5 h6 henc hsl =>
                ⟨h1, h2, h3, h4, h5, h6, rv, bs, hStepBody, henc, hsl⟩)

private theorem arbMachineSim_step
    {pf : ParsedFn} {m0 : Machine (BasicMem X86_64)}
    {callers : List (StackFrame (BasicMem X86_64))}
    {callerFr calleeFr : StackFrame (BasicMem X86_64)}
    {up : List (ThinPointer BasicProv)}
    {nextBb : BbName}
    {callerRetPtr : ThinPointer BasicProv}
    {retId : Nat} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {stR : RegFrameState} {m : Machine (BasicMem X86_64)}
    (hpure : PureLocalScalarFn pf)
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hretLay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hretAlign : retAl.isAligned callerRetPtr.addr = true)
    (hRetSlot : 0 < retSz.raw →
      ∃ (hk0 : retId < m0.mem.memory.allocations.length),
        callerRetPtr = ⟨(m0.mem.memory.allocations[retId]'hk0).addr,
                        some (⟨Int.ofNat retId⟩, ())⟩ ∧
        (m0.mem.memory.allocations[retId]'hk0).live = true ∧
        (m0.mem.memory.allocations[retId]'hk0).data.length = retSz.raw)
    (hsim : ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr stR m calleeFr)
    (hStepBody :
      let Stop := CallRetStop m0 callers callerFr up nextBb retId retTy retSz Qmr
      match regStep pf.fn stR with
      | .next stR' =>
          ∀ m' calleeFr',
            ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr stR' m' calleeFr' →
            AeneasMachineReach Stop (fun _ => Amr) m'
      | .call callee cargs _ _ _ mem =>
          ∃ P E, FnSpecEnv.empty X86_64 callee cargs mem P E ∧
            (∀ rv mem', P rv mem' → True) ∧ (∀ mem', E mem' → Amr)
      | .returned v _ => Qmr v
      | .abort _ => Amr
      | .ub => False) :
    AeneasMachineReach
      (CallRetStop m0 callers callerFr up nextBb retId retTy retSz Qmr)
      (fun _ => Amr)
      m := by
  dsimp only [regStep] at hStepBody
  cases hblk : pf.fn.blocks.get stR.bb <;> rw [hblk] at hStepBody
  · exact False.elim hStepBody
  · rename_i blk
    dsimp only at hStepBody
    obtain ⟨bbIdx, _, hbbGet⟩ := hpure.1.2.1 stR.bb blk hblk
    have hbbMem : (stR.bb, blk) ∈ pf.bbEntries := List.mem_of_getElem? hbbGet
    obtain ⟨hStmtsWf, hTermWf⟩ := hpure.1.2.2 (stR.bb, blk) hbbMem
    apply aeneasReach_of_langDirectWp hsim.threads_eq rfl hsim.pending_eq hsim.active_empty
    unfold Thread.stepLang
    have hcur := curFrame_snoc (callers ++ [callerFr]) calleeFr .Enabled up
    have hidxBlk : calleeFr.func.blocks.indexAtM calleeFr.next_block = .ret blk := by
      unfold SpecMap.indexAtM; rw [hsim.func_eq, hsim.bb_eq, hblk]; rfl
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
    simp only [hcur, hidxBlk, bind_liftPanic_ret, ExceptT.bindCont]
    cases hstmt : blk.statements[stR.stmtIdx]? <;> rw [hstmt] at hStepBody
    · have hge : blk.statements.length ≤ stR.stmtIdx := List.getElem?_eq_none_iff.mp hstmt
      have hle : stR.stmtIdx ≤ blk.statements.length := hsim.stmt_le blk hblk
      have heqIdx : stR.stmtIdx = blk.statements.length := Nat.le_antisymm hle hge
      have hcondT : (calleeFr.next_stmt == SpecList.len blk.statements) = true := by
        unfold SpecList.len
        rw [hsim.stmt_eq, heqIdx]
        exact beq_iff_eq.mpr rfl
      rw [hcondT]
      simp only [↓reduceIte]
      exact evalTerminatorLang_wp hretTy hretLay hretAlign hRetSlot hsim hTermWf hStepBody
    · rename_i s
      have hlt : stR.stmtIdx < blk.statements.length := (List.getElem?_eq_some_iff.mp hstmt).1
      have hsWf : CoreStmtWf pf.fn s = true := hStmtsWf s (List.mem_of_getElem? hstmt)
      have hcondF : (calleeFr.next_stmt == SpecList.len blk.statements) = false := by
        unfold SpecList.len
        rw [hsim.stmt_eq]
        exact Bool.eq_false_iff.mpr fun h => by
          have := Int.ofNat.inj (beq_iff_eq.mp h); omega
      have hidxS : SpecList.indexAtM blk.statements calleeFr.next_stmt = .ret s := by
        unfold SpecList.indexAtM assertM Option.unwrapM
        rw [hsim.stmt_eq]
        have hnn : decide (Int.ofNat stR.stmtIdx ≥ 0) = true :=
          decide_eq_true (Int.natCast_nonneg _)
        have hto : (Int.ofNat stR.stmtIdx).toNat = stR.stmtIdx := rfl
        simp only [hnn, ↓reduceIte, hto, hstmt]; rfl
      rw [hcondF]
      simp only [Bool.false_eq_true, ↓reduceIte, hidxS, bind_liftPanic_ret, ExceptT.bindCont]
      dsimp only at hStepBody
      cases hreg : regStepStmt pf.fn stR s <;> rw [hreg] at hStepBody
      · exact False.elim hStepBody
      · rename_i stR'
        obtain ⟨hbbEq, hidxEq, hwpStmt⟩ :=
          evalStatementLang_wp (sh := ⟨m.mem, m.intptrcast⟩)
            (callers ++ [callerFr]) calleeFr up m.toGlobalEnv
            hsim.locals_ok hsim.prefix_ok hsim.func_eq hsWf hreg
        refine hwpStmt fun calleeFr' sh2 ha2 _ hfunc' hpop' hbb' hstmt' hpre2 hsim2 => ?_
        refine hStepBody _ calleeFr' ?_
        exact {
          threads_eq := rfl
          pending_eq := rfl
          active_empty := ha2.trans hsim.active_empty
          env_eq := hsim.env_eq
          locks_eq := hsim.locks_eq
          func_eq := hfunc'
          pop_eq := hpop'.trans hsim.pop_eq
          bb_eq := hbb'.trans (hsim.bb_eq.trans hbbEq.symm)
          stmt_eq := by
            rw [hstmt', hsim.stmt_eq, hidxEq]
            simp [Int.ofNat_eq_natCast]
          stmt_le := fun blk' hblk' => by
            rw [hbbEq, hblk] at hblk'; cases hblk'
            rw [hidxEq]; omega
          prefix_ok := hpre2
          locals_ok := hsim2
        }

/-! ## 2. Frame Initialization (`Machine.createFrame`) & `aeneasCallWp_of_regFuncWp` -/

private theorem bind_liftPanic_nd {α β : Type} (a : α)
    (f : Except TerminationInfo α → SpecTree BasicProv (Except TerminationInfo β)) :
    ITree.bind
      (liftM (m := PanicM) (n := NdResultM BasicProv) (ITree.ret a) :
        SpecTree BasicProv (Except TerminationInfo α)) f =
    f (.ok a) := rfl

private theorem bind_liftResult_nd {α β : Type} (a : α)
    (f : Except TerminationInfo α → SpecTree BasicProv (Except TerminationInfo β)) :
    ITree.bind
      (liftM (m := ResultPanicM) (n := NdResultM BasicProv)
        (ExceptT.mk (ITree.ret (Except.ok a))) :
        SpecTree BasicProv (Except TerminationInfo α)) f =
    f (.ok a) := rfl

private theorem checkAbiCompatibility_self {ty : Ty} (hrt : ScalarRoundTrip ty) :
    checkAbiCompatibility ty ty = .ret true := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · rw [checkAbiCompatibility.eq_def]; rfl
  · rw [checkAbiCompatibility.eq_def]; rfl
  · rw [checkAbiCompatibility.eq_def]; rfl
  · unfold MiniRust.unitTy
    rw [checkAbiCompatibility.eq_def]
    dsimp only [Bind.bind, Pure.pure, ITree.bind, ITree.pure, assertM]
    rw [checkFieldsAbi.eq_def]; rfl

private theorem storageLive_nd_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fr : StackFrame (BasicMem X86_64)}
    {cm : ConcurrentMemory (BasicMem X86_64)}
    {Q : StackFrame (BasicMem X86_64) × ConcurrentMemory (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (hsim : LocalSlotSim fn N0 rLocs fr.locals cm.memory)
    (hpre : PrefixPreserved N0 mm0 cm.memory)
    (hact : cm.active_accesses = [])
    (hfunc : fr.func = fn)
    {nm : LocalName} {ty : Ty}
    (hty : fn.locals.get nm = some ty)
    (hPost : ∀ fLocs' cm',
      cm'.active_accesses = [] →
      PrefixPreserved N0 mm0 cm'.memory →
      LocalSlotSim fn N0 (rLocs.insertOnly nm (initLocalVal ty)) fLocs' cm'.memory →
      Q ({ fr with locals := fLocs' }, cm')) :
    NdResultMWp Q Amr (fr.storageLive cm nm) := by
  have hrt := hsim.hScalar nm ty hty
  rcases hrt.2 with ⟨sz, al, hlay, hlayM, _, _, hvs, _⟩
  have hidx : fr.func.locals.indexAtM nm = .ret ty := by
    unfold SpecMap.indexAtM; rw [hfunc, hty]; rfl
  have hdead :
      ∃ cm1,
        fr.storageDead cm nm =
          ExceptT.mk (.ret (.ok ({ fr with locals := (fr.locals.remove nm).2 }, cm1))) ∧
        cm1.active_accesses = [] ∧
        PrefixPreserved N0 mm0 cm1.memory ∧
        LocalSlotSim fn N0 (rLocs.remove nm).2 (fr.locals.remove nm).2 cm1.memory := by
    cases hr : rLocs.get nm with
    | none =>
        obtain ⟨hfRm, hsim1⟩ := localSlotSim_remove_none hsim hr
        refine ⟨cm, ?_, hact, hpre, hsim1⟩
        apply ExceptT.ext
        unfold StackFrame.storageDead
        have hrmEq : fr.locals.remove nm = (none, (fr.locals.remove nm).2) :=
          Prod.ext hfRm rfl
        dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
        rw [hrmEq]
        have hbP : ∀ {α β : Type} (a : α)
            (g : Except TerminationInfo α → ITree PanicSig (Except TerminationInfo β)),
            ITree.bind
              (liftM (m := PanicM) (n := ResultPanicM) (ITree.ret a) :
                ITree PanicSig (Except TerminationInfo α)) g = g (.ok a) := fun _ _ => rfl
        simp only [hidx, hlayM, hbP, ExceptT.bindCont,
          LayoutStrategy.expectSize, LayoutStrategy.expectAlign, Pure.pure, ExceptT.pure,
          ITree.pure]
        rfl
    | some optV =>
        obtain ⟨ty', sz', al', ptr, mm1, hty', hlayM', hfRm, hde, hpre1, hsim1⟩ :=
          localSlotSim_remove_some hsim hpre hr
        rw [hty] at hty'; cases hty'
        rw [hlayM] at hlayM'; injection hlayM' with hls; injection hls with hszE halE
        subst hszE halE
        have hcde : cm.deallocate ptr .Stack sz al =
            ExceptT.mk (.ret (.ok { cm with memory := mm1 })) := by
          apply ExceptT.ext
          unfold ConcurrentMemory.deallocate
          change ITree.bind (Memory.deallocate cm.memory ptr .Stack sz al).run _ = _
          rw [hde]
          dsimp only [ITree.bind, ExceptT.bindCont]
          cases ptr.provenance <;> (simp [hact, Pure.pure, ExceptT.pure, ExceptT.mk]; rfl)
        refine ⟨{ cm with memory := mm1 }, ?_, hact, hpre1, hsim1⟩
        apply ExceptT.ext
        unfold StackFrame.storageDead
        have hrmEq : fr.locals.remove nm = (some ptr, (fr.locals.remove nm).2) :=
          Prod.ext hfRm rfl
        dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
        rw [hrmEq]
        have hbP : ∀ {α β : Type} (a : α)
            (g : Except TerminationInfo α → ITree PanicSig (Except TerminationInfo β)),
            ITree.bind
              (liftM (m := PanicM) (n := ResultPanicM) (ITree.ret a) :
                ITree PanicSig (Except TerminationInfo α)) g = g (.ok a) := fun _ _ => rfl
        simp only [hidx, hlayM, hbP, ExceptT.bindCont,
          LayoutStrategy.expectSize, LayoutStrategy.expectAlign, hcde,
          Pure.pure, ExceptT.pure, ITree.pure]
        rfl
  obtain ⟨cm1, hdeadEq, hact1, hpre1, hsim1⟩ := hdead
  unfold NdResultMWp StackFrame.storageLive
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
  rw [hdeadEq, bind_liftResult_nd]
  dsimp only [ExceptT.bindCont]
  simp only [hidx, hlayM, bind_liftPanic_nd, ExceptT.bindCont,
    LayoutStrategy.expectSize, LayoutStrategy.expectAlign]
  unfold ConcurrentMemory.allocate
  change SpecTreeWp _
    (ITree.bind (ITree.bind (cm1.memory.allocate .Stack sz al () ()).run _) _)
  unfold BasicMemory.allocate
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  rw [hvs]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [ITree.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure, ITree.pure,
    MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    Functor.map, Function.comp]
  intro x
  have hal := alloc_pick_isAligned x.property
  obtain ⟨hpre2, hsim2⟩ := localSlotSim_alloc_fresh hsim1 hpre1 hty hlay hal
  have hsim2' := localSlotSim_congr_rLocs hsim2
    (localKeysSorted_insertOnly hsim.rSorted nm (initLocalVal ty))
    (fun nm' => by
      by_cases hne : nm' = nm
      · subst hne; simp [specMap_get_insertOnly_eq]
      · rw [specMap_get_insertOnly_ne _ hne, specMap_get_insertOnly_ne _ hne,
            specMap_get_remove_ne hsim.rSorted hne])
  exact hPost _ _ hact1 hpre2 hsim2'

private theorem typedStore_unwrap_nd_eq
    (env : GlobalEnv (BasicMem X86_64))
    {cm : ConcurrentMemory (BasicMem X86_64)}
    (hact : cm.active_accesses = [])
    {ty : Ty} {sz : Size} {al : Align} {k : Nat}
    (hk : k < cm.memory.allocations.length)
    (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hlive : (cm.memory.allocations[k]'hk).live = true)
    (hlen : (cm.memory.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (cm.memory.allocations[k]'hk).addr = true)
    {v : Value BasicProv}
    (hv : ScalarValOk ty v) :
    ∃ bs,
      bs.length = sz.raw ∧
      (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret (some v) ∧
      ResultPanicM.unwrapM
        (env.typedStore cm ⟨(cm.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
          v ty al .None) =
      .ret { cm with memory :=
        ⟨cm.memory.allocations.set k { (cm.memory.allocations[k]'hk) with data := bs }⟩ } := by
  obtain ⟨_, hisOk, _⟩ := checkValue_of_scalarValOk env hrt hv
  rcases hrt.2 with ⟨sz', al', hlay', _, _, _, _, _, hencFn, _, _⟩
  rw [hlay] at hlay'; injection hlay' with hls; cases hls
  obtain ⟨bs, henc, hbsLen, hdec⟩ := hencFn v hv
  refine ⟨bs, hbsLen, hdec, ?_⟩
  have hst := basicMem_memStore_at_slot hk hbsLen hlive hlen hal
  have hatom : (cm.atomicStore
      ⟨(cm.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ bs al).run =
      .ret (.ok { cm with memory :=
        ⟨cm.memory.allocations.set k { (cm.memory.allocations[k]'hk) with data := bs }⟩ }) := by
    unfold ConcurrentMemory.atomicStore
    have hfrom :
        (liftM (m := PanicM) (n := ResultPanicM)
          ((Size.fromBytes (SpecList.len bs)).unwrapM
            "ConcurrentMemory.atomicStore: negative bytes length") :
          ITree PanicSig (Except TerminationInfo Size)) =
        .ret (.ok ⟨bs.length⟩) := by
      have hfs : Size.fromBytes (SpecList.len bs) = some ⟨bs.length⟩ := by
        unfold Size.fromBytes SpecList.len
        have hnot : ¬ (Int.ofNat bs.length < 0) := by simp only [Int.ofNat_eq_natCast]; omega
        simp only [hnot, ↓reduceIte]; rfl
      show (liftM (m := PanicM) (n := ResultPanicM) ((Size.fromBytes (SpecList.len bs)).unwrapM _) :
        ITree PanicSig _) = _
      rw [hfs]; rfl
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
    rw [hfrom]
    dsimp only [ITree.bind, ExceptT.bindCont]
    change ITree.bind (Memory.store cm.memory _ bs al).run _ = _
    rw [hst]
    dsimp only [ITree.bind, ExceptT.bindCont]
    cases (Size.mk bs.length).isZero
    · simp [hact, Pure.pure, ExceptT.pure, ExceptT.mk]; rfl
    · rfl
  have hts : (env.typedStore cm
      ⟨(cm.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ v ty al .None).run =
      .ret (.ok { cm with memory :=
        ⟨cm.memory.allocations.set k { (cm.memory.allocations[k]'hk) with data := bs }⟩ }) := by
    unfold GlobalEnv.typedStore ConcurrentMemory.store
    have hbP : ∀ {α β : Type} (a : α)
        (g : Except TerminationInfo α → ITree PanicSig (Except TerminationInfo β)),
        ITree.bind
          (liftM (m := PanicM) (n := ResultPanicM) (ITree.ret a) :
            ITree PanicSig (Except TerminationInfo α)) g = g (.ok a) := fun _ _ => rfl
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
    simp only [hisOk, henc, hbP, ExceptT.bindCont, assertM]
    exact hatom
  unfold ResultPanicM.unwrapM ResultM.unwrapM
  rw [hts]; rfl

private theorem parseFn_args_props {sym : Sym} {fn : Function} {pf : ParsedFn}
    {args : List (Value BasicProv)} {argTys : List Ty}
    {qArgs : Tup QVal (flatTysList pf.argSTys)}
    (hparse : parseFn sym fn = some pf)
    (hpure : PureLocalScalarFn pf)
    (hArgTys : pf.fn.args.mapM (fun nm => pf.fn.locals.get nm) = some argTys)
    (hArgsRel : ValsRel pf.argSTys args qArgs) :
    ArgTriplesOk pf.fn pf.fn.args args argTys := by
  unfold parseFn at hparse
  cases hle : (fn.locals.entries.mapM fun (nm, ty) => do
      let s ← STy.ofTy ty; some (nm, s)) <;> rw [hle] at hparse
  · simp at hparse
  · rename_i locEntries
    dsimp only [Bind.bind, Option.bind] at hparse
    cases hai : (fn.args.mapM fun nm => findLocalIdx locEntries nm) <;> rw [hai] at hparse
    · simp at hparse
    · rename_i argIdxs
      dsimp only [Bind.bind, Option.bind] at hparse
      cases hretI : findLocalIdx locEntries fn.ret <;> rw [hretI] at hparse
      · simp at hparse
      · rename_i retPair
        rcases retPair with ⟨retIdx, retSTy⟩
        dsimp only [Bind.bind, Option.bind] at hparse
        cases hstI : findBbIdx fn.blocks.entries fn.start <;> rw [hstI] at hparse
        · simp at hparse
        · simp only [Option.some.injEq] at hparse
          subst hparse
          dsimp only [ParsedFn.argSTys] at hArgTys hArgsRel ⊢
          have go : ∀ (nms : List LocalName) (idxs : List (Nat × STy))
              (tys : List Ty) (vs : List (Value BasicProv))
              (qvs : Tup QVal (flatTysList (idxs.map Prod.snd))),
              nms.mapM (findLocalIdx locEntries) = some idxs →
              nms.mapM (fun nm => fn.locals.get nm) = some tys →
              ValsRel (idxs.map Prod.snd) vs qvs →
              ArgTriplesOk fn nms vs tys := by
            intro nms
            induction nms with
            | nil =>
                intro idxs tys vs qvs hi ht hvr
                simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at hi ht
                subst hi ht
                cases vs with
                | nil => exact ArgTriplesOk.nil
                | cons _ _ => exact False.elim hvr
            | cons nm rest ih =>
                intro idxs tys vs qvs hi ht hvr
                rw [List.mapM_cons] at hi ht
                cases h1 : findLocalIdx locEntries nm <;> rw [h1] at hi
                · simp [Bind.bind, Option.bind] at hi
                · rename_i pair1
                  rcases pair1 with ⟨idx1, s1⟩
                  cases h1r : rest.mapM (findLocalIdx locEntries) <;> rw [h1r] at hi
                  · simp [Bind.bind, Option.bind] at hi
                  · rename_i restIdxs
                    simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hi
                    subst hi
                    cases h2 : fn.locals.get nm <;> rw [h2] at ht
                    · simp [Bind.bind, Option.bind] at ht
                    · rename_i ty1
                      cases h2r : rest.mapM (fun nm' => fn.locals.get nm') <;> rw [h2r] at ht
                      · simp [Bind.bind, Option.bind] at ht
                      · rename_i restTys
                        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at ht
                        subst ht
                        cases vs with
                        | nil => exact False.elim hvr
                        | cons v1 restVs =>
                            dsimp only [List.map, ValsRel] at hvr
                            obtain ⟨idx', s', hfind', hof'⟩ := hpure.1.1 nm ty1 h2
                            dsimp only at hfind'
                            rw [h1] at hfind'
                            injection hfind' with hpEq
                            injection hpEq with _ hsEq
                            subst hsEq
                            have hrt1 : ScalarRoundTrip ty1 := hpure.2.2.2.2.2 nm ty1 h2
                            have hvOk1 : ScalarValOk ty1 v1 :=
                              scalarValOk_of_valRel hrt1 hof' hvr.1
                            exact ArgTriplesOk.cons h2 hrt1 hvOk1
                              (ih restIdxs restTys restVs _ h1r h2r hvr.2)
          exact go fn.args argIdxs argTys args qArgs hai hArgTys hArgsRel

private theorem argTriples_lengths {fn : Function}
    {nms : List LocalName} {vs : List (Value BasicProv)} {tys : List Ty}
    (h : ArgTriplesOk fn nms vs tys) :
    vs.length = nms.length ∧ tys.length = nms.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ ih => simp [ih.1, ih.2]

private theorem foldl_insertOnly_some_sorted {V : Type}
    (pairs : List (LocalName × V)) :
    ∀ {m : SpecMap LocalName (Option V)}, LocalKeysSorted m →
      LocalKeysSorted (pairs.foldl (fun acc (nm, v) => acc.insertOnly nm (some v)) m) := by
  induction pairs with
  | nil => intro _ hs; exact hs
  | cons hd tl ih =>
      intro m hs
      exact ih (localKeysSorted_insertOnly hs hd.1 (some hd.2))

private theorem foldl_insertOnly_some_agree_of_outside {V : Type} :
    ∀ (nms : List LocalName) (vs : List V)
      (mA mB : SpecMap LocalName (Option V)),
      vs.length = nms.length →
      (∀ k, k ∉ nms → mA.get k = mB.get k) →
      ∀ k,
        ((nms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) mA).get k =
        ((nms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) mB).get k
  | [], [], mA, mB, _, hout, k => hout k (by simp)
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | nm :: restNms, v :: restVs, mA, mB, hlen, hout, k => by
      dsimp only [List.zip_cons_cons, List.foldl_cons]
      refine foldl_insertOnly_some_agree_of_outside restNms restVs
        (mA.insertOnly nm (some v)) (mB.insertOnly nm (some v))
        (Nat.succ.inj hlen) (fun k' hk' => ?_) k
      by_cases hkn : k' = nm
      · subst hkn; simp [specMap_get_insertOnly_eq]
      · rw [specMap_get_insertOnly_ne _ hkn, specMap_get_insertOnly_ne _ hkn]
        exact hout k' (fun hm => by rcases List.mem_cons.mp hm with rfl | htl
                                    · exact hkn rfl
                                    · exact hk' htl)

private theorem createFrame_loop1_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {Amr : Prop}
    (f : LocalName →
      StackFrame (BasicMem X86_64) × ConcurrentMemory (BasicMem X86_64) →
      NdResultM BasicProv
        (ForInStep (StackFrame (BasicMem X86_64) × ConcurrentMemory (BasicMem X86_64))))
    (hf : ∀ nm r,
      f nm r = do
        let (fr', cm') ← r.fst.storageLive r.snd nm
        pure (ForInStep.yield (fr', cm'))) :
    ∀ (nms : List LocalName)
      (rLocs : SpecMap LocalName (Option (Value BasicProv)))
      (fr : StackFrame (BasicMem X86_64))
      (cm : ConcurrentMemory (BasicMem X86_64))
      {Q : StackFrame (BasicMem X86_64) × ConcurrentMemory (BasicMem X86_64) → Prop},
      (∀ nm ∈ nms, ∃ ty, fn.locals.get nm = some ty) →
      LocalSlotSim fn N0 rLocs fr.locals cm.memory →
      PrefixPreserved N0 mm0 cm.memory →
      cm.active_accesses = [] →
      fr.func = fn →
      (∀ rLocs' fLocs' cm',
        cm'.active_accesses = [] →
        PrefixPreserved N0 mm0 cm'.memory →
        LocalSlotSim fn N0 rLocs' fLocs' cm'.memory →
        (∀ nm ∈ nms, (rLocs'.get nm).isSome = true) →
        (∀ nm, (rLocs.get nm).isSome = true → (rLocs'.get nm).isSome = true) →
        (∀ nm, nm ∉ nms → rLocs'.get nm = rLocs.get nm) →
        Q ({ fr with locals := fLocs' }, cm')) →
      NdResultMWp Q Amr
        (ForIn.forIn (m := NdResultM BasicProv) nms (fr, cm) f)
  | [], rLocs, fr, cm, _, _, hsim, hpre, hact, _, hPost =>
      hPost rLocs fr.locals cm hact hpre hsim
        (fun _ h => nomatch h) (fun _ h => h) (fun _ _ => rfl)
  | nm :: rest, rLocs, fr, cm, _, hdecl, hsim, hpre, hact, hfunc, hPost => by
      obtain ⟨ty, hty⟩ := hdecl nm (List.mem_cons_self ..)
      simp only [ForIn.forIn, List.forIn'_cons]
      rw [hf nm (fr, cm)]
      apply NdResultMWp.bind
      apply NdResultMWp.bind
      refine storageLive_nd_wp hsim hpre hact hfunc hty fun fLocs1 cm1 hact1 hpre1 hsim1 => ?_
      change NdResultMWp _ Amr
        (ForIn.forIn (m := NdResultM BasicProv) rest ({ fr with locals := fLocs1 }, cm1) f)
      refine createFrame_loop1_wp f hf rest (rLocs.insertOnly nm (initLocalVal ty))
        { fr with locals := fLocs1 } cm1
        (fun nm' hm => hdecl nm' (List.mem_cons_of_mem _ hm))
        hsim1 hpre1 hact1 hfunc
        fun rLocs2 fLocs2 cm2 hact2 hpre2 hsim2 hmemRest hpres1 houtRest => ?_
      have hpresIns : ∀ k, (rLocs.get k).isSome = true →
          ((rLocs.insertOnly nm (initLocalVal ty)).get k).isSome = true := by
        intro k hk
        by_cases hkn : k = nm
        · subst hkn; simp [specMap_get_insertOnly_eq]
        · rw [specMap_get_insertOnly_ne _ hkn]; exact hk
      refine hPost rLocs2 fLocs2 cm2 hact2 hpre2 hsim2 ?_
        (fun k hk => hpres1 k (hpresIns k hk)) ?_
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | htl
        · exact hpres1 k (by simp [specMap_get_insertOnly_eq])
        · exact hmemRest k htl
      · intro k hk
        have hkn : k ≠ nm := fun h => hk (h ▸ List.mem_cons_self ..)
        have hkr : k ∉ rest := fun h => hk (List.mem_cons_of_mem _ h)
        rw [houtRest k hkr, specMap_get_insertOnly_ne _ hkn]

private theorem createFrame_loop2_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {Amr : Prop}
    (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64))
    (f : LocalName × (Value BasicProv × Ty) →
      ConcurrentMemory (BasicMem X86_64) →
      NdResultM BasicProv (ForInStep (ConcurrentMemory (BasicMem X86_64))))
    (hf : ∀ nm v ty cm,
      f (nm, (v, ty)) cm = do
        let callee_arg_ty ← liftM (fn.locals.indexAtM nm)
        let argCompat ← liftM (checkAbiCompatibility ty callee_arg_ty)
        if !argCompat then
          throwUb "call ABI violation: argument types are not compatible"
        let caller_lay ← liftM (ty.layout X86_64)
        let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
        let local_ptr ← liftM (fr.locals.indexAtM nm)
        let mem' ← liftM (ResultPanicM.unwrapM (env.typedStore cm local_ptr v ty align .None))
        pure (ForInStep.yield mem')) :
    ∀ {nms : List LocalName} {vs : List (Value BasicProv)} {tys : List Ty},
      ArgTriplesOk fn nms vs tys →
      ∀ (rLocs : SpecMap LocalName (Option (Value BasicProv)))
        (cm : ConcurrentMemory (BasicMem X86_64))
        {Q : ConcurrentMemory (BasicMem X86_64) → Prop},
        (∀ nm ∈ nms, (rLocs.get nm).isSome = true) →
        LocalSlotSim fn N0 rLocs fr.locals cm.memory →
        PrefixPreserved N0 mm0 cm.memory →
        cm.active_accesses = [] →
        (∀ cm',
          cm'.active_accesses = [] →
          PrefixPreserved N0 mm0 cm'.memory →
          LocalSlotSim fn N0
            ((nms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) rLocs)
            fr.locals cm'.memory →
          Q cm') →
        NdResultMWp Q Amr
          (ForIn.forIn (m := NdResultM BasicProv) (nms.zip (vs.zip tys)) cm f) := by
  intro nms vs tys htriples
  induction htriples with
  | nil =>
      intro rLocs cm _ _ hsim hpre hact hPost
      exact hPost cm hact hpre hsim
  | @cons nm v ty restNms restVs restTys hty hrt hvOk _ ih =>
      intro rLocs cm _ hliveNms hsim hpre hact hPost
      have hrIsSome := hliveNms nm (List.mem_cons_self ..)
      cases hr : rLocs.get nm with
      | none => rw [hr] at hrIsSome; cases hrIsSome
      | some oldOptV =>
          obtain ⟨ty', sz, al, k, hk, hty', hlay, hkN, hfGet,
                  hlive, _, _, halAl, hlen, _, _⟩ := hsim.slots nm oldOptV hr
          rw [hty] at hty'; cases hty'
          obtain ⟨hlayM, _⟩ := layout_of_scalarRoundTrip hrt hlay
          obtain ⟨bs, hbsLen, hdecBs, hunwStore⟩ :=
            typedStore_unwrap_nd_eq env hact hk hrt hlay hlive hlen halAl hvOk
          have hidxArg : fn.locals.indexAtM nm = .ret ty := by
            unfold SpecMap.indexAtM; rw [hty]; rfl
          have habi : checkAbiCompatibility ty ty = .ret true :=
            checkAbiCompatibility_self hrt
          have hidxPtr : fr.locals.indexAtM nm =
              .ret ⟨(cm.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ := by
            unfold SpecMap.indexAtM; rw [hfGet]; rfl
          dsimp only [List.zip_cons_cons, List.foldl_cons]
          simp only [ForIn.forIn, List.forIn'_cons]
          rw [hf nm v ty cm]
          have hbody :
              (do
                let callee_arg_ty ← liftM (fn.locals.indexAtM nm)
                let argCompat ← liftM (checkAbiCompatibility ty callee_arg_ty)
                if !argCompat then
                  throwUb "call ABI violation: argument types are not compatible"
                let caller_lay ← liftM (ty.layout X86_64)
                let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
                let local_ptr ← liftM (fr.locals.indexAtM nm)
                let mem' ←
                  liftM (ResultPanicM.unwrapM (env.typedStore cm local_ptr v ty align .None))
                pure (ForInStep.yield mem') :
                NdResultM BasicProv _) =
              ExceptT.mk (.ret (.ok (ForInStep.yield
                { cm with memory :=
                    ⟨cm.memory.allocations.set k
                      { (cm.memory.allocations[k]'hk) with data := bs }⟩ }))) := by
            apply ExceptT.ext
            dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
            simp only [hidxArg, bind_liftPanic_nd, ExceptT.bindCont, habi,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlayM,
              LayoutStrategy.expectAlign, hidxPtr, hunwStore,
              Pure.pure, ExceptT.pure, ITree.pure]
            rfl
          rw [hbody]
          change NdResultMWp _ Amr
            (ForIn.forIn (m := NdResultM BasicProv) (restNms.zip (restVs.zip restTys))
              { cm with memory :=
                  ⟨cm.memory.allocations.set k
                    { (cm.memory.allocations[k]'hk) with data := bs }⟩ } f)
          obtain ⟨hpre1, hsim1⟩ :=
            localSlotSim_update_bytes hsim hpre hk hr hty hlay hkN hfGet hbsLen hdecBs
              (fun v' hv' => by cases hv'; exact hvOk)
          refine ih (rLocs.insertOnly nm (some v)) _
            (fun nm' hm' => by
              by_cases hkn : nm' = nm
              · subst hkn; simp [specMap_get_insertOnly_eq]
              · rw [specMap_get_insertOnly_ne _ hkn]
                exact hliveNms nm' (List.mem_cons_of_mem _ hm'))
            hsim1 hpre1 hact hPost

/-- **Main Direction 2 Theorem (`RegFuncWp → AeneasMachineCallWp`)**:
Promoted-local `RegFuncWp` on a `PureLocalScalarFn` implies total-correctness
`AeneasMachineCallWp` directly over unmodified `MiniRust.Machine.createFrame`
and `MiniRust.Machine.step`. -/
theorem aeneasCallWp_of_regFuncWp {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {argTys : List Ty}
    {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {retTy : Ty}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hArgTys : pf.fn.args.mapM (fun nm => pf.fn.locals.get nm) = some argTys)
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hRegWp : RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new
      (fun v _ => Qmr v) (fun _ => Amr)) :
    AeneasMachineCallWp pf.fn (args.zip argTys) retTy Qmr Amr := by
  have htriples : ArgTriplesOk pf.fn pf.fn.args args argTys :=
    parseFn_args_props hparse hpure hArgTys hArgsRel
  obtain ⟨hlenArgs, hlenTys⟩ := argTriples_lengths htriples
  have hrtRet : ScalarRoundTrip retTy := hpure.2.2.2.2.2 pf.fn.ret retTy hretTy
  rcases hrtRet.2 with ⟨retSz0, retAl0, hretLay0, _⟩
  refine ⟨hretTy, ⟨retSz0, retAl0, hretLay0⟩, ?_⟩
  intro m0 callers callerFr up nextBb callerRetPtr retId retSz retAl
    _ hpend0 _ hact0 hretLay hretAlign hRetSlot _
  let Stop := CallRetStop m0 callers callerFr up nextBb retId retTy retSz Qmr
  have hReachOfSim :
      ∀ (calleeFr : StackFrame (BasicMem X86_64)) (m1 : Machine (BasicMem X86_64)),
        ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr
          (initRegFrame pf.fn args BasicMemory.new)
          { m1 with threads := [{ stack := (callers ++ [callerFr]) ++ [calleeFr],
                                  state := .Enabled, unwind_payloads := up }] }
          calleeFr →
        AeneasMachineReach Stop (fun _ => Amr)
          { m1 with threads := [{ stack := (callers ++ [callerFr]) ++ [calleeFr],
                                  state := .Enabled, unwind_payloads := up }] } := by
    intro calleeFr0 m1 hsim0
    have hInv := hRegWp
      (fun stR => ∀ (m : Machine (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64)),
        ArbMachineSim pf m0 callers callerFr up nextBb callerRetPtr stR m fr →
        AeneasMachineReach Stop (fun _ => Amr) m)
      (fun stR hBody m fr hsim => by
        refine arbMachineSim_step hpure hretTy hretLay hretAlign hRetSlot hsim ?_
        cases hs : regStep pf.fn stR <;> rw [hs] at hBody
        · exact hBody
        · rcases hBody with ⟨_, _, hf, _⟩; exact False.elim hf
        · exact hBody
        · exact hBody
        · exact hBody)
    exact hInv _ calleeFr0 hsim0
  unfold Machine.createFrame GlobalEnv.createFrame
  apply NdResultMWp.bind
  apply NdResultMWp.bind
  have hsimEmpty : LocalSlotSim pf.fn m0.mem.memory.allocations.length
      SpecMap.empty SpecMap.empty m0.mem.memory := {
    n0_le := Nat.le_refl _
    rSorted := localKeysSorted_empty
    fSorted := localKeysSorted_empty
    hScalar := hpure.2.2.2.2.2
    dom_none := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
    slots := fun _ _ h => nomatch h
    disjoint := fun _ _ _ _ h => nomatch h
  }
  refine storageLive_nd_wp hsimEmpty (prefixPreserved_refl m0.mem.memory) hact0 rfl hretTy
    fun fLocsRet cmRet hactRet hpreRet hsimRet => ?_
  apply NdResultMWp.bind
  have hdeclArgs : ∀ nm ∈ pf.fn.args, ∃ ty, pf.fn.locals.get nm = some ty := by
    have go : ∀ {nms vs tys}, ArgTriplesOk pf.fn nms vs tys →
        ∀ nm ∈ nms, ∃ ty, pf.fn.locals.get nm = some ty := by
      intro nms vs tys htr
      induction htr with
      | nil => intro _ hm; cases hm
      | @cons nm0 _ ty0 _ _ _ hty0 _ _ _ ih =>
          intro nm hm
          rcases List.mem_cons.mp hm with rfl | htl
          · exact ⟨ty0, hty0⟩
          · exact ih nm htl
    exact go htriples
  refine createFrame_loop1_wp _ (fun _ _ => rfl) pf.fn.args
    (SpecMap.empty.insertOnly pf.fn.ret (initLocalVal retTy))
    { func := pf.fn,
      locals := fLocsRet,
      stack_pop_action := .BackToCaller (some nextBb) none callerRetPtr,
      next_block := pf.fn.start,
      next_stmt := 0,
      extra := () }
    cmRet hdeclArgs hsimRet hpreRet hactRet rfl
    fun rLocs1 fLocs1 cm1 hact1 hpre1 hsim1 hmemArgs _ houtArgs => ?_
  have hccNe : (pf.fn.calling_convention != pf.fn.calling_convention) = false := by
    cases pf.fn.calling_convention <;> rfl
  have hidxRet : pf.fn.locals.indexAtM pf.fn.ret = .ret retTy := by
    unfold SpecMap.indexAtM; rw [hretTy]; rfl
  have habiRet : checkAbiCompatibility retTy retTy = .ret true :=
    checkAbiCompatibility_self hrtRet
  have hlenZip : (args.zip argTys).length = pf.fn.args.length := by
    rw [List.length_zip, hlenArgs, hlenTys, Nat.min_self]
  have hlenNe : (SpecList.len pf.fn.args != SpecList.len (args.zip argTys)) = false := by
    unfold SpecList.len; rw [hlenZip]; exact bne_self_eq_false _
  let calleeFr1 : StackFrame (BasicMem X86_64) := {
    func := pf.fn
    locals := fLocs1
    stack_pop_action := .BackToCaller (some nextBb) none callerRetPtr
    next_block := pf.fn.start
    next_stmt := 0
    extra := ()
  }
  have hstrip :
      ∀ {Q' : (StackFrame (BasicMem X86_64) × ConcurrentMemory (BasicMem X86_64)) → Prop}
        {mA mB :
          NdResultM BasicProv
            (StackFrame (BasicMem X86_64) × ConcurrentMemory (BasicMem X86_64))},
        mA.run = mB.run → NdResultMWp Q' Amr mB → NdResultMWp Q' Amr mA := by
    intro _ _ _ heq h; unfold NdResultMWp at h ⊢; rw [heq]; exact h
  refine hstrip (mB := do
    let memFinal ←
      ForIn.forIn (m := NdResultM BasicProv) (pf.fn.args.zip (args.zip argTys)) cm1
        (fun pair curMem =>
          match pair with
          | (callee_local, (caller_val, caller_ty)) => do
              let callee_arg_ty ← liftM (pf.fn.locals.indexAtM callee_local)
              let argCompat ← liftM (checkAbiCompatibility caller_ty callee_arg_ty)
              if !argCompat then
                throwUb "call ABI violation: argument types are not compatible"
              let caller_lay ← liftM (caller_ty.layout X86_64)
              let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
              let local_ptr ← liftM (calleeFr1.locals.indexAtM callee_local)
              let nextMem ←
                liftM (ResultPanicM.unwrapM
                  (m0.toGlobalEnv.typedStore curMem local_ptr caller_val caller_ty align .None))
              pure (ForInStep.yield nextMem))
    pure (calleeFr1, memFinal)) ?_ ?_
  · dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
    simp only [hccNe, Bool.false_eq_true, ↓reduceIte, ExceptT.bindCont,
      hidxRet, bind_liftPanic_nd, habiRet, Bool.not_true, hlenNe]
    rfl
  · apply NdResultMWp.bind
    refine createFrame_loop2_wp m0.toGlobalEnv calleeFr1 _ (fun _ _ _ _ => rfl)
      htriples rLocs1 cm1 hmemArgs hsim1 hpre1 hact1
      fun cm2 hact2 hpre2 hsim2 => ?_
    dsimp only [Pure.pure]
    unfold NdResultMWp
    dsimp only [ExceptT.run, ExceptT.pure, Pure.pure, ITree.pure, SpecTreeWp]
    apply hReachOfSim
    have hsimInit :
        LocalSlotSim pf.fn m0.mem.memory.allocations.length
          (initRegFrame pf.fn args BasicMemory.new).locals fLocs1 cm2.memory := by
      unfold initRegFrame
      dsimp only
      rw [hretTy]
      refine localSlotSim_congr_rLocs hsim2
        (foldl_insertOnly_some_sorted _
          (localKeysSorted_insertOnly localKeysSorted_empty pf.fn.ret (initLocalVal retTy)))
        fun k => ?_
      exact (foldl_insertOnly_some_agree_of_outside pf.fn.args args rLocs1
        (SpecMap.empty.insertOnly pf.fn.ret (initLocalVal retTy))
        hlenArgs houtArgs k).symm
    exact {
      threads_eq := rfl
      pending_eq := hpend0
      active_empty := hact2
      env_eq := rfl
      locks_eq := rfl
      func_eq := rfl
      pop_eq := rfl
      bb_eq := rfl
      stmt_eq := rfl
      stmt_le := fun _ _ => Nat.zero_le _
      prefix_ok := hpre2
      locals_ok := hsimInit
    }

end

end LeanQbe.T.Frontend.MiniRustSpec
