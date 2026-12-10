/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.RegToAeneasBase

/-!
# Scalar Expression & Statement Simulation (`MiniRustSpec.RegToAeneasStmt`)

Proves `LangDirectWp` simulation for scalar `PlaceExpr`, `ValueExpr`, and `Statement`
transitions between `RegFrameState` and `MiniRust.Thread` (`<= std3`, total correctness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

public section

/-! ## 1. Local Place & Typed Slot Load/Store Lemmas -/

private theorem scalarValOk_of_evalValWf {ty : Ty} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty) (hwf : EvalValWf v ty) :
    ScalarValOk ty v := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · cases v with
    | Int _ => exact hwf.2
    | Tuple vs => cases vs <;> cases hwf
    | _ => cases hwf
  · cases v with
    | Int _ => exact hwf.2
    | Tuple vs => cases vs <;> cases hwf
    | _ => cases hwf
  · cases v with
    | Bool _ => trivial
    | Tuple vs => cases vs <;> cases hwf
    | _ => cases hwf
  · unfold MiniRust.unitTy at hwf ⊢
    cases v with
    | Tuple vs =>
        cases vs with
        | nil => rfl
        | cons _ _ => cases hwf
    | _ => cases hwf

private theorem evalValWf_of_scalarValOk {ty : Ty} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty) (hv : ScalarValOk ty v) :
    EvalValWf v ty := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · cases v with
    | Int _ => exact ⟨validSize8, hv⟩
    | _ => exact False.elim hv
  · cases v with
    | Int _ => exact ⟨validSize1, hv⟩
    | _ => exact False.elim hv
  · cases v with
    | Bool _ => trivial
    | _ => exact False.elim hv
  · unfold MiniRust.unitTy ScalarValOk at hv
    cases v with
    | Tuple vs =>
        cases vs with
        | nil => rfl
        | cons _ _ => exact False.elim hv
    | _ => exact False.elim hv

theorem evalPlaceLang_local_eq
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {nm : LocalName} {ty : Ty} {ptr : ThinPointer BasicProv}
    (hty : fr.func.locals.get nm = some ty)
    (hptr : fr.locals.get nm = some ptr) :
    let th : Thread (BasicMem X86_64) :=
      { stack := pre ++ [fr], state := st, unwind_payloads := up }
    (th.evalPlaceLang env (.Local nm)).run =
      .ret (.ok (({ ptr := ptr.widen none, aligned := true }, ty), th)) := by
  intro th
  rw [Thread.evalPlaceLang.eq_def]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  have hcur : th.curFrame = .ret fr := curFrame_snoc pre fr st up
  have hidx : fr.func.locals.indexAtM nm = .ret ty := by
    unfold SpecMap.indexAtM; rw [hty]; rfl
  change ITree.bind (ExceptT.run (liftM (m := PanicM) (n := LangStepM (BasicMem X86_64))
    th.curFrame)) _ = _
  rw [hcur]
  dsimp only [MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    ExceptT.mk, ExceptT.run, Functor.map, Function.comp, ITree.bind, ITree.pure,
    ExceptT.bindCont]
  change ITree.bind (ExceptT.run (liftM (m := PanicM) (n := LangStepM (BasicMem X86_64))
    (fr.func.locals.indexAtM nm))) _ = _
  rw [hidx]
  dsimp only [MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    ExceptT.mk, ExceptT.run, Functor.map, Function.comp, ITree.bind, ITree.pure,
    ExceptT.bindCont]
  rw [hptr]; rfl

theorem bind_liftPanic_ret {α β : Type} (a : α)
    (f : Except TerminationInfo α →
      ITree (LangStepSig (BasicMem X86_64)) (Except TerminationInfo β)) :
    ITree.bind
      (liftM (m := PanicM) (n := LangStepM (BasicMem X86_64)) (ITree.ret a) :
        ITree (LangStepSig (BasicMem X86_64)) (Except TerminationInfo α)) f =
    f (.ok a) := rfl

private theorem bind_liftResult_ret {α β : Type} (a : α)
    (f : Except TerminationInfo α →
      ITree (LangStepSig (BasicMem X86_64)) (Except TerminationInfo β)) :
    ITree.bind
      (liftM (m := ResultPanicM) (n := LangStepM (BasicMem X86_64))
        (ExceptT.mk (ITree.ret (Except.ok a))) :
        ITree (LangStepSig (BasicMem X86_64)) (Except TerminationInfo α)) f =
    f (.ok a) := rfl

private theorem decode_beq_irrel {ty : Ty} (hrt : ScalarRoundTrip ty)
    (inst1 inst2 : BEq BasicProv) (bs : List (AbstractByte BasicProv)) :
    (@Ty.decode X86_64 _ BasicProv inst1 ty bs).run =
    (@Ty.decode X86_64 _ BasicProv inst2 ty bs).run := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · rw [Ty.decode.eq_def, Ty.decode.eq_def]
  · rw [Ty.decode.eq_def, Ty.decode.eq_def]
  · rw [Ty.decode.eq_def, Ty.decode.eq_def]
  · unfold MiniRust.unitTy
    rw [Ty.decode.eq_def, Ty.decode.eq_def]
    dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
    rw [Ty.decodeTupleFields.eq_def, Ty.decodeTupleFields.eq_def]

theorem typedLoadLang_wp_of_slot
    {Post : Value BasicProv → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {ty : Ty} {sz : Size} {slotAl loadAl : Align} {k : Nat}
    (hk : k < sh.mem.memory.allocations.length)
    (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz slotAl))
    (hlive : (sh.mem.memory.allocations[k]'hk).live = true)
    (hlen : (sh.mem.memory.allocations[k]'hk).data.length = sz.raw)
    (hal : loadAl.isAligned (sh.mem.memory.allocations[k]'hk).addr = true)
    {v : Value BasicProv}
    (hdec : (Ty.decode X86_64 (Prov := BasicProv) ty
      (sh.mem.memory.allocations[k]'hk).data).run = .ret (some v))
    (hv : ScalarValOk ty v)
    (hPost : ∀ nextId,
      Post v { sh with mem := { sh.mem with next_access_id := nextId } }) :
    LangDirectWp Post Amr
      (env.typedLoadLang
        ⟨(sh.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
        ty loadAl .None).run sh := by
  obtain ⟨hlayM, _⟩ := layout_of_scalarRoundTrip hrt hlay
  obtain ⟨hchk, _, hderef⟩ := checkValue_of_scalarValOk env hrt hv
  unfold GlobalEnv.typedLoadLang
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  change LangDirectWp Post Amr
    (ITree.bind (ExceptT.run (liftM (m := PanicM) (n := LangStepM (BasicMem X86_64))
      (ty.layout X86_64))) _) sh
  rw [hlayM]
  dsimp only [MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    ExceptT.mk, ExceptT.run, Functor.map, Function.comp, ITree.bind, ITree.pure,
    ExceptT.bindCont, LayoutStrategy.expectSize, Pure.pure, triggerMem]
  refine ⟨(sh.mem.memory.allocations[k]'hk).data, sh.mem.memory,
    basicMem_memLoad_at_slot hk hlive hlen hal, fun _ => rfl, ?_⟩
  have hdecM :
      (@Ty.decode (Memory.T (BasicMem X86_64)) _ (Memory.Provenance (BasicMem X86_64)) _
        ty (sh.mem.memory.allocations[k]'hk).data).run = .ret (some v) := by
    exact (decode_beq_irrel hrt _ _ _).trans hdec
  change LangDirectWp Post Amr
    (ITree.bind (ExceptT.run (liftM (m := PanicM) (n := LangStepM (BasicMem X86_64))
      (OptionT.run (@Ty.decode (Memory.T (BasicMem X86_64)) _
        (Memory.Provenance (BasicMem X86_64)) _
        ty (sh.mem.memory.allocations[k]'hk).data)))) _) _
  rw [hdecM]
  dsimp only [MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    ExceptT.mk, ExceptT.run, Functor.map, Function.comp, ITree.bind, ITree.pure,
    ExceptT.bindCont]
  change LangDirectWp Post Amr
    (ITree.bind
      (ExceptT.mk (ITree.liftPanic (E := LangStepSig (BasicMem X86_64))
        (env.checkValue v ty).run)).run _) _
  rw [hchk]
  dsimp only [ExceptT.mk, ExceptT.run, ITree.liftPanic, ITree.bind, ExceptT.bindCont]
  change LangDirectWp Post Amr (ITree.bind (env.checkValueDerefLang v ty).run _) _
  rw [hderef]
  exact hPost _

theorem typedStoreLang_wp_of_slot
    {Post : Unit → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {ty : Ty} {sz : Size} {slotAl storeAl : Align} {k : Nat}
    (hk : k < sh.mem.memory.allocations.length)
    (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz slotAl))
    (hlive : (sh.mem.memory.allocations[k]'hk).live = true)
    (hlen : (sh.mem.memory.allocations[k]'hk).data.length = sz.raw)
    (hal : storeAl.isAligned (sh.mem.memory.allocations[k]'hk).addr = true)
    {v : Value BasicProv}
    (hv : ScalarValOk ty v)
    (hPost : ∀ bs nextId,
      Ty.encode X86_64 (Prov := BasicProv) ty v = .ret bs →
      bs.length = sz.raw →
      (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret (some v) →
      Post ()
        { sh with mem := {
            sh.mem with
              memory := ⟨sh.mem.memory.allocations.set k
                { (sh.mem.memory.allocations[k]'hk) with data := bs }⟩
              next_access_id := nextId } }) :
    LangDirectWp Post Amr
      (env.typedStoreLang
        ⟨(sh.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
        v ty storeAl .None).run sh := by
  obtain ⟨_, hisOk, _⟩ := checkValue_of_scalarValOk env hrt hv
  rcases hrt.2 with ⟨sz', al', hlay', _, _, _, _, _, hencFn, _, _⟩
  rw [hlay] at hlay'; injection hlay' with hls; cases hls
  obtain ⟨bs, henc, hbsLen, hdec⟩ := hencFn v hv
  unfold GlobalEnv.typedStoreLang
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  change LangDirectWp Post Amr
    (ITree.bind (ExceptT.run (liftM (m := PanicM) (n := LangStepM (BasicMem X86_64))
      (ResultPanicM.isOk (env.checkValue v ty)))) _) sh
  rw [hisOk]
  dsimp only [MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    ExceptT.mk, ExceptT.run, Functor.map, Function.comp, ITree.bind, ITree.pure,
    ExceptT.bindCont, assertM, Pure.pure]
  change LangDirectWp Post Amr
    (ITree.bind (ExceptT.run (liftM (m := PanicM) (n := LangStepM (BasicMem X86_64))
      (ty.encode X86_64 v))) _) sh
  rw [henc]
  dsimp only [MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ITree.liftPanic,
    ExceptT.mk, ExceptT.run, Functor.map, Function.comp, ITree.bind, ITree.pure,
    ExceptT.bindCont, triggerMem]
  refine ⟨_, basicMem_memStore_at_slot hk hbsLen hlive hlen hal, fun _ => rfl, ?_⟩
  exact hPost bs _ henc hbsLen hdec

private theorem evalUnOpLang_transmute_bool_1byte
    (env : GlobalEnv (BasicMem X86_64)) (b : Bool) (dst : IntType)
    (hdst : dst.size.raw = 1) :
    dst.canRepresent (if b then 1 else 0) = true ∧
    (env.evalUnOpLang (.Cast (.Transmute (.Int dst))) (.Bool b, .Bool)).run =
      .ret (.ok (.Int (if b then 1 else 0), .Int dst)) := by
  rcases dst with ⟨sg, ⟨sz⟩⟩
  dsimp only at hdst
  subst hdst
  have hrep : (IntType.mk sg ⟨1⟩).canRepresent (if b then 1 else 0) = true := by
    cases sg <;> cases b <;> rfl
  refine ⟨hrep, ?_⟩
  unfold GlobalEnv.evalUnOpLang GlobalEnv.evalCastOpLang GlobalEnv.transmuteLang
  have hlayB : Ty.Bool.layout X86_64 = .ret (.Sized ⟨1⟩ Align.ONE) := rfl
  have hpow1 : Align.fromBytes (Size.mk 1).bytes = some Align.ONE := by decide
  have hlayI : (Ty.Int ⟨sg, ⟨1⟩⟩).layout X86_64 = .ret (.Sized ⟨1⟩ Align.ONE) := by
    unfold Ty.layout IntType.align
    rw [hpow1]; rfl
  have hencB : Ty.Bool.encode X86_64 (Prov := BasicProv) (.Bool b) =
      .ret [.Init (if b then 1 else 0) none] := by
    rw [Ty.encode.eq_def]; rfl
  have hdecI :
      (@Ty.decode X86_64 _ (Memory.Provenance (BasicMem X86_64)) _
        (Ty.Int ⟨sg, ⟨1⟩⟩) [.Init (if b then 1 else 0) none]).run =
      .ret (some (.Int (if b then 1 else 0))) := by
    rw [Ty.decode.eq_def]
    cases sg <;> cases b <;> rfl
  have hchkI : env.checkValue (.Int (if b then 1 else 0)) (.Int ⟨sg, ⟨1⟩⟩) =
      ExceptT.mk (.ret (.ok ())) := by
    apply ExceptT.ext
    rw [GlobalEnv.checkValue.eq_def]
    dsimp only [ensureElseUb]
    rw [hrep]; rfl
  have hderefI : env.checkValueDerefLang (.Int (if b then 1 else 0)) (.Int ⟨sg, ⟨1⟩⟩) =
      ExceptT.mk (.ret (.ok ())) := by
    apply ExceptT.ext
    rw [GlobalEnv.checkValueDerefLang.eq_def]; rfl
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
  have hszNe : (Size.mk 1 != Size.mk 1) = false := rfl
  have hszEq : (Size.mk 1 == Size.mk 1) = true := rfl
  simp only [hlayB, hlayI, hencB, bind_liftPanic_ret, ExceptT.bindCont,
    LayoutStrategy.expectSize, Pure.pure, ExceptT.pure, ITree.pure, assertM,
    hszNe, hszEq, Bool.false_eq_true, ↓reduceIte]
  rw [hdecI]
  simp only [bind_liftPanic_ret, ExceptT.bindCont, hchkI, bind_liftResult_ret, hderefI]
  rfl

private theorem evalBinOpLang_int_eq
    (env : GlobalEnv (BasicMem X86_64))
    {iop : IntBinOp} {it1 it2 : IntType} {l r res : Int}
    (hsz1 : it1.size.raw = 1 ∨ it1.size.raw = 2 ∨ it1.size.raw = 4 ∨ it1.size.raw = 8)
    (hallow : coreIntBinOpAllowed iop it1 = true)
    (hpure : evalPureIntBinOp iop it1 l r = some res) :
    it1.canRepresent res = true ∧
    (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, .Int it2)).run =
      .ret (.ok (.Int res, .Int it1)) := by
  unfold GlobalEnv.evalBinOpLang
  unfold coreIntBinOpAllowed at hallow
  unfold evalPureIntBinOp at hpure
  cases iop with
  | Add =>
      cases hpure
      exact ⟨canRepresent_bringInBounds it1 (l + r) hsz1, rfl⟩
  | Sub =>
      cases hpure
      exact ⟨canRepresent_bringInBounds it1 (l - r) hsz1, rfl⟩
  | Mul =>
      cases hpure
      exact ⟨canRepresent_bringInBounds it1 (l * r) hsz1, rfl⟩
  | AddUnchecked =>
      cases hrep : it1.canRepresent (l + r) <;> rw [hrep] at hpure
      · cases hpure
      · cases hpure
        refine ⟨hrep, ?_⟩
        have hev : GlobalEnv.evalIntBinOp .AddUnchecked l r it1 =
            ExceptT.mk (.ret (.ok (l + r))) := by
          apply ExceptT.ext
          dsimp only [GlobalEnv.evalIntBinOp, ensureElseUb]
          rw [hrep]; rfl
        dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
        rw [hev, bind_liftResult_ret]
        dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure]
        rw [bringInBounds_of_canRepresent hrep]; rfl
  | SubUnchecked =>
      cases hrep : it1.canRepresent (l - r) <;> rw [hrep] at hpure
      · cases hpure
      · cases hpure
        refine ⟨hrep, ?_⟩
        have hev : GlobalEnv.evalIntBinOp .SubUnchecked l r it1 =
            ExceptT.mk (.ret (.ok (l - r))) := by
          apply ExceptT.ext
          dsimp only [GlobalEnv.evalIntBinOp, ensureElseUb]
          rw [hrep]; rfl
        dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
        rw [hev, bind_liftResult_ret]
        dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure]
        rw [bringInBounds_of_canRepresent hrep]; rfl
  | MulUnchecked =>
      cases hrep : it1.canRepresent (l * r) <;> rw [hrep] at hpure
      · cases hpure
      · cases hpure
        refine ⟨hrep, ?_⟩
        have hev : GlobalEnv.evalIntBinOp .MulUnchecked l r it1 =
            ExceptT.mk (.ret (.ok (l * r))) := by
          apply ExceptT.ext
          dsimp only [GlobalEnv.evalIntBinOp, ensureElseUb]
          rw [hrep]; rfl
        dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
        rw [hev, bind_liftResult_ret]
        dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure]
        rw [bringInBounds_of_canRepresent hrep]; rfl
  | Div =>
      cases hr0 : (r == 0) <;> rw [hr0] at hpure
      · dsimp only [Bool.false_eq_true, ↓reduceIte] at hpure
        cases hrep : it1.canRepresent (SpecInt.tdiv l r) <;> rw [hrep] at hpure
        · cases hpure
        · cases hpure
          refine ⟨hrep, ?_⟩
          have hev : GlobalEnv.evalIntBinOp .Div l r it1 =
              ExceptT.mk (.ret (.ok (SpecInt.tdiv l r))) := by
            apply ExceptT.ext
            dsimp only [GlobalEnv.evalIntBinOp, ensureElseUb, Bind.bind, Pure.pure,
              ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.run]
            rw [hr0, hrep]; rfl
          dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
          rw [hev, bind_liftResult_ret]
          dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure]
          rw [bringInBounds_of_canRepresent hrep]; rfl
      · cases hpure
  | DivExact =>
      cases hr0 : (r == 0) <;> rw [hr0] at hpure
      · dsimp only [Bool.false_eq_true, ↓reduceIte] at hpure
        cases hrep : it1.canRepresent (SpecInt.tdiv l r) <;> rw [hrep] at hpure
        · cases hpure
        · cases hmod : (SpecInt.tmod l r != 0) <;> rw [hmod] at hpure
          · cases hpure
            refine ⟨hrep, ?_⟩
            have hev : GlobalEnv.evalIntBinOp .DivExact l r it1 =
                ExceptT.mk (.ret (.ok (SpecInt.tdiv l r))) := by
              apply ExceptT.ext
              dsimp only [GlobalEnv.evalIntBinOp, ensureElseUb, Bind.bind, Pure.pure,
                ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.run]
              rw [hr0, hrep, hmod]; rfl
            dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
            rw [hev, bind_liftResult_ret]
            dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure]
            rw [bringInBounds_of_canRepresent hrep]; rfl
          · cases hpure
      · cases hpure
  | Rem =>
      cases hr0 : (r == 0) <;> rw [hr0] at hpure
      · dsimp only [Bool.false_eq_true, ↓reduceIte] at hpure
        cases hrep : it1.canRepresent (SpecInt.tdiv l r) <;> rw [hrep] at hpure
        · cases hpure
        · cases hpure
          refine ⟨canRepresent_bringInBounds it1 (SpecInt.tmod l r) hsz1, ?_⟩
          have hev : GlobalEnv.evalIntBinOp .Rem l r it1 =
              ExceptT.mk (.ret (.ok (SpecInt.tmod l r))) := by
            apply ExceptT.ext
            dsimp only [GlobalEnv.evalIntBinOp, ensureElseUb, Bind.bind, Pure.pure,
              ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.run]
            rw [hr0, hrep]; rfl
          dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
          rw [hev, bind_liftResult_ret]
          rfl
      · cases hpure
  | _ => cases hallow

/-! ## 2. Scalar Expression Simulation (`evalValueLang_wp`) -/

private theorem evalValueLang_rel_helper
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {rop : RelOp} {lhs rhs : ValueExpr} {eTy : Ty} {tv : TypedValue}
    {lval rval : Value BasicProv} {lty' rty' : Ty}
    (hnotCmp : (rop == .Cmp) = false)
    (hlFn : ∀ {sh : SharedMem (BasicMem X86_64)},
      LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory →
      EvalValWf lval lty' ∧
      ∀ {Post : ((Value BasicProv × Ty) × Thread (BasicMem X86_64)) →
          SharedMem (BasicMem X86_64) → Prop} {Amr : Prop},
        (∀ sh1, sh1.mem.memory = sh.mem.memory →
          sh1.mem.active_accesses = sh.mem.active_accesses →
          sh1.intptrcast = sh.intptrcast →
          Post ((lval, lty'), { stack := pre ++ [fr], state := st, unwind_payloads := up }) sh1) →
        LangDirectWp Post Amr
          (Thread.evalValueLang
            { stack := pre ++ [fr], state := st, unwind_payloads := up } env lhs).run sh)
    (hrFn : ∀ {sh : SharedMem (BasicMem X86_64)},
      LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory →
      EvalValWf rval rty' ∧
      ∀ {Post : ((Value BasicProv × Ty) × Thread (BasicMem X86_64)) →
          SharedMem (BasicMem X86_64) → Prop} {Amr : Prop},
        (∀ sh1, sh1.mem.memory = sh.mem.memory →
          sh1.mem.active_accesses = sh.mem.active_accesses →
          sh1.intptrcast = sh.intptrcast →
          Post ((rval, rty'), { stack := pre ++ [fr], state := st, unwind_payloads := up }) sh1) →
        LangDirectWp Post Amr
          (Thread.evalValueLang
            { stack := pre ++ [fr], state := st, unwind_payloads := up } env rhs).run sh)
    (hinfer : (match lty', rty' with
      | .Int it1, .Int it2 => if it2 == it1 then some .Bool else none
      | .Ptr pt1, .Ptr pt2 =>
          if pt1 == .Raw .None && pt2 == .Raw .None then some .Bool else none
      | _, _ => none) = some eTy)
    (heval : (match BinOp.Rel rop, lval, lty', rval, rty' with
      | .Int iop, .Int l, .Int it1, .Int r, .Int it2 =>
          if it2 == it1 then do
            let res ← evalPureIntBinOp iop it1 l r
            some ⟨.Int res, .Int it1⟩
          else none
      | .Rel rop', .Int l, .Int it1, .Int r, .Int it2 =>
          if it2 == it1 then do
            let b ← evalPureRelOp rop' l r
            some ⟨.Bool b, .Bool⟩
          else none
      | .Rel rop', .Ptr lp, .Ptr pt1, .Ptr rp, .Ptr pt2 =>
          if pt1 == .Raw .None && pt2 == .Raw .None &&
              lp.metadata.isNone && rp.metadata.isNone then do
            let b ← evalPureRelOp rop' lp.thin_pointer.addr rp.thin_pointer.addr
            some ⟨.Bool b, .Bool⟩
          else none
      | _, _, _, _, _ => none) = some tv) :
    tv.ty = eTy ∧
    (∀ {sh : SharedMem (BasicMem X86_64)},
      LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory →
      EvalValWf tv.val tv.ty ∧
      ∀ {Post : ((Value BasicProv × Ty) × Thread (BasicMem X86_64)) →
          SharedMem (BasicMem X86_64) → Prop} {Amr : Prop},
        (∀ sh1, sh1.mem.memory = sh.mem.memory →
          sh1.mem.active_accesses = sh.mem.active_accesses →
          sh1.intptrcast = sh.intptrcast →
          Post ((tv.val, tv.ty),
            { stack := pre ++ [fr], state := st, unwind_payloads := up }) sh1) →
        LangDirectWp Post Amr
          (Thread.evalValueLang
            { stack := pre ++ [fr], state := st, unwind_payloads := up }
            env (.BinOp (.Rel rop) lhs rhs)).run sh) := by
  cases lty' with
  | Int it1 =>
      cases rty' with
      | Int it2 =>
          dsimp only at hinfer heval
          cases heqIt : (it2 == it1) <;> rw [heqIt] at hinfer
          · cases hinfer
          · cases hinfer
            cases lval with
            | Int l =>
                cases rval with
                | Int r =>
                    dsimp only [Bind.bind, Option.bind] at heval
                    rw [heqIt] at heval
                    obtain ⟨b, hp, hrelOp⟩ := evalRelOp_compare_int l r hnotCmp
                    rw [hp] at heval
                    cases heval
                    refine ⟨rfl, fun {sh} hsim => ⟨trivial, fun hPost => ?_⟩⟩
                    obtain ⟨_, hwpL⟩ := hlFn hsim
                    rw [Thread.evalValueLang.eq_def]
                    apply LangDirectWp.bind
                    refine hwpL fun sh1 hm1 ha1 hi1 => ?_
                    have hsim1 : LocalSlotSim fn N0 rLocs fr.locals sh1.mem.memory :=
                      hm1.symm ▸ hsim
                    obtain ⟨_, hwpR⟩ := hrFn hsim1
                    apply LangDirectWp.bind
                    refine hwpR fun sh2 hm2 ha2 hi2 => ?_
                    apply LangDirectWp.bind
                    have hrelEq : (env.evalBinOpLang (.Rel rop)
                        (.Int l, .Int it1) (.Int r, .Int it2)).run =
                        .ret (.ok (.Bool b, .Bool)) := by
                      unfold GlobalEnv.evalBinOpLang
                      dsimp only [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.pure,
                        ExceptT.mk, ExceptT.run, ITree.bind, ITree.pure, ExceptT.bindCont]
                      rw [hrelOp]
                    rw [hrelEq]
                    exact hPost sh2 (hm2.trans hm1) (ha2.trans ha1) (hi2.trans hi1)
                | _ => exact nomatch heval
            | _ => exact nomatch heval
      | _ => exact nomatch hinfer
  | Ptr pt1 =>
      cases rty' with
      | Ptr pt2 =>
          dsimp only at hinfer heval
          cases hpCond : (pt1 == .Raw .None && pt2 == .Raw .None) <;> rw [hpCond] at hinfer
          · cases hinfer
          · cases hinfer
            cases lval with
            | Ptr lp =>
                cases rval with
                | Ptr rp =>
                    dsimp only [Bind.bind, Option.bind] at heval
                    cases hpCond2 :
                      ((pt1 == .Raw .None && pt2 == .Raw .None) &&
                        lp.metadata.isNone && rp.metadata.isNone) <;>
                      rw [hpCond2] at heval
                    · cases heval
                    · obtain ⟨b, hp, hrelOp⟩ :=
                        evalRelOp_compare_int lp.thin_pointer.addr rp.thin_pointer.addr hnotCmp
                      rw [hp] at heval
                      cases heval
                      refine ⟨rfl, fun {sh} hsim => ⟨trivial, fun hPost => ?_⟩⟩
                      obtain ⟨⟨_, hlm, _⟩, hwpL⟩ := hlFn hsim
                      rw [Thread.evalValueLang.eq_def]
                      apply LangDirectWp.bind
                      refine hwpL fun sh1 hm1 ha1 hi1 => ?_
                      have hsim1 : LocalSlotSim fn N0 rLocs fr.locals sh1.mem.memory :=
                        hm1.symm ▸ hsim
                      obtain ⟨⟨_, hrm, _⟩, hwpR⟩ := hrFn hsim1
                      apply LangDirectWp.bind
                      refine hwpR fun sh2 hm2 ha2 hi2 => ?_
                      apply LangDirectWp.bind
                      have hcmpPtr : GlobalEnv.comparePtr lp rp =
                          .ret (compare lp.thin_pointer.addr rp.thin_pointer.addr) := by
                        unfold GlobalEnv.comparePtr
                        rw [hlm, hrm]
                        dsimp only [Bind.bind, Pure.pure, ITree.bind, ITree.pure]
                        cases compare lp.thin_pointer.addr rp.thin_pointer.addr <;> rfl
                      have hrelEq : (env.evalBinOpLang (.Rel rop)
                          (.Ptr lp, .Ptr pt1) (.Ptr rp, .Ptr pt2)).run =
                          .ret (.ok (.Bool b, .Bool)) := by
                        unfold GlobalEnv.evalBinOpLang
                        dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
                        rw [hcmpPtr, bind_liftPanic_ret]
                        dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure, ExceptT.mk,
                          ITree.pure]
                        rw [hrelOp]
                      rw [hrelEq]
                      exact hPost sh2 (hm2.trans hm1) (ha2.trans ha1) (hi2.trans hi1)
                | _ => exact nomatch heval
            | _ => exact nomatch heval
      | _ => exact nomatch hinfer
  | _ => exact nomatch hinfer

theorem evalValueLang_wp
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    (hfunc : fr.func = fn) :
    ∀ (fuel : Nat) (e : ValueExpr) (eTy : Ty) (tv : TypedValue),
      inferCoreExprTy fn fuel e = some eTy →
      regEvalVal fn rLocs e = some tv →
      tv.ty = eTy ∧
      (∀ {sh : SharedMem (BasicMem X86_64)},
        LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory →
        EvalValWf tv.val tv.ty ∧
        ∀ {Post : ((Value BasicProv × Ty) × Thread (BasicMem X86_64)) →
            SharedMem (BasicMem X86_64) → Prop}
          {Amr : Prop},
          (∀ sh1,
            sh1.mem.memory = sh.mem.memory →
            sh1.mem.active_accesses = sh.mem.active_accesses →
            sh1.intptrcast = sh.intptrcast →
            Post ((tv.val, tv.ty),
              { stack := pre ++ [fr], state := st, unwind_payloads := up }) sh1) →
          LangDirectWp Post Amr
            (Thread.evalValueLang
              { stack := pre ++ [fr], state := st, unwind_payloads := up } env e).run
            sh) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h _; exact nomatch h
  | succ fuel ih =>
      intro e eTy tv hinfer heval
      cases e with
      | Constant c cty =>
          cases c with
          | Int i =>
              cases cty with
              | Int it =>
                  dsimp only [inferCoreExprTy, regEvalVal] at hinfer heval
                  cases hof : STy.ofTy (.Int it) <;> rw [hof] at hinfer
                  · cases hinfer
                  · cases hrep : it.canRepresent i <;> rw [hrep] at hinfer heval
                    · cases heval
                    · cases hinfer; cases heval
                      have hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨
                          it.size.raw = 4 ∨ it.size.raw = 8 := by
                        unfold STy.ofTy at hof
                        by_cases h1 : it.size.raw = 1
                        · exact Or.inl h1
                        · by_cases h2 : it.size.raw = 2
                          · exact Or.inr (Or.inl h2)
                          · by_cases h4 : it.size.raw = 4
                            · exact Or.inr (Or.inr (Or.inl h4))
                            · by_cases h8 : it.size.raw = 8
                              · exact Or.inr (Or.inr (Or.inr h8))
                              · simp only [h1, h2, h4, h8, ↓reduceDIte] at hof
                                cases hof
                      refine ⟨rfl, fun _ => ⟨⟨hsz, hrep⟩, fun hPost => ?_⟩⟩
                      rw [Thread.evalValueLang.eq_def]
                      exact hPost _ rfl rfl rfl
              | _ => exact nomatch hinfer
          | Bool b =>
              cases cty with
              | Bool =>
                  dsimp only [inferCoreExprTy, regEvalVal] at hinfer heval
                  cases hinfer; cases heval
                  refine ⟨rfl, fun _ => ⟨trivial, fun hPost => ?_⟩⟩
                  rw [Thread.evalValueLang.eq_def]
                  exact hPost _ rfl rfl rfl
              | _ => exact nomatch hinfer
          | PointerWithoutProvenance addr =>
              cases cty with
              | Ptr pt =>
                  dsimp only [inferCoreExprTy, regEvalVal] at hinfer heval
                  cases hcond : (pt == .Raw .None &&
                      SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8)) <;>
                    rw [hcond] at hinfer heval
                  · cases heval
                  · cases hinfer; cases heval
                    rw [Bool.and_eq_true] at hcond
                    refine ⟨rfl, fun _ =>
                      ⟨⟨ptrType_beq_raw_none hcond.1, rfl, hcond.2⟩, fun hPost => ?_⟩⟩
                    rw [Thread.evalValueLang.eq_def]
                    exact hPost _ rfl rfl rfl
              | _ => exact nomatch hinfer
          | _ => exact nomatch hinfer
      | Tuple es tty =>
          cases es with
          | nil =>
              dsimp only [inferCoreExprTy, regEvalVal] at hinfer heval
              cases hu : (tty == MiniRust.unitTy) <;> rw [hu] at hinfer heval
              · cases heval
              · cases hinfer; cases heval
                refine ⟨rfl, fun _ => ⟨ty_beq_unit_right hu, fun hPost => ?_⟩⟩
                rw [Thread.evalValueLang.eq_def]
                dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
                rw [Thread.evalValueListLang.eq_def]
                exact hPost _ rfl rfl rfl
          | cons _ _ => exact nomatch hinfer
      | Load pe =>
          cases pe with
          | Local nm =>
              dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
              rw [hinfer] at heval
              cases hloc : rLocs.get nm <;> rw [hloc] at heval
              · cases heval
              · rename_i optV
                cases optV with
                | none => cases heval
                | some v =>
                    cases heval
                    refine ⟨rfl, fun {sh} hsim => ?_⟩
                    obtain ⟨ty', sz, al, k, hk, hty', hlay, _, hfGet,
                            hlive, _, _, _, hlen, hdec, hok⟩ := hsim.slots nm (some v) hloc
                    rw [hinfer] at hty'; cases hty'
                    have hrt := hsim.hScalar nm eTy hinfer
                    have hvOk := hok v rfl
                    refine ⟨evalValWf_of_scalarValOk hrt hvOk, fun hPost => ?_⟩
                    rw [Thread.evalValueLang.eq_def]
                    apply LangDirectWp.bind
                    have hpl := evalPlaceLang_local_eq pre fr st up env
                      (hfunc.symm ▸ hinfer) hfGet
                    rw [hpl]
                    show LangDirectWp _ _ (do
                      let v' ← env.placeLoadLang
                        { ptr := ThinPointer.widen _ none, aligned := true } eTy
                      pure ((v', eTy), _)).run sh
                    unfold GlobalEnv.placeLoadLang
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    apply LangDirectWp.bind
                    exact typedLoadLang_wp_of_slot env hk hrt hlay hlive hlen
                      (align_one_isAligned _) hdec hvOk
                      (fun _ => hPost _ rfl rfl rfl)
          | _ => exact nomatch hinfer
      | UnOp uop arg =>
          cases uop with
          | Int iop =>
              cases iop with
              | Neg =>
                  dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
                  cases hia : inferCoreExprTy fn fuel arg <;> rw [hia] at hinfer
                  · cases hinfer
                  · rename_i argTy
                    cases argTy with
                    | Int it =>
                        cases hinfer
                        cases hea : regEvalVal fn rLocs arg <;> rw [hea] at heval
                        · cases heval
                        · rename_i atv
                          obtain ⟨haty, hargFn⟩ := ih arg (.Int it) atv hia hea
                          rcases atv with ⟨aval, aty⟩
                          dsimp only at haty; subst haty
                          cases aval with
                          | Int av =>
                              cases heval
                              refine ⟨rfl, fun {sh} hsim => ?_⟩
                              obtain ⟨⟨hsz, _⟩, hwpA⟩ := hargFn hsim
                              have hrepNeg := canRepresent_bringInBounds it (-av) hsz
                              refine ⟨⟨hsz, hrepNeg⟩, fun hPost => ?_⟩
                              rw [Thread.evalValueLang.eq_def]
                              apply LangDirectWp.bind
                              refine hwpA fun sh1 hm1 ha1 hi1 => ?_
                              apply LangDirectWp.bind
                              have hchkN : (env.checkValue (.Int (it.bringInBounds (-av)))
                                  (.Int it)).run = .ret (.ok ()) := by
                                rw [GlobalEnv.checkValue.eq_def]
                                dsimp only [ensureElseUb]; rw [hrepNeg]; rfl
                              have hunOp : (env.evalUnOpLang (.Int .Neg) (.Int av, .Int it)).run =
                                  .ret (.ok (.Int (it.bringInBounds (-av)), .Int it)) := by
                                have hunwN : ResultPanicM.unwrapM
                                    (env.checkValue (.Int (it.bringInBounds (-av))) (.Int it)) =
                                    .ret () := by
                                  unfold ResultPanicM.unwrapM ResultM.unwrapM; rw [hchkN]; rfl
                                have hevN : GlobalEnv.evalIntUnOp .Neg av it =
                                    ExceptT.mk (.ret (.ok (it.bringInBounds (-av)))) := rfl
                                unfold GlobalEnv.evalUnOpLang
                                dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
                                rw [hevN, bind_liftResult_ret]
                                dsimp only [ExceptT.bindCont]
                                rw [hunwN, bind_liftPanic_ret]
                                rfl
                              rw [hunOp]
                              exact hPost sh1 hm1 ha1 hi1
                          | _ => exact nomatch heval
                    | _ => exact nomatch hinfer
              | _ => exact nomatch hinfer
          | Cast cop =>
              cases cop with
              | Transmute dstTy =>
                  cases dstTy with
                  | Int dst =>
                      dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind]
                        at hinfer heval
                      cases hia : inferCoreExprTy fn fuel arg <;> rw [hia] at hinfer
                      · cases hinfer
                      · rename_i argTy
                        cases argTy with
                        | Bool =>
                            cases hdst1 : (dst.size.raw == 1) <;> rw [hdst1] at hinfer heval
                            · cases hinfer
                            · cases hinfer
                              cases hea : regEvalVal fn rLocs arg <;> rw [hea] at heval
                              · cases heval
                              · rename_i atv
                                obtain ⟨haty, hargFn⟩ := ih arg .Bool atv hia hea
                                rcases atv with ⟨aval, aty⟩
                                dsimp only at haty; subst haty
                                cases aval with
                                | Bool b =>
                                    cases heval
                                    have hsz1 : dst.size.raw = 1 := beq_iff_eq.mp hdst1
                                    obtain ⟨hrepD, htrEq⟩ :=
                                      evalUnOpLang_transmute_bool_1byte env b dst hsz1
                                    refine ⟨rfl, fun {sh} hsim => ?_⟩
                                    obtain ⟨_, hwpA⟩ := hargFn hsim
                                    refine ⟨⟨Or.inl hsz1, hrepD⟩, fun hPost => ?_⟩
                                    rw [Thread.evalValueLang.eq_def]
                                    apply LangDirectWp.bind
                                    refine hwpA fun sh1 hm1 ha1 hi1 => ?_
                                    apply LangDirectWp.bind
                                    rw [htrEq]
                                    exact hPost sh1 hm1 ha1 hi1
                                | _ => exact nomatch heval
                        | _ => exact nomatch hinfer
                  | _ => exact nomatch hinfer
              | _ => exact nomatch hinfer
          | _ => exact nomatch hinfer
      | BinOp bop lhs rhs =>
          cases bop with
          | Int iop =>
              dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
              cases hil : inferCoreExprTy fn fuel lhs <;> rw [hil] at hinfer
              · cases hinfer
              · rename_i lty
                cases lty with
                | Int it1 =>
                    cases hir : inferCoreExprTy fn fuel rhs <;> rw [hir] at hinfer
                    · cases hinfer
                    · rename_i rty
                      cases rty with
                      | Int it2 =>
                          dsimp only at hinfer
                          cases hguard : (it2 == it1 && coreIntBinOpAllowed iop it1) <;>
                            rw [hguard] at hinfer
                          · cases hinfer
                          · cases hinfer
                            rw [Bool.and_eq_true] at hguard
                            cases hel : regEvalVal fn rLocs lhs <;> rw [hel] at heval
                            · cases heval
                            · rename_i ltv
                              cases her : regEvalVal fn rLocs rhs <;> rw [her] at heval
                              · cases heval
                              · rename_i rtv
                                obtain ⟨hlty, hlFn⟩ := ih lhs (.Int it1) ltv hil hel
                                obtain ⟨hrty, hrFn⟩ := ih rhs (.Int it2) rtv hir her
                                rcases ltv with ⟨lval, lty'⟩
                                rcases rtv with ⟨rval, rty'⟩
                                dsimp only at hlty hrty; subst hlty hrty
                                cases lval with
                                | Int l =>
                                    cases rval with
                                    | Int r =>
                                        dsimp only at heval
                                        rw [hguard.1] at heval
                                        cases hp : evalPureIntBinOp iop it1 l r <;>
                                          rw [hp] at heval
                                        · cases heval
                                        · cases heval
                                          refine ⟨rfl, fun {sh} hsim => ?_⟩
                                          obtain ⟨⟨hsz1, _⟩, hwpL⟩ := hlFn hsim
                                          obtain ⟨hrepRes, hbinEq⟩ :=
                                            evalBinOpLang_int_eq env hsz1 hguard.2 hp
                                          refine ⟨⟨hsz1, hrepRes⟩, fun hPost => ?_⟩
                                          rw [Thread.evalValueLang.eq_def]
                                          apply LangDirectWp.bind
                                          refine hwpL fun sh1 hm1 ha1 hi1 => ?_
                                          have hsim1 :
                                              LocalSlotSim fn N0 rLocs fr.locals sh1.mem.memory :=
                                            hm1.symm ▸ hsim
                                          obtain ⟨_, hwpR⟩ := hrFn hsim1
                                          apply LangDirectWp.bind
                                          refine hwpR fun sh2 hm2 ha2 hi2 => ?_
                                          apply LangDirectWp.bind
                                          rw [hbinEq]
                                          exact hPost sh2 (hm2.trans hm1)
                                            (ha2.trans ha1) (hi2.trans hi1)
                                    | _ => exact nomatch heval
                                | _ => exact nomatch heval
                      | _ => exact nomatch hinfer
                | _ => exact nomatch hinfer
          | Rel rop =>
              dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
              cases hcmp : (rop == .Cmp) <;> rw [hcmp] at hinfer
              · cases hil : inferCoreExprTy fn fuel lhs <;> rw [hil] at hinfer
                · cases hinfer
                · rename_i lty
                  cases hir : inferCoreExprTy fn fuel rhs <;> rw [hir] at hinfer
                  · cases hinfer
                  · rename_i rty
                    cases hel : regEvalVal fn rLocs lhs <;> rw [hel] at heval
                    · cases heval
                    · rename_i ltv
                      cases her : regEvalVal fn rLocs rhs <;> rw [her] at heval
                      · cases heval
                      · rename_i rtv
                        obtain ⟨hlty, hlFn⟩ := ih lhs lty ltv hil hel
                        obtain ⟨hrty, hrFn⟩ := ih rhs rty rtv hir her
                        rcases ltv with ⟨lval, lty'⟩
                        rcases rtv with ⟨rval, rty'⟩
                        dsimp only at hlty hrty; subst hlty hrty
                        dsimp only at hinfer heval
                        exact evalValueLang_rel_helper pre fr st up env hcmp hlFn hrFn hinfer heval
              · cases hinfer
          | _ => exact nomatch hinfer
      | _ => exact nomatch hinfer

/-! ## 3. Statement Simulation (`storageDeadLang_wp`, `evalStatementLang_wp`) -/

theorem storageDeadLang_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fr : StackFrame (BasicMem X86_64)}
    {sh : SharedMem (BasicMem X86_64)}
    {Post : StackFrame (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (hsim : LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : fr.func = fn)
    {nm : LocalName} {ty : Ty}
    (hty : fn.locals.get nm = some ty)
    (hPost : ∀ sh1,
      sh1.mem.active_accesses = sh.mem.active_accesses →
      sh1.intptrcast = sh.intptrcast →
      PrefixPreserved N0 mm0 sh1.mem.memory →
      LocalSlotSim fn N0 (rLocs.remove nm).2 (fr.locals.remove nm).2 sh1.mem.memory →
      Post { fr with locals := (fr.locals.remove nm).2 } sh1) :
    LangDirectWp Post Amr (fr.storageDeadLang nm).run sh := by
  have hrt := hsim.hScalar nm ty hty
  rcases hrt.2 with ⟨sz, al, hlay, hlayM, _⟩
  have hidx : fr.func.locals.indexAtM nm = .ret ty := by
    unfold SpecMap.indexAtM; rw [hfunc, hty]; rfl
  unfold StackFrame.storageDeadLang
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
  simp only [hidx, hlayM, bind_liftPanic_ret, ExceptT.bindCont,
    LayoutStrategy.expectSize, LayoutStrategy.expectAlign, Pure.pure, ExceptT.pure, ITree.pure]
  cases hr : rLocs.get nm with
  | none =>
      obtain ⟨hfRm, hsim'⟩ := localSlotSim_remove_none hsim hr
      have hrmEq : fr.locals.remove nm = (none, (fr.locals.remove nm).2) :=
        Prod.ext hfRm rfl
      rw [hrmEq]
      exact hPost sh rfl rfl hpre hsim'
  | some optV =>
      obtain ⟨ty', sz', al', ptr, mm', hty', hlayM', hfRm, hde, hpre', hsim'⟩ :=
        localSlotSim_remove_some hsim hpre hr
      rw [hty] at hty'; cases hty'
      rw [hlayM] at hlayM'; injection hlayM' with heq1; injection heq1 with hszE halE
      subst hszE halE
      have hrmEq : fr.locals.remove nm = (some ptr, (fr.locals.remove nm).2) :=
        Prod.ext hfRm rfl
      rw [hrmEq]
      dsimp only [triggerMem, ITree.bind, ExceptT.bindCont]
      exact ⟨mm', hde, hPost _ rfl rfl hpre' hsim'⟩

private theorem storageLiveLang_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fr : StackFrame (BasicMem X86_64)}
    {sh : SharedMem (BasicMem X86_64)}
    {Post : StackFrame (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (hsim : LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : fr.func = fn)
    {nm : LocalName} {ty : Ty}
    (hty : fn.locals.get nm = some ty)
    (hPost : ∀ fLocs' sh2,
      sh2.mem.active_accesses = sh.mem.active_accesses →
      sh2.intptrcast = sh.intptrcast →
      PrefixPreserved N0 mm0 sh2.mem.memory →
      LocalSlotSim fn N0 (rLocs.insertOnly nm (initLocalVal ty)) fLocs' sh2.mem.memory →
      Post { fr with locals := fLocs' } sh2) :
    LangDirectWp Post Amr (fr.storageLiveLang nm).run sh := by
  have hrt := hsim.hScalar nm ty hty
  rcases hrt.2 with ⟨sz, al, hlay, hlayM, _, _, hvs, _⟩
  unfold StackFrame.storageLiveLang
  apply LangDirectWp.bind
  refine storageDeadLang_wp hsim hpre hfunc hty fun sh1 ha1 hi1 hpre1 hsim1 => ?_
  have hidx : fr.func.locals.indexAtM nm = .ret ty := by
    unfold SpecMap.indexAtM; rw [hfunc, hty]; rfl
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Memory.T]
  simp only [hidx, hlayM, bind_liftPanic_ret, ExceptT.bindCont,
    LayoutStrategy.expectSize, LayoutStrategy.expectAlign, Pure.pure, ExceptT.pure, ITree.pure,
    triggerMem]
  refine ⟨hvs, fun addr hal => ?_⟩
  obtain ⟨hpre2, hsim2⟩ := localSlotSim_alloc_fresh hsim1 hpre1 hty hlay hal
  have hsim2' := localSlotSim_congr_rLocs hsim2
    (localKeysSorted_insertOnly hsim.rSorted nm (initLocalVal ty))
    (fun nm' => by
      by_cases hne : nm' = nm
      · subst hne; simp [specMap_get_insertOnly_eq]
      · rw [specMap_get_insertOnly_ne _ hne, specMap_get_insertOnly_ne _ hne,
            specMap_get_remove_ne hsim.rSorted hne])
  exact hPost _ _ ha1 hi1 hpre2 hsim2'

private theorem incNextStmt_wp
    {Post : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (sh : SharedMem (BasicMem X86_64))
    (hPost : Post
      { stack := pre ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
        state := .Enabled, unwind_payloads := up } sh) :
    LangDirectWp Post Amr
      ((do
        let ((), self2) ← liftM <|
          ({ stack := pre ++ [fr], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).mutateCurFrame (m := PanicM) fun fr0 =>
            pure ((), { fr0 with next_stmt := fr0.next_stmt + 1 })
        pure self2 : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))).run
      sh := by
  rw [mutateCurFrame_snoc_panic pre fr .Enabled up _ rfl]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  rw [bind_liftPanic_ret]
  exact hPost

theorem evalStatementLang_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {stR stR' : RegFrameState}
    (pre : List (StackFrame (BasicMem X86_64)))
    (calleeFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {s : Statement}
    (hsim : LocalSlotSim fn N0 stR.locals calleeFr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : calleeFr.func = fn)
    (hwf : CoreStmtWf fn s = true)
    (hreg : regStepStmt fn stR s = some stR') :
    stR'.bb = stR.bb ∧
    stR'.stmtIdx = stR.stmtIdx + 1 ∧
    ∀ {Post : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
      {Amr : Prop},
      (∀ calleeFr' sh2,
        sh2.mem.active_accesses = sh.mem.active_accesses →
        sh2.intptrcast = sh.intptrcast →
        calleeFr'.func = fn →
        calleeFr'.stack_pop_action = calleeFr.stack_pop_action →
        calleeFr'.next_block = calleeFr.next_block →
        calleeFr'.next_stmt = calleeFr.next_stmt + 1 →
        PrefixPreserved N0 mm0 sh2.mem.memory →
        LocalSlotSim fn N0 stR'.locals calleeFr'.locals sh2.mem.memory →
        Post { stack := pre ++ [calleeFr'], state := .Enabled, unwind_payloads := up } sh2) →
      LangDirectWp Post Amr
        ((do
          let self1 ←
            Thread.evalStatementLang
              { stack := pre ++ [calleeFr], state := .Enabled, unwind_payloads := up } env s
          let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
          pure self2 : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))).run
        sh := by
  let th : Thread (BasicMem X86_64) :=
    { stack := pre ++ [calleeFr], state := .Enabled, unwind_payloads := up }
  cases s with
  | StorageLive nm =>
      dsimp only [regStepStmt] at hreg
      cases hty : fn.locals.get nm <;> rw [hty] at hreg
      · cases hreg
      · rename_i ty
        cases hreg
        refine ⟨rfl, rfl, fun hPost => ?_⟩
        apply LangDirectWp.bind
        unfold Thread.evalStatementLang
        apply LangDirectWp.bind
        rw [mutateCurFrame_snoc_lang]
        apply LangDirectWp.bind
        apply LangDirectWp.bind
        refine storageLiveLang_wp hsim hpre hfunc hty fun fLocs' sh2 ha2 hi2 hpre2 hsim2 => ?_
        exact incNextStmt_wp pre _ up sh2 (hPost _ sh2 ha2 hi2 hfunc rfl rfl rfl hpre2 hsim2)
  | StorageDead nm =>
      dsimp only [regStepStmt] at hreg
      cases hty : fn.locals.get nm <;> rw [hty] at hreg
      · cases hreg
      · rename_i ty
        cases hreg
        refine ⟨rfl, rfl, fun hPost => ?_⟩
        apply LangDirectWp.bind
        unfold Thread.evalStatementLang
        apply LangDirectWp.bind
        rw [mutateCurFrame_snoc_lang]
        apply LangDirectWp.bind
        apply LangDirectWp.bind
        refine storageDeadLang_wp hsim hpre hfunc hty fun sh2 ha2 hi2 hpre2 hsim2 => ?_
        exact incNextStmt_wp pre _ up sh2 (hPost _ sh2 ha2 hi2 hfunc rfl rfl rfl hpre2 hsim2)
  | PlaceMention pe =>
      cases pe with
      | Local nm =>
          unfold regStepStmt SpecMap.containsKey at hreg
          cases hty : fn.locals.get nm <;> simp only [hty] at hreg
          · cases hreg
          · rename_i ty
            cases hr : stR.locals.get nm <;> simp only [hr] at hreg
            · cases hreg
            · rename_i optV
              cases hreg
              obtain ⟨_, _, _, _, _, _, _, _, hfGet, _⟩ := hsim.slots nm optV hr
              refine ⟨rfl, rfl, fun hPost => ?_⟩
              apply LangDirectWp.bind
              unfold Thread.evalStatementLang
              apply LangDirectWp.bind
              rw [evalPlaceLang_local_eq pre calleeFr .Enabled up env (hfunc.symm ▸ hty) hfGet]
              exact incNextStmt_wp pre calleeFr up sh
                (hPost _ sh rfl rfl hfunc rfl rfl rfl hpre hsim)
      | _ => exact nomatch hwf
  | Validate pe fn_entry =>
      cases pe with
      | Local nm =>
          dsimp only [regStepStmt] at hreg
          cases hty : fn.locals.get nm <;> rw [hty] at hreg
          · cases hreg
          · rename_i ty
            cases hr : stR.locals.get nm <;> rw [hr] at hreg
            · cases hreg
            · rename_i optV
              cases optV with
              | none => cases hreg
              | some v =>
                  cases hreg
                  obtain ⟨ty', sz, al, k, hk, hty', hlay, hkN, hfGet,
                          hlive, _, _, _, hlen, hdec, hok⟩ := hsim.slots nm (some v) hr
                  rw [hty] at hty'; cases hty'
                  have hrt := hsim.hScalar nm ty hty
                  have hvOk := hok v rfl
                  refine ⟨rfl, rfl, fun hPost => ?_⟩
                  apply LangDirectWp.bind
                  unfold Thread.evalStatementLang
                  apply LangDirectWp.bind
                  rw [evalPlaceLang_local_eq pre calleeFr .Enabled up env
                    (hfunc.symm ▸ hty) hfGet]
                  show LangDirectWp _ _ ((do
                    let val0 ← env.placeLoadLang
                      { ptr := ThinPointer.widen _ none, aligned := true } ty
                    let (val1, self2) ← th.retagValLang env val0 ty fn_entry
                    env.placeStoreLang
                      { ptr := ThinPointer.widen _ none, aligned := true } val1 ty
                    pure self2 : LangStepM (BasicMem X86_64) _)).run sh
                  unfold GlobalEnv.placeLoadLang GlobalEnv.placeStoreLang
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  apply LangDirectWp.bind
                  refine typedLoadLang_wp_of_slot env hk hrt hlay hlive hlen
                    (align_one_isAligned _) hdec hvOk fun nextId1 => ?_
                  apply LangDirectWp.bind
                  rw [retagValLang_of_scalarValOk th env fn_entry hrt hvOk]
                  apply LangDirectWp.bind
                  refine typedStoreLang_wp_of_slot env
                    (sh := { sh with mem := { sh.mem with next_access_id := nextId1 } })
                    hk hrt hlay hlive hlen (align_one_isAligned _) hvOk
                    fun bs nextId2 _ hbsLen hdecBs => ?_
                  obtain ⟨hpre2, hsimUpd⟩ :=
                    localSlotSim_update_bytes hsim hpre hk hr hty hlay hkN hfGet hbsLen hdecBs
                      (fun v' hv' => by cases hv'; exact hvOk)
                  have hsim2 := localSlotSim_congr_rLocs hsimUpd hsim.rSorted
                    (fun nm' => by
                      by_cases hne : nm' = nm
                      · subst hne; rw [specMap_get_insertOnly_eq, hr]
                      · rw [specMap_get_insertOnly_ne _ hne])
                  exact incNextStmt_wp pre calleeFr up _
                    (hPost _ _ rfl rfl hfunc rfl rfl rfl hpre2 hsim2)
      | _ => exact nomatch hwf
  | Deinit pe =>
      cases pe with
      | Local nm =>
          unfold regStepStmt SpecMap.containsKey at hreg
          cases hty : fn.locals.get nm <;> simp only [hty] at hreg
          · cases hreg
          · rename_i ty
            cases hr : stR.locals.get nm <;> simp only [hr] at hreg
            · cases hreg
            · rename_i optV
              cases hreg
              obtain ⟨ty', sz, al, k, hk, hty', hlay, hkN, hfGet,
                      hlive, _, _, _, hlen, _, _⟩ := hsim.slots nm optV hr
              rw [hty] at hty'; cases hty'
              have hrt := hsim.hScalar nm ty hty
              rcases hrt.2 with ⟨sz', al', hlay', hlayM, _, _, _, _, _, _, hdecU⟩
              rw [hlay] at hlay'; injection hlay' with hls; cases hls
              refine ⟨rfl, rfl, fun hPost => ?_⟩
              apply LangDirectWp.bind
              unfold Thread.evalStatementLang
              apply LangDirectWp.bind
              rw [evalPlaceLang_local_eq pre calleeFr .Enabled up env (hfunc.symm ▸ hty) hfGet]
              show LangDirectWp _ _ ((do
                if !true then throwUb _
                let lay ← liftM (ty.layout X86_64)
                let sz0 ← liftM (lay.expectSize "WF ensures deinits are sized")
                deinitLang _ sz0 Align.ONE
                pure th : LangStepM (BasicMem X86_64) _)).run sh
              dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlayM,
                bind_liftPanic_ret, ExceptT.bindCont, LayoutStrategy.expectSize,
                Pure.pure, ExceptT.pure, ITree.pure, deinitLang, triggerMem]
              have hrepLen :
                  (List.replicate sz.bytesNat (AbstractByte.Uninit (Prov := BasicProv))).length =
                  sz.raw := List.length_replicate ..
              refine ⟨_, basicMem_memStore_at_slot hk hrepLen hlive hlen (align_one_isAligned _),
                fun _ => rfl, ?_⟩
              obtain ⟨hpre2, hsim2⟩ :=
                localSlotSim_update_bytes hsim hpre hk hr hty hlay hkN hfGet hrepLen hdecU
                  (fun v hv => scalarValOk_of_initLocalVal hrt hv)
              exact incNextStmt_wp pre calleeFr up _
                (hPost _ _ rfl rfl hfunc rfl rfl rfl hpre2 hsim2)
      | _ => exact nomatch hwf
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [CoreStmtWf] at hwf
          unfold regStepStmt SpecMap.containsKey at hreg
          cases hty : fn.locals.get nm <;> simp only [hty, Bind.bind, Option.bind] at hwf hreg
          · cases hwf
          · rename_i dstTy
            cases hinfer : inferCoreExprTy fn 32 rhs <;> rw [hinfer] at hwf
            · cases hwf
            · rename_i rhsTy
              cases hr : stR.locals.get nm <;>
                simp only [hr, Option.isSome_none, Option.isSome_some,
                  Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hreg
              · cases hreg
              · rename_i oldOptV
                cases heval : regEvalVal fn stR.locals rhs <;> rw [heval] at hreg
                · cases hreg
                · rename_i tv
                  dsimp only at hreg
                  cases hneTy : (tv.ty != dstTy) <;> rw [hneTy] at hreg
                  · cases hreg
                    obtain ⟨ty', sz, al, k, hk, hty', hlay, hkN, hfGet,
                            hlive, _, _, _, hlen, _, _⟩ := hsim.slots nm oldOptV hr
                    rw [hty] at hty'; cases hty'
                    have hrt := hsim.hScalar nm dstTy hty
                    have htvTyEq : tv.ty = dstTy :=
                      (ty_beq_right_of_scalarRoundTrip hrt)
                        (by unfold bne at hneTy; cases h : (tv.ty == dstTy) <;>
                              rw [h] at hneTy <;> first | rfl | cases hneTy)
                    obtain ⟨_, hvalFn⟩ :=
                      evalValueLang_wp pre calleeFr .Enabled up env hfunc 32 rhs rhsTy tv
                        hinfer heval
                    obtain ⟨hwfVal, hwpVal⟩ := hvalFn hsim
                    rw [htvTyEq] at hwfVal
                    have hvOk : ScalarValOk dstTy tv.val := scalarValOk_of_evalValWf hrt hwfVal
                    refine ⟨rfl, rfl, fun hPost => ?_⟩
                    apply LangDirectWp.bind
                    unfold Thread.evalStatementLang
                    apply LangDirectWp.bind
                    rw [evalPlaceLang_local_eq pre calleeFr .Enabled up env
                      (hfunc.symm ▸ hty) hfGet]
                    apply LangDirectWp.bind
                    refine hwpVal fun sh1 hm1 ha1 hi1 => ?_
                    show LangDirectWp _ _ ((do
                      env.placeStoreLang
                        { ptr := ThinPointer.widen _ none, aligned := true } tv.val dstTy
                      pure th : LangStepM (BasicMem X86_64) _)).run sh1
                    unfold GlobalEnv.placeStoreLang
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    apply LangDirectWp.bind
                    have hk1 : k < sh1.mem.memory.allocations.length := hm1.symm ▸ hk
                    have hlive1 : (sh1.mem.memory.allocations[k]'hk1).live = true := by
                      simp only [hm1]; exact hlive
                    have hlen1 : (sh1.mem.memory.allocations[k]'hk1).data.length = sz.raw := by
                      simp only [hm1]; exact hlen
                    have haddr1 : (sh1.mem.memory.allocations[k]'hk1).addr =
                        (sh.mem.memory.allocations[k]'hk).addr := by
                      simp only [hm1]
                    rw [← haddr1]
                    refine typedStoreLang_wp_of_slot env (sh := sh1) hk1 hrt hlay hlive1 hlen1
                      (align_one_isAligned _) hvOk fun bs nextId2 _ hbsLen hdecBs => ?_
                    have hsim1 : LocalSlotSim fn N0 stR.locals calleeFr.locals sh1.mem.memory :=
                      hm1.symm ▸ hsim
                    have hpre1 : PrefixPreserved N0 mm0 sh1.mem.memory := hm1.symm ▸ hpre
                    have hfGet1 : calleeFr.locals.get nm =
                        some ⟨(sh1.mem.memory.allocations[k]'hk1).addr,
                              some (⟨Int.ofNat k⟩, ())⟩ := by
                      rw [haddr1]; exact hfGet
                    obtain ⟨hpre2, hsim2⟩ :=
                      localSlotSim_update_bytes hsim1 hpre1 hk1 hr hty hlay hkN hfGet1
                        hbsLen hdecBs (fun v' hv' => by cases hv'; exact hvOk)
                    exact incNextStmt_wp pre calleeFr up _
                      (hPost _ _ ha1 hi1 hfunc rfl rfl rfl hpre2 hsim2)
                  · cases hreg
      | _ => exact nomatch hwf
  | _ => exact nomatch hwf


end

end LeanQbe.T.Frontend.MiniRustSpec
