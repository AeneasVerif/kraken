/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.AeneasToRegBase

/-!
# `AeneasMachineCallWp → RegFuncWp` Equivalence (`MiniRustSpec.AeneasToReg`)

Proves backwards adequacy from unmodified AeneasBelt `MiniRust.Machine.step` /
`MiniRust.Machine.createFrame` (`AeneasMachineCallWp`) to promoted-local `RegFuncWp`
for `PureLocalScalarFn` functions (`<= std3`, complete total-correctness proof).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Tup Sym)

public section

/-! ## 1. Scalar Expression Simulation Under `RunLangWp` -/

private theorem evalBinOpLang_int_sim (env : GlobalEnv (BasicMem X86_64))
    (iop : IntBinOp) (it1 : IntType) (l r : Int)
    (hsz : it1.size.raw = 1 ∨ it1.size.raw = 2 ∨ it1.size.raw = 4 ∨ it1.size.raw = 8)
    (halw : coreIntBinOpAllowed iop it1 = true) :
    (∃ res, evalPureIntBinOp iop it1 l r = some res ∧
      it1.canRepresent res = true ∧
      (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, .Int it1)).run =
        .ret (.ok (.Int res, .Int it1))) ∨
    (∃ msg,
      (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, .Int it1)).run =
        .ret (.error (.Ub msg))) := by
  cases iop <;> dsimp only [coreIntBinOpAllowed] at halw <;> try (cases halw; done)
  · exact Or.inl ⟨it1.bringInBounds (l + r), rfl,
      canRepresent_bringInBounds it1 (l + r) hsz, rfl⟩
  · by_cases hc : it1.canRepresent (l + r) = true
    · refine Or.inl ⟨l + r, by dsimp only [evalPureIntBinOp]; rw [hc]; simp only [↓reduceIte],
        hc, ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change ITree.ret
        (Except.ok (Value.Int (it1.bringInBounds (l + r)), MiniRust.Ty.Int it1)) = _
      rw [bringInBounds_of_canRepresent hc]
    · have hcf : it1.canRepresent (l + r) = false := Bool.not_eq_true _ ▸ hc
      refine Or.inr ⟨"overflow in unchecked add", ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hcf, Bool.not_false, ↓reduceIte]; rfl
  · exact Or.inl ⟨it1.bringInBounds (l - r), rfl,
      canRepresent_bringInBounds it1 (l - r) hsz, rfl⟩
  · by_cases hc : it1.canRepresent (l - r) = true
    · refine Or.inl ⟨l - r, by dsimp only [evalPureIntBinOp]; rw [hc]; simp only [↓reduceIte],
        hc, ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change ITree.ret
        (Except.ok (Value.Int (it1.bringInBounds (l - r)), MiniRust.Ty.Int it1)) = _
      rw [bringInBounds_of_canRepresent hc]
    · have hcf : it1.canRepresent (l - r) = false := Bool.not_eq_true _ ▸ hc
      refine Or.inr ⟨"overflow in unchecked sub", ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hcf, Bool.not_false, ↓reduceIte]; rfl
  · exact Or.inl ⟨it1.bringInBounds (l * r), rfl,
      canRepresent_bringInBounds it1 (l * r) hsz, rfl⟩
  · by_cases hc : it1.canRepresent (l * r) = true
    · refine Or.inl ⟨l * r, by dsimp only [evalPureIntBinOp]; rw [hc]; simp only [↓reduceIte],
        hc, ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change ITree.ret
        (Except.ok (Value.Int (it1.bringInBounds (l * r)), MiniRust.Ty.Int it1)) = _
      rw [bringInBounds_of_canRepresent hc]
    · have hcf : it1.canRepresent (l * r) = false := Bool.not_eq_true _ ▸ hc
      refine Or.inr ⟨"overflow in unchecked mul", ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hcf, Bool.not_false, ↓reduceIte]; rfl
  · by_cases hr0 : (r == 0) = true
    · refine Or.inr ⟨"division by zero", ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hr0, ↓reduceIte]; rfl
    · have hr0f : (r == 0) = false := Bool.not_eq_true _ ▸ hr0
      by_cases hc : it1.canRepresent (SpecInt.tdiv l r) = true
      · refine Or.inl ⟨SpecInt.tdiv l r, ?_, hc, ?_⟩
        · dsimp only [evalPureIntBinOp]; rw [hr0f, hc]; simp only [Bool.false_eq_true, ↓reduceIte]
        · unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
          simp only [hr0f, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change ITree.ret (Except.ok
            (Value.Int (it1.bringInBounds (SpecInt.tdiv l r)), MiniRust.Ty.Int it1)) = _
          rw [bringInBounds_of_canRepresent hc]
      · have hcf : it1.canRepresent (SpecInt.tdiv l r) = false := Bool.not_eq_true _ ▸ hc
        refine Or.inr ⟨"overflow in division", ?_⟩
        unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
        simp only [hr0f, hcf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · by_cases hr0 : (r == 0) = true
    · refine Or.inr ⟨"division by zero", ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hr0, ↓reduceIte]; rfl
    · have hr0f : (r == 0) = false := Bool.not_eq_true _ ▸ hr0
      by_cases hc : it1.canRepresent (SpecInt.tdiv l r) = true
      · by_cases hm0 : (SpecInt.tmod l r != 0) = true
        · refine Or.inr ⟨"non-zero remainder in exact division", ?_⟩
          unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
          simp only [hr0f, hc, hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hm0f : (SpecInt.tmod l r != 0) = false := Bool.not_eq_true _ ▸ hm0
          refine Or.inl ⟨SpecInt.tdiv l r, ?_, hc, ?_⟩
          · dsimp only [evalPureIntBinOp]
            rw [hr0f, hc, hm0f]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          · unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
            simp only [hr0f, hc, hm0f, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            change ITree.ret (Except.ok
              (Value.Int (it1.bringInBounds (SpecInt.tdiv l r)), MiniRust.Ty.Int it1)) = _
            rw [bringInBounds_of_canRepresent hc]
      · have hcf : it1.canRepresent (SpecInt.tdiv l r) = false := Bool.not_eq_true _ ▸ hc
        refine Or.inr ⟨"overflow in division", ?_⟩
        unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
        simp only [hr0f, hcf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · by_cases hr0 : (r == 0) = true
    · refine Or.inr ⟨"modulus of remainder is zero", ?_⟩
      unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
      simp only [hr0, ↓reduceIte]; rfl
    · have hr0f : (r == 0) = false := Bool.not_eq_true _ ▸ hr0
      by_cases hc : it1.canRepresent (SpecInt.tdiv l r) = true
      · refine Or.inl ⟨it1.bringInBounds (SpecInt.tmod l r), ?_,
          canRepresent_bringInBounds it1 _ hsz, ?_⟩
        · dsimp only [evalPureIntBinOp]; rw [hr0f, hc]; simp only [Bool.false_eq_true, ↓reduceIte]
        · unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
          simp only [hr0f, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hcf : it1.canRepresent (SpecInt.tdiv l r) = false := Bool.not_eq_true _ ▸ hc
        refine Or.inr ⟨"overflow in remainder", ?_⟩
        unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
        simp only [hr0f, hcf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem evalTransmute_bool_int1 (env : GlobalEnv (BasicMem X86_64))
    (sg : Signedness) (b : Bool) :
    let dst1 : IntType := ⟨sg, ⟨1⟩⟩
    dst1.canRepresent (if b then 1 else 0) = true ∧
    (env.evalUnOpLang (.Cast (.Transmute (.Int dst1))) (.Bool b, .Bool)).run =
      .ret (.ok (.Int (if b then 1 else 0), .Int dst1)) := by
  intro dst1
  have hrepB : dst1.canRepresent (if b then 1 else 0) = true := by
    cases sg <;> cases b <;> rfl
  refine ⟨hrepB, ?_⟩
  unfold GlobalEnv.evalUnOpLang GlobalEnv.evalCastOpLang GlobalEnv.transmuteLang
  have hlayB : MiniRust.Ty.Bool.layout X86_64 = .ret (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hlayD : (MiniRust.Ty.Int dst1).layout X86_64 = .ret (.Sized ⟨1⟩ ⟨0⟩) := by
    unfold MiniRust.Ty.layout IntType.align
    have hf : Align.fromBytes (Size.mk 1).bytes = some ⟨0⟩ := by decide
    dsimp only [dst1]; rw [hf]; rfl
  have hencB : MiniRust.Ty.Bool.encode X86_64 (Prov := BasicProv) (.Bool b) =
      .ret [.Init (if b then 1 else 0) none] := by
    rw [MiniRust.Ty.encode.eq_def]; rfl
  have hdecD :
      (@MiniRust.Ty.decode X86_64 inferInstance BasicProv instBEqOfDecidableEq (.Int dst1)
        [.Init (if b then 1 else 0) none]).run =
      .ret (some (.Int (if b then 1 else 0))) := by
    cases sg <;> cases b <;> (rw [MiniRust.Ty.decode.eq_def]; rfl)
  have hchkD : (env.checkValue (.Int (if b then 1 else 0)) (.Int dst1)).run =
      .ret (.ok ()) := by
    rw [GlobalEnv.checkValue.eq_def]; dsimp only [ensureElseUb]; rw [hrepB]; rfl
  have hderD : (env.checkValueDerefLang (.Int (if b then 1 else 0)) (.Int dst1)).run =
      .ret (.ok ()) := by
    rw [GlobalEnv.checkValueDerefLang.eq_def]; rfl
  dsimp only [Memory.T, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  rw [hlayB, bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont]
  rw [hlayD, bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont, LayoutStrategy.expectSize, Pure.pure, ITree.pure]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont, LayoutStrategy.expectSize, Pure.pure, ITree.pure]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont]
  have hne1 : ((Size.mk 1 != Size.mk 1) = false) := rfl
  have heq1 : ((Size.mk 1 == Size.mk 1) = true) := rfl
  simp only [hne1, Bool.false_eq_true, ↓reduceIte]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont, LayoutStrategy.expectSize, Pure.pure, ITree.pure]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont, LayoutStrategy.expectSize, Pure.pure, ITree.pure]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont, assertM]
  simp only [heq1, ↓reduceIte, Pure.pure, ITree.pure]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont]
  rw [hencB, bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont]
  rw [hdecD, bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont]
  change ITree.bind
    (ITree.bind (ITree.liftPanic (env.checkValue (.Int (if b then 1 else 0)) (.Int dst1)).run) _)
    _ = _
  rw [hchkD]
  dsimp only [ITree.liftPanic, ITree.bind, ExceptT.bindCont]
  have hderD' : env.checkValueDerefLang (.Int (if b then 1 else 0)) (.Int dst1) =
      ITree.ret (.ok ()) := hderD
  rw [hderD']; rfl

/-- Evaluate a binary `ValueExpr.BinOp` under `RunLangWp` given the subexpression IH. -/
private theorem runLangWp_evalBinOpLang
    {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState}
    {fuel : Nat} {bop : BinOp} {lhs rhs : ValueExpr} {ty : Ty}
    {shared : SharedMem (BasicMem X86_64)}
    {pool : SchedulerPool (BasicMem X86_64)}
    {f : (Value BasicProv × Ty) × Thread (BasicMem X86_64) →
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (ih : ∀ (e : ValueExpr) (ty : Ty)
      (shared : SharedMem (BasicMem X86_64))
      (pool : SchedulerPool (BasicMem X86_64))
      (f : (Value BasicProv × Ty) × Thread (BasicMem X86_64) →
        LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))),
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared.mem.memory →
      shared.mem.active_accesses = [] →
      PoolSingle pool →
      pool.threads = [th] →
      inferCoreExprTy pf.fn fuel e = some ty →
      RunLangWp P Amr (th.evalValueLang env e >>= f) shared pool →
      ∃ tv shared' pool',
        regEvalVal pf.fn stR.locals e = some tv ∧
        tv.ty = ty ∧
        ExprValWf ty tv.val ∧
        shared'.mem.memory = shared.mem.memory ∧
        shared'.mem.active_accesses = [] ∧
        PoolSingle pool' ∧
        pool'.threads = [th] ∧
        RunLangWp P Amr (f ((tv.val, ty), th)) shared' pool')
    (hfm : FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared.mem.memory)
    (hact : shared.mem.active_accesses = [])
    (hpool : PoolSingle pool)
    (hthreads : pool.threads =
      [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
         state := .Enabled, unwind_payloads := [] }])
    (hty : inferCoreExprTy pf.fn (fuel + 1) (.BinOp bop lhs rhs) = some ty)
    (hwp :
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      RunLangWp P Amr (th.evalValueLang env (.BinOp bop lhs rhs) >>= f) shared pool) :
    let th : Thread (BasicMem X86_64) :=
      { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
        state := .Enabled, unwind_payloads := [] }
    ∃ tv shared' pool',
      regEvalVal pf.fn stR.locals (.BinOp bop lhs rhs) = some tv ∧
      tv.ty = ty ∧
      ExprValWf ty tv.val ∧
      shared'.mem.memory = shared.mem.memory ∧
      shared'.mem.active_accesses = [] ∧
      PoolSingle pool' ∧
      pool'.threads = [th] ∧
      RunLangWp P Amr (f ((tv.val, ty), th)) shared' pool' := by
  intro th
  dsimp only at hwp
  cases bop with
  | Int iop =>
      dsimp only [inferCoreExprTy] at hty
      cases hlTy : inferCoreExprTy pf.fn fuel lhs <;> rw [hlTy] at hty
      · cases hty
      · rename_i lty
        cases lty <;> try (cases hty; done)
        rename_i it1
        dsimp only [Bind.bind, Option.bind] at hty
        cases hrTy : inferCoreExprTy pf.fn fuel rhs <;> rw [hrTy] at hty
        · cases hty
        · rename_i rty
          cases rty <;> try (cases hty; done)
          rename_i it2
          dsimp only at hty
          cases hcond : (it2 == it1 && coreIntBinOpAllowed iop it1) <;> rw [hcond] at hty
          · cases hty
          · simp only [↓reduceIte, Option.some.injEq] at hty; subst hty
            rw [Bool.and_eq_true] at hcond
            have hitEq : it2 = it1 := (intType_beq_iff it2 it1).mp hcond.1
            subst hitEq
            dsimp only [Thread.evalValueLang] at hwp
            simp only [bind_assoc] at hwp
            obtain ⟨lv, shared1, pool1, hregL, hlvTy, hwfL, hmem1, hact1,
              hpool1, hth1, hwp1⟩ :=
              ih lhs (.Int it2) shared pool _ hfm hact hpool hthreads hlTy hwp
            have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals stR.locals
                shared1.mem.memory := by rw [hmem1]; exact hfm
            obtain ⟨rv, shared2, pool2, hregR, hrvTy, hwfR, hmem2, hact2,
              hpool2, hth2, hwp2⟩ :=
              ih rhs (.Int it2) shared1 pool1 _ hfm1 hact1 hpool1 hth1 hrTy hwp1
            rcases lv with ⟨lval, lty'⟩; rcases rv with ⟨rval, rty'⟩
            dsimp only at hlvTy hrvTy hwfL hwfR
            subst hlvTy hrvTy
            cases lval with
            | Int l =>
                cases rval with
                | Int r =>
                    have hsz := hwfL.1
                    have hitSelf : (it2 == it2) = true :=
                      (intType_beq_iff it2 it2).mpr rfl
                    rcases evalBinOpLang_int_sim env iop it2 l r hsz hcond.2 with
                      ⟨res, hpureOp, hrepRes, hlangOp⟩ | ⟨msg, hubOp⟩
                    · have hwp3 := runLangWp_bind_ok hlangOp hwp2
                      have hwp4 := runLangWp_bind_ok rfl hwp3
                      refine ⟨⟨.Int res, .Int it2⟩, shared2, pool2, ?_, rfl,
                        ⟨hsz, hrepRes⟩, hmem2.trans hmem1, hact2, hpool2, hth2, hwp4⟩
                      dsimp only [regEvalVal]
                      rw [hregL, hregR]
                      dsimp only [Bind.bind, Option.bind]
                      rw [hitSelf]
                      simp only [↓reduceIte]
                      rw [hpureOp]
                    · exact False.elim (runLangWp_bind_ub hubOp hwp2)
                | _ => exact False.elim hwfR
            | _ => exact False.elim hwfL
  | Rel rop =>
      dsimp only [inferCoreExprTy] at hty
      cases hcmp : (rop == .Cmp) <;> rw [hcmp] at hty
      · simp only [Bool.false_eq_true, ↓reduceIte] at hty
        cases hlTy : inferCoreExprTy pf.fn fuel lhs <;> rw [hlTy] at hty
        · cases hty
        · rename_i lty
          dsimp only [Bind.bind, Option.bind] at hty
          cases hrTy : inferCoreExprTy pf.fn fuel rhs <;> rw [hrTy] at hty
          · cases hty
          · rename_i rty
            dsimp only at hty
            cases lty <;> cases rty <;> try (cases hty; done)
            case Int.Int it1 it2 =>
              dsimp only at hty
              cases hit : (it2 == it1) <;> rw [hit] at hty
              · cases hty
              · simp only [↓reduceIte, Option.some.injEq] at hty; subst hty
                have hitEq : it2 = it1 := (intType_beq_iff it2 it1).mp hit
                subst hitEq
                dsimp only [Thread.evalValueLang] at hwp
                simp only [bind_assoc] at hwp
                obtain ⟨lv, shared1, pool1, hregL, hlvTy, hwfL, hmem1, hact1,
                  hpool1, hth1, hwp1⟩ :=
                  ih lhs (.Int it2) shared pool _ hfm hact hpool hthreads hlTy hwp
                have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals stR.locals
                    shared1.mem.memory := by rw [hmem1]; exact hfm
                obtain ⟨rv, shared2, pool2, hregR, hrvTy, hwfR, hmem2, hact2,
                  hpool2, hth2, hwp2⟩ :=
                  ih rhs (.Int it2) shared1 pool1 _ hfm1 hact1 hpool1 hth1 hrTy hwp1
                rcases lv with ⟨lval, lty'⟩; rcases rv with ⟨rval, rty'⟩
                dsimp only at hlvTy hrvTy hwfL hwfR; subst hlvTy hrvTy
                cases lval with
                | Int l =>
                    cases rval with
                    | Int r =>
                        obtain ⟨b, hpureRel, hlangRel⟩ := evalRelOp_compare_int l r hcmp
                        have hlang : (env.evalBinOpLang (.Rel rop) (.Int l, .Int it2)
                            (.Int r, .Int it2)).run =
                            .ret (.ok (.Bool b, .Bool)) := by
                          unfold GlobalEnv.evalBinOpLang
                          dsimp only [Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run,
                            Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.bind, ITree.pure]
                          rw [hlangRel]
                        have hwp3 := runLangWp_bind_ok hlang hwp2
                        have hwp4 := runLangWp_bind_ok rfl hwp3
                        refine ⟨⟨.Bool b, .Bool⟩, shared2, pool2, ?_, rfl, trivial,
                          hmem2.trans hmem1, hact2, hpool2, hth2, hwp4⟩
                        dsimp only [regEvalVal]
                        rw [hregL, hregR]
                        dsimp only [Bind.bind, Option.bind]
                        rw [hit]
                        simp only [↓reduceIte]
                        rw [hpureRel]
                    | _ => exact False.elim hwfR
                | _ => exact False.elim hwfL
            case Ptr.Ptr pt1 pt2 =>
              dsimp only at hty
              cases hpt : (pt1 == .Raw .None && pt2 == .Raw .None) <;> rw [hpt] at hty
              · cases hty
              · simp only [↓reduceIte, Option.some.injEq] at hty; subst hty
                rw [Bool.and_eq_true] at hpt
                have hpt1 : pt1 = .Raw .None := ptrType_beq_raw_none hpt.1
                have hpt2 : pt2 = .Raw .None := ptrType_beq_raw_none hpt.2
                subst hpt1 hpt2
                have hrawSelf : (PtrType.Raw .None == PtrType.Raw .None) = true := rfl
                dsimp only [Thread.evalValueLang] at hwp
                simp only [bind_assoc] at hwp
                obtain ⟨lv, shared1, pool1, hregL, hlvTy, hwfL, hmem1, hact1,
                  hpool1, hth1, hwp1⟩ :=
                  ih lhs (.Ptr (.Raw .None)) shared pool _ hfm hact hpool hthreads hlTy hwp
                have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals stR.locals
                    shared1.mem.memory := by rw [hmem1]; exact hfm
                obtain ⟨rv, shared2, pool2, hregR, hrvTy, hwfR, hmem2, hact2,
                  hpool2, hth2, hwp2⟩ :=
                  ih rhs (.Ptr (.Raw .None)) shared1 pool1 _ hfm1 hact1 hpool1 hth1 hrTy hwp1
                rcases lv with ⟨lval, lty'⟩; rcases rv with ⟨rval, rty'⟩
                dsimp only at hlvTy hrvTy hwfL hwfR; subst hlvTy hrvTy
                cases lval with
                | Ptr lp =>
                    cases rval with
                    | Ptr rp =>
                        obtain ⟨b, hpureRel, hlangRel⟩ :=
                          evalRelOp_compare_int lp.thin_pointer.addr rp.thin_pointer.addr hcmp
                        have hcmpPtr : GlobalEnv.comparePtr lp rp =
                            .ret (compare lp.thin_pointer.addr rp.thin_pointer.addr) := by
                          unfold GlobalEnv.comparePtr
                          rw [hwfL.1, hwfR.1]
                          dsimp only [Pure.pure, ITree.pure, Bind.bind, ITree.bind]
                          cases compare lp.thin_pointer.addr rp.thin_pointer.addr <;> rfl
                        have hlang : (env.evalBinOpLang (.Rel rop)
                            (.Ptr lp, .Ptr (.Raw .None))
                            (.Ptr rp, .Ptr (.Raw .None))).run =
                            .ret (.ok (.Bool b, .Bool)) := by
                          unfold GlobalEnv.evalBinOpLang
                          dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
                          rw [hcmpPtr, bind_liftPanic_lang_ret]
                          dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure,
                            ExceptT.mk, ExceptT.run]
                          rw [hlangRel]; rfl
                        have hwp3 := runLangWp_bind_ok hlang hwp2
                        have hwp4 := runLangWp_bind_ok rfl hwp3
                        refine ⟨⟨.Bool b, .Bool⟩, shared2, pool2, ?_, rfl, trivial,
                          hmem2.trans hmem1, hact2, hpool2, hth2, hwp4⟩
                        dsimp only [regEvalVal]
                        rw [hregL, hregR]
                        dsimp only [Bind.bind, Option.bind]
                        rw [hrawSelf, hwfL.1, hwfR.1]
                        simp only [Option.isNone_none, Bool.and_self, ↓reduceIte]
                        rw [hpureRel]
                    | _ => exact False.elim hwfR
                | _ => exact False.elim hwfL
      · cases hty
  | _ => cases hty

/-- Evaluate any `inferCoreExprTy`-typed `ValueExpr` under `RunLangWp`, matching `regEvalVal`. -/
private theorem runLangWp_evalValueLang
    {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState}
    (hpure : PureLocalScalarFn pf)
    (hfn : calleeFr.func = pf.fn) :
    ∀ (fuel : Nat) (e : ValueExpr) (ty : Ty)
      (shared : SharedMem (BasicMem X86_64))
      (pool : SchedulerPool (BasicMem X86_64))
      (f : (Value BasicProv × Ty) × Thread (BasicMem X86_64) →
        LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))),
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared.mem.memory →
      shared.mem.active_accesses = [] →
      PoolSingle pool →
      pool.threads = [th] →
      inferCoreExprTy pf.fn fuel e = some ty →
      RunLangWp P Amr (th.evalValueLang env e >>= f) shared pool →
      ∃ tv shared' pool',
        regEvalVal pf.fn stR.locals e = some tv ∧
        tv.ty = ty ∧
        ExprValWf ty tv.val ∧
        shared'.mem.memory = shared.mem.memory ∧
        shared'.mem.active_accesses = [] ∧
        PoolSingle pool' ∧
        pool'.threads = [th] ∧
        RunLangWp P Amr (f ((tv.val, ty), th)) shared' pool' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hty; cases hty
  | succ fuel ih =>
      intro e ty shared pool f th hfm hact hpool hthreads hty hwp
      cases e with
      | Constant c cty =>
          cases c <;> cases cty <;> try (cases hty; done)
          case Int.Int i it =>
            dsimp only [inferCoreExprTy] at hty
            cases hcond : ((STy.ofTy (.Int it)).isSome && it.canRepresent i) <;>
              rw [hcond] at hty
            · cases hty
            · simp only [↓reduceIte, Option.some.injEq] at hty; subst hty
              rw [Bool.and_eq_true] at hcond
              have hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨
                  it.size.raw = 4 ∨ it.size.raw = 8 := by
                unfold STy.ofTy at hcond
                split at hcond
                · exact Or.inl ‹_›
                · split at hcond
                  · exact Or.inr (Or.inl ‹_›)
                  · split at hcond
                    · exact Or.inr (Or.inr (Or.inl ‹_›))
                    · split at hcond
                      · exact Or.inr (Or.inr (Or.inr ‹_›))
                      · cases hcond.1
              have heval : (th.evalValueLang env (.Constant (.Int i) (.Int it))).run =
                  .ret (.ok ((.Int i, .Int it), th)) := rfl
              refine ⟨⟨.Int i, .Int it⟩, shared, pool, ?_, rfl, ⟨hsz, hcond.2⟩,
                rfl, hact, hpool, hthreads, runLangWp_bind_ok heval hwp⟩
              dsimp only [regEvalVal]; rw [hcond.2]; simp only [↓reduceIte]
          case Bool.Bool b =>
            dsimp only [inferCoreExprTy] at hty
            injection hty with hty; subst hty
            have heval : (th.evalValueLang env (.Constant (.Bool b) .Bool)).run =
                .ret (.ok ((.Bool b, .Bool), th)) := rfl
            exact ⟨⟨.Bool b, .Bool⟩, shared, pool, rfl, rfl, trivial,
              rfl, hact, hpool, hthreads, runLangWp_bind_ok heval hwp⟩
          case PointerWithoutProvenance.Ptr addr pt =>
            dsimp only [inferCoreExprTy] at hty
            cases hcond : (pt == .Raw .None &&
                SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8)) <;> rw [hcond] at hty
            · cases hty
            · simp only [↓reduceIte, Option.some.injEq] at hty; subst hty
              rw [Bool.and_eq_true] at hcond
              have hpt : pt = .Raw .None := ptrType_beq_raw_none hcond.1
              subst hpt
              have hrawSelf : (PtrType.Raw .None == PtrType.Raw .None) = true := rfl
              have heval : (th.evalValueLang env
                  (.Constant (.PointerWithoutProvenance addr) (.Ptr (.Raw .None)))).run =
                  .ret (.ok ((.Ptr ⟨⟨addr, none⟩, none⟩, .Ptr (.Raw .None)), th)) := rfl
              refine ⟨⟨.Ptr ⟨⟨addr, none⟩, none⟩, .Ptr (.Raw .None)⟩, shared, pool,
                ?_, rfl, ⟨rfl, hcond.2⟩, rfl, hact, hpool, hthreads,
                runLangWp_bind_ok heval hwp⟩
              dsimp only [regEvalVal]; rw [hrawSelf, hcond.2]; rfl
      | Tuple es tty =>
          cases es with
          | cons _ _ => cases hty
          | nil =>
              dsimp only [inferCoreExprTy] at hty
              cases hu : (tty == MiniRust.unitTy) <;> rw [hu] at hty
              · cases hty
              · simp only [↓reduceIte, Option.some.injEq] at hty; subst hty
                have huEq := ty_beq_eq_of_scalarRoundTrip scalarRoundTrip_unit hu
                subst huEq
                have heval : (th.evalValueLang env (.Tuple [] MiniRust.unitTy)).run =
                    .ret (.ok ((MiniRust.unitValue, MiniRust.unitTy), th)) := rfl
                refine ⟨⟨MiniRust.unitValue, MiniRust.unitTy⟩, shared, pool, ?_, rfl, rfl,
                  rfl, hact, hpool, hthreads, runLangWp_bind_ok heval hwp⟩
                dsimp only [regEvalVal]; rw [hu]; simp only [↓reduceIte]
      | Load pe =>
          cases pe with
          | Local nm =>
              dsimp only [inferCoreExprTy] at hty
              have hrt := hpure.2.2.2.2.2 nm ty hty
              have ⟨_, sz, _, hlay?, hlay, _, _, _⟩ := hrt
              dsimp only [Thread.evalValueLang] at hwp
              rw [bind_assoc] at hwp
              have hmNm := frameMemSim_map hfm nm
              have hcurTh : th.curFrame = .ret calleeFr := rfl
              cases hrNm : stR.locals.get nm <;> rw [hrNm] at hmNm
              · have hplaceUb : (th.evalPlaceLang env (.Local nm)).run =
                    .ret (.error (.Ub "access to a dead local")) := by
                  dsimp only [Thread.evalPlaceLang, Bind.bind, ExceptT.bind, ExceptT.mk,
                    ExceptT.run]
                  rw [hcurTh, bind_liftPanic_lang_ret]
                  dsimp only [ExceptT.bindCont]
                  rw [hfn, specMap_indexAtM_of_get hty, bind_liftPanic_lang_ret]
                  dsimp only [ExceptT.bindCont]
                  rw [hmNm]; rfl
                exact False.elim (runLangWp_bind_ub hplaceUb hwp)
              · rename_i optV
                obtain ⟨ty0, idx, _, sz0, _, k, hk, hty0, _, hlay0, _, hcGet, haddr,
                  hlive, _, _, hlen, hdec, hok⟩ := hmNm
                rw [hty] at hty0; injection hty0 with hte; subst ty0
                rw [hlay?] at hlay0; injection hlay0 with hle
                injection hle with hse _; subst sz0
                let ptr : ThinPointer BasicProv := ⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩
                have hplaceOk : (th.evalPlaceLang env (.Local nm)).run =
                    .ret (.ok (({ ptr := ptr.widen none, aligned := true }, ty), th)) := by
                  dsimp only [Thread.evalPlaceLang, Bind.bind, ExceptT.bind, ExceptT.mk,
                    ExceptT.run]
                  rw [hcurTh, bind_liftPanic_lang_ret]
                  dsimp only [ExceptT.bindCont]
                  rw [hfn, specMap_indexAtM_of_get hty, bind_liftPanic_lang_ret]
                  dsimp only [ExceptT.bindCont]
                  rw [hcGet]; rfl
                have hwp1 := runLangWp_bind_ok hplaceOk hwp
                dsimp only [GlobalEnv.placeLoadLang, GlobalEnv.typedLoadLang,
                  Memory.T, ThinPointer.widen] at hwp1
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hwp1
                have hwp2 := runLangWp_liftPanic_ret hlay hwp1
                have hwp3 := runLangWp_liftPanic_ret (a := sz) rfl hwp2
                have hptrEq : ptr =
                    ⟨(shared.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ := by
                  unfold ptr; rw [haddr]
                rw [hptrEq] at hwp3
                obtain ⟨shared', pool', hmemEq, hact', hpool', hthEq, hwp4⟩ :=
                  runLangWp_naLoad_slot hact hpool hk hlive hlen
                    (align_one_isAligned _) hwp3
                have hdecMem :
                    (@MiniRust.Ty.decode X86_64 inferInstance BasicProv
                      instBEqOfDecidableEq ty (shared.mem.memory.allocations[k]'hk).data).run =
                    .ret optV :=
                  (ty_decode_beq_congr hrt instBEqOfDecidableEq _ _).trans hdec
                have hwp5 := runLangWp_liftPanic_ret hdecMem hwp4
                cases optV with
                | none =>
                    exact False.elim (runLangWp_bind_ub rfl hwp5)
                | some v =>
                    have hvOk := hok v rfl
                    have hchk := checkValue_of_scalarValOk env hrt hvOk
                    simp only [bind_assoc] at hwp5
                    have hwp6 := runLangWp_liftResultPanic_ok hchk.1 hwp5
                    have hwp7 := runLangWp_bind_ok hchk.2.2 hwp6
                    have hwp8 := runLangWp_bind_ok (a := v) rfl hwp7
                    have hwp9 := runLangWp_bind_ok (a := ((v, ty), th)) rfl hwp8
                    refine ⟨⟨v, ty⟩, shared', pool', ?_, rfl,
                      exprValWf_of_scalarValOk hrt hvOk, hmemEq, hact', hpool',
                      hthEq.trans hthreads, hwp9⟩
                    dsimp only [regEvalVal]; rw [hty, hrNm]; rfl
          | _ => cases hty
      | UnOp uop arg =>
          cases uop with
          | Int iop =>
              cases iop with
              | Neg =>
                  dsimp only [inferCoreExprTy] at hty
                  cases hargTy : inferCoreExprTy pf.fn fuel arg <;> rw [hargTy] at hty
                  · cases hty
                  · rename_i aty
                    cases aty <;> try (cases hty; done)
                    rename_i it
                    dsimp only [Bind.bind, Option.bind] at hty
                    injection hty with hty; subst hty
                    dsimp only [Thread.evalValueLang] at hwp
                    rw [bind_assoc] at hwp
                    obtain ⟨tv, shared1, pool1, hregArg, htvTy, hwfArg, hmem1, hact1,
                      hpool1, hth1, hwp1⟩ :=
                      ih arg (.Int it) shared pool _ hfm hact hpool hthreads hargTy hwp
                    rcases tv with ⟨aval, aty'⟩
                    dsimp only at htvTy hwfArg
                    subst htvTy
                    cases aval with
                    | Int v =>
                        have hsz := hwfArg.1
                        have hrepNeg := canRepresent_bringInBounds it (-v) hsz
                        have hunop : (env.evalUnOpLang (.Int .Neg) (.Int v, .Int it)).run =
                            .ret (.ok (.Int (it.bringInBounds (-v)), .Int it)) := by
                          unfold GlobalEnv.evalUnOpLang GlobalEnv.evalIntUnOp
                            ResultPanicM.unwrapM ResultM.unwrapM
                          have hc : (env.checkValue (.Int (it.bringInBounds (-v)))
                              (.Int it)).run = .ret (.ok ()) := by
                            rw [GlobalEnv.checkValue.eq_def]
                            dsimp only [ensureElseUb]
                            rw [hrepNeg]; rfl
                          dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
                          change ITree.bind (ITree.ret (Except.ok (it.bringInBounds (-v))))
                            (ExceptT.bindCont _) = _
                          dsimp only [ITree.bind, ExceptT.bindCont]
                          have hc' : env.checkValue (.Int (it.bringInBounds (-v))) (.Int it) =
                              ITree.ret (.ok ()) := hc
                          rw [hc']
                          exact bind_liftPanic_lang_ret () _
                        rw [bind_assoc] at hwp1
                        have hwp2 := runLangWp_bind_ok hunop hwp1
                        have hwp3 := runLangWp_bind_ok rfl hwp2
                        refine ⟨⟨.Int (it.bringInBounds (-v)), .Int it⟩, shared1, pool1,
                          ?_, rfl, ⟨hsz, hrepNeg⟩, hmem1, hact1, hpool1, hth1, hwp3⟩
                        dsimp only [regEvalVal]; rw [hregArg]; rfl
                    | _ => exact False.elim hwfArg
              | _ => cases hty
          | Cast cop =>
              cases cop with
              | Transmute dstTy =>
                  cases dstTy with
                  | Int dst =>
                      dsimp only [inferCoreExprTy] at hty
                      cases hargTy : inferCoreExprTy pf.fn fuel arg <;> rw [hargTy] at hty
                      · cases hty
                      · rename_i aty
                        cases aty <;> try (cases hty; done)
                        dsimp only [Bind.bind, Option.bind] at hty
                        cases hsz1 : (dst.size.raw == 1) <;> rw [hsz1] at hty
                        · cases hty
                        · simp only [↓reduceIte, Option.some.injEq] at hty; subst hty
                          dsimp only [Thread.evalValueLang] at hwp
                          rw [bind_assoc] at hwp
                          obtain ⟨tv, shared1, pool1, hregArg, htvTy, hwfArg, hmem1, hact1,
                            hpool1, hth1, hwp1⟩ :=
                            ih arg .Bool shared pool _ hfm hact hpool hthreads hargTy hwp
                          rcases tv with ⟨aval, aty'⟩
                          dsimp only at htvTy hwfArg
                          subst htvTy
                          cases aval with
                          | Bool b =>
                              rcases dst with ⟨sg, ⟨szRaw⟩⟩
                              have hszEq : szRaw = 1 := beq_iff_eq.mp hsz1
                              subst hszEq
                              obtain ⟨hrepB, hcast⟩ := evalTransmute_bool_int1 env sg b
                              rw [bind_assoc] at hwp1
                              have hwp2 := runLangWp_bind_ok hcast hwp1
                              have hwp3 := runLangWp_bind_ok rfl hwp2
                              refine ⟨⟨.Int (if b then 1 else 0), .Int ⟨sg, ⟨1⟩⟩⟩,
                                shared1, pool1, ?_, rfl, ⟨Or.inl rfl, hrepB⟩,
                                hmem1, hact1, hpool1, hth1, hwp3⟩
                              dsimp only [regEvalVal]; rw [hregArg]; rfl
                          | _ => exact False.elim hwfArg
                  | _ => cases hty
              | _ => cases hty
          | _ => cases hty
      | BinOp bop lhs rhs =>
          exact runLangWp_evalBinOpLang ih hfm hact hpool hthreads hty hwp
      | _ => cases hty

/-! ## 2. `storageDeadLang`, `storageLiveLang`, and `teardownLocalsLang` Helpers -/

private theorem runLangWp_storageDeadLang
    {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop}
    {fr : StackFrame (BasicMem X86_64)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {nm : LocalName} {ty : Ty}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    {f : StackFrame (BasicMem X86_64) →
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hpure : PureLocalScalarFn pf)
    (hfn : fr.func = pf.fn)
    (hact : shared.mem.active_accesses = [])
    (hfm : FrameMemSim pf retSz retAl fr.locals rLocs shared.mem.memory)
    (hty : pf.fn.locals.get nm = some ty)
    (hwp : RunLangWp P Amr (fr.storageDeadLang nm >>= f) shared pool) :
    ∃ shared',
      shared'.mem.active_accesses = [] ∧
      FrameMemSim pf retSz retAl (fr.locals.remove nm).2 (rLocs.remove nm).2
        shared'.mem.memory ∧
      RunLangWp P Amr (f { fr with locals := (fr.locals.remove nm).2 }) shared' pool := by
  have hrt := hpure.2.2.2.2.2 nm ty hty
  have ⟨_, sz, al, hlay?, hlay, _⟩ := hrt
  unfold StackFrame.storageDeadLang at hwp
  rw [hfn] at hwp
  simp only [bind_assoc] at hwp
  have hwp1 := runLangWp_liftPanic_ret (specMap_indexAtM_of_get hty) hwp
  have hwp2 := runLangWp_liftPanic_ret hlay hwp1
  have hwp3 := runLangWp_liftPanic_ret (a := sz) rfl hwp2
  have hwp4 := runLangWp_liftPanic_ret (a := al) rfl hwp3
  cases hrNm : rLocs.get nm with
  | none =>
      obtain ⟨hrem1, hfm'⟩ := frameMemSim_remove_none hfm hrNm
      rw [hrem1] at hwp4
      dsimp only [pure_bind] at hwp4
      have hwp6 := runLangWp_bind_ok
        (a := { fr with func := pf.fn, locals := (fr.locals.remove nm).2 }) rfl hwp4
      rw [← hfn] at hwp6
      exact ⟨shared, hact, hfm', hwp6⟩
  | some optV =>
      obtain ⟨ty', _, _, sz', al', k, hk, hty', _, hlay', _, hrem1, hlive, hkind, hlen,
        hal, hfm'⟩ := frameMemSim_remove_some hfm hrNm
      rw [hty] at hty'; injection hty' with hte; subst ty'
      rw [hlay?] at hlay'; injection hlay' with hle
      injection hle with hse hae; cases hse; cases hae
      rw [hrem1] at hwp4
      dsimp only at hwp4
      rw [bind_assoc] at hwp4
      have hwp5 := runLangWp_dealloc_slot hact hk hlive hkind hlen hal hwp4
      have hwp6 := runLangWp_bind_ok
        (a := { fr with func := pf.fn, locals := (fr.locals.remove nm).2 }) rfl hwp5
      rw [← hfn] at hwp6
      let shared' : SharedMem (BasicMem X86_64) :=
        { shared with mem :=
            { shared.mem with memory :=
                ⟨shared.mem.memory.allocations.set k
                  { (shared.mem.memory.allocations[k]'hk) with live := false }⟩ } }
      exact ⟨shared', hact, hfm', hwp6⟩

private theorem runLangWp_storageLiveLang
    {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop}
    {fr : StackFrame (BasicMem X86_64)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {nm : LocalName} {ty : Ty}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    {f : StackFrame (BasicMem X86_64) →
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hpure : PureLocalScalarFn pf)
    (hretSz : retSz.raw ≤ 8)
    (hfn : fr.func = pf.fn)
    (hact : shared.mem.active_accesses = [])
    (hfm : FrameMemSim pf retSz retAl fr.locals rLocs shared.mem.memory)
    (hty : pf.fn.locals.get nm = some ty)
    (hwp : RunLangWp P Amr (fr.storageLiveLang nm >>= f) shared pool) :
    ∃ fr' shared',
      fr'.func = fr.func ∧
      fr'.stack_pop_action = fr.stack_pop_action ∧
      fr'.next_block = fr.next_block ∧
      fr'.next_stmt = fr.next_stmt ∧
      fr'.extra = fr.extra ∧
      shared'.mem.active_accesses = [] ∧
      FrameMemSim pf retSz retAl fr'.locals (rLocs.insertOnly nm (initLocalVal ty))
        shared'.mem.memory ∧
      RunLangWp P Amr (f fr') shared' pool := by
  have hrt := hpure.2.2.2.2.2 nm ty hty
  obtain ⟨idx, s, hfi, _⟩ := hpure.1.1 nm ty hty
  have ⟨_, sz, al, hlay?, hlay, _, _, hvalSz, _⟩ := hrt
  unfold StackFrame.storageLiveLang at hwp
  simp only [bind_assoc] at hwp
  obtain ⟨shared1, hact1, hfm1, hwp1⟩ :=
    runLangWp_storageDeadLang hpure hfn hact hfm hty hwp
  dsimp only at hwp1
  rw [hfn] at hwp1
  have hwp2 := runLangWp_liftPanic_ret (specMap_indexAtM_of_get hty) hwp1
  have hwp3 := runLangWp_liftPanic_ret hlay hwp2
  have hwp4 := runLangWp_liftPanic_ret (a := sz) rfl hwp3
  have hwp5 := runLangWp_liftPanic_ret (a := al) rfl hwp4
  have hremNone : (rLocs.remove nm).2.get nm = none := specMap_get_remove_self hfm.2.1 nm
  have hbaseEq : ∀ nm', nm' ≠ nm → rLocs.get nm' = (rLocs.remove nm).2.get nm' :=
    fun _ hne => (specMap_get_remove_ne hfm.2.1 hne).symm
  obtain ⟨hpred, hfmIns⟩ :=
    frameMemSim_alloc_after_remove hpure hretSz hfm1 hremNone hfm.2.1 hbaseEq
      hty hfi hrt hlay?
  have hwp6 := runLangWp_alloc_slot hvalSz hpred hwp5
  let newAlloc : Allocation Unit Unit :=
    { data := List.replicate sz.raw .Uninit
      addr := slotAddr 32 idx
      align := al
      kind := .Stack
      live := true
      extra := () }
  let newPtr : ThinPointer BasicProv :=
    ⟨slotAddr 32 idx, some (⟨Int.ofNat shared1.mem.memory.allocations.length⟩, ())⟩
  let fr' : StackFrame (BasicMem X86_64) :=
    { fr with locals := (fr.locals.remove nm).2.insertOnly nm newPtr }
  let shared' : SharedMem (BasicMem X86_64) :=
    { shared1 with mem :=
        { shared1.mem with memory := ⟨shared1.mem.memory.allocations ++ [newAlloc]⟩ } }
  have hwp7 : RunLangWp P Amr (f fr') shared' pool := by
    rw [← hfn] at hwp6
    exact hwp6
  exact ⟨fr', shared', rfl, rfl, rfl, rfl, rfl, hact1, hfmIns, hwp7⟩

private theorem runLangWp_teardownLocalsLang
    {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop}
    {fr : StackFrame (BasicMem X86_64)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    {f : Unit → LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hpure : PureLocalScalarFn pf)
    (hfn : fr.func = pf.fn)
    (hex : fr.extra = ())
    (hact : shared.mem.active_accesses = [])
    (hfm : FrameMemSim pf retSz retAl fr.locals rLocs shared.mem.memory)
    (hwp : RunLangWp P Amr (fr.teardownLocalsLang >>= f) shared pool) :
    ∃ shared',
      shared'.mem.active_accesses = [] ∧
      (∃ (h0 : 0 < shared'.mem.memory.allocations.length),
        (shared'.mem.memory.allocations[0]'h0).addr = 16 ∧
        (shared'.mem.memory.allocations[0]'h0).live = true ∧
        (shared'.mem.memory.allocations[0]'h0).data.length = retSz.raw ∧
        (shared'.mem.memory.allocations[0]'h0).align = retAl) ∧
      RunLangWp P Amr (f ()) shared' pool := by
  have hkeysTy : ∀ loc ∈ fr.locals.keys, ∃ ty, pf.fn.locals.get loc = some ty := by
    intro loc hmem
    unfold SpecMap.keys at hmem
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hmem
    have hcNotNone : fr.locals.get pair.1 ≠ none := by
      intro hnone
      unfold SpecMap.get at hnone
      split at hnone
      · cases hnone
      · rename_i hfind
        have := (List.find?_eq_none.mp hfind) pair hpair
        exact this (beq_iff_eq.mpr ((localName_compare_eq_iff pair.1 pair.1).mpr rfl))
    have hmPair := frameMemSim_map hfm pair.1
    cases hrP : rLocs.get pair.1 <;> rw [hrP] at hmPair
    · exact False.elim (hcNotNone hmPair)
    · obtain ⟨ty, _, _, _, _, _, _, hty, _⟩ := hmPair
      exact ⟨ty, hty⟩
  unfold StackFrame.teardownLocalsLang at hwp
  rw [bind_assoc] at hwp
  have hloop :
      ∀ (ks : List LocalName)
        (curFr : StackFrame (BasicMem X86_64))
        (curR : SpecMap LocalName (Option (Value BasicProv)))
        (curSh : SharedMem (BasicMem X86_64)),
        (∀ loc ∈ ks, ∃ ty, pf.fn.locals.get loc = some ty) →
        curFr.func = pf.fn →
        curFr.extra = () →
        curSh.mem.active_accesses = [] →
        FrameMemSim pf retSz retAl curFr.locals curR curSh.mem.memory →
        RunLangWp P Amr
          ((forIn ks curFr fun loc fr1 => do
              let fr2 ← fr1.storageDeadLang loc
              return ForInStep.yield fr2) >>= fun frEnd =>
            triggerMem (.endCall frEnd.extra) >>= f)
          curSh pool →
        ∃ shared' cEnd rEnd,
          shared'.mem.active_accesses = [] ∧
          FrameMemSim pf retSz retAl cEnd rEnd shared'.mem.memory ∧
          RunLangWp P Amr (f ()) shared' pool := by
    intro ks
    induction ks with
    | nil =>
        intro curFr curR curSh _ _ hex' hact' hfm' hwp'
        rw [List.forIn_nil] at hwp'
        have hwp0 := runLangWp_bind_ok (a := curFr) rfl hwp'
        rw [hex'] at hwp0
        unfold RunLangWp at hwp0
        dsimp only [triggerMem, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run,
          ExceptT.bindCont, ITree.bind] at hwp0
        unfold expandNonAtomic at hwp0
        unfold PendingWp at hwp0
        dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq,
          SharedMem.handleMemReq, ConcurrentMemory.endCall, Memory.end_call,
          Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Pure.pure,
          ExceptT.pure, ITree.pure, ITree.bind, ExceptT.bindCont] at hwp0
        rw [bind_liftResult_nd_ok] at hwp0
        dsimp only [ExceptT.bindCont, SpecTreeWp] at hwp0
        exact ⟨{ curSh with mem := { curSh.mem with memory := curSh.mem.memory } },
          curFr.locals, curR, hact', hfm', hwp0⟩
    | cons k rest ih =>
        intro curFr curR curSh hkTy hfn' hex' hact' hfm' hwp'
        rw [List.forIn_cons] at hwp'
        simp only [bind_assoc] at hwp'
        obtain ⟨tyK, htyK⟩ := hkTy k (List.mem_cons_self ..)
        obtain ⟨sh1, hact1, hfm1, hwp1⟩ :=
          runLangWp_storageDeadLang hpure hfn' hact' hfm' htyK hwp'
        simp only [pure_bind] at hwp1
        exact ih { curFr with locals := (curFr.locals.remove k).2 } (curR.remove k).2 sh1
          (fun loc hl => hkTy loc (List.mem_cons_of_mem _ hl))
          hfn' hex' hact1 hfm1 hwp1
  obtain ⟨shared', _, _, hact', hfm', hwpEnd⟩ :=
    hloop fr.locals.keys fr rLocs shared hkeysTy hfn hex hact hfm hwp
  obtain ⟨_, _, h0, ha0, hl0, hd0, hal0, _⟩ := hfm'
  exact ⟨shared', hact', ⟨h0, ha0, hl0, hd0, hal0⟩, hwpEnd⟩

private theorem frameMemSim_congr_rLocs {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {cLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs1 rLocs2 : SpecMap LocalName (Option (Value BasicProv))}
    {mm : BasicMem X86_64}
    (hs2 : LocalKeysSorted rLocs2)
    (heq : ∀ nm, rLocs1.get nm = rLocs2.get nm)
    (hsim : FrameMemSim pf retSz retAl cLocs rLocs1 mm) :
    FrameMemSim pf retSz retAl cLocs rLocs2 mm := by
  obtain ⟨hcs, _, h0, ha0, hl0, hd0, hal0, hallocs, hmap⟩ := hsim
  refine ⟨hcs, hs2, h0, ha0, hl0, hd0, hal0, hallocs, ?_⟩
  intro nm
  rw [← heq nm]
  exact hmap nm

/-! ## 3. Single-Step Statement & Terminator Simulation (`ActiveBoundarySim` → `RegSafeExec`) -/

private theorem mutateCurFrame_two_lang {O : Type}
    (c0 c1 : StackFrame (BasicMem X86_64))
    (g : StackFrame (BasicMem X86_64) →
      LangStepM (BasicMem X86_64) (O × StackFrame (BasicMem X86_64))) :
    (({ stack := [c0, c1], state := .Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).mutateCurFrame g).run =
    (g c1 >>= fun (out, c1') =>
      pure (out, { stack := [c0, c1'], state := .Enabled, unwind_payloads := [] })).run := by
  unfold Thread.mutateCurFrame SpecList.mutateAtM
  have hidx : SpecList.indexAtM [c0, c1] (SpecList.len [c0, c1] - 1) = .ret c1 := rfl
  simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  rw [hidx, bind_liftPanic_lang_ret]
  dsimp only [SpecList.len, List.length]
  have hset : ∀ x : StackFrame (BasicMem X86_64),
      [c0, c1].set (Int.ofNat 2 - 1).toNat x = [c0, x] := fun _ => rfl
  simp only [hset]
  have hassoc := (bind_assoc (g c1)
    (fun x : O × StackFrame (BasicMem X86_64) =>
      (pure (x.1, [c0, x.2]) : LangStepM (BasicMem X86_64) _))
    (fun y : O × List (StackFrame (BasicMem X86_64)) =>
      (pure (y.1, ({ stack := y.2, state := .Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64))) : LangStepM (BasicMem X86_64) _)))
  exact congrArg ExceptT.run hassoc

private theorem runLangWp_evalPlaceLocal
    {pf : ParsedFn} {retSz : Size} {retAl : Align}
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState} {nm : LocalName} {ty : Ty} {sz : Size} {al : Align}
    {shared : SharedMem (BasicMem X86_64)} {pool : SchedulerPool (BasicMem X86_64)}
    {f : (Place BasicProv × Ty) × Thread (BasicMem X86_64) →
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))}
    (hfn : calleeFr.func = pf.fn)
    (hfm : FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared.mem.memory)
    (hty : pf.fn.locals.get nm = some ty)
    (hlay? : ty.layout? X86_64 = some (.Sized sz al))
    (hwp :
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      RunLangWp P Amr (th.evalPlaceLang env (.Local nm) >>= f) shared pool) :
    let th : Thread (BasicMem X86_64) :=
      { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
        state := .Enabled, unwind_payloads := [] }
    ∃ optV idx k, ∃ (hk : k < shared.mem.memory.allocations.length),
      stR.locals.get nm = some optV ∧
      calleeFr.locals.get nm =
        some ⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩ ∧
      (shared.mem.memory.allocations[k]'hk).addr = slotAddr 32 idx ∧
      (shared.mem.memory.allocations[k]'hk).live = true ∧
      (shared.mem.memory.allocations[k]'hk).data.length = sz.raw ∧
      (Ty.decode X86_64 (Prov := BasicProv) ty
        (shared.mem.memory.allocations[k]'hk).data).run = .ret optV ∧
      (∀ v, optV = some v → ScalarValOk ty v) ∧
      RunLangWp P Amr
        (f (({ ptr := (⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩ :
                  ThinPointer BasicProv).widen none,
               aligned := true }, ty), th))
        shared pool := by
  intro th
  dsimp only at hwp
  have hcurTh : th.curFrame = .ret calleeFr := rfl
  have hmNm := frameMemSim_map hfm nm
  cases hrNm : stR.locals.get nm <;> rw [hrNm] at hmNm
  · have hplaceUb : (th.evalPlaceLang env (.Local nm)).run =
        .ret (.error (.Ub "access to a dead local")) := by
      dsimp only [Thread.evalPlaceLang, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
      rw [hcurTh, bind_liftPanic_lang_ret]
      dsimp only [ExceptT.bindCont]
      rw [hfn, specMap_indexAtM_of_get hty, bind_liftPanic_lang_ret]
      dsimp only [ExceptT.bindCont]
      rw [hmNm]; rfl
    exact False.elim (runLangWp_bind_ub hplaceUb hwp)
  · rename_i optV
    obtain ⟨ty0, idx, _, sz0, _, k, hk, hty0, _, hlay0, _, hcGet, haddr,
      hlive, _, _, hlen, hdec, hok⟩ := hmNm
    rw [hty] at hty0; injection hty0 with hte; subst ty0
    rw [hlay?] at hlay0; injection hlay0 with hle
    injection hle with hse _; subst sz0
    have hplaceOk : (th.evalPlaceLang env (.Local nm)).run =
        .ret (.ok (({ ptr := (⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩ :
            ThinPointer BasicProv).widen none, aligned := true }, ty), th)) := by
      dsimp only [Thread.evalPlaceLang, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
      rw [hcurTh, bind_liftPanic_lang_ret]
      dsimp only [ExceptT.bindCont]
      rw [hfn, specMap_indexAtM_of_get hty, bind_liftPanic_lang_ret]
      dsimp only [ExceptT.bindCont]
      rw [hcGet]; rfl
    exact ⟨optV, idx, k, hk, rfl, hcGet, haddr, hlive, hlen, hdec, hok,
      runLangWp_bind_ok hplaceOk hwp⟩

private theorem runLangWp_mutateCurFrame_step
    {P : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) →
      SchedulerPool (BasicMem X86_64) → Prop}
    {Amr : Prop}
    {c0 calleeFr : StackFrame (BasicMem X86_64)}
    {stepFr : StackFrame (BasicMem X86_64) →
      LangStepM (BasicMem X86_64) (StackFrame (BasicMem X86_64))}
    {shared0 : SharedMem (BasicMem X86_64)} {pool0 : SchedulerPool (BasicMem X86_64)}
    (hwp :
      RunLangWp P Amr
        (do
          let ((), self1) ←
            ({ stack := [c0, calleeFr], state := .Enabled, unwind_payloads := [] } :
              Thread (BasicMem X86_64)).mutateCurFrame fun frame => do
              let frame' ← stepFr frame
              return ((), frame')
          let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
          return self2)
        shared0 pool0) :
    RunLangWp P Amr
      (do
        let frame' ← stepFr calleeFr
        let ((), self2) ← liftM <|
          ({ stack := [c0, frame'], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
        return self2)
      shared0 pool0 := by
  unfold RunLangWp at hwp ⊢
  have hrunEq :
      (do
        let ((), self1) ←
          ({ stack := [c0, calleeFr], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).mutateCurFrame fun frame => do
            let frame' ← stepFr frame
            return ((), frame')
        let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
          pure ((), { fr with next_stmt := fr.next_stmt + 1 })
        return self2).run =
      (do
        let frame' ← stepFr calleeFr
        let ((), self2) ← liftM <|
          ({ stack := [c0, frame'], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
        return self2).run := by
    have hmEq := mutateCurFrame_two_lang c0 calleeFr (fun frame => do
      let frame' ← stepFr frame
      return ((), frame'))
    have hmExt :
        (({ stack := [c0, calleeFr], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).mutateCurFrame fun frame => do
          let frame' ← stepFr frame
          return ((), frame')) =
        ((do
          let frame' ← stepFr calleeFr
          return ((), frame')) >>= fun (out, c1') =>
          pure (out, { stack := [c0, c1'], state := .Enabled, unwind_payloads := [] })) :=
      hmEq
    rw [hmExt]
    simp only [bind_assoc, pure_bind]
  rw [hrunEq] at hwp
  exact hwp

private theorem boundaryStep_stmt_validate
    {pf : ParsedFn} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState} {nm : LocalName} {fnEntry : Bool}
    {shared0 : SharedMem (BasicMem X86_64)} {pool0 : SchedulerPool (BasicMem X86_64)}
    (hpure : PureLocalScalarFn pf)
    (hfn : calleeFr.func = pf.fn)
    (hpop : calleeFr.stack_pop_action =
      .BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩)
    (hbb : calleeFr.next_block = stR.bb)
    (hst : calleeFr.next_stmt = Int.ofNat stR.stmtIdx)
    (hex : calleeFr.extra = ())
    (hfm : FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared0.mem.memory)
    (hact0 : shared0.mem.active_accesses = [])
    (hpool0 : PoolSingle pool0)
    (hwf : CoreStmtWf pf.fn (.Validate (.Local nm) fnEntry) = true)
    (hwp :
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      RunLangWp
        (fun th1 shared1 pool1 =>
          PoolSingle pool1 →
          CalleeBoundaryInv pf retTy retSz retAl Qmr Amr
            (commitStepOutcome env (.inl th1) shared1 pool1))
        Amr
        (do
          let self1 ← th.evalStatementLang env (.Validate (.Local nm) fnEntry)
          let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
          return self2)
        shared0 pool0) :
    ∃ stR', regStepStmt pf.fn stR (.Validate (.Local nm) fnEntry) = some stR' ∧
      RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr) stR' := by
  dsimp only at hwp
  let th : Thread (BasicMem X86_64) :=
    { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
      state := .Enabled, unwind_payloads := [] }
  have hnextStmt : calleeFr.next_stmt + 1 = Int.ofNat (stR.stmtIdx + 1) := by
    rw [hst]; rfl
  dsimp only [CoreStmtWf] at hwf
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hwf
  have hrt := hpure.2.2.2.2.2 nm ty hty
  have ⟨_, sz0, _, hlay?, hlay, _, _, _, _, hencDec, _⟩ := hrt
  dsimp only [Thread.evalStatementLang] at hwp
  simp only [bind_assoc] at hwp
  obtain ⟨optV, _, k, hk, hrNm, hcGet, haddr, hlive, hlen, hdec, hok, hwp1⟩ :=
    runLangWp_evalPlaceLocal hfn hfm hty hlay? hwp
  dsimp only [GlobalEnv.placeLoadLang, GlobalEnv.typedLoadLang,
    Memory.T, ThinPointer.widen] at hwp1
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hwp1
  have hwp2 := runLangWp_liftPanic_ret hlay hwp1
  have hwp3 := runLangWp_liftPanic_ret (a := sz0) rfl hwp2
  rw [← haddr] at hwp3
  obtain ⟨shared1, pool1, hmem1, hact1, hpool1, _, hwp4⟩ :=
    runLangWp_naLoad_slot hact0 hpool0 hk hlive hlen (align_one_isAligned _) hwp3
  have hdecMem :
      (@MiniRust.Ty.decode X86_64 inferInstance BasicProv
        instBEqOfDecidableEq ty (shared0.mem.memory.allocations[k]'hk).data).run =
      .ret optV :=
    (ty_decode_beq_congr hrt instBEqOfDecidableEq _ _).trans hdec
  have hwp5 := runLangWp_liftPanic_ret hdecMem hwp4
  cases optV with
  | none => exact False.elim (runLangWp_bind_ub rfl hwp5)
  | some v =>
      have hvOk := hok v rfl
      have hchk := checkValue_of_scalarValOk env hrt hvOk
      simp only [bind_assoc] at hwp5
      have hwp6 := runLangWp_liftResultPanic_ok hchk.1 hwp5
      have hwp7 := runLangWp_bind_ok hchk.2.2 hwp6
      have hwp8 := runLangWp_bind_ok (a := v) rfl hwp7
      have hretag := retagValLang_of_scalarValOk th env fnEntry hrt hvOk
      have hwp9 := runLangWp_bind_ok hretag hwp8
      dsimp only [GlobalEnv.placeStoreLang, GlobalEnv.typedStoreLang, Memory.T] at hwp9
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hwp9
      have hwp10 := runLangWp_liftPanic_ret hchk.2.1 hwp9
      have hwp11 := runLangWp_liftPanic_ret (p := assertM true _) rfl hwp10
      obtain ⟨bs, henc, hbsLen, hdecBs⟩ := hencDec v hvOk
      have hwp12 := runLangWp_liftPanic_ret henc hwp11
      have hk1 : k < shared1.mem.memory.allocations.length := by rw [hmem1]; exact hk
      have hlive1 : (shared1.mem.memory.allocations[k]'hk1).live = true := by
        simp only [hmem1, hlive]
      have hlen1 : (shared1.mem.memory.allocations[k]'hk1).data.length = sz0.raw := by
        simp only [hmem1, hlen]
      have haddr1 : (shared0.mem.memory.allocations[k]'hk).addr =
          (shared1.mem.memory.allocations[k]'hk1).addr := by
        simp only [hmem1]
      rw [haddr1] at hwp12
      obtain ⟨shared2, pool2, hmem2, hact2, hpool2, _, hwp13⟩ :=
        runLangWp_naStore_slot hact1 hpool1 hk1 hbsLen hlive1 hlen1
          (align_one_isAligned _) hwp12
      have hwp13' := runLangWp_bind_ok (a := th) rfl hwp13
      let frNext := { calleeFr with next_stmt := calleeFr.next_stmt + 1 }
      let thNext : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, frNext],
          state := .Enabled, unwind_payloads := [] }
      have hmut : (th.mutateCurFrame (m := PanicM) fun fr =>
          pure ((), { fr with next_stmt := fr.next_stmt + 1 })) =
          .ret ((), thNext) := rfl
      have hwp14 := runLangWp_liftPanic_ret hmut hwp13'
      have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals stR.locals
          shared1.mem.memory := by rw [hmem1]; exact hfm
      have hcGet1 : calleeFr.locals.get nm =
          some ⟨(shared1.mem.memory.allocations[k]'hk1).addr,
            some (⟨Int.ofNat k⟩, ())⟩ := by
        rw [hcGet]; simp only [hmem1, haddr]
      have hfmIns := frameMemSim_store hk1 hfm1 hty hlay? hcGet1 hbsLen hdecBs
        (fun v' hv' => by injection hv' with he; subst he; exact hvOk)
      have hfm2 : FrameMemSim pf retSz retAl calleeFr.locals stR.locals
          shared2.mem.memory := by
        rw [hmem2]
        refine frameMemSim_congr_rLocs hfm.2.1 ?_ hfmIns
        intro nm'
        by_cases hne : nm' = nm
        · subst hne; rw [specMap_get_insertOnly_eq, hrNm]
        · exact specMap_get_insertOnly_ne stR.locals hne (some v)
      have hinv := (hwp14 hpool2).1 { stR with stmtIdx := stR.stmtIdx + 1 }
      refine ⟨_, by dsimp only [regStepStmt]; rw [hty, hrNm], hinv ?_⟩
      rcases hpool2 with ⟨_, p2, hpt, _, hpp, hpa⟩
      refine ⟨frNext, ?_, ?_, hact2, hfn, hpop, hbb, hnextStmt, hex, hfm2⟩
      · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
      · unfold commitStepOutcome; simp only [hpp, hpa]; rfl

private theorem boundaryStep_stmt_assign
    {pf : ParsedFn} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState} {nm : LocalName} {rhs : ValueExpr}
    {shared0 : SharedMem (BasicMem X86_64)} {pool0 : SchedulerPool (BasicMem X86_64)}
    (hpure : PureLocalScalarFn pf)
    (hfn : calleeFr.func = pf.fn)
    (hpop : calleeFr.stack_pop_action =
      .BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩)
    (hbb : calleeFr.next_block = stR.bb)
    (hst : calleeFr.next_stmt = Int.ofNat stR.stmtIdx)
    (hex : calleeFr.extra = ())
    (hfm : FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared0.mem.memory)
    (hact0 : shared0.mem.active_accesses = [])
    (hpool0 : PoolSingle pool0)
    (hthreads0 : pool0.threads =
      [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
         state := .Enabled, unwind_payloads := [] }])
    (hwf : CoreStmtWf pf.fn (.Assign (.Local nm) rhs) = true)
    (hwp :
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      RunLangWp
        (fun th1 shared1 pool1 =>
          PoolSingle pool1 →
          CalleeBoundaryInv pf retTy retSz retAl Qmr Amr
            (commitStepOutcome env (.inl th1) shared1 pool1))
        Amr
        (do
          let self1 ← th.evalStatementLang env (.Assign (.Local nm) rhs)
          let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
          return self2)
        shared0 pool0) :
    ∃ stR', regStepStmt pf.fn stR (.Assign (.Local nm) rhs) = some stR' ∧
      RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr) stR' := by
  dsimp only at hwp
  let th : Thread (BasicMem X86_64) :=
    { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
      state := .Enabled, unwind_payloads := [] }
  have hnextStmt : calleeFr.next_stmt + 1 = Int.ofNat (stR.stmtIdx + 1) := by
    rw [hst]; rfl
  dsimp only [CoreStmtWf] at hwf
  cases hty : pf.fn.locals.get nm <;> rw [hty] at hwf
  · cases hwf
  · rename_i ty0
    cases hrhsTy : inferCoreExprTy pf.fn 32 rhs <;> rw [hrhsTy] at hwf
    · cases hwf
    · rename_i rhsTy
      have hrt := hpure.2.2.2.2.2 nm ty0 hty
      have htyEq := ty_beq_eq_of_scalarRoundTrip hrt hwf
      subst htyEq
      have ⟨_, sz0, _, hlay?, _, _, _, _, hbeqSelf, hencDec, _⟩ := hrt
      dsimp only [Thread.evalStatementLang] at hwp
      simp only [bind_assoc] at hwp
      obtain ⟨_, idx, k, hk, hrNm, hcGet, haddr, hlive, hlen, _, _, hwp1⟩ :=
        runLangWp_evalPlaceLocal hfn hfm hty hlay? hwp
      obtain ⟨tv, shared1, pool1, hregRhs, htvTy, hwfVal, hmem1, hact1,
        hpool1, _, hwp2⟩ :=
        runLangWp_evalValueLang hpure hfn 32 rhs rhsTy shared0 pool0 _
          hfm hact0 hpool0 hthreads0 hrhsTy hwp1
      have hvOk := scalarValOk_of_exprValWf hrt hwfVal
      have hchk := checkValue_of_scalarValOk env hrt hvOk
      dsimp only [GlobalEnv.placeStoreLang, GlobalEnv.typedStoreLang,
        Memory.T, ThinPointer.widen] at hwp2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hwp2
      have hwp3 := runLangWp_liftPanic_ret hchk.2.1 hwp2
      have hwp4 := runLangWp_liftPanic_ret (p := assertM true _) rfl hwp3
      obtain ⟨bs, henc, hbsLen, hdecBs⟩ := hencDec tv.val hvOk
      have hwp5 := runLangWp_liftPanic_ret henc hwp4
      have hk1 : k < shared1.mem.memory.allocations.length := by rw [hmem1]; exact hk
      have hlive1 : (shared1.mem.memory.allocations[k]'hk1).live = true := by
        simp only [hmem1, hlive]
      have hlen1 : (shared1.mem.memory.allocations[k]'hk1).data.length = sz0.raw := by
        simp only [hmem1, hlen]
      have haddr1 : slotAddr 32 idx =
          (shared1.mem.memory.allocations[k]'hk1).addr := by
        simp only [hmem1, haddr]
      rw [haddr1] at hwp5
      obtain ⟨shared2, pool2, hmem2, hact2, hpool2, _, hwp6⟩ :=
        runLangWp_naStore_slot hact1 hpool1 hk1 hbsLen hlive1 hlen1
          (align_one_isAligned _) hwp5
      have hwp6' := runLangWp_bind_ok (a := th) rfl hwp6
      let frNext := { calleeFr with next_stmt := calleeFr.next_stmt + 1 }
      let thNext : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, frNext],
          state := .Enabled, unwind_payloads := [] }
      have hmut : (th.mutateCurFrame (m := PanicM) fun fr =>
          pure ((), { fr with next_stmt := fr.next_stmt + 1 })) =
          .ret ((), thNext) := rfl
      have hwp7 := runLangWp_liftPanic_ret hmut hwp6'
      have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals stR.locals
          shared1.mem.memory := by rw [hmem1]; exact hfm
      have hcGet1 : calleeFr.locals.get nm =
          some ⟨(shared1.mem.memory.allocations[k]'hk1).addr,
            some (⟨Int.ofNat k⟩, ())⟩ := by
        rw [hcGet]; simp only [hmem1, haddr]
      have hfm2 : FrameMemSim pf retSz retAl calleeFr.locals
          (stR.locals.insertOnly nm (some tv.val)) shared2.mem.memory := by
        rw [hmem2]
        exact frameMemSim_store hk1 hfm1 hty hlay? hcGet1 hbsLen hdecBs
          (fun v' hv' => by injection hv' with he; subst he; exact hvOk)
      have htyNeF : (tv.ty != rhsTy) = false := by
        rw [htvTy]
        have heqT := (hbeqSelf rhsTy).mpr rfl
        unfold bne; rw [heqT]; rfl
      have hinv := (hwp7 hpool2).1
        { stR with stmtIdx := stR.stmtIdx + 1,
                   locals := stR.locals.insertOnly nm (some tv.val) }
      refine ⟨_, ?_, hinv ?_⟩
      · have hck : stR.locals.containsKey nm = true := by
          unfold SpecMap.containsKey; rw [hrNm]; rfl
        dsimp only [regStepStmt]
        rw [hty, hck]
        dsimp only [Bind.bind, Option.bind]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hregRhs]
        dsimp only
        rw [htyNeF]
        rfl
      · rcases hpool2 with ⟨_, p2, hpt, _, hpp, hpa⟩
        refine ⟨frNext, ?_, ?_, hact2, hfn, hpop, hbb, hnextStmt, hex, hfm2⟩
        · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
        · unfold commitStepOutcome; simp only [hpp, hpa]; rfl

private theorem boundaryStep_stmt
    {pf : ParsedFn} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState} {stmt : Statement}
    {shared0 : SharedMem (BasicMem X86_64)} {pool0 : SchedulerPool (BasicMem X86_64)}
    (hpure : PureLocalScalarFn pf)
    (hretSz : retSz.raw ≤ 8)
    (hfn : calleeFr.func = pf.fn)
    (hpop : calleeFr.stack_pop_action =
      .BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩)
    (hbb : calleeFr.next_block = stR.bb)
    (hst : calleeFr.next_stmt = Int.ofNat stR.stmtIdx)
    (hex : calleeFr.extra = ())
    (hfm : FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared0.mem.memory)
    (hact0 : shared0.mem.active_accesses = [])
    (hpool0 : PoolSingle pool0)
    (hthreads0 : pool0.threads =
      [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
         state := .Enabled, unwind_payloads := [] }])
    (hwf : CoreStmtWf pf.fn stmt = true)
    (hwp :
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      RunLangWp
        (fun th1 shared1 pool1 =>
          PoolSingle pool1 →
          CalleeBoundaryInv pf retTy retSz retAl Qmr Amr
            (commitStepOutcome env (.inl th1) shared1 pool1))
        Amr
        (do
          let self1 ← th.evalStatementLang env stmt
          let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
          return self2)
        shared0 pool0) :
    ∃ stR', regStepStmt pf.fn stR stmt = some stR' ∧
      RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr) stR' := by
  dsimp only at hwp
  let th : Thread (BasicMem X86_64) :=
    { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
      state := .Enabled, unwind_payloads := [] }
  have hnextStmt : calleeFr.next_stmt + 1 = Int.ofNat (stR.stmtIdx + 1) := by
    rw [hst]; rfl
  cases stmt with
  | StorageLive nm =>
      dsimp only [CoreStmtWf] at hwf
      obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hwf
      dsimp only [Thread.evalStatementLang] at hwp
      simp only [bind_assoc, pure_bind] at hwp
      have hwpMut := runLangWp_mutateCurFrame_step hwp
      obtain ⟨fr', shared1, hfn', hpop', hbb', hst', hex', hact1, hfm1, hwp1⟩ :=
        runLangWp_storageLiveLang hpure hretSz hfn hact0 hfm hty hwpMut
      let frNext := { fr' with next_stmt := fr'.next_stmt + 1 }
      let thMid : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, fr'],
          state := .Enabled, unwind_payloads := [] }
      let thNext : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, frNext],
          state := .Enabled, unwind_payloads := [] }
      have hmut2 :
          (thMid.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })) =
          .ret ((), thNext) := rfl
      have hwp2 := runLangWp_liftPanic_ret hmut2 hwp1
      have hinv := (hwp2 hpool0).1
        { stR with stmtIdx := stR.stmtIdx + 1,
                   locals := stR.locals.insertOnly nm (initLocalVal ty) }
      refine ⟨_, by dsimp only [regStepStmt]; rw [hty], hinv ?_⟩
      rcases hpool0 with ⟨_, p0, hpt, _, hpp, hpa⟩
      refine ⟨frNext, ?_, ?_, hact1,
        hfn'.trans hfn, hpop'.trans hpop, hbb'.trans hbb, ?_, hex'.trans hex, hfm1⟩
      · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
      · unfold commitStepOutcome; simp only [hpp, hpa]; rfl
      · dsimp only [frNext]; rw [hst', hnextStmt]
  | StorageDead nm =>
      dsimp only [CoreStmtWf] at hwf
      obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hwf
      dsimp only [Thread.evalStatementLang] at hwp
      simp only [bind_assoc, pure_bind] at hwp
      have hwpMut := runLangWp_mutateCurFrame_step hwp
      obtain ⟨shared1, hact1, hfm1, hwp1⟩ :=
        runLangWp_storageDeadLang hpure hfn hact0 hfm hty hwpMut
      let fr' := { calleeFr with locals := (calleeFr.locals.remove nm).2 }
      let frNext := { fr' with next_stmt := fr'.next_stmt + 1 }
      let thMid : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, fr'],
          state := .Enabled, unwind_payloads := [] }
      let thNext : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, frNext],
          state := .Enabled, unwind_payloads := [] }
      have hmut2 :
          (thMid.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })) =
          .ret ((), thNext) := rfl
      have hwp2 := runLangWp_liftPanic_ret hmut2 hwp1
      have hinv := (hwp2 hpool0).1
        { stR with stmtIdx := stR.stmtIdx + 1, locals := (stR.locals.remove nm).2 }
      refine ⟨_, by dsimp only [regStepStmt]; rw [hty]; rfl, hinv ?_⟩
      rcases hpool0 with ⟨_, p0, hpt, _, hpp, hpa⟩
      refine ⟨frNext, ?_, ?_, hact1, hfn, hpop, hbb, hnextStmt, hex, hfm1⟩
      · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
      · unfold commitStepOutcome; simp only [hpp, hpa]; rfl
  | PlaceMention pe =>
      cases pe with
      | Local nm =>
          dsimp only [CoreStmtWf] at hwf
          obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hwf
          have ⟨_, _, _, hlay?, _⟩ := hpure.2.2.2.2.2 nm ty hty
          dsimp only [Thread.evalStatementLang] at hwp
          simp only [bind_assoc] at hwp
          obtain ⟨_, _, _, _, hrNm, _, _, _, _, _, _, hwp1⟩ :=
            runLangWp_evalPlaceLocal hfn hfm hty hlay? hwp
          have hwp1' := runLangWp_bind_ok (a := th) rfl hwp1
          let frNext := { calleeFr with next_stmt := calleeFr.next_stmt + 1 }
          let thNext : Thread (BasicMem X86_64) :=
            { stack := [callerDummyFrame pf.fn.calling_convention, frNext],
              state := .Enabled, unwind_payloads := [] }
          have hmut : (th.mutateCurFrame (m := PanicM) fun fr =>
              pure ((), { fr with next_stmt := fr.next_stmt + 1 })) =
              .ret ((), thNext) := rfl
          have hwp2 := runLangWp_liftPanic_ret hmut hwp1'
          have hinv := (hwp2 hpool0).1 { stR with stmtIdx := stR.stmtIdx + 1 }
          have hck : stR.locals.containsKey nm = true := by
            unfold SpecMap.containsKey; rw [hrNm]; rfl
          refine ⟨_, by dsimp only [regStepStmt]; rw [hty, hck]; rfl,
            hinv ?_⟩
          rcases hpool0 with ⟨_, p0, hpt, _, hpp, hpa⟩
          refine ⟨frNext, ?_, ?_, hact0, hfn, hpop, hbb, hnextStmt, hex, hfm⟩
          · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
          · unfold commitStepOutcome; simp only [hpp, hpa]; rfl
      | _ => cases hwf
  | Validate pe fnEntry =>
      cases pe with
      | Local nm =>
          exact boundaryStep_stmt_validate hpure hfn hpop hbb hst hex hfm hact0 hpool0 hwf hwp
      | _ => cases hwf
  | Deinit pe =>
      cases pe with
      | Local nm =>
          dsimp only [CoreStmtWf] at hwf
          obtain ⟨ty0, hty⟩ := Option.isSome_iff_exists.mp hwf
          have hrt := hpure.2.2.2.2.2 nm ty0 hty
          have ⟨_, sz0, _, hlay?, hlay, _, _, _, _, _, hdecAll, hdecInit⟩ := hrt
          dsimp only [Thread.evalStatementLang] at hwp
          simp only [bind_assoc] at hwp
          obtain ⟨_, _, k, hk, hrNm, hcGet, haddr, hlive, hlen, _, _, hwp1⟩ :=
            runLangWp_evalPlaceLocal hfn hfm hty hlay? hwp
          dsimp only [deinitLang, Memory.T, ThinPointer.widen] at hwp1
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hwp1
          have hwp2 := runLangWp_liftPanic_ret hlay hwp1
          have hwp3 := runLangWp_liftPanic_ret (a := sz0) rfl hwp2
          rw [← haddr] at hwp3
          obtain ⟨shared1, pool1, hmem1, hact1, hpool1, _, hwp4⟩ :=
            runLangWp_naStore_slot hact0 hpool0 hk List.length_replicate hlive hlen
              (align_one_isAligned _) hwp3
          have hwp4' := runLangWp_bind_ok (a := th) rfl hwp4
          let frNext := { calleeFr with next_stmt := calleeFr.next_stmt + 1 }
          let thNext : Thread (BasicMem X86_64) :=
            { stack := [callerDummyFrame pf.fn.calling_convention, frNext],
              state := .Enabled, unwind_payloads := [] }
          have hmut : (th.mutateCurFrame (m := PanicM) fun fr =>
              pure ((), { fr with next_stmt := fr.next_stmt + 1 })) =
              .ret ((), thNext) := rfl
          have hwp5 := runLangWp_liftPanic_ret hmut hwp4'
          obtain ⟨_, hdecOpt, hokOpt⟩ :=
            hdecAll (List.replicate sz0.raw .Uninit) List.length_replicate
          rw [hdecInit] at hdecOpt
          injection hdecOpt with hoptEq
          have hcGet0 : calleeFr.locals.get nm =
              some ⟨(shared0.mem.memory.allocations[k]'hk).addr,
                some (⟨Int.ofNat k⟩, ())⟩ := by
            rw [hcGet, haddr]
          have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals
              (stR.locals.insertOnly nm (initLocalVal ty0)) shared1.mem.memory := by
            rw [hmem1]
            exact frameMemSim_store hk hfm hty hlay? hcGet0 List.length_replicate hdecInit
              (fun v hv => hokOpt v (hoptEq.symm.trans hv))
          have hinv := (hwp5 hpool1).1
            { stR with stmtIdx := stR.stmtIdx + 1,
                       locals := stR.locals.insertOnly nm (initLocalVal ty0) }
          have hck : stR.locals.containsKey nm = true := by
            unfold SpecMap.containsKey; rw [hrNm]; rfl
          refine ⟨_, by dsimp only [regStepStmt]; rw [hty, hck]; rfl,
            hinv ?_⟩
          rcases hpool1 with ⟨_, p1, hpt, _, hpp, hpa⟩
          refine ⟨frNext, ?_, ?_, hact1, hfn, hpop, hbb, hnextStmt, hex, hfm1⟩
          · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
          · unfold commitStepOutcome; simp only [hpp, hpa]; rfl
      | _ => cases hwf
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          exact boundaryStep_stmt_assign hpure hfn hpop hbb hst hex hfm hact0 hpool0
            hthreads0 hwf hwp
      | _ => cases hwf
  | SetDiscriminant _ _ => cases hwf

private theorem boundaryStep_term_assume
    {pf : ParsedFn} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState}
    {condExpr : ValueExpr} {retLoc : LocalName} {nb : BbName}
    {shared0 : SharedMem (BasicMem X86_64)} {pool0 : SchedulerPool (BasicMem X86_64)}
    (hpure : PureLocalScalarFn pf)
    (hfn : calleeFr.func = pf.fn)
    (hpop : calleeFr.stack_pop_action =
      .BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩)
    (hex : calleeFr.extra = ())
    (hfm : FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared0.mem.memory)
    (hact0 : shared0.mem.active_accesses = [])
    (hpool0 : PoolSingle pool0)
    (hthreads0 : pool0.threads =
      [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
         state := .Enabled, unwind_payloads := [] }])
    (hwf : CoreTermWf pf.fn
      (.Intrinsic .Assume [condExpr] (.Local retLoc) (some nb)) = true)
    (hwp :
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      RunLangWp
        (fun th1 shared1 pool1 =>
          PoolSingle pool1 →
          CalleeBoundaryInv pf retTy retSz retAl Qmr Amr
            (commitStepOutcome env (.inl th1) shared1 pool1))
        Amr
        (th.evalTerminatorLang env (.Intrinsic .Assume [condExpr] (.Local retLoc) (some nb)))
        shared0 pool0) :
    match regStepTerm pf.fn stR (.Intrinsic .Assume [condExpr] (.Local retLoc) (some nb)) with
    | .next stR' =>
        RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr) stR'
    | .call callee args dest nb' locals mem =>
        ∃ P E, FnSpecEnv.empty X86_64 callee args mem P E ∧
          (∀ rv mem', P rv mem' →
            RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr)
              ⟨nb', 0, locals.insertOnly dest (some rv), mem'⟩) ∧
          (∀ mem', E mem' → Amr)
    | .returned v _ => Qmr v
    | .abort _ => Amr
    | .ub => False := by
  dsimp only at hwp
  let th : Thread (BasicMem X86_64) :=
    { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
      state := .Enabled, unwind_payloads := [] }
  dsimp only [CoreTermWf] at hwf
  rw [Bool.and_eq_true, Bool.and_eq_true] at hwf
  rcases hwf with ⟨⟨hretU, hnbSome⟩, hcondB⟩
  cases hrTy : pf.fn.locals.get retLoc <;> rw [hrTy] at hretU
  · cases hretU
  · rename_i rTy
    have hrTyEq : rTy = MiniRust.unitTy :=
      ty_beq_eq_of_scalarRoundTrip scalarRoundTrip_unit hretU
    subst hrTyEq
    have hcondTy : inferCoreExprTy pf.fn 32 condExpr = some .Bool := by
      cases hc : inferCoreExprTy pf.fn 32 condExpr <;> rw [hc] at hcondB
      · cases hcondB
      · rename_i ct
        have hctEq := ty_beq_eq_of_scalarRoundTrip scalarRoundTrip_bool hcondB
        subst hctEq; rfl
    have huLay : MiniRust.unitTy.layout? X86_64 =
        some (.Sized Size.ZERO Align.ONE) := rfl
    dsimp only [Thread.evalTerminatorLang] at hwp
    try simp only [bind_assoc] at hwp
    obtain ⟨_, idx, k, hk, hrNm, hcGet, haddr, hlive, hlen, _, _, hwp1⟩ :=
      runLangWp_evalPlaceLocal hfn hfm hrTy huLay hwp
    dsimp only [SpecList.mapStateM] at hwp1
    simp only [bind_assoc, pure_bind] at hwp1
    obtain ⟨tv, shared1, pool1, hregCond, htvTy, hwfVal, hmem1, hact1,
      hpool1, _, hwp2⟩ :=
      runLangWp_evalValueLang hpure hfn 32 condExpr .Bool shared0 pool0 _
        hfm hact0 hpool0 hthreads0 hcondTy hwp1
    rcases tv with ⟨cval, cty'⟩
    dsimp only at htvTy hwfVal; subst htvTy
    cases cval with
    | Bool b =>
        dsimp only [Thread.evalIntrinsicLang, GlobalEnv.evalSharedIntrinsicLang] at hwp2
        simp only [bind_assoc] at hwp2
        have hlen1Ne : (SpecList.len [((Value.Bool b : Value BasicProv),
            Ty.Bool)] != 1) = false := rfl
        have huNe : (MiniRust.unitTy != MiniRust.unitTy) = false := by
          have ⟨_, _, _, _, _, _, _, _, hiff, _⟩ := scalarRoundTrip_unit
          have h1 := (hiff MiniRust.unitTy).mpr rfl
          unfold bne; rw [h1]; rfl
        rw [hlen1Ne] at hwp2
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc] at hwp2
        have hwp3 := runLangWp_liftPanic_ret
          (a := (Value.Bool b, MiniRust.Ty.Bool)) rfl hwp2
        dsimp only at hwp3
        rw [huNe] at hwp3
        simp only [Bool.false_eq_true, ↓reduceIte] at hwp3
        cases b with
        | false =>
            exact False.elim (runLangWp_bind_ub rfl hwp3)
        | true =>
            dsimp only [GlobalEnv.placeStoreLang, GlobalEnv.typedStoreLang,
              Memory.T, ThinPointer.widen] at hwp3
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              pure_bind, bind_assoc] at hwp3
            have hchkU := checkValue_of_scalarValOk env scalarRoundTrip_unit
              (v := MiniRust.unitValue) rfl
            have hwp4 := runLangWp_liftPanic_ret hchkU.2.1 hwp3
            have hwp5 := runLangWp_liftPanic_ret (p := assertM true _) rfl hwp4
            have ⟨_, szU, alU, huLay', _, _, _, _, _, hencDecU, _⟩ :=
              scalarRoundTrip_unit
            rw [huLay] at huLay'; cases huLay'
            obtain ⟨bsU, hencU, hbsULen, hdecBsU⟩ :=
              hencDecU MiniRust.unitValue rfl
            have hwp6 := runLangWp_liftPanic_ret hencU hwp5
            have hk1 : k < shared1.mem.memory.allocations.length := by
              rw [hmem1]; exact hk
            have hlive1 : (shared1.mem.memory.allocations[k]'hk1).live = true := by
              simp only [hmem1, hlive]
            have hlen1 :
                (shared1.mem.memory.allocations[k]'hk1).data.length = Size.ZERO.raw := by
              simp only [hmem1, hlen]
            have haddr1 : slotAddr 32 idx =
                (shared1.mem.memory.allocations[k]'hk1).addr := by
              simp only [hmem1, haddr]
            rw [haddr1] at hwp6
            obtain ⟨shared2, pool2, hmem2, hact2, hpool2, _, hwp7⟩ :=
              runLangWp_naStore_slot hact1 hpool1 hk1 hbsULen hlive1 hlen1
                (align_one_isAligned _) hwp6
            let thJmp : Thread (BasicMem X86_64) :=
              { stack := [callerDummyFrame pf.fn.calling_convention,
                          calleeFr.jumpToBlock nb],
                state := .Enabled, unwind_payloads := [] }
            have hjmp : (liftM (th.jumpToBlock nb) :
                LangStepM (BasicMem X86_64) _).run = .ret (.ok thJmp) := rfl
            unfold RunLangWp at hwp7
            rw [hjmp] at hwp7
            have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals
                stR.locals shared1.mem.memory := by rw [hmem1]; exact hfm
            have hcGet1 : calleeFr.locals.get retLoc =
                some ⟨(shared1.mem.memory.allocations[k]'hk1).addr,
                  some (⟨Int.ofNat k⟩, ())⟩ := by
              rw [hcGet]; simp only [hmem1, haddr]
            have hfm2 : FrameMemSim pf retSz retAl calleeFr.locals
                (stR.locals.insertOnly retLoc (some MiniRust.unitValue))
                shared2.mem.memory := by
              rw [hmem2]
              exact frameMemSim_store hk1 hfm1 hrTy huLay hcGet1
                hbsULen hdecBsU
                (fun v' hv' => by injection hv' with he; subst he; rfl)
            have hck : stR.locals.containsKey retLoc = true := by
              unfold SpecMap.containsKey; rw [hrNm]; rfl
            dsimp only [regStepTerm]
            rw [hrTy, hck, hnbSome, hretU]
            simp only [Bool.and_self, ↓reduceIte]
            rw [hregCond]
            dsimp only
            apply (hwp7 hpool2).1
            rcases hpool2 with ⟨_, p2, hpt, _, hpp, hpa⟩
            refine ⟨calleeFr.jumpToBlock nb, ?_, ?_, hact2, hfn, hpop,
              rfl, rfl, hex, hfm2⟩
            · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
            · unfold commitStepOutcome; simp only [hpp, hpa]; rfl
    | _ => exact False.elim hwfVal

private theorem boundaryStep_term_return
    {pf : ParsedFn} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState}
    {shared0 : SharedMem (BasicMem X86_64)} {pool0 : SchedulerPool (BasicMem X86_64)}
    (hpure : PureLocalScalarFn pf)
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hRetRT : ScalarRoundTrip retTy)
    (hRetLay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hfn : calleeFr.func = pf.fn)
    (hpop : calleeFr.stack_pop_action =
      .BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩)
    (hex : calleeFr.extra = ())
    (hfm : FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared0.mem.memory)
    (hact0 : shared0.mem.active_accesses = [])
    (hpool0 : PoolSingle pool0)
    (hwp :
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      RunLangWp
        (fun th1 shared1 pool1 =>
          PoolSingle pool1 →
          CalleeBoundaryInv pf retTy retSz retAl Qmr Amr
            (commitStepOutcome env (.inl th1) shared1 pool1))
        Amr
        (th.evalTerminatorLang env .Return)
        shared0 pool0) :
    match regStepTerm pf.fn stR .Return with
    | .next stR' =>
        RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr) stR'
    | .call callee args dest nb locals mem =>
        ∃ P E, FnSpecEnv.empty X86_64 callee args mem P E ∧
          (∀ rv mem', P rv mem' →
            RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr)
              ⟨nb, 0, locals.insertOnly dest (some rv), mem'⟩) ∧
          (∀ mem', E mem' → Amr)
    | .returned v _ => Qmr v
    | .abort _ => Amr
    | .ub => False := by
  dsimp only at hwp
  have ⟨_, rs', ra', hrl', hRetLayM, _, hRetAl3, _, _, hencDecRet, _⟩ := hRetRT
  rw [hRetLay] at hrl'
  injection hrl' with heq; injection heq with hsEq haEq; subst hsEq haEq
  dsimp only [Thread.evalTerminatorLang, Thread.mutateCurStack, SpecList.pop,
    List.getLast?, List.dropLast] at hwp
  simp only [bind_assoc] at hwp
  have hpopOk : ((some calleeFr).unwrapM "evalTerminator Return: empty stack") =
      .ret calleeFr := rfl
  have hwp1 := runLangWp_liftPanic_ret hpopOk hwp
  let thCaller : Thread (BasicMem X86_64) :=
    { stack := [callerDummyFrame pf.fn.calling_convention],
      state := .Enabled, unwind_payloads := [] }
  dsimp only [Memory.T] at hwp1
  simp only [pure_bind] at hwp1
  rw [hfn] at hwp1
  have hwp2 := runLangWp_liftPanic_ret (specMap_indexAtM_of_get hretTy) hwp1
  have hwp3 := runLangWp_liftPanic_ret hRetLayM hwp2
  have hwp4 := runLangWp_liftPanic_ret (a := retAl) rfl hwp3
  have hmRet := frameMemSim_map hfm pf.fn.ret
  cases hrRet : stR.locals.get pf.fn.ret <;> rw [hrRet] at hmRet
  · exact False.elim
      (runLangWp_liftPanic_panic (specMap_indexAtM_of_none hmRet) hwp4)
  · rename_i optV
    obtain ⟨ty0, idx, _, sz0, al0, k, hk, hty0, _, hlay0, _, hcGet, haddr,
      hlive, _, _, hlen, hdec, hok⟩ := hmRet
    rw [hretTy] at hty0; injection hty0 with hte; subst hte
    rw [hRetLay] at hlay0; injection hlay0 with hle
    injection hle with hse hae; subst hse hae
    have hwp5 := runLangWp_liftPanic_ret (specMap_indexAtM_of_get hcGet) hwp4
    dsimp only [GlobalEnv.typedLoadLang, Memory.T] at hwp5
    simp only [bind_assoc] at hwp5
    have hwp6 := runLangWp_liftPanic_ret hRetLayM hwp5
    have hwp7 := runLangWp_liftPanic_ret (a := retSz) rfl hwp6
    have hptrEq : (⟨slotAddr 32 idx, some (⟨Int.ofNat k⟩, ())⟩ : ThinPointer BasicProv) =
        ⟨(shared0.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ := by
      rw [haddr]
    rw [hptrEq] at hwp7
    have halSlot : retAl.isAligned (shared0.mem.memory.allocations[k]'hk).addr = true := by
      rw [haddr]; exact slotAddr_aligned 32 idx retAl hRetAl3
    obtain ⟨shared1, pool1, hmem1, hact1, hpool1, _, hwp8⟩ :=
      runLangWp_naLoad_slot hact0 hpool0 hk hlive hlen halSlot hwp7
    have hdecMem :
        (@MiniRust.Ty.decode X86_64 inferInstance BasicProv
          instBEqOfDecidableEq retTy (shared0.mem.memory.allocations[k]'hk).data).run =
        .ret optV :=
      (ty_decode_beq_congr hRetRT instBEqOfDecidableEq _ _).trans hdec
    have hwp9 := runLangWp_liftPanic_ret hdecMem hwp8
    cases optV with
    | none => exact False.elim (runLangWp_bind_ub rfl hwp9)
    | some v =>
        dsimp only [regStepTerm]
        rw [hretTy, hrRet]
        dsimp only
        have hvOk := hok v rfl
        have hchk := checkValue_of_scalarValOk env hRetRT hvOk
        simp only [bind_assoc] at hwp9
        have hwp10 := runLangWp_liftResultPanic_ok hchk.1 hwp9
        have hwp11 := runLangWp_bind_ok hchk.2.2 hwp10
        have hwp11' := runLangWp_bind_ok (a := v) rfl hwp11
        have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals stR.locals
            shared1.mem.memory := by rw [hmem1]; exact hfm
        obtain ⟨shared2, hact2, ⟨h0_2, ha0_2, hl0_2, hd0_2, _⟩, hwp12⟩ :=
          runLangWp_teardownLocalsLang hpure hfn hex hact1 hfm1 hwp11'
        rw [hpop] at hwp12
        dsimp only [List.isEmpty, Bool.not_false] at hwp12
        have hwp13 := runLangWp_liftPanic_ret (p := assertM true _) rfl hwp12
        dsimp only [GlobalEnv.typedStoreLang, Memory.T] at hwp13
        simp only [bind_assoc] at hwp13
        have hwp14 := runLangWp_liftPanic_ret hchk.2.1 hwp13
        have hwp15 := runLangWp_liftPanic_ret (p := assertM true _) rfl hwp14
        obtain ⟨bs, henc, hbsLen, hdecBs⟩ := hencDecRet v hvOk
        have hwp16 := runLangWp_liftPanic_ret henc hwp15
        have hretPtr2 : (⟨16, some (⟨0⟩, ())⟩ : ThinPointer BasicProv) =
            ⟨(shared2.mem.memory.allocations[0]'h0_2).addr,
              some (⟨Int.ofNat 0⟩, ())⟩ := by
          rw [ha0_2]; rfl
        have hal16 : retAl.isAligned
            (shared2.mem.memory.allocations[0]'h0_2).addr = true := by
          rw [ha0_2]; exact slotAddr_aligned 8 0 retAl hRetAl3
        rw [hretPtr2] at hwp16
        obtain ⟨shared3, pool3, hmem3, hact3, hpool3, _, hwp17⟩ :=
          runLangWp_naStore_slot hact2 hpool1 h0_2 hbsLen hl0_2 hd0_2 hal16 hwp16
        let thRet : Thread (BasicMem X86_64) :=
          { stack := [(callerDummyFrame pf.fn.calling_convention).jumpToBlock ⟨⟨0⟩⟩],
            state := .Enabled, unwind_payloads := [] }
        have hjmpRet : (liftM (thCaller.jumpToBlock ⟨⟨0⟩⟩) :
            LangStepM (BasicMem X86_64) _).run = .ret (.ok thRet) := rfl
        unfold RunLangWp at hwp17
        rw [hjmpRet] at hwp17
        apply (hwp17 hpool3).2 v
        rcases hpool3 with ⟨_, p3, hpt, _, hpp, hpa⟩
        refine ⟨?_, ?_, hact3, hvOk, ?_⟩
        · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
        · unfold commitStepOutcome; simp only [hpp, hpa]; rfl
        · intro _
          let mRet := commitStepOutcome env (.inl thRet) shared3 pool3
          have h0_3 : 0 < mRet.mem.memory.allocations.length := by
            show 0 < shared3.mem.memory.allocations.length
            rw [hmem3]; dsimp only; rw [List.length_set]; exact h0_2
          refine ⟨h0_3, ?_⟩
          have hdata0 : (mRet.mem.memory.allocations[0]'h0_3).data = bs := by
            show (shared3.mem.memory.allocations[0]'h0_3).data = bs
            simp only [hmem3, List.getElem_set_self]
          rw [hdata0]; exact hdecBs

private theorem boundaryStep_term
    {pf : ParsedFn} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {env : GlobalEnv (BasicMem X86_64)}
    {calleeFr : StackFrame (BasicMem X86_64)}
    {stR : RegFrameState} {term : Terminator}
    {shared0 : SharedMem (BasicMem X86_64)} {pool0 : SchedulerPool (BasicMem X86_64)}
    (hpure : PureLocalScalarFn pf)
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hRetRT : ScalarRoundTrip retTy)
    (hRetLay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hfn : calleeFr.func = pf.fn)
    (hpop : calleeFr.stack_pop_action =
      .BackToCaller (some ⟨⟨0⟩⟩) none ⟨16, some (⟨0⟩, ())⟩)
    (hex : calleeFr.extra = ())
    (hfm : FrameMemSim pf retSz retAl calleeFr.locals stR.locals shared0.mem.memory)
    (hact0 : shared0.mem.active_accesses = [])
    (hpool0 : PoolSingle pool0)
    (hthreads0 : pool0.threads =
      [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
         state := .Enabled, unwind_payloads := [] }])
    (hwf : CoreTermWf pf.fn term = true)
    (hwp :
      let th : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
          state := .Enabled, unwind_payloads := [] }
      RunLangWp
        (fun th1 shared1 pool1 =>
          PoolSingle pool1 →
          CalleeBoundaryInv pf retTy retSz retAl Qmr Amr
            (commitStepOutcome env (.inl th1) shared1 pool1))
        Amr
        (th.evalTerminatorLang env term)
        shared0 pool0) :
    match regStepTerm pf.fn stR term with
    | .next stR' =>
        RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr) stR'
    | .call callee args dest nb locals mem =>
        ∃ P E, FnSpecEnv.empty X86_64 callee args mem P E ∧
          (∀ rv mem', P rv mem' →
            RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Qmr v) (fun _ => Amr)
              ⟨nb, 0, locals.insertOnly dest (some rv), mem'⟩) ∧
          (∀ mem', E mem' → Amr)
    | .returned v _ => Qmr v
    | .abort _ => Amr
    | .ub => False := by
  dsimp only at hwp
  let th : Thread (BasicMem X86_64) :=
    { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
      state := .Enabled, unwind_payloads := [] }
  cases term with
  | Goto target =>
      dsimp only [CoreTermWf] at hwf
      dsimp only [regStepTerm]
      rw [hwf]
      simp only [↓reduceIte]
      let thJmp : Thread (BasicMem X86_64) :=
        { stack := [callerDummyFrame pf.fn.calling_convention,
                    calleeFr.jumpToBlock target],
          state := .Enabled, unwind_payloads := [] }
      have hjmp : (th.evalTerminatorLang env (.Goto target)).run = .ret (.ok thJmp) := rfl
      unfold RunLangWp at hwp
      rw [hjmp] at hwp
      apply (hwp hpool0).1
      rcases hpool0 with ⟨_, p0, hpt, _, hpp, hpa⟩
      refine ⟨calleeFr.jumpToBlock target, ?_, ?_, hact0, hfn, hpop, rfl, rfl, hex, hfm⟩
      · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
      · unfold commitStepOutcome; simp only [hpp, hpa]; rfl
  | Unreachable =>
      dsimp only [regStepTerm]
      exact hwp
  | Switch val cases fallback =>
      dsimp only [CoreTermWf] at hwf
      cases hvalTy : inferCoreExprTy pf.fn 32 val <;> rw [hvalTy] at hwf
      · cases hwf
      · rename_i vty
        cases vty <;> try (cases hwf; done)
        rename_i it
        rw [Bool.and_eq_true] at hwf
        dsimp only [Thread.evalTerminatorLang] at hwp
        obtain ⟨tv, shared1, pool1, hregVal, htvTy, hwfVal, hmem1, hact1,
          hpool1, _, hwp1⟩ :=
          runLangWp_evalValueLang hpure hfn 32 val (.Int it) shared0 pool0 _
            hfm hact0 hpool0 hthreads0 hvalTy hwp
        rcases tv with ⟨vval, vty'⟩
        dsimp only at htvTy hwfVal; subst htvTy
        cases vval with
        | Int i =>
            let target := (cases.get i).getD fallback
            have htargetSome : (pf.fn.blocks.get target).isSome = true := by
              unfold target
              cases hget : cases.get i with
              | none => exact hwf.1
              | some bb =>
                  unfold SpecMap.get at hget
                  split at hget
                  · rename_i k _ hfind
                    cases hget
                    have hmem := List.mem_of_find?_eq_some hfind
                    have hall := (List.all_eq_true.mp hwf.2) _ hmem
                    rw [Bool.and_eq_true] at hall
                    exact hall.2
                  · cases hget
            dsimp only [regStepTerm]
            rw [hregVal]
            dsimp only
            change (match (if (pf.fn.blocks.get target).isSome = true then
                RegOutcome.next { stR with bb := target, stmtIdx := 0 } else .ub) with
              | .next stR' => _ | .call .. => _ | .returned .. => _
              | .abort _ => _ | .ub => _)
            rw [htargetSome]
            simp only [↓reduceIte]
            let thJmp : Thread (BasicMem X86_64) :=
              { stack := [callerDummyFrame pf.fn.calling_convention,
                          calleeFr.jumpToBlock target],
                state := .Enabled, unwind_payloads := [] }
            have hjmp : (liftM (th.jumpToBlock target) :
                LangStepM (BasicMem X86_64) _).run = .ret (.ok thJmp) := rfl
            unfold RunLangWp at hwp1
            dsimp only at hwp1
            change PendingWp _ Amr
              (expandNonAtomic (liftM (th.jumpToBlock target) :
                LangStepM (BasicMem X86_64) _).run) shared1 pool1 at hwp1
            rw [hjmp] at hwp1
            apply (hwp1 hpool1).1
            have hfm1 : FrameMemSim pf retSz retAl calleeFr.locals stR.locals
                shared1.mem.memory := by rw [hmem1]; exact hfm
            rcases hpool1 with ⟨_, p1, hpt, _, hpp, hpa⟩
            refine ⟨calleeFr.jumpToBlock target, ?_, ?_, hact1, hfn, hpop, rfl, rfl, hex, hfm1⟩
            · unfold commitStepOutcome; simp only [hpt, hpa]; rfl
            · unfold commitStepOutcome; simp only [hpp, hpa]; rfl
        | _ => exact False.elim hwfVal
  | Intrinsic iop iargs iret inb =>
      cases iop with
      | Abort =>
          cases iargs with
          | cons _ _ => cases hwf
          | nil =>
              cases iret with
              | Local retLoc =>
                  dsimp only [CoreTermWf] at hwf
                  obtain ⟨rTy, hrTy⟩ := Option.isSome_iff_exists.mp hwf
                  have ⟨_, _, _, hrLay?, _⟩ := hpure.2.2.2.2.2 retLoc rTy hrTy
                  dsimp only [Thread.evalTerminatorLang] at hwp
                  try simp only [bind_assoc] at hwp
                  obtain ⟨_, _, _, _, hrNm, _, _, _, _, _, _, hwp1⟩ :=
                    runLangWp_evalPlaceLocal hfn hfm hrTy hrLay? hwp
                  dsimp only [SpecList.mapStateM, pure_bind, Thread.evalIntrinsicLang,
                    GlobalEnv.evalSharedIntrinsicLang] at hwp1
                  have hck : stR.locals.containsKey retLoc = true := by
                    unfold SpecMap.containsKey; rw [hrNm]; rfl
                  dsimp only [regStepTerm]
                  rw [hrTy, hck]
                  simp only [Option.isSome_some, Bool.and_self, ↓reduceIte]
                  exact hwp1
              | _ => cases hwf
      | Assume =>
          rcases iargs with _ | ⟨condExpr, _ | _⟩
          · cases hwf
          · cases iret with
            | Local retLoc =>
                cases inb with
                | none => cases hwf
                | some nb =>
                    exact boundaryStep_term_assume hpure hfn hpop hex hfm hact0 hpool0
                      hthreads0 hwf hwp
            | _ => cases hwf
          · cases hwf
      | _ => cases hwf
  | Return =>
      exact boundaryStep_term_return hpure hretTy hRetRT hRetLay hfn hpop hex hfm
        hact0 hpool0 hwp
  | _ => cases hwf

/-! ## 4. Closing Knaster-Tarski `FullInv` & Main Theorem `regFuncWp_of_aeneasCallWp` -/

private theorem boundaryStep_all
    {pf : ParsedFn} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {m : Machine (BasicMem X86_64)}
    (hpure : PureLocalScalarFn pf)
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hRetRT : ScalarRoundTrip retTy)
    (hRetLay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hstep : MachineStepWp
      (FullInv (CalleeBoundaryInv pf retTy retSz retAl Qmr Amr) Amr) (fun _ => Amr) m) :
    CalleeBoundaryInv pf retTy retSz retAl Qmr Amr m := by
  have ⟨_, rs', ra', hrl', _, hRetSz8, _⟩ := hRetRT
  rw [hRetLay] at hrl'
  injection hrl' with heq; injection heq with hsEq haEq; subst hsEq haEq
  refine ⟨?_, ?_⟩
  · intro stR hsim
    obtain ⟨calleeFr, hth, hpend, hact, hfn, hpop, hbb, hst, hex, hfm⟩ := hsim
    let th : Thread (BasicMem X86_64) :=
      { stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
        state := .Enabled, unwind_payloads := [] }
    let shared0 : SharedMem (BasicMem X86_64) := ⟨m.mem, m.intptrcast⟩
    let pool0 : SchedulerPool (BasicMem X86_64) :=
      { threads := [th], pending := [none], active_thread := 0, locks := m.locks }
    have hpool0 : PoolSingle pool0 := ⟨th, none, rfl, rfl, rfl, rfl⟩
    have hsuy := machineStepWp_singleThread hth rfl hpend hstep
    have hwp : RunLangWp
        (fun th1 shared1 pool1 =>
          PoolSingle pool1 →
          CalleeBoundaryInv pf retTy retSz retAl Qmr Amr
            (commitStepOutcome m.toGlobalEnv (.inl th1) shared1 pool1))
        Amr (th.stepLang m.toGlobalEnv) shared0 pool0 :=
      pendingWp_of_stepUntilYield m.toGlobalEnv
        (expandNonAtomic (th.stepLang m.toGlobalEnv).run) shared0 pool0 hsuy
    apply RegSafeExec.step_intro
    dsimp only [regStep]
    unfold Thread.stepLang at hwp
    have hcur : th.curFrame = .ret calleeFr := rfl
    have hwp1 := runLangWp_liftPanic_ret hcur hwp
    rw [hfn, hbb] at hwp1
    cases hblk : pf.fn.blocks.get stR.bb with
    | none =>
        exact False.elim
          (runLangWp_liftPanic_panic (specMap_indexAtM_of_none hblk) hwp1)
    | some blk =>
        dsimp only
        have hwp2 := runLangWp_liftPanic_ret (specMap_indexAtM_of_get hblk) hwp1
        dsimp only at hwp2
        obtain ⟨_, _, hbbGet⟩ := hpure.1.2.1 stR.bb blk hblk
        have hbbMem : (stR.bb, blk) ∈ pf.bbEntries := List.mem_of_getElem? hbbGet
        have hblkWf := hpure.1.2.2 (stR.bb, blk) hbbMem
        by_cases hlt : stR.stmtIdx < blk.statements.length
        · have hstmtGet : blk.statements[stR.stmtIdx]? = some (blk.statements[stR.stmtIdx]'hlt) :=
            List.getElem?_eq_getElem hlt
          rw [hstmtGet]
          dsimp only
          have hneLen : (calleeFr.next_stmt == SpecList.len blk.statements) = false := by
            rw [hst]; unfold SpecList.len
            exact beq_eq_false_iff_ne.mpr (fun h => Nat.ne_of_lt hlt (Int.ofNat.inj h))
          rw [hneLen] at hwp2
          simp only [Bool.false_eq_true, ↓reduceIte] at hwp2
          have hidxStmt : SpecList.indexAtM blk.statements calleeFr.next_stmt =
              .ret (blk.statements[stR.stmtIdx]'hlt) := by
            rw [hst]
            unfold SpecList.indexAtM assertM Option.unwrapM
            have hnn : decide (Int.ofNat stR.stmtIdx ≥ 0) = true :=
              decide_eq_true (Int.natCast_nonneg _)
            have htn : (Int.ofNat stR.stmtIdx).toNat = stR.stmtIdx := rfl
            simp only [hnn, ↓reduceIte, htn, hstmtGet]; rfl
          have hwp3 := runLangWp_liftPanic_ret hidxStmt hwp2
          have hstmtWf := hblkWf.1 _ (List.getElem_mem hlt)
          obtain ⟨stR', hregS, hsafe'⟩ :=
            boundaryStep_stmt hpure hRetSz8 hfn hpop hbb hst hex hfm hact hpool0 rfl
              hstmtWf hwp3
          rw [hregS]; exact hsafe'
        · by_cases heqLen : stR.stmtIdx = blk.statements.length
          · have hstmtNone : blk.statements[stR.stmtIdx]? = none :=
              List.getElem?_eq_none (Nat.le_of_eq heqLen.symm)
            rw [hstmtNone]
            have hbeLen : (calleeFr.next_stmt == SpecList.len blk.statements) = true := by
              rw [hst, heqLen]; unfold SpecList.len; exact beq_iff_eq.mpr rfl
            rw [hbeLen] at hwp2
            simp only [↓reduceIte] at hwp2
            exact boundaryStep_term hpure hretTy hRetRT hRetLay hfn hpop hex hfm hact
              hpool0 rfl hblkWf.2 hwp2
          · have hgt : blk.statements.length < stR.stmtIdx := by omega
            have hneLen : (calleeFr.next_stmt == SpecList.len blk.statements) = false := by
              rw [hst]; unfold SpecList.len
              exact beq_eq_false_iff_ne.mpr (fun h => heqLen (Int.ofNat.inj h))
            rw [hneLen] at hwp2
            simp only [Bool.false_eq_true, ↓reduceIte] at hwp2
            have hidxOob : SpecList.indexAtM blk.statements calleeFr.next_stmt =
                specPanic "List::index_at: index out of bounds" := by
              rw [hst]
              unfold SpecList.indexAtM assertM Option.unwrapM
              have hnn : decide (Int.ofNat stR.stmtIdx ≥ 0) = true :=
                decide_eq_true (Int.natCast_nonneg _)
              have htn : (Int.ofNat stR.stmtIdx).toNat = stR.stmtIdx := rfl
              have hnone : blk.statements[stR.stmtIdx]? = none :=
                List.getElem?_eq_none (Nat.le_of_lt hgt)
              simp only [hnn, ↓reduceIte, htn, hnone]; rfl
            exact False.elim (runLangWp_liftPanic_panic hidxOob hwp2)
  · intro v hret
    rcases hret with ⟨hth, hpend, _⟩
    let thRet : Thread (BasicMem X86_64) :=
      { stack := [(callerDummyFrame pf.fn.calling_convention).jumpToBlock ⟨⟨0⟩⟩],
        state := .Enabled, unwind_payloads := [] }
    have hsuy := machineStepWp_singleThread hth rfl hpend hstep
    have hwp := pendingWp_of_stepUntilYield m.toGlobalEnv
      (expandNonAtomic (thRet.stepLang m.toGlobalEnv).run)
      ⟨m.mem, m.intptrcast⟩
      { threads := [thRet], pending := [none], active_thread := 0, locks := m.locks }
      hsuy
    exact False.elim hwp

private theorem stop_implies_calleeBoundaryInv
    {pf : ParsedFn} {retTy : Ty} {retSz : Size} {retAl : Align}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {mRet : Machine (BasicMem X86_64)}
    (hRetRT : ScalarRoundTrip retTy)
    (hRetLay : retTy.layout? X86_64 = some (.Sized retSz retAl))
    (hthStop :
      mRet.threads =
        [{ stack := [] ++ [(callerDummyFrame pf.fn.calling_convention).jumpToBlock ⟨⟨0⟩⟩],
           state := .Enabled, unwind_payloads := [] }])
    (hretPost :
      ∃ rv bs,
        Qmr rv ∧
        retTy.encode X86_64 rv = .ret bs ∧
        (0 < retSz.raw →
          ∃ (hk' : 0 < mRet.mem.memory.allocations.length),
            (mRet.mem.memory.allocations[0]'hk').live = true ∧
            (mRet.mem.memory.allocations[0]'hk').data = bs)) :
    CalleeBoundaryInv pf retTy retSz retAl Qmr Amr mRet := by
  refine ⟨?_, ?_⟩
  · intro stR hactSim
    rcases hactSim with ⟨calleeFr, hthAct, _⟩
    have hthEq0 := hthStop
    rw [hthAct] at hthEq0
    injection hthEq0 with hthEq _
    injection hthEq with hstEq _ _
    cases hstEq
  · intro v hretSim
    obtain ⟨_, _, _, hvOk, hdec0⟩ := hretSim
    obtain ⟨rv, bs, hQrv, hencRv, hslotRv⟩ := hretPost
    have hrvOk := scalarValOk_of_encode_ret hRetRT hencRv
    by_cases hpos : 0 < retSz.raw
    · obtain ⟨h0a, hdecV⟩ := hdec0 hpos
      obtain ⟨_, _, hdataBs⟩ := hslotRv hpos
      have ⟨_, _, _, _, _, _, _, _, _, hencDec, _⟩ := hRetRT
      obtain ⟨bs', hencRv', _, hdecRv⟩ := hencDec rv hrvOk
      rw [hencRv] at hencRv'
      injection hencRv' with hbsEq; subst hbsEq
      have hdataEq : (mRet.mem.memory.allocations[0]'h0a).data = bs := hdataBs
      rw [hdataEq, hdecRv] at hdecV
      injection hdecV with hsomeEq
      injection hsomeEq with hvEq
      subst hvEq
      exact hQrv
    · rcases hRetRT.1 with rfl | rfl | rfl | rfl
      · have hl : (MiniRust.Ty.Int u64IntTy).layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
        rw [hl] at hRetLay
        injection hRetLay with h; injection h with hs _
        subst hs; exact absurd (by decide) hpos
      · have hl : (MiniRust.Ty.Int u8IntTy).layout? X86_64 = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
        rw [hl] at hRetLay
        injection hRetLay with h; injection h with hs _
        subst hs; exact absurd (by decide) hpos
      · have hl : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
        rw [hl] at hRetLay
        injection hRetLay with h; injection h with hs _
        subst hs; exact absurd (by decide) hpos
      · unfold MiniRust.unitTy ScalarValOk at hvOk hrvOk
        cases v with
        | Tuple vs =>
            cases vs with
            | nil =>
                cases rv with
                | Tuple rvs =>
                    cases rvs with
                    | nil => exact hQrv
                    | cons _ _ => exact False.elim hrvOk
                | _ => exact False.elim hrvOk
            | cons _ _ => exact False.elim hvOk
        | _ => exact False.elim hvOk

/-- Backwards adequacy from unmodified AeneasBelt `MiniRust.Machine` (`AeneasMachineCallWp`)
to promoted-local `RegFuncWp` for any `PureLocalScalarFn`. -/
theorem regFuncWp_of_aeneasCallWp {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {argTys : List Ty}
    {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {retTy : Ty}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hArgTys : pf.fn.args.mapM (fun nm => pf.fn.locals.get nm) = some argTys)
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hAeneas : AeneasMachineCallWp pf.fn (args.zip argTys) retTy Qmr Amr) :
    RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new
      (fun v _ => Qmr v) (fun _ => Amr) := by
  let ⟨_, _, hAeneasForall⟩ := hAeneas
  obtain ⟨_, hargIdxs⟩ := parseFn_inv hparse
  obtain ⟨hArgsLen, hArgTysLen, hArgsWf⟩ :=
    args_wf_of_valsRel hpure.1 hpure.2.2.2.2.2 pf.fn.args pf.argIdxs argTys args qArgs
      hargIdxs hArgTys hArgsRel
  have hRetRT := hpure.2.2.2.2.2 pf.fn.ret retTy hretTy
  have ⟨_, retSz, retAl, hRetLay, _, hRetSz8, hRetAl3, _⟩ := hRetRT
  let m0 := mkCallerMachine pf.fn.calling_convention retSz retAl
  have hal16 : retAl.isAligned (16 : Int) = true := slotAddr_aligned 8 0 retAl hRetAl3
  have hfree0 : HasFreeAddr m0.mem.memory := by
    refine ⟨32, by decide, by decide, ?_⟩
    intro a ha _
    simp only [m0, mkCallerMachine, List.mem_singleton] at ha
    subst ha
    dsimp only [callerRetAlloc]
    rw [List.length_replicate]
    exact Int.le_trans (Int.add_le_add_left (Int.ofNat_le.mpr hRetSz8) 16) (by decide)
  have hcreateWp := hAeneasForall m0 [] (callerDummyFrame pf.fn.calling_convention) [] ⟨⟨0⟩⟩
    ⟨16, some (⟨0⟩, ())⟩ 0 retSz retAl rfl rfl rfl rfl hRetLay hal16
    (fun _ => ⟨Nat.zero_lt_succ 0, rfl, rfl, List.length_replicate⟩) hfree0
  obtain ⟨calleeFr, m1, hndCreate, hinitSim⟩ :=
    ndStepsTo_createFrame hpure hretTy hRetRT hRetLay hArgsLen hArgTysLen hArgsWf
  have hreach := hndCreate _ Amr hcreateWp
  let BInv := CalleeBoundaryInv pf retTy retSz retAl Qmr Amr
  let mCall : Machine (BasicMem X86_64) :=
    { m1 with threads :=
        [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
           state := .Enabled, unwind_payloads := [] }] }
  have hfull : FullInv BInv Amr mCall := by
    refine hreach (FullInv BInv Amr) ?_ ?_
    · intro mRet hstop
      obtain ⟨hth, hpend, _, _, _, _, hretPost⟩ := hstop
      unfold FullInv
      rw [hth, hpend]
      exact stop_implies_calleeBoundaryInv hRetRT hRetLay hth hretPost
    · intro m hstep
      unfold FullInv
      cases hth : m.threads with
      | nil => exact True.intro
      | cons th rest =>
          cases rest with
          | cons _ _ => exact True.intro
          | nil =>
              cases hpend : m.pending with
              | nil => exact True.intro
              | cons pendOpt prest =>
                  cases prest with
                  | cons _ _ => cases pendOpt <;> exact True.intro
                  | nil =>
                      cases pendOpt with
                      | none =>
                          exact boundaryStep_all hpure hretTy hRetRT hRetLay hstep
                      | some tr =>
                          intro hthEn
                          have hsuy := machineStepWp_singleThread hth hthEn hpend hstep
                          exact pendingWp_of_stepUntilYield m.toGlobalEnv tr
                            ⟨m.mem, m.intptrcast⟩
                            { threads := [th], pending := [some tr],
                              active_thread := 0, locks := m.locks }
                            hsuy
  have hCallThreads : mCall.threads =
      [{ stack := [callerDummyFrame pf.fn.calling_convention, calleeFr],
         state := .Enabled, unwind_payloads := [] }] := rfl
  have hCallPend : mCall.pending = [none] := by
    rcases hinitSim with ⟨_, _, hp1, _⟩; exact hp1
  unfold FullInv at hfull
  rw [hCallThreads, hCallPend] at hfull
  exact hfull.1 (initRegFrame pf.fn args BasicMemory.new) hinitSim

end

end LeanQbe.T.Frontend.MiniRustSpec
