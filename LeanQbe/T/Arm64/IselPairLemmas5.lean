/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas2
public import LeanQbe.T.Arm64.IselPairLemmas4
public import LeanQbe.T.Arm64.Targ
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Logic.MemLemmas

/-!
# Remaining `armOp*` `PureB` Bounds and `pairTarget` Lowering Correctness (`IselPairLemmas5`)

1. Completes `PureIns` bounds for `armZeroCmpIns?`, `armCmpOp*`, `armSelect*`, `armAddcOpIns`,
   `armSubbOpIns`, `armMulwOpIns`, `armFunnelOpIns`, `armOpIns`, and `PureB` for
   `armOp`, `armOpScr`, `armOpAddrScr`.
2. Lifts `armFrameSpec`, `armGprSpec`, and `armGprSpecExt` to `pairTarget : Target`.
3. Proves `lowerFn_pair_correct`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

/-! ## 1. Remaining `armOp*` `PureB` Bounds -/

theorem armZeroCmpIns?_pure {o n rx dst ci cl}
    (h : armZeroCmpIns? o n rx dst = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armZeroCmpIns?] at h
  cases o with
  | slt =>
    cases dst with
    | vec v => cases v
    | flag _ => exact absurd h (by simp)
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg d =>
        dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        refine PureIns.bound 2 (PureIns.single ?_) (by decide)
        generalize armWidthOf n = rw; cases rw <;> rfl
  | sge =>
    cases dst with
    | vec v => cases v
    | flag _ => exact absurd h (by simp)
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg d =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.two rfl rfl
        · exact absurd h (by simp)
  | eq | ne =>
    dsimp only at h; split at h
    · cases dst with
      | vec v => cases v
      | flag c =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 2 (PureIns.single rfl) (by decide)
        · exact absurd h (by simp)
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg d =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact PureIns.two rfl (armCset64I_pure d _)
    · exact absurd h (by simp)
  | ule | ugt =>
    cases dst with
    | vec v => cases v
    | flag _ => cases h
    | gpr r => cases r with
      | SP => cases h
      | reg d =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact PureIns.two rfl (armCset64I_pure d _)
        · exact absurd h (by simp)
  | _ => exact absurd h (by simp)

private theorem armCmpDstScr_pure {cmpCode : List Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond Ty.bool} {scrOut : List (Reg × BitVec 64)}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (hc : PureIns 7 cmpCode)
    (hm : (match dst with
      | PDst.flag c => if (c == cond) = true then
          some (cmpCode, maskNZCV, scrOut) else none
      | PDst.gpr (XRegOrSp.reg d) =>
          some (cmpCode ++ [armCset64I d cond], maskNZCV, scrOut)
      | PDst.gpr XRegOrSp.SP => none
      | PDst.vec _ => none) = some (ci, cl, scr')) : PureIns 8 ci := by
  cases dst with
  | vec v => cases v
  | flag c =>
    dsimp only at hm; split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _, _⟩
      exact PureIns.bound 8 hc (by decide)
    · exact absurd hm (by simp)
  | gpr r => cases r with
    | SP => exact absurd hm (by simp)
    | reg d =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _, _⟩
      exact hc.append (PureIns.single (armCset64I_pure d cond))

theorem armCmpOpScrIns_pure {scr o n pa pb dst ci cl scr'}
    (h : armCmpOpScrIns scr o n pa pb dst = some (ci, cl, scr')) : PureIns 8 ci := by
  dsimp only [armCmpOpScrIns] at h
  split at h
  · exact absurd h (by simp)
  · cases pa with
    | vec v => cases v
    | gpr r => cases r with
      | reg ra => cases pb with
        | vec v => cases v
        | imm cb =>
          dsimp only at h; split at h
          · cases hz : armZeroCmpIns? o n ra dst with
            | some p =>
              rcases p with ⟨ci0, cl0⟩
              rw [hz] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩
              exact PureIns.bound 8 (armZeroCmpIns?_pure hz) (by decide)
            | none =>
              rw [hz] at h; dsimp only at h; split at h
              · cases hc : armCmpImmIns? (armWidthOf n) ra cb with
                | none => rw [hc] at h; exact absurd h (by simp)
                | some _ =>
                  rw [hc] at h
                  exact armCmpDstScr_pure (PureIns.bound 7 (armCmpImmIns?_pure hc) (by decide)) h
              · split at h
                · exact armCmpDstScr_pure (PureIns.bound 7 (PureIns.single rfl) (by decide)) h
                · cases hc : armCmpImmIns? RegWidth.W32 XReg.X16 0#32 with
                  | none => rw [hc] at h; exact absurd h (by simp)
                  | some _ =>
                    rw [hc] at h
                    refine armCmpDstScr_pure (PureIns.bound 7
                      (PureIns.cons ?_ (armCmpImmIns?_pure hc)) (by decide)) h
                    exact rfl
          · split at h
            · cases hc : armCmpImmIns? (armWidthOf n) ra cb with
              | some _ =>
                rw [hc] at h
                exact armCmpDstScr_pure (PureIns.bound 7 (armCmpImmIns?_pure hc) (by decide)) h
              | none =>
                rw [hc] at h; simp only [Bind.bind] at h
                rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb', rb, scr1⟩, hb, h⟩
                refine armCmpDstScr_pure (PureIns.bound 7 ((armArgInScr_pure hb).append
                  (PureIns.single ?_)) (by decide)) h
                generalize armWidthOf n = rw; cases rw <;> rfl
            · cases hc : armCmpImmIns? RegWidth.W32 XReg.X16 _ with
              | some _ =>
                rw [hc] at h
                refine armCmpDstScr_pure (PureIns.bound 7
                  (PureIns.cons ?_ (armCmpImmIns?_pure hc)) (by decide)) h
                exact armExt32I_pure _ n XReg.X16 ra
              | none =>
                rw [hc] at h; dsimp only at h
                refine armCmpDstScr_pure (PureIns.bound 7
                  (PureIns.cons ?_ ((armMovImmScr_pure _ XReg.X17 _).append
                    (PureIns.single ?_))) (by decide)) h
                · exact armExt32I_pure _ n XReg.X16 ra
                · rfl
        | gpr _ =>
          dsimp only at h; simp only [Bind.bind] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra', _⟩, ha, h⟩
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb, _⟩, hb, h⟩
          split at h
          · refine armCmpDstScr_pure (PureIns.bound 7 (((armArgInScr_pure ha).append
              (armArgInScr_pure hb)).append (PureIns.single ?_)) (by decide)) h
            generalize armWidthOf n = rw; cases rw <;> rfl
          · refine armCmpDstScr_pure (((armArgInScr_pure ha).append (armArgInScr_pure hb)).append
              (PureIns.cons ?_ (PureIns.two ?_ ?_))) h
            · exact armExt32I_pure _ n XReg.X16 ra'
            · exact armExt32I_pure _ n XReg.X17 rb
            · rfl
      | SP =>
        dsimp only at h; simp only [Bind.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra, _⟩, ha, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb, _⟩, hb, h⟩
        split at h
        · refine armCmpDstScr_pure (PureIns.bound 7 (((armArgInScr_pure ha).append
            (armArgInScr_pure hb)).append (PureIns.single ?_)) (by decide)) h
          generalize armWidthOf n = rw; cases rw <;> rfl
        · refine armCmpDstScr_pure (((armArgInScr_pure ha).append (armArgInScr_pure hb)).append
            (PureIns.cons ?_ (PureIns.two ?_ ?_))) h
          · exact armExt32I_pure _ n XReg.X16 ra
          · exact armExt32I_pure _ n XReg.X17 rb
          · rfl
    | imm ca => cases pb with
      | vec v => cases v
      | gpr r => cases r with
        | reg rb =>
          dsimp only at h; split at h
          · cases hz : armZeroCmpIns? o.swap n rb dst with
            | some p =>
              rcases p with ⟨ci0, cl0⟩
              rw [hz] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩
              exact PureIns.bound 8 (armZeroCmpIns?_pure hz) (by decide)
            | none =>
              rw [hz] at h; dsimp only at h; split at h
              · cases hc : armCmpImmIns? (armWidthOf n) rb ca with
                | none => rw [hc] at h; exact absurd h (by simp)
                | some _ =>
                  rw [hc] at h
                  exact armCmpDstScr_pure (PureIns.bound 7 (armCmpImmIns?_pure hc) (by decide)) h
              · split at h
                · exact armCmpDstScr_pure (PureIns.bound 7 (PureIns.single rfl) (by decide)) h
                · cases hc : armCmpImmIns? RegWidth.W32 XReg.X16 0#32 with
                  | none => rw [hc] at h; exact absurd h (by simp)
                  | some _ =>
                    rw [hc] at h
                    refine armCmpDstScr_pure (PureIns.bound 7
                      (PureIns.cons ?_ (armCmpImmIns?_pure hc)) (by decide)) h
                    exact rfl
          · split at h
            · cases hc : armCmpImmIns? (armWidthOf n) rb ca with
              | some _ =>
                rw [hc] at h
                exact armCmpDstScr_pure (PureIns.bound 7 (armCmpImmIns?_pure hc) (by decide)) h
              | none =>
                rw [hc] at h; simp only [Bind.bind] at h
                rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca', ra, scr1⟩, ha, h⟩
                refine armCmpDstScr_pure (PureIns.bound 7 ((armArgInScr_pure ha).append
                  (PureIns.single ?_)) (by decide)) h
                generalize armWidthOf n = rw; cases rw <;> rfl
            · cases hc : armCmpImmIns? RegWidth.W32 XReg.X16 _ with
              | some _ =>
                rw [hc] at h
                refine armCmpDstScr_pure (PureIns.bound 7
                  (PureIns.cons ?_ (armCmpImmIns?_pure hc)) (by decide)) h
                exact armExt32I_pure _ n XReg.X16 rb
              | none =>
                rw [hc] at h; dsimp only at h
                refine armCmpDstScr_pure (PureIns.bound 7
                  (PureIns.cons ?_ ((armMovImmScr_pure _ XReg.X17 _).append
                    (PureIns.single ?_))) (by decide)) h
                · exact armExt32I_pure _ n XReg.X16 rb
                · rfl
        | SP =>
          dsimp only at h; simp only [Bind.bind] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca', ra, _⟩, ha, h⟩
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb, _⟩, hb, h⟩
          split at h
          · refine armCmpDstScr_pure (PureIns.bound 7 (((armArgInScr_pure ha).append
              (armArgInScr_pure hb)).append (PureIns.single ?_)) (by decide)) h
            generalize armWidthOf n = rw; cases rw <;> rfl
          · refine armCmpDstScr_pure (((armArgInScr_pure ha).append (armArgInScr_pure hb)).append
              (PureIns.cons ?_ (PureIns.two ?_ ?_))) h
            · exact armExt32I_pure _ n XReg.X16 ra
            · exact armExt32I_pure _ n XReg.X17 rb
            · rfl
      | imm _ =>
        dsimp only at h; simp only [Bind.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca', ra, _⟩, ha, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb, _⟩, hb, h⟩
        split at h
        · refine armCmpDstScr_pure (PureIns.bound 7 (((armArgInScr_pure ha).append
            (armArgInScr_pure hb)).append (PureIns.single ?_)) (by decide)) h
          generalize armWidthOf n = rw; cases rw <;> rfl
        · refine armCmpDstScr_pure (((armArgInScr_pure ha).append (armArgInScr_pure hb)).append
            (PureIns.cons ?_ (PureIns.two ?_ ?_))) h
          · exact armExt32I_pure _ n XReg.X16 ra
          · exact armExt32I_pure _ n XReg.X17 rb
          · rfl

theorem armCmpOpIns_pure {o n pa pb dst ci cl}
    (h : armCmpOpIns o n pa pb dst = some (ci, cl)) : PureIns 8 ci := by
  dsimp only [armCmpOpIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl', s'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
  exact armCmpOpScrIns_pure h1

private theorem ite_eq_some_or {α : Type _} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) : a = some x ∨ b = some x := by
  cases c <;> simp_all

private theorem armSelectCondScrIns_pure {scr n cond pa pb d ci scr'}
    (h : armSelectCondScrIns scr n cond pa pb d = some (ci, scr')) : PureIns 5 ci := by
  dsimp only [armSelectCondScrIns] at h
  cases pa with
  | vec v => cases v
  | imm _ => cases pb with
    | vec v => cases v
    | imm _ =>
      dsimp only at h
      repeat'
        first
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
           first
             | exact PureIns.bound 5 (armMovImmI_pure d _) (by decide)
             | (refine PureIns.bound 5 (PureIns.single ?_) (by decide)
                generalize armWidthOf n = rw; cases rw <;> rfl))
        | (simp only [Bind.bind] at h
           rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, r1, scr1⟩, h1, h⟩
           first
             | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                refine PureIns.bound 5 ((armArgInScr_pure h1).append (PureIns.single ?_))
                  (by decide)
                generalize armWidthOf n = rw; cases rw <;> rfl)
             | (rcases Option.bind_eq_some_iff.mp h with ⟨⟨c2, r2, scr2⟩, h2, h⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                refine ((armArgInScr_pure h1).append (armArgInScr_pure h2)).append
                  (PureIns.single ?_)
                generalize armWidthOf n = rw; cases rw <;> rfl))
        | (rcases ite_eq_some_or h with h | h)
    | gpr r => cases r with
      | SP =>
        dsimp only at h; simp only [Bind.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, r1, scr1⟩, h1, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨c2, r2, scr2⟩, h2, h⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        refine ((armArgInScr_pure h1).append (armArgInScr_pure h2)).append (PureIns.single ?_)
        generalize armWidthOf n = rw; cases rw <;> rfl
      | reg rb =>
        dsimp only at h
        repeat'
          first
          | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
             refine PureIns.bound 5 (PureIns.single ?_) (by decide)
             generalize armWidthOf n = rw; cases rw <;> rfl)
          | (simp only [Bind.bind] at h
             rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, r1, scr1⟩, h1, h⟩
             simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
             refine PureIns.bound 5 ((armArgInScr_pure h1).append (PureIns.single ?_))
               (by decide)
             generalize armWidthOf n = rw; cases rw <;> rfl)
          | (rcases ite_eq_some_or h with h | h)
  | gpr r => cases r with
    | SP =>
      dsimp only at h; simp only [Bind.bind] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, r1, scr1⟩, h1, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨c2, r2, scr2⟩, h2, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      refine ((armArgInScr_pure h1).append (armArgInScr_pure h2)).append (PureIns.single ?_)
      generalize armWidthOf n = rw; cases rw <;> rfl
    | reg ra => cases pb with
      | vec v => cases v
      | imm _ =>
        dsimp only at h
        repeat'
          first
          | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
             refine PureIns.bound 5 (PureIns.single ?_) (by decide)
             generalize armWidthOf n = rw; cases rw <;> rfl)
          | (simp only [Bind.bind] at h
             rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, r1, scr1⟩, h1, h⟩
             simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
             refine PureIns.bound 5 ((armArgInScr_pure h1).append (PureIns.single ?_))
               (by decide)
             generalize armWidthOf n = rw; cases rw <;> rfl)
          | (rcases ite_eq_some_or h with h | h)
      | gpr _ =>
        dsimp only at h; simp only [Bind.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, r1, scr1⟩, h1, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨c2, r2, scr2⟩, h2, h⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        refine ((armArgInScr_pure h1).append (armArgInScr_pure h2)).append (PureIns.single ?_)
        generalize armWidthOf n = rw; cases rw <;> rfl

theorem armSelectOpScrIns_pure {scr n pc pa pb d ci cl scr'}
    (h : armSelectOpScrIns scr n pc pa pb d = some (ci, cl, scr')) : PureIns 6 ci := by
  dsimp only [armSelectOpScrIns] at h
  split at h
  · exact absurd h (by simp)
  · cases pc with
    | vec v => cases v
    | imm b =>
      cases b <;> dsimp only at h
      all_goals
        rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl'⟩, h1, h2⟩
        simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _, _⟩
        exact PureIns.bound 6 (armCopyBitsIns_pure h1) (by decide)
    | flag cond =>
      simp only [Bind.bind] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨sel, scr1⟩, hsel, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
      exact PureIns.bound 6 (armSelectCondScrIns_pure hsel) (by decide)
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg rc =>
        simp only [Bind.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨sel, scr1⟩, hsel, h⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        exact PureIns.cons rfl (armSelectCondScrIns_pure hsel)

theorem armSelectOpIns_pure {n pc pa pb d ci cl}
    (h : armSelectOpIns n pc pa pb d = some (ci, cl)) : PureIns 6 ci := by
  dsimp only [armSelectOpIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl', s'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
  exact armSelectOpScrIns_pure h1

theorem armAddcOpIns_pure {n pa pb cin d cout vh ci cl}
    (h : armAddcOpIns n pa pb cin d cout vh = some (ci, cl)) : PureIns 8 ci := by
  dsimp only [armAddcOpIns] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Bind.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨m, hm, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    have hp' : PureIns 1 p := by
      cases cout with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd hp (by simp)
        | reg dc =>
          dsimp only at hp; split at hp
          · exact absurd hp (by simp)
          · simp only [Option.some.injEq] at hp; subst hp
            exact PureIns.single (armCset64I_pure dc ArmCond.cs)
      | flag c => cases c with
        | cs =>
          dsimp only at hp; simp only [Option.some.injEq] at hp; subst hp
          exact ⟨by decide, fun _ hi => by simp at hi⟩
        | _ => exact absurd hp (by simp)
    have hm' : PureIns 7 m := by
      cases cin with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd hm (by simp)
        | reg rc =>
          dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
          refine PureIns.bound 7 ((PureIns.two rfl rfl).append
            (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
              (PureIns.single ?_))) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
      | imm b => cases b with
        | false =>
          dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
          refine PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single ?_)) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
        | true =>
          dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
          refine PureIns.bound 7 ((PureIns.single rfl).append
            (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
              (PureIns.single ?_))) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
      | flag c => cases c with
        | cs =>
          dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
          refine PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single ?_)) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
        | _ => exact absurd hm (by simp)
    exact hm'.append hp'

theorem armSubbOpIns_pure {n pa pb bin d bout vh ci cl}
    (h : armSubbOpIns n pa pb bin d bout vh = some (ci, cl)) : PureIns 8 ci := by
  dsimp only [armSubbOpIns] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Bind.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨m, hm, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    have hp' : PureIns 1 p := by
      cases bout with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd hp (by simp)
        | reg dc =>
          dsimp only at hp; split at hp
          · exact absurd hp (by simp)
          · simp only [Option.some.injEq] at hp; subst hp
            exact PureIns.single (armCset64I_pure dc ArmCond.cc)
      | flag c => cases c with
        | cc =>
          dsimp only at hp; simp only [Option.some.injEq] at hp; subst hp
          exact ⟨by decide, fun _ hi => by simp at hi⟩
        | _ => exact absurd hp (by simp)
    have hm' : PureIns 7 m := by
      cases bin with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd hm (by simp)
        | reg rc =>
          dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
          refine PureIns.bound 7 ((PureIns.two rfl rfl).append
            (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
              (PureIns.single ?_))) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
      | imm b => cases b with
        | false =>
          dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
          refine PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single ?_)) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
        | true =>
          dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
          refine PureIns.bound 7 ((PureIns.single rfl).append
            (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
              (PureIns.single ?_))) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
      | flag c => cases c with
        | cc =>
          dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
          refine PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single ?_)) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
        | _ => exact absurd hm (by simp)
    exact hm'.append hp'

theorem armMulwOpIns_pure {isSigned n pa pb dlo dhi ci cl}
    (h : armMulwOpIns isSigned n pa pb dlo dhi = some (ci, cl)) : PureIns 7 ci := by
  dsimp only [armMulwOpIns] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Bind.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
        (PureIns.two (by cases isSigned <;> rfl) rfl)) (by decide)
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
          (PureIns.two (by cases isSigned <;> rfl) rfl)) (by decide)
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.two rfl (by cases isSigned <;> rfl))) (by decide)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact ((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.cons (by cases isSigned <;> rfl) (PureIns.two rfl rfl))

theorem armFunnelOpIns_pure {isLeft n pa pb pc d ci cl}
    (h : armFunnelOpIns isLeft n pa pb pc d = some (ci, cl)) : PureIns 10 ci := by
  dsimp only [armFunnelOpIns] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Bind.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
    cases pc with
    | vec v => cases v
    | imm cc =>
      dsimp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          refine PureIns.bound 10 ((armArgInIns_pure ha).append (PureIns.single ?_)) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          refine PureIns.bound 10 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single ?_)) (by decide)
          generalize armWidthOf n = rw; cases rw <;> rfl
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        refine PureIns.bound 10 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
          (PureIns.single ?_)) (by decide)
        generalize armWidthOf n = rw; cases rw <;> rfl
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg rc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        have h6 : ∀ (a b c e f g : Instr), isPureInstr a = true → isPureInstr b = true →
            isPureInstr c = true → isPureInstr e = true → isPureInstr f = true →
            isPureInstr g = true → PureIns 6 [a, b, c, e, f, g] :=
          fun a b c e f g ha' hb' hc' he' hf' hg' =>
            PureIns.cons ha' (PureIns.cons hb' (PureIns.cons hc'
              (PureIns.cons he' (PureIns.two hf' hg'))))
        cases pa with
        | vec v => cases v
        | imm _ | gpr _ =>
          cases pb with
          | vec v => cases v
          | imm _ | gpr _ =>
            cases isLeft <;> dsimp only <;>
              (try rw [ite_eq_right Bool.false_ne_true]) <;>
              (try rw [ite_eq_left rfl]) <;>
              (refine ((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
                 (h6 _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
               (generalize armWidthOf n = rw; cases rw <;> rfl))

theorem armOpIns_pure {sig rs} {code : OpCode sig rs} {pas dsts vh ci cl}
    (h : armOpIns code pas dsts vh = some (ci, cl)) : PureIns 10 ci := by
  dsimp only [armOpIns] at h
  cases code with
  | copy t => cases t with
    | bool =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v | flag _ => exact absurd h (by simp)
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ => exact PureIns.bound 10 (armBoolOpIns_pure h) (by decide)
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ =>
          dsimp only at h; split at h <;>
          first
            | exact absurd h (by simp)
            | exact PureIns.bound 10 (armCopyBitsIns_pure h) (by decide)
    | _ => exact absurd h (by simp)
  | and t | or t | xor t => cases t with
    | bool =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v | flag _ => exact absurd h (by simp)
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ => exact PureIns.bound 10 (armBoolOpIns_pure h) (by decide)
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ =>
          first
            | exact PureIns.bound 10 (armBinOpFlagsIns_pure h) (by decide)
            | exact PureIns.bound 10 (armBinOpIns_pure h) (by decide)
    | _ => exact absurd h (by simp)
  | not t => cases t with
    | bool =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v | flag _ => exact absurd h (by simp)
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ => exact PureIns.bound 10 (armBoolOpIns_pure h) (by decide)
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ =>
          rcases pas with ⟨pa, ⟨⟩⟩; dsimp only at h; split at h
          · exact absurd h (by simp)
          · cases pa with
            | vec v => cases v
            | gpr r => cases r with
              | SP => exact absurd h (by simp)
              | reg _ =>
                dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                refine PureIns.bound 10 (PureIns.single ?_) (by decide)
                generalize armWidthOf _ = rw; cases rw <;> rfl
            | imm _ =>
              dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩; exact PureIns.bound 10 (armMovImmI_pure _ _) (by decide)
    | _ => exact absurd h (by simp)
  | bitcast t1 t2 _ => cases t1 with
    | bits _ => cases t2 with
      | bits _ =>
        rcases dsts with ⟨d, ⟨⟩⟩; cases d with
        | vec v => cases v
        | gpr r => cases r with
          | SP => exact absurd h (by simp)
          | reg _ =>
            dsimp only at h; split at h <;>
            first
              | exact absurd h (by simp)
              | exact PureIns.bound 10 (armCopyBitsIns_pure h) (by decide)
      | _ => exact absurd h (by simp)
    | _ => exact absurd h (by simp)
  | zext _ _ =>
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ => dsimp only at h; exact PureIns.bound 10 (armZextOpIns_pure h) (by decide)
  | sext _ _ =>
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ => dsimp only at h; exact PureIns.bound 10 (armSextOpIns_pure h) (by decide)
  | trunc _ _ =>
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ => dsimp only at h; exact PureIns.bound 10 (armTruncOpIns_pure h) (by decide)
  | ofBool _ =>
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ => dsimp only at h; exact PureIns.bound 10 (armOfBoolOpIns_pure h) (by decide)
  | add t | sub t | mul t => cases t with
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ =>
          first
            | exact PureIns.bound 10 (armBinOpFlagsIns_pure h) (by decide)
            | exact PureIns.bound 10 (armBinOpIns_pure h) (by decide)
    | _ => cases h
  | neg t => cases t with
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ =>
          rcases pas with ⟨pa, ⟨⟩⟩; dsimp only at h; split at h
          · cases h
          · cases pa with
            | vec v => cases v
            | imm _ =>
              try dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩; exact PureIns.bound 10 (armMovImmI_pure _ _) (by decide)
            | gpr r => cases r with
              | SP => cases h
              | reg _ =>
                try dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                refine PureIns.bound 10 (PureIns.single ?_) (by decide)
                generalize armWidthOf _ = rw; cases rw <;> rfl
    | _ => cases h
  | shl t | lshr t | ashr t => cases t with
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ => exact PureIns.bound 10 (armShiftOpIns_pure h) (by decide)
    | _ => cases h
  | rotl t | rotr t => cases t with
    | bits _ =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => dsimp only at h; cases h
        | reg _ => dsimp only at h; exact PureIns.bound 10 (armRotOpIns_pure h) (by decide)
    | _ => cases h
  | udiv _ | udiv0 _ | sdiv _ | sdiv0 _ | urem _ | urem0 _ | srem _ | srem0 _ =>
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ => dsimp only at h; exact PureIns.bound 10 (armDivRemOpIns_pure h) (by decide)
  | bswap t => cases t with
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ =>
          dsimp only at h; split at h
          · exact absurd h (by simp)
          · simp only [Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            refine PureIns.bound 10 ((armArgInIns_pure ha).append (PureIns.single ?_))
              (by decide)
            split
            · rfl
            · split <;> rfl
    | _ => cases h
  | clz _ | cls _ | rbit _ =>
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ =>
        dsimp only at h; split at h
        · exact absurd h (by simp)
        · simp only [Bind.bind] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          refine PureIns.bound 10 ((armArgInIns_pure ha).append (PureIns.single ?_)) (by decide)
          generalize armWidthOf _ = rw; cases rw <;> rfl
  | ctz _ =>
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ =>
        dsimp only at h; split at h
        · exact absurd h (by simp)
        · simp only [Bind.bind] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          refine PureIns.bound 10 ((armArgInIns_pure ha).append (PureIns.two ?_ ?_)) (by decide) <;>
          (generalize armWidthOf _ = rw; cases rw <;> rfl)
  | cmp _ t1 t2 ht => cases t1 with
    | bits _ => cases ht; dsimp only at h; exact PureIns.bound 10 (armCmpOpIns_pure h) (by decide)
    | _ => cases h
  | select t => cases t with
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h (by simp)
        | reg _ => dsimp only at h; exact PureIns.bound 10 (armSelectOpIns_pure h) (by decide)
    | _ => cases h
  | addc _ =>
    rcases dsts with ⟨d, cout, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ => dsimp only at h; exact PureIns.bound 10 (armAddcOpIns_pure h) (by decide)
  | subb _ =>
    rcases dsts with ⟨d, bout, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ => dsimp only at h; exact PureIns.bound 10 (armSubbOpIns_pure h) (by decide)
  | umulw _ | smulw _ =>
    rcases dsts with ⟨d1, d2, ⟨⟩⟩; cases d1 with
    | vec v => cases v
    | gpr r1 => cases r1 with
      | SP => exact absurd h (by simp)
      | reg _ => cases d2 with
        | vec v => cases v
        | gpr r2 => cases r2 with
          | SP => exact absurd h (by simp)
          | reg _ => dsimp only at h; exact PureIns.bound 10 (armMulwOpIns_pure h) (by decide)
  | fshl _ | fshr _ =>
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ => dsimp only at h; exact armFunnelOpIns_pure h
  | prefetch _ =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨⟩
    dsimp only at h; simp only [Bind.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    exact PureIns.bound 10 ((armArgInIns_pure ha).append (PureIns.single rfl)) (by decide)
  | _ => cases h

private theorem armOpAddrScrFast?_pure {scr sa sig rs} {code : OpCode sig rs}
    {pas dsts vh res ci cl scr' sa'}
    (h1 : armOpAddrScrFast? scr sa code pas dsts vh = some res)
    (h2 : res = some (ci, cl, scr', sa')) : PureB ci := by
  subst h2
  dsimp only [armOpAddrScrFast?] at h1
  cases code with
  | add t | sub t | mul t | and t | or t | xor t => cases t with
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h1 (by simp)
        | reg _ =>
          dsimp only at h1; simp only [Option.some.injEq] at h1
          rcases Option.map_eq_some_iff.mp h1 with ⟨⟨ins, cl'', s''⟩, ha, hb⟩
          simp only [Prod.mk.injEq] at hb; rcases hb with ⟨rfl, _, _, _⟩
          first
            | exact (armBinOpFlagsScrIns_pure ha).emitClean (by decide)
            | exact (armBinOpScrIns_pure ha).emitClean (by decide)
    | _ => cases h1
  | cmp _ t1 t2 ht => cases t1 with
    | bits _ =>
      cases ht; dsimp only at h1; simp only [Option.some.injEq] at h1
      rcases Option.map_eq_some_iff.mp h1 with ⟨⟨ins, cl'', s''⟩, ha, hb⟩
      simp only [Prod.mk.injEq] at hb; rcases hb with ⟨rfl, _, _, _⟩
      exact (armCmpOpScrIns_pure ha).emitClean (by decide)
    | _ => cases h1
  | select t => cases t with
    | bits _ =>
      rcases dsts with ⟨d, ⟨⟩⟩; cases d with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact absurd h1 (by simp)
        | reg _ =>
          dsimp only at h1; simp only [Option.some.injEq] at h1
          rcases Option.map_eq_some_iff.mp h1 with ⟨⟨ins, cl'', s''⟩, ha, hb⟩
          simp only [Prod.mk.injEq] at hb; rcases hb with ⟨rfl, _, _, _⟩
          exact (armSelectOpScrIns_pure ha).emitClean (by decide)
    | _ => cases h1
  | _ => cases h1

theorem armOpAddrScr_pureB {scr sa sig rs} {code : OpCode sig rs}
    {pas dsts vh ci cl scr' sa'}
    (h : armOpAddrScr scr sa code pas dsts vh = some (ci, cl, scr', sa')) : PureB ci := by
  dsimp only [armOpAddrScr] at h
  cases hf : armOpAddrScrFast? scr sa code pas dsts vh with
  | some res =>
    rw [hf] at h; exact armOpAddrScrFast?_pure hf h
  | none =>
    rw [hf] at h
    rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl'⟩, h1, h2⟩
    simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _, _, _⟩
    exact PureB.of_emitCleanPair (n := 10) h1 (fun _ _ => armOpIns_pure) (by decide)

theorem armOpScr_pureB {scr sig rs} {code : OpCode sig rs}
    {pas dsts vh ci cl scr'}
    (h : armOpScr scr code pas dsts vh = some (ci, cl, scr')) : PureB ci := by
  dsimp only [armOpScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨c, cl', s', sa'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _, _⟩
  exact armOpAddrScr_pureB h1

theorem armOp_pureB {sig rs} {code : OpCode sig rs}
    {pas dsts vh ci cl}
    (h : armOp code pas dsts vh = some (ci, cl)) : PureB ci :=
  PureB.of_emitCleanPair (n := 10) h (fun _ _ => armOpIns_pure) (by decide)

/-! ## 2. Lifting Control Flow and `FallsTo` to `pairMach` -/

private theorem eventually_bind {State : Type} {trans : State → _root_.Post → Prop}
    {P Q : State → Prop} {s : State}
    (h1 : Eventually trans P s) (h2 : ∀ st, P st → Eventually trans Q st) :
    Eventually trans Q s :=
  Eventually.rec h2 (fun initial mid_p htr _ ih => Eventually.step initial mid_p htr ih) h1

private theorem eventually_mono {State : Type} {trans : State → _root_.Post → Prop}
    {P Q : State → Prop} {s : State}
    (h1 : Eventually trans P s) (h2 : ∀ st, P st → Q st) : Eventually trans Q s :=
  eventually_bind h1 fun st hp => Eventually.done st (h2 st hp)

private theorem pair_fallsTo_of_arm {hp : PairHost} {k : Nat} {c : List Directive}
    {gClob : List Reg} {vClob : List Empty} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : PairState → Prop}
    (hpure : PureB c)
    (harm : ∀ {h : Host} {k' : Nat} {post' : MachineState → Prop},
      armMach.FallsTo armCondReads h k' c gClob vClob fClob s Q post') :
    pairMach.FallsTo armCondReads hp k c gClob vClob fClob s Q post :=
  lift_local_fallsTo hpure.2 hpure.1 harm

private theorem pair_labelAddr_inv {hp : PairHost} {j : Nat} {l : Sym}
    (hlab : pairMach.labelAddr hp l = pairMach.addrOf hp j) :
    ∃ j', armMach.labelAddr hp.base l = armMach.addrOf hp.base j' ∧
      pairMach.addrOf hp j = PairAddr.real (armMach.addrOf hp.base j') := by
  dsimp only [pairMach, pairAddrOf] at hlab ⊢
  by_cases hj : j < hp.k0
  · simp only [hj, ↓reduceIte, PairAddr.real.injEq] at hlab ⊢; exact ⟨j, hlab, rfl⟩
  · simp only [hj, ↓reduceIte] at hlab ⊢
    cases hm : mapChunksPos (pairChunks hp.origCode) 0 (j - hp.k0) with
    | inl cIdx =>
      rw [hm] at hlab; simp only [PairAddr.real.injEq] at hlab
      exact ⟨hp.k0 + cIdx, hlab, rfl⟩
    | inr cIdx => rw [hm] at hlab; cases hlab

private theorem lift_local_run {hp : PairHost} {k : Nat} {c : List Directive}
    {s : MachineData} {post : PairState → Prop}
    (hc : c.IsInfixAt (origProg hp) k) (hnp : NonPair c)
    (harm : ∀ {post' : MachineState → Prop},
      (∀ st, post' st ↔ Eventually (pairMach.step hp) post ⟨st.data, PairAddr.real st.pc⟩) →
      c.IsInfixAt (armMach.prog hp.base) (baseIdxOf hp k) →
      pairAddrOf hp k = PairAddr.real (armMach.addrOf hp.base (baseIdxOf hp k)) →
      pairAddrOf hp (k + c.length) =
        PairAddr.real (armMach.addrOf hp.base (baseIdxOf hp k + c.length)) →
      armMach.Run hp.base (baseIdxOf hp k) s post') :
    pairMach.Run hp k s post := by
  rcases nonpair_infix_map hc hnp.1 hnp.2 with ⟨hc', hstart, hend⟩
  let post' : MachineState → Prop := fun st =>
    Eventually (pairMach.step hp) post ⟨st.data, PairAddr.real st.pc⟩
  have hr := eventually_pair_of_arm hp (harm (fun _ => Iff.rfl) hc' hstart hend)
  dsimp only [Machine.Run, pairMach] at hr ⊢
  rw [hstart]
  refine eventually_bind hr fun st hst => ?_
  rcases st with ⟨sd, pc⟩
  cases pc with
  | real a => exact hst
  | mid _ => exact False.elim hst

private theorem lift_branch_run {hp : PairHost} {k j : Nat} {l : Sym} {c : List Directive}
    {fClob : FlagMask} (vb : Bool) {s : MachineData} {post : PairState → Prop}
    (hc : c.IsInfixAt (origProg hp) k) (hnp : NonPair c)
    (hlab : pairMach.labelAddr hp l = pairMach.addrOf hp j)
    (hcont : ∀ s', pairMach.Frame armGpr.condReads s s' armScratch [] fClob →
      pairMach.mem s' = pairMach.mem s →
      (vb = true → pairMach.Run hp j s' post) ∧
        (vb = false → pairMach.Run hp (k + c.length) s' post))
    (harm : ∀ {j'} {post' : MachineState → Prop},
      c.IsInfixAt (armMach.prog hp.base) (baseIdxOf hp k) →
      armMach.labelAddr hp.base l = armMach.addrOf hp.base j' →
      (∀ s', armMach.Frame armGpr.condReads s s' armScratch [] fClob →
        armMach.mem s' = armMach.mem s →
        (vb = true → armMach.Run hp.base j' s' post') ∧
          (vb = false → armMach.Run hp.base (baseIdxOf hp k + c.length) s' post')) →
      armMach.Run hp.base (baseIdxOf hp k) s post') :
    pairMach.Run hp k s post := by
  rcases pair_labelAddr_inv hlab with ⟨j', hlab', hj'⟩
  refine lift_local_run hc hnp fun hiff hc' _ hend => harm hc' hlab' fun s' hfr hm => ?_
  rcases hcont s' hfr hm with ⟨ht, hf⟩
  refine ⟨fun he => Eventually.done _ ((hiff _).mpr ?_),
    fun he => Eventually.done _ ((hiff _).mpr ?_)⟩
  · dsimp only [pairMach] at hj' ⊢; rw [← hj']; exact ht he
  · dsimp only [pairMach] at hend ⊢; rw [← hend]; exact hf he

private theorem armJmp_nonpair (l : Sym) : NonPair (armJmp l) :=
  NonPair.of_emitClean (by simp [armJmpIns]) fun i hi => by
    simp [armJmpIns] at hi; subst hi; rfl

private theorem armJcc_nonpair (c : ArmCond) (l : Sym) : NonPair (armJcc c l) :=
  NonPair.of_emitClean (by simp [armJccIns]) fun i hi => by
    simp [armJccIns] at hi; subst hi; rfl

private theorem armJnzGprInv_nonpair (r : Reg) (inv : Bool) (l : Sym) :
    NonPair (armJnzGprInv r inv l).1 := by
  dsimp only [armJnzGprInv]
  cases r with
  | reg _ =>
    refine NonPair.of_emitClean (by cases inv <;> simp) fun i hi => ?_
    cases inv <;> simp [armJnzBit0I] at hi <;> subst hi <;> rfl
  | SP =>
    refine NonPair.of_emitClean (by cases inv <;> simp) fun i hi => ?_
    cases inv <;> simp [armIselMovToXI, armJnzBit0I] at hi <;> rcases hi with rfl | rfl <;> rfl

private theorem armCmpZeroJcc_nonpair {co n r l c cl}
    (h : armCmpZeroJcc co n r l = some (c, cl)) : NonPair c := by
  refine NonPair.of_emitCleanPair h fun ci cl' h' => ?_
  dsimp only [armCmpZeroJccIns] at h'
  split at h'
  · cases h'
  · cases r with
    | SP => cases h'
    | reg x =>
      cases co with
      | slt | sge =>
        dsimp only at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, _⟩
        refine ⟨by simp, fun i hi => ?_⟩
        simp at hi; subst hi; generalize armWidthOf n = rw; cases rw <;> rfl
      | eq | ule | ne | ugt =>
        dsimp only at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, _⟩; dsimp only [armCmpZeroCbIns]; split
        · refine ⟨by simp, fun i hi => ?_⟩
          simp at hi; subst hi; generalize armWidthOf n = rw; cases rw <;> rfl
        · refine ⟨by simp, fun i hi => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · dsimp only [armExt32I]; first | rfl | (split <;> first | rfl | (split <;> rfl))
          · first | rfl | (split <;> rfl)
      | _ => dsimp only at h'; cases h'

/-! ## 3. `pairFrameSpec`, `pairGprSpec`, `pairGprSpecExt`, `pairTarget`, `lowerFn_pair_correct` -/

private theorem pairFrameSpec :
    FrameSpec pairMach armFrame armGpr.condReads pairFramePreds where
  sp_disj := armTarget.frameSpec.spec.sp_disj
  scratch_disj := armTarget.frameSpec.spec.scratch_disj
  cs_disj := armTarget.frameSpec.spec.cs_disj
  ra_disj := armTarget.frameSpec.spec.ra_disj
  argRegs_nodup := armTarget.frameSpec.spec.argRegs_nodup
  retRegs_nodup := armTarget.frameSpec.spec.retRegs_nodup
  retAddr_region a ra m hra := by
    cases ra with
    | real a' => exact armTarget.frameSpec.spec.retAddr_region a a' m hra
    | mid _ => exact False.elim hra
  raReg_of_raRegs s s' ra hreg hra := by
    cases ra with
    | real a' => exact armTarget.frameSpec.spec.raReg_of_raRegs s s' a' hreg hra
    | mid _ => exact False.elim hra
  slots_le_frameSize := armTarget.frameSpec.spec.slots_le_frameSize
  spOk_frame := armTarget.frameSpec.spec.spOk_frame
  spEntry_call := armTarget.frameSpec.spec.spEntry_call
  labelAddr_eq := @origProg_labelAddr_eq
  label_spec := @origProg_label_spec
  prologue_spec {hp k ns s ra G post} hra hsp hbd hmem := by
    cases ra with
    | mid _ => exact False.elim hra
    | real a' =>
      exact pair_fallsTo_of_arm (armPrologue_pureB ns)
        (fun {h k' post'} => armTarget.frameSpec.spec.prologue_spec hra hsp hbd hmem)
  epilogue_spec {hp k ns s ra G post} hsp hbd hmem := by
    cases ra with
    | mid _ =>
      dsimp only [pairFramePreds] at hmem
      rcases sep_iff.mp hmem with ⟨_, _, _, _, hf, _⟩; exact False.elim hf
    | real a' =>
      exact pair_fallsTo_of_arm (armEpilogue_pureB ns)
        (fun {h k' post'} => armTarget.frameSpec.spec.epilogue_spec hsp hbd hmem)
  slotSt_spec hns hsp hmem := pair_fallsTo_of_arm (armSlotSt_pureB _ _)
    (fun {h k' post'} => armTarget.frameSpec.spec.slotSt_spec hns hsp hmem)
  slotLd_spec hns hsp hmem := pair_fallsTo_of_arm (armSlotLd_pureB _ _)
    (fun {h k' post'} => armTarget.frameSpec.spec.slotLd_spec hns hsp hmem)
  canonAbi_spec ht hr hgr := pair_fallsTo_of_arm (armCanonAbi_pureB _ _)
    (fun {h k' post'} => armTarget.frameSpec.spec.canonAbi_spec ht hr hgr)
  call_spec {hp k sym s G post} hc hmem hcont := by
    refine lift_local_run hc (armCall_nonpair sym) fun hiff hc' _ hend => ?_
    refine armTarget.frameSpec.spec.call_spec hc' hmem fun s' hsp hfr hra hm => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [pairMach] at hcont ⊢
    exact hcont s' hsp hfr (by rw [hend]; exact hra) (by rw [hend]; exact hm)
  exitJmp_spec {hp k sym s post} hc hcont := by
    refine lift_local_run hc (armExitJmp_nonpair sym) fun hiff hc' _ _ => ?_
    refine armTarget.frameSpec.spec.exitJmp_spec hc' fun s' hfr hm => ?_
    exact Eventually.done _ ((hiff _).mpr (hcont s' hfr hm))
  ret_spec {hp k s ra R post} hc hra hmem hcont := by
    cases ra with
    | mid _ => exact False.elim hra
    | real a' =>
      refine lift_local_run hc armRet_nonpair fun hiff hc' _ _ => ?_
      refine armTarget.frameSpec.spec.ret_spec hc' hra hmem fun s' hkg hkv hsp hm => ?_
      exact Eventually.done _ ((hiff _).mpr (hcont s' hkg hkv hsp hm))
  enterFn_spec {fn hp k nslots saved s ra G post} hfn hra hsp hnd hcs hbd hmem := by
    cases hfn
    cases ra with
    | mid _ => exact False.elim hra
    | real a' =>
      exact pair_fallsTo_of_arm (armEnterFn_pureB hnd hcs)
        (fun {h k' post'} => armTarget.frameSpec.spec.enterFn_spec rfl hra hsp hnd hcs hbd hmem)
  leaveFn_spec {fn hp k nslots saved s0 s ra G post} hfn hnd hcs hsp hbd hmem := by
    cases hfn
    cases ra with
    | mid _ =>
      dsimp only [pairFramePreds] at hmem
      rcases sep_iff.mp hmem with ⟨_, _, _, _, h1, _⟩
      rcases sep_iff.mp h1 with ⟨_, _, _, _, _, hf⟩
      exact False.elim hf
    | real a' =>
      exact pair_fallsTo_of_arm (armLeaveFn_pureB hnd hcs)
        (fun {h k' post'} => armTarget.frameSpec.spec.leaveFn_spec rfl hnd hcs hsp hbd hmem)

private theorem pairGprSpec : GprTarget pairMach armGpr armScratch where
  negCond_reads := armTarget.gprSpec.negCond_reads
  negCond_eval := armTarget.gprSpec.negCond_eval
  clearFlags_spec := pair_fallsTo_of_arm armClearFlags_pureB armTarget.gprSpec.clearFlags_spec
  mov_spec := pair_fallsTo_of_arm (armMov_pureB _ _) armTarget.gprSpec.mov_spec
  movi_spec := pair_fallsTo_of_arm (armMovi_pureB _ _) armTarget.gprSpec.movi_spec
  setcc_spec hns := pair_fallsTo_of_arm (armSetcc_pureB _ _) (armTarget.gprSpec.setcc_spec hns)
  jmp_spec {hp k j l s post} hc hlab hcont := by
    rcases pair_labelAddr_inv hlab with ⟨j', hlab', hj'⟩
    refine lift_local_run hc (armJmp_nonpair l) fun hiff hc' _ _ => ?_
    refine armTarget.gprSpec.jmp_spec hc' hlab' fun s' hfr hm => ?_
    exact Eventually.done _ ((hiff _).mpr
      (by dsimp only [pairMach] at hj' ⊢; rw [← hj']; exact hcont s' hfr hm))
  jcc_spec hc hlab hcont := lift_branch_run _ hc (armJcc_nonpair _ _) hlab hcont
    fun hc' hlab' hcont' => armTarget.gprSpec.jcc_spec hc' hlab' hcont'
  jnzGpr_spec hc hlab hns hgr hcont :=
    lift_branch_run _ hc (armJnzGprInv_nonpair _ false _) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.jnzGpr_spec hc' hlab' hns hgr hcont'
  op_spec hop ha hd hpa hwp :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_spec hop ha hd hpa hwp)
  load_spec hld hrd ha hm :=
    pair_fallsTo_of_arm (armLoad_pureB hld) (armTarget.gprSpec.load_spec hld hrd ha hm)
  store_spec hst ha hp hs :=
    pair_fallsTo_of_arm (armStore_pureB hst) (armTarget.gprSpec.store_spec hst ha hp hs)
  load_zero32 hz := fun hld hrd ha hm =>
    pair_fallsTo_of_arm (armLoad_pureB hld) (armTarget.gprSpec.load_zero32 hz hld hrd ha hm)
  load_zext hz := fun hld hrd ha hm =>
    pair_fallsTo_of_arm (armLoad_pureB hld) (armTarget.gprSpec.load_zext hz hld hrd ha hm)
  op_zero32 hz hop hds ha hrd hpa hwp :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_zero32 hz hop hds ha hrd hpa hwp)
  testOp_spec ht ha hd hpa hpb :=
    pair_fallsTo_of_arm (armTestOp_pureB ht) (armTarget.gprSpec.testOp_spec ht ha hd hpa hpb)
  cmpMem_spec hcm ha hd hm hpb :=
    pair_fallsTo_of_arm (armCmpMem_pureB hcm) (armTarget.gprSpec.cmpMem_spec hcm ha hd hm hpb)
  testMem_spec htm := by cases htm
  loadSext_spec hls hrd ha hm :=
    pair_fallsTo_of_arm (armLoadSext_pureB hls) (armTarget.gprSpec.loadSext_spec hls hrd ha hm)
  cmpZeroJcc_spec hcm hc hlab hns hgr hcont :=
    lift_branch_run _ hc (armCmpZeroJcc_nonpair hcm) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.cmpZeroJcc_spec hcm hc' hlab' hns hgr hcont'
  testJcc_spec htj hc hlab hns hgr hcont :=
    lift_branch_run _ hc (armTestJcc_nonpair htj) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.testJcc_spec htj hc' hlab' hns hgr hcont'
  aluMem_spec hal := by cases hal
  aluMem_zero32 _ := fun hal => by cases hal
  jnzMem_spec hjm := by cases hjm
  rmwMem_spec hrm := by cases hrm
  leaArith_spec hl ha hi hd hb hiv :=
    pair_fallsTo_of_arm (armLeaArith_pureB hl) (armTarget.gprSpec.leaArith_spec hl ha hi hd hb hiv)
  leaArith_zero32 hz := fun hl ha hi hd hb hiv => pair_fallsTo_of_arm (armLeaArith_pureB hl)
    (armTarget.gprSpec.leaArith_zero32 hz hl ha hi hd hb hiv)
  jnzGprInv_spec hfn hc hlab hns hgr hcont := by
    cases hfn
    exact lift_branch_run _ hc (armJnzGprInv_nonpair _ _ _) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.jnzGprInv_spec rfl hc' hlab' hns hgr hcont'
  op_boolFlag_spec hbf hop ha hd hpa hwp :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_boolFlag_spec hbf hop ha hd hpa hwp)
  op_cmpFlags_spec hcf hop ha hd hpa hpb :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_cmpFlags_spec hcf hop ha hd hpa hpb)
  op_aluZero_spec haz hnz hop ha hd hpa hwp := pair_fallsTo_of_arm (armOp_pureB hop)
    (armTarget.gprSpec.op_aluZero_spec haz hnz hop ha hd hpa hwp)
  testOp_boolFlag_spec hz := fun hcl hco ht ha hd hpa hpb =>
    pair_fallsTo_of_arm (armTestOp_pureB ht)
      (armTarget.gprSpec.testOp_boolFlag_spec hz hcl hco ht ha hd hpa hpb)
  testMem_boolFlag_spec _ := fun _ _ htm => by cases htm
  cmpMem_flags_spec hcf hcm ha hd hm hpb :=
    pair_fallsTo_of_arm (armCmpMem_pureB hcm)
      (armTarget.gprSpec.cmpMem_flags_spec hcf hcm ha hd hm hpb)
  loadZextIdx_spec hl hrd hb hi hgb hgi hm := pair_fallsTo_of_arm (armLoadZextIdx_pureB hl)
    (armTarget.gprSpec.loadZextIdx_spec hl hrd hb hi hgb hgi hm)
  loadZextIdx_zero32 hz := fun hl hrd hb hi hgb hgi hm =>
    pair_fallsTo_of_arm (armLoadZextIdx_pureB hl)
      (armTarget.gprSpec.loadZextIdx_zero32 hz hl hrd hb hi hgb hgi hm)
  loadZextIdx_zext hz := fun hl hrd hb hi hgb hgi hm =>
    pair_fallsTo_of_arm (armLoadZextIdx_pureB hl)
      (armTarget.gprSpec.loadZextIdx_zext hz hl hrd hb hi hgb hgi hm)
  loadSextZextIdx_spec hl hrd hb hi hgb hgi hm :=
    pair_fallsTo_of_arm (armLoadSextZextIdx_pureB hl)
      (armTarget.gprSpec.loadSextZextIdx_spec hl hrd hb hi hgb hgi hm)
  storeZextIdx_spec hst ha hb hi hpa hgb hgi hm :=
    pair_fallsTo_of_arm (armStoreZextIdx_pureB hst)
      (armTarget.gprSpec.storeZextIdx_spec hst ha hb hi hpa hgb hgi hm)
  leaArithZext_spec hl ha hi hd hgb hgi := pair_fallsTo_of_arm (armLeaArithZext_pureB hl)
    (armTarget.gprSpec.leaArithZext_spec hl ha hi hd hgb hgi)
  moviDeadFlags?_spec hfn := by cases hfn
  shiftAlu_spec hs ha hb hd hga hgb := pair_fallsTo_of_arm (armShiftAlu_pureB hs)
    (armTarget.gprSpec.shiftAlu_spec hs ha hb hd hga hgb)
  shiftAlu_zero32 hz := fun hs ha hb hd hga hgb => pair_fallsTo_of_arm (armShiftAlu_pureB hs)
    (armTarget.gprSpec.shiftAlu_zero32 hz hs ha hb hd hga hgb)
  shiftCmp_spec hs ha hb hd hga hgb := pair_fallsTo_of_arm (armShiftCmp_pureB hs)
    (armTarget.gprSpec.shiftCmp_spec hs ha hb hd hga hgb)
  shiftCmp_flags_spec hcf hs ha hb hd hga hgb := pair_fallsTo_of_arm (armShiftCmp_pureB hs)
    (armTarget.gprSpec.shiftCmp_flags_spec hcf hs ha hb hd hga hgb)
  setcc_zext hz := fun hns =>
    pair_fallsTo_of_arm (armSetcc_pureB _ _) (armTarget.gprSpec.setcc_zext hz hns)
  op_zext hz hop ha hrd hpa hwp :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_zext hz hop ha hrd hpa hwp)
  testOp_zext hz := fun ht ha hrd hpa hpb =>
    pair_fallsTo_of_arm (armTestOp_pureB ht) (armTarget.gprSpec.testOp_zext hz ht ha hrd hpa hpb)
  cmpMem_zext hz := fun hcm ha hrd hm hpb =>
    pair_fallsTo_of_arm (armCmpMem_pureB hcm) (armTarget.gprSpec.cmpMem_zext hz hcm ha hrd hm hpb)
  testMem_zext _ := fun htm => by cases htm
  shiftCmp_zext hz := fun hs ha hb hrd hga hgb => pair_fallsTo_of_arm (armShiftCmp_pureB hs)
    (armTarget.gprSpec.shiftCmp_zext hz hs ha hb hrd hga hgb)
  mulHi_spec hfn hm ha hrd hpa hpb := by
    cases hfn; exact pair_fallsTo_of_arm (armMulHi_pureB hm)
      (armTarget.gprSpec.mulHi_spec rfl hm ha hrd hpa hpb)
  storeScr_spec hfn hst ha hscr hpa hm := by
    cases hfn; exact pair_fallsTo_of_arm (armStoreScr_pureB hst)
      (armTarget.gprSpec.storeScr_spec rfl hst ha hscr hpa hm)
  storeZextIdxScr_spec hfn hst ha hb hi hscr hpa hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armStoreZextIdxScr_pureB hst)
      (armTarget.gprSpec.storeZextIdxScr_spec rfl hst ha hb hi hscr hpa hgb hgi hm)
  loadScr_spec hfn hld hrd ha hscr hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadScr_pureB hld)
      (armTarget.gprSpec.loadScr_spec rfl hld hrd ha hscr hm)
  loadZextIdxScr_spec hfn hld hrd hb hi hscr hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadZextIdxScr_pureB hld)
      (armTarget.gprSpec.loadZextIdxScr_spec rfl hld hrd hb hi hscr hgb hgi hm)
  opScr_spec hfn hop ha hd hscr hpa hwp := by
    cases hfn; exact pair_fallsTo_of_arm (armOpScr_pureB hop)
      (armTarget.gprSpec.opScr_spec rfl hop ha hd hscr hpa hwp)
  ccmp_spec hfn hc ha hpa hpb := by
    cases hfn; exact pair_fallsTo_of_arm (armCcmp_pureB hc)
      (armTarget.gprSpec.ccmp_spec rfl hc ha hpa hpb)
  selectNeg_spec hfn hs ha hrx hrd hpc hgx := by
    cases hfn; exact pair_fallsTo_of_arm (armSelectNeg_pureB hs)
      (armTarget.gprSpec.selectNeg_spec rfl hs ha hrx hrd hpc hgx)

private theorem pairGprSpecExt : GprTargetExt pairMach armGpr armScratch where
  cmpMemZextIdx_spec hcm hb hi ha hd hgb hgi hm hpb :=
    pair_fallsTo_of_arm (armCmpMemZextIdx_pureB hcm)
      (armTarget.gprSpecExt.cmpMemZextIdx_spec hcm hb hi ha hd hgb hgi hm hpb)
  cmpMemZextIdx_flags_spec hcf hcm hb hi ha hd hgb hgi hm hpb :=
    pair_fallsTo_of_arm (armCmpMemZextIdx_pureB hcm)
      (armTarget.gprSpecExt.cmpMemZextIdx_flags_spec hcf hcm hb hi ha hd hgb hgi hm hpb)
  cmpMemZextIdx_zext hz := fun hcm hb hi ha hrd hgb hgi hm hpb =>
    pair_fallsTo_of_arm (armCmpMemZextIdx_pureB hcm)
      (armTarget.gprSpecExt.cmpMemZextIdx_zext hz hcm hb hi ha hrd hgb hgi hm hpb)
  widenZextCmp_aluMem_none := armTarget.gprSpecExt.widenZextCmp_aluMem_none
  op_sub_zext32 hw := fun hm hbd hrx hrd hop hgr => pair_fallsTo_of_arm (armOp_pureB hop)
    (armTarget.gprSpecExt.op_sub_zext32 hw hm hbd hrx hrd hop hgr)
  opScr_sub_zext32 hw := fun hfn hm hbd hrx hrd hop hscr hgr => by
    cases hfn; exact pair_fallsTo_of_arm (armOpScr_pureB hop)
      (armTarget.gprSpecExt.opScr_sub_zext32 hw rfl hm hbd hrx hrd hop hscr hgr)
  opAddrScr_sub_zext32 hw := fun hfn hm hbd hrx hrd hop hscr hsa hgr => by
    cases hfn; exact pair_fallsTo_of_arm (armOpAddrScr_pureB hop)
      (armTarget.gprSpecExt.opAddrScr_sub_zext32 hw rfl hm hbd hrx hrd hop hscr hsa hgr)
  storeAddrScr_spec hfn hst ha hscr hsa hpa hm := by
    cases hfn; exact pair_fallsTo_of_arm (armStoreAddrScr_pureB hst)
      (armTarget.gprSpecExt.storeAddrScr_spec rfl hst ha hscr hsa hpa hm)
  storeZextIdxAddrScr_spec hfn hst ha hb hi hscr hsa hpa hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armStoreZextIdxAddrScr_pureB hst)
      (armTarget.gprSpecExt.storeZextIdxAddrScr_spec rfl hst ha hb hi hscr hsa hpa hgb hgi hm)
  loadAddrScr_spec hfn hld hrd ha hscr hsa hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadAddrScr_pureB hld)
      (armTarget.gprSpecExt.loadAddrScr_spec rfl hld hrd ha hscr hsa hm)
  loadZextIdxAddrScr_spec hfn hld hrd hb hi hscr hsa hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadZextIdxAddrScr_pureB hld)
      (armTarget.gprSpecExt.loadZextIdxAddrScr_spec rfl hld hrd hb hi hscr hsa hgb hgi hm)
  opAddrScr_spec hfn hop ha hd hscr hsa hpa hwp := by
    cases hfn; exact pair_fallsTo_of_arm (armOpAddrScr_pureB hop)
      (armTarget.gprSpecExt.opAddrScr_spec rfl hop ha hd hscr hsa hpa hwp)
  leaArithScr_spec hfn hl ha hi hd hsa hgb hgi := by
    cases hfn; exact pair_fallsTo_of_arm (armLeaArithScr_pureB hl)
      (armTarget.gprSpecExt.leaArithScr_spec rfl hl ha hi hd hsa hgb hgi)
  leaArithZextScr_spec hfn hl ha hi hd hsa hgb hgi := by
    cases hfn; exact pair_fallsTo_of_arm (armLeaArithZextScr_pureB hl)
      (armTarget.gprSpecExt.leaArithZextScr_spec rfl hl ha hi hd hsa hgb hgi)
  shiftAlu_scrReg_spec hsr hs ha hb hd hga hgb := pair_fallsTo_of_arm (armShiftAlu_pureB hs)
    (armTarget.gprSpecExt.shiftAlu_scrReg_spec hsr hs ha hb hd hga hgb)
  opAddrScr_aluZero_spec hfn haz hnz hop ha hd hscr hsa hpa hwp := by
    cases hfn; exact pair_fallsTo_of_arm (armOpAddrScr_pureB hop)
      (armTarget.gprSpecExt.opAddrScr_aluZero_spec rfl haz hnz hop ha hd hscr hsa hpa hwp)
  cmpMemAddrScr_spec hfn hcm ha hd hscr hsa hm hpb := by
    cases hfn; exact pair_fallsTo_of_arm (armCmpMemAddrScr_pureB hcm)
      (armTarget.gprSpecExt.cmpMemAddrScr_spec rfl hcm ha hd hscr hsa hm hpb)
  cmpMemZextIdxAddrScr_spec hfn hcm hb hi ha hd hscr hsa hgb hgi hm hpb := by
    cases hfn; exact pair_fallsTo_of_arm (armCmpMemZextIdxAddrScr_pureB hcm)
      (armTarget.gprSpecExt.cmpMemZextIdxAddrScr_spec rfl hcm hb hi ha hd hscr hsa hgb hgi hm hpb)
  loadSextAddrScr_spec hfn hld hrd ha hscr hsa hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadSextAddrScr_pureB hld)
      (armTarget.gprSpecExt.loadSextAddrScr_spec rfl hld hrd ha hscr hsa hm)
  loadSextZextIdxAddrScr_spec hfn hld hrd hb hi hscr hsa hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadSextZextIdxAddrScr_pureB hld)
      (armTarget.gprSpecExt.loadSextZextIdxAddrScr_spec rfl hld hrd hb hi hscr hsa hgb hgi hm)
  mulAdd_spec := fun {fn h k w isSub rn rm ra rd c clob vn vm va s post}
      hfn hm hrn hrm hra hrd hgn hgm hga => by
    cases hfn
    have hp : PureB c := by
      dsimp only [armGpr, armMulAdd, emitCleanPair] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, cl'⟩, hci, hpair⟩
      cases hpair
      dsimp only [armMulAddIns] at hci
      split at hci; · cases hci
      cases rn <;> cases rm <;> cases ra <;> cases rd <;> try (cases hci; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at hci
      rcases hci with ⟨rfl, rfl⟩
      cases isSub <;> exact (PureIns.single rfl).emitClean (by decide)
    exact pair_fallsTo_of_arm hp
      (armTarget.gprSpecExt.mulAdd_spec rfl hm hrn hrm hra hrd hgn hgm hga)

private def pairFrameTarget : FrameTarget pairMach armFrame armGpr.condReads where
  toFramePreds := pairFramePreds
  spec := pairFrameSpec

private def pairTarget : Target where
  toIsa := armIsa
  mach := pairMach
  gprSpec := pairGprSpec
  frameSpec := pairFrameTarget
  vecSpec := VecTarget.empty pairMach armGpr.condReads armFrame.sp armScratch pairFramePreds.spOk
  gprSpecExt := pairGprSpecExt

private theorem filterMap_label_pos {xs : List Directive} {l : Sym} :
    0 < (xs.filterMap dirLabelOf?).count l ↔
      ∃ (k : Nat), xs[k]? = some (Kraken.Directive.label l) := by
  rw [List.count_pos_iff, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hdl⟩
    cases d with
    | label s =>
      simp only [dirLabelOf?, Option.some.injEq] at hdl; subst hdl
      exact List.getElem?_of_mem hd
    | _ => cases hdl
  · rintro ⟨k, hk⟩; exact ⟨.label l, List.mem_of_getElem? hk, rfl⟩

private theorem filterMap_label_ge2 {xs : List Directive} {i j : Nat} {l : Sym}
    (hi : xs[i]? = some (Kraken.Directive.label l))
    (hj : xs[j]? = some (Kraken.Directive.label l)) (hne : i ≠ j) :
    2 ≤ (xs.filterMap dirLabelOf?).count l := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; rcases hi with rfl
        have hpos := filterMap_label_pos.mpr ⟨j', hj⟩
        simp only [List.filterMap_cons, dirLabelOf?, List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; rcases hj with rfl
        have hpos := filterMap_label_pos.mpr ⟨i', hi⟩
        simp only [List.filterMap_cons, dirLabelOf?, List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        have := ih hi hj (fun h => hne (congrArg Nat.succ h))
        cases d <;> simp only [List.filterMap_cons, dirLabelOf?, List.count_cons] <;> omega

private theorem filterMap_label_le1 {xs : List Directive} {l : Sym}
    (hu : ∀ (i j : Nat), xs[i]? = some (Kraken.Directive.label l) →
      xs[j]? = some (Kraken.Directive.label l) → i = j) :
    (xs.filterMap dirLabelOf?).count l ≤ 1 := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    cases d with
    | label s =>
      by_cases hs : s = l
      · subst hs
        by_cases hnz : (ds.filterMap dirLabelOf?).count s = 0
        · simp [dirLabelOf?, hnz]
        · rcases filterMap_label_pos.mp (Nat.pos_of_ne_zero hnz) with ⟨k, hk⟩
          exact absurd (hu 0 (k + 1) rfl hk) (Nat.zero_ne_add_one k)
      · have ih' := ih fun i j hi hj => Nat.succ.inj (hu (i + 1) (j + 1) hi hj)
        simp [dirLabelOf?, List.count_cons, beq_false_of_ne hs, ih']
    | _ =>
      exact (by simpa [List.filterMap_cons, dirLabelOf?] using ih fun i j hi hj =>
        Nat.succ.inj (hu (i + 1) (j + 1) hi hj))

private theorem origProg_filterMap_label (hp : PairHost) :
    (origProg hp).filterMap dirLabelOf? = (armMach.prog hp.base).filterMap dirLabelOf? := by
  rcases hp.hInfix with ⟨tl, htl⟩
  have hdrop : (armMach.prog hp.base).drop (hp.k0 + (pairDirs hp.origCode).length) = tl := by
    rw [← List.drop_drop, ← htl, List.drop_left]
  have hprog : armMach.prog hp.base =
      (armMach.prog hp.base).take hp.k0 ++ pairDirs hp.origCode ++
        (armMach.prog hp.base).drop (hp.k0 + (pairDirs hp.origCode).length) := by
    rw [List.append_assoc, hdrop, htl, List.take_append_drop]
  rw [congrArg (List.filterMap dirLabelOf?) hprog]
  simp only [origProg, List.filterMap_append, List.append_assoc, pairDirs_filterMap_label]

private theorem pair_labelsUnique {hp : PairHost} (hu : armTarget.LabelsUnique hp.base) :
    pairTarget.LabelsUnique hp := by
  intro i j l hi hj; by_cases hne : i = j
  · exact hne
  · dsimp only [pairTarget, pairMach] at hi hj
    have hge := filterMap_label_ge2 hi hj hne
    have hle := filterMap_label_le1 (l := l) fun i' j' hi' hj' => hu i' j' l hi' hj'
    rw [← origProg_filterMap_label hp] at hle; omega

private theorem pair_defined_iff {hp : PairHost} {l : Sym} :
    pairTarget.Defined hp l ↔ armTarget.Defined hp.base l := by
  have hf := origProg_filterMap_label hp
  dsimp only [armMach] at hf
  dsimp only [Target.Defined, pairTarget, armTarget, pairMach]
  rw [← filterMap_label_pos, ← filterMap_label_pos, hf]

private theorem pair_fnSpec_of_arm {hp : PairHost} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat}
    (h : armTarget.FnSpec hp.base g spec n nX) :
    pairTarget.FnSpec hp g spec n nX := by
  intro args m Q X hsp s ra R hargs hra hentry hmem
  cases ra with
  | mid _ => exact False.elim hra
  | real a =>
    have hev := eventually_pair_of_arm hp (h args m Q X hsp s a R hargs hra hentry hmem)
    dsimp only [pairTarget, pairMach] at hev ⊢
    refine eventually_mono hev fun ⟨sd, pc⟩ hst => ?_
    cases pc with
    | mid _ => exact False.elim hst
    | real pc' =>
      dsimp only [PairPost] at hst
      rcases hst with ⟨rfl, hret⟩ | ⟨sym', cs', xs', m', hX, hdef, rfl, hxa, hxsp, ra', n', F,
          hle, hbd, hxra, hxmem⟩
      · left; exact ⟨rfl, hret⟩
      · right; exact ⟨sym', cs', xs', m', hX, pair_defined_iff.mpr hdef, rfl, hxa, hxsp,
          PairAddr.real ra', n', F, hle, hbd, hxra, hxmem⟩

private theorem arm_fnSpec_of_pair {hp : PairHost} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat}
    (h : pairTarget.FnSpec hp g spec n nX) :
    armTarget.FnSpec hp.base g spec n nX := by
  intro args m Q X hsp s a R hargs hra hentry hmem
  have hpair := h args m Q X hsp s (PairAddr.real a) R hargs hra hentry hmem
  dsimp only [pairTarget, pairMach] at hpair
  refine arm_of_eventually_pair hp (eventually_mono hpair fun ⟨sd, pc⟩ hst => ?_)
  cases pc with
  | mid _ => rcases hst with ⟨heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ <;> cases heq
  | real pc' =>
    dsimp only [PairPost]
    rcases hst with ⟨heq, hret⟩ | ⟨sym', cs', xs', m', hX, hdef, heq, hxa, hxsp, ra', n', F,
        hle, hbd, hxra, hxmem⟩
    · cases heq; left; exact ⟨rfl, hret⟩
    · cases heq; cases ra' with
      | mid _ => exact False.elim hxra
      | real a' => right; exact ⟨sym', cs', xs', m', hX, pair_defined_iff.mp hdef, rfl, hxa, hxsp,
          a', n', F, hle, hbd, hxra, hxmem⟩

private theorem lowerFn_pairDirs_ne_nil {hints : armIsa.Hints} {E : Rega.Ext} {f : Fn}
    {origCode : List Directive} (hl : Rega.lowerFn armIsa hints E f = .ok origCode) :
    pairDirs origCode ≠ [] := by
  dsimp only [Rega.lowerFn] at hl
  split at hl
  · cases hl
  · cases h1 : armIsa.assignArgs f.as <;> cases h2 : armIsa.assignRets f.rs <;>
      rw [h1, h2] at hl <;> dsimp only at hl
    all_goals try cases hl
    cases h3 : Rega.bindAbiParams _ _ _ _ <;> rw [h3] at hl <;> dsimp only at hl
    · cases hl
    · cases h4 : Rega.lowerExpr _ _ _ _ _ _ _ _ _ _ <;> rw [h4] at hl <;> dsimp only at hl
      · cases hl
      · simp only [Except.ok.injEq] at hl; subst hl
        generalize Rega.fnPrologueSave armIsa hints E ++ _ = rest
        cases rest with
        | nil => simp [pairDirs]
        | cons d2 tl => dsimp only [pairDirs]; split <;> simp

/-- End-to-end Arm64 lowering soundness after the `pairDirs` (`stp`/`ldp`) peephole pass:
if `Rega.lowerFn` emits `origCode` and `pairDirs origCode` appears at `k₀` inside `host`, then
the paired machine code in `host` satisfies `Func.spec Γ f.body`. -/
theorem lowerFn_pair_correct (host : armMach.Host) (hints : armIsa.Hints) (E : Rega.Ext)
    (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armIsa hints E f = .ok origCode)
    (hc : (pairDirs origCode).IsInfixAt (armMach.prog host) k₀)
    (hu : armTarget.LabelsUnique host) (hfr : Rega.effFrame armIsa hints E ≤ n)
    (hn : n + armFrame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTarget.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armIsa hints E + armFrame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTarget.Defined host g ∧ nX ≤ n) :
    armTarget.FnSpec host f.name (Func.spec Γ f.body) n nX := by
  have hne : pairDirs origCode ≠ [] := lowerFn_pairDirs_ne_nil hl
  have hdrop : (armMach.prog host).drop k₀ ≠ [] := by
    intro hd; rw [List.IsInfixAt, hd, List.prefix_nil] at hc; exact hne hc
  have hklt : k₀ < (armMach.prog host).length := by
    cases Nat.lt_or_ge k₀ (armMach.prog host).length with
    | inl h => exact h
    | inr h => exact absurd (List.drop_of_length_le h) hdrop
  have hlen : k₀ + (pairDirs origCode).length ≤ (armMach.prog host).length := by
    have hl' := List.IsPrefix.length_le hc; rw [List.length_drop] at hl'; omega
  let hp : PairHost := ⟨host, origCode, k₀, hlen, hc⟩
  have hcOrig : origCode.IsInfixAt (pairTarget.mach.prog hp) k₀ := by
    dsimp only [pairTarget, pairMach, origProg, List.IsInfixAt]
    have htake : ((armMach.prog host).take k₀).length = k₀ :=
      List.length_take_of_le (Nat.le_of_lt hklt)
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq htake.symm),
      List.drop_of_length_le (Nat.le_of_eq htake), List.nil_append]
    exact ⟨_, rfl⟩
  have hpair := Rega.lowerFn_correct pairTarget hp hints E f Γ n nX bound
    hwf hl hcOrig (pair_labelsUnique hu) hfr hn
    (fun g as bs hmem => ⟨pair_fnSpec_of_arm (hcal g as bs hmem).1, (hcal g as bs hmem).2⟩)
    (fun g hmem => ⟨pair_defined_iff.mpr (hex g hmem).1, (hex g hmem).2⟩)
  exact arm_fnSpec_of_pair hpair

end LeanQbe.T.Arm64
