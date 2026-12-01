/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas3

/-!
# Remaining `armGpr` `PureB` Bounds (Part 1, `IselPairLemmas4`)

1. Proves `PureB` for `armLeaArith*` and `armCmpMem*`.
2. Proves `PureIns` bounds for bool/conversion/binOpFlags/shift/rot/divRem opcode builders
   used in `armOpIns` and `armOpAddrScrFast?`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

/-! ## 1. `armLeaArith*` and `armCmpMem*` `PureB` Bounds -/

private theorem armSubsR_pure (w : RegWidth) (s1 s2 : XReg) :
    isPureInstr (armIselInsI (Operation.SUBS_s (xzr w) (zr s1 w) (sh s2))) = true := by
  cases w <;> rfl

private theorem armAddSLsl_pure (w : RegWidth) (d rb ri : XReg) (amt : Int64) :
    isPureInstr (armIselInsI (Operation.ADD_s (zr d w) (zr rb w)
      { reg := zr ri w, amount := amt, shift := ShiftType.LSL })) = true := by
  cases w <;> rfl

private theorem armOrrR_pure (w : RegWidth) (d ri : XReg) :
    isPureInstr (armIselInsI (Operation.ORR_s (zr d w) (xzr w) (sh ri))) = true := by
  cases w <;> rfl

private theorem armUbfm_pure (w : RegWidth) (d ri : XReg) (immr imms : Nat) :
    isPureInstr (armIselInsI (Operation.UBFM (zr d w) (zr ri w) immr imms)) = true := by
  cases w <;> rfl

theorem armCset64I_pure (d : XReg) (c : ArmCond) :
    isPureInstr (armCset64I d c) = true := rfl

private theorem armAddUxtwI_pure (d rb : Reg) (ri : XReg) (amt : ExtendAmount) :
    isPureInstr (armAddUxtwI d rb ri amt) = true := by
  cases d <;> cases rb <;> rfl

private theorem armLoadSextDirI_pure {m : Nat} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadSextDirI m d addr = some ins) :
    isPureInstr ins = true := by
  dsimp only [armLoadSextDirI] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; cases addr
    simpa [isPureAddrExpr, isPureAddrOrLit, isPureInstr, isPureOp, armIselInsI] using ha
  · simp only [Option.some.injEq] at h; subst h; cases addr
    simpa [isPureAddrExpr, isPureAddrOrLit, isPureInstr, isPureOp, armIselInsI] using ha
  · simp only [Option.some.injEq] at h; subst h; cases addr
    simpa [isPureAddrExpr, isPureAddrOrLit, isPureInstr, isPureOp, armIselInsI] using ha
  · exact absurd h (by simp)

private theorem armLeaArithScrIns_pure {sa w base? idx sc disp rd ci cl sa'}
    (h : armLeaArithScrIns sa w base? idx sc disp rd = some (ci, cl, sa')) :
    PureIns 2 ci := by
  dsimp only [armLeaArithScrIns] at h
  split at h
  · exact absurd h (by simp)
  · cases rd with
    | SP => exact absurd h (by simp)
    | reg d =>
      cases idx with
      | SP => exact absurd h (by simp)
      | reg ri =>
        simp only [Bind.bind, Option.bind] at h
        cases base? with
        | none =>
          dsimp only at h
          split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩
              exact PureIns.bound 2 (PureIns.single (armOrrR_pure _ d ri)) (by decide)
            · rcases Option.bind_eq_some_iff.mp h with ⟨addDisp, hadd, h⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩
              exact PureIns.bound 2 (PureIns.single (armAddSubImmI?_pure hadd)) (by decide)
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩
              exact PureIns.bound 2 (PureIns.single (armUbfm_pure _ d ri _ _)) (by decide)
            · rcases Option.bind_eq_some_iff.mp h with ⟨addDisp, hadd, h⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩
              exact PureIns.two (armUbfm_pure _ XReg.X16 ri _ _) (armAddSubImmI?_pure hadd)
        | some b =>
          cases b with
          | SP => exact absurd h (by simp)
          | reg rb =>
            dsimp only at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩
              exact PureIns.bound 2 (PureIns.single (armAddSLsl_pure _ d rb ri _)) (by decide)
            · rcases Option.bind_eq_some_iff.mp h with ⟨addDisp, hadd, h⟩
              split at h
              · split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _, _⟩
                  exact PureIns.bound 2 (PureIns.single (armAddSubImmI?_pure hadd)) (by decide)
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _, _⟩
                  exact PureIns.two (armAddSLsl_pure _ XReg.X16 rb ri _)
                    (armAddSubImmI?_pure hadd)
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _, _⟩
                exact PureIns.two (armAddSLsl_pure _ XReg.X16 rb ri _)
                  (armAddSubImmI?_pure hadd)

theorem armLeaArithScr_pureB {sa w base? idx sc disp rd ci cl sa'}
    (h : armLeaArithScr sa w base? idx sc disp rd = some (ci, cl, sa')) :
    PureB ci := by
  dsimp only [armLeaArithScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl', sa''⟩, hc, h2⟩
  simp only [Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _, _⟩
  exact (armLeaArithScrIns_pure hc).emitClean (by decide)

theorem armLeaArith_pureB {w base? idx sc disp rd ci cl}
    (h : armLeaArith w base? idx sc disp rd = some (ci, cl)) :
    PureB ci := by
  refine PureB.of_emitCleanPair (n := 2) h (fun ins cl' hc => ?_) (by decide)
  rcases Option.map_eq_some_iff.mp hc with ⟨⟨ins', cl'', sa'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _⟩
  exact armLeaArithScrIns_pure h1

private theorem armLeaArithZextScrIns_pure {sa base? idx shift disp rd ci cl sa'}
    (h : armLeaArithZextScrIns sa base? idx shift disp rd = some (ci, cl, sa')) :
    PureIns 2 ci := by
  dsimp only [armLeaArithZextScrIns] at h
  cases rd with
  | SP => exact absurd h (by simp)
  | reg d =>
    cases idx with
    | SP => exact absurd h (by simp)
    | reg ri =>
      simp only [Bind.bind, Option.bind] at h
      cases base? with
      | none =>
        dsimp only at h
        split at h
        · exact absurd h (by simp)
        · have hmk : ∀ (dst : XReg),
              isPureInstr (if (shift == 0) = true then
                armIselInsI (Operation.ORR_s (zr dst RegWidth.W32) (xzr RegWidth.W32) (sh ri))
              else armIselInsI (Operation.UBFM (zr dst RegWidth.W64) (zr ri RegWidth.W64)
                (64 - shift) 31)) = true := by
            intro dst
            split
            · exact armOrrR_pure RegWidth.W32 dst ri
            · exact armUbfm_pure RegWidth.W64 dst ri _ _
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 2 (PureIns.single (hmk d)) (by decide)
          · rcases Option.bind_eq_some_iff.mp h with ⟨addDisp, hadd, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _, _⟩
            exact PureIns.two (hmk XReg.X16) (armAddSubImmI?_pure hadd)
      | some b =>
        cases b with
        | SP => exact absurd h (by simp)
        | reg rb =>
          rcases Option.bind_eq_some_iff.mp h with ⟨amt, _, h⟩
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 2
              (PureIns.single (armAddUxtwI_pure _ _ ri amt)) (by decide)
          · rcases Option.bind_eq_some_iff.mp h with ⟨addDisp, hadd, h⟩
            split at h
            · split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _, _⟩
                exact PureIns.bound 2 (PureIns.single (armAddSubImmI?_pure hadd)) (by decide)
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _, _⟩
                exact PureIns.two (armAddUxtwI_pure _ _ ri amt)
                  (armAddSubImmI?_pure hadd)
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩
              exact PureIns.two (armAddUxtwI_pure _ _ ri amt)
                (armAddSubImmI?_pure hadd)

theorem armLeaArithZextScr_pureB {sa base? idx shift disp rd ci cl sa'}
    (h : armLeaArithZextScr sa base? idx shift disp rd = some (ci, cl, sa')) :
    PureB ci := by
  dsimp only [armLeaArithZextScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl', sa''⟩, hc, h2⟩
  simp only [Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _, _⟩
  exact (armLeaArithZextScrIns_pure hc).emitClean (by decide)

theorem armLeaArithZext_pureB {base? idx shift disp rd ci cl}
    (h : armLeaArithZext base? idx shift disp rd = some (ci, cl)) :
    PureB ci := by
  refine PureB.of_emitCleanPair (n := 2) h (fun ins cl' hc => ?_) (by decide)
  rcases Option.map_eq_some_iff.mp hc with ⟨⟨ins', cl'', sa'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _⟩
  exact armLeaArithZextScrIns_pure h1

private theorem armCmpMemSwapSeq_pure {sgn n pb sq}
    (h : armCmpMemSwapSeq sgn n pb = some sq) : PureIns 3 sq := by
  dsimp only [armCmpMemSwapSeq] at h
  cases pb with
  | vec _ => exact absurd h (by simp)
  | gpr r =>
    cases r with
    | SP => exact absurd h (by simp)
    | reg rb =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact PureIns.bound 3
          (PureIns.two (armExt32I_pure sgn n XReg.X16 rb)
            (armSubsR_pure RegWidth.W32 XReg.X16 XReg.X17))
          (by decide)
      · simp only [Option.some.injEq] at h
        subst h
        exact PureIns.bound 3
          (PureIns.single (armSubsR_pure _ rb XReg.X17)) (by decide)
  | imm cb =>
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact (armMovImmI_pure XReg.X16 _).append
        (PureIns.single (armSubsR_pure RegWidth.W32 XReg.X16 XReg.X17))
    · simp only [Option.some.injEq] at h
      subst h
      exact (armMovImmI_pure XReg.X16 _).append
        (PureIns.single (armSubsR_pure _ XReg.X16 XReg.X17))

private theorem armCmpMemDst_pure {k : Nat} {pre : List Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond Ty.bool} {ci : List Instr} {cl : FlagMask}
    (hpre : PureIns (k + 4) pre)
    (hm : (match dst with
      | PDst.flag c => if (c == cond) = true then some (pre, maskNZCV) else none
      | PDst.gpr (.reg d) => some (pre ++ [armCset64I d cond], maskNZCV)
      | PDst.gpr .SP => none
      | PDst.vec _ => none) = some (ci, cl)) :
    PureIns (k + 5) ci := by
  cases dst with
  | vec _ => exact absurd hm (by simp)
  | flag c =>
    dsimp only at hm
    split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩
      exact PureIns.bound (k + 5) hpre (by omega)
    · exact absurd hm (by simp)
  | gpr r =>
    cases r with
    | SP => exact absurd hm (by simp)
    | reg d =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩
      exact hpre.append (PureIns.single (armCset64I_pure d cond))

private theorem armCmpMemTailIns_pure {k o n setup addr pb dst ci cl}
    (hs : PureIns k setup) (ha : isPureAddrExpr addr = true)
    (h : armCmpMemTailIns o n setup addr pb dst = some (ci, cl)) :
    PureIns (k + 5) ci := by
  have hbody : ∀ {ldDir : Instr}, isPureInstr ldDir = true →
      (let rw := armWidthOf n
       if armCmpMemSwapped o dst = true then do
         let sq ← armCmpMemSwapSeq (armIsSignedCmp o) n pb
         match dst with
           | PDst.flag c => if (c == armCmpCond o.swap) = true then
               some (setup ++ [ldDir] ++ sq, maskNZCV) else none
           | PDst.gpr (.reg d) =>
               some (setup ++ [ldDir] ++ sq ++ [armCset64I d (armCmpCond o.swap)], maskNZCV)
           | PDst.gpr .SP => none
           | PDst.vec _ => none
       else do
         let cmpSeq ← match pb with
           | PArg.gpr (.reg rb) =>
             if (n == 8 || n == 16) = true then
               some [armExt32I (armIsSignedCmp o) n XReg.X16 rb,
                 armIselInsI (Operation.SUBS_s (xzr RegWidth.W32) (zr XReg.X17 RegWidth.W32)
                   (sh XReg.X16))]
             else some [armIselInsI (Operation.SUBS_s (xzr rw) (zr XReg.X17 rw) (sh rb))]
           | PArg.imm cb =>
             if (n == 8 || n == 16) = true then
               let c32 := if armIsSignedCmp o = true then
                 BitVec.signExtend 32 cb else BitVec.setWidth 32 cb
               match armCmpImmIns? RegWidth.W32 XReg.X17 c32 with
               | some cmp => some cmp
               | none => some (armMovImmI XReg.X16 (BitVec.setWidth 64 c32) ++
                   [armIselInsI (Operation.SUBS_s (xzr RegWidth.W32) (zr XReg.X17 RegWidth.W32)
                     (sh XReg.X16))])
             else
               match armCmpImmIns? rw XReg.X17 cb with
               | some cmp => some cmp
               | none => some (armMovImmI XReg.X16 (BitVec.setWidth 64 cb) ++
                   [armIselInsI (Operation.SUBS_s (xzr rw) (zr XReg.X17 rw) (sh XReg.X16))])
           | PArg.gpr .SP => none
           | PArg.vec _ => none
         match dst with
         | PDst.flag c => if (c == armCmpCond o) = true then
             some (setup ++ [ldDir] ++ cmpSeq, maskNZCV) else none
         | PDst.gpr (.reg d) =>
             some (setup ++ [ldDir] ++ cmpSeq ++ [armCset64I d (armCmpCond o)], maskNZCV)
         | PDst.gpr .SP => none
         | PDst.vec _ => none) = some (ci, cl) →
      PureIns (k + 5) ci := by
    intro ldDir hld hb
    dsimp only at hb
    split at hb
    · simp only [Bind.bind, Option.bind] at hb
      rcases Option.bind_eq_some_iff.mp hb with ⟨sq, hsq, hb⟩
      have hpre : PureIns (k + 4) (setup ++ [ldDir] ++ sq) := by
        simpa [Nat.add_assoc] using (hs.append (PureIns.single hld)).append
          (armCmpMemSwapSeq_pure hsq)
      exact armCmpMemDst_pure hpre hb
    · cases pb with
      | vec _ =>
        simp only [Bind.bind, Option.bind] at hb
        exact absurd hb (by simp)
      | gpr r =>
        cases r with
        | SP =>
          simp only [Bind.bind, Option.bind] at hb
          exact absurd hb (by simp)
        | reg rb =>
          simp only [Bind.bind, Option.bind] at hb
          split at hb
          · exact armCmpMemDst_pure (by
              simpa [Nat.add_assoc] using (hs.append (PureIns.single hld)).append
                (PureIns.bound 3 (PureIns.two (armExt32I_pure _ n XReg.X16 rb)
                  (armSubsR_pure RegWidth.W32 XReg.X17 XReg.X16)) (by decide))) hb
          · exact armCmpMemDst_pure (by
              simpa [Nat.add_assoc] using (hs.append (PureIns.single hld)).append
                (PureIns.bound 3 (PureIns.single (armSubsR_pure _ XReg.X17 rb)) (by decide))) hb
      | imm cb =>
        simp only [Bind.bind, Option.bind] at hb
        split at hb
        · cases hc : armCmpImmIns? RegWidth.W32 XReg.X17 _ with
          | some cmp =>
            rw [hc] at hb
            exact armCmpMemDst_pure (by
              simpa [Nat.add_assoc] using (hs.append (PureIns.single hld)).append
                (PureIns.bound 3 (armCmpImmIns?_pure hc) (by decide))) hb
          | none =>
            rw [hc] at hb
            exact armCmpMemDst_pure (by
              simpa [Nat.add_assoc] using (hs.append (PureIns.single hld)).append
                ((armMovImmI_pure XReg.X16 _).append
                  (PureIns.single (armSubsR_pure RegWidth.W32 XReg.X17 XReg.X16)))) hb
        · cases hc : armCmpImmIns? (armWidthOf n) XReg.X17 cb with
          | some cmp =>
            rw [hc] at hb
            exact armCmpMemDst_pure (by
              simpa [Nat.add_assoc] using (hs.append (PureIns.single hld)).append
                (PureIns.bound 3 (armCmpImmIns?_pure hc) (by decide))) hb
          | none =>
            rw [hc] at hb
            exact armCmpMemDst_pure (by
              simpa [Nat.add_assoc] using (hs.append (PureIns.single hld)).append
                ((armMovImmI_pure XReg.X16 _).append
                  (PureIns.single (armSubsR_pure _ XReg.X17 XReg.X16)))) hb
  dsimp only [armCmpMemTailIns] at h
  simp only [Bind.bind, Option.bind] at h
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨ldDir, hld, h⟩
    exact hbody (armLoadSextDirI_pure ha hld) h
  · rcases Option.bind_eq_some_iff.mp h with ⟨ldDir, hld, h⟩
    exact hbody (armLoadDirI_pure ha hld) h

private theorem armCmpMemAddrScrIns_pure {scr sa o n a pb dst ci cl scr' sa'}
    (h : armCmpMemAddrScrIns scr sa o n a pb dst = some (ci, cl, scr', sa')) :
    PureIns 8 ci := by
  dsimp only [armCmpMemAddrScrIns] at h
  split at h
  · exact absurd h (by simp)
  · rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
    split at h
    · exact absurd h (by simp)
    · rcases Option.bind_eq_some_iff.mp h with ⟨⟨ci', cl'⟩, htail, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, _, _⟩
      have hsup := armSetupAddrScr2_pure scr sa scale a
      exact armCmpMemTailIns_pure hsup.1 hsup.2 htail

theorem armCmpMemAddrScr_pureB {scr sa o n a pb dst ci cl scr' sa'}
    (h : armCmpMemAddrScr scr sa o n a pb dst = some (ci, cl, scr', sa')) :
    PureB ci := by
  dsimp only [armCmpMemAddrScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl', s', sa''⟩, hc, h2⟩
  simp only [Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _, _, _⟩
  exact (armCmpMemAddrScrIns_pure hc).emitClean (by decide)

theorem armCmpMem_pureB {o n a pb dst ci cl}
    (h : armCmpMem o n a pb dst = some (ci, cl)) :
    PureB ci := by
  refine PureB.of_emitCleanPair (n := 8) h (fun ins cl' hc => ?_) (by decide)
  rcases Option.map_eq_some_iff.mp hc with ⟨⟨ins', cl'', s', sa'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _⟩
  exact armCmpMemAddrScrIns_pure h1

private theorem armCmpMemZextIdxAddrScrIns_pure
    {scr sa o n base idx sc disp pb dst ci cl scr' sa'}
    (h : armCmpMemZextIdxAddrScrIns scr sa o n base idx sc disp pb dst =
      some (ci, cl, scr', sa')) :
    PureIns 6 ci := by
  dsimp only [armCmpMemZextIdxAddrScrIns] at h
  split at h
  · exact absurd h (by simp)
  · rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨setup, addr, scr1, sa1⟩, hsup, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ci', cl'⟩, htail, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _, _⟩
    have hsup' := armSetupAddrZextScr2_pure hsup
    exact armCmpMemTailIns_pure hsup'.1 hsup'.2 htail

theorem armCmpMemZextIdxAddrScr_pureB
    {scr sa o n base idx sc disp pb dst ci cl scr' sa'}
    (h : armCmpMemZextIdxAddrScr scr sa o n base idx sc disp pb dst =
      some (ci, cl, scr', sa')) :
    PureB ci := by
  dsimp only [armCmpMemZextIdxAddrScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl', s', sa''⟩, hc, h2⟩
  simp only [Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _, _, _⟩
  exact (armCmpMemZextIdxAddrScrIns_pure hc).emitClean (by decide)

theorem armCmpMemZextIdx_pureB {o n base idx sc disp pb dst ci cl}
    (h : armCmpMemZextIdx o n base idx sc disp pb dst = some (ci, cl)) :
    PureB ci := by
  refine PureB.of_emitCleanPair (n := 6) h (fun ins cl' hc => ?_) (by decide)
  rcases Option.map_eq_some_iff.mp hc with ⟨⟨ins', cl'', s', sa'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _⟩
  exact armCmpMemZextIdxAddrScrIns_pure h1

/-! ## 2. `armOp*` `PureB` Bounds -/

theorem armWidth_pure (f : RegWidth → Instr)
    (hf : ∀ w, isPureInstr (f w) = true) (n : Nat) :
    isPureInstr (f (armWidthOf n)) = true := hf (armWidthOf n)

private theorem armBinDirFlagsI_pure (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) :
    isPureInstr (armBinDirFlagsI k w d ra rb) = true := by
  cases k with
  | add => cases w <;> rfl
  | sub => cases w <;> rfl
  | and => cases w <;> rfl
  | mul => exact armBinDirI_pure ArmBinK.mul w d ra rb
  | or => exact armBinDirI_pure ArmBinK.or w d ra rb
  | xor => exact armBinDirI_pure ArmBinK.xor w d ra rb

private theorem armLogicImmFlagsDirI_pure {k w d ra imm ins}
    (h : armLogicImmFlagsDirI k w d ra imm = some ins) : isPureInstr ins = true := by
  cases k <;> dsimp only [armLogicImmFlagsDirI] at h
  all_goals cases h
  cases w <;> rfl

private theorem armBoolAndOrIns_pure {isOr pa pb d ci cl}
    (h : armBoolAndOrIns isOr pa pb d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolAndOrIns] at h
  have hfb : ∀ {ci' cl'}, (do
      let ⟨ca, ra⟩ ← armBoolArgInIns XReg.X16 pa
      let ⟨cb, rb⟩ ← armBoolArgInIns XReg.X17 pb
      some (ca ++ cb ++ [if isOr = true then
          armIselInsI (Operation.ORR_s (zr d RegWidth.W32) (zr ra RegWidth.W32) (sh rb))
        else armIselInsI (Operation.AND_s (zr d RegWidth.W32) (zr ra RegWidth.W32) (sh rb))],
        maskNone)) = some (ci', cl') → PureIns 5 ci' := by
    intro ci' cl' h0
    simp only [Bind.bind] at h0
    rcases Option.bind_eq_some_iff.mp h0 with ⟨⟨ca, ra⟩, ha, h0⟩
    rcases Option.bind_eq_some_iff.mp h0 with ⟨⟨cb, rb⟩, hb, h0⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, _⟩
    exact ((armBoolArgInIns_pure ha).append (armBoolArgInIns_pure hb)).append
      (PureIns.single (by cases isOr <;> rfl))
  have hfg : ∀ c r, PureIns 5 (if isOr = true then
      [armIselInsI (Operation.CSINC (zr d RegWidth.W32) (zr r RegWidth.W32) (xzr RegWidth.W32)
        (armNegCond c).toKraken)]
      else [armIselInsI (Operation.CSEL (zr d RegWidth.W32) (zr r RegWidth.W32) (xzr RegWidth.W32)
        c.toKraken)]) := by
    intro c r; cases isOr <;> exact PureIns.bound 5 (PureIns.single rfl) (by decide)
  cases pa with
  | vec v => cases v
  | gpr r => cases r with
    | SP => exact hfb h
    | reg r => cases pb with
      | vec v => cases v
      | gpr _ => exact hfb h
      | flag c =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact hfg c r
      | imm _ =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 5 (armMovImmI_pure d _) (by decide)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 5 (PureIns.single rfl) (by decide)
  | flag c1 => cases pb with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact hfb h
      | reg r =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact hfg c1 r
    | flag c2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      split
      · exact PureIns.bound 5 (PureIns.single (armCset64I_pure d c1)) (by decide)
      · split
        · exact PureIns.bound 5 (armMovImmI_pure d _) (by decide)
        · cases isOr
          · exact PureIns.bound 5 (PureIns.two (armCset64I_pure XReg.X16 c1) rfl) (by decide)
          · exact PureIns.bound 5 (PureIns.two (armCset64I_pure XReg.X16 c1) rfl) (by decide)
    | imm _ =>
      dsimp only at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact PureIns.bound 5 (armMovImmI_pure d _) (by decide)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact PureIns.bound 5 (PureIns.single (armCset64I_pure d c1)) (by decide)
  | imm _ => cases pb with
    | vec v => cases v
    | imm _ => exact hfb h
    | gpr r => cases r with
      | SP => exact hfb h
      | reg r =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 5 (armMovImmI_pure d _) (by decide)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 5 (PureIns.single rfl) (by decide)
    | flag c =>
      dsimp only at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact PureIns.bound 5 (armMovImmI_pure d _) (by decide)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact PureIns.bound 5 (PureIns.single (armCset64I_pure d c)) (by decide)

private theorem armBoolXorIns_pure {pa pb d ci cl}
    (h : armBoolXorIns pa pb d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolXorIns] at h
  have hfb : ∀ {ci' cl'}, (do
      let ⟨ca, ra⟩ ← armBoolArgInIns XReg.X16 pa
      let ⟨cb, rb⟩ ← armBoolArgInIns XReg.X17 pb
      some (ca ++ cb ++
        [armIselInsI (Operation.EOR_s (zr d RegWidth.W32) (zr ra RegWidth.W32) (sh rb))],
        maskNone)) = some (ci', cl') → PureIns 5 ci' := by
    intro ci' cl' h0
    simp only [Bind.bind] at h0
    rcases Option.bind_eq_some_iff.mp h0 with ⟨⟨ca, ra⟩, ha, h0⟩
    rcases Option.bind_eq_some_iff.mp h0 with ⟨⟨cb, rb⟩, hb, h0⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, _⟩
    exact ((armBoolArgInIns_pure ha).append (armBoolArgInIns_pure hb)).append
      (PureIns.single rfl)
  cases pa with
  | vec v => cases v
  | gpr r => cases r with
    | SP => exact hfb h
    | reg r => cases pb with
      | vec v => cases v
      | imm b =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        cases b <;> exact PureIns.bound 5 (PureIns.single rfl) (by decide)
      | _ => exact hfb h
  | flag c => cases pb with
    | vec v => cases v
    | imm b =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      exact PureIns.bound 5 (PureIns.single (armCset64I_pure d _)) (by decide)
    | _ => exact hfb h
  | imm b => cases pb with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact hfb h
      | reg r =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        cases b <;> exact PureIns.bound 5 (PureIns.single rfl) (by decide)
    | flag c =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      exact PureIns.bound 5 (PureIns.single (armCset64I_pure d _)) (by decide)
    | imm _ => exact hfb h

theorem armBoolOpIns_pure {sig} {code : OpCode sig [Ty.bool]} {pas d ci cl}
    (h : armBoolOpIns code pas d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolOpIns] at h
  cases code <;> simp only at h
  all_goals first
    | exact absurd h (by simp)
    | exact armBoolAndOrIns_pure h
    | exact armBoolXorIns_pure h
    | (cases hpa : pas.fst with
       | vec v => cases v
       | imm _ =>
         simp only [hpa, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
         exact PureIns.bound 5 (armMovImmI_pure d _) (by decide)
       | flag _ =>
         simp only [hpa, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
         exact PureIns.bound 5 (PureIns.single (armCset64I_pure d _)) (by decide)
       | gpr r => cases r with
         | SP => simp [hpa] at h
         | reg r =>
           simp only [hpa, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
           exact PureIns.bound 5 (PureIns.single rfl) (by decide))

theorem armCopyBitsIns_pure {n pa d ci cl}
    (h : armCopyBitsIns n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armCopyBitsIns] at h
  cases pa with
  | vec v => cases v
  | imm _ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    exact armMovImmI_pure d _
  | gpr r => cases r with
    | SP => exact absurd h (by simp)
    | reg r =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      exact PureIns.bound 2
        (PureIns.single (armWidth_pure (fun w => armIselInsI (Operation.ORR_s (zr d w) (xzr w)
          (sh r))) (fun w => by cases w <;> rfl) n)) (by decide)

theorem armZextOpIns_pure {m n pa d ci cl}
    (h : armZextOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armZextOpIns] at h
  split at h
  · exact absurd h (by simp)
  · cases pa with
    | vec v => cases v
    | imm _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact armMovImmI_pure d _
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg r =>
        dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 2 (PureIns.single rfl) (by decide)
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 2 (PureIns.single rfl) (by decide)
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
              exact PureIns.bound 2 (PureIns.single rfl) (by decide)
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
              exact PureIns.bound 2 (PureIns.single rfl) (by decide)

theorem armSextOpIns_pure {m n pa d ci cl}
    (h : armSextOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armSextOpIns] at h
  split at h
  · exact absurd h (by simp)
  · cases pa with
    | vec v => cases v
    | imm _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact armMovImmI_pure d _
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg r =>
        dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 2 (PureIns.single (armWidth_pure
            (fun w => armIselInsI (Operation.SBFM (zr d w) (zr r w) 0 7))
            (fun w => by cases w <;> rfl) n)) (by decide)
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 2 (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.SBFM (zr d w) (zr r w) 0 15))
              (fun w => by cases w <;> rfl) n)) (by decide)
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
              exact PureIns.bound 2 (PureIns.single (armWidth_pure
                (fun w => armIselInsI (Operation.SBFM (zr d w) (zr r w) 0 31))
                (fun w => by cases w <;> rfl) n)) (by decide)
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
              exact PureIns.bound 2 (PureIns.single rfl) (by decide)

theorem armTruncOpIns_pure {m n pa d ci cl}
    (h : armTruncOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armTruncOpIns] at h
  split at h
  · exact absurd h (by simp)
  · cases pa with
    | vec v => cases v
    | imm _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact armMovImmI_pure d _
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg r =>
        dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact PureIns.bound 2 (PureIns.single (armWidth_pure
          (fun w => armIselInsI (Operation.ORR_s (zr d w) (xzr w) (sh r)))
          (fun w => by cases w <;> rfl) n)) (by decide)

theorem armOfBoolOpIns_pure {n pa d ci cl}
    (h : armOfBoolOpIns n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armOfBoolOpIns] at h
  split at h
  · exact absurd h (by simp)
  · cases pa with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact absurd h (by simp)
      | reg _ =>
        dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; exact PureIns.bound 2 (PureIns.single rfl) (by decide)
    | imm _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact armMovImmI_pure d _
    | flag c =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact PureIns.bound 2 (PureIns.single (armCset64I_pure d c)) (by decide)

private theorem armBinOpFlagsScrCore_pure {scr k n pa pb d ci cl scr'}
    (h : armBinOpFlagsScrCore scr k n pa pb d = some (ci, cl, scr')) : PureIns 5 ci := by
  have hfb : ∀ {ci' cl' scr''}, (do
      let ⟨ca, ra, scr1⟩ ← armArgInScr scr XReg.X16 pa
      let ⟨cb, rb, scr2⟩ ← armArgInScr scr1 XReg.X17 pb
      some (ca ++ cb ++ [armBinDirFlagsI k (armWidthOf n) d ra rb], maskNZCV, scr2)) =
      some (ci', cl', scr'') → PureIns 5 ci' := by
    intro ci' cl' scr'' h0
    simp only [Bind.bind] at h0
    rcases Option.bind_eq_some_iff.mp h0 with ⟨⟨ca, ra, scr1⟩, ha, h0⟩
    rcases Option.bind_eq_some_iff.mp h0 with ⟨⟨cb, rb, scr2⟩, hb, h0⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, _, _⟩
    exact ((armArgInScr_pure ha).append (armArgInScr_pure hb)).append
      (PureIns.single (armBinDirFlagsI_pure k _ d ra rb))
  dsimp only [armBinOpFlagsScrCore] at h
  cases k
  all_goals try exact hfb h
  · cases pa with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact hfb h
      | reg ra => cases pb with
        | vec v => cases v
        | imm cb =>
          dsimp only at h
          cases hc : armAddSubImmFlagsI? false (armWidthOf n) d ra cb with
          | some dir =>
            simp only [hc, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 (PureIns.single (armAddSubImmFlagsI?_pure hc)) (by decide)
          | none =>
            simp only [hc, Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb', rb, scr'⟩, hb, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 ((armArgInScr_pure hb).append
              (PureIns.single (armBinDirFlagsI_pure ArmBinK.add _ d ra rb))) (by decide)
        | _ => exact hfb h
    | imm ca => cases pb with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact hfb h
        | reg rb =>
          dsimp only at h
          cases hc : armAddSubImmFlagsI? false (armWidthOf n) d rb ca with
          | some dir =>
            simp only [hc, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 (PureIns.single (armAddSubImmFlagsI?_pure hc)) (by decide)
          | none =>
            simp only [hc, Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca', ra, scr'⟩, ha, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 ((armArgInScr_pure ha).append
              (PureIns.single (armBinDirFlagsI_pure ArmBinK.add _ d ra rb))) (by decide)
      | imm _ => exact hfb h
  · cases pa with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact hfb h
      | reg ra => cases pb with
        | vec v => cases v
        | imm cb =>
          dsimp only at h
          cases hc : armAddSubImmFlagsI? true (armWidthOf n) d ra cb with
          | some dir =>
            simp only [hc, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 (PureIns.single (armAddSubImmFlagsI?_pure hc)) (by decide)
          | none =>
            simp only [hc, Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb', rb, scr'⟩, hb, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 ((armArgInScr_pure hb).append
              (PureIns.single (armBinDirFlagsI_pure ArmBinK.sub _ d ra rb))) (by decide)
        | _ => exact hfb h
    | imm ca => cases pb with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact hfb h
        | reg rb =>
          dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.SUBS_s (zr d w) (xzr w) (sh rb)))
              (fun w => by cases w <;> rfl) n)) (by decide)
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
              exact PureIns.bound 5 (PureIns.single (armWidth_pure
                (fun w => armIselInsI (Operation.ORN_s (zr d w) (xzr w) (sh rb)))
                (fun w => by cases w <;> rfl) n)) (by decide)
            · simp only [Bind.bind] at h
              rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca', ra, scr'⟩, ha, h⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
              exact PureIns.bound 5 ((armArgInScr_pure ha).append
                (PureIns.single (armBinDirFlagsI_pure ArmBinK.sub _ d ra rb))) (by decide)
      | imm _ => exact hfb h
  · cases pa with
    | vec v => cases v
    | gpr r => cases r with
      | SP => exact hfb h
      | reg ra => cases pb with
        | vec v => cases v
        | imm cb =>
          dsimp only at h; split at h
          · simp only [Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 (PureIns.single (armLogicImmFlagsDirI_pure hd)) (by decide)
          · simp only [Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb', rb, scr'⟩, hb, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 ((armArgInScr_pure hb).append
              (PureIns.single (armBinDirFlagsI_pure ArmBinK.and _ d ra rb))) (by decide)
        | _ => exact hfb h
    | imm ca => cases pb with
      | vec v => cases v
      | gpr r => cases r with
        | SP => exact hfb h
        | reg rb =>
          dsimp only at h; split at h
          · simp only [Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 (PureIns.single (armLogicImmFlagsDirI_pure hd)) (by decide)
          · simp only [Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca', ra, scr'⟩, ha, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
            exact PureIns.bound 5 ((armArgInScr_pure ha).append
              (PureIns.single (armBinDirFlagsI_pure ArmBinK.and _ d ra rb))) (by decide)
      | imm _ => exact hfb h

theorem armBinOpFlagsScrIns_pure {scr k n pa pb d vh ci cl scr'}
    (h : armBinOpFlagsScrIns scr k n pa pb d vh = some (ci, cl, scr')) : PureIns 5 ci := by
  dsimp only [armBinOpFlagsScrIns] at h
  cases k <;> dsimp only at h <;> split at h
  all_goals first | exact armBinOpScrIns_pure h | exact armBinOpFlagsScrCore_pure h

theorem armBinOpFlagsIns_pure {k n pa pb d vh ci cl}
    (h : armBinOpFlagsIns k n pa pb d vh = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBinOpFlagsIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl', s'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
  exact armBinOpFlagsScrIns_pure h1

theorem armBinOpIns_pure {k n pa pb d ci cl}
    (h : armBinOpIns k n pa pb d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBinOpIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ins, cl', s'⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
  exact armBinOpScrIns_pure h1

theorem armShiftOpIns_pure {k n pa pb d ci cl}
    (h : armShiftOpIns k n pa pb d = some (ci, cl)) : PureIns 7 ci := by
  dsimp only [armShiftOpIns] at h
  split at h
  · exact absurd h (by simp)
  · cases k <;> dsimp only at h <;> split at h
    · cases pa with
      | vec v => cases v
      | gpr r => cases r with
        | reg ra => cases pb with
          | vec v => cases v
          | imm cb =>
            dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 7 (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.UBFM (zr d w) (zr ra w)
                ((w.bits - BitVec.toNat cb % n) % w.bits) (w.bits - 1 - BitVec.toNat cb % n)))
              (fun w => by cases w <;> rfl) n)) (by decide)
          | gpr _ =>
            simp only [Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
              (PureIns.single (armWidth_pure
                (fun w => armIselInsI (Operation.LSLV (zr d w) (zr ra' w) (zr rb w)))
                (fun w => by cases w <;> rfl) n))) (by decide)
        | SP =>
          simp only [Bind.bind] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.LSLV (zr d w) (zr ra' w) (zr rb w)))
              (fun w => by cases w <;> rfl) n))) (by decide)
      | imm _ =>
        simp only [Bind.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
          (PureIns.single (armWidth_pure
            (fun w => armIselInsI (Operation.LSLV (zr d w) (zr ra' w) (zr rb w)))
            (fun w => by cases w <;> rfl) n))) (by decide)
    · simp only [Bind.bind] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      have hnil : PureIns 0 ([] : List Instr) := ⟨by decide, fun _ hi => by simp at hi⟩
      refine PureIns.bound 7 (((((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
        hnil).append (PureIns.single ?_)).append (PureIns.single ?_)) (by decide)
      · rfl
      · rfl
    · cases pa with
      | vec v => cases v
      | gpr r => cases r with
        | reg ra => cases pb with
          | vec v => cases v
          | imm cb =>
            dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 7 (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.UBFM (zr d w) (zr ra w) (BitVec.toNat cb % n)
                (w.bits - 1))) (fun w => by cases w <;> rfl) n)) (by decide)
          | gpr _ =>
            simp only [Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
              (PureIns.single (armWidth_pure
                (fun w => armIselInsI (Operation.LSRV (zr d w) (zr ra' w) (zr rb w)))
                (fun w => by cases w <;> rfl) n))) (by decide)
        | SP =>
          simp only [Bind.bind] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.LSRV (zr d w) (zr ra' w) (zr rb w)))
              (fun w => by cases w <;> rfl) n))) (by decide)
      | imm _ =>
        simp only [Bind.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
          (PureIns.single (armWidth_pure
            (fun w => armIselInsI (Operation.LSRV (zr d w) (zr ra' w) (zr rb w)))
            (fun w => by cases w <;> rfl) n))) (by decide)
    · simp only [Bind.bind] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      exact ((((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
        (PureIns.single (armExt32I_pure false n XReg.X16 ra))).append
        (PureIns.single (by rfl))).append (PureIns.single (by rfl))
    · cases pa with
      | vec v => cases v
      | gpr r => cases r with
        | reg ra => cases pb with
          | vec v => cases v
          | imm cb =>
            dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 7 (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.SBFM (zr d w) (zr ra w) (BitVec.toNat cb % n)
                (w.bits - 1))) (fun w => by cases w <;> rfl) n)) (by decide)
          | gpr _ =>
            simp only [Bind.bind] at h
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
            rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
              (PureIns.single (armWidth_pure
                (fun w => armIselInsI (Operation.ASRV (zr d w) (zr ra' w) (zr rb w)))
                (fun w => by cases w <;> rfl) n))) (by decide)
        | SP =>
          simp only [Bind.bind] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.ASRV (zr d w) (zr ra' w) (zr rb w)))
              (fun w => by cases w <;> rfl) n))) (by decide)
      | imm _ =>
        simp only [Bind.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra'⟩, ha, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact PureIns.bound 7 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
          (PureIns.single (armWidth_pure
            (fun w => armIselInsI (Operation.ASRV (zr d w) (zr ra' w) (zr rb w)))
            (fun w => by cases w <;> rfl) n))) (by decide)
    · simp only [Bind.bind] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      exact ((((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
        (PureIns.single (armExt32I_pure true n XReg.X16 ra))).append
        (PureIns.single (by rfl))).append (PureIns.single (by rfl))

theorem armRotOpIns_pure {isLeft n pa pb d ci cl}
    (h : armRotOpIns isLeft n pa pb d = some (ci, cl)) : PureIns 9 ci := by
  dsimp only [armRotOpIns] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · have hfb : ∀ {ci' cl'}, (do
          let ⟨ca, ra⟩ ← armArgInIns XReg.X16 pa
          let ⟨cb, rb⟩ ← armArgInIns XReg.X17 pb
          if isLeft = true then
            some (ca ++ cb ++
              [armIselInsI (Operation.SUB_s (zr XReg.X17 (armWidthOf n)) (xzr (armWidthOf n))
                (sh rb)),
               armIselInsI (Operation.RORV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
                (zr XReg.X17 (armWidthOf n)))], maskNone)
          else some (ca ++ cb ++
            [armIselInsI (Operation.RORV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
              (zr rb (armWidthOf n)))], maskNone)) = some (ci', cl') → PureIns 9 ci' := by
        intro ci' cl' h0
        simp only [Bind.bind] at h0
        rcases Option.bind_eq_some_iff.mp h0 with ⟨⟨ca, ra⟩, ha, h0⟩
        rcases Option.bind_eq_some_iff.mp h0 with ⟨⟨cb, rb⟩, hb, h0⟩
        split at h0
        · simp only [Option.some.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, _⟩
          exact PureIns.bound 9 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.two
              (armWidth_pure (fun w => armIselInsI (Operation.SUB_s (zr XReg.X17 w) (xzr w)
                (sh rb))) (fun w => by cases w <;> rfl) n)
              (armWidth_pure (fun w => armIselInsI (Operation.RORV (zr d w) (zr ra w)
                (zr XReg.X17 w))) (fun w => by cases w <;> rfl) n))) (by decide)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, _⟩
          exact PureIns.bound 9 (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
            (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.RORV (zr d w) (zr ra w) (zr rb w)))
              (fun w => by cases w <;> rfl) n))) (by decide)
      cases pa with
      | vec v => cases v
      | imm _ => dsimp only at h; exact hfb h
      | gpr r => cases r with
        | SP => exact hfb h
        | reg ra => cases pb with
          | vec v => cases v
          | gpr _ => dsimp only at h; exact hfb h
          | imm cb =>
            dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact PureIns.bound 9 (PureIns.single (armWidth_pure
              (fun w => armIselInsI (Operation.EXTR (zr d w) (zr ra w) (zr ra w)
                (if isLeft = true then (n - BitVec.toNat cb % n) % n else BitVec.toNat cb % n)))
              (fun w => by cases w <;> rfl) n)) (by decide)
    · simp only [Bind.bind] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      have hrep : PureIns 2 [armExt32I false n XReg.X16 ra,
          armIselInsI (Operation.ORR_s (zr XReg.X16 RegWidth.W32) (zr XReg.X16 RegWidth.W32)
            { reg := zr XReg.X16 RegWidth.W32, amount := Int64.ofNat n,
              shift := ShiftType.LSL })] :=
        PureIns.two (armExt32I_pure false n XReg.X16 ra) rfl
      cases isLeft
      · exact PureIns.bound 9
          (((((armArgInIns_pure ha).append (armArgInIns_pure hb)).append hrep).append
            (PureIns.single rfl)).append (PureIns.single rfl)) (by decide)
      · exact (((((armArgInIns_pure ha).append (armArgInIns_pure hb)).append hrep).append
          (PureIns.two rfl rfl)).append (PureIns.single rfl))

theorem armDivRemOpIns_pure {k n pa pb d ci cl}
    (h : armDivRemOpIns k n pa pb d = some (ci, cl)) : PureIns 8 ci := by
  dsimp only [armDivRemOpIns] at h
  split at h
  · exact absurd h (by simp)
  · cases k <;> dsimp only at h <;>
      simp only [ite_true, ite_false, Bool.false_eq_true] at h <;> split at h
    all_goals first
      | (cases pa with
         | vec v => cases v
         | imm _ => cases pb with
           | vec v => cases v
           | imm _ =>
             dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
             rcases h with ⟨rfl, _⟩; exact PureIns.bound 8 (armMovImmI_pure d _) (by decide)
           | gpr _ =>
             dsimp only at h; simp only [Bind.bind] at h
             rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
             rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
             simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
             first
               | (refine PureIns.bound 8 (((armArgInIns_pure ha).append
                    (armArgInIns_pure hb)).append (PureIns.two ?_ ?_)) (by decide) <;>
                  (generalize armWidthOf n = rw; cases rw <;> rfl))
               | (refine PureIns.bound 8 (((armArgInIns_pure ha).append
                    (armArgInIns_pure hb)).append (PureIns.single ?_)) (by decide);
                  generalize armWidthOf n = rw; cases rw <;> rfl)
         | gpr _ =>
           dsimp only at h; simp only [Bind.bind] at h
           rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
           rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
           simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
           first
             | (refine PureIns.bound 8 (((armArgInIns_pure ha).append
                  (armArgInIns_pure hb)).append (PureIns.two ?_ ?_)) (by decide) <;>
                (generalize armWidthOf n = rw; cases rw <;> rfl))
             | (refine PureIns.bound 8 (((armArgInIns_pure ha).append
                  (armArgInIns_pure hb)).append (PureIns.single ?_)) (by decide);
                generalize armWidthOf n = rw; cases rw <;> rfl))
      | (simp only [Bind.bind] at h
         rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h⟩
         rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb⟩, hb, h⟩
         simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
         first
           | exact (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
               (PureIns.two (armExt32I_pure _ n XReg.X16 ra)
                 (armExt32I_pure _ n XReg.X17 rb))).append (PureIns.two rfl rfl)
           | exact PureIns.bound 8 ((((armArgInIns_pure ha).append
               (armArgInIns_pure hb)).append (PureIns.two (armExt32I_pure _ n XReg.X16 ra)
                 (armExt32I_pure _ n XReg.X17 rb))).append (PureIns.single rfl)) (by decide))

end LeanQbe.T.Arm64
