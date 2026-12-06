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

private theorem armAddUxtwI_pure (d rb : Reg) (ri : XReg) (amt : ExtendAmount) :
    isPureInstr (armAddUxtwI d rb ri amt) = true := by
  cases d <;> cases rb <;> rfl

macro_rules
  | `(tactic| pure_instr) => `(tactic| (
      first
      | exact armSubsR_pure _ _ _
      | exact armAddSLsl_pure _ _ _ _
      | exact armOrrR_pure _ _ _
      | exact armUbfm_pure _ _ _ _
      | exact armAddUxtwI_pure _ _ _ _))

private theorem armLeaArithScrIns_pure {sa w base? idx sc disp rd ci cl sa'}
    (h : armLeaArithScrIns sa w base? idx sc disp rd = some (ci, cl, sa')) :
    PureIns 2 ci := by
  dsimp only [armLeaArithScrIns] at h; split at h; · cases h
  cases rd <;> cases idx <;> cases base? <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armLeaArithScr_pureB {sa w base? idx sc disp rd ci cl sa'}
    (h : armLeaArithScr sa w base? idx sc disp rd = some (ci, cl, sa')) :
    PureB ci :=
  PureB.of_map3 h fun _ _ _ => armLeaArithScrIns_pure

theorem armLeaArith_pureB {w base? idx sc disp rd ci cl}
    (h : armLeaArith w base? idx sc disp rd = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _⟩, h1, h2⟩
    cases h2; exact armLeaArithScrIns_pure h1

private theorem armLeaArithZextScrIns_pure {sa base? idx shift disp rd ci cl sa'}
    (h : armLeaArithZextScrIns sa base? idx shift disp rd = some (ci, cl, sa')) :
    PureIns 2 ci := by
  dsimp only [armLeaArithZextScrIns] at h
  cases rd <;> cases idx <;> cases base? <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armLeaArithZextScr_pureB {sa base? idx shift disp rd ci cl sa'}
    (h : armLeaArithZextScr sa base? idx shift disp rd = some (ci, cl, sa')) :
    PureB ci :=
  PureB.of_map3 h fun _ _ _ => armLeaArithZextScrIns_pure

theorem armLeaArithZext_pureB {base? idx shift disp rd ci cl}
    (h : armLeaArithZext base? idx shift disp rd = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _⟩, h1, h2⟩
    cases h2; exact armLeaArithZextScrIns_pure h1

private theorem armCmpMemSwapSeq_pure {sgn n pb sq}
    (h : armCmpMemSwapSeq sgn n pb = some sq) : PureIns 3 sq := by
  dsimp only [armCmpMemSwapSeq] at h
  cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals pure_ins h

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (apply armCmpMemSwapSeq_pure; assumption))

private theorem armCmpSeqFinish_pure {m : Nat} {pre : List Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond Ty.bool} {ci : List Instr} {cl : FlagMask}
    (hm : armCmpSeqFinish pre cond dst = some (ci, cl))
    (hpre : PureIns m pre) : PureIns (m + 1) ci := by
  dsimp only [armCmpSeqFinish] at hm
  cases dst <;> try cases ‹Reg›
  all_goals pure_ins hm

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (apply armCmpSeqFinish_pure; assumption; pure_ins_raw))

private theorem armCmpMemTailIns_pure {k o n setup addr pb dst ci cl}
    (hs : PureIns k setup) (ha : isPureAddrExpr addr = true)
    (h : armCmpMemTailIns o n setup addr pb dst = some (ci, cl)) :
    PureIns (k + 5) ci := by
  dsimp only [armCmpMemTailIns] at h
  simp only [Bind.bind, Option.bind] at h
  split at h <;> (
    rcases Option.bind_eq_some_iff.mp h with ⟨ldDir, hld, h⟩
    have hldPure : isPureInstr ldDir = true := by pure_instr
    clear hld
    cases pb <;> try (apply empty_elim_pure; assumption)
    all_goals try cases ‹Reg›
    all_goals pure_ins h)

private theorem armCmpMemAddrScrIns_pure {scr sa o n a pb dst ci cl scr' sa'}
    (h : armCmpMemAddrScrIns scr sa o n a pb dst = some (ci, cl, scr', sa')) :
    PureIns 8 ci := by
  dsimp only [armCmpMemAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, h⟩
  cases h
  have hsup := armSetupAddrScr2_pure scr sa scale a
  exact armCmpMemTailIns_pure hsup.1 hsup.2 htail

theorem armCmpMemAddrScr_pureB {scr sa o n a pb dst ci cl scr' sa'}
    (h : armCmpMemAddrScr scr sa o n a pb dst = some (ci, cl, scr', sa')) :
    PureB ci :=
  PureB.of_map4 h fun _ _ _ _ => armCmpMemAddrScrIns_pure

theorem armCmpMem_pureB {o n a pb dst ci cl}
    (h : armCmpMem o n a pb dst = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armCmpMemAddrScrIns_pure h1

private theorem armCmpMemZextIdxAddrScrIns_pure
    {scr sa o n base idx sc disp pb dst ci cl scr' sa'}
    (h : armCmpMemZextIdxAddrScrIns scr sa o n base idx sc disp pb dst =
      some (ci, cl, scr', sa')) :
    PureIns 6 ci := by
  dsimp only [armCmpMemZextIdxAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hsup, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, h⟩
  cases h
  have hsup' := armSetupAddrZextScr2_pure hsup
  exact armCmpMemTailIns_pure hsup'.1 hsup'.2 htail

theorem armCmpMemZextIdxAddrScr_pureB
    {scr sa o n base idx sc disp pb dst ci cl scr' sa'}
    (h : armCmpMemZextIdxAddrScr scr sa o n base idx sc disp pb dst =
      some (ci, cl, scr', sa')) :
    PureB ci :=
  PureB.of_map4 h fun _ _ _ _ => armCmpMemZextIdxAddrScrIns_pure

theorem armCmpMemZextIdx_pureB {o n base idx sc disp pb dst ci cl}
    (h : armCmpMemZextIdx o n base idx sc disp pb dst = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armCmpMemZextIdxAddrScrIns_pure h1

/-! ## 2. `armOp*` `PureB` Bounds -/

theorem armWidth_pure (f : RegWidth → Instr)
    (hf : ∀ w, isPureInstr (f w) = true) (n : Nat) :
    isPureInstr (f (armWidthOf n)) = true := hf (armWidthOf n)

private theorem armBinDirFlagsI_pure (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) :
    isPureInstr (armBinDirFlagsI k w d ra rb) = true := by
  cases k <;> cases w <;> rfl

private theorem armLogicImmFlagsDirI_pure {k w d ra imm ins}
    (h : armLogicImmFlagsDirI k w d ra imm = some ins) : isPureInstr ins = true := by
  cases k <;> dsimp only [armLogicImmFlagsDirI] at h
  all_goals cases h
  cases w <;> rfl

macro_rules
  | `(tactic| pure_instr) => `(tactic| (
      first
      | exact armBinDirFlagsI_pure _ _ _ _ _
      | (apply armLogicImmFlagsDirI_pure; assumption)))

private theorem armBoolAndOrIns_pure {isOr pa pb d ci cl}
    (h : armBoolAndOrIns isOr pa pb d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolAndOrIns] at h
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals cases isOr <;> pure_ins h

private theorem armBoolXorIns_pure {pa pb d ci cl}
    (h : armBoolXorIns pa pb d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolXorIns] at h
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals try cases ‹Bool›
  all_goals pure_ins h

theorem armBoolOpIns_pure {sig} {code : OpCode sig [Ty.bool]} {pas d ci cl}
    (h : armBoolOpIns code pas d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolOpIns] at h
  cases code <;> simp only at h
  all_goals first
    | exact absurd h (by simp)
    | exact armBoolAndOrIns_pure h
    | exact armBoolXorIns_pure h
    | (rcases pas with ⟨pa, ⟨⟩⟩; cases pa <;> (try cases ‹Reg›) <;> dsimp only at h <;> pure_ins h)

theorem armCopyBitsIns_pure {n pa d ci cl}
    (h : armCopyBitsIns n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armCopyBitsIns] at h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armZextOpIns_pure {m n pa d ci cl}
    (h : armZextOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armZextOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armSextOpIns_pure {m n pa d ci cl}
    (h : armSextOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armSextOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armTruncOpIns_pure {m n pa d ci cl}
    (h : armTruncOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armTruncOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armOfBoolOpIns_pure {n pa d ci cl}
    (h : armOfBoolOpIns n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armOfBoolOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

private theorem armBinOpFlagsScrCore_pure {scr k n pa pb d ci cl scr'}
    (h : armBinOpFlagsScrCore scr k n pa pb d = some (ci, cl, scr')) : PureIns 5 ci := by
  dsimp only [armBinOpFlagsScrCore] at h
  cases k <;> cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armBinOpFlagsScrIns_pure {scr k n pa pb d vh ci cl scr'}
    (h : armBinOpFlagsScrIns scr k n pa pb d vh = some (ci, cl, scr')) : PureIns 5 ci := by
  dsimp only [armBinOpFlagsScrIns] at h
  cases k <;> dsimp only at h <;> split at h
  all_goals first | exact armBinOpScrIns_pure h | exact armBinOpFlagsScrCore_pure h

theorem armBinOpFlagsIns_pure {k n pa pb d vh ci cl}
    (h : armBinOpFlagsIns k n pa pb d vh = some (ci, cl)) : PureIns 5 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armBinOpFlagsScrIns_pure h1

theorem armBinOpIns_pure {k n pa pb d ci cl}
    (h : armBinOpIns k n pa pb d = some (ci, cl)) : PureIns 5 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armBinOpScrIns_pure h1

theorem armShiftOpIns_pure {k n pa pb d ci cl}
    (h : armShiftOpIns k n pa pb d = some (ci, cl)) : PureIns 7 ci := by
  dsimp only [armShiftOpIns] at h; split at h; · cases h
  cases k <;> dsimp only at h <;> split at h
  all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armRotOpIns_pure {isLeft n pa pb d ci cl}
    (h : armRotOpIns isLeft n pa pb d = some (ci, cl)) : PureIns 9 ci := by
  dsimp only [armRotOpIns] at h; split at h; · cases h
  cases isLeft <;> split at h
  all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armDivRemOpIns_pure {k n pa pb d ci cl}
    (h : armDivRemOpIns k n pa pb d = some (ci, cl)) : PureIns 8 ci := by
  dsimp only [armDivRemOpIns] at h; split at h; · cases h
  cases k <;> dsimp only at h <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] at h <;> split at h
  all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals pure_ins h

end LeanQbe.T.Arm64
