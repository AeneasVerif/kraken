/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.BioConcurrencyLitmus

/-! # Verified Real-Machine-Code 8-Word BIO Echo Worker (`BioEchoWorker`) -/

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open Kraken.RISCV Bio.Verify.BioIsa

@[expose] public section

def echoWorkerWords : List W :=
  let a := encAddi
  [ a 10 0 1, a 28 10 0, a 10 0 2, a 27 10 0, a 10 30 0, a 11 0 8, a 12 16 0,
    a 18 12 0, a 11 11 (-1), encBne 11 0 (-12), a 10 0 4, a 28 10 0, encJal 0 0 ]

theorem echoWorker_wellFormed : checkBioWords echoWorkerWords = true := rfl

def runCore0 : Nat → BioCoreState → BioSharedState → BioCoreState × BioSharedState × Bool
  | 0, c, s => (c, s, true)
  | n + 1, c, s =>
    match stepCore 0 c s {} with
    | (c, s, .stepped) => runCore0 n c s
    | (c, s, _) => (c, s, false)

def echoImem : Imem := loadWordsImem 0 echoWorkerWords

theorem echo_startup_publishes_ready_and_blocks :
    let (c, s, ok) := runCore0 4 {} { imems := ⟨echoImem, {}, {}, {}⟩ }
    let (cb, sb, tb) := stepCore 0 c s {}
    ok = true ∧ c.pc = 0x10 ∧ c.eventMask = 2 ∧ s.eventBits = 1 ∧
    cb = c ∧ sb = s ∧ tb = .blocked .event := by
  repeat constructor

theorem echo_parked_frame (c : BioCoreState) (s : BioSharedState) (env)
    (h1 : c.pc = 0x30) (h2 : c.trapped = false) (h3 : c.pendingWb = none)
    (h4 : s.imems.get 0 = echoImem) :
    stepCore 0 c s env = (c, s, .stepped) := by
  rw [stepCore_eq_clean_of_wellFormed _ _ _ _ h2 h3
    (d := ⟨⟨.JAL .x0 ↑0⟩, 4, .x0, .x0, false, false, none⟩) (by
      simp [h1, bioFetchHalf, bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, h4]
      rfl) rfl]
  have hdp : ∀ r, execBioDatapathOp 0 s r 0x30#32 (.JAL .x0 ↑0) 4 none =
      some (0x30#32, none, s) := fun _ => by
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, evalBioEffects,
      ConstExpr.evalBranchTarget]
    rfl
  have hpop : popMaskedFifos s (archFifoRdMask (.JAL .x0 ↑0)) = s := rfl
  have hrb : ∀ c, checkArchReadBlock c s (.JAL .x0 ↑0) = none := fun _ => rfl
  have hdest : bioDestReg (.JAL .x0 ↑0) .x0 = none := rfl
  cases c
  simp_all [stepCoreCleanOp, opArchRd]

theorem echo_parked_frame_iter (n) (c : BioCoreState) (s : BioSharedState)
    (h1 : c.pc = 0x30) (h2 : c.trapped = false) (h3 : c.pendingWb = none)
    (h4 : s.imems.get 0 = echoImem) :
    runCore0 n c s = (c, s, true) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [runCore0, echo_parked_frame _ _ _ h1 h2 h3 h4, ih]

theorem echo_worker_concrete_8words_end_to_end :
    let xs := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80]
    let (c1, s1, o1) := runCore0 4 {} { imems := ⟨echoImem, {}, {}, {}⟩ }
    let (c3, s3, o3) := runCore0 36 c1
      { s1 with fifos := s1.fifos.set 0 ⟨xs, 0⟩, eventBits := s1.eventBits ||| 2 }
    o1 = true ∧ o3 = true ∧ c3.pc = 0x30 ∧ s3.eventBits = 7 ∧
    s3.fifos.e0.entries = [] ∧ s3.fifos.e2.entries = xs := by
  repeat constructor

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
