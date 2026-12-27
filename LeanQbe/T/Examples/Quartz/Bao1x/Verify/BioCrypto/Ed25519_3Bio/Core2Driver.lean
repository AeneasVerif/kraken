/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnEventNet
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedSafeGcd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 2 Full End-to-End Driver (`Ed25519_3Bio.Core2Driver`)

Connects `Core2CombDriver.c2_comb_to_phase4_exec` (`0x0000` -> `0x070c`), the 20-round SWAR
SafeGCD master loop `.Lc2_sg_loop` (`0x070c..0x0728` calling `divsteps_n_exec`), and
`Core2Stages.c2_park_end` (`0x072a`) into a single `CoreIoExec` proof covering the entire
execution of `ed25519_3core_c2` from reset to park:
- `c2SgLoopRun` / `c2FullTrace`: exact pure trace & SafeGCD matrix output model,
- `c2_full_exec`: full `CoreIoExec` from reset `pc = 0` to `CoreEndState 2` at `0x072a`,
- `c2FullTrace_pcs_indep`, `traceCommKind_c2FullTrace`, `ioOfTrace_c2FullTrace`: full secret-
  independent PC trace (100% uniform PCs on Core 2!), communication trace, and compressed IO.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords)

@[expose] public section

/-! ## 1. Core 2 SafeGCD Loop Trace & Pure Model -/

/-- Transition matrix 4-tuple `(u, v, q, r)` emitted by Core 2 in one SafeGCD round. -/
abbrev SgMat4 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

/-- One round of Core 2 `.Lc2_sg_loop` (`0x070c..0x0728`). When `nextFg = none` (final round,
`t2` reaches `0`), branches directly to `.Lc2_done` (`0x072a`); when `nextFg = some (f0', g0')`,
pops `(f0', g0')` from `FIFO2` (`x18`) and jumps back to `0x070c`. -/
noncomputable def c2SgRoundTrace (is10 : Bool) (u v q r : BitVec 32)
    (nextFg : Option (BitVec 32 × BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x070c#32, .pure), (0x070e#32, .pure)] ++
  divstepsNTr is10 ++
  [(0x0710#32, .fifoPush ⟨0, by decide⟩ u), (0x0712#32, .fifoPush ⟨0, by decide⟩ v),
   (0x0714#32, .fifoPush ⟨0, by decide⟩ q), (0x0716#32, .fifoPush ⟨0, by decide⟩ r),
   (0x0718#32, .fifoPush ⟨1, by decide⟩ u), (0x071a#32, .fifoPush ⟨1, by decide⟩ v),
   (0x071c#32, .fifoPush ⟨1, by decide⟩ q), (0x071e#32, .fifoPush ⟨1, by decide⟩ r),
   (0x0720#32, .pure)] ++
  match nextFg with
  | none => []
  | some (f0', g0') =>
    [(0x0724#32, .fifoPop ⟨2, by decide⟩ f0'), (0x0726#32, .fifoPop ⟨2, by decide⟩ g0'),
     (0x0728#32, .pure)]

/-- Run Core 2's SafeGCD loop starting from `(m, f0, g0)` with remaining `(f0', g0')` feedback
pairs `nexts` (length `19` for all 20 rounds). Returns `(trace, mats)`. -/
noncomputable def c2SgLoopRun (m f0 g0 : BitVec 32) :
    List (BitVec 32 × BitVec 32) → List (BitVec 32 × BioIoOp) × List SgMat4
  | [] =>
    let (_, u, v, q, r) := divstepsN_bv32 2 m f0 g0
    (c2SgRoundTrace true u v q r none, [(u, v, q, r)])
  | (f0', g0') :: rest =>
    let (m', u, v, q, r) := divstepsN_bv32 3 m f0 g0
    let (trRest, matsRest) := c2SgLoopRun m' f0' g0' rest
    (c2SgRoundTrace false u v q r (some (f0', g0')) ++ trRest, (u, v, q, r) :: matsRest)

/-- Full Core 2 trace from reset (`pc = 0`) through Comb, Phase 4 prep, and 20-round SafeGCD. -/
noncomputable def c2FullTrace (cmdLo21 : BitVec 32) (xInit yInit : List (BitVec 32))
    (iters : List C2IterInputs) (sgNexts : List (BitVec 32 × BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  let comb := c2CombToPhase4 cmdLo21 xInit yInit iters
  comb.1 ++ (c2SgLoopRun (-1#32) (-19#32) (comb.2.getD 0 0#32) sgNexts).1

/-! ## 2. PC-Uniformity, Communication Trace, and Compressed IO Reductions -/

theorem c2SgRoundTrace_pcs_indep (is10 : Bool) (u₁ v₁ q₁ r₁ u₂ v₂ q₂ r₂ : BitVec 32)
    (n₁ n₂ : Option (BitVec 32 × BitVec 32)) (hSome : n₁.isSome = n₂.isSome) :
    (c2SgRoundTrace is10 u₁ v₁ q₁ r₁ n₁).map Prod.fst =
    (c2SgRoundTrace is10 u₂ v₂ q₂ r₂ n₂).map Prod.fst := by
  cases n₁ <;> cases n₂ <;> simp at hSome <;>
    simp only [c2SgRoundTrace, List.map_append] <;> rfl

theorem c2SgLoopRun_pcs_indep (m₁ f₁ g₁ m₂ f₂ g₂ : BitVec 32)
    (l₁ l₂ : List (BitVec 32 × BitVec 32)) (hLen : l₁.length = l₂.length) :
    (c2SgLoopRun m₁ f₁ g₁ l₁).1.map Prod.fst = (c2SgLoopRun m₂ f₂ g₂ l₂).1.map Prod.fst := by
  induction l₁ generalizing m₁ f₁ g₁ m₂ f₂ g₂ l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      dsimp only [c2SgLoopRun]
      generalize divstepsN_bv32 2 m₁ f₁ g₁ = d1
      generalize divstepsN_bv32 2 m₂ f₂ g₂ = d2
      exact c2SgRoundTrace_pcs_indep true d1.2.1 d1.2.2.1 d1.2.2.2.1 d1.2.2.2.2
        d2.2.1 d2.2.2.1 d2.2.2.2.1 d2.2.2.2.2 none none rfl
    | cons _ _ => simp at hLen
  | cons p₁ r₁ ih =>
    cases l₂ with
    | nil => simp at hLen
    | cons p₂ r₂ =>
      dsimp only [c2SgLoopRun]
      generalize divstepsN_bv32 3 m₁ f₁ g₁ = d1
      generalize divstepsN_bv32 3 m₂ f₂ g₂ = d2
      simp only [List.map_append]
      rw [c2SgRoundTrace_pcs_indep false d1.2.1 d1.2.2.1 d1.2.2.2.1 d1.2.2.2.2
        d2.2.1 d2.2.2.1 d2.2.2.2.1 d2.2.2.2.2 (some p₁) (some p₂) rfl,
        ih d1.1 p₁.1 p₁.2 d2.1 p₂.1 p₂.2 r₂ (by simpa using hLen)]

theorem c2FullTrace_pcs_indep (cmd₁ cmd₂ : BitVec 32)
    (x₁ y₁ x₂ y₂ : List (BitVec 32)) (it₁ it₂ : List C2IterInputs)
    (sg₁ sg₂ : List (BitVec 32 × BitVec 32))
    (hc1 : isC2TblCmd cmd₁) (hc2 : isC2TblCmd cmd₂)
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hx2 : x₂.length = 8) (hy2 : y₂.length = 8)
    (hl1 : it₁.length = 21) (hl2 : it₂.length = 21)
    (hv1 : ∀ i ∈ it₁, i.Valid) (hv2 : ∀ i ∈ it₂, i.Valid)
    (hsg : sg₁.length = sg₂.length) :
    (c2FullTrace cmd₁ x₁ y₁ it₁ sg₁).map Prod.fst =
    (c2FullTrace cmd₂ x₂ y₂ it₂ sg₂).map Prod.fst := by
  simp only [c2FullTrace, List.map_append]
  rw [c2CombToPhase4_pcs_indep cmd₁ cmd₂ x₁ y₁ x₂ y₂ it₁ it₂ hc1 hc2 hx1 hy1 hx2 hy2 hl1 hl2 hv1
      hv2,
    c2SgLoopRun_pcs_indep _ _ _ _ _ _ sg₁ sg₂ hsg]

theorem ioOfTrace_divstepsN (is10 : Bool) : ioOfTrace (divstepsNTr is10) = [] := by
  simp only [divstepsNTr, divstepsSwarHalfTr, ioOfTrace_append, ioOfTrace_pureOffs, List.nil_append]

theorem ioOfTrace_c2SgRound (is10 : Bool) (u v q r : BitVec 32)
    (nextFg : Option (BitVec 32 × BitVec 32)) :
    ioOfTrace (c2SgRoundTrace is10 u v q r nextFg) =
      [.fifoPush ⟨0, by decide⟩ u, .fifoPush ⟨0, by decide⟩ v,
       .fifoPush ⟨0, by decide⟩ q, .fifoPush ⟨0, by decide⟩ r,
       .fifoPush ⟨1, by decide⟩ u, .fifoPush ⟨1, by decide⟩ v,
       .fifoPush ⟨1, by decide⟩ q, .fifoPush ⟨1, by decide⟩ r] ++
      match nextFg with
      | none => []
      | some (f0', g0') => [.fifoPop ⟨2, by decide⟩ f0', .fifoPop ⟨2, by decide⟩ g0'] := by
  cases nextFg with
  | none =>
    simp [c2SgRoundTrace, ioOfTrace_append, ioOfTrace_divstepsN, ioOfTrace_cons, ioOfTrace_nil,
      isCommOp]
  | some p =>
    rcases p with ⟨f0', g0'⟩
    simp [c2SgRoundTrace, ioOfTrace_append, ioOfTrace_divstepsN, ioOfTrace_cons, ioOfTrace_nil,
      isCommOp]

theorem traceCommKind_c2SgRound (is10 : Bool) (u₁ v₁ q₁ r₁ u₂ v₂ q₂ r₂ : BitVec 32)
    (n₁ n₂ : Option (BitVec 32 × BitVec 32)) (hSome : n₁.isSome = n₂.isSome) :
    traceCommKind (c2SgRoundTrace is10 u₁ v₁ q₁ r₁ n₁) =
    traceCommKind (c2SgRoundTrace is10 u₂ v₂ q₂ r₂ n₂) := by
  have hDiv : traceCommKind (divstepsNTr is10) = [] := by
    simp only [divstepsNTr, divstepsSwarHalfTr, traceCommKind_append, traceCommKind_pureOffs,
      List.nil_append]
  cases n₁ <;> cases n₂ <;> simp at hSome
  · simp only [c2SgRoundTrace, traceCommKind_append, hDiv, List.append_nil]
    rfl
  · simp only [c2SgRoundTrace, traceCommKind_append, hDiv, List.append_nil]
    rfl

theorem traceCommKind_c2SgLoopRun (m₁ f₁ g₁ m₂ f₂ g₂ : BitVec 32)
    (l₁ l₂ : List (BitVec 32 × BitVec 32)) (hLen : l₁.length = l₂.length) :
    traceCommKind (c2SgLoopRun m₁ f₁ g₁ l₁).1 = traceCommKind (c2SgLoopRun m₂ f₂ g₂ l₂).1 := by
  induction l₁ generalizing m₁ f₁ g₁ m₂ f₂ g₂ l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      dsimp only [c2SgLoopRun]
      generalize divstepsN_bv32 2 m₁ f₁ g₁ = d1
      generalize divstepsN_bv32 2 m₂ f₂ g₂ = d2
      exact traceCommKind_c2SgRound true d1.2.1 d1.2.2.1 d1.2.2.2.1 d1.2.2.2.2
        d2.2.1 d2.2.2.1 d2.2.2.2.1 d2.2.2.2.2 none none rfl
    | cons _ _ => simp at hLen
  | cons p₁ r₁ ih =>
    cases l₂ with
    | nil => simp at hLen
    | cons p₂ r₂ =>
      dsimp only [c2SgLoopRun]
      generalize divstepsN_bv32 3 m₁ f₁ g₁ = d1
      generalize divstepsN_bv32 3 m₂ f₂ g₂ = d2
      rw [traceCommKind_append, traceCommKind_append,
        traceCommKind_c2SgRound false d1.2.1 d1.2.2.1 d1.2.2.2.1 d1.2.2.2.2
          d2.2.1 d2.2.2.1 d2.2.2.2.1 d2.2.2.2.2 (some p₁) (some p₂) rfl,
        ih d1.1 p₁.1 p₁.2 d2.1 p₂.1 p₂.2 r₂ (by simpa using hLen)]

theorem traceCommKind_c2FullTrace (cmd₁ cmd₂ : BitVec 32)
    (x₁ y₁ x₂ y₂ : List (BitVec 32)) (it₁ it₂ : List C2IterInputs)
    (sg₁ sg₂ : List (BitVec 32 × BitVec 32))
    (hc1 : isC2TblCmd cmd₁) (hc2 : isC2TblCmd cmd₂)
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hx2 : x₂.length = 8) (hy2 : y₂.length = 8)
    (hl1 : it₁.length = 21) (hl2 : it₂.length = 21)
    (hv1 : ∀ i ∈ it₁, i.Valid) (hv2 : ∀ i ∈ it₂, i.Valid)
    (hsg : sg₁.length = sg₂.length) :
    traceCommKind (c2FullTrace cmd₁ x₁ y₁ it₁ sg₁) =
    traceCommKind (c2FullTrace cmd₂ x₂ y₂ it₂ sg₂) := by
  simp only [c2FullTrace, traceCommKind_append]
  rw [traceCommKind_c2CombToPhase4 cmd₁ cmd₂ x₁ y₁ x₂ y₂ it₁ it₂ hx1 hy1 hc1 hx2 hy2 hc2 hl1 hl2
    hv1 hv2, traceCommKind_c2SgLoopRun _ _ _ _ _ _ sg₁ sg₂ hsg]

end

/-! ## 3. Reflective Decode Certificates for Core 2 `.Lc2_sg_loop` -/

private abbrev c2SgDecBlk : List (Nat × MiniOp × Nat) :=
  [(0x070c, .imm .addi .x7 .x7 (-1), 2)]

private abbrev c2SgPush0Blk : List (Nat × MiniOp × Nat) :=
  [(0x0710, .fifoPush ⟨0, by decide⟩ .x8, 2),
   (0x0712, .fifoPush ⟨0, by decide⟩ .x9, 2),
   (0x0714, .fifoPush ⟨0, by decide⟩ .x5, 2),
   (0x0716, .fifoPush ⟨0, by decide⟩ .x6, 2)]

private abbrev c2SgPush1Blk : List (Nat × MiniOp × Nat) :=
  [(0x0718, .fifoPush ⟨1, by decide⟩ .x8, 2),
   (0x071a, .fifoPush ⟨1, by decide⟩ .x9, 2),
   (0x071c, .fifoPush ⟨1, by decide⟩ .x5, 2),
   (0x071e, .fifoPush ⟨1, by decide⟩ .x6, 2)]

private abbrev c2SgPopBlk : List (Nat × MiniOp × Nat) :=
  [(0x0724, .fifoPop .x11 ⟨2, by decide⟩, 2),
   (0x0726, .fifoPop .x12 ⟨2, by decide⟩, 2)]

private theorem dec_c2SgDec : decodeSLBlock 2 0x070c 1 = some c2SgDecBlk := by decide +kernel
private theorem chk_c2SgCall : checkJalAt 2 0x070e .x1 (-710) 2 = true := by decide +kernel
private theorem dec_c2SgPush0 : decodeSLBlock 2 0x0710 4 = some c2SgPush0Blk := by decide +kernel
private theorem dec_c2SgPush1 : decodeSLBlock 2 0x0718 4 = some c2SgPush1Blk := by decide +kernel
private theorem chk_c2SgBeqz : checkBranchAt 2 0x0720 0 .x7 .x0 10 4 = true := by decide +kernel
private theorem dec_c2SgPop : decodeSLBlock 2 0x0724 2 = some c2SgPopBlk := by decide +kernel
private theorem chk_c2SgBack : checkJalAt 2 0x0728 .x0 (-28) 2 = true := by decide +kernel

private theorem divsteps_n_exec_of_eq (st0 : BioCoreState) (im0 : Imem) (is10 : Bool)
    (m0 f0 g0 m' u v q r : BitVec 32)
    (hm0 : st0.regs.X10 = m0) (hf0 : st0.regs.X11 = f0) (hg0 : st0.regs.X12 = g0)
    (hDv : divstepsN_bv32 (if is10 then 2 else 3) m0 f0 g0 = (m', u, v, q, r))
    (hload : coreImemLoaded ⟨2, by decide⟩ im0) (hnt : st0.trapped = false)
    (hnp : st0.pendingWb = none) (hpc : st0.pc = 0x448#32)
    (ht2 : (st0.regs.X7 == 0#32) = is10)
    (hSp8 : isCoreStackAddr ⟨2, by decide⟩ (st0.regs.X2 + 8#32)) :
    CoreIoExec (activeCoreId ⟨2, by decide⟩) (divstepsNTr is10)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = im0.writeWord ((st0.regs.X2 + 8#32).extractLsb' 2 10) st0.regs.X1 ∧
        coreImemLoaded ⟨2, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X10 = m' ∧ s.regs.X8 = u ∧ s.regs.X9 = v ∧ s.regs.X5 = q ∧ s.regs.X6 = r) := by
  subst hm0
  subst hf0
  subst hg0
  have h := divsteps_n_exec st0 im0 is10 hload hnt hnp hpc ht2 hSp8
  let P : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 → Prop := fun d =>
    let (m', u, v, q, r) := d
    CoreIoExec (activeCoreId ⟨2, by decide⟩) (divstepsNTr is10)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = im0.writeWord ((st0.regs.X2 + 8#32).extractLsb' 2 10) st0.regs.X1 ∧
        coreImemLoaded ⟨2, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X10 = m' ∧ s.regs.X8 = u ∧ s.regs.X9 = v ∧ s.regs.X5 = q ∧ s.regs.X6 = r)
  exact Eq.mp (congrArg P hDv) h

/-- Single-round prefix (`0x070c..0x0720`) shared by both final (`is10 = true`) and continuing
(`is10 = false`) rounds of Core 2's `.Lc2_sg_loop`. -/
private theorem c2_sg_round_body_exec (st : BioCoreState) (im : Imem) (is10 : Bool)
    (t2Next m' u v q r : BitVec 32)
    (ht2Next : st.regs.X7 + (-1 : Int64).toBitVec.setWidth 32 = t2Next)
    (ht2Is10 : (t2Next == 0#32) = is10)
    (hDv : divstepsN_bv32 (if is10 then 2 else 3) st.regs.X10 st.regs.X11 st.regs.X12 =
      (m', u, v, q, r))
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x070c#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 2)
      ([(0x070c#32, .pure), (0x070e#32, .pure)] ++ divstepsNTr is10 ++
       [(0x0710#32, .fifoPush ⟨0, by decide⟩ u), (0x0712#32, .fifoPush ⟨0, by decide⟩ v),
        (0x0714#32, .fifoPush ⟨0, by decide⟩ q), (0x0716#32, .fifoPush ⟨0, by decide⟩ r),
        (0x0718#32, .fifoPush ⟨1, by decide⟩ u), (0x071a#32, .fifoPush ⟨1, by decide⟩ v),
        (0x071c#32, .fifoPush ⟨1, by decide⟩ q), (0x071e#32, .fifoPush ⟨1, by decide⟩ r),
        (0x0720#32, .pure)])
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if is10 then 0x072a#32 else 0x0724#32) ∧
        s.regs.X2 = 0x0f90#32 ∧ s.regs.X7 = t2Next ∧ s.regs.X10 = m') := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, m0, f0, g0, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at ht2Next hDv hnt hnp hpc hx2
  subst tr; subst pwb; subst pc0; subst r2
  let st0 : BioCoreState :=
    ⟨0x070c#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, m0, f0, g0, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hTr :
      [(0x070c#32, .pure), (0x070e#32, .pure)] ++ divstepsNTr is10 ++
        [(0x0710#32, .fifoPush ⟨0, by decide⟩ u), (0x0712#32, .fifoPush ⟨0, by decide⟩ v),
         (0x0714#32, .fifoPush ⟨0, by decide⟩ q), (0x0716#32, .fifoPush ⟨0, by decide⟩ r),
         (0x0718#32, .fifoPush ⟨1, by decide⟩ u), (0x071a#32, .fifoPush ⟨1, by decide⟩ v),
         (0x071c#32, .fifoPush ⟨1, by decide⟩ q), (0x071e#32, .fifoPush ⟨1, by decide⟩ r),
         (0x0720#32, .pure)] =
      [(0x070c#32, .pure)] ++
      ([(0x070e#32, .pure)] ++
       (divstepsNTr is10 ++
        ([(0x0710#32, .fifoPush ⟨0, by decide⟩ u), (0x0712#32, .fifoPush ⟨0, by decide⟩ v),
          (0x0714#32, .fifoPush ⟨0, by decide⟩ q), (0x0716#32, .fifoPush ⟨0, by decide⟩ r)] ++
         ([(0x0718#32, .fifoPush ⟨1, by decide⟩ u), (0x071a#32, .fifoPush ⟨1, by decide⟩ v),
           (0x071c#32, .fifoPush ⟨1, by decide⟩ q), (0x071e#32, .fifoPush ⟨1, by decide⟩ r)] ++
          [(0x0720#32, .pure)])))) := by
    simp only [List.cons_append, List.nil_append]
  rw [hTr]
  have hDec := coreIoExec_of_slBlock 2 0x070c 1 c2SgDecBlk st0 im [] dec_c2SgDec
    hload rfl rfl rfl (by
      dsimp [st0, c2SgDecBlk, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial⟩)
  dsimp only [st0, c2SgDecBlk, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hDec
  rw [ht2Next, show (0x070c#32 : BitVec 32) + 2#32 = 0x070e#32 by decide] at hDec
  refine hDec.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
  subst m1; subst hs1
  let st1 : BioCoreState :=
    ⟨0x070e#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, t2Next, r8, r9, m0, f0, g0, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hJal := coreIoExec_jal 2 0x070e .x1 (-710) 2 0x0710#32 0x0448#32 st1 im
    chk_c2SgCall (by decide) (by decide) hld1 rfl rfl rfl
  dsimp only [st1, X25519_1Bio.setSReg, BioRegs.set] at hJal
  refine hJal.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2; subst hs2
  let st2 : BioCoreState :=
    ⟨0x0448#32, ⟨0x0710#32, 0x0f90#32, r3, r4, r5, r6, t2Next, r8, r9, m0, f0, g0, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hDiv := divsteps_n_exec_of_eq st2 im is10 m0 f0 g0 m' u v q r
    rfl rfl rfl hDv hld2 rfl rfl rfl ht2Is10
    ⟨by dsimp [st2]; decide, by dsimp [st2]; decide, by dsimp [st2]⟩
  refine hDiv.bind fun s3 m3
      ⟨_, hld3, hnt3, hnp3, hpc3, _, hx2_3, ht2_3, hx10_3, hx8_3, hx9_3, hx5_3, hx6_3⟩ => ?_
  rcases s3 with ⟨pc3, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    a26, a27, tr3, pwb3⟩
  dsimp only [st2] at hnt3 hnp3 hpc3 hx2_3 ht2_3 hx10_3 hx8_3 hx9_3 hx5_3 hx6_3
  have hpc3' : pc3 = 0x0710#32 := by rw [hpc3]; decide
  subst tr3; subst pwb3; subst hpc3'; subst a2; subst a7; subst a10
  subst a8; subst a9; subst a5; subst a6
  let st3 : BioCoreState :=
    ⟨0x0710#32, ⟨a1, 0x0f90#32, a3, a4, q, r, t2Next, u, v, m', a11, a12, a13, a14, a15⟩,
     a26, a27, false, none⟩
  have hPush0 := coreIoExec_of_slBlock 2 0x0710 4 c2SgPush0Blk st3 m3 [] dec_c2SgPush0
    hld3 rfl rfl rfl
    (by dsimp [st3, c2SgPush0Blk, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
      trivial, trivial⟩)
  dsimp only [st3, c2SgPush0Blk, evalSLBlock, execMini, X25519_1Bio.getSReg, BioRegs.get] at hPush0
  simp only [show (0x0710#32 : BitVec 32) + 2#32 = 0x0712#32 by decide,
    show (0x0712#32 : BitVec 32) + 2#32 = 0x0714#32 by decide,
    show (0x0714#32 : BitVec 32) + 2#32 = 0x0716#32 by decide,
    show (0x0716#32 : BitVec 32) + 2#32 = 0x0718#32 by decide] at hPush0
  refine hPush0.bind fun s4 m4 ⟨hs4, hm4, hld4, _, _⟩ => ?_
  subst m4; subst hs4
  let st4 : BioCoreState :=
    ⟨0x0718#32, ⟨a1, 0x0f90#32, a3, a4, q, r, t2Next, u, v, m', a11, a12, a13, a14, a15⟩,
     a26, a27, false, none⟩
  have hPush1 := coreIoExec_of_slBlock 2 0x0718 4 c2SgPush1Blk st4 m3 [] dec_c2SgPush1
    hld4 rfl rfl rfl
    (by dsimp [st4, c2SgPush1Blk, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
      trivial, trivial⟩)
  dsimp only [st4, c2SgPush1Blk, evalSLBlock, execMini, X25519_1Bio.getSReg, BioRegs.get] at hPush1
  simp only [show (0x0718#32 : BitVec 32) + 2#32 = 0x071a#32 by decide,
    show (0x071a#32 : BitVec 32) + 2#32 = 0x071c#32 by decide,
    show (0x071c#32 : BitVec 32) + 2#32 = 0x071e#32 by decide,
    show (0x071e#32 : BitVec 32) + 2#32 = 0x0720#32 by decide] at hPush1
  refine hPush1.bind fun s5 m5 ⟨hs5, hm5, hld5, _, _⟩ => ?_
  subst m5; subst hs5
  let st5 : BioCoreState :=
    ⟨0x0720#32, ⟨a1, 0x0f90#32, a3, a4, q, r, t2Next, u, v, m', a11, a12, a13, a14, a15⟩,
     a26, a27, false, none⟩
  have hBr := coreIoExec_branch 2 0x0720 0 .x7 .x0 10 4 0x072a#32 0x0724#32 st5 m3
    chk_c2SgBeqz (by decide) (by decide) hld5 rfl rfl rfl
  refine hBr.conseq (fun _ _ h => h) fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hTak : branchTaken 0 (X25519_1Bio.getSReg st5 .x7) (X25519_1Bio.getSReg st5 .x0) = is10 :=
    ht2Is10
  exact ⟨hld6, hnt6, hnp6, by rw [hs6, hTak], by rw [hs6], by rw [hs6], by rw [hs6]⟩

/-! ## 4. Core 2 SafeGCD Loop & Full End-to-End Execution Proofs -/

public section

/-- Core 2 SafeGCD loop (`0x070c -> 0x072a`): executes `nexts.length + 1` rounds of
`divsteps_n` (with `t2` counting down from `nexts.length + 1` to `0`) and terminates at `.Lc2_done`
(`0x072a`). -/
theorem c2_sg_loop_exec (nexts : List (BitVec 32 × BitVec 32))
    (st : BioCoreState) (im : Imem) (hLen : nexts.length < 20)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x070c#32) (hx2 : st.regs.X2 = 0x0f90#32)
    (ht2 : st.regs.X7 = BitVec.ofNat 32 (nexts.length + 1)) :
    CoreIoExec (activeCoreId 2)
      (c2SgLoopRun st.regs.X10 st.regs.X11 st.regs.X12 nexts).1
      (fun s m => s = st ∧ m = im)
      (fun s m => CoreEndState 2 s m ∧ s.pc = 0x072a#32) := by
  induction nexts generalizing st im with
  | nil =>
    dsimp only [c2SgLoopRun]
    rcases hDv : divstepsN_bv32 2 st.regs.X10 st.regs.X11 st.regs.X12 with ⟨m', u, v, q, r⟩
    dsimp only [c2SgRoundTrace]
    rw [List.append_nil]
    have hBody := c2_sg_round_body_exec st im true 0#32 m' u v q r
      (by rw [ht2]; decide) rfl hDv hload hnt hnp hpc hx2
    refine hBody.conseq (fun _ _ h => h) fun s m ⟨hld, hnt', hnp', hpc', _, _, _⟩ =>
      ⟨c2_park_end s m hld hnt' hnp' hpc', hpc'⟩
  | cons pair rest ih =>
    rcases pair with ⟨f0', g0'⟩
    dsimp only [c2SgLoopRun]
    rcases hDv : divstepsN_bv32 3 st.regs.X10 st.regs.X11 st.regs.X12 with ⟨m', u, v, q, r⟩
    dsimp only [c2SgRoundTrace]
    rw [List.append_assoc]
    have hT2Next : st.regs.X7 + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (rest.length + 1) := by
      rw [ht2, List.length_cons]
      apply BitVec.eq_of_toNat_eq
      have hL : rest.length < 19 := by simp at hLen; omega
      have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
      rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hNe0 : (BitVec.ofNat 32 (rest.length + 1) == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      have hL : rest.length < 19 := by simp at hLen; omega
      simp at this
      omega
    have hBody := c2_sg_round_body_exec st im false (BitVec.ofNat 32 (rest.length + 1)) m' u v q r
      hT2Next hNe0 hDv hload hnt hnp hpc hx2
    refine hBody.bind fun s1 m1 ⟨hld1, hnt1, hnp1, hpc1, hx2_1, ht2_1, hx10_1⟩ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
    have hTailTr :
        [(0x0724#32, .fifoPop ⟨2, by decide⟩ f0'), (0x0726#32, .fifoPop ⟨2, by decide⟩ g0'),
         (0x0728#32, .pure)] ++ (c2SgLoopRun m' f0' g0' rest).1 =
        [(0x0724#32, .fifoPop ⟨2, by decide⟩ f0'), (0x0726#32, .fifoPop ⟨2, by decide⟩ g0')] ++
        ([(0x0728#32, .pure)] ++ (c2SgLoopRun m' f0' g0' rest).1) := by
      simp
    rw [hTailTr]
    have hPop := coreIoExec_of_slBlock 2 0x0724 2 c2SgPopBlk s1 m1 [f0', g0']
      dec_c2SgPop hld1 hnt1 hnp1 hpc1
      (by dsimp [c2SgPopBlk, SLBlockPre, MiniPre, execMini]; exact ⟨by simp, by simp, trivial⟩)
    dsimp only [c2SgPopBlk, evalSLBlock, execMini, X25519_1Bio.setSReg, BioRegs.set] at hPop
    simp only [hpc1, show (0x0724#32 : BitVec 32) + 2#32 = 0x0726#32 by decide,
      show (0x0726#32 : BitVec 32) + 2#32 = 0x0728#32 by decide] at hPop
    refine hPop.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hBack := coreIoExec_jal 2 0x0728 .x0 (-28) 2 0x072a#32 0x070c#32 s2 m1
      chk_c2SgBack (by decide) (by decide) hld2 hnt2 hnp2 (by rw [hs2])
    refine hBack.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
    subst m3
    have hs3V : s3.pc = 0x070c#32 ∧ s3.regs.X2 = 0x0f90#32 ∧
        s3.regs.X7 = BitVec.ofNat 32 (rest.length + 1) ∧
        s3.regs.X10 = m' ∧ s3.regs.X11 = f0' ∧ s3.regs.X12 = g0' := by
      rw [hs3, hs2]
      dsimp only [X25519_1Bio.setSReg, BioRegs.set]
      exact ⟨rfl, hx2_1, ht2_1, hx10_1, rfl, rfl⟩
    have hNext := ih s3 m1 (by simp at hLen; omega) hld3 hnt3 hnp3
      hs3V.1 hs3V.2.1 hs3V.2.2.1
    rw [hs3V.2.2.2.1, hs3V.2.2.2.2.1, hs3V.2.2.2.2.2] at hNext
    exact hNext

/-- **Full Core 2 Execution (`c2_full_exec`, `0x0000` -> `0x072a`):**
Runs `ed25519_3core_c2` from reset (`pc = 0`) through Phase 1–3 comb (22 rounds), Phase 4 Z-fold
& `const_inv2_590` push, and all 20 rounds of SWAR SafeGCD `divsteps_n`, reaching `CoreEndState 2`
at `.Lc2_done` (`0x072a`). -/
theorem c2_full_exec (st : BioCoreState) (im : Imem)
    (cmdLo21 : BitVec 32) (xInit yInit : List (BitVec 32))
    (iters : List C2IterInputs) (sgNexts : List (BitVec 32 × BitVec 32))
    (hcmd21 : isC2TblCmd cmdLo21) (hxLen : xInit.length = 8) (hyLen : yInit.length = 8)
    (hItLen : iters.length = 21) (hAllV : ∀ inp ∈ iters, inp.Valid)
    (hSgLen : sgNexts.length = 19)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    CoreIoExec (activeCoreId 2) (c2FullTrace cmdLo21 xInit yInit iters sgNexts)
      (fun s m => s = st ∧ m = im)
      (fun s m => CoreEndState 2 s m ∧ s.pc = 0x072a#32) := by
  dsimp only [c2FullTrace]
  have hComb := c2_comb_to_phase4_exec st im cmdLo21 xInit yInit iters hcmd21 hxLen hyLen hItLen
    hAllV hload hnt hnp hpc
  refine hComb.bind fun s1 m1 ⟨_, _, hld1, hnt1, hnp1, hpc1, hx2_1, ha0, ha1, ha2, ht2⟩ => ?_
  have hSg := c2_sg_loop_exec sgNexts s1 m1 (by omega) hld1 hnt1 hnp1 hpc1 hx2_1
    (by rw [ht2, hSgLen])
  rw [ha0, ha1, ha2] at hSg
  exact hSg

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
