/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core0CombDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFreeze
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedSafeGcdA
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 0 Full End-to-End Driver & RTL-Cycle CT (`Ed25519_3Bio.Core0Driver`)

Connects `Core0CombDriver.c0_comb_to_phase4_exec` (`0x0000 -> 0x06ac`), the 20-round ping-pong
SafeGCD `(d, e)` loop `.Lc0_sg_loop` (`0x06ac..0x06da` calling `sg_update_de_exec`), and Phase 5
(`fe_freeze`, `c0_cneg`, `c0_phase5_mid`, `fe_freeze`, `c0_phase5_pop_y`, `fe_freeze`,
`c0_pack_out_halt`) into a single `CoreIoExec` proof from reset (`pc = 0`) to clean halt
(`CoreEndState 0` at `0x0736`).

Also proves Core 0's complete RTL-cycle-balanced CT properties:
- `traceCommKind_c0FullTrace`: 100% secret-independent communication-channel sequence,
- `c0FullTrace_filtered_pcs_indep`: 100% secret-independent PC trace outside `isAddSubCtPc 0`,
- `c0FullTrace_cycles_indep`: exact PicoRV32 RTL cycle equality (`ed3PicoCycles 0`) across all
  secret inputs via `ed3PicoCycles_c0AddSubCt_splice` (`467 == 467`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord)

@[expose] public section

/-! ## 1. Core 0 SafeGCD Loop, Phase 5, & Full End-to-End Trace Model -/

/-- One round of Core 0 `.Lc0_sg_loop` (`0x06ac..0x06da`). When `isLast = true` (round 20),
exits at `0x06c8: beqz a5, 0x06dc` after updating `d`; otherwise updates `e` and loops to
`0x06ac`. -/
noncomputable def c0SgRoundTrace (u v q r : BitVec 32) (isLast : Bool) :
    List (BitVec 32 × BioIoOp) :=
  [(0x06ac#32, .fifoPop ⟨0, by decide⟩ u), (0x06ae#32, .fifoPop ⟨0, by decide⟩ v),
   (0x06b0#32, .fifoPop ⟨0, by decide⟩ q), (0x06b2#32, .fifoPop ⟨0, by decide⟩ r)] ++
  pureOffsTrace 0 [0x06b4, 0x06b6, 0x06b8, 0x06bc, 0x06c0] ++
  sgUpdateDeTr ++
  pureOffsTrace 0 [0x06c2, 0x06c4, 0x06c6, 0x06c8] ++
  if isLast then []
  else pureOffsTrace 0 [0x06ca, 0x06cc, 0x06ce, 0x06d0, 0x06d4, 0x06d8] ++ sgUpdateDeTr ++
    [(0x06da#32, .pure)]

/-- Run Core 0's `.Lc0_sg_loop` over non-empty matrix list `mats` (length 20), returning
`(trace, finalD)`. -/
noncomputable def c0SgLoopRun (d e : List (BitVec 32)) :
    List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) →
    List (BitVec 32 × BioIoOp) × List (BitVec 32)
  | [] => ([], d)
  | [(u, v, q, r)] =>
    (c0SgRoundTrace u v q r true, sgUpdateDeBv u v d e)
  | (u, v, q, r) :: rest =>
    let d' := sgUpdateDeBv u v d e
    let e' := sgUpdateDeBv q r d e
    let res := c0SgLoopRun d' e' rest
    (c0SgRoundTrace u v q r false ++ res.1, res.2)

/-- Core 0 Phase 5 output words given final `X`, final `d20`, `fSign`, and `yIn` from Core 1. -/
noncomputable def c0Phase5OutWords (xFin d20 : List (BitVec 32)) (fSign : BitVec 32)
    (yIn : List (BitVec 32)) : List (BitVec 32) :=
  let zInv := c0CnegWords fSign (feFreeze8 d20)
  let xFrz := feFreeze8 (feMulWords xFin zInv)
  let yFrz := feFreeze8 yIn
  c0PackWords xFrz yFrz

/-- Exact IO trace for Core 0 Phase 5 (`0x06dc..0x0736`). -/
noncomputable def c0Phase5Trace (xFin d20 : List (BitVec 32)) (fSign : BitVec 32)
    (yIn : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let zInv := c0CnegWords fSign (feFreeze8 d20)
  let outWs := c0Phase5OutWords xFin d20 fSign yIn
  pureOffsTrace 0 [0x06dc, 0x06de, 0x06e0] ++ feFreezeTr ++
  c0CnegTrace fSign ++
  c0Phase5MidTrace zInv ++
  [(0x071a#32, .pure)] ++ feFreezeTr ++
  c0Phase5PopYTrace yIn ++
  [(0x0720#32, .pure)] ++ feFreezeTr ++
  c0PackOutHaltTrace outWs

/-- Full Core 0 trace from reset (`pc = 0`) to halt (`0x0736`). -/
noncomputable def c0FullTrace (rs : List (BitVec 32)) (cmdHi21 cmdLo21 : BitVec 32)
    (ypx21 x2Init y2Init m1Lo21 fLo21 : List (BitVec 32)) (iters : List C0IterInputs)
    (inv2 : List (BitVec 32)) (sgMats : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32))
    (fSign : BitVec 32) (yIn : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let comb := c0CombToPhase4 rs cmdHi21 cmdLo21 ypx21 x2Init y2Init m1Lo21 fLo21 iters inv2
  let sg := c0SgLoopRun (List.replicate 8 0#32) inv2 sgMats
  comb.1 ++ sg.1 ++ c0Phase5Trace comb.2 sg.2 fSign yIn

/-! ## 2. Compressed IO, Communication Trace, Filtered PCs, and RTL-Cycle Independence -/

theorem ioOfTrace_feSubBaFifo (pf qf : FifoId) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    ioOfTrace (feSubBaFifoTr pf qf loc rem) =
      match loc, rem with
      | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
        [.fifoPush pf a7, .fifoPop qf b7, .fifoPush pf a0, .fifoPop qf b0,
         .fifoPush pf a1, .fifoPop qf b1, .fifoPush pf a2, .fifoPop qf b2,
         .fifoPush pf a3, .fifoPop qf b3, .fifoPush pf a4, .fifoPop qf b4,
         .fifoPush pf a5, .fifoPop qf b5, .fifoPush pf a6, .fifoPop qf b6]
      | _, _ => [] := by
  match loc, hl, rem, hr with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp [feSubBaFifoTr, subBaFifoStepTr, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_cons,
      isCommOp]

theorem ioOfTrace_feAddFifo (pf qf : FifoId) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    ioOfTrace (feAddFifoTr pf qf loc rem) =
      match loc, rem with
      | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
        [.fifoPush pf a7, .fifoPop qf b7, .fifoPush pf a0, .fifoPop qf b0,
         .fifoPush pf a1, .fifoPop qf b1, .fifoPush pf a2, .fifoPop qf b2,
         .fifoPush pf a3, .fifoPop qf b3, .fifoPush pf a4, .fifoPop qf b4,
         .fifoPush pf a5, .fifoPop qf b5, .fifoPush pf a6, .fifoPop qf b6]
      | _, _ => [] := by
  match loc, hl, rem, hr with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp [feAddFifoTr, addFifoStepATr, addFifoStepBTr, ioOfTrace_append, ioOfTrace_pureOffs,
      ioOfTrace_cons, isCommOp]

theorem ioOfTrace_feSubSFifo (sVals : List (BitVec 32)) (hs : sVals.length = 8) :
    ioOfTrace (feSubSFifoTr sVals) = (rot7f sVals).map (.fifoPop ⟨2, by decide⟩) := by
  match sVals, hs with
  | [s0, s1, s2, s3, s4, s5, s6, s7], _ =>
    simp [feSubSFifoTr, subSFifoStepTr, rot7f, ioOfTrace_append, ioOfTrace_pureOffs,
      ioOfTrace_cons, isCommOp]

theorem ioOfTrace_c0AddSubCt (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    ioOfTrace (c0AddSubCtTr neg loc rem) =
      ioOfTrace (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ loc rem) := by
  cases neg with
  | true =>
    simp [c0AddSubCtTr, ioOfTrace_cons, isCommOp]
  | false =>
    simp only [c0AddSubCtTr, Bool.false_eq_true, ↓reduceIte, ioOfTrace_append, ioOfTrace_cons,
      ioOfTrace_nil, isCommOp, List.nil_append]
    rw [ioOfTrace_feSubBaFifo _ _ loc rem hl hr, ioOfTrace_feAddFifo _ _ loc rem hl hr]

theorem ioOfTrace_feFreeze : ioOfTrace feFreezeTr = [] := by
  simp only [feFreezeTr, frzAddTr, ioOfTrace_append, ioOfTrace_pureOffs, List.nil_append]

theorem ioOfTrace_sgUpdateDe : ioOfTrace sgUpdateDeTr = [] := by
  simp only [sgUpdateDeTr, ioOfTrace_pureOffs]

theorem traceCommKind_feAddFifo (pf qf : FifoId) (a₁ b₁ a₂ b₂ : List (BitVec 32))
    (ha1 : a₁.length = 8) (hb1 : b₁.length = 8) (ha2 : a₂.length = 8) (hb2 : b₂.length = 8) :
    traceCommKind (feAddFifoTr pf qf a₁ b₁) = traceCommKind (feAddFifoTr pf qf a₂ b₂) := by
  match a₁, ha1, b₁, hb1, a₂, ha2, b₂, hb2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [feAddFifoTr, addFifoStepATr, addFifoStepBTr, traceCommKind_append,
      traceCommKind_pureOffs, List.append_nil]
    rfl

theorem traceCommKind_feSubBaFifo_eq_add (pf qf : FifoId) (a₁ b₁ a₂ b₂ : List (BitVec 32))
    (ha1 : a₁.length = 8) (hb1 : b₁.length = 8) (ha2 : a₂.length = 8) (hb2 : b₂.length = 8) :
    traceCommKind (feSubBaFifoTr pf qf a₁ b₁) = traceCommKind (feAddFifoTr pf qf a₂ b₂) := by
  match a₁, ha1, b₁, hb1, a₂, ha2, b₂, hb2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [feSubBaFifoTr, subBaFifoStepTr, feAddFifoTr, addFifoStepATr, addFifoStepBTr,
      traceCommKind_append, traceCommKind_pureOffs, List.append_nil]
    rfl

theorem traceCommKind_c0AddSubCt (n₁ n₂ : Bool) (a₁ b₁ a₂ b₂ : List (BitVec 32))
    (ha1 : a₁.length = 8) (hb1 : b₁.length = 8) (ha2 : a₂.length = 8) (hb2 : b₂.length = 8) :
    traceCommKind (c0AddSubCtTr n₁ a₁ b₁) = traceCommKind (c0AddSubCtTr n₂ a₂ b₂) := by
  have h1 : ∀ n a b, a.length = 8 → b.length = 8 →
      traceCommKind (c0AddSubCtTr n a b) =
        traceCommKind (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ a₂ b₂) := fun n a b ha hb => by
    cases n with
    | true =>
      simpa [c0AddSubCtTr, traceCommKind_append, traceCommKind, bioIoCommKind] using
        traceCommKind_feAddFifo ⟨1, by decide⟩ ⟨0, by decide⟩ a b a₂ b₂ ha hb ha2 hb2
    | false =>
      simpa [c0AddSubCtTr, traceCommKind_append, traceCommKind, bioIoCommKind] using
        traceCommKind_feSubBaFifo_eq_add ⟨1, by decide⟩ ⟨0, by decide⟩ a b a₂ b₂ ha hb ha2 hb2
  exact (h1 n₁ a₁ b₁ ha1 hb1).trans (h1 n₂ a₂ b₂ ha2 hb2).symm

theorem traceCommKind_feSubSFifo (s₁ s₂ : List (BitVec 32))
    (h1 : s₁.length = 8) (h2 : s₂.length = 8) :
    traceCommKind (feSubSFifoTr s₁) = traceCommKind (feSubSFifoTr s₂) := by
  match s₁, h1, s₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [feSubSFifoTr, traceCommKind_append]
    rfl

theorem traceCommKind_c0MaddCore (c₁ c₂ : BitVec 32) (x₁ y₁ m₁ x₂ y₂ m₂ : List (BitVec 32))
    (hc1 : isC2TblCmd c₁) (hc2 : isC2TblCmd c₂)
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hm1 : m₁.length = 8)
    (hx2 : x₂.length = 8) (hy2 : y₂.length = 8) (hm2 : m₂.length = 8) :
    traceCommKind (c0MaddCoreTr c₁ x₁ y₁ m₁) = traceCommKind (c0MaddCoreTr c₂ x₂ y₂ m₂) := by
  have hm01 : (feMulWords (c0AddSubCtOut c₁.msb x₁ y₁) (c0TblWords c₁)).length = 8 :=
    (feMulWords_spec _ _ (c0AddSubCtOut_length c₁.msb x₁ y₁ hx1 hy1) (c0TblWords_length c₁ hc1)).1
  have hm02 : (feMulWords (c0AddSubCtOut c₂.msb x₂ y₂) (c0TblWords c₂)).length = 8 :=
    (feMulWords_spec _ _ (c0AddSubCtOut_length c₂.msb x₂ y₂ hx2 hy2) (c0TblWords_length c₂ hc2)).1
  simp only [c0MaddCoreTr, traceCommKind_append]
  rw [traceCommKind_c0AddSubCt c₁.msb c₂.msb x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2,
    traceCommKind_c0AddSubCt c₁.msb c₂.msb _ m₁ _ m₂ hm01 hm1 hm02 hm2]

theorem c0MaddCoreTr_pcs_split (cmd : BitVec 32) (x y m1 : List (BitVec 32))
    (hcmd : isC2TblCmd cmd) (hx : x.length = 8) (hy : y.length = 8) (hm1 : m1.length = 8) :
    (c0MaddCoreTr cmd x y m1).map Prod.fst =
      [0x05d2#32, 0x05d4#32, 0x05d6#32, 0x05d8#32, 0x05da#32] ++
      c0AddSubCtPcs cmd.msb ++
      ([0x05dc#32, 0x05de#32, 0x05e2#32, 0x05e6#32, 0x05e8#32] ++
       (feMulMemTrace 0).map Prod.fst ++
       [0x05ea#32, 0x05ec#32, 0x05ee#32, 0x05f0#32]) ++
      c0AddSubCtPcs cmd.msb := by
  have hm0L : (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd)).length = 8 :=
    (feMulWords_spec _ _ (c0AddSubCtOut_length cmd.msb x y hx hy) (c0TblWords_length cmd hcmd)).1
  simp only [c0MaddCoreTr, List.map_append, c0AddSubCtTr_pcs cmd.msb x y hx hy,
    c0AddSubCtTr_pcs cmd.msb _ m1 hm0L hm1, List.append_assoc]
  rfl

private theorem c0_05da_is_jal : (classifyRv32imcAt (imgOfCore 0) 0x05da#32).2 = .jal := by
  decide +kernel
private theorem c0_05f0_is_jal : (classifyRv32imcAt (imgOfCore 0) 0x05f0#32).2 = .jal := by
  decide +kernel

theorem c0MaddCoreTr_filtered_indep (c₁ c₂ : BitVec 32) (x₁ y₁ m₁ x₂ y₂ m₂ : List (BitVec 32))
    (hc1 : isC2TblCmd c₁) (hc2 : isC2TblCmd c₂)
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hm1 : m₁.length = 8)
    (hx2 : x₂.length = 8) (hy2 : y₂.length = 8) (hm2 : m₂.length = 8) :
    ((c0MaddCoreTr c₁ x₁ y₁ m₁).map Prod.fst).filter (!isAddSubCtPc 0 ·) =
    ((c0MaddCoreTr c₂ x₂ y₂ m₂).map Prod.fst).filter (!isAddSubCtPc 0 ·) := by
  rw [c0MaddCoreTr_pcs_split c₁ x₁ y₁ m₁ hc1 hx1 hy1 hm1,
    c0MaddCoreTr_pcs_split c₂ x₂ y₂ m₂ hc2 hx2 hy2 hm2]
  simp only [List.filter_append, c0AddSubCt_filtered_pcs]

theorem ed3PicoCycles_c0MaddCore_splice (a b : List (BitVec 32))
    (cmd : BitVec 32) (x y m1 : List (BitVec 32))
    (hcmd : isC2TblCmd cmd) (hx : x.length = 8) (hy : y.length = 8) (hm1 : m1.length = 8)
    (pcLast : BitVec 32) (hLast : a.getLast? = some pcLast)
    (hJmp : (classifyRv32imcAt (imgOfCore 0) pcLast).2 = .jal ∨
            (classifyRv32imcAt (imgOfCore 0) pcLast).2 = .jalr) :
    ed3PicoCycles 0 (a ++ (c0MaddCoreTr cmd x y m1).map Prod.fst ++ b) =
      ed3PicoCycles 0 a +
      (ed3PicoCycles 0 [0x05d2#32, 0x05d4#32, 0x05d6#32, 0x05d8#32, 0x05da#32] + 467 +
       ed3PicoCycles 0
         ([0x05dc#32, 0x05de#32, 0x05e2#32, 0x05e6#32, 0x05e8#32] ++
          (feMulMemTrace 0).map Prod.fst ++
          [0x05ea#32, 0x05ec#32, 0x05ee#32, 0x05f0#32]) + 467) +
      ed3PicoCycles 0 b := by
  rw [c0MaddCoreTr_pcs_split cmd x y m1 hcmd hx hy hm1]
  let p1 : List (BitVec 32) := [0x05d2#32, 0x05d4#32, 0x05d6#32, 0x05d8#32, 0x05da#32]
  let p2 : List (BitVec 32) :=
    [0x05dc#32, 0x05de#32, 0x05e2#32, 0x05e6#32, 0x05e8#32] ++
    (feMulMemTrace 0).map Prod.fst ++
    [0x05ea#32, 0x05ec#32, 0x05ee#32, 0x05f0#32]
  have hp1Last : p1.getLast? = some 0x05da#32 := rfl
  have hp2Last : p2.getLast? = some 0x05f0#32 := by
    dsimp only [p2]
    rw [List.getLast?_append]
    rfl
  rw [List.append_assoc, ed3PicoCycles_append_of_last_jump 0 a _ pcLast hLast hJmp]
  have hS1 : ed3PicoCycles 0 (p1 ++ c0AddSubCtPcs cmd.msb ++ (p2 ++ c0AddSubCtPcs cmd.msb ++ b)) =
      ed3PicoCycles 0 p1 + 467 + ed3PicoCycles 0 (p2 ++ c0AddSubCtPcs cmd.msb ++ b) :=
    ed3PicoCycles_c0AddSubCt_splice p1 _ cmd.msb 0x05da#32 hp1Last (.inl c0_05da_is_jal)
  have hS2 : ed3PicoCycles 0 (p2 ++ c0AddSubCtPcs cmd.msb ++ b) =
      ed3PicoCycles 0 p2 + 467 + ed3PicoCycles 0 b :=
    ed3PicoCycles_c0AddSubCt_splice p2 b cmd.msb 0x05f0#32 hp2Last (.inl c0_05f0_is_jal)
  have hReassoc :
      p1 ++ c0AddSubCtPcs cmd.msb ++ p2 ++ c0AddSubCtPcs cmd.msb ++ b =
      p1 ++ c0AddSubCtPcs cmd.msb ++ (p2 ++ c0AddSubCtPcs cmd.msb ++ b) := by
    simp [List.append_assoc]
  rw [hReassoc, hS1, hS2]
  simp only [Nat.add_assoc]
  rfl

end

/-! ## 3. Reflective Decode Certificates for Core 0 `.Lc0_sg_loop` & Phase 5 Glue -/

private noncomputable abbrev c0SgPopBlk : List (Nat × MiniOp × Nat) :=
  [(0x06ac, .fifoPop .x8 ⟨0, by decide⟩, 2),
   (0x06ae, .fifoPop .x9 ⟨0, by decide⟩, 2),
   (0x06b0, .fifoPop .x27 ⟨0, by decide⟩, 2),
   (0x06b2, .fifoPop .x14 ⟨0, by decide⟩, 2)]

private noncomputable abbrev c0SgSetup1Blk : List (Nat × MiniOp × Nat) :=
  [(0x06b4, .sw .x14 .x2 164, 2),
   (0x06b6, .bin .add .x13 .x0 .x26, 2),
   (0x06b8, .imm .xori .x14 .x13 96, 4),
   (0x06bc, .bin .add .x10 .x2 .x14, 4)]

private noncomputable abbrev c0SgDecBlk : List (Nat × MiniOp × Nat) :=
  [(0x06c2, .lw .x15 .x2 168, 2),
   (0x06c4, .imm .addi .x15 .x15 (-1), 2),
   (0x06c6, .sw .x15 .x2 168, 2)]

private noncomputable abbrev c0SgSetup2Blk : List (Nat × MiniOp × Nat) :=
  [(0x06ca, .bin .add .x8 .x0 .x27, 2),
   (0x06cc, .lw .x9 .x2 164, 2),
   (0x06ce, .bin .add .x13 .x0 .x26, 2),
   (0x06d0, .imm .xori .x26 .x13 96, 4),
   (0x06d4, .imm .addi .x10 .x10 32, 4)]

private noncomputable abbrev c0P5PreBlk : List (Nat × MiniOp × Nat) :=
  [(0x06dc, .imm .addi .x2 .x2 64, 2),
   (0x06de, .imm .addi .x10 .x2 32, 2)]

private theorem dec_c0SgPop : decodeSLBlock 0 0x06ac 4 = some c0SgPopBlk := by decide +kernel
private theorem dec_c0SgSetup1 : decodeSLBlock 0 0x06b4 4 = some c0SgSetup1Blk := by decide +kernel
private theorem chk_c0SgCall1 : checkJalAt 0 0x06c0 .x1 (-512) 2 = true := by decide +kernel
private theorem dec_c0SgDec : decodeSLBlock 0 0x06c2 3 = some c0SgDecBlk := by decide +kernel
private theorem chk_c0SgBeqz : checkBranchAt 0 0x06c8 0 .x15 .x0 20 2 = true := by decide +kernel
private theorem dec_c0SgSetup2 : decodeSLBlock 0 0x06ca 5 = some c0SgSetup2Blk := by decide +kernel
private theorem chk_c0SgCall2 : checkJalAt 0 0x06d8 .x1 (-536) 2 = true := by decide +kernel
private theorem chk_c0SgBack : checkJalAt 0 0x06da .x0 (-46) 2 = true := by decide +kernel

private theorem dec_c0P5Pre : decodeSLBlock 0 0x06dc 2 = some c0P5PreBlk := by decide +kernel
private theorem chk_c0P5Frz1 : checkJalAt 0 0x06e0 .x1 (-622) 2 = true := by decide +kernel
private theorem chk_c0P5Frz2 : checkJalAt 0 0x071a .x1 (-680) 2 = true := by decide +kernel
private theorem chk_c0P5Frz3 : checkJalAt 0 0x0720 .x1 (-686) 2 = true := by decide +kernel

private theorem readWords_agree_out0 (m1 m2 : Imem) (base : BitVec 32) (n : Nat) (lo hi : Nat)
    (hAl : base.toNat % 4 = 0) (hFit : base.toNat + 4 * n ≤ 4096)
    (hAg : imemAgreeOutside m1 m2 lo hi)
    (hDisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWords m2 base n = readWords m1 base n := by
  have hAux : ∀ (k : Nat) (b : BitVec 32), b.toNat % 4 = 0 → b.toNat + 4 * k ≤ 4096 →
      (b.toNat / 4 + k ≤ lo ∨ hi ≤ b.toNat / 4) → readWords m2 b k = readWords m1 b k := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k' ih =>
      intro b hb hbf hd
      simp only [readWords]
      have h0 : (b.extractLsb' 2 10).toNat = b.toNat / 4 := by
        simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
      rw [hAg (b.extractLsb' 2 10) (by omega)]
      congr 1
      have hb4 : (b + 4#32).toNat = b.toNat + 4 := by
        rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 by decide]; omega
      exact ih (b + 4#32) (by omega) (by omega) (by omega)
  exact hAux n base hAl hFit hDisj

private theorem readWords_eq_of_pointwise0 (m1 m2 : Imem) (base : BitVec 32) (n : Nat)
    (hAl : base.toNat % 4 = 0) (hFit : base.toNat + 4 * n ≤ 4096)
    (hEq : ∀ w : BitVec 10, base.toNat / 4 ≤ w.toNat → w.toNat < base.toNat / 4 + n →
      m2.readWord w = m1.readWord w) :
    readWords m2 base n = readWords m1 base n := by
  have hAux : ∀ (k : Nat) (b : BitVec 32), b.toNat % 4 = 0 → b.toNat + 4 * k ≤ 4096 →
      (∀ w : BitVec 10, b.toNat / 4 ≤ w.toNat → w.toNat < b.toNat / 4 + k →
        m2.readWord w = m1.readWord w) → readWords m2 b k = readWords m1 b k := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k' ih =>
      intro b hb hbf heq
      simp only [readWords]
      have h0 : (b.extractLsb' 2 10).toNat = b.toNat / 4 := by
        simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
      rw [heq (b.extractLsb' 2 10) (by omega) (by omega)]
      congr 1
      have hb4 : (b + 4#32).toNat = b.toNat + 4 := by
        rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 by decide]; omega
      exact ih (b + 4#32) (by omega) (by omega) fun w hlo hhi =>
        heq w (by omega) (by omega)
  exact hAux n base hAl hFit hEq

/-! ## 4. Core 0 SafeGCD Loop, Phase 5, and Full End-to-End Execution Proofs -/

public section

/-- Single round of Core 0 `.Lc0_sg_loop` (`0x06ac -> 0x06dc` if `cnt = 1`, else `0x06ac`),
parametrized by bank bit `bank96 : Bool` (`true => x26 = 96`, `false => x26 = 0`). -/
theorem c0_sg_round_exec (st : BioCoreState) (im : Imem) (bank96 : Bool)
    (d e : List (BitVec 32)) (u v q r : BitVec 32) (cnt : Nat)
    (hCnt1 : 1 ≤ cnt) (hCnt20 : cnt ≤ 20)
    (_hdLen : d.length = 8) (_heLen : e.length = 8)
    (_hrdX : readWords im 0x0f90#32 8 = readWords im 0x0f90#32 8)
    (hrdD : readWords im (if bank96 then 0x0fb0#32 else 0x0f50#32) 8 = d)
    (hrdE : readWords im (if bank96 then 0x0fd0#32 else 0x0f70#32) 8 = e)
    (hrdCnt : im.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 cnt)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x06ac#32) (hx2 : st.regs.X2 = 0x0f50#32)
    (hx26 : st.gpioMask = if bank96 then 96#32 else 0#32) :
    let isLast := decide (cnt = 1)
    CoreIoExec (activeCoreId 0) (c0SgRoundTrace u v q r isLast)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = readWords im 0x0f90#32 8 ∧
        readWords m (if bank96 then 0x0f50#32 else 0x0fb0#32) 8 = sgUpdateDeBv u v d e ∧
        (¬ isLast →
          readWords m (if bank96 then 0x0f70#32 else 0x0fd0#32) 8 = sgUpdateDeBv q r d e ∧
          m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 (cnt - 1) ∧
          s.gpioMask = (if !bank96 then 96#32 else 0#32)) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if isLast then 0x06dc#32 else 0x06ac#32) ∧ s.regs.X2 = 0x0f50#32) := by
  dsimp only
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2 hx26
  subst tr; subst pwb; subst pc0; subst r2; subst hx26
  let srcOff : BitVec 32 := if bank96 then 96#32 else 0#32
  let dstOff : BitVec 32 := if bank96 then 0#32 else 96#32
  let srcD : BitVec 32 := if bank96 then 0x0fb0#32 else 0x0f50#32
  let srcE : BitVec 32 := if bank96 then 0x0fd0#32 else 0x0f70#32
  let dstD : BitVec 32 := if bank96 then 0x0f50#32 else 0x0fb0#32
  let dstE : BitVec 32 := if bank96 then 0x0f70#32 else 0x0fd0#32
  let st0 : BioCoreState :=
    ⟨0x06ac#32, ⟨r1, 0x0f50#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     srcOff, r27, false, none⟩
  have hTrPre :
      c0SgRoundTrace u v q r (decide (cnt = 1)) =
      [(0x06ac#32, .fifoPop ⟨0, by decide⟩ u), (0x06ae#32, .fifoPop ⟨0, by decide⟩ v),
       (0x06b0#32, .fifoPop ⟨0, by decide⟩ q), (0x06b2#32, .fifoPop ⟨0, by decide⟩ r)] ++
      (pureOffsTrace 0 [0x06b4, 0x06b6, 0x06b8, 0x06bc] ++
       ([(0x06c0#32, .pure)] ++
        (sgUpdateDeTr ++
         (pureOffsTrace 0 [0x06c2, 0x06c4, 0x06c6] ++
          ([(0x06c8#32, .pure)] ++
           if decide (cnt = 1) then []
           else pureOffsTrace 0 [0x06ca, 0x06cc, 0x06ce, 0x06d0, 0x06d4] ++
             ([(0x06d8#32, .pure)] ++ (sgUpdateDeTr ++ [(0x06da#32, .pure)]))))))) := by
    cases h : decide (cnt = 1) <;>
      simp [c0SgRoundTrace, pureOffsTrace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTrPre]
  have hPop := coreIoExec_of_slBlock 0 0x06ac 4 c0SgPopBlk st0 im [u, v, q, r] dec_c0SgPop
    hload rfl rfl rfl (by dsimp [st0, c0SgPopBlk, SLBlockPre, MiniPre, execMini]; simp)
  dsimp only [st0, c0SgPopBlk, evalSLBlock, execMini, X25519_1Bio.setSReg, BioRegs.set] at hPop
  simp only [show (0x06ac#32 : BitVec 32) + 2#32 = 0x06ae#32 by decide,
    show (0x06ae#32 : BitVec 32) + 2#32 = 0x06b0#32 by decide,
    show (0x06b0#32 : BitVec 32) + 2#32 = 0x06b2#32 by decide,
    show (0x06b2#32 : BitVec 32) + 2#32 = 0x06b4#32 by decide,
    List.headD, List.tail] at hPop
  refine hPop.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
  subst m1; subst hs1
  let st1 : BioCoreState :=
    ⟨0x06b4#32, ⟨r1, 0x0f50#32, r3, r4, r5, r6, r7, u, v, r10, r11, r12, r13, r, r15⟩,
     srcOff, q, false, none⟩
  have hSet1 := coreIoExec_of_slBlock 0 0x06b4 4 c0SgSetup1Blk st1 im [] dec_c0SgSetup1
    hld1 rfl rfl rfl (by
      dsimp [st1, c0SgSetup1Blk, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide, by decide⟩, trivial, trivial, trivial, trivial⟩)
  dsimp only [st1, c0SgSetup1Blk, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hSet1
  have hXor1 : srcOff ^^^ (96 : Int64).toBitVec.setWidth 32 = dstOff := by
    cases bank96 <;> decide
  have hDstEq : (0x0f50#32 : BitVec 32) + dstOff = dstD := by cases bank96 <;> decide
  simp only [show (164 : Int64).toBitVec.setWidth 32 = 164#32 by decide,
    show (0x0f50#32 : BitVec 32) + 164#32 = 0x0ff4#32 by decide, BitVec.zero_add,
    hXor1, hDstEq,
    show (0x06b4#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 = 0x06c0#32 by decide] at hSet1
  refine hSet1.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst hs2; subst hm2
  let im2 := im.writeWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) r
  let st2 : BioCoreState :=
    ⟨0x06c0#32, ⟨r1, 0x0f50#32, r3, r4, r5, r6, r7, u, v, dstD, r11, r12, srcOff, dstOff, r15⟩,
     srcOff, q, false, none⟩
  have hAg2 : imemAgreeOutside im im2 (0x0ff4 / 4) (0x0ff4 / 4 + 1) :=
    imemAgreeOutside_writeWord (by decide) (by decide) r
  have hrdD2 : readWords im2 srcD 8 = d := by
    rw [← hrdD]
    cases bank96 <;>
      exact readWords_agree_out0 im im2 _ 8 (0x0ff4 / 4) (0x0ff4 / 4 + 1)
        (by decide) (by decide) hAg2 (.inl (by decide))
  have hrdE2 : readWords im2 srcE 8 = e := by
    rw [← hrdE]
    cases bank96 <;>
      exact readWords_agree_out0 im im2 _ 8 (0x0ff4 / 4) (0x0ff4 / 4 + 1)
        (by decide) (by decide) hAg2 (.inl (by decide))
  have hCall1 := coreIoExec_jal 0 0x06c0 .x1 (-512) 2 0x06c2#32 0x04c0#32 st2 im2
    chk_c0SgCall1 (by decide) (by decide) hld2 rfl rfl rfl
  dsimp only [st2, X25519_1Bio.setSReg, BioRegs.set] at hCall1
  refine hCall1.bind fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
  subst m3; subst hs3
  let st3 : BioCoreState :=
    ⟨0x04c0#32,
      ⟨0x06c2#32, 0x0f50#32, r3, r4, r5, r6, r7, u, v, dstD, r11, r12, srcOff, dstOff, r15⟩,
     srcOff, q, false, none⟩
  have hSrcDEq : (0x0f50#32 : BitVec 32) + srcOff = srcD := by cases bank96 <;> decide
  have hSrcEEq : (0x0f50#32 : BitVec 32) + srcOff + 32#32 = srcE := by cases bank96 <;> decide
  have hUp1 := sg_update_de_exec st3 im2 d e hld3 rfl rfl rfl
    (by dsimp [st3]; rw [hSrcDEq]; cases bank96 <;> exact ⟨by decide, by decide⟩)
    (by dsimp [st3]; rw [hSrcEEq]; cases bank96 <;> exact ⟨by decide, by decide⟩)
    (by dsimp [st3]; cases bank96 <;> exact ⟨by decide, by decide, by decide⟩)
    (by dsimp [st3]; rw [hSrcDEq]; cases bank96 with
      | false => exact .inr (.inr (by decide)) | true => exact .inr (.inl (by decide)))
    (by dsimp [st3]; rw [hSrcEEq]; cases bank96 with
      | false => exact .inr (.inr (by decide)) | true => exact .inr (.inl (by decide)))
    (by dsimp [st3]; rw [hSrcDEq]; exact hrdD2)
    (by dsimp [st3]; rw [hSrcEEq]; exact hrdE2)
  dsimp only [st3] at hUp1
  refine hUp1.bind fun s4 m4
      ⟨hrdD', hAg4, hld4, hnt4, hnp4, hpc4, _, hx2_4, _, _, hx10_4, hx26_4, hx27_4⟩ => ?_
  have hpc4' : s4.pc = 0x06c2#32 := by rw [hpc4]; decide
  rcases s4 with ⟨pc4, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    a26, a27, tr4, pwb4⟩
  dsimp only at hnt4 hnp4 hpc4' hx2_4 hx10_4 hx26_4 hx27_4
  subst tr4; subst pwb4; subst hpc4'; subst a2; subst a10; subst a26; subst a27
  have hCnt4 : m4.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 cnt := by
    rw [hAg4 _ (by cases bank96 <;> exact .inr (by decide))]
    dsimp only [im2]
    rw [WordMem.readWord_writeWord_ne _ (by decide), hrdCnt]
  have hR4 : m4.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = r := by
    rw [hAg4 _ (by cases bank96 <;> exact .inr (by decide))]
    exact WordMem.readWord_writeWord_same ..
  let st4 : BioCoreState :=
    ⟨0x06c2#32, ⟨a1, 0x0f50#32, a3, a4, a5, a6, a7, a8, a9, dstD, a11, a12, a13, a14, a15⟩,
     srcOff, q, false, none⟩
  have hDec := coreIoExec_of_slBlock 0 0x06c2 3 c0SgDecBlk st4 m4 [] dec_c0SgDec
    hld4 rfl rfl rfl (by
      dsimp [st4, c0SgDecBlk, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, trivial, ⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [st4, c0SgDecBlk, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hDec
  have hCntDec : BitVec.ofNat 32 cnt + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (cnt - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [show (168 : Int64).toBitVec.setWidth 32 = 168#32 by decide,
    show (0x0f50#32 : BitVec 32) + 168#32 = 0x0ff8#32 by decide, hCnt4, hCntDec,
    show (0x06c2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x06c8#32 by decide] at hDec
  refine hDec.bind fun s5 m5 ⟨hs5, hm5, hld5, _, _⟩ => ?_
  subst hs5; subst hm5
  let im5 := m4.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) (BitVec.ofNat 32 (cnt - 1))
  let st5 : BioCoreState :=
    ⟨0x06c8#32, ⟨a1, 0x0f50#32, a3, a4, a5, a6, a7, a8, a9, dstD, a11, a12, a13, a14,
      BitVec.ofNat 32 (cnt - 1)⟩, srcOff, q, false, none⟩
  have hAg5 : imemAgreeOutside m4 im5 (0x0ff8 / 4) (0x0ff8 / 4 + 1) :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have hrdX5 : readWords im5 0x0f90#32 8 = readWords im 0x0f90#32 8 := by
    rw [readWords_agree_out0 m4 im5 0x0f90#32 8 (0x0ff8 / 4) (0x0ff8 / 4 + 1)
      (by decide) (by decide) hAg5 (.inl (by decide)),
      readWords_agree_out0 im2 m4 0x0f90#32 8 (dstD.toNat / 4) (dstD.toNat / 4 + 8)
        (by cases bank96 <;> decide) (by cases bank96 <;> decide) hAg4
        (by cases bank96 with
          | false => exact .inl (by decide) | true => exact .inr (by decide)),
      readWords_agree_out0 im im2 0x0f90#32 8 (0x0ff4 / 4) (0x0ff4 / 4 + 1)
        (by decide) (by decide) hAg2 (.inl (by decide))]
  have hrdD5 : readWords im5 dstD 8 = sgUpdateDeBv u v d e := by
    rw [← hrdD']
    cases bank96 <;>
      exact readWords_agree_out0 m4 im5 _ 8 (0x0ff8 / 4) (0x0ff8 / 4 + 1)
        (by decide) (by decide) hAg5 (.inl (by decide))
  have hBr := coreIoExec_branch 0 0x06c8 0 .x15 .x0 20 2 0x06dc#32 0x06ca#32 st5 im5
    chk_c0SgBeqz (by decide) (by decide) hld5 rfl rfl rfl
  have hTak : branchTaken 0 (X25519_1Bio.getSReg st5 .x15) (X25519_1Bio.getSReg st5 .x0) =
      decide (cnt = 1) := by
    dsimp [st5, branchTaken, X25519_1Bio.getSReg, BioRegs.get]
    by_cases h1 : cnt = 1
    · subst h1; decide
    · simp only [h1, decide_false, beq_eq_false_iff_ne]
      intro hz; have := congrArg BitVec.toNat hz; simp at this; omega
  cases hLast : decide (cnt = 1) with
  | true =>
    simp only [↓reduceIte, List.append_nil]
    refine hBr.conseq (fun _ _ h => h) fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
    subst m6
    have hpc6 : s6.pc = 0x06dc#32 := by rw [hs6, hTak, hLast]; rfl
    exact ⟨hrdX5, hrdD5, fun hn => absurd trivial hn, hld6, hnt6, hnp6, hpc6, by rw [hs6]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hBr.bind fun s6 m6 ⟨hs6, hm6, hld6, _, _⟩ => ?_
    subst m6; subst hs6
    simp only [hTak, hLast, Bool.false_eq_true, ↓reduceIte]
    let st6 : BioCoreState :=
      ⟨0x06ca#32, ⟨a1, 0x0f50#32, a3, a4, a5, a6, a7, a8, a9, dstD, a11, a12, a13, a14,
        BitVec.ofNat 32 (cnt - 1)⟩, srcOff, q, false, none⟩
    have hR5 : im5.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = r := by
      dsimp only [im5]; rw [WordMem.readWord_writeWord_ne _ (by decide), hR4]
    have hSet2 := coreIoExec_of_slBlock 0 0x06ca 5 c0SgSetup2Blk st6 im5 [] dec_c0SgSetup2
      hld6 rfl rfl rfl (by
        dsimp [st6, c0SgSetup2Blk, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
          X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
        exact ⟨trivial, ⟨by decide, by decide⟩, trivial, trivial, trivial, trivial⟩)
    dsimp only [st6, c0SgSetup2Blk, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hSet2
    have hDstEEq : dstD + (32 : Int64).toBitVec.setWidth 32 = dstE := by cases bank96 <;> decide
    simp only [show (164 : Int64).toBitVec.setWidth 32 = 164#32 by decide,
      show (0x0f50#32 : BitVec 32) + 164#32 = 0x0ff4#32 by decide, hR5, BitVec.zero_add,
      hXor1, hDstEEq,
      show (0x06ca#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 = 0x06d8#32 by decide]
      at hSet2
    refine hSet2.bind fun s7 m7 ⟨hs7, hm7, hld7, _, _⟩ => ?_
    subst m7; subst hs7
    let st7 : BioCoreState :=
      ⟨0x06d8#32, ⟨a1, 0x0f50#32, a3, a4, a5, a6, a7, q, r, dstE, a11, a12, srcOff, a14,
        BitVec.ofNat 32 (cnt - 1)⟩, dstOff, q, false, none⟩
    have hCall2 := coreIoExec_jal 0 0x06d8 .x1 (-536) 2 0x06da#32 0x04c0#32 st7 im5
      chk_c0SgCall2 (by decide) (by decide) hld7 rfl rfl rfl
    dsimp only [st7, X25519_1Bio.setSReg, BioRegs.set] at hCall2
    refine hCall2.bind fun s8 m8 ⟨hs8, hm8, hld8, _, _⟩ => ?_
    subst m8; subst hs8
    let st8 : BioCoreState :=
      ⟨0x04c0#32, ⟨0x06da#32, 0x0f50#32, a3, a4, a5, a6, a7, q, r, dstE, a11, a12, srcOff, a14,
        BitVec.ofNat 32 (cnt - 1)⟩, dstOff, q, false, none⟩
    have hrdD5s : readWords im5 srcD 8 = d := by
      rw [readWords_agree_out0 m4 im5 srcD 8 (0x0ff8 / 4) (0x0ff8 / 4 + 1)
          (by cases bank96 <;> decide) (by cases bank96 <;> decide) hAg5
          (by cases bank96 <;> exact .inl (by decide)),
        readWords_agree_out0 im2 m4 srcD 8 (dstD.toNat / 4) (dstD.toNat / 4 + 8)
          (by cases bank96 <;> decide) (by cases bank96 <;> decide) hAg4
          (by cases bank96 with
            | false => exact .inl (by decide) | true => exact .inr (by decide)),
        hrdD2]
    have hrdE5s : readWords im5 srcE 8 = e := by
      rw [readWords_agree_out0 m4 im5 srcE 8 (0x0ff8 / 4) (0x0ff8 / 4 + 1)
          (by cases bank96 <;> decide) (by cases bank96 <;> decide) hAg5
          (by cases bank96 <;> exact .inl (by decide)),
        readWords_agree_out0 im2 m4 srcE 8 (dstD.toNat / 4) (dstD.toNat / 4 + 8)
          (by cases bank96 <;> decide) (by cases bank96 <;> decide) hAg4
          (by cases bank96 with
            | false => exact .inl (by decide) | true => exact .inr (by decide)),
        hrdE2]
    have hUp2 := sg_update_de_exec st8 im5 d e hld8 rfl rfl rfl
      (by dsimp [st8]; rw [hSrcDEq]; cases bank96 <;> exact ⟨by decide, by decide⟩)
      (by dsimp [st8]; rw [hSrcEEq]; cases bank96 <;> exact ⟨by decide, by decide⟩)
      (by dsimp [st8]; cases bank96 <;> exact ⟨by decide, by decide, by decide⟩)
      (by dsimp [st8]; rw [hSrcDEq]; cases bank96 with
        | false => exact .inr (.inr (by decide)) | true => exact .inr (.inl (by decide)))
      (by dsimp [st8]; rw [hSrcEEq]; cases bank96 with
        | false => exact .inr (.inr (by decide)) | true => exact .inr (.inl (by decide)))
      (by dsimp [st8]; rw [hSrcDEq]; exact hrdD5s)
      (by dsimp [st8]; rw [hSrcEEq]; exact hrdE5s)
    dsimp only [st8] at hUp2
    refine hUp2.bind fun s9 m9
        ⟨hrdE', hAg9, hld9, hnt9, hnp9, hpc9, _, hx2_9, _, _, _, hx26_9, _⟩ => ?_
    have hpc9' : s9.pc = 0x06da#32 := by rw [hpc9]; decide
    have hBack := coreIoExec_jal 0 0x06da .x0 (-46) 2 0x06dc#32 0x06ac#32 s9 m9
      chk_c0SgBack (by decide) (by decide) hld9 hnt9 hnp9 hpc9'
    refine hBack.conseq (fun _ _ h => h) fun s10 m10 ⟨hs10, hm10, hld10, hnt10, hnp10⟩ => ?_
    subst m10
    have hrdX10 : readWords m9 0x0f90#32 8 = readWords im 0x0f90#32 8 := by
      rw [← hrdX5]
      exact readWords_agree_out0 im5 m9 0x0f90#32 8 (dstE.toNat / 4) (dstE.toNat / 4 + 8)
        (by decide) (by decide) hAg9
        (by cases bank96 with
          | false => exact .inl (by decide) | true => exact .inr (by decide))
    have hrdD10 : readWords m9 dstD 8 = sgUpdateDeBv u v d e := by
      rw [← hrdD5]
      exact readWords_agree_out0 im5 m9 dstD 8 (dstE.toNat / 4) (dstE.toNat / 4 + 8)
        (by cases bank96 <;> decide) (by cases bank96 <;> decide) hAg9
        (by cases bank96 <;> exact .inl (by decide))
    have hCnt10 : m9.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) =
        BitVec.ofNat 32 (cnt - 1) := by
      rw [hAg9 _ (by cases bank96 <;> exact .inr (by decide))]
      exact WordMem.readWord_writeWord_same ..
    have hBankFlip : dstOff = (if !bank96 then 96#32 else 0#32) := by cases bank96 <;> rfl
    exact ⟨hrdX10, hrdD10,
      fun _ => ⟨hrdE', hCnt10, by
        rw [hs10]
        dsimp only [X25519_1Bio.setSReg]
        exact hx26_9.trans hBankFlip⟩,
      hld10, hnt10, hnp10, by rw [hs10],
      by rw [hs10]; dsimp only [X25519_1Bio.setSReg]; exact hx2_9⟩

/-- Multi-round Core 0 SafeGCD loop (`0x06ac -> 0x06dc`) for `mats.length` rounds (`1 ≤ ≤ 20`). -/
theorem c0_sg_loop_exec (mats : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32))
    (bank96 : Bool) (d e : List (BitVec 32)) (st : BioCoreState) (im : Imem)
    (hm1 : 1 ≤ mats.length) (hm20 : mats.length ≤ 20)
    (hdLen : d.length = 8) (heLen : e.length = 8)
    (hPar : (mats.length % 2 = 0) ↔ bank96 = true)
    (hrdD : readWords im (if bank96 then 0x0fb0#32 else 0x0f50#32) 8 = d)
    (hrdE : readWords im (if bank96 then 0x0fd0#32 else 0x0f70#32) 8 = e)
    (hrdCnt : im.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) =
      BitVec.ofNat 32 mats.length)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x06ac#32) (hx2 : st.regs.X2 = 0x0f50#32)
    (hx26 : st.gpioMask = if bank96 then 96#32 else 0#32) :
    let res := c0SgLoopRun d e mats
    CoreIoExec (activeCoreId 0) res.1
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        res.2.length = 8 ∧
        readWords m 0x0f90#32 8 = readWords im 0x0f90#32 8 ∧
        readWords m 0x0fb0#32 8 = res.2 ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x06dc#32 ∧ s.regs.X2 = 0x0f50#32) := by
  induction mats generalizing bank96 d e st im with
  | nil => simp at hm1
  | cons mat rest ih =>
    rcases mat with ⟨u, v, q, r⟩
    cases rest with
    | nil =>
      have hbFalse : bank96 = false := by
        cases bank96 with
        | false => rfl
        | true => have := hPar.mpr rfl; simp at this
      subst hbFalse
      dsimp only [c0SgLoopRun]
      have hStep := c0_sg_round_exec st im false d e u v q r 1 (by omega) (by omega) hdLen heLen
        rfl hrdD hrdE hrdCnt hload hnt hnp hpc hx2 hx26
      refine hStep.conseq (fun _ _ h => h) fun s m ⟨hrdX, hrdD', _, hld, hnt', hnp', hpc',
          hx2'⟩ => ?_
      have hd'L : (sgUpdateDeBv u v d e).length = 8 := by
        have := congrArg List.length hrdD'
        simpa [readWords_length] using this.symm
      exact ⟨hd'L, hrdX, hrdD', hld, hnt', hnp', hpc', hx2'⟩
    | cons m2 rest2 =>
      dsimp only [c0SgLoopRun]
      have hStep := c0_sg_round_exec st im bank96 d e u v q r (rest2.length + 2)
        (by omega) (by simp at hm20; omega) hdLen heLen rfl hrdD hrdE
        (by simpa [List.length_cons] using hrdCnt) hload hnt hnp hpc hx2 hx26
      have hNotLast : decide (rest2.length + 2 = 1) = false := by
        simp [show rest2.length + 2 ≠ 1 by omega]
      simp only [hNotLast, Bool.false_eq_true, ↓reduceIte] at hStep
      refine hStep.bind fun s1 m1 ⟨hrdX1, hrdD1, hCont, hld1, hnt1, hnp1, hpc1, hx2_1⟩ => ?_
      obtain ⟨hrdE1, hrdCnt1, hx26_1⟩ := hCont (by decide)
      have hd1L : (sgUpdateDeBv u v d e).length = 8 := by
        have := congrArg List.length hrdD1; simpa [readWords_length] using this.symm
      have he1L : (sgUpdateDeBv q r d e).length = 8 := by
        have := congrArg List.length hrdE1; simpa [readWords_length] using this.symm
      have hL1 : ((u, v, q, r) :: m2 :: rest2).length = rest2.length + 2 := rfl
      have hL2 : (m2 :: rest2).length = rest2.length + 1 := rfl
      have hPar' : ((m2 :: rest2).length % 2 = 0) ↔ (!bank96) = true := by
        rw [hL1] at hPar
        rw [hL2]
        cases bank96 with
        | false =>
          have hne : (rest2.length + 2) % 2 ≠ 0 := fun h => by cases hPar.mp h
          exact ⟨fun _ => rfl, fun _ => by omega⟩
        | true =>
          have heq : (rest2.length + 2) % 2 = 0 := hPar.mpr rfl
          exact ⟨fun h => by omega, fun h => by cases h⟩
      have hNext := ih (!bank96) (sgUpdateDeBv u v d e) (sgUpdateDeBv q r d e) s1 m1
        (by rw [hL2]; omega) (by rw [hL1] at hm20; rw [hL2]; omega) hd1L he1L hPar'
        (by cases bank96 <;> exact hrdD1) (by cases bank96 <;> exact hrdE1)
        (by simpa using hrdCnt1) hld1 hnt1 hnp1 hpc1 hx2_1 hx26_1
      exact hNext.conseq (fun _ _ h => h) fun s m ⟨hl, hx, hd, hld, hnt', hnp', hpc', hx2'⟩ =>
        ⟨hl, hx.trans hrdX1, hd, hld, hnt', hnp', hpc', hx2'⟩

/-- Core 0 Phase 5 (`0x06dc -> 0x0736`): freezes `d20`, conditional negates, pushes `z_inv`,
multiplies & freezes `x`, pops & freezes `y`, packs sign bit, pushes output to `FIFO2`, pushes
cycle delta to `FIFO3`, and halts cleanly (`CoreEndState 0`). -/
theorem c0_phase5_full_exec (st : BioCoreState) (im : Imem)
    (xFin d20 : List (BitVec 32)) (fSign : BitVec 32) (yIn : List (BitVec 32))
    (hxLen : xFin.length = 8) (hdLen : d20.length = 8) (hyLen : yIn.length = 8)
    (hrdX : readWords im 0x0f90#32 8 = xFin) (hrdD : readWords im 0x0fb0#32 8 = d20)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x06dc#32) (hx2 : st.regs.X2 = 0x0f50#32) :
    CoreIoExec (activeCoreId 0) (c0Phase5Trace xFin d20 fSign yIn)
      (fun s m => s = st ∧ m = im)
      (fun s m => CoreEndState 0 s m ∧ s.pc = 0x0736#32) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr; subst pwb; subst pc0; subst r2
  let st0 : BioCoreState :=
    ⟨0x06dc#32, ⟨r1, 0x0f50#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  let dFrz := feFreeze8 d20
  let zInv := c0CnegWords fSign dFrz
  let xProd := feMulWords xFin zInv
  let xFrz := feFreeze8 xProd
  let yFrz := feFreeze8 yIn
  have hTr : c0Phase5Trace xFin d20 fSign yIn =
      pureOffsTrace 0 [0x06dc, 0x06de] ++
      ([(0x06e0#32, .pure)] ++
       (feFreezeTr ++
        (c0CnegTrace fSign ++
         (c0Phase5MidTrace zInv ++
          ([(0x071a#32, .pure)] ++
           (feFreezeTr ++
            (c0Phase5PopYTrace yIn ++
             ([(0x0720#32, .pure)] ++
              (feFreezeTr ++ c0PackOutHaltTrace (c0PackWords xFrz yFrz)))))))))) := by
    simp only [c0Phase5Trace, c0Phase5OutWords, pureOffsTrace, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc, Nat.zero_add]
    rfl
  rw [hTr]
  have hPre := coreIoExec_of_slBlock 0 0x06dc 2 c0P5PreBlk st0 im [] dec_c0P5Pre
    hload rfl rfl rfl (by dsimp [st0, c0P5PreBlk, SLBlockPre, MiniPre, execMini]; exact ⟨trivial,
      trivial, trivial⟩)
  dsimp only [st0, c0P5PreBlk, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  simp only [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide,
    show (0x0f50#32 : BitVec 32) + 64#32 = 0x0f90#32 by decide,
    show (0x0f90#32 : BitVec 32) + 32#32 = 0x0fb0#32 by decide,
    show (0x06dc#32 : BitVec 32) + 2#32 + 2#32 = 0x06e0#32 by decide] at hPre
  refine hPre.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
  subst m1; subst hs1
  let st1 : BioCoreState :=
    ⟨0x06e0#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, 0x0fb0#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hCall1 := coreIoExec_jal 0 0x06e0 .x1 (-622) 2 0x06e2#32 0x0472#32 st1 im
    chk_c0P5Frz1 (by decide) (by decide) hld1 rfl rfl rfl
  dsimp only [st1, X25519_1Bio.setSReg, BioRegs.set] at hCall1
  refine hCall1.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2; subst hs2
  let st2 : BioCoreState :=
    ⟨0x0472#32,
      ⟨0x06e2#32, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, 0x0fb0#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hFrz1 := fe_freeze_exec st2 im d20 hdLen
    ⟨by dsimp [st2]; decide, by dsimp [st2], by dsimp [st2]; decide⟩
    ⟨by dsimp [st2]; decide, by dsimp [st2], by dsimp [st2]; decide⟩
    (.inr (by dsimp [st2]; decide)) hrdD hld2 rfl rfl rfl
  dsimp only [st2] at hFrz1
  refine hFrz1.bind fun s3 m3
      ⟨hld3, hnt3, hnp3, hpc3, _, hx2_3, _, _, _, _, _, hx10_3, _, hrdD3, _, _, hFr3⟩ => ?_
  have hpc3' : s3.pc = 0x06e2#32 := by rw [hpc3]; decide
  have hrdX3 : readWords m3 0x0f90#32 8 = xFin := by
    rw [← hrdX]
    refine readWords_eq_of_pointwise0 im m3 0x0f90#32 8 (by decide) (by decide) fun w hlo hhi => ?_
    have hA0 : (0x0fb0#32 : BitVec 32).toNat = 0x0fb0 := by decide
    have hSp : (0x0f90#32 - 32#32 : BitVec 32).toNat = 0x0f70 := by decide
    have h90 : (0x0f90#32 : BitVec 32).toNat = 0x0f90 := by decide
    exact hFr3 w (by rw [hA0]; rw [h90] at hlo hhi; omega)
      (by rw [hSp]; rw [h90] at hlo hhi; omega)
  have hCneg := c0_cneg_exec s3 m3 fSign dFrz hx2_3 hx10_3 hrdD3 hld3 hnt3 hnp3 hpc3'
  refine hCneg.bind fun s4 m4 ⟨hrdZ4, hAg4, hld4, hnt4, hnp4, hpc4, hx2_4⟩ => ?_
  have hrdX4 : readWords m4 0x0f90#32 8 = xFin := by
    rw [← hrdX3]
    exact readWords_agree_out0 m3 m4 0x0f90#32 8 (0x0fb0 / 4) (0x0fd0 / 4)
      (by decide) (by decide) hAg4 (.inl (by decide))
  have hzLen : zInv.length = 8 := by
    have := congrArg List.length hrdZ4; simpa [readWords_length] using this.symm
  have hMid := c0_phase5_mid_exec s4 m4 xFin zInv hxLen hzLen hrdX4 hrdZ4 hld4 hnt4 hnp4 hpc4 hx2_4
  refine hMid.bind fun s5 m5 ⟨hrdX5, hld5, hnt5, hnp5, hpc5, hx2_5, hx10_5⟩ => ?_
  have hCall2 := coreIoExec_jal 0 0x071a .x1 (-680) 2 0x071c#32 0x0472#32 s5 m5
    chk_c0P5Frz2 (by decide) (by decide) hld5 hnt5 hnp5 hpc5
  refine hCall2.bind fun s6 m6 ⟨hs6, hm6, hld6, _, _⟩ => ?_
  subst m6
  have hs6V : s6.pc = 0x0472#32 ∧ s6.regs.X1 = 0x071c#32 ∧ s6.regs.X2 = 0x0f90#32 ∧
      s6.regs.X10 = 0x0f90#32 := by
    rw [hs6]; dsimp [X25519_1Bio.setSReg, BioRegs.set]; exact ⟨rfl, rfl, hx2_5, hx10_5⟩
  have hxPLen : xProd.length = 8 := (feMulWords_spec xFin zInv hxLen hzLen).1
  have hFrz2 := fe_freeze_exec s6 m5 xProd hxPLen
    (by rw [hs6V.2.2.2]; exact ⟨by decide, by decide, by decide⟩)
    (by rw [hs6V.2.2.1]; exact ⟨by decide, by decide, by decide⟩)
    (.inr (by rw [hs6V.2.2.2, hs6V.2.2.1]; decide))
    (by rw [hs6V.2.2.2]; exact hrdX5) hld6
    (by rw [hs6]; exact hnt5) (by rw [hs6]; exact hnp5) hs6V.1
  refine hFrz2.bind fun s7 m7
      ⟨hld7, hnt7, hnp7, hpc7, _, hx2_7, _, _, _, _, _, _, _, hrdX7, _, _, _⟩ => ?_
  rw [hs6V.2.2.2] at hrdX7
  rw [hs6V.2.2.1] at hx2_7
  have hpc7' : s7.pc = 0x071c#32 := by rw [hpc7, hs6V.2.1]; decide
  have hPopY := c0_phase5_pop_y_exec s7 m7 yIn hyLen hld7 hnt7 hnp7 hpc7' hx2_7
  refine hPopY.bind fun s8 m8 ⟨hrdY8, hAg8, hld8, hnt8, hnp8, hpc8, hx2_8, hx10_8⟩ => ?_
  have hrdX8 : readWords m8 0x0f90#32 8 = xFrz := by
    have hX7 : readWords m7 0x0f90#32 8 = xFrz := hrdX7
    rw [← hX7]
    exact readWords_agree_out0 m7 m8 0x0f90#32 8 (0x0fb0 / 4) (0x0fb0 / 4 + 8)
      (by decide) (by decide) hAg8 (.inl (by decide))
  have hCall3 := coreIoExec_jal 0 0x0720 .x1 (-686) 2 0x0722#32 0x0472#32 s8 m8
    chk_c0P5Frz3 (by decide) (by decide) hld8 hnt8 hnp8 hpc8
  refine hCall3.bind fun s9 m9 ⟨hs9, hm9, hld9, _, _⟩ => ?_
  subst m9
  have hs9V : s9.pc = 0x0472#32 ∧ s9.regs.X1 = 0x0722#32 ∧ s9.regs.X2 = 0x0f90#32 ∧
      s9.regs.X10 = 0x0fb0#32 := by
    rw [hs9]; dsimp [X25519_1Bio.setSReg, BioRegs.set]; exact ⟨rfl, rfl, hx2_8, hx10_8⟩
  have hFrz3 := fe_freeze_exec s9 m8 yIn hyLen
    (by rw [hs9V.2.2.2]; exact ⟨by decide, by decide, by decide⟩)
    (by rw [hs9V.2.2.1]; exact ⟨by decide, by decide, by decide⟩)
    (.inr (by rw [hs9V.2.2.2, hs9V.2.2.1]; decide))
    (by rw [hs9V.2.2.2]; exact hrdY8) hld9
    (by rw [hs9]; exact hnt8) (by rw [hs9]; exact hnp8) hs9V.1
  refine hFrz3.bind fun s10 m10
      ⟨hld10, hnt10, hnp10, hpc10, _, hx2_10, _, _, _, _, _, hx10_10, _, hrdY10, _, _, hFr10⟩ => ?_
  rw [hs9V.2.2.2] at hrdY10 hx10_10 hFr10
  rw [hs9V.2.2.1] at hx2_10 hFr10
  have hpc10' : s10.pc = 0x0722#32 := by rw [hpc10, hs9V.2.1]; decide
  have hrdX10 : readWords m10 0x0f90#32 8 = xFrz := by
    rw [← hrdX8]
    refine readWords_eq_of_pointwise0 m8 m10 0x0f90#32 8 (by decide) (by decide) fun w hlo hhi => ?_
    have hA0 : (0x0fb0#32 : BitVec 32).toNat = 0x0fb0 := by decide
    have hSp : (0x0f90#32 - 32#32 : BitVec 32).toNat = 0x0f70 := by decide
    have h90 : (0x0f90#32 : BitVec 32).toNat = 0x0f90 := by decide
    exact hFr10 w (by rw [hA0]; rw [h90] at hlo hhi; omega)
      (by rw [hSp]; rw [h90] at hlo hhi; omega)
  have hPack := c0_pack_out_halt_exec s10 m10 xFrz yFrz hx2_10 hx10_10 hrdX10 hrdY10
    hld10 hnt10 hnp10 hpc10'
  exact hPack.conseq (fun _ _ h => h) fun s m ⟨hend, _, hpc'⟩ => ⟨hend, hpc'⟩

/-- **Full Core 0 Execution (`c0_full_exec`, `0x0000 -> 0x0736`):**
Runs `ed25519_3core_c0` from reset (`pc = 0`) through Comb (22 rounds), 20-round SafeGCD, and
Phase 5 freeze + pack + FIFO2/FIFO3 output, halting cleanly (`CoreEndState 0`) at `0x0736`. -/
theorem c0_full_exec (st : BioCoreState) (im : Imem)
    (rs : List (BitVec 32)) (cmdHi21 cmdLo21 : BitVec 32)
    (ypx21 x2Init y2Init m1Lo21 fLo21 : List (BitVec 32)) (iters : List C0IterInputs)
    (inv2 : List (BitVec 32)) (sgMats : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32))
    (fSign : BitVec 32) (yIn : List (BitVec 32))
    (hrLen : rs.length = 8) (hch21 : isC2TblCmd cmdHi21) (hcl21 : isC2TblCmd cmdLo21)
    (hypxL : ypx21.length = 8) (hx2L : x2Init.length = 8) (hy2L : y2Init.length = 8)
    (hm1L : m1Lo21.length = 8) (hflL : fLo21.length = 8)
    (hItLen : iters.length = 21) (hAllV : ∀ inp ∈ iters, inp.Valid)
    (hinvL : inv2.length = 8) (hSgLen : sgMats.length = 20) (hyInL : yIn.length = 8)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    CoreIoExec (activeCoreId 0)
      (c0FullTrace rs cmdHi21 cmdLo21 ypx21 x2Init y2Init m1Lo21 fLo21 iters inv2 sgMats fSign yIn)
      (fun s m => s = st ∧ m = im)
      (fun s m => CoreEndState 0 s m ∧ s.pc = 0x0736#32) := by
  dsimp only [c0FullTrace]
  rw [List.append_assoc]
  have hComb := c0_comb_to_phase4_exec st im rs cmdHi21 cmdLo21 ypx21 x2Init y2Init m1Lo21 fLo21
    iters inv2 hrLen hch21 hcl21 hypxL hx2L hy2L hm1L hflL hItLen hAllV hinvL hload hnt hnp hpc
  refine hComb.bind fun s1 m1
      ⟨hxFinL, hrdX1, hrdD1, hrdE1, hrdCnt1, hld1, hnt1, hnp1, hpc1, hx2_1, hx26_1⟩ => ?_
  have hSg := c0_sg_loop_exec sgMats true (List.replicate 8 0#32) inv2 s1 m1
    (by omega) (by omega) rfl hinvL (by simp [hSgLen])
    hrdD1 hrdE1 (by rw [hrdCnt1, hSgLen]) hld1 hnt1 hnp1 hpc1 hx2_1 hx26_1
  refine hSg.bind fun s2 m2 ⟨hdFinL, hrdX2, hrdD2, hld2, hnt2, hnp2, hpc2, hx2_2⟩ => ?_
  exact c0_phase5_full_exec s2 m2 _ _ fSign yIn hxFinL hdFinL hyInL
    (hrdX2.trans hrdX1) hrdD2 hld2 hnt2 hnp2 hpc2 hx2_2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
