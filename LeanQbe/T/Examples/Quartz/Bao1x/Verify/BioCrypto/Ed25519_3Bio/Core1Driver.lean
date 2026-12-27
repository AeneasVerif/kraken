/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core1CombDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core0Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 1 Full End-to-End Driver & RTL-Cycle CT (`Ed25519_3Bio.Core1Driver`)

Connects `Core1CombDriver.c1_comb_to_phase4_exec` (`0x0000 -> 0x068a`), the 20-round pipelined
SafeGCD `(f, g)` loop `.Lc1_sg_loop` (`0x068a..0x06dc` calling `sg_limb0_reg_exec`,
`sg_update_fg8_exec`, `c1_sg_cpy_exec`, `sg_update_fg_exec`), `Core1Stages.c1_phase5_exec`
(`0x06de..0x06fa`), and `Core1Stages.c1_park_end` (`0x06fa`) into a single `CoreIoExec` proof
from reset (`pc = 0`) to park (`CoreEndState 1` at `0x06fa`).

Also proves Core 1's complete RTL-cycle-balanced CT helpers (`traceCommKind_c1MaddCore`,
`c1MaddCoreTr_filtered_indep`, `ed3PicoCycles_c1MaddCore_splice`, `ioOfTrace_c1AddSubCt`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord)

@[expose] public section

/-! ## 1. Core 1 SafeGCD Loop & Full End-to-End Trace Model -/

/-- One continuing round (rounds 1..19) of Core 1 `.Lc1_sg_loop` (`0x068a..0x06d4`). -/
noncomputable def c1SgRoundContTrace (u v q r f0' g0' : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x068a, 0x068c, 0x068e, 0x0690] ++
  [(0x0692#32, .fifoPop ⟨1, by decide⟩ u), (0x0694#32, .fifoPop ⟨1, by decide⟩ v),
   (0x0696#32, .fifoPop ⟨1, by decide⟩ q), (0x0698#32, .fifoPop ⟨1, by decide⟩ r),
   (0x069a#32, .pure), (0x069c#32, .pure), (0x06a0#32, .pure)] ++
  sgLimb0RegTr ++
  [(0x06a2#32, .fifoPush ⟨2, by decide⟩ f0'),
   (0x06a4#32, .pure), (0x06a6#32, .pure), (0x06a8#32, .pure), (0x06aa#32, .pure),
   (0x06ac#32, .pure)] ++
  sgLimb0RegTr ++
  [(0x06ae#32, .fifoPush ⟨2, by decide⟩ g0'),
   (0x06b0#32, .pure), (0x06b2#32, .pure), (0x06b4#32, .pure), (0x06b6#32, .pure),
   (0x06b8#32, .pure)] ++
  sgUpdateFg8Tr ++
  pureOffsTrace 0 [0x06ba, 0x06bc, 0x06be, 0x06c0] ++
  sgUpdateFg8Tr ++
  c1SgCpyTrace

/-- Final round (round 20) of Core 1 `.Lc1_sg_loop` (`0x068a..0x06dc`). -/
noncomputable def c1SgRoundLastTrace (u v q r fSign : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x068a, 0x068c, 0x068e, 0x0690] ++
  [(0x0692#32, .fifoPop ⟨1, by decide⟩ u), (0x0694#32, .fifoPop ⟨1, by decide⟩ v),
   (0x0696#32, .fifoPop ⟨1, by decide⟩ q), (0x0698#32, .fifoPop ⟨1, by decide⟩ r),
   (0x069a#32, .pure), (0x069c#32, .pure), (0x06d6#32, .pure), (0x06d8#32, .pure),
   (0x06da#32, .pure)] ++
  sgUpdateFgTr 2 ++
  [(0x06dc#32, .fifoPush ⟨0, by decide⟩ fSign)]

/-- Run Core 1's `.Lc1_sg_loop` over non-empty matrix list `mats` (length 20), returning
`(trace, finalFSign, nextFgPairs)`. -/
noncomputable def c1SgLoopRun (f g : List (BitVec 32)) :
    List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) →
    List (BitVec 32 × BioIoOp) × BitVec 32 × List (BitVec 32 × BitVec 32)
  | [] => ([], 0#32, [])
  | [(u, v, q, r)] =>
    let fSign := (sgUpdateFg u v (f.take 3) (g.take 3)).getLastD 0#32
    (c1SgRoundLastTrace u v q r fSign, fSign, [])
  | (u, v, q, r) :: rest =>
    let f0 := f.getD 0 0#32
    let f1 := f.getD 1 0#32
    let g0 := g.getD 0 0#32
    let g1 := g.getD 1 0#32
    let f0' := sgLimb0 u v f0 f1 g0 g1
    let g0' := sgLimb0 q r f0 f1 g0 g1
    let f' := sgUpdateFg u v f g
    let g' := sgUpdateFg q r f g
    let res := c1SgLoopRun f' g' rest
    (c1SgRoundContTrace u v q r f0' g0' ++ res.1, res.2.1, (f0', g0') :: res.2.2)

/-- Full Core 1 trace from reset (`pc = 0`) through Comb, SafeGCD, and Phase 5 (`0x06fa`). -/
noncomputable def c1FullTrace (rs : List (BitVec 32))
    (ymx21 y2Init x2Init m0Lo21 gLo21 : List (BitVec 32)) (iters : List C1IterInputs)
    (zf : List (BitVec 32)) (sgMats : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32))
    (zInv : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let comb := c1CombToPhase4 rs ymx21 y2Init x2Init m0Lo21 gLo21 iters zf
  let sg := c1SgLoopRun c1Phase4FInitWords (zf ++ [0#32]) sgMats
  comb.1 ++ sg.1 ++ c1Phase5Trace zInv (feMulWords comb.2 zInv)

/-! ## 2. Compressed IO, Communication Trace, Filtered PCs, and RTL-Cycle Splicing -/

theorem ioOfTrace_c1AddSubCt (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    ioOfTrace (c1AddSubCtTr neg loc rem) =
      ioOfTrace (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ loc rem) := by
  cases neg with
  | false =>
    simp only [c1AddSubCtTr, Bool.false_eq_true, ↓reduceIte, ioOfTrace_append, ioOfTrace_cons,
      ioOfTrace_nil, isCommOp, List.nil_append]
  | true =>
    simp only [c1AddSubCtTr, ↓reduceIte, ioOfTrace_append, ioOfTrace_cons, ioOfTrace_nil,
      isCommOp, Bool.false_eq_true, List.nil_append]
    rw [ioOfTrace_feSubBaFifo _ _ loc rem hl hr, ioOfTrace_feAddFifo _ _ loc rem hl hr]

theorem ioOfTrace_sgLimb0Reg : ioOfTrace sgLimb0RegTr = [] := by
  simp only [sgLimb0RegTr, ioOfTrace_pureOffs]

theorem ioOfTrace_sgUpdateFg (n : Nat) : ioOfTrace (sgUpdateFgTr n) = [] := by
  simp only [sgUpdateFgTr, ioOfTrace_pureOffs]

theorem ioOfTrace_sgUpdateFg8 : ioOfTrace sgUpdateFg8Tr = [] := by
  simp only [sgUpdateFg8Tr, ioOfTrace_cons, isCommOp, Bool.false_eq_true, ↓reduceIte,
    ioOfTrace_sgUpdateFg]

theorem traceCommKind_c1AddSubCt (n₁ n₂ : Bool) (a₁ b₁ a₂ b₂ : List (BitVec 32))
    (ha1 : a₁.length = 8) (hb1 : b₁.length = 8) (ha2 : a₂.length = 8) (hb2 : b₂.length = 8) :
    traceCommKind (c1AddSubCtTr n₁ a₁ b₁) = traceCommKind (c1AddSubCtTr n₂ a₂ b₂) := by
  have h1 : ∀ n a b, a.length = 8 → b.length = 8 →
      traceCommKind (c1AddSubCtTr n a b) =
        traceCommKind (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ a₂ b₂) := fun n a b ha hb => by
    cases n with
    | false =>
      simpa [c1AddSubCtTr, traceCommKind_append, traceCommKind, bioIoCommKind] using
        traceCommKind_feAddFifo ⟨0, by decide⟩ ⟨1, by decide⟩ a b a₂ b₂ ha hb ha2 hb2
    | true =>
      simpa [c1AddSubCtTr, traceCommKind_append, traceCommKind, bioIoCommKind] using
        traceCommKind_feSubBaFifo_eq_add ⟨0, by decide⟩ ⟨1, by decide⟩ a b a₂ b₂ ha hb ha2 hb2
  exact (h1 n₁ a₁ b₁ ha1 hb1).trans (h1 n₂ a₂ b₂ ha2 hb2).symm

theorem traceCommKind_c1MaddCore (c₁ c₂ : BitVec 32) (y₁ x₁ m₁ y₂ x₂ m₂ : List (BitVec 32))
    (hc1 : isC2TblCmd c₁) (hc2 : isC2TblCmd c₂)
    (hy1 : y₁.length = 8) (hx1 : x₁.length = 8) (hm1 : m₁.length = 8)
    (hy2 : y₂.length = 8) (hx2 : x₂.length = 8) (hm2 : m₂.length = 8) :
    traceCommKind (c1MaddCoreTr c₁ y₁ x₁ m₁) = traceCommKind (c1MaddCoreTr c₂ y₂ x₂ m₂) := by
  have hm11 : (feMulWords (c1AddSubCtOut c₁.msb y₁ x₁) (c1TblWords c₁)).length = 8 :=
    (feMulWords_spec _ _ (c1AddSubCtOut_length c₁.msb y₁ x₁ hy1 hx1) (c1TblWords_length c₁ hc1)).1
  have hm12 : (feMulWords (c1AddSubCtOut c₂.msb y₂ x₂) (c1TblWords c₂)).length = 8 :=
    (feMulWords_spec _ _ (c1AddSubCtOut_length c₂.msb y₂ x₂ hy2 hx2) (c1TblWords_length c₂ hc2)).1
  simp only [c1MaddCoreTr, traceCommKind_append]
  rw [traceCommKind_c1AddSubCt c₁.msb c₂.msb y₁ x₁ y₂ x₂ hy1 hx1 hy2 hx2,
    traceCommKind_c1AddSubCt c₁.msb c₂.msb _ m₁ _ m₂ hm11 hm1 hm12 hm2]

theorem c1MaddCoreTr_pcs_split (cmd : BitVec 32) (y x m0 : List (BitVec 32))
    (hcmd : isC2TblCmd cmd) (hy : y.length = 8) (hx : x.length = 8) (hm0 : m0.length = 8) :
    (c1MaddCoreTr cmd y x m0).map Prod.fst =
      [0x050a#32, 0x050c#32, 0x050e#32, 0x0510#32, 0x0512#32] ++
      c1AddSubCtPcs cmd.msb ++
      ([0x0514#32, 0x0516#32, 0x051a#32, 0x051e#32, 0x0520#32] ++
       (feMulMemTrace 1).map Prod.fst ++
       [0x0522#32, 0x0524#32, 0x0526#32, 0x0528#32]) ++
      c1AddSubCtPcs cmd.msb := by
  have hm1L : (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)).length = 8 :=
    (feMulWords_spec _ _ (c1AddSubCtOut_length cmd.msb y x hy hx) (c1TblWords_length cmd hcmd)).1
  simp only [c1MaddCoreTr, List.map_append, c1AddSubCtTr_pcs cmd.msb y x hy hx,
    c1AddSubCtTr_pcs cmd.msb _ m0 hm1L hm0, List.append_assoc]
  rfl

private theorem c1_0512_is_jal : (classifyRv32imcAt (imgOfCore 1) 0x0512#32).2 = .jal := by
  decide +kernel
private theorem c1_0528_is_jal : (classifyRv32imcAt (imgOfCore 1) 0x0528#32).2 = .jal := by
  decide +kernel

theorem c1MaddCoreTr_filtered_indep (c₁ c₂ : BitVec 32) (y₁ x₁ m₁ y₂ x₂ m₂ : List (BitVec 32))
    (hc1 : isC2TblCmd c₁) (hc2 : isC2TblCmd c₂)
    (hy1 : y₁.length = 8) (hx1 : x₁.length = 8) (hm1 : m₁.length = 8)
    (hy2 : y₂.length = 8) (hx2 : x₂.length = 8) (hm2 : m₂.length = 8) :
    ((c1MaddCoreTr c₁ y₁ x₁ m₁).map Prod.fst).filter (!isAddSubCtPc 1 ·) =
    ((c1MaddCoreTr c₂ y₂ x₂ m₂).map Prod.fst).filter (!isAddSubCtPc 1 ·) := by
  rw [c1MaddCoreTr_pcs_split c₁ y₁ x₁ m₁ hc1 hy1 hx1 hm1,
    c1MaddCoreTr_pcs_split c₂ y₂ x₂ m₂ hc2 hy2 hx2 hm2]
  simp only [List.filter_append, c1AddSubCt_filtered_pcs]

theorem ed3PicoCycles_c1MaddCore_splice (a b : List (BitVec 32))
    (cmd : BitVec 32) (y x m0 : List (BitVec 32))
    (hcmd : isC2TblCmd cmd) (hy : y.length = 8) (hx : x.length = 8) (hm0 : m0.length = 8)
    (pcLast : BitVec 32) (hLast : a.getLast? = some pcLast)
    (hJmp : (classifyRv32imcAt (imgOfCore 1) pcLast).2 = .jal ∨
            (classifyRv32imcAt (imgOfCore 1) pcLast).2 = .jalr) :
    ed3PicoCycles 1 (a ++ (c1MaddCoreTr cmd y x m0).map Prod.fst ++ b) =
      ed3PicoCycles 1 a +
      (ed3PicoCycles 1 [0x050a#32, 0x050c#32, 0x050e#32, 0x0510#32, 0x0512#32] + 467 +
       ed3PicoCycles 1
         ([0x0514#32, 0x0516#32, 0x051a#32, 0x051e#32, 0x0520#32] ++
          (feMulMemTrace 1).map Prod.fst ++
          [0x0522#32, 0x0524#32, 0x0526#32, 0x0528#32]) + 467) +
      ed3PicoCycles 1 b := by
  rw [c1MaddCoreTr_pcs_split cmd y x m0 hcmd hy hx hm0]
  let p1 : List (BitVec 32) := [0x050a#32, 0x050c#32, 0x050e#32, 0x0510#32, 0x0512#32]
  let p2 : List (BitVec 32) :=
    [0x0514#32, 0x0516#32, 0x051a#32, 0x051e#32, 0x0520#32] ++
    (feMulMemTrace 1).map Prod.fst ++
    [0x0522#32, 0x0524#32, 0x0526#32, 0x0528#32]
  have hp1Last : p1.getLast? = some 0x0512#32 := rfl
  have hp2Last : p2.getLast? = some 0x0528#32 := by
    dsimp only [p2]
    rw [List.getLast?_append]
    rfl
  rw [List.append_assoc, ed3PicoCycles_append_of_last_jump 1 a _ pcLast hLast hJmp]
  have hS1 : ed3PicoCycles 1 (p1 ++ c1AddSubCtPcs cmd.msb ++ (p2 ++ c1AddSubCtPcs cmd.msb ++ b)) =
      ed3PicoCycles 1 p1 + 467 + ed3PicoCycles 1 (p2 ++ c1AddSubCtPcs cmd.msb ++ b) :=
    ed3PicoCycles_c1AddSubCt_splice p1 _ cmd.msb 0x0512#32 hp1Last (.inl c1_0512_is_jal)
  have hS2 : ed3PicoCycles 1 (p2 ++ c1AddSubCtPcs cmd.msb ++ b) =
      ed3PicoCycles 1 p2 + 467 + ed3PicoCycles 1 b :=
    ed3PicoCycles_c1AddSubCt_splice p2 b cmd.msb 0x0528#32 hp2Last (.inl c1_0528_is_jal)
  have hReassoc :
      p1 ++ c1AddSubCtPcs cmd.msb ++ p2 ++ c1AddSubCtPcs cmd.msb ++ b =
      p1 ++ c1AddSubCtPcs cmd.msb ++ (p2 ++ c1AddSubCtPcs cmd.msb ++ b) := by
    simp [List.append_assoc]
  rw [hReassoc, hS1, hS2]
  simp only [Nat.add_assoc]
  rfl

end

/-! ## 3. Reflective Decode Certificates for Core 1 `.Lc1_sg_loop` -/

private noncomputable abbrev c1SgLoadBlk : List (Nat × MiniOp × Nat) :=
  [(0x068a, .lw .x5 .x2 80, 2),
   (0x068c, .lw .x6 .x2 116, 2),
   (0x068e, .lw .x7 .x2 84, 2),
   (0x0690, .lw .x10 .x2 120, 2)]

private noncomputable abbrev c1SgPopDecBlk : List (Nat × MiniOp × Nat) :=
  [(0x0692, .fifoPop .x8 ⟨1, by decide⟩, 2),
   (0x0694, .fifoPop .x9 ⟨1, by decide⟩, 2),
   (0x0696, .fifoPop .x27 ⟨1, by decide⟩, 2),
   (0x0698, .fifoPop .x12 ⟨1, by decide⟩, 2),
   (0x069a, .imm .addi .x26 .x26 (-1), 2)]

private noncomputable abbrev c1SgMid1Blk : List (Nat × MiniOp × Nat) :=
  [(0x06a2, .fifoPush ⟨2, by decide⟩ .x13, 2),
   (0x06a4, .sw .x8 .x2 152, 2),
   (0x06a6, .sw .x9 .x2 156, 2),
   (0x06a8, .bin .add .x8 .x0 .x27, 2),
   (0x06aa, .bin .add .x9 .x0 .x12, 2)]

private noncomputable abbrev c1SgMid2Blk : List (Nat × MiniOp × Nat) :=
  [(0x06ae, .fifoPush ⟨2, by decide⟩ .x13, 2),
   (0x06b0, .sw .x12 .x2 40, 2),
   (0x06b2, .lw .x8 .x2 152, 2),
   (0x06b4, .lw .x9 .x2 156, 2),
   (0x06b6, .bin .add .x10 .x0 .x2, 2)]

private noncomputable abbrev c1SgMid3Blk : List (Nat × MiniOp × Nat) :=
  [(0x06ba, .bin .add .x8 .x0 .x27, 2),
   (0x06bc, .lw .x9 .x2 40, 2),
   (0x06be, .imm .addi .x10 .x2 116, 2)]

private noncomputable abbrev c1SgLastPreBlk : List (Nat × MiniOp × Nat) :=
  [(0x06d6, .imm .addi .x6 .x0 2, 2),
   (0x06d8, .bin .add .x10 .x0 .x2, 2)]

private noncomputable abbrev c1SgLastPushBlk : List (Nat × MiniOp × Nat) :=
  [(0x06dc, .fifoPush ⟨0, by decide⟩ .x15, 2)]

private theorem dec_c1SgLoad : decodeSLBlock 1 0x068a 4 = some c1SgLoadBlk := by decide +kernel
private theorem dec_c1SgPopDec : decodeSLBlock 1 0x0692 5 = some c1SgPopDecBlk := by decide +kernel
private theorem chk_c1SgBeqz : checkBranchAt 1 0x069c 0 .x26 .x0 58 4 = true := by decide +kernel
private theorem chk_c1SgLimb1 : checkJalAt 1 0x06a0 .x1 (-656) 2 = true := by decide +kernel
private theorem dec_c1SgMid1 : decodeSLBlock 1 0x06a2 5 = some c1SgMid1Blk := by decide +kernel
private theorem chk_c1SgLimb2 : checkJalAt 1 0x06ac .x1 (-668) 2 = true := by decide +kernel
private theorem dec_c1SgMid2 : decodeSLBlock 1 0x06ae 5 = some c1SgMid2Blk := by decide +kernel
private theorem chk_c1SgFg1 : checkJalAt 1 0x06b8 .x1 (-634) 2 = true := by decide +kernel
private theorem dec_c1SgMid3 : decodeSLBlock 1 0x06ba 3 = some c1SgMid3Blk := by decide +kernel
private theorem chk_c1SgFg2 : checkJalAt 1 0x06c0 .x1 (-642) 2 = true := by decide +kernel
private theorem dec_c1SgLastPre : decodeSLBlock 1 0x06d6 2 = some c1SgLastPreBlk := by
  decide +kernel
private theorem chk_c1SgLastCall : checkJalAt 1 0x06da .x1 (-666) 2 = true := by decide +kernel
private theorem dec_c1SgLastPush : decodeSLBlock 1 0x06dc 1 = some c1SgLastPushBlk := by
  decide +kernel

private theorem readWords_eq_of_pointwise1d (m1 m2 : Imem) (base : BitVec 32) (n : Nat)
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
      exact ih (b + 4#32) (by omega) (by omega) fun w hlo hhi => heq w (by omega) (by omega)
  exact hAux n base hAl hFit hEq

private theorem readWords_take3_of_9 (m : Imem) (base : BitVec 32) (ws : List (BitVec 32))
    (h : readWords m base 9 = ws) : readWords m base 3 = ws.take 3 := by
  rw [← h]
  rfl

private theorem readWord_at_of_readWords9 (m : Imem) (base : BitVec 32) (ws : List (BitVec 32))
    (h : readWords m base 9 = ws) :
    m.readWord (base.extractLsb' 2 10) = ws.getD 0 0#32 ∧
    m.readWord ((base + 4#32).extractLsb' 2 10) = ws.getD 1 0#32 := by
  rw [← h]
  simp [readWords]

private theorem sgUpdateFg_length (u v : BitVec 32) (f g : List (BitVec 32))
    (hf : f.length = 9) (hg : g.length = 9) :
    (sgUpdateFg u v f g).length = 9 := by
  match f, hf, g, hg with
  | [_, _, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _, _], _ =>
    simp [sgUpdateFg, sgFgLoop]

private theorem sgUpdateFg3_length (u v : BitVec 32) (f g : List (BitVec 32))
    (hf : f.length = 3) (hg : g.length = 3) :
    (sgUpdateFg u v f g).length = 3 := by
  match f, hf, g, hg with
  | [_, _, _], _, [_, _, _], _ =>
    simp [sgUpdateFg, sgFgLoop]

private theorem c1_sg_head_exec (st : BioCoreState) (im : Imem) (f g : List (BitVec 32))
    (u v q r : BitVec 32) (cnt : Nat) (hCnt1 : 1 ≤ cnt) (hCnt20 : cnt ≤ 20)
    (hrdF : readWords im 0x0f90#32 9 = f) (hrdG : readWords im 0x0fb4#32 9 = g)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x068a#32) (hx2 : st.regs.X2 = 0x0f40#32)
    (hx26 : st.gpioMask = BitVec.ofNat 32 cnt) :
    CoreIoExec (activeCoreId 1)
      (pureOffsTrace 0 [0x068a, 0x068c, 0x068e, 0x0690] ++
       [(0x0692#32, .fifoPop ⟨1, by decide⟩ u), (0x0694#32, .fifoPop ⟨1, by decide⟩ v),
        (0x0696#32, .fifoPop ⟨1, by decide⟩ q), (0x0698#32, .fifoPop ⟨1, by decide⟩ r),
        (0x069a#32, .pure), (0x069c#32, .pure)])
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im ∧ coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if cnt = 1 then 0x06d6#32 else 0x06a0#32) ∧ s.regs.X2 = 0x0f40#32 ∧
        s.regs.X5 = f.getD 0 0#32 ∧ s.regs.X6 = g.getD 0 0#32 ∧
        s.regs.X7 = f.getD 1 0#32 ∧ s.regs.X10 = g.getD 1 0#32 ∧
        s.regs.X8 = u ∧ s.regs.X9 = v ∧ s.regs.X12 = r ∧
        s.gpioMask = BitVec.ofNat 32 (cnt - 1) ∧ s.eventMask = q) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2 hx26
  subst tr; subst pwb; subst pc0; subst r2; subst hx26
  let st0 : BioCoreState :=
    ⟨0x068a#32, ⟨r1, 0x0f40#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     BitVec.ofNat 32 cnt, r27, false, none⟩
  have hTr :
      pureOffsTrace 0 [0x068a, 0x068c, 0x068e, 0x0690] ++
        [(0x0692#32, .fifoPop ⟨1, by decide⟩ u), (0x0694#32, .fifoPop ⟨1, by decide⟩ v),
         (0x0696#32, .fifoPop ⟨1, by decide⟩ q), (0x0698#32, .fifoPop ⟨1, by decide⟩ r),
         (0x069a#32, .pure), (0x069c#32, .pure)] =
      pureOffsTrace 0 [0x068a, 0x068c, 0x068e, 0x0690] ++
      ([(0x0692#32, .fifoPop ⟨1, by decide⟩ u), (0x0694#32, .fifoPop ⟨1, by decide⟩ v),
        (0x0696#32, .fifoPop ⟨1, by decide⟩ q), (0x0698#32, .fifoPop ⟨1, by decide⟩ r),
        (0x069a#32, .pure)] ++ [(0x069c#32, .pure)]) := by
    simp only [List.cons_append, List.nil_append]
  rw [hTr]
  obtain ⟨hf0, hf1⟩ := readWord_at_of_readWords9 im 0x0f90#32 f hrdF
  obtain ⟨hg0, hg1⟩ := readWord_at_of_readWords9 im 0x0fb4#32 g hrdG
  have hLd := coreIoExec_of_slBlock 1 0x068a 4 c1SgLoadBlk st0 im [] dec_c1SgLoad
    hload rfl rfl rfl (by
      dsimp [st0, c1SgLoadBlk, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
        ⟨by decide, by decide⟩, trivial⟩)
  dsimp only [st0, c1SgLoadBlk, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLd
  simp only [show (80 : Int64).toBitVec.setWidth 32 = 80#32 by decide,
    show (116 : Int64).toBitVec.setWidth 32 = 116#32 by decide,
    show (84 : Int64).toBitVec.setWidth 32 = 84#32 by decide,
    show (120 : Int64).toBitVec.setWidth 32 = 120#32 by decide,
    show (0x0f40#32 : BitVec 32) + 80#32 = 0x0f90#32 by decide,
    show (0x0f40#32 : BitVec 32) + 116#32 = 0x0fb4#32 by decide,
    show (0x0f40#32 : BitVec 32) + 84#32 = 0x0f90#32 + 4#32 by decide,
    show (0x0f40#32 : BitVec 32) + 120#32 = 0x0fb4#32 + 4#32 by decide,
    hf0, hf1, hg0, hg1,
    show (0x068a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0692#32 by decide] at hLd
  refine hLd.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
  subst m1; subst hs1
  let st1 : BioCoreState :=
    ⟨0x0692#32, ⟨r1, 0x0f40#32, r3, r4, f.getD 0 0#32, g.getD 0 0#32, f.getD 1 0#32, r8, r9,
      g.getD 1 0#32, r11, r12, r13, r14, r15⟩, BitVec.ofNat 32 cnt, r27, false, none⟩
  have hPop := coreIoExec_of_slBlock 1 0x0692 5 c1SgPopDecBlk st1 im [u, v, q, r] dec_c1SgPopDec
    hld1 rfl rfl rfl (by dsimp [st1, c1SgPopDecBlk, SLBlockPre, MiniPre, execMini]; simp)
  dsimp only [st1, c1SgPopDecBlk, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPop
  have hCntDec : BitVec.ofNat 32 cnt + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (cnt - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [hCntDec, List.headD, List.tail,
    show (0x0692#32 : BitVec 32) + 2#32 = 0x0694#32 by decide,
    show (0x0694#32 : BitVec 32) + 2#32 = 0x0696#32 by decide,
    show (0x0696#32 : BitVec 32) + 2#32 = 0x0698#32 by decide,
    show (0x0698#32 : BitVec 32) + 2#32 = 0x069a#32 by decide,
    show (0x069a#32 : BitVec 32) + 2#32 = 0x069c#32 by decide] at hPop
  refine hPop.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2; subst hs2
  let st2 : BioCoreState :=
    ⟨0x069c#32, ⟨r1, 0x0f40#32, r3, r4, f.getD 0 0#32, g.getD 0 0#32, f.getD 1 0#32, u, v,
      g.getD 1 0#32, r11, r, r13, r14, r15⟩, BitVec.ofNat 32 (cnt - 1), q, false, none⟩
  have hBr := coreIoExec_branch 1 0x069c 0 .x26 .x0 58 4 0x06d6#32 0x06a0#32 st2 im
    chk_c1SgBeqz (by decide) (by decide) hld2 rfl rfl rfl
  refine hBr.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hTak : branchTaken 0 (X25519_1Bio.getSReg st2 .x26) (X25519_1Bio.getSReg st2 .x0) =
      decide (cnt = 1) := by
    dsimp [st2, branchTaken, X25519_1Bio.getSReg, BioRegs.get]
    by_cases h1 : cnt = 1
    · subst h1; decide
    · simp only [h1, decide_false, beq_eq_false_iff_ne]
      intro hz; have := congrArg BitVec.toNat hz; simp at this; omega
  have hpc3 : s3.pc = if cnt = 1 then 0x06d6#32 else 0x06a0#32 := by
    rw [hs3, hTak]; by_cases h1 : cnt = 1 <;> simp [h1]
  exact ⟨rfl, hld3, hnt3, hnp3, hpc3, by rw [hs3], by rw [hs3], by rw [hs3], by rw [hs3],
    by rw [hs3], by rw [hs3], by rw [hs3], by rw [hs3], by rw [hs3], by rw [hs3]⟩

/-! ## 4. Core 1 SafeGCD Loop & Full End-to-End Execution Proofs -/

public section

/-- Core 1 SafeGCD loop (`0x068a -> 0x06de`) over `mats` (`1 ≤ mats.length ≤ 20`). -/
theorem c1_sg_loop_exec (mats : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32))
    (f g : List (BitVec 32)) (st : BioCoreState) (im : Imem)
    (hm1 : 1 ≤ mats.length) (hm20 : mats.length ≤ 20)
    (hfLen : f.length = 9) (hgLen : g.length = 9)
    (hrdF : readWords im 0x0f90#32 9 = f) (hrdG : readWords im 0x0fb4#32 9 = g)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x068a#32) (hx2 : st.regs.X2 = 0x0f40#32)
    (hx26 : st.gpioMask = BitVec.ofNat 32 mats.length) :
    let res := c1SgLoopRun f g mats
    CoreIoExec (activeCoreId 1) res.1
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = readWords im 0x0f70#32 8 ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x06de#32 ∧ s.regs.X2 = 0x0f40#32) := by
  induction mats generalizing f g st im with
  | nil => simp at hm1
  | cons mat rest ih =>
    rcases mat with ⟨u, v, q, r⟩
    cases rest with
    | nil =>
      dsimp only [c1SgLoopRun]
      let fSign := (sgUpdateFg u v (f.take 3) (g.take 3)).getLastD 0#32
      have hTr : c1SgRoundLastTrace u v q r fSign =
          (pureOffsTrace 0 [0x068a, 0x068c, 0x068e, 0x0690] ++
           [(0x0692#32, .fifoPop ⟨1, by decide⟩ u), (0x0694#32, .fifoPop ⟨1, by decide⟩ v),
            (0x0696#32, .fifoPop ⟨1, by decide⟩ q), (0x0698#32, .fifoPop ⟨1, by decide⟩ r),
            (0x069a#32, .pure), (0x069c#32, .pure)]) ++
          ([(0x06d6#32, .pure), (0x06d8#32, .pure)] ++
           ([(0x06da#32, .pure)] ++
            (sgUpdateFgTr 2 ++ [(0x06dc#32, .fifoPush ⟨0, by decide⟩ fSign)]))) := by
        simp only [c1SgRoundLastTrace, List.cons_append, List.nil_append, List.append_assoc]
      rw [hTr]
      have hHd := c1_sg_head_exec st im f g u v q r 1 (by omega) (by omega) hrdF hrdG
        hload hnt hnp hpc hx2 hx26
      refine hHd.bind fun s1 m1
          ⟨hm1', hld1, hnt1, hnp1, hpc1, hx2_1, _, _, _, _, hx8_1, hx9_1, _, _, _⟩ => ?_
      subst m1
      simp only [↓reduceIte] at hpc1
      rcases s1 with ⟨pc1, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
        a26, a27, tr1, pwb1⟩
      dsimp only at hnt1 hnp1 hpc1 hx2_1 hx8_1 hx9_1
      subst tr1; subst pwb1; subst hpc1; subst a2; subst a8; subst a9
      let st1 : BioCoreState :=
        ⟨0x06d6#32, ⟨a1, 0x0f40#32, a3, a4, a5, a6, a7, u, v, a10, a11, a12, a13, a14, a15⟩,
         a26, a27, false, none⟩
      have hPre := coreIoExec_of_slBlock 1 0x06d6 2 c1SgLastPreBlk st1 im [] dec_c1SgLastPre
        hld1 rfl rfl rfl (by
          dsimp [st1, c1SgLastPreBlk, SLBlockPre, MiniPre, execMini]
          exact ⟨trivial,
          trivial, trivial⟩)
      dsimp only [st1, c1SgLastPreBlk, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
      simp only [show (2 : Int64).toBitVec.setWidth 32 = 2#32 by decide, BitVec.zero_add,
        show (0x06d6#32 : BitVec 32) + 2#32 + 2#32 = 0x06da#32 by decide] at hPre
      refine hPre.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
      subst m2; subst hs2
      let st2 : BioCoreState :=
        ⟨0x06da#32, ⟨a1, 0x0f40#32, a3, a4, a5, 2#32, a7, u, v, 0x0f40#32, a11, a12, a13, a14, a15⟩,
         a26, a27, false, none⟩
      have hCall := coreIoExec_jal 1 0x06da .x1 (-666) 2 0x06dc#32 0x0440#32 st2 im
        chk_c1SgLastCall (by decide) (by decide) hld2 rfl rfl rfl
      dsimp only [st2, X25519_1Bio.setSReg, BioRegs.set] at hCall
      refine hCall.bind fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
      subst m3; subst hs3
      let st3 : BioCoreState :=
        ⟨0x0440#32, ⟨0x06dc#32, 0x0f40#32, a3, a4, a5, 2#32, a7, u, v, 0x0f40#32, a11, a12, a13,
          a14, a15⟩, a26, a27, false, none⟩
      have hFg := sg_update_fg_exec st3 im 2 (f.take 3) (g.take 3) (by decide) (by decide)
        (by simp [hfLen]) (by simp [hgLen]) hld3 rfl rfl rfl rfl
        ⟨by dsimp [st3]; decide, by dsimp [st3], by dsimp [st3]; decide⟩
        ⟨by dsimp [st3], by dsimp [st3]; decide⟩
        ⟨by dsimp [st3], by dsimp [st3]; decide⟩
        (.inr (.inl (by dsimp [st3]; decide)))
        (.inr (.inl (by dsimp [st3]; decide)))
        (readWords_take3_of_9 im 0x0f90#32 f hrdF)
        (readWords_take3_of_9 im 0x0fb4#32 g hrdG)
      dsimp only [st3] at hFg
      refine hFg.bind fun s4 m4 ⟨hm4, hld4, hnt4, hnp4, hpc4, _, hx2_4, _, _, hx15_4, _, _⟩ => ?_
      have hpc4' : s4.pc = 0x06dc#32 := by rw [hpc4]; decide
      rcases s4 with ⟨pc4, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
        b26, b27, tr4, pwb4⟩
      dsimp only at hnt4 hnp4 hpc4' hx2_4 hx15_4
      subst tr4; subst pwb4; subst hpc4'; subst b2; subst hx15_4
      let st4 : BioCoreState :=
        ⟨0x06dc#32, ⟨b1, 0x0f40#32, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, fSign⟩,
         b26, b27, false, none⟩
      have hPush := coreIoExec_of_slBlock 1 0x06dc 1 c1SgLastPushBlk st4 m4 [] dec_c1SgLastPush
        hld4 rfl rfl rfl (by
          dsimp [st4, c1SgLastPushBlk, SLBlockPre, MiniPre, execMini]
          exact ⟨trivial,
          trivial⟩)
      dsimp only [st4, c1SgLastPushBlk, evalSLBlock, execMini, X25519_1Bio.getSReg, BioRegs.get]
        at hPush
      simp only [show (0x06dc#32 : BitVec 32) + 2#32 = 0x06de#32 by decide] at hPush
      refine hPush.conseq (fun _ _ h => h) fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
      subst m5
      have hLen3 : (sgUpdateFg u v (f.take 3) (g.take 3)).length = 3 :=
        sgUpdateFg3_length u v _ _ (by simp [hfLen]) (by simp [hgLen])
      have hAg4 : imemAgreeOutside im m4 (0x0f40 / 4) (0x0f40 / 4 + 3) := by
        rw [hm4]; exact imemAgreeOutside_writeWords (by decide) (by decide)
          (by rw [hLen3]; decide) (by rw [hLen3]; decide)
      have hrdY : readWords m4 0x0f70#32 8 = readWords im 0x0f70#32 8 :=
        readWords_eq_of_pointwise1d im m4 0x0f70#32 8 (by decide) (by decide) fun w hlo hhi =>
          hAg4 w (.inr (by
            have h70 : (0x0f70#32 : BitVec 32).toNat = 0x0f70 := by decide
            rw [h70] at hlo hhi; omega))
      exact ⟨hrdY, hld5, hnt5, hnp5, by rw [hs5], by rw [hs5]⟩
    | cons m2 rest2 =>
      dsimp only [c1SgLoopRun]
      let f0' := sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
      let g0' := sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
      let f' := sgUpdateFg u v f g
      let g' := sgUpdateFg q r f g
      have hTr :
          c1SgRoundContTrace u v q r f0' g0' ++ (c1SgLoopRun f' g' (m2 :: rest2)).1 =
          (pureOffsTrace 0 [0x068a, 0x068c, 0x068e, 0x0690] ++
           [(0x0692#32, .fifoPop ⟨1, by decide⟩ u), (0x0694#32, .fifoPop ⟨1, by decide⟩ v),
            (0x0696#32, .fifoPop ⟨1, by decide⟩ q), (0x0698#32, .fifoPop ⟨1, by decide⟩ r),
            (0x069a#32, .pure), (0x069c#32, .pure)]) ++
          ([(0x06a0#32, .pure)] ++
           (sgLimb0RegTr ++
            ([(0x06a2#32, .fifoPush ⟨2, by decide⟩ f0'),
              (0x06a4#32, .pure), (0x06a6#32, .pure), (0x06a8#32, .pure), (0x06aa#32, .pure)] ++
             ([(0x06ac#32, .pure)] ++
              (sgLimb0RegTr ++
               ([(0x06ae#32, .fifoPush ⟨2, by decide⟩ g0'),
                 (0x06b0#32, .pure), (0x06b2#32, .pure), (0x06b4#32, .pure), (0x06b6#32, .pure)] ++
                ([(0x06b8#32, .pure)] ++
                 (sgUpdateFg8Tr ++
                  (pureOffsTrace 0 [0x06ba, 0x06bc, 0x06be] ++
                   ([(0x06c0#32, .pure)] ++
                    (sgUpdateFg8Tr ++
                     (c1SgCpyTrace ++ (c1SgLoopRun f' g' (m2 :: rest2)).1)))))))))))) := by
        simp only [c1SgRoundContTrace, pureOffsTrace, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.append_assoc, Nat.zero_add]
      rw [hTr]
      have hL1 : ((u, v, q, r) :: m2 :: rest2).length = rest2.length + 2 := rfl
      have hL2 : (m2 :: rest2).length = rest2.length + 1 := rfl
      have hHd := c1_sg_head_exec st im f g u v q r (rest2.length + 2) (by omega)
        (by rw [hL1] at hm20; omega) hrdF hrdG hload hnt hnp hpc hx2
        (by rw [hL1] at hx26; exact hx26)
      refine hHd.bind fun s1 m1
          ⟨hm1', hld1, hnt1, hnp1, hpc1, hx2_1, hx5_1, hx6_1, hx7_1, hx10_1, hx8_1, hx9_1,
           hx12_1, hx26_1, hx27_1⟩ => ?_
      subst m1
      have hNe1 : rest2.length + 2 ≠ 1 := by omega
      simp only [hNe1, ↓reduceIte] at hpc1
      rcases s1 with ⟨pc1, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
        a26, a27, tr1, pwb1⟩
      dsimp only at hnt1 hnp1 hpc1 hx2_1 hx5_1 hx6_1 hx7_1 hx10_1 hx8_1 hx9_1 hx12_1 hx26_1 hx27_1
      subst tr1; subst pwb1; subst hpc1; subst a2; subst a5; subst a6; subst a7
      subst a10; subst a8; subst a9; subst a12; subst a26; subst a27
      let st1 : BioCoreState :=
        ⟨0x06a0#32, ⟨a1, 0x0f40#32, a3, a4, f.getD 0 0#32, g.getD 0 0#32, f.getD 1 0#32, u, v,
          g.getD 1 0#32, a11, r, a13, a14, a15⟩, BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hCallL1 := coreIoExec_jal 1 0x06a0 .x1 (-656) 2 0x06a2#32 0x0410#32 st1 im
        chk_c1SgLimb1 (by decide) (by decide) hld1 rfl rfl rfl
      dsimp only [st1, X25519_1Bio.setSReg, BioRegs.set] at hCallL1
      refine hCallL1.bind fun s2 m2' ⟨hs2, hm2', hld2, _, _⟩ => ?_
      subst m2'; subst hs2
      let st2 : BioCoreState :=
        ⟨0x0410#32,
          ⟨0x06a2#32, 0x0f40#32, a3, a4, f.getD 0 0#32, g.getD 0 0#32, f.getD 1 0#32, u, v,
          g.getD 1 0#32, a11, r, a13, a14, a15⟩, BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hLimb1 := sg_limb0_reg_exec st2 im hld2 rfl rfl rfl
      dsimp only [st2] at hLimb1
      refine hLimb1.bind fun s3 m3
          ⟨hm3, hld3, hnt3, hnp3, hpc3, _, hx2_3, hx5_3, hx6_3, hx7_3, hx8_3, hx9_3, hx10_3, _,
           hx12_3, hx13_3, hx26_3, hx27_3⟩ => ?_
      subst m3
      have hpc3' : s3.pc = 0x06a2#32 := by rw [hpc3]; decide
      rcases s3 with ⟨pc3, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
        b26, b27, tr3, pwb3⟩
      dsimp only at hnt3 hnp3 hpc3' hx2_3 hx5_3 hx6_3 hx7_3 hx8_3 hx9_3 hx10_3
      dsimp only at hx12_3 hx13_3 hx26_3 hx27_3
      subst tr3; subst pwb3; subst hpc3'; subst b2; subst b5; subst b6; subst b7
      subst b8; subst b9; subst b10; subst b12; subst b13; subst b26; subst b27
      let st3 : BioCoreState :=
        ⟨0x06a2#32, ⟨b1, 0x0f40#32, b3, b4, f.getD 0 0#32, g.getD 0 0#32, f.getD 1 0#32, u, v,
          g.getD 1 0#32, b11, r, f0', b14, b15⟩, BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hMid1 := coreIoExec_of_slBlock 1 0x06a2 5 c1SgMid1Blk st3 im [] dec_c1SgMid1
        hld3 rfl rfl rfl (by
          dsimp [st3, c1SgMid1Blk, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
            X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
          exact ⟨trivial, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
            trivial, trivial, trivial⟩)
      dsimp only [st3, c1SgMid1Blk, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMid1
      simp only [show (152 : Int64).toBitVec.setWidth 32 = 152#32 by decide,
        show (156 : Int64).toBitVec.setWidth 32 = 156#32 by decide,
        show (0x0f40#32 : BitVec 32) + 152#32 = 0x0fd8#32 by decide,
        show (0x0f40#32 : BitVec 32) + 156#32 = 0x0fdc#32 by decide, BitVec.zero_add,
        show (0x06a2#32 : BitVec 32) + 2#32 = 0x06a4#32 by decide,
        show (0x06a4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x06ac#32 by decide] at hMid1
      refine hMid1.bind fun s4 m4 ⟨hs4, hm4, hld4, _, _⟩ => ?_
      subst hs4; subst hm4
      let im4 := (im.writeWord ((0x0fd8#32 : BitVec 32).extractLsb' 2 10) u).writeWord
        ((0x0fdc#32 : BitVec 32).extractLsb' 2 10) v
      let st4 : BioCoreState :=
        ⟨0x06ac#32, ⟨b1, 0x0f40#32, b3, b4, f.getD 0 0#32, g.getD 0 0#32, f.getD 1 0#32, q, r,
          g.getD 1 0#32, b11, r, f0', b14, b15⟩, BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hCallL2 := coreIoExec_jal 1 0x06ac .x1 (-668) 2 0x06ae#32 0x0410#32 st4 im4
        chk_c1SgLimb2 (by decide) (by decide) hld4 rfl rfl rfl
      dsimp only [st4, X25519_1Bio.setSReg, BioRegs.set] at hCallL2
      refine hCallL2.bind fun s5 m5 ⟨hs5, hm5, hld5, _, _⟩ => ?_
      subst m5; subst hs5
      let st5 : BioCoreState :=
        ⟨0x0410#32,
          ⟨0x06ae#32, 0x0f40#32, b3, b4, f.getD 0 0#32, g.getD 0 0#32, f.getD 1 0#32, q, r,
          g.getD 1 0#32, b11, r, f0', b14, b15⟩, BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hLimb2 := sg_limb0_reg_exec st5 im4 hld5 rfl rfl rfl
      dsimp only [st5] at hLimb2
      refine hLimb2.bind fun s6 m6
          ⟨hm6, hld6, hnt6, hnp6, hpc6, _, hx2_6, _, _, _, _, _, _, _, hx12_6, hx13_6,
           hx26_6, hx27_6⟩ => ?_
      subst m6
      have hpc6' : s6.pc = 0x06ae#32 := by rw [hpc6]; decide
      rcases s6 with ⟨pc6, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩,
        c26, c27, tr6, pwb6⟩
      dsimp only at hnt6 hnp6 hpc6' hx2_6 hx12_6 hx13_6 hx26_6 hx27_6
      subst tr6; subst pwb6; subst hpc6'; subst c2; subst c12; subst c13
      subst c26; subst c27
      let st6 : BioCoreState :=
        ⟨0x06ae#32, ⟨c1, 0x0f40#32, c3, c4, c5, c6, c7, c8, c9, c10, c11, r, g0', c14, c15⟩,
         BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hMid2 := coreIoExec_of_slBlock 1 0x06ae 5 c1SgMid2Blk st6 im4 [] dec_c1SgMid2
        hld6 rfl rfl rfl (by
          dsimp [st6, c1SgMid2Blk, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
            X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
          exact ⟨trivial, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩,
            ⟨by decide, by decide⟩, trivial, trivial⟩)
      dsimp only [st6, c1SgMid2Blk, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMid2
      have hU7 : (im4.writeWord ((0x0f68#32 : BitVec 32).extractLsb' 2 10) r).readWord
          ((0x0fd8#32 : BitVec 32).extractLsb' 2 10) = u := by
        dsimp only [im4]
        rw [WordMem.readWord_writeWord_ne _ (by decide),
          WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
      have hV7 : (im4.writeWord ((0x0f68#32 : BitVec 32).extractLsb' 2 10) r).readWord
          ((0x0fdc#32 : BitVec 32).extractLsb' 2 10) = v := by
        dsimp only [im4]
        rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
      simp only [show (40 : Int64).toBitVec.setWidth 32 = 40#32 by decide,
        show (152 : Int64).toBitVec.setWidth 32 = 152#32 by decide,
        show (156 : Int64).toBitVec.setWidth 32 = 156#32 by decide,
        show (0x0f40#32 : BitVec 32) + 40#32 = 0x0f68#32 by decide,
        show (0x0f40#32 : BitVec 32) + 152#32 = 0x0fd8#32 by decide,
        show (0x0f40#32 : BitVec 32) + 156#32 = 0x0fdc#32 by decide, hU7, hV7, BitVec.zero_add,
        show (0x06ae#32 : BitVec 32) + 2#32 = 0x06b0#32 by decide,
        show (0x06b0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x06b8#32 by decide] at hMid2
      refine hMid2.bind fun s7 m7 ⟨hs7, hm7, hld7, _, _⟩ => ?_
      subst hs7; subst hm7
      let im7 := im4.writeWord ((0x0f68#32 : BitVec 32).extractLsb' 2 10) r
      let st7 : BioCoreState :=
        ⟨0x06b8#32, ⟨c1, 0x0f40#32, c3, c4, c5, c6, c7, u, v, 0x0f40#32, c11, r, g0', c14, c15⟩,
         BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hIm7Eq : ∀ w : BitVec 10, w.toNat ≠ 0x0f68 / 4 → w.toNat ≠ 0x0fd8 / 4 →
          w.toNat ≠ 0x0fdc / 4 → im7.readWord w = im.readWord w := fun w h1 h2 h3 => by
        dsimp only [im7, im4]
        rw [WordMem.readWord_writeWord_ne _ (fun h => h1 (by
            have := congrArg BitVec.toNat h; simp [BitVec.extractLsb'] at this; omega)),
          WordMem.readWord_writeWord_ne _ (fun h => h3 (by
            have := congrArg BitVec.toNat h; simp [BitVec.extractLsb'] at this; omega)),
          WordMem.readWord_writeWord_ne _ (fun h => h2 (by
            have := congrArg BitVec.toNat h; simp [BitVec.extractLsb'] at this; omega))]
      have hrdF7 : readWords im7 0x0f90#32 9 = f := by
        rw [← hrdF]
        exact readWords_eq_of_pointwise1d im im7 0x0f90#32 9 (by decide) (by decide)
          fun w hlo hhi => by
          have h90 : (0x0f90#32 : BitVec 32).toNat = 0x0f90 := by decide
          rw [h90] at hlo hhi
          exact hIm7Eq w (by omega) (by omega) (by omega)
      have hrdG7 : readWords im7 0x0fb4#32 9 = g := by
        rw [← hrdG]
        exact readWords_eq_of_pointwise1d im im7 0x0fb4#32 9 (by decide) (by decide)
          fun w hlo hhi => by
          have hb4 : (0x0fb4#32 : BitVec 32).toNat = 0x0fb4 := by decide
          rw [hb4] at hlo hhi
          exact hIm7Eq w (by omega) (by omega) (by omega)
      have hCallFg1 := coreIoExec_jal 1 0x06b8 .x1 (-634) 2 0x06ba#32 0x043e#32 st7 im7
        chk_c1SgFg1 (by decide) (by decide) hld7 rfl rfl rfl
      dsimp only [st7, X25519_1Bio.setSReg, BioRegs.set] at hCallFg1
      refine hCallFg1.bind fun s8 m8 ⟨hs8, hm8, hld8, _, _⟩ => ?_
      subst m8; subst hs8
      let st8 : BioCoreState :=
        ⟨0x043e#32, ⟨0x06ba#32, 0x0f40#32, c3, c4, c5, c6, c7, u, v, 0x0f40#32, c11, r, g0', c14,
          c15⟩, BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hFg1 := sg_update_fg8_exec st8 im7 f g hfLen hgLen hld8 rfl rfl rfl
        ⟨by dsimp [st8]; decide, by dsimp [st8], by dsimp [st8]; decide⟩
        ⟨by dsimp [st8], by dsimp [st8]; decide⟩
        ⟨by dsimp [st8], by dsimp [st8]; decide⟩
        (.inr (.inl (by dsimp [st8]; decide))) (.inr (.inl (by dsimp [st8]; decide)))
        hrdF7 hrdG7
      dsimp only [st8] at hFg1
      refine hFg1.bind fun s9 m9
        ⟨hm9, hld9, hnt9, hnp9, hpc9, _, hx2_9, _, _, _, hx26_9, hx27_9⟩ => ?_
      have hpc9' : s9.pc = 0x06ba#32 := by rw [hpc9]; decide
      rcases s9 with ⟨pc9, ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩,
        d26, d27, tr9, pwb9⟩
      dsimp only at hnt9 hnp9 hpc9' hx2_9 hx26_9 hx27_9
      subst tr9; subst pwb9; subst hpc9'; subst d2; subst d26; subst d27
      have hf'Len : f'.length = 9 := sgUpdateFg_length u v f g hfLen hgLen
      have hAg9 : imemAgreeOutside im7 m9 (0x0f40 / 4) (0x0f40 / 4 + 9) := by
        rw [hm9]; exact imemAgreeOutside_writeWords (by decide) (by decide)
          (by rw [hf'Len]; decide) (by rw [hf'Len]; decide)
      have hR9 : m9.readWord ((0x0f68#32 : BitVec 32).extractLsb' 2 10) = r := by
        rw [hAg9 _ (.inr (by decide))]; exact WordMem.readWord_writeWord_same ..
      have hrdF'9 : readWords m9 0x0f40#32 9 = f' := by
        rw [hm9]
        have h := readWords_writeWords_same im7 0x0f40#32 f' (by decide) (by rw [hf'Len]; decide)
        rwa [hf'Len] at h
      let st9 : BioCoreState :=
        ⟨0x06ba#32, ⟨d1, 0x0f40#32, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩,
         BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hMid3 := coreIoExec_of_slBlock 1 0x06ba 3 c1SgMid3Blk st9 m9 [] dec_c1SgMid3
        hld9 rfl rfl rfl (by
          dsimp [st9, c1SgMid3Blk, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
            X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
          exact ⟨trivial, ⟨by decide, by decide⟩, trivial, trivial⟩)
      dsimp only [st9, c1SgMid3Blk, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMid3
      simp only [show (40 : Int64).toBitVec.setWidth 32 = 40#32 by decide,
        show (116 : Int64).toBitVec.setWidth 32 = 116#32 by decide,
        show (0x0f40#32 : BitVec 32) + 40#32 = 0x0f68#32 by decide,
        show (0x0f40#32 : BitVec 32) + 116#32 = 0x0fb4#32 by decide, hR9, BitVec.zero_add,
        show (0x06ba#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x06c0#32 by decide] at hMid3
      refine hMid3.bind fun s10 m10 ⟨hs10, hm10, hld10, _, _⟩ => ?_
      subst m10; subst hs10
      let st10 : BioCoreState :=
        ⟨0x06c0#32, ⟨d1, 0x0f40#32, d3, d4, d5, d6, d7, q, r, 0x0fb4#32, d11, d12, d13, d14, d15⟩,
         BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hCallFg2 := coreIoExec_jal 1 0x06c0 .x1 (-642) 2 0x06c2#32 0x043e#32 st10 m9
        chk_c1SgFg2 (by decide) (by decide) hld10 rfl rfl rfl
      dsimp only [st10, X25519_1Bio.setSReg, BioRegs.set] at hCallFg2
      refine hCallFg2.bind fun s11 m11 ⟨hs11, hm11, hld11, _, _⟩ => ?_
      subst m11; subst hs11
      let st11 : BioCoreState :=
        ⟨0x043e#32, ⟨0x06c2#32, 0x0f40#32, d3, d4, d5, d6, d7, q, r, 0x0fb4#32, d11, d12, d13, d14,
          d15⟩, BitVec.ofNat 32 (rest2.length + 1), q, false, none⟩
      have hrdF9 : readWords m9 0x0f90#32 9 = f := by
        rw [← hrdF7]
        exact readWords_eq_of_pointwise1d im7 m9 0x0f90#32 9 (by decide) (by decide)
          fun w hlo hhi =>
          hAg9 w (.inr (by
            have h90 : (0x0f90#32 : BitVec 32).toNat = 0x0f90 := by decide
            rw [h90] at hlo hhi; omega))
      have hrdG9 : readWords m9 0x0fb4#32 9 = g := by
        rw [← hrdG7]
        exact readWords_eq_of_pointwise1d im7 m9 0x0fb4#32 9 (by decide) (by decide)
          fun w hlo hhi =>
          hAg9 w (.inr (by
            have hb4 : (0x0fb4#32 : BitVec 32).toNat = 0x0fb4 := by decide
            rw [hb4] at hlo hhi; omega))
      have hFg2 := sg_update_fg8_exec st11 m9 f g hfLen hgLen hld11 rfl rfl rfl
        ⟨by dsimp [st11]; decide, by dsimp [st11], by dsimp [st11]; decide⟩
        ⟨by dsimp [st11], by dsimp [st11]; decide⟩
        ⟨by dsimp [st11], by dsimp [st11]; decide⟩
        (.inr (.inr (by dsimp [st11]; decide))) (.inl (by dsimp [st11]))
        hrdF9 hrdG9
      dsimp only [st11] at hFg2
      refine hFg2.bind fun s12 m12 ⟨hm12, hld12, hnt12, hnp12, hpc12, _, hx2_12, _, _, _,
          hx26_12, _⟩ => ?_
      have hpc12' : s12.pc = 0x06c2#32 := by rw [hpc12]; decide
      have hg'Len : g'.length = 9 := sgUpdateFg_length q r f g hfLen hgLen
      have hAg12 : imemAgreeOutside m9 m12 (0x0fb4 / 4) (0x0fb4 / 4 + 9) := by
        rw [hm12]; exact imemAgreeOutside_writeWords (by decide) (by decide)
          (by rw [hg'Len]; decide) (by rw [hg'Len]; decide)
      have hrdF'12 : readWords m12 0x0f40#32 9 = f' := by
        rw [← hrdF'9]
        exact readWords_eq_of_pointwise1d m9 m12 0x0f40#32 9 (by decide) (by decide)
          fun w hlo hhi =>
          hAg12 w (.inl (by
            have h40 : (0x0f40#32 : BitVec 32).toNat = 0x0f40 := by decide
            rw [h40] at hlo hhi; omega))
      have hrdG'12 : readWords m12 0x0fb4#32 9 = g' := by
        rw [hm12]
        have h := readWords_writeWords_same m9 0x0fb4#32 g' (by decide) (by rw [hg'Len]; decide)
        rwa [hg'Len] at h
      have hCpy := c1_sg_cpy_exec s12 m12 f' hf'Len hrdF'12 hld12 hnt12 hnp12 hpc12' hx2_12
      refine hCpy.bind fun s13 m13
        ⟨hrdF'13, hAg13, hld13, hnt13, hnp13, hpc13, hx2_13, hx26_13⟩ => ?_
      have hrdG'13 : readWords m13 0x0fb4#32 9 = g' := by
        rw [← hrdG'12]
        exact readWords_eq_of_pointwise1d m12 m13 0x0fb4#32 9 (by decide) (by decide)
          fun w hlo hhi =>
          hAg13 w (.inr (by
            have hb4 : (0x0fb4#32 : BitVec 32).toNat = 0x0fb4 := by decide
            rw [hb4] at hlo hhi; omega))
      have hrdY13 : readWords m13 0x0f70#32 8 = readWords im 0x0f70#32 8 :=
        readWords_eq_of_pointwise1d im m13 0x0f70#32 8 (by decide) (by decide) fun w hlo hhi => by
          have h70 : (0x0f70#32 : BitVec 32).toNat = 0x0f70 := by decide
          rw [h70] at hlo hhi
          rw [hAg13 w (.inl (by omega)), hAg12 w (.inl (by omega)), hAg9 w (.inr (by omega)),
            hIm7Eq w (by omega) (by omega) (by omega)]
      have hNext := ih f' g' s13 m13 (by rw [hL2]; omega) (by rw [hL1] at hm20; rw [hL2]; omega)
        hf'Len hg'Len hrdF'13 hrdG'13 hld13 hnt13 hnp13 hpc13 hx2_13
        (by rw [hx26_13, hx26_12, hL2])
      exact hNext.conseq (fun _ _ h => h) fun s m ⟨hrdY', hld, hnt', hnp', hpc', hx2'⟩ =>
        ⟨hrdY'.trans hrdY13, hld, hnt', hnp', hpc', hx2'⟩

/-- **Full Core 1 Execution (`c1_full_exec`, `0x0000 -> 0x06fa`):**
Runs `ed25519_3core_c1` from reset (`pc = 0`) through odd-adjust, Comb (22 rounds), 20-round
pipelined SafeGCD, and Phase 5 `y = Y * z_inv`, parking cleanly (`CoreEndState 1`) at `0x06fa`. -/
theorem c1_full_exec (st : BioCoreState) (im : Imem)
    (rs : List (BitVec 32)) (ymx21 y2Init x2Init m0Lo21 gLo21 : List (BitVec 32))
    (iters : List C1IterInputs) (zf : List (BitVec 32))
    (sgMats : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)) (zInv : List (BitVec 32))
    (hrLen : rs.length = 8) (hymxL : ymx21.length = 8) (hy2L : y2Init.length = 8)
    (hx2L : x2Init.length = 8) (hm0L : m0Lo21.length = 8) (hglL : gLo21.length = 8)
    (hItLen : iters.length = 21) (hAllV : ∀ inp ∈ iters, inp.Valid)
    (hzfL : zf.length = 8) (hSgLen : sgMats.length = 20) (hzInvL : zInv.length = 8)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    CoreIoExec (activeCoreId 1)
      (c1FullTrace rs ymx21 y2Init x2Init m0Lo21 gLo21 iters zf sgMats zInv)
      (fun s m => s = st ∧ m = im)
      (fun s m => CoreEndState 1 s m ∧ s.pc = 0x06fa#32) := by
  dsimp only [c1FullTrace]
  rw [List.append_assoc]
  have hComb := c1_comb_to_phase4_exec st im rs ymx21 y2Init x2Init m0Lo21 gLo21 iters zf
    hrLen hymxL hy2L hx2L hm0L hglL hItLen hAllV hzfL hload hnt hnp hpc
  refine hComb.bind fun s1 m1 ⟨hyFinL, hrdY1, hrdF1, hrdG1, hld1, hnt1, hnp1, hpc1, hx2_1,
      hx26_1⟩ => ?_
  have hSg := c1_sg_loop_exec sgMats c1Phase4FInitWords (zf ++ [0#32]) s1 m1
    (by omega) (by omega) rfl (by simp [hzfL]) hrdF1 hrdG1 hld1 hnt1 hnp1 hpc1 hx2_1
    (by rw [hx26_1, hSgLen])
  refine hSg.bind fun s2 m2 ⟨hrdY2, hld2, hnt2, hnp2, hpc2, hx2_2⟩ => ?_
  have hP5 := c1_phase5_exec s2 m2 _ zInv hyFinL hzInvL (hrdY2.trans hrdY1)
    hld2 hnt2 hnp2 hpc2 hx2_2
  exact hP5.conseq (fun _ _ h => h) fun s m ⟨hld, hnt', hnp', hpc'⟩ =>
    ⟨c1_park_end s m hld hnt' hnp' hpc', hpc'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
