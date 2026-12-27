/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnEventNet
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedAddSub
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 1 Full Comb & Phase 4 Prep Driver (`Ed25519_3Bio.Core1CombDriver`)

Connects all verified Core 1 stages from reset (`pc = 0`) through odd-adjust + `j = 21` cmd
extraction, `j = 21` init, `j = 21` `.Lc1_madd_lo`, all 21 iterations of `.Lc1_loop`
(`j = 20..0`), and `c1_phase4_prep` (`0x0668..0x068a`), ready for `.Lc1_sg_loop`:
1. `c1_addsub_ct_exec` (`0x0500 -> ret`): RTL-cycle-balanced `bltz a4` dispatch between
   `fe_add_fifo` (`neg = false`) and `fe_sub_ba_fifo` (`neg = true`).
2. `c1_madd_core_exec` (`0x050a -> ret`): `U1 -> M1 = U1 * tbl_ypx[cmd] -> H`.
3. `c1_comb_to_phase4_exec` (`0x0000 -> 0x068a`): full Phases 1–4 prep `CoreIoExec` preserving
   `Y` at `0x0f70`, `f = p25519` at `0x0f90`, `g = Zf ++ [0]` at `0x0fb4`, `x26 = 20`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 300

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Crypto.Ed25519 (edL)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length limbs32Val_lt_pow imemAgreeOutside imemAgreeOutside_writeWord)

@[expose] public section

/-! ## 1. Core 1 Table Words, `c1_addsub_ct`, `c1_madd_core`, and Comb Loop Traces -/

/-- Exact 8-word `tbl_ypx` entry addressed by `cmd` in `ed25519_3core_c1.rodataWords`. -/
noncomputable def c1TblWords (cmd : BitVec 32) : List (BitVec 32) :=
  (ed25519_3core_c1.rodataWords.drop ((cmd &&& 0x7ff#32).toNat / 4)).take 8

theorem c1TblWords_length (cmd : BitVec 32) (hcmd : isC2TblCmd cmd) :
    (c1TblWords cmd).length = 8 := by
  have hlen : ed25519_3core_c1.rodataWords.length = 520 := coreRodataLen_exact 1
  dsimp only [c1TblWords]
  simp only [List.length_take, List.length_drop, hlen]
  rcases hcmd with ⟨_, hlt⟩
  omega

theorem c1TblWords_rodata (im : Imem) (cmd : BitVec 32)
    (hload : coreImemLoaded 1 im) (hcmd : isC2TblCmd cmd) :
    readWords im ((cmd &&& 0x7ff#32) + 0x700#32) 8 = c1TblWords cmd := by
  rcases hcmd with ⟨hmod, hlt⟩
  have hoff : (cmd &&& 0x7ff#32).toNat / 4 + 8 ≤ coreRodataLen 1 := by
    have : coreRodataLen 1 = 520 := rfl
    omega
  have haddr : (cmd &&& 0x7ff#32) + 0x700#32 =
      BitVec.ofNat 32 (coreRodataBase 1 + 4 * ((cmd &&& 0x7ff#32).toNat / 4)) := by
    apply BitVec.eq_of_toNat_eq
    have hb : coreRodataBase 1 = 0x0700 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  rw [haddr]
  exact readWords_rodata8 1 im ((cmd &&& 0x7ff#32).toNat / 4) hload hoff

/-- Functional output of `c1_addsub_ct` for sign bit `neg`: `pfSub8` if `neg`, else `pfAdd8`. -/
def c1AddSubCtOut (neg : Bool) (loc rem : List (BitVec 32)) : List (BitVec 32) :=
  if neg then pfSub8 rem loc else pfAdd8 loc rem

theorem c1AddSubCtOut_length (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    (c1AddSubCtOut neg loc rem).length = 8 := by
  cases neg with
  | true => exact (pfSub8_mod hr hl).1
  | false => exact (pfAdd8_mod hl hr).1

/-- Exact IO trace of `c1_addsub_ct` (`0x0500 -> ret`). -/
noncomputable def c1AddSubCtTr (neg : Bool) (loc rem : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  if neg then
    [(0x0500#32, .pure), (0x0508#32, .pure)] ++
    feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ loc rem
  else
    [(0x0500#32, .pure), (0x0504#32, .pure), (0x0506#32, .pure)] ++
    feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ loc rem

theorem c1AddSubCtTr_pcs (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    (c1AddSubCtTr neg loc rem).map Prod.fst = c1AddSubCtPcs neg := by
  cases neg with
  | true =>
    simp only [c1AddSubCtTr, c1AddSubCtPcs, ↓reduceIte, List.map_append,
      feSubBaFifoTr_pcs _ _ loc rem hl hr]
    rfl
  | false =>
    simp only [c1AddSubCtTr, c1AddSubCtPcs, Bool.false_eq_true, ↓reduceIte, List.map_append,
      feAddFifoTr_pcs _ _ loc rem hl hr]
    rfl

/-- Functional output of `c1_madd_core` given `(cmd, y, x, m0)`. -/
noncomputable def c1MaddCoreOut (cmd : BitVec 32) (y x m0 : List (BitVec 32)) :
    List (BitVec 32) × List (BitVec 32) :=
  let u1 := c1AddSubCtOut cmd.msb y x
  let m1 := feMulWords u1 (c1TblWords cmd)
  (m1, c1AddSubCtOut cmd.msb m1 m0)

/-- Exact IO trace of `c1_madd_core` (`0x050a -> ret`). -/
noncomputable def c1MaddCoreTr (cmd : BitVec 32) (y x m0 : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  let u1 := c1AddSubCtOut cmd.msb y x
  let m1 := feMulWords u1 (c1TblWords cmd)
  pureOffsTrace 0 [0x050a, 0x050c, 0x050e, 0x0510, 0x0512] ++
  c1AddSubCtTr cmd.msb y x ++
  pureOffsTrace 0 [0x0514, 0x0516, 0x051a, 0x051e, 0x0520] ++
  feMulMemTrace 1 ++
  pureOffsTrace 0 [0x0522, 0x0524, 0x0526, 0x0528] ++
  c1AddSubCtTr cmd.msb m1 m0

/-- External FIFO inputs consumed by Core 1 during one iteration `j` of `.Lc1_loop`. -/
structure C1IterInputs where
  aA  : List (BitVec 32)  -- W0->W1: A from Core 0 via FIFO1
  h'  : List (BitVec 32)  -- W1: H' from Core 0 via FIFO1
  f'  : List (BitVec 32)  -- W2: F' from Core 2 via FIFO3
  x1  : List (BitVec 32)  -- W2->W3: X1 from Core 0 via FIFO1
  m0H : List (BitVec 32)  -- W3: M0_h from Core 0 via FIFO1
  gH  : List (BitVec 32)  -- W4: G_h from Core 2 via FIFO3
  x2  : List (BitVec 32)  -- W5: X2 from Core 0 via FIFO1
  m0L : List (BitVec 32)  -- W5: M0_l from Core 0 via FIFO1
  gL  : List (BitVec 32)  -- W6: G_l from Core 2 via FIFO3

/-- All 8-word lengths for a `C1IterInputs` record. -/
def C1IterInputs.Valid (inp : C1IterInputs) : Prop :=
  inp.aA.length = 8 ∧ inp.h'.length = 8 ∧ inp.f'.length = 8 ∧
  inp.x1.length = 8 ∧ inp.m0H.length = 8 ∧ inp.gH.length = 8 ∧
  inp.x2.length = 8 ∧ inp.m0L.length = 8 ∧ inp.gL.length = 8

/-- Next `Y` value after one `.Lc1_loop` iteration `j` with scalar bits `b`. -/
noncomputable def c1IterNextY (b j : Nat) (y0 : List (BitVec 32)) (inp : C1IterInputs) :
    List (BitVec 32) :=
  let bB := feMulWords y0 y0
  let g' := pfSub8 inp.aA bB
  let y1 := feMulWords g' inp.h'
  let cmdHi := combCmdWord ⟨1, by decide⟩ b j
  let cmdLo := combCmdWord ⟨0, by decide⟩ b j
  let hH := (c1MaddCoreOut cmdHi y1 inp.x1 inp.m0H).2
  let y2 := feMulWords inp.gH hH
  let hL := (c1MaddCoreOut cmdLo y2 inp.x2 inp.m0L).2
  feMulWords inp.gL hL

/-- Exact IO trace for one `.Lc1_loop` iteration `j` (`0x05f4 -> 0x05f4 / 0x0668`). -/
noncomputable def c1LoopIterTrace (b j : Nat) (y0 : List (BitVec 32)) (inp : C1IterInputs) :
    List (BitVec 32 × BioIoOp) :=
  let bB := feMulWords y0 y0
  let g' := pfSub8 inp.aA bB
  let y1 := feMulWords g' inp.h'
  let cmdHi := combCmdWord ⟨1, by decide⟩ b j
  let cmdLo := combCmdWord ⟨0, by decide⟩ b j
  let z1 := feMulWords inp.f' g'
  let hH := (c1MaddCoreOut cmdHi y1 inp.x1 inp.m0H).2
  let y2 := feMulWords inp.gH hH
  c1LoopW0Trace y0 ++
  [(0x0600#32, .pure)] ++ feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ bB inp.aA ++
  c1LoopW1Trace inp.h' g' cmdHi cmdLo ++
  c1LoopW2Trace inp.f' z1 cmdHi cmdLo ++
  [(0x0632#32, .pure)] ++ c1MaddCoreTr cmdHi y1 inp.x1 inp.m0H ++
  c1LoopW4Trace inp.gH hH ++
  [(0x064c#32, .pure), (0x064e#32, .pure)] ++ c1MaddCoreTr cmdLo y2 inp.x2 inp.m0L ++
  c1MaddLoTailTrace inp.gL

/-- Multi-iteration `.Lc1_loop` trace & final `Y` accumulator (`j` descending from
`iters.length - 1`). -/
noncomputable def c1LoopRun (b : Nat) : List (BitVec 32) → List C1IterInputs →
    List (BitVec 32 × BioIoOp) × List (BitVec 32)
  | y, [] => ([], y)
  | y, inp :: rest =>
    let j := rest.length
    let y' := c1IterNextY b j y inp
    let r := c1LoopRun b y' rest
    (c1LoopIterTrace b j y inp ++ r.1, r.2)

/-- Full Core 1 Phases 1–4 prep trace & final `Y` (`0x0000 -> 0x068a`). -/
noncomputable def c1CombToPhase4 (rs : List (BitVec 32))
    (ymx21 y2Init x2Init m0Lo21 gLo21 : List (BitVec 32)) (iters : List C1IterInputs)
    (zf : List (BitVec 32)) : List (BitVec 32 × BioIoOp) × List (BitVec 32) :=
  let b := combBits 264 (oddAdjustL (limbs32Val rs))
  let cmdHi21 := combCmdWord ⟨1, by decide⟩ b 21
  let cmdLo21 := combCmdWord ⟨0, by decide⟩ b 21
  let hInit := pfAdd8 (c1TblWords cmdHi21) ymx21
  let hLo21 := (c1MaddCoreOut cmdLo21 y2Init x2Init m0Lo21).2
  let y21 := feMulWords gLo21 hLo21
  let lp := c1LoopRun b y21 iters
  (c1StartOddCmdsTrace rs cmdHi21 cmdLo21 ++
   [(0x05e4#32, .pure)] ++ feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ (c1TblWords cmdHi21) ymx21 ++
   c1InitTailTrace hInit y2Init ++
   [(0x064c#32, .pure), (0x064e#32, .pure)] ++ c1MaddCoreTr cmdLo21 y2Init x2Init m0Lo21 ++
   c1MaddLoTailTrace gLo21 ++
   lp.1 ++
   c1Phase4PrepTrace zf, lp.2)

end

/-! ## 2. Reflective Decode Certificates for Core 1 Comb Glue -/

private theorem chk_c1AsBltz : checkBranchAt 1 0x0500 2 .x14 .x0 8 4 = true := by decide +kernel
private theorem dec_c1AsNop :
    decodeSLBlock 1 0x0504 1 = some [(0x0504, .nop, 2)] := by decide +kernel
private theorem chk_c1AsJAdd : checkJalAt 1 0x0506 .x0 (-1162) 2 = true := by decide +kernel
private theorem chk_c1AsJSub : checkJalAt 1 0x0508 .x0 (-1280) 2 = true := by decide +kernel

private theorem dec_c1McPre :
    decodeSLBlock 1 0x050a 4 = some
      [(0x050a, .sw .x1 .x2 136, 2), (0x050c, .sw .x14 .x2 64, 2),
       (0x050e, .imm .addi .x10 .x2 32, 2), (0x0510, .bin .add .x11 .x0 .x2, 2)] := by
  decide +kernel
private theorem chk_c1McCall1 : checkJalAt 1 0x0512 .x1 (-18) 2 = true := by decide +kernel
private theorem dec_c1McMid :
    decodeSLBlock 1 0x0514 4 = some
      [(0x0514, .lw .x14 .x2 64, 2), (0x0516, .imm .andi .x13 .x14 2047, 4),
       (0x051a, .imm .addi .x12 .x13 1792, 4), (0x051e, .bin .add .x11 .x0 .x10, 2)] := by
  decide +kernel
private theorem chk_c1McCallMul : checkJalAt 1 0x0520 .x1 (-1084) 2 = true := by decide +kernel
private theorem dec_c1McPost :
    decodeSLBlock 1 0x0522 3 = some
      [(0x0522, .lw .x14 .x2 64, 2), (0x0524, .bin .add .x11 .x0 .x10, 2),
       (0x0526, .lw .x1 .x2 136, 2)] := by decide +kernel
private theorem chk_c1McTail : checkJalAt 1 0x0528 .x0 (-40) 2 = true := by decide +kernel

private theorem chk_c1InitAdd : checkJalAt 1 0x05e4 .x1 (-1384) 2 = true := by decide +kernel
private theorem chk_c1W1Sub : checkJalAt 1 0x0600 .x1 (-1528) 2 = true := by decide +kernel
private theorem chk_c1CallMcHi : checkJalAt 1 0x0632 .x1 (-296) 2 = true := by decide +kernel
private theorem dec_c1MlLwCmd :
    decodeSLBlock 1 0x064c 1 = some [(0x064c, .lw .x14 .x2 140, 2)] := by decide +kernel
private theorem chk_c1CallMcLo : checkJalAt 1 0x064e .x1 (-324) 2 = true := by decide +kernel

private theorem bv32_slt_zero_eq_msb1 (x : BitVec 32) : x.slt 0#32 = x.msb := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.msb_eq_decide]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have hlt := x.isLt
    have h2 : ¬ (2 * x.toNat < 2 ^ 32) := by omega
    simp [h, h2]; omega
  · have h2 : 2 * x.toNat < 2 ^ 32 := by omega
    simp [h, h2]

private theorem readWord_writeWords_outside1 (im : Imem) (base : BitVec 32) (ws : List (BitVec 32))
    (w : BitVec 10) (hAl : base.toNat % 4 = 0) (hFit : base.toNat + 4 * ws.length ≤ 4096)
    (hOut : w.toNat < base.toNat / 4 ∨ base.toNat / 4 + ws.length ≤ w.toNat) :
    (writeWords im base ws).readWord w = im.readWord w :=
  imemAgreeOutside_writeWords hAl (by omega) (by omega) hFit w hOut

private theorem readWords_agree_out1 (m1 m2 : Imem) (base : BitVec 32) (n : Nat) (lo hi : Nat)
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

private theorem readWords_eq_of_pointwise1 (m1 m2 : Imem) (base : BitVec 32) (n : Nat)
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

/-- For `j = 21`, `combCmdWord 1 (combBits 264 (oddAdjustL r)) 21` has sign bit `0`, so
`cmdHi21 &&& 0x7ff#32 = cmdHi21`. -/
private theorem cmdHi21_and_7ff_eq (r : Nat) (hr : r < 2 ^ 256) :
    let b := combBits 264 (oddAdjustL r)
    let cmd := combCmdWord ⟨1, by decide⟩ b 21
    cmd &&& 0x7ff#32 = cmd := by
  dsimp only
  have hbit : natBit (combBits 264 (oddAdjustL r)) 263 = 1 := by
    have hL : oddAdjustL r < 2 ^ 256 + edL := by
      unfold oddAdjustL
      split <;> omega
    have hDiv : oddAdjustL r / 2 < 2 ^ 263 := by
      have : 2 ^ 256 + edL < 2 ^ 264 := by decide
      omega
    simp only [combBits, natBit]
    have h1 : (oddAdjustL r / 2 + 2 ^ (264 - 1)) / 2 ^ 263 = 1 := by
      have : 264 - 1 = 263 := rfl
      rw [this]
      omega
    rw [h1]
  have hex : combExtractBits 6 22 (combBits 264 (oddAdjustL r)) 1 21 / 32 = 1 := by
    simp only [combExtractBits, combExtractBitsAux]
    have h5 : natBit (combBits 264 (oddAdjustL r)) (6 * 22 * 1 + 22 * 5 + 21) = 1 := hbit
    have hb : ∀ k, natBit (combBits 264 (oddAdjustL r)) k < 2 := fun _ => Nat.mod_lt _ (by decide)
    have := hb (6 * 22 * 1 + 22 * 4 + 21); have := hb (6 * 22 * 1 + 22 * 3 + 21)
    have := hb (6 * 22 * 1 + 22 * 2 + 21); have := hb (6 * 22 * 1 + 22 * 1 + 21)
    have := hb (6 * 22 * 1 + 22 * 0 + 21)
    rw [h5]
    omega
  dsimp only [combCmdWord, combDecodeCmd]
  simp only [Nat.reduceSub, Nat.reducePow, hex, show (1 == 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  have hlo : combExtractBits 6 22 (combBits 264 (oddAdjustL r)) 1 21 % 32 < 32 :=
    Nat.mod_lt _ (by decide)
  have hSum : 32 * (combExtractBits 6 22 (combBits 264 (oddAdjustL r)) 1 21 % 32) + 1024 * 1 <
      2048 := by omega
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 32 * (combExtractBits 6 22 (combBits 264 (oddAdjustL r)) 1 21 % 32)
      + 1024 * 1 < 2 ^ 32),
    show (0x7ff : Nat) % 2 ^ 32 = 2 ^ 11 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hSum]

/-! ## 3. Core 1 `c1_addsub_ct`, `c1_madd_core`, Loop, and Phases 1–4 Prep Proofs -/

public section

/-- Exact `CoreIoExec` specification for Core 1 `c1_addsub_ct` (`0x0500 -> ret`). -/
theorem c1_addsub_ct_exec (st : BioCoreState) (im : Imem) (loc rem : List (BitVec 32))
    (hloc : loc.length = 8) (hrem : rem.length = 8)
    (hDst : isCoreStackRange 1 st.regs.X10 8)
    (hSrc : isLocalWordRange st.regs.X11 8)
    (hRel : st.regs.X10 = st.regs.X11 ∨ rangesDisjoint st.regs.X10 32 st.regs.X11 32)
    (hRead : readWords im st.regs.X11 8 = loc)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0500#32) :
    CoreIoExec (activeCoreId 1) (c1AddSubCtTr st.regs.X14.msb loc rem)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = writeWords im st.regs.X10 (c1AddSubCtOut st.regs.X14.msb loc rem) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st.regs.X1 &&& ~~~1#32 ∧ s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
        s.regs.X10 = st.regs.X10 ∧
        readWords m st.regs.X10 8 = c1AddSubCtOut st.regs.X14.msb loc rem) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hDst hSrc hRel hRead hnt hnp hpc ⊢
  subst tr; subst pwb; subst pc0
  let st0 : BioCoreState :=
    ⟨0x0500#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
     r26, r27, false, none⟩
  have hBr := coreIoExec_branch 1 0x0500 2 .x14 .x0 8 4 0x0508#32 0x0504#32 st0 im
    chk_c1AsBltz (by decide) (by decide) hload rfl rfl rfl
  have hTak : branchTaken 2 (X25519_1Bio.getSReg st0 .x14) (X25519_1Bio.getSReg st0 .x0) =
      cmd.msb := bv32_slt_zero_eq_msb1 cmd
  cases hNeg : cmd.msb with
  | true =>
    simp only [c1AddSubCtTr, c1AddSubCtOut, ↓reduceIte]
    have hTr : [(0x0500#32, .pure), (0x0508#32, .pure)] ++
        feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ loc rem =
        [(0x0500#32, .pure)] ++ ([(0x0508#32, .pure)] ++
        feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ loc rem) := rfl
    rw [hTr]
    refine hBr.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
    subst m1; subst hs1
    simp only [hTak, hNeg, ↓reduceIte]
    let st1 : BioCoreState :=
      ⟨0x0508#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
       r26, r27, false, none⟩
    have hJ := coreIoExec_jal 1 0x0508 .x0 (-1280) 2 0x050a#32 0x0008#32 st1 im
      chk_c1AsJSub (by decide) (by decide) hld1 rfl rfl rfl
    refine hJ.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
    subst m2; subst hs2
    have hSub := fe_sub_ba_fifo_exec 1 (.inr rfl)
      { X25519_1Bio.setSReg st1 .x0 0x050a#32 with pc := 0x0008#32 } im loc rem hloc hrem
      hDst hSrc hRel hRead hld2 rfl rfl rfl
    exact hSub.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc', h1, h2, _, _, _, _,
      h10, _, _, _, hrd, _⟩ => ⟨hm, hld, hnt', hnp', hpc', h1, h2, h10, hrd⟩
  | false =>
    simp only [c1AddSubCtTr, c1AddSubCtOut, Bool.false_eq_true, ↓reduceIte]
    have hTr : [(0x0500#32, .pure), (0x0504#32, .pure), (0x0506#32, .pure)] ++
        feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ loc rem =
        [(0x0500#32, .pure)] ++ ([(0x0504#32, .pure)] ++ ([(0x0506#32, .pure)] ++
        feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ loc rem)) := rfl
    rw [hTr]
    refine hBr.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
    subst m1; subst hs1
    simp only [hTak, hNeg, Bool.false_eq_true, ↓reduceIte]
    let st1 : BioCoreState :=
      ⟨0x0504#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
       r26, r27, false, none⟩
    have hNop := coreIoExec_of_slBlock 1 0x0504 1 _ st1 im [] dec_c1AsNop
      hld1 rfl rfl rfl (by dsimp [st1, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
    dsimp only [st1, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set] at hNop
    simp only [show (0x0504#32 : BitVec 32) + 2#32 = 0x0506#32 by decide] at hNop
    refine hNop.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
    subst m2; subst hs2
    let st2 : BioCoreState :=
      ⟨0x0506#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
       r26, r27, false, none⟩
    have hJ := coreIoExec_jal 1 0x0506 .x0 (-1162) 2 0x0508#32 0x007c#32 st2 im
      chk_c1AsJAdd (by decide) (by decide) hld2 rfl rfl rfl
    refine hJ.bind fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
    subst m3; subst hs3
    have hAdd := fe_add_fifo_exec 1 (.inr rfl)
      { X25519_1Bio.setSReg st2 .x0 0x0508#32 with pc := 0x007c#32 } im loc rem hloc hrem
      hDst hSrc hRel hRead hld3 rfl rfl rfl
    exact hAdd.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc', h1, h2, _, _, _, _,
      h10, _, _, _, hrd, _⟩ => ⟨hm, hld, hnt', hnp', hpc', h1, h2, h10, hrd⟩

/-- Exact `CoreIoExec` specification for Core 1 `c1_madd_core` (`0x050a -> ret`, `sp = 0x0f70`). -/
theorem c1_madd_core_exec (st : BioCoreState) (im : Imem) (cmd : BitVec 32)
    (y x m0 : List (BitVec 32))
    (hcmd : isC2TblCmd cmd) (hyLen : y.length = 8) (hxLen : x.length = 8) (hm0Len : m0.length = 8)
    (hrdY : readWords im 0x0f70#32 8 = y)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x050a#32) (hx2 : st.regs.X2 = 0x0f70#32) (hx14 : st.regs.X14 = cmd) :
    CoreIoExec (activeCoreId 1) (c1MaddCoreTr cmd y x m0)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = (c1MaddCoreOut cmd y x m0).2 ∧
        readWords m 0x0fd0#32 9 = readWords im 0x0fd0#32 9 ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) ∧
        m.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st.regs.X1 &&& ~~~1#32 ∧ s.regs.X2 = 0x0f70#32) := by
  rcases st with ⟨pc0, ⟨ra0, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2 hx14 ⊢
  subst tr; subst pwb; subst pc0; subst r2; subst r14
  let st0 : BioCoreState :=
    ⟨0x050a#32, ⟨ra0, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, cmd, r15⟩,
     r26, r27, false, none⟩
  let u1 := c1AddSubCtOut cmd.msb y x
  let m1 := feMulWords u1 (c1TblWords cmd)
  have hu1Len : u1.length = 8 := c1AddSubCtOut_length cmd.msb y x hyLen hxLen
  have htblLen : (c1TblWords cmd).length = 8 := c1TblWords_length cmd hcmd
  have hm1Len : m1.length = 8 := (feMulWords_spec u1 (c1TblWords cmd) hu1Len htblLen).1
  have hTr : c1MaddCoreTr cmd y x m0 =
      pureOffsTrace 0 [0x050a, 0x050c, 0x050e, 0x0510] ++
      ([(0x0512#32, .pure)] ++
       (c1AddSubCtTr cmd.msb y x ++
        (pureOffsTrace 0 [0x0514, 0x0516, 0x051a, 0x051e] ++
         ([(0x0520#32, .pure)] ++
          (feMulMemTrace 1 ++
           (pureOffsTrace 0 [0x0522, 0x0524, 0x0526] ++
            ([(0x0528#32, .pure)] ++ c1AddSubCtTr cmd.msb m1 m0))))))) := by
    simp only [c1MaddCoreTr, pureOffsTrace, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc, Nat.zero_add]
    rfl
  rw [hTr]
  have hPre := coreIoExec_of_slBlock 1 0x050a 4 _ st0 im [] dec_c1McPre
    hload rfl rfl rfl (by
      dsimp [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
        trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  simp only [show (136 : Int64).toBitVec.setWidth 32 = 136#32 by decide,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide,
    show (0x0f70#32 : BitVec 32) + 136#32 = 0x0ff8#32 by decide,
    show (0x0f70#32 : BitVec 32) + 64#32 = 0x0fb0#32 by decide,
    show (0x0f70#32 : BitVec 32) + 32#32 = 0x0f90#32 by decide,
    BitVec.zero_add,
    show (0x050a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0512#32 by decide] at hPre
  refine hPre.bind fun s1 m1' ⟨hs1, hm1', hld1, _, _⟩ => ?_
  subst hs1; subst hm1'
  let im1 := (im.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) ra0).writeWord
    ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) cmd
  have hAg1B : imemAgreeOutside im im1 (0x0fb0 / 4) (0x0fb0 / 4 + 1) → True := fun _ => trivial
  clear hAg1B
  have hIm1Eq : ∀ w : BitVec 10, w.toNat ≠ 0x0ff8 / 4 → w.toNat ≠ 0x0fb0 / 4 →
      im1.readWord w = im.readWord w := fun w h1 h2 => by
    dsimp only [im1]
    rw [WordMem.readWord_writeWord_ne _ (fun h => h2 (by
      have := congrArg BitVec.toNat h; simp [BitVec.extractLsb'] at this; omega)),
      WordMem.readWord_writeWord_ne _ (fun h => h1 (by
      have := congrArg BitVec.toNat h; simp [BitVec.extractLsb'] at this; omega))]
  have hrdY1 : readWords im1 0x0f70#32 8 = y := by
    rw [← hrdY]
    refine readWords_agree_out1 im im1 0x0f70#32 8 (0x0fb0 / 4) 1024 (by decide) (by decide) ?_
      (.inl (by decide))
    intro w hw; exact hIm1Eq w (by omega) (by omega)
  have hrdB1 : readWords im1 0x0fd0#32 9 = readWords im 0x0fd0#32 9 := by
    refine readWords_eq_of_pointwise1 im im1 0x0fd0#32 9 (by decide) (by decide) fun w hlo hhi => ?_
    have hD0 : (0x0fd0#32 : BitVec 32).toNat = 0x0fd0 := by decide
    rw [hD0] at hlo hhi
    exact hIm1Eq w (by omega) (by omega)
  let st1 : BioCoreState :=
    ⟨0x0512#32, ⟨ra0, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, 0x0f90#32, 0x0f70#32, r12, r13,
      cmd, r15⟩, r26, r27, false, none⟩
  have hCall1 := coreIoExec_jal 1 0x0512 .x1 (-18) 2 0x0514#32 0x0500#32 st1 im1
    chk_c1McCall1 (by decide) (by decide) hld1 rfl rfl rfl
  dsimp only [st1, X25519_1Bio.setSReg, BioRegs.set] at hCall1
  refine hCall1.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2; subst hs2
  let st2 : BioCoreState :=
    ⟨0x0500#32, ⟨0x0514#32, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, 0x0f90#32, 0x0f70#32, r12, r13,
      cmd, r15⟩, r26, r27, false, none⟩
  have hAs1 := c1_addsub_ct_exec st2 im1 y x hyLen hxLen
    ⟨by dsimp [st2]; decide, by dsimp [st2], by dsimp [st2]; decide⟩
    ⟨by dsimp [st2], by dsimp [st2]; decide⟩
    (.inr (.inr (by dsimp [st2]; decide))) hrdY1
    hld2 rfl rfl rfl
  dsimp only [st2] at hAs1
  refine hAs1.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, _, hx2_3, hx10_3, hrdU1⟩ => ?_
  have hpc3' : s3.pc = 0x0514#32 := by rw [hpc3]; decide
  rcases s3 with ⟨pc3, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    a26, a27, tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3' hx2_3 hx10_3
  subst tr3; subst pwb3; subst hpc3'; subst a2; subst a10
  have hCmd3 : m3.readWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) = cmd := by
    rw [hm3, readWord_writeWords_outside1 im1 0x0f90#32 u1 _ (by decide)
      (by rw [hu1Len]; decide) (.inr (by rw [hu1Len]; decide))]
    exact WordMem.readWord_writeWord_same ..
  have hRa3 : m3.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = ra0 := by
    rw [hm3, readWord_writeWords_outside1 im1 0x0f90#32 u1 _ (by decide)
      (by rw [hu1Len]; decide) (.inr (by rw [hu1Len]; decide))]
    dsimp only [im1]
    rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
  have hJ3 : m3.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hm3, readWord_writeWords_outside1 im1 0x0f90#32 u1 _ (by decide)
      (by rw [hu1Len]; decide) (.inr (by rw [hu1Len]; decide))]
    exact hIm1Eq _ (by decide) (by decide)
  have hCl3 : m3.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hm3, readWord_writeWords_outside1 im1 0x0f90#32 u1 _ (by decide)
      (by rw [hu1Len]; decide) (.inr (by rw [hu1Len]; decide))]
    exact hIm1Eq _ (by decide) (by decide)
  have hAg3 : imemAgreeOutside im1 m3 (0x0f90 / 4) (0x0f90 / 4 + 8) := by
    rw [hm3]
    exact imemAgreeOutside_writeWords (by decide) (by decide)
      (by rw [hu1Len]; decide) (by rw [hu1Len]; decide)
  have hrdB3 : readWords m3 0x0fd0#32 9 = readWords im 0x0fd0#32 9 := by
    rw [← hrdB1]
    exact readWords_agree_out1 im1 m3 0x0fd0#32 9 (0x0f90 / 4) (0x0f90 / 4 + 8)
      (by decide) (by decide) hAg3 (.inr (by decide))
  let st3 : BioCoreState :=
    ⟨0x0514#32, ⟨a1, 0x0f70#32, a3, a4, a5, a6, a7, a8, a9, 0x0f90#32, a11, a12, a13, a14, a15⟩,
     a26, a27, false, none⟩
  have hMid := coreIoExec_of_slBlock 1 0x0514 4 _ st3 m3 [] dec_c1McMid
    hld3 rfl rfl rfl (by
      dsimp [st3, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide⟩, trivial, trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMid
  simp only [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide,
    show (0x0f70#32 : BitVec 32) + 64#32 = 0x0fb0#32 by decide, hCmd3,
    show (2047 : Int64).toBitVec.setWidth 32 = 0x7ff#32 by decide,
    show (1792 : Int64).toBitVec.setWidth 32 = 0x700#32 by decide, BitVec.zero_add,
    show (0x0514#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 = 0x0520#32 by decide] at hMid
  refine hMid.bind fun s4 m4 ⟨hs4, hm4, hld4, _, _⟩ => ?_
  subst m4; subst hs4
  let st4 : BioCoreState :=
    ⟨0x0520#32, ⟨a1, 0x0f70#32, a3, a4, a5, a6, a7, a8, a9, 0x0f90#32, 0x0f90#32,
      (cmd &&& 0x7ff#32) + 0x700#32, cmd &&& 0x7ff#32, cmd, a15⟩, a26, a27, false, none⟩
  have hCallM := coreIoExec_jal 1 0x0520 .x1 (-1084) 2 0x0522#32 0x00e4#32 st4 m3
    chk_c1McCallMul (by decide) (by decide) hld4 rfl rfl rfl
  dsimp only [st4, X25519_1Bio.setSReg, BioRegs.set] at hCallM
  refine hCallM.bind fun s5 m5 ⟨hs5, hm5, hld5, _, _⟩ => ?_
  subst m5; subst hs5
  let st5 : BioCoreState :=
    ⟨0x00e4#32, ⟨0x0522#32, 0x0f70#32, a3, a4, a5, a6, a7, a8, a9, 0x0f90#32, 0x0f90#32,
      (cmd &&& 0x7ff#32) + 0x700#32, cmd &&& 0x7ff#32, cmd, a15⟩, a26, a27, false, none⟩
  have hTblAddr : isLocalWordRange ((cmd &&& 0x7ff#32) + 0x700#32) 8 ∧
      rangesDisjoint ((cmd &&& 0x7ff#32) + 0x700#32) 32
        (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32) 64 := by
    rcases hcmd with ⟨hmod, hlt⟩
    have hToN : ((cmd &&& 0x7ff#32) + 0x700#32).toNat = (cmd &&& 0x7ff#32).toNat + 0x700 := by
      rw [BitVec.toNat_add, show (0x700#32 : BitVec 32).toNat = 0x700 by decide]; omega
    have hSp : (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 := by decide
    exact ⟨⟨by omega, by omega⟩, .inl (by rw [hToN, hSp]; omega)⟩
  have hMul := feMul_exec 1 st5 m3 0x0f70#32 0x0f90#32 0x0f90#32 ((cmd &&& 0x7ff#32) + 0x700#32)
    0x0522#32 u1 (c1TblWords cmd) hu1Len htblLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (.inl (by decide))
    ⟨by decide, by decide⟩ (by decide) (.inr (by decide))
    hTblAddr.1 hTblAddr.2
    hrdU1 (c1TblWords_rodata m3 cmd hld5 hcmd) (by decide)
    hld5 rfl rfl rfl rfl rfl rfl rfl rfl
  refine hMul.bind fun s6 m6 ⟨hrdM1, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, hx10_6⟩ => ?_
  rcases s6 with ⟨pc6, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
    b26, b27, tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6 hx10_6
  subst tr6; subst pwb6; subst hpc6; subst b2; subst b10
  have hCmd6 : m6.readWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) = cmd := by
    rw [hFr6 _ (by decide) (by decide), hCmd3]
  have hRa6 : m6.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = ra0 := by
    rw [hFr6 _ (by decide) (by decide), hRa3]
  have hJ6 : m6.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hFr6 _ (by decide) (by decide), hJ3]
  have hCl6 : m6.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hFr6 _ (by decide) (by decide), hCl3]
  have hrdB6 : readWords m6 0x0fd0#32 9 = readWords im 0x0fd0#32 9 := by
    rw [← hrdB3]
    refine readWords_agree_out1 m3 m6 0x0fd0#32 9 (0x0f30 / 4) (0x0fb0 / 4) (by decide)
      (by decide) (fun w hw => ?_) (.inr (by decide))
    have hSp : (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 := by decide
    have hD : (0x0f90#32 : BitVec 32).toNat = 0x0f90 := by decide
    exact hFr6 w (by rw [hSp]; omega) (by rw [hD]; omega)
  let st6 : BioCoreState :=
    ⟨0x0522#32, ⟨b1, 0x0f70#32, b3, b4, b5, b6, b7, b8, b9, 0x0f90#32, b11, b12, b13, b14, b15⟩,
     b26, b27, false, none⟩
  have hPost := coreIoExec_of_slBlock 1 0x0522 3 _ st6 m6 [] dec_c1McPost
    hld6 rfl rfl rfl (by
      dsimp [st6, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, trivial, ⟨by decide, by decide⟩, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPost
  simp only [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide,
    show (136 : Int64).toBitVec.setWidth 32 = 136#32 by decide,
    show (0x0f70#32 : BitVec 32) + 64#32 = 0x0fb0#32 by decide,
    show (0x0f70#32 : BitVec 32) + 136#32 = 0x0ff8#32 by decide,
    hCmd6, hRa6, BitVec.zero_add,
    show (0x0522#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0528#32 by decide] at hPost
  refine hPost.bind fun s7 m7 ⟨hs7, hm7, hld7, _, _⟩ => ?_
  subst m7; subst hs7
  let st7 : BioCoreState :=
    ⟨0x0528#32, ⟨ra0, 0x0f70#32, b3, b4, b5, b6, b7, b8, b9, 0x0f90#32, 0x0f90#32, b12, b13,
      cmd, b15⟩, b26, b27, false, none⟩
  have hTail := coreIoExec_jal 1 0x0528 .x0 (-40) 2 0x052a#32 0x0500#32 st7 m6
    chk_c1McTail (by decide) (by decide) hld7 rfl rfl rfl
  dsimp only [st7, X25519_1Bio.setSReg, BioRegs.set] at hTail
  refine hTail.bind fun s8 m8 ⟨hs8, hm8, hld8, _, _⟩ => ?_
  subst m8; subst hs8
  let st8 : BioCoreState :=
    ⟨0x0500#32, ⟨ra0, 0x0f70#32, b3, b4, b5, b6, b7, b8, b9, 0x0f90#32, 0x0f90#32, b12, b13,
      cmd, b15⟩, b26, b27, false, none⟩
  have hAs2 := c1_addsub_ct_exec st8 m6 m1 m0 hm1Len hm0Len
    ⟨by dsimp [st8]; decide, by dsimp [st8], by dsimp [st8]; decide⟩
    ⟨by dsimp [st8], by dsimp [st8]; decide⟩ (.inl rfl) hrdM1
    hld8 rfl rfl rfl
  dsimp only [st8] at hAs2
  refine hAs2.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc', _, hx2', _, hrdH⟩ => ?_
  have hhLen : (c1AddSubCtOut cmd.msb m1 m0).length = 8 :=
    c1AddSubCtOut_length cmd.msb m1 m0 hm1Len hm0Len
  have hAg8 : imemAgreeOutside m6 m (0x0f90 / 4) (0x0f90 / 4 + 8) := by
    rw [hm]; exact imemAgreeOutside_writeWords (by decide) (by decide)
      (by rw [hhLen]; decide) (by rw [hhLen]; decide)
  refine ⟨hrdH,
    (readWords_agree_out1 m6 m 0x0fd0#32 9 (0x0f90 / 4) (0x0f90 / 4 + 8)
      (by decide) (by decide) hAg8 (.inr (by decide))).trans hrdB6,
    ?_, ?_, hld, hnt', hnp', hpc', hx2'⟩
  · rw [hm, readWord_writeWords_outside1 m6 0x0f90#32 _ _ (by decide)
      (by rw [hhLen]; decide) (.inr (by rw [hhLen]; decide)), hJ6]
  · rw [hm, readWord_writeWords_outside1 m6 0x0f90#32 _ _ (by decide)
      (by rw [hhLen]; decide) (.inr (by rw [hhLen]; decide)), hCl6]

/-- Exact `CoreIoExec` for `.Lc1_madd_lo` (`0x064c -> 0x05f4 / 0x0668`, `sp = 0x0f70`). -/
theorem c1_madd_lo_full_exec (st : BioCoreState) (im : Imem) (cmdLo : BitVec 32)
    (y x m0 gL : List (BitVec 32)) (j : Nat)
    (hcmd : isC2TblCmd cmdLo) (hyLen : y.length = 8) (hxLen : x.length = 8)
    (hm0Len : m0.length = 8) (hgLen : gL.length = 8) (hj : j ≤ 21)
    (hrdY : readWords im 0x0f70#32 8 = y)
    (hrdJ : im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hrdCmd : im.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x064c#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    let hL := (c1MaddCoreOut cmdLo y x m0).2
    CoreIoExec (activeCoreId 1)
      ([(0x064c#32, .pure), (0x064e#32, .pure)] ++ c1MaddCoreTr cmdLo y x m0 ++
       c1MaddLoTailTrace gL)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = feMulWords gL hL ∧
        readWords m 0x0fd0#32 9 = readWords im 0x0fd0#32 9 ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x0668#32 else 0x05f4#32) ∧ s.regs.X2 = 0x0f70#32) := by
  dsimp only
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr; subst pwb; subst pc0; subst r2
  let st0 : BioCoreState :=
    ⟨0x064c#32, ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hTr : [(0x064c#32, .pure), (0x064e#32, .pure)] ++ c1MaddCoreTr cmdLo y x m0 ++
      c1MaddLoTailTrace gL =
      [(0x064c#32, .pure)] ++ ([(0x064e#32, .pure)] ++
      (c1MaddCoreTr cmdLo y x m0 ++ c1MaddLoTailTrace gL)) := by
    simp only [List.cons_append, List.nil_append]
  rw [hTr]
  have hLw := coreIoExec_of_slBlock 1 0x064c 1 _ st0 im [] dec_c1MlLwCmd
    hload rfl rfl rfl (by
      dsimp [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide⟩, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLw
  simp only [show (140 : Int64).toBitVec.setWidth 32 = 140#32 by decide,
    show (0x0f70#32 : BitVec 32) + 140#32 = 0x0ffc#32 by decide, hrdCmd,
    show (0x064c#32 : BitVec 32) + 2#32 = 0x064e#32 by decide] at hLw
  refine hLw.bind fun s1 m1' ⟨hs1, hm1', hld1, _, _⟩ => ?_
  subst m1'; subst hs1
  let st1 : BioCoreState :=
    ⟨0x064e#32, ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, cmdLo, r15⟩,
     r26, r27, false, none⟩
  have hCall := coreIoExec_jal 1 0x064e .x1 (-324) 2 0x0650#32 0x050a#32 st1 im
    chk_c1CallMcLo (by decide) (by decide) hld1 rfl rfl rfl
  dsimp only [st1, X25519_1Bio.setSReg, BioRegs.set] at hCall
  refine hCall.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2; subst hs2
  let st2 : BioCoreState :=
    ⟨0x050a#32, ⟨0x0650#32, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, cmdLo, r15⟩,
     r26, r27, false, none⟩
  have hMc := c1_madd_core_exec st2 im cmdLo y x m0 hcmd hyLen hxLen hm0Len hrdY
    hld2 rfl rfl rfl rfl rfl
  dsimp only [st2] at hMc
  refine hMc.bind fun s3 m3 ⟨hrdHl, hrdB3, hrdJ3, _, hld3, hnt3, hnp3, hpc3, hx2_3⟩ => ?_
  have hhLen : (c1MaddCoreOut cmdLo y x m0).2.length = 8 := by
    have := congrArg List.length hrdHl; simpa [readWords_length] using this.symm
  have hpc3' : s3.pc = 0x0650#32 := by rw [hpc3]; decide
  have hTail := c1_madd_lo_tail_exec s3 m3 gL (c1MaddCoreOut cmdLo y x m0).2 j hgLen hhLen hj
    hrdHl (hrdJ3.trans hrdJ) hld3 hnt3 hnp3 hpc3' hx2_3
  exact hTail.conseq (fun _ _ h => h) fun s m ⟨hrdY', hrdB', hrdJ', hld, hnt', hnp', hpc', hx2'⟩ =>
    ⟨hrdY', hrdB'.trans hrdB3, hrdJ', hld, hnt', hnp', hpc', hx2'⟩

/-- Exact `CoreIoExec` for one `.Lc1_loop` iteration (`0x05f4 -> 0x05f4 / 0x0668`). -/
theorem c1_loop_iter_exec (st : BioCoreState) (im : Imem)
    (bs y0 : List (BitVec 32)) (inp : C1IterInputs) (j : Nat)
    (hbLen : bs.length = 9) (hyLen : y0.length = 8) (hV : inp.Valid) (hj : j ≤ 20)
    (hrdY : readWords im 0x0f70#32 8 = y0)
    (hrdB : readWords im 0x0fd0#32 9 = bs)
    (hrdJ : im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05f4#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    CoreIoExec (activeCoreId 1) (c1LoopIterTrace (limbs32Val bs) j y0 inp)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = c1IterNextY (limbs32Val bs) j y0 inp ∧
        readWords m 0x0fd0#32 9 = bs ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x0668#32 else 0x05f4#32) ∧ s.regs.X2 = 0x0f70#32) := by
  rcases hV with ⟨haL, hhL, hf'L, hx1L, hm0hL, hghL, hx2L, hm0lL, hglL⟩
  let b := limbs32Val bs
  let bB := feMulWords y0 y0
  let g' := pfSub8 inp.aA bB
  let y1 := feMulWords g' inp.h'
  let cmdHi := combCmdWord ⟨1, by decide⟩ b j
  let cmdLo := combCmdWord ⟨0, by decide⟩ b j
  let hH := (c1MaddCoreOut cmdHi y1 inp.x1 inp.m0H).2
  let y2 := feMulWords inp.gH hH
  have hbL : bB.length = 8 := (feMulWords_spec y0 y0 hyLen hyLen).1
  have hgL : g'.length = 8 := (pfSub8_mod haL hbL).1
  have hy1L : y1.length = 8 := (feMulWords_spec g' inp.h' hgL hhL).1
  have hch : isC2TblCmd cmdHi := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b j
  have hcl : isC2TblCmd cmdLo := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b j
  have hhhL : hH.length = 8 := c1AddSubCtOut_length cmdHi.msb _ inp.m0H
    (feMulWords_spec _ _ (c1AddSubCtOut_length cmdHi.msb y1 inp.x1 hy1L hx1L)
      (c1TblWords_length cmdHi hch)).1 hm0hL
  have hy2L : y2.length = 8 := (feMulWords_spec inp.gH hH hghL hhhL).1
  have hTr : c1LoopIterTrace b j y0 inp =
      c1LoopW0Trace y0 ++
      ([(0x0600#32, .pure)] ++
       (feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ bB inp.aA ++
        (c1LoopW1Trace inp.h' g' cmdHi cmdLo ++
         (c1LoopW2Trace inp.f' (feMulWords inp.f' g') cmdHi cmdLo ++
          ([(0x0632#32, .pure)] ++
           (c1MaddCoreTr cmdHi y1 inp.x1 inp.m0H ++
            (c1LoopW4Trace inp.gH hH ++
             ([(0x064c#32, .pure), (0x064e#32, .pure)] ++
              c1MaddCoreTr cmdLo y2 inp.x2 inp.m0L ++ c1MaddLoTailTrace inp.gL)))))))) := by
    simp only [c1LoopIterTrace, List.cons_append, List.nil_append, List.append_assoc]
    rfl
  rw [hTr]
  have hW0 := c1_loop_w0_exec st im y0 hyLen hrdY hload hnt hnp hpc hx2
  refine hW0.bind fun s1 m1 ⟨hrdB0, hrdBs1, hrdJ1, hld1, hnt1, hnp1, hpc1, hx2_1, hx10_1,
      hx11_1⟩ => ?_
  have hCallSub := coreIoExec_jal 1 0x0600 .x1 (-1528) 2 0x0602#32 0x0008#32 s1 m1
    chk_c1W1Sub (by decide) (by decide) hld1 hnt1 hnp1 hpc1
  refine hCallSub.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2
  have hs2V : s2.regs.X1 = 0x0602#32 ∧ s2.regs.X2 = 0x0f70#32 ∧ s2.regs.X10 = 0x0fb0#32 ∧
      s2.regs.X11 = 0x0f70#32 ∧ s2.pc = 0x0008#32 := by
    rw [hs2]; dsimp [X25519_1Bio.setSReg, BioRegs.set]; exact ⟨rfl, hx2_1, hx10_1, hx11_1, rfl⟩
  have hSub := fe_sub_ba_fifo_exec 1 (.inr rfl) s2 m1 bB inp.aA hbL haL
    (by rw [hs2V.2.2.1]; exact ⟨by decide, by decide, by decide⟩)
    (by rw [hs2V.2.2.2.1]; exact ⟨by decide, by decide⟩)
    (.inr (by rw [hs2V.2.2.1, hs2V.2.2.2.1]; exact .inr (by decide)))
    (by rw [hs2V.2.2.2.1]; exact hrdB0)
    hld2 (by rw [hs2]; exact hnt1) (by rw [hs2]; exact hnp1) hs2V.2.2.2.2
  refine hSub.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, _, hx2_3, _, _, _, _, _, _, _, _,
      hrdG', _⟩ => ?_
  rw [hs2V.2.2.1] at hm3 hrdG'
  rw [hs2V.2.1] at hx2_3
  have hpc3' : s3.pc = 0x0602#32 := by rw [hpc3, hs2V.1]; decide
  have hAg3 : imemAgreeOutside m1 m3 (0x0fb0 / 4) (0x0fb0 / 4 + 8) := by
    rw [hm3]; exact imemAgreeOutside_writeWords (by decide) (by decide)
      (by rw [hgL]; decide) (by rw [hgL]; decide)
  have hrdBs3 : readWords m3 0x0fd0#32 9 = bs := by
    rw [← hrdB, ← hrdBs1]
    exact readWords_agree_out1 m1 m3 0x0fd0#32 9 (0x0fb0 / 4) (0x0fb0 / 4 + 8)
      (by decide) (by decide) hAg3 (.inr (by decide))
  have hrdJ3 : m3.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hm3, readWord_writeWords_outside1 m1 0x0fb0#32 g' _ (by decide)
      (by rw [hgL]; decide) (.inr (by rw [hgL]; decide)), hrdJ1, hrdJ]
  have hW1 := c1_loop_w1_exec s3 m3 inp.h' g' bs j hhL hgL hbLen (by omega)
    hrdG' hrdBs3 hrdJ3 hld3 hnt3 hnp3 hpc3' hx2_3
  refine hW1.bind fun s4 m4 ⟨hrdY1, hrdG4, hrdBs4, hrdJ4, hrdHi4, hrdLo4, hld4, hnt4, hnp4,
      hpc4, hx2_4⟩ => ?_
  have hW2 := c1_loop_w2_exec s4 m4 inp.f' g' cmdHi cmdLo hf'L hgL hrdG4 hrdHi4 hrdLo4
    hld4 hnt4 hnp4 hpc4 hx2_4
  refine hW2.bind fun s5 m5 ⟨hrdY5, hrdBs5, hrdJ5, hrdLo5, hld5, hnt5, hnp5, hpc5, hx2_5,
      hx14_5⟩ => ?_
  have hCallMcH := coreIoExec_jal 1 0x0632 .x1 (-296) 2 0x0634#32 0x050a#32 s5 m5
    chk_c1CallMcHi (by decide) (by decide) hld5 hnt5 hnp5 hpc5
  refine hCallMcH.bind fun s6 m6 ⟨hs6, hm6, hld6, _, _⟩ => ?_
  subst m6
  have hs6Ra : s6.regs.X1 = 0x0634#32 := by rw [hs6]; rfl
  have hMcH := c1_madd_core_exec s6 m5 cmdHi y1 inp.x1 inp.m0H hch hy1L hx1L hm0hL
    (hrdY5.trans hrdY1) hld6 (by rw [hs6]; exact hnt5) (by rw [hs6]; exact hnp5)
    (by rw [hs6]) (by rw [hs6]; exact hx2_5) (by rw [hs6]; exact hx14_5)
  refine hMcH.bind fun s7 m7 ⟨hrdHh, hrdBs7, hrdJ7, hrdLo7, hld7, hnt7, hnp7, hpc7, hx2_7⟩ => ?_
  have hpc7' : s7.pc = 0x0634#32 := by rw [hpc7, hs6Ra]; decide
  have hW4 := c1_loop_w4_exec s7 m7 hH inp.gH hhhL hghL hrdHh hld7 hnt7 hnp7 hpc7' hx2_7
  refine hW4.bind fun s8 m8 ⟨hrdY2, hrdBs8, hrdJ8, hrdLo8, hld8, hnt8, hnp8, hpc8, hx2_8⟩ => ?_
  have hMl := c1_madd_lo_full_exec s8 m8 cmdLo y2 inp.x2 inp.m0L inp.gL j
    hcl hy2L hx2L hm0lL hglL (by omega) hrdY2
    (hrdJ8.trans (hrdJ7.trans (hrdJ5.trans hrdJ4)))
    (hrdLo8.trans (hrdLo7.trans hrdLo5)) hld8 hnt8 hnp8 hpc8 hx2_8
  exact hMl.conseq (fun _ _ h => h) fun s m ⟨hrdY', hrdBs', hrdJ', hld, hnt', hnp', hpc', hx2'⟩ =>
    ⟨hrdY', hrdBs'.trans (hrdBs8.trans (hrdBs7.trans (hrdBs5.trans hrdBs4))),
      hrdJ', hld, hnt', hnp', hpc', hx2'⟩

private theorem c1_loop_run_exec (n : Nat) (b : Nat) (iters : List C1IterInputs)
    (bs y0 : List (BitVec 32)) (st : BioCoreState) (im : Imem)
    (hn1 : 1 ≤ n) (hn21 : n ≤ 21) (hLen : iters.length = n)
    (hbLen : bs.length = 9) (hbEq : limbs32Val bs = b) (hyLen : y0.length = 8)
    (hAllV : ∀ inp ∈ iters, inp.Valid)
    (hrdY : readWords im 0x0f70#32 8 = y0)
    (hrdB : readWords im 0x0fd0#32 9 = bs)
    (hrdJ : im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 (n - 1))
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05f4#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    let r := c1LoopRun b y0 iters
    CoreIoExec (activeCoreId 1) r.1
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        r.2.length = 8 ∧ readWords m 0x0f70#32 8 = r.2 ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0668#32 ∧ s.regs.X2 = 0x0f70#32) := by
  subst hbEq
  induction n generalizing iters y0 st im with
  | zero => omega
  | succ k ih =>
    cases iters with
    | nil => simp at hLen
    | cons inp rest =>
      have hrLen : rest.length = k := by simpa using hLen
      dsimp only [c1LoopRun]
      rw [hrLen]
      have hV := hAllV inp (List.mem_cons_self ..)
      have hStep := c1_loop_iter_exec st im bs y0 inp k hbLen hyLen hV (by omega)
        hrdY hrdB (by simpa using hrdJ) hload hnt hnp hpc hx2
      refine hStep.bind fun s1 m1 ⟨hrdY1, hrdB1, hrdJ1, hld1, hnt1, hnp1, hpc1, hx2_1⟩ => ?_
      have hy1Len : (c1IterNextY (limbs32Val bs) k y0 inp).length = 8 := by
        have := congrArg List.length hrdY1; simpa [readWords_length] using this.symm
      cases k with
      | zero =>
        cases rest with
        | cons _ _ => simp at hrLen
        | nil =>
          exact .nil fun s m ⟨hs, hm⟩ => by
            subst hs; subst hm
            exact ⟨hy1Len, hrdY1, hld1, hnt1, hnp1, by simpa using hpc1, hx2_1⟩
      | succ k' =>
        exact ih rest (c1IterNextY (limbs32Val bs) (k' + 1) y0 inp) s1 m1 (by omega) (by omega)
          hrLen hy1Len (fun a ha => hAllV a (List.mem_cons_of_mem _ ha))
          hrdY1 hrdB1 (by simpa using hrdJ1) hld1 hnt1 hnp1 (by simpa using hpc1) hx2_1

private theorem c1_comb_to_phase4_aux (st : BioCoreState) (im : Imem)
    (rs : List (BitVec 32)) (b : Nat) (cmdHi21 cmdLo21 : BitVec 32)
    (ymx21 y2Init x2Init m0Lo21 gLo21 : List (BitVec 32))
    (iters : List C1IterInputs) (zf : List (BitVec 32))
    (hch21 : isC2TblCmd cmdHi21) (hcl21 : isC2TblCmd cmdLo21)
    (hAnd21 : cmdHi21 &&& 0x7ff#32 = cmdHi21)
    (hymxL : ymx21.length = 8) (hy2L : y2Init.length = 8)
    (hx2L : x2Init.length = 8) (hm0L : m0Lo21.length = 8) (hglL : gLo21.length = 8)
    (hItLen : iters.length = 21) (hAllV : ∀ inp ∈ iters, inp.Valid) (hzfL : zf.length = 8)
    (hStart :
      CoreIoExec (activeCoreId 1) (c1StartOddCmdsTrace rs cmdHi21 cmdLo21)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          limbs32Val (readWords m 0x0fd0#32 9) = b ∧
          m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = 21#32 ∧
          m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdHi21 ∧
          m.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 ∧
          coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x05e4#32 ∧ s.regs.X2 = 0x0f70#32 ∧
          s.regs.X10 = 0x0f90#32 ∧ s.regs.X11 = cmdHi21 + 0x700#32)) :
    let hInit := pfAdd8 (c1TblWords cmdHi21) ymx21
    let hLo21 := (c1MaddCoreOut cmdLo21 y2Init x2Init m0Lo21).2
    let y21 := feMulWords gLo21 hLo21
    let lp := c1LoopRun b y21 iters
    CoreIoExec (activeCoreId 1)
      (c1StartOddCmdsTrace rs cmdHi21 cmdLo21 ++
       [(0x05e4#32, .pure)] ++
       feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ (c1TblWords cmdHi21) ymx21 ++
       c1InitTailTrace hInit y2Init ++
       [(0x064c#32, .pure), (0x064e#32, .pure)] ++
       c1MaddCoreTr cmdLo21 y2Init x2Init m0Lo21 ++
       c1MaddLoTailTrace gLo21 ++
       lp.1 ++
       c1Phase4PrepTrace zf)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        lp.2.length = 8 ∧ readWords m 0x0f70#32 8 = lp.2 ∧
        readWords m 0x0f90#32 9 = c1Phase4FInitWords ∧
        readWords m 0x0fb4#32 9 = zf ++ [0#32] ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x068a#32 ∧ s.regs.X2 = 0x0f40#32 ∧ s.gpioMask = 20#32) := by
  dsimp only
  let hInit := pfAdd8 (c1TblWords cmdHi21) ymx21
  let hLo21 := (c1MaddCoreOut cmdLo21 y2Init x2Init m0Lo21).2
  let y21 := feMulWords gLo21 hLo21
  have htblL : (c1TblWords cmdHi21).length = 8 := c1TblWords_length cmdHi21 hch21
  have hhInitL : hInit.length = 8 := (pfAdd8_mod htblL hymxL).1
  have hTr :
      c1StartOddCmdsTrace rs cmdHi21 cmdLo21 ++
        [(0x05e4#32, .pure)] ++
        feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ (c1TblWords cmdHi21) ymx21 ++
        c1InitTailTrace hInit y2Init ++
        [(0x064c#32, .pure), (0x064e#32, .pure)] ++
        c1MaddCoreTr cmdLo21 y2Init x2Init m0Lo21 ++
        c1MaddLoTailTrace gLo21 ++
        (c1LoopRun b y21 iters).1 ++
        c1Phase4PrepTrace zf =
      c1StartOddCmdsTrace rs cmdHi21 cmdLo21 ++
      ([(0x05e4#32, .pure)] ++
       (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ (c1TblWords cmdHi21) ymx21 ++
        (c1InitTailTrace hInit y2Init ++
         (([(0x064c#32, .pure), (0x064e#32, .pure)] ++
           c1MaddCoreTr cmdLo21 y2Init x2Init m0Lo21 ++ c1MaddLoTailTrace gLo21) ++
          ((c1LoopRun b y21 iters).1 ++ c1Phase4PrepTrace zf))))) := by
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  refine hStart.bind fun s1 m1 ⟨hbVal1, hrdJ1, _, hrdCl1, hld1, hnt1, hnp1, hpc1, hx2_1,
      hx10_1, hx11_1⟩ => ?_
  let bs := readWords m1 0x0fd0#32 9
  have hbsLen : bs.length = 9 := readWords_length m1 0x0fd0#32 9
  have hCallAdd := coreIoExec_jal 1 0x05e4 .x1 (-1384) 2 0x05e6#32 0x007c#32 s1 m1
    chk_c1InitAdd (by decide) (by decide) hld1 hnt1 hnp1 hpc1
  refine hCallAdd.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2
  have hs2V : s2.regs.X1 = 0x05e6#32 ∧ s2.regs.X2 = 0x0f70#32 ∧ s2.regs.X10 = 0x0f90#32 ∧
      s2.regs.X11 = (cmdHi21 &&& 0x7ff#32) + 0x700#32 ∧ s2.pc = 0x007c#32 := by
    rw [hs2]; dsimp [X25519_1Bio.setSReg, BioRegs.set]
    exact ⟨rfl, hx2_1, hx10_1, by rw [hAnd21]; exact hx11_1, rfl⟩
  have hTblRng : isLocalWordRange ((cmdHi21 &&& 0x7ff#32) + 0x700#32) 8 ∧
      rangesDisjoint 0x0f90#32 32 ((cmdHi21 &&& 0x7ff#32) + 0x700#32) 32 := by
    rcases hch21 with ⟨hmod, hlt⟩
    have hToN : ((cmdHi21 &&& 0x7ff#32) + 0x700#32).toNat =
        (cmdHi21 &&& 0x7ff#32).toNat + 0x700 := by
      rw [BitVec.toNat_add, show (0x700#32 : BitVec 32).toNat = 0x700 by decide]; omega
    have h90 : (0x0f90#32 : BitVec 32).toNat = 0x0f90 := by decide
    exact ⟨⟨by omega, by omega⟩, .inr (by rw [hToN, h90]; omega)⟩
  have hAdd := fe_add_fifo_exec 1 (.inr rfl) s2 m1 (c1TblWords cmdHi21) ymx21 htblL hymxL
    (by rw [hs2V.2.2.1]; exact ⟨by decide, by decide, by decide⟩)
    (by rw [hs2V.2.2.2.1]; exact hTblRng.1)
    (.inr (by rw [hs2V.2.2.1, hs2V.2.2.2.1]; exact hTblRng.2))
    (by rw [hs2V.2.2.2.1]; exact c1TblWords_rodata m1 cmdHi21 hld2 hch21)
    hld2 (by rw [hs2]; exact hnt1) (by rw [hs2]; exact hnp1) hs2V.2.2.2.2
  refine hAdd.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, _, hx2_3, _, _, _, _, hx10_3, _, _, _,
      hrdH, _⟩ => ?_
  rw [hs2V.2.2.1] at hm3 hx10_3 hrdH
  rw [hs2V.2.1] at hx2_3
  have hpc3' : s3.pc = 0x05e6#32 := by rw [hpc3, hs2V.1]; decide
  have hAg3 : imemAgreeOutside m1 m3 (0x0f90 / 4) (0x0f90 / 4 + 8) := by
    rw [hm3]; exact imemAgreeOutside_writeWords (by decide) (by decide)
      (by rw [hhInitL]; decide) (by rw [hhInitL]; decide)
  have hrdB3 : readWords m3 0x0fd0#32 9 = bs :=
    readWords_agree_out1 m1 m3 0x0fd0#32 9 (0x0f90 / 4) (0x0f90 / 4 + 8)
      (by decide) (by decide) hAg3 (.inr (by decide))
  have hrdJ3 : m3.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = 21#32 := by
    rw [hAg3 _ (.inr (by decide)), hrdJ1]
  have hrdCl3 : m3.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hAg3 _ (.inr (by decide)), hrdCl1]
  have hTail := c1_init_tail_exec s3 m3 hInit y2Init hy2L hrdH hld3 hnt3 hnp3 hpc3' hx2_3 hx10_3
  refine hTail.bind fun s4 m4 ⟨hrdY4, hAg4, hld4, hnt4, hnp4, hpc4, hx2_4⟩ => ?_
  have hrdB4 : readWords m4 0x0fd0#32 9 = bs := by
    rw [← hrdB3]
    exact readWords_agree_out1 m3 m4 0x0fd0#32 9 (0x0f70 / 4) (0x0f70 / 4 + 8)
      (by decide) (by decide) hAg4 (.inr (by decide))
  have hrdJ4 : m4.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = 21#32 := by
    rw [hAg4 _ (.inr (by decide)), hrdJ3]
  have hrdCl4 : m4.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hAg4 _ (.inr (by decide)), hrdCl3]
  have hMl21 := c1_madd_lo_full_exec s4 m4 cmdLo21 y2Init x2Init m0Lo21 gLo21 21
    hcl21 hy2L hx2L hm0L hglL (by omega) hrdY4 hrdJ4 hrdCl4 hld4 hnt4 hnp4 hpc4 hx2_4
  refine hMl21.bind fun s5 m5 ⟨hrdY5, hrdB5, hrdJ5, hld5, hnt5, hnp5, hpc5, hx2_5⟩ => ?_
  have hy21L : y21.length = 8 := by
    have := congrArg List.length hrdY5; simpa [readWords_length] using this.symm
  have hLp := c1_loop_run_exec 21 b iters bs y21 s5 m5 (by omega) (by omega) hItLen hbsLen hbVal1
    hy21L hAllV hrdY5 (hrdB5.trans hrdB4) (by simpa using hrdJ5) hld5 hnt5 hnp5
    (by simpa using hpc5) hx2_5
  refine hLp.bind fun s6 m6 ⟨hyFinL, hrdYFin, hld6, hnt6, hnp6, hpc6, hx2_6⟩ => ?_
  have hP4 := c1_phase4_prep_exec s6 m6 zf hzfL hld6 hnt6 hnp6 hpc6 hx2_6
  refine hP4.conseq (fun _ _ h => h) fun s m ⟨hrdF, hrdG, hAg, hld, hnt', hnp', hpc',
      hx2', hx26⟩ => ?_
  have hrdY7 : readWords m 0x0f70#32 8 = (c1LoopRun b y21 iters).2 := by
    rw [← hrdYFin]
    exact readWords_agree_out1 m6 m 0x0f70#32 8 (0x0f90 / 4) (0x0fd8 / 4)
      (by decide) (by decide) hAg (.inl (by decide))
  exact ⟨hyFinL, hrdY7, hrdF, hrdG, hld, hnt', hnp', hpc', hx2', hx26⟩

/-- **Full Core 1 Comb + Phase 4 Prep Execution (`c1_comb_to_phase4_exec`, `0x0000 -> 0x068a`):**
Runs `ed25519_3core_c1` from reset through odd-adjust, `j = 21` init + `madd_lo`, all 21 `.Lc1_loop`
iterations, and `c1_phase4_prep`, leaving `Y` at `0x0f70`, `f = p25519` at `0x0f90`,
`g = zf ++ [0]` at `0x0fb4`, `x26 = 20`, `sp = 0x0f40`, `pc = 0x068a`. -/
theorem c1_comb_to_phase4_exec (st : BioCoreState) (im : Imem)
    (rs : List (BitVec 32)) (ymx21 y2Init x2Init m0Lo21 gLo21 : List (BitVec 32))
    (iters : List C1IterInputs) (zf : List (BitVec 32))
    (hrLen : rs.length = 8) (hymxL : ymx21.length = 8) (hy2L : y2Init.length = 8)
    (hx2L : x2Init.length = 8) (hm0L : m0Lo21.length = 8) (hglL : gLo21.length = 8)
    (hItLen : iters.length = 21) (hAllV : ∀ inp ∈ iters, inp.Valid) (hzfL : zf.length = 8)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    let r := c1CombToPhase4 rs ymx21 y2Init x2Init m0Lo21 gLo21 iters zf
    CoreIoExec (activeCoreId 1) r.1
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        r.2.length = 8 ∧ readWords m 0x0f70#32 8 = r.2 ∧
        readWords m 0x0f90#32 9 = c1Phase4FInitWords ∧
        readWords m 0x0fb4#32 9 = zf ++ [0#32] ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x068a#32 ∧ s.regs.X2 = 0x0f40#32 ∧ s.gpioMask = 20#32) :=
  let b := combBits 264 (oddAdjustL (limbs32Val rs))
  c1_comb_to_phase4_aux st im rs b
    (combCmdWord ⟨1, by decide⟩ b 21) (combCmdWord ⟨0, by decide⟩ b 21)
    ymx21 y2Init x2Init m0Lo21 gLo21 iters zf
    (combCmdWord_isC2TblCmd ⟨1, by decide⟩ b 21)
    (combCmdWord_isC2TblCmd ⟨0, by decide⟩ b 21)
    (cmdHi21_and_7ff_eq (limbs32Val rs) (by
      have := limbs32Val_lt_pow rs; rw [hrLen] at this; exact this))
    hymxL hy2L hx2L hm0L hglL hItLen hAllV hzfL
    (c1_start_odd_cmds_exec st im rs hrLen hload hnt hnp hpc)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
