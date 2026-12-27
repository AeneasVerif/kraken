/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnEventNet
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedAddSub
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 0 Full Comb & Phase 4 Prep Driver (`Ed25519_3Bio.Core0CombDriver`)

Connects all verified Core 0 stages from reset (`pc = 0`) through scalar forward, `j = 21` init,
`j = 21` `.Lc0_madd_lo`, all 21 iterations of `.Lc0_loop` (`j = 20..0`), and `c0_phase4_prep`
(`0x068e..0x06ac`), ready for the 20-round SafeGCD loop `.Lc0_sg_loop`:
1. `c0_addsub_ct_exec` (`0x05c8 -> ret`): RTL-cycle-balanced `bltz a4` dispatch between
   `fe_sub_ba_fifo` (`neg = false`) and `fe_add_fifo` (`neg = true`).
2. `c0_madd_core_exec` (`0x05d2 -> ret`): `U0 -> M0 = U0 * tbl_ymx[cmd] -> E`.
3. `c0_comb_to_phase4_exec` (`0x0000 -> 0x06ac`): full Phases 1–4 prep `CoreIoExec` preserving
   `X` at `0x0f90`, `d = 0` at `0x0fb0`, `e = inv2` at `0x0fd0`, `0x0ff8 = 20`, `x26 = 96`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside)

@[expose] public section

/-! ## 1. Core 0 Table Words, `c0_addsub_ct`, `c0_madd_core`, and Comb Loop Traces -/

/-- Exact 8-word `tbl_ymx` entry addressed by `cmd` in `ed25519_3core_c0.rodataWords`. -/
noncomputable def c0TblWords (cmd : BitVec 32) : List (BitVec 32) :=
  (ed25519_3core_c0.rodataWords.drop ((cmd &&& 0x7ff#32).toNat / 4)).take 8

theorem c0TblWords_length (cmd : BitVec 32) (hcmd : isC2TblCmd cmd) :
    (c0TblWords cmd).length = 8 := by
  have hlen : ed25519_3core_c0.rodataWords.length = 512 := coreRodataLen_exact 0
  dsimp only [c0TblWords]
  simp only [List.length_take, List.length_drop, hlen]
  rcases hcmd with ⟨_, hlt⟩
  omega

theorem c0TblWords_rodata (im : Imem) (cmd : BitVec 32)
    (hload : coreImemLoaded 0 im) (hcmd : isC2TblCmd cmd) :
    readWords im ((cmd &&& 0x7ff#32) + 0x73c#32) 8 = c0TblWords cmd := by
  rcases hcmd with ⟨hmod, hlt⟩
  have hoff : (cmd &&& 0x7ff#32).toNat / 4 + 8 ≤ coreRodataLen 0 := by
    have : coreRodataLen 0 = 512 := rfl
    omega
  have haddr : (cmd &&& 0x7ff#32) + 0x73c#32 =
      BitVec.ofNat 32 (coreRodataBase 0 + 4 * ((cmd &&& 0x7ff#32).toNat / 4)) := by
    apply BitVec.eq_of_toNat_eq
    have hb : coreRodataBase 0 = 0x073c := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  rw [haddr]
  exact readWords_rodata8 0 im ((cmd &&& 0x7ff#32).toNat / 4) hload hoff

/-- Functional output of `c0_addsub_ct` for sign bit `neg`: `pfAdd8` if `neg`, else `pfSub8`. -/
def c0AddSubCtOut (neg : Bool) (loc rem : List (BitVec 32)) : List (BitVec 32) :=
  if neg then pfAdd8 loc rem else pfSub8 rem loc

theorem c0AddSubCtOut_length (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    (c0AddSubCtOut neg loc rem).length = 8 := by
  cases neg with
  | true => exact (pfAdd8_mod hl hr).1
  | false => exact (pfSub8_mod hr hl).1

/-- Exact IO trace of `c0_addsub_ct` (`0x05c8 -> ret`). -/
noncomputable def c0AddSubCtTr (neg : Bool) (loc rem : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  if neg then
    [(0x05c8#32, .pure), (0x05d0#32, .pure)] ++
    feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ loc rem
  else
    [(0x05c8#32, .pure), (0x05cc#32, .pure), (0x05ce#32, .pure)] ++
    feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ loc rem

theorem c0AddSubCtTr_pcs (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    (c0AddSubCtTr neg loc rem).map Prod.fst = c0AddSubCtPcs neg := by
  cases neg with
  | true =>
    simp only [c0AddSubCtTr, c0AddSubCtPcs, ↓reduceIte, List.map_append,
      feAddFifoTr_pcs _ _ loc rem hl hr]
    rfl
  | false =>
    simp only [c0AddSubCtTr, c0AddSubCtPcs, Bool.false_eq_true, ↓reduceIte, List.map_append,
      feSubBaFifoTr_pcs _ _ loc rem hl hr]
    rfl

/-- Functional output of `c0_madd_core` given `(cmd, x, y, m1)`. -/
noncomputable def c0MaddCoreOut (cmd : BitVec 32) (x y m1 : List (BitVec 32)) :
    List (BitVec 32) × List (BitVec 32) :=
  let u0 := c0AddSubCtOut cmd.msb x y
  let m0 := feMulWords u0 (c0TblWords cmd)
  (m0, c0AddSubCtOut cmd.msb m0 m1)

/-- Exact IO trace of `c0_madd_core` (`0x05d2 -> ret`). -/
noncomputable def c0MaddCoreTr (cmd : BitVec 32) (x y m1 : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  let u0 := c0AddSubCtOut cmd.msb x y
  let m0 := feMulWords u0 (c0TblWords cmd)
  pureOffsTrace 0 [0x05d2, 0x05d4, 0x05d6, 0x05d8, 0x05da] ++
  c0AddSubCtTr cmd.msb x y ++
  pureOffsTrace 0 [0x05dc, 0x05de, 0x05e2, 0x05e6, 0x05e8] ++
  feMulMemTrace 0 ++
  pureOffsTrace 0 [0x05ea, 0x05ec, 0x05ee, 0x05f0] ++
  c0AddSubCtTr cmd.msb m0 m1

/-- External FIFO inputs consumed by Core 0 during one iteration of `.Lc0_loop`. -/
structure C0IterInputs where
  bB    : List (BitVec 32)  -- W0->W1: B from Core 1 via FIFO0
  sC2   : List (BitVec 32)  -- W1: S from Core 2 via FIFO2 (7f)
  f'    : List (BitVec 32)  -- W2: F' from Core 2 via FIFO0
  cmdHi : BitVec 32         -- W2: cmd_hi from Core 1 via FIFO0
  cmdLo : BitVec 32         -- W2: cmd_lo from Core 1 via FIFO0
  y1    : List (BitVec 32)  -- W2->W3: Y1 from Core 1 via FIFO0
  m1H   : List (BitVec 32)  -- W3: M1_h from Core 1 via FIFO0
  fH    : List (BitVec 32)  -- W4: F_h from Core 2 via FIFO2
  y2    : List (BitVec 32)  -- W5: Y2 from Core 1 via FIFO0
  m1L   : List (BitVec 32)  -- W5: M1_l from Core 1 via FIFO0
  fL    : List (BitVec 32)  -- W6: F_l from Core 2 via FIFO2

/-- All 8-word lengths and table-command bounds for a `C0IterInputs` record. -/
def C0IterInputs.Valid (inp : C0IterInputs) : Prop :=
  inp.bB.length = 8 ∧ inp.sC2.length = 8 ∧ inp.f'.length = 8 ∧
  isC2TblCmd inp.cmdHi ∧ isC2TblCmd inp.cmdLo ∧
  inp.y1.length = 8 ∧ inp.m1H.length = 8 ∧ inp.fH.length = 8 ∧
  inp.y2.length = 8 ∧ inp.m1L.length = 8 ∧ inp.fL.length = 8

/-- Next `X` value after one `.Lc0_loop` iteration (`0x0624 -> 0x0624 / 0x068e`). -/
noncomputable def c0IterNextX (x0 : List (BitVec 32)) (inp : C0IterInputs) : List (BitVec 32) :=
  let aA := feMulWords x0 x0
  let h' := pfAdd8 aA inp.bB
  let e' := pfSub8 h' inp.sC2
  let x1 := feMulWords e' inp.f'
  let eH := (c0MaddCoreOut inp.cmdHi x1 inp.y1 inp.m1H).2
  let x2 := feMulWords eH inp.fH
  let eL := (c0MaddCoreOut inp.cmdLo x2 inp.y2 inp.m1L).2
  feMulWords inp.fL eL

/-- Exact IO trace for one `.Lc0_loop` iteration (`0x0624 -> 0x0624 / 0x068e`). -/
noncomputable def c0LoopIterTrace (x0 : List (BitVec 32)) (inp : C0IterInputs) :
    List (BitVec 32 × BioIoOp) :=
  let aA := feMulWords x0 x0
  let h' := pfAdd8 aA inp.bB
  let e' := pfSub8 h' inp.sC2
  let x1 := feMulWords e' inp.f'
  let eH := (c0MaddCoreOut inp.cmdHi x1 inp.y1 inp.m1H).2
  let x2 := feMulWords eH inp.fH
  c0LoopW0Trace x0 ++
  [(0x0630#32, .pure)] ++ feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ aA inp.bB ++
  [(0x0632#32, .pure), (0x0634#32, .pure)] ++ waitEvTrace 0x05be false 1#32 ++
  [(0x0636#32, .pure), (0x0638#32, .pure), (0x063a#32, .pure)] ++ feSubSFifoTr inp.sC2 ++
  c0LoopW1W2Trace h' (feMulWords e' h') inp.f' inp.cmdHi inp.cmdLo ++
  [(0x0658#32, .pure)] ++ c0MaddCoreTr inp.cmdHi x1 inp.y1 inp.m1H ++
  c0LoopW4Trace inp.fH eH ++
  [(0x0672#32, .pure), (0x0674#32, .pure)] ++ c0MaddCoreTr inp.cmdLo x2 inp.y2 inp.m1L ++
  c0MaddLoTailTrace inp.fL

/-- Multi-iteration `.Lc0_loop` trace & final `X` accumulator. -/
noncomputable def c0LoopRun : List (BitVec 32) → List C0IterInputs →
    List (BitVec 32 × BioIoOp) × List (BitVec 32)
  | x, [] => ([], x)
  | x, inp :: rest =>
    let x' := c0IterNextX x inp
    let r := c0LoopRun x' rest
    (c0LoopIterTrace x inp ++ r.1, r.2)

/-- Full Core 0 Phases 1–4 prep trace & final `X` (`0x0000 -> 0x06ac`). -/
noncomputable def c0CombToPhase4 (rs : List (BitVec 32)) (cmdHi21 cmdLo21 : BitVec 32)
    (ypx21 x2Init y2Init m1Lo21 fLo21 : List (BitVec 32)) (iters : List C0IterInputs)
    (inv2 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) × List (BitVec 32) :=
  let eInit := pfSub8 ypx21 (c0TblWords cmdHi21)
  let eLo21 := (c0MaddCoreOut cmdLo21 x2Init y2Init m1Lo21).2
  let x21 := feMulWords fLo21 eLo21
  let lp := c0LoopRun x21 iters
  (c0StartPopFwdTrace rs cmdHi21 cmdLo21 ++
   [(0x0610#32, .pure)] ++ feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (c0TblWords cmdHi21) ypx21 ++
   c0InitTailTrace eInit x2Init ++
   [(0x0672#32, .pure), (0x0674#32, .pure)] ++ c0MaddCoreTr cmdLo21 x2Init y2Init m1Lo21 ++
   c0MaddLoTailTrace fLo21 ++
   lp.1 ++
   c0Phase4PrepTrace inv2, lp.2)

end

/-! ## 2. Reflective Decode Certificates for Core 0 Comb Glue -/

private theorem chk_c0AsBltz : checkBranchAt 0 0x05c8 2 .x14 .x0 8 4 = true := by decide +kernel
private theorem dec_c0AsNop :
    decodeSLBlock 0 0x05cc 1 = some [(0x05cc, .nop, 2)] := by decide +kernel
private theorem chk_c0AsJSub : checkJalAt 0 0x05ce .x0 (-1478) 2 = true := by decide +kernel
private theorem chk_c0AsJAdd : checkJalAt 0 0x05d0 .x0 (-1364) 2 = true := by decide +kernel

private theorem dec_c0McPre :
    decodeSLBlock 0 0x05d2 4 = some
      [(0x05d2, .sw .x1 .x2 104, 2), (0x05d4, .sw .x14 .x2 64, 2),
       (0x05d6, .imm .addi .x10 .x2 32, 2), (0x05d8, .bin .add .x11 .x0 .x2, 2)] := by
  decide +kernel
private theorem chk_c0McCall1 : checkJalAt 0 0x05da .x1 (-18) 2 = true := by decide +kernel
private theorem dec_c0McMid :
    decodeSLBlock 0 0x05dc 4 = some
      [(0x05dc, .lw .x14 .x2 64, 2), (0x05de, .imm .andi .x13 .x14 2047, 4),
       (0x05e2, .imm .addi .x12 .x13 1852, 4), (0x05e6, .bin .add .x11 .x0 .x10, 2)] := by
  decide +kernel
private theorem chk_c0McCallMul : checkJalAt 0 0x05e8 .x1 (-1212) 2 = true := by decide +kernel
private theorem dec_c0McPost :
    decodeSLBlock 0 0x05ea 3 = some
      [(0x05ea, .lw .x14 .x2 64, 2), (0x05ec, .bin .add .x11 .x0 .x10, 2),
       (0x05ee, .lw .x1 .x2 104, 2)] := by decide +kernel
private theorem chk_c0McTail : checkJalAt 0 0x05f0 .x0 (-40) 2 = true := by decide +kernel

private theorem chk_c0InitSub : checkJalAt 0 0x0610 .x1 (-1544) 2 = true := by decide +kernel
private theorem chk_c0W1Add : checkJalAt 0 0x0630 .x1 (-1460) 2 = true := by decide +kernel
private theorem dec_c0W1Li1 :
    decodeSLBlock 0 0x0632 1 = some [(0x0632, .imm .addi .x10 .x0 1, 2)] := by decide +kernel
private theorem chk_c0W1Wait : checkJalAt 0 0x0634 .x1 (-118) 2 = true := by decide +kernel
private theorem dec_c0W1SubSArgs :
    decodeSLBlock 0 0x0636 2 = some
      [(0x0636, .imm .addi .x11 .x2 32, 2), (0x0638, .imm .addi .x10 .x2 64, 2)] := by
  decide +kernel
private theorem chk_c0W1SubS : checkJalAt 0 0x063a .x1 (-1370) 2 = true := by decide +kernel
private theorem chk_c0CallMcHi : checkJalAt 0 0x0658 .x1 (-134) 2 = true := by decide +kernel
private theorem dec_c0MlLwCmd :
    decodeSLBlock 0 0x0672 1 = some [(0x0672, .lw .x14 .x2 100, 2)] := by decide +kernel
private theorem chk_c0CallMcLo : checkJalAt 0 0x0674 .x1 (-162) 2 = true := by decide +kernel

private theorem bv32_slt_zero_eq_msb (x : BitVec 32) : x.slt 0#32 = x.msb := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.msb_eq_decide]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have hlt := x.isLt
    have h2 : ¬ (2 * x.toNat < 2 ^ 32) := by omega
    simp [h, h2]; omega
  · have h2 : 2 * x.toNat < 2 ^ 32 := by omega
    simp [h, h2]

private theorem readWord_writeWords_outside (im : Imem) (base : BitVec 32) (ws : List (BitVec 32))
    (w : BitVec 10) (hAl : base.toNat % 4 = 0) (hFit : base.toNat + 4 * ws.length ≤ 4096)
    (hOut : w.toNat < base.toNat / 4 ∨ base.toNat / 4 + ws.length ≤ w.toNat) :
    (writeWords im base ws).readWord w = im.readWord w :=
  imemAgreeOutside_writeWords hAl (by omega) (by omega) hFit w hOut

private theorem readWords_agree_out (m1 m2 : Imem) (base : BitVec 32) (n : Nat) (lo hi : Nat)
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

/-! ## 3. Core 0 `c0_addsub_ct`, `c0_madd_core`, Loop, and Phases 1–4 Prep Proofs -/

public section

/-- Exact `CoreIoExec` specification for Core 0 `c0_addsub_ct` (`0x05c8 -> ret`). -/
theorem c0_addsub_ct_exec (st : BioCoreState) (im : Imem) (loc rem : List (BitVec 32))
    (hloc : loc.length = 8) (hrem : rem.length = 8)
    (hDst : isCoreStackRange 0 st.regs.X10 8)
    (hSrc : isLocalWordRange st.regs.X11 8)
    (hRel : st.regs.X10 = st.regs.X11 ∨ rangesDisjoint st.regs.X10 32 st.regs.X11 32)
    (hRead : readWords im st.regs.X11 8 = loc)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05c8#32) :
    CoreIoExec (activeCoreId 0) (c0AddSubCtTr st.regs.X14.msb loc rem)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = writeWords im st.regs.X10 (c0AddSubCtOut st.regs.X14.msb loc rem) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st.regs.X1 &&& ~~~1#32 ∧ s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
        s.regs.X10 = st.regs.X10 ∧
        readWords m st.regs.X10 8 = c0AddSubCtOut st.regs.X14.msb loc rem) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hDst hSrc hRel hRead hnt hnp hpc ⊢
  subst tr; subst pwb; subst pc0
  let st0 : BioCoreState :=
    ⟨0x05c8#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
     r26, r27, false, none⟩
  have hBr := coreIoExec_branch 0 0x05c8 2 .x14 .x0 8 4 0x05d0#32 0x05cc#32 st0 im
    chk_c0AsBltz (by decide) (by decide) hload rfl rfl rfl
  have hTak : branchTaken 2 (X25519_1Bio.getSReg st0 .x14) (X25519_1Bio.getSReg st0 .x0) =
      cmd.msb := bv32_slt_zero_eq_msb cmd
  cases hNeg : cmd.msb with
  | true =>
    simp only [c0AddSubCtTr, c0AddSubCtOut, ↓reduceIte]
    have hTr : [(0x05c8#32, .pure), (0x05d0#32, .pure)] ++
        feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ loc rem =
        [(0x05c8#32, .pure)] ++ ([(0x05d0#32, .pure)] ++
        feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ loc rem) := rfl
    rw [hTr]
    refine hBr.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
    subst m1; subst hs1
    simp only [hTak, hNeg, ↓reduceIte]
    let st1 : BioCoreState :=
      ⟨0x05d0#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
       r26, r27, false, none⟩
    have hJ := coreIoExec_jal 0 0x05d0 .x0 (-1364) 2 0x05d2#32 0x007c#32 st1 im
      chk_c0AsJAdd (by decide) (by decide) hld1 rfl rfl rfl
    refine hJ.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
    subst m2; subst hs2
    have hAdd := fe_add_fifo_exec 0 (.inl rfl)
      { X25519_1Bio.setSReg st1 .x0 0x05d2#32 with pc := 0x007c#32 } im loc rem hloc hrem
      hDst hSrc hRel hRead hld2 rfl rfl rfl
    exact hAdd.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc', h1, h2, _, _, _, _,
      h10, _, _, _, hrd, _⟩ => ⟨hm, hld, hnt', hnp', hpc', h1, h2, h10, hrd⟩
  | false =>
    simp only [c0AddSubCtTr, c0AddSubCtOut, Bool.false_eq_true, ↓reduceIte]
    have hTr : [(0x05c8#32, .pure), (0x05cc#32, .pure), (0x05ce#32, .pure)] ++
        feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ loc rem =
        [(0x05c8#32, .pure)] ++ ([(0x05cc#32, .pure)] ++ ([(0x05ce#32, .pure)] ++
        feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ loc rem)) := rfl
    rw [hTr]
    refine hBr.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
    subst m1; subst hs1
    simp only [hTak, hNeg, Bool.false_eq_true, ↓reduceIte]
    let st1 : BioCoreState :=
      ⟨0x05cc#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
       r26, r27, false, none⟩
    have hNop := coreIoExec_of_slBlock 0 0x05cc 1 _ st1 im [] dec_c0AsNop
      hld1 rfl rfl rfl (by dsimp [st1, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
    dsimp only [st1, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set] at hNop
    simp only [show (0x05cc#32 : BitVec 32) + 2#32 = 0x05ce#32 by decide] at hNop
    refine hNop.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
    subst m2; subst hs2
    let st2 : BioCoreState :=
      ⟨0x05ce#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, cmd, r15⟩,
       r26, r27, false, none⟩
    have hJ := coreIoExec_jal 0 0x05ce .x0 (-1478) 2 0x05d0#32 0x0008#32 st2 im
      chk_c0AsJSub (by decide) (by decide) hld2 rfl rfl rfl
    refine hJ.bind fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
    subst m3; subst hs3
    have hSub := fe_sub_ba_fifo_exec 0 (.inl rfl)
      { X25519_1Bio.setSReg st2 .x0 0x05d0#32 with pc := 0x0008#32 } im loc rem hloc hrem
      hDst hSrc hRel hRead hld3 rfl rfl rfl
    exact hSub.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc', h1, h2, _, _, _, _,
      h10, _, _, _, hrd, _⟩ => ⟨hm, hld, hnt', hnp', hpc', h1, h2, h10, hrd⟩

/-- Exact `CoreIoExec` specification for Core 0 `c0_madd_core` (`0x05d2 -> ret`, `sp = 0x0f90`). -/
theorem c0_madd_core_exec (st : BioCoreState) (im : Imem) (cmd : BitVec 32)
    (x y m1 : List (BitVec 32))
    (hcmd : isC2TblCmd cmd) (hxLen : x.length = 8) (hyLen : y.length = 8) (hm1Len : m1.length = 8)
    (hrdX : readWords im 0x0f90#32 8 = x)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05d2#32) (hx2 : st.regs.X2 = 0x0f90#32) (hx14 : st.regs.X14 = cmd) :
    CoreIoExec (activeCoreId 0) (c0MaddCoreTr cmd x y m1)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0fb0#32 8 = (c0MaddCoreOut cmd x y m1).2 ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st.regs.X1 &&& ~~~1#32 ∧ s.regs.X2 = 0x0f90#32) := by
  rcases st with ⟨pc0, ⟨ra0, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2 hx14 ⊢
  subst tr; subst pwb; subst pc0; subst r2; subst r14
  let st0 : BioCoreState :=
    ⟨0x05d2#32, ⟨ra0, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, cmd, r15⟩,
     r26, r27, false, none⟩
  let u0 := c0AddSubCtOut cmd.msb x y
  let m0 := feMulWords u0 (c0TblWords cmd)
  have hu0Len : u0.length = 8 := c0AddSubCtOut_length cmd.msb x y hxLen hyLen
  have htblLen : (c0TblWords cmd).length = 8 := c0TblWords_length cmd hcmd
  have hm0Len : m0.length = 8 := (feMulWords_spec u0 (c0TblWords cmd) hu0Len htblLen).1
  have hTr : c0MaddCoreTr cmd x y m1 =
      pureOffsTrace 0 [0x05d2, 0x05d4, 0x05d6, 0x05d8] ++
      ([(0x05da#32, .pure)] ++
       (c0AddSubCtTr cmd.msb x y ++
        (pureOffsTrace 0 [0x05dc, 0x05de, 0x05e2, 0x05e6] ++
         ([(0x05e8#32, .pure)] ++
          (feMulMemTrace 0 ++
           (pureOffsTrace 0 [0x05ea, 0x05ec, 0x05ee] ++
            ([(0x05f0#32, .pure)] ++ c0AddSubCtTr cmd.msb m0 m1))))))) := by
    simp only [c0MaddCoreTr, pureOffsTrace, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc, Nat.zero_add]
    rfl
  rw [hTr]
  have hPre := coreIoExec_of_slBlock 0 0x05d2 4 _ st0 im [] dec_c0McPre
    hload rfl rfl rfl (by
      dsimp [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
        trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  simp only [show (104 : Int64).toBitVec.setWidth 32 = 104#32 by decide,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide,
    show (0x0f90#32 : BitVec 32) + 104#32 = 0x0ff8#32 by decide,
    show (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 by decide,
    show (0x0f90#32 : BitVec 32) + 32#32 = 0x0fb0#32 by decide,
    BitVec.zero_add,
    show (0x05d2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x05da#32 by decide] at hPre
  refine hPre.bind fun s1 m1' ⟨hs1, hm1', hld1, _, _⟩ => ?_
  subst hs1; subst hm1'
  let im1 := (im.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) ra0).writeWord
    ((0x0fd0#32 : BitVec 32).extractLsb' 2 10) cmd
  have hrdX1 : readWords im1 0x0f90#32 8 = x := by
    rw [← hrdX]
    refine readWords_agree_out im im1 0x0f90#32 8 (0x0fd0 / 4) 1024 (by decide) (by decide) ?_
      (.inl (by decide))
    intro w hw
    dsimp only [im1]
    rw [WordMem.readWord_writeWord_ne _ (by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.extractLsb'] at this; omega),
      WordMem.readWord_writeWord_ne _ (by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.extractLsb'] at this; omega)]
  let st1 : BioCoreState :=
    ⟨0x05da#32,
      ⟨ra0, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, 0x0fb0#32, 0x0f90#32, r12, r13, cmd, r15⟩,
     r26, r27, false, none⟩
  have hCall1 := coreIoExec_jal 0 0x05da .x1 (-18) 2 0x05dc#32 0x05c8#32 st1 im1
    chk_c0McCall1 (by decide) (by decide) hld1 rfl rfl rfl
  dsimp only [st1, X25519_1Bio.setSReg, BioRegs.set] at hCall1
  refine hCall1.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2; subst hs2
  let st2 : BioCoreState :=
    ⟨0x05c8#32, ⟨0x05dc#32, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, 0x0fb0#32, 0x0f90#32, r12, r13,
      cmd, r15⟩, r26, r27, false, none⟩
  have hAs1 := c0_addsub_ct_exec st2 im1 x y hxLen hyLen
    ⟨by dsimp [st2]; decide, by dsimp [st2], by dsimp [st2]; decide⟩
    ⟨by dsimp [st2], by dsimp [st2]; decide⟩
    (.inr (.inr (by dsimp [st2]; decide))) hrdX1
    hld2 rfl rfl rfl
  dsimp only [st2] at hAs1
  refine hAs1.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, _, hx2_3, hx10_3, hrdU0⟩ => ?_
  have hpc3' : s3.pc = 0x05dc#32 := by rw [hpc3]; decide
  rcases s3 with ⟨pc3, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    a26, a27, tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3' hx2_3 hx10_3
  subst tr3; subst pwb3; subst hpc3'; subst a2; subst a10
  have hCmd3 : m3.readWord ((0x0fd0#32 : BitVec 32).extractLsb' 2 10) = cmd := by
    rw [hm3, readWord_writeWords_outside im1 0x0fb0#32 u0 _ (by decide)
      (by rw [hu0Len]; decide) (.inr (by rw [hu0Len]; decide))]
    exact WordMem.readWord_writeWord_same ..
  have hRa3 : m3.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = ra0 := by
    rw [hm3, readWord_writeWords_outside im1 0x0fb0#32 u0 _ (by decide)
      (by rw [hu0Len]; decide) (.inr (by rw [hu0Len]; decide))]
    dsimp only [im1]
    rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
  have hJ3 : m3.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hm3, readWord_writeWords_outside im1 0x0fb0#32 u0 _ (by decide)
      (by rw [hu0Len]; decide) (.inr (by rw [hu0Len]; decide))]
    dsimp only [im1]
    rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide)]
  have hCl3 : m3.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hm3, readWord_writeWords_outside im1 0x0fb0#32 u0 _ (by decide)
      (by rw [hu0Len]; decide) (.inr (by rw [hu0Len]; decide))]
    dsimp only [im1]
    rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide)]
  let st3 : BioCoreState :=
    ⟨0x05dc#32, ⟨a1, 0x0f90#32, a3, a4, a5, a6, a7, a8, a9, 0x0fb0#32, a11, a12, a13, a14, a15⟩,
     a26, a27, false, none⟩
  have hMid := coreIoExec_of_slBlock 0 0x05dc 4 _ st3 m3 [] dec_c0McMid
    hld3 rfl rfl rfl (by
      dsimp [st3, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide⟩, trivial, trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMid
  simp only [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide,
    show (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 by decide, hCmd3,
    show (2047 : Int64).toBitVec.setWidth 32 = 0x7ff#32 by decide,
    show (1852 : Int64).toBitVec.setWidth 32 = 0x73c#32 by decide, BitVec.zero_add,
    show (0x05dc#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 = 0x05e8#32 by decide] at hMid
  refine hMid.bind fun s4 m4 ⟨hs4, hm4, hld4, _, _⟩ => ?_
  subst m4; subst hs4
  let st4 : BioCoreState :=
    ⟨0x05e8#32, ⟨a1, 0x0f90#32, a3, a4, a5, a6, a7, a8, a9, 0x0fb0#32, 0x0fb0#32,
      (cmd &&& 0x7ff#32) + 0x73c#32, cmd &&& 0x7ff#32, cmd, a15⟩, a26, a27, false, none⟩
  have hCallM := coreIoExec_jal 0 0x05e8 .x1 (-1212) 2 0x05ea#32 0x012c#32 st4 m3
    chk_c0McCallMul (by decide) (by decide) hld4 rfl rfl rfl
  dsimp only [st4, X25519_1Bio.setSReg, BioRegs.set] at hCallM
  refine hCallM.bind fun s5 m5 ⟨hs5, hm5, hld5, _, _⟩ => ?_
  subst m5; subst hs5
  let st5 : BioCoreState :=
    ⟨0x012c#32, ⟨0x05ea#32, 0x0f90#32, a3, a4, a5, a6, a7, a8, a9, 0x0fb0#32, 0x0fb0#32,
      (cmd &&& 0x7ff#32) + 0x73c#32, cmd &&& 0x7ff#32, cmd, a15⟩, a26, a27, false, none⟩
  have hTblAddr : isLocalWordRange ((cmd &&& 0x7ff#32) + 0x73c#32) 8 ∧
      rangesDisjoint ((cmd &&& 0x7ff#32) + 0x73c#32) 32
        (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32) 64 := by
    rcases hcmd with ⟨hmod, hlt⟩
    have hToN : ((cmd &&& 0x7ff#32) + 0x73c#32).toNat = (cmd &&& 0x7ff#32).toNat + 0x73c := by
      rw [BitVec.toNat_add, show (0x73c#32 : BitVec 32).toNat = 0x73c by decide]; omega
    have hSp : (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f50 := by decide
    exact ⟨⟨by omega, by omega⟩, .inl (by rw [hToN, hSp]; omega)⟩
  have hMul := feMul_exec 0 st5 m3 0x0f90#32 0x0fb0#32 0x0fb0#32 ((cmd &&& 0x7ff#32) + 0x73c#32)
    0x05ea#32 u0 (c0TblWords cmd) hu0Len htblLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (.inl (by decide))
    ⟨by decide, by decide⟩ (by decide) (.inr (by decide))
    hTblAddr.1 hTblAddr.2
    hrdU0 (c0TblWords_rodata m3 cmd hld5 hcmd) (by decide)
    hld5 rfl rfl rfl rfl rfl rfl rfl rfl
  refine hMul.bind fun s6 m6 ⟨hrdM0, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, hx10_6⟩ => ?_
  rcases s6 with ⟨pc6, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
    b26, b27, tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6 hx10_6
  subst tr6; subst pwb6; subst hpc6; subst b2; subst b10
  have hCmd6 : m6.readWord ((0x0fd0#32 : BitVec 32).extractLsb' 2 10) = cmd := by
    rw [hFr6 _ (by decide) (by decide), hCmd3]
  have hRa6 : m6.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = ra0 := by
    rw [hFr6 _ (by decide) (by decide), hRa3]
  have hJ6 : m6.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hFr6 _ (by decide) (by decide), hJ3]
  have hCl6 : m6.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hFr6 _ (by decide) (by decide), hCl3]
  let st6 : BioCoreState :=
    ⟨0x05ea#32, ⟨b1, 0x0f90#32, b3, b4, b5, b6, b7, b8, b9, 0x0fb0#32, b11, b12, b13, b14, b15⟩,
     b26, b27, false, none⟩
  have hPost := coreIoExec_of_slBlock 0 0x05ea 3 _ st6 m6 [] dec_c0McPost
    hld6 rfl rfl rfl (by
      dsimp [st6, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, trivial, ⟨by decide, by decide⟩, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPost
  simp only [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide,
    show (104 : Int64).toBitVec.setWidth 32 = 104#32 by decide,
    show (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 by decide,
    show (0x0f90#32 : BitVec 32) + 104#32 = 0x0ff8#32 by decide,
    hCmd6, hRa6, BitVec.zero_add,
    show (0x05ea#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x05f0#32 by decide] at hPost
  refine hPost.bind fun s7 m7 ⟨hs7, hm7, hld7, _, _⟩ => ?_
  subst m7; subst hs7
  let st7 : BioCoreState :=
    ⟨0x05f0#32, ⟨ra0, 0x0f90#32, b3, b4, b5, b6, b7, b8, b9, 0x0fb0#32, 0x0fb0#32, b12, b13,
      cmd, b15⟩, b26, b27, false, none⟩
  have hTail := coreIoExec_jal 0 0x05f0 .x0 (-40) 2 0x05f2#32 0x05c8#32 st7 m6
    chk_c0McTail (by decide) (by decide) hld7 rfl rfl rfl
  dsimp only [st7, X25519_1Bio.setSReg, BioRegs.set] at hTail
  refine hTail.bind fun s8 m8 ⟨hs8, hm8, hld8, _, _⟩ => ?_
  subst m8; subst hs8
  let st8 : BioCoreState :=
    ⟨0x05c8#32, ⟨ra0, 0x0f90#32, b3, b4, b5, b6, b7, b8, b9, 0x0fb0#32, 0x0fb0#32, b12, b13,
      cmd, b15⟩, b26, b27, false, none⟩
  have hAs2 := c0_addsub_ct_exec st8 m6 m0 m1 hm0Len hm1Len
    ⟨by dsimp [st8]; decide, by dsimp [st8], by dsimp [st8]; decide⟩
    ⟨by dsimp [st8], by dsimp [st8]; decide⟩ (.inl rfl) hrdM0
    hld8 rfl rfl rfl
  dsimp only [st8] at hAs2
  refine hAs2.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc', _, hx2', _, hrdE⟩ => ?_
  have heLen : (c0AddSubCtOut cmd.msb m0 m1).length = 8 :=
    c0AddSubCtOut_length cmd.msb m0 m1 hm0Len hm1Len
  refine ⟨hrdE, ?_, ?_, hld, hnt', hnp', hpc', hx2'⟩
  · rw [hm, readWord_writeWords_outside m6 0x0fb0#32 _ _ (by decide)
      (by rw [heLen]; decide) (.inr (by rw [heLen]; decide)), hJ6]
  · rw [hm, readWord_writeWords_outside m6 0x0fb0#32 _ _ (by decide)
      (by rw [heLen]; decide) (.inr (by rw [heLen]; decide)), hCl6]

/-- Exact `CoreIoExec` for `.Lc0_madd_lo` (`0x0672 -> 0x0624 / 0x068e`, `sp = 0x0f90`). -/
theorem c0_madd_lo_full_exec (st : BioCoreState) (im : Imem) (cmdLo : BitVec 32)
    (x y m1 fL : List (BitVec 32)) (j : Nat)
    (hcmd : isC2TblCmd cmdLo) (hxLen : x.length = 8) (hyLen : y.length = 8)
    (hm1Len : m1.length = 8) (hfLen : fL.length = 8) (hj : j ≤ 21)
    (hrdX : readWords im 0x0f90#32 8 = x)
    (hrdJ : im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hrdCmd : im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = cmdLo)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0672#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    let eL := (c0MaddCoreOut cmdLo x y m1).2
    CoreIoExec (activeCoreId 0)
      ([(0x0672#32, .pure), (0x0674#32, .pure)] ++ c0MaddCoreTr cmdLo x y m1 ++
       c0MaddLoTailTrace fL)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = feMulWords fL eL ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x068e#32 else 0x0624#32) ∧ s.regs.X2 = 0x0f90#32) := by
  dsimp only
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr; subst pwb; subst pc0; subst r2
  let st0 : BioCoreState :=
    ⟨0x0672#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hTr : [(0x0672#32, .pure), (0x0674#32, .pure)] ++ c0MaddCoreTr cmdLo x y m1 ++
      c0MaddLoTailTrace fL =
      [(0x0672#32, .pure)] ++ ([(0x0674#32, .pure)] ++
      (c0MaddCoreTr cmdLo x y m1 ++ c0MaddLoTailTrace fL)) := by
    simp only [List.cons_append, List.nil_append]
  rw [hTr]
  have hLw := coreIoExec_of_slBlock 0 0x0672 1 _ st0 im [] dec_c0MlLwCmd
    hload rfl rfl rfl (by
      dsimp [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide⟩, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLw
  simp only [show (100 : Int64).toBitVec.setWidth 32 = 100#32 by decide,
    show (0x0f90#32 : BitVec 32) + 100#32 = 0x0ff4#32 by decide, hrdCmd,
    show (0x0672#32 : BitVec 32) + 2#32 = 0x0674#32 by decide] at hLw
  refine hLw.bind fun s1 m1' ⟨hs1, hm1', hld1, _, _⟩ => ?_
  subst m1'; subst hs1
  let st1 : BioCoreState :=
    ⟨0x0674#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, cmdLo, r15⟩,
     r26, r27, false, none⟩
  have hCall := coreIoExec_jal 0 0x0674 .x1 (-162) 2 0x0676#32 0x05d2#32 st1 im
    chk_c0CallMcLo (by decide) (by decide) hld1 rfl rfl rfl
  dsimp only [st1, X25519_1Bio.setSReg, BioRegs.set] at hCall
  refine hCall.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2; subst hs2
  let st2 : BioCoreState :=
    ⟨0x05d2#32, ⟨0x0676#32, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, cmdLo, r15⟩,
     r26, r27, false, none⟩
  have hMc := c0_madd_core_exec st2 im cmdLo x y m1 hcmd hxLen hyLen hm1Len hrdX
    hld2 rfl rfl rfl rfl rfl
  dsimp only [st2] at hMc
  refine hMc.bind fun s3 m3 ⟨hrdEl, hrdJ3, _, hld3, hnt3, hnp3, hpc3, hx2_3⟩ => ?_
  have heLen : (c0MaddCoreOut cmdLo x y m1).2.length = 8 := by
    have := congrArg List.length hrdEl
    simpa [readWords_length] using this.symm
  have hpc3' : s3.pc = 0x0676#32 := by rw [hpc3]; decide
  exact c0_madd_lo_tail_exec s3 m3 fL (c0MaddCoreOut cmdLo x y m1).2 j hfLen heLen hj
    hrdEl (hrdJ3.trans hrdJ) hld3 hnt3 hnp3 hpc3' hx2_3

/-- Exact `CoreIoExec` for one `.Lc0_loop` iteration (`0x0624 -> 0x0624 / 0x068e`). -/
theorem c0_loop_iter_exec (st : BioCoreState) (im : Imem)
    (x0 : List (BitVec 32)) (inp : C0IterInputs) (j : Nat)
    (hxLen : x0.length = 8) (hV : inp.Valid) (hj : j ≤ 20)
    (hrdX : readWords im 0x0f90#32 8 = x0)
    (hrdJ : im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0624#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 0) (c0LoopIterTrace x0 inp)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = c0IterNextX x0 inp ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x068e#32 else 0x0624#32) ∧ s.regs.X2 = 0x0f90#32) := by
  rcases hV with ⟨hbL, hsL, hf'L, hch, hcl, hy1L, hm1hL, hfhL, hy2L, hm1lL, hflL⟩
  let aA := feMulWords x0 x0
  let h' := pfAdd8 aA inp.bB
  let e' := pfSub8 h' inp.sC2
  let x1 := feMulWords e' inp.f'
  let eH := (c0MaddCoreOut inp.cmdHi x1 inp.y1 inp.m1H).2
  let x2 := feMulWords eH inp.fH
  have haL : aA.length = 8 := (feMulWords_spec x0 x0 hxLen hxLen).1
  have hhL : h'.length = 8 := (pfAdd8_mod haL hbL).1
  have heL : e'.length = 8 := (pfSub8_mod hhL hsL).1
  have hx1L : x1.length = 8 := (feMulWords_spec e' inp.f' heL hf'L).1
  have hehL : eH.length = 8 := c0AddSubCtOut_length inp.cmdHi.msb _ inp.m1H
    (feMulWords_spec _ _ (c0AddSubCtOut_length inp.cmdHi.msb x1 inp.y1 hx1L hy1L)
      (c0TblWords_length inp.cmdHi hch)).1 hm1hL
  have hx2L : x2.length = 8 := (feMulWords_spec eH inp.fH hehL hfhL).1
  have hTr : c0LoopIterTrace x0 inp =
      c0LoopW0Trace x0 ++
      ([(0x0630#32, .pure)] ++
       (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ aA inp.bB ++
        ([(0x0632#32, .pure)] ++
         ([(0x0634#32, .pure)] ++
          (waitEvTrace 0x05be false 1#32 ++
           ([(0x0636#32, .pure), (0x0638#32, .pure)] ++
            ([(0x063a#32, .pure)] ++
             (feSubSFifoTr inp.sC2 ++
              (c0LoopW1W2Trace h' (feMulWords e' h') inp.f' inp.cmdHi inp.cmdLo ++
               ([(0x0658#32, .pure)] ++
                (c0MaddCoreTr inp.cmdHi x1 inp.y1 inp.m1H ++
                 (c0LoopW4Trace inp.fH eH ++
                  ([(0x0672#32, .pure), (0x0674#32, .pure)] ++
                   c0MaddCoreTr inp.cmdLo x2 inp.y2 inp.m1L ++
                   c0MaddLoTailTrace inp.fL))))))))))))) := by
    simp only [c0LoopIterTrace, List.cons_append, List.nil_append, List.append_assoc]
    rfl
  rw [hTr]
  have hW0 := c0_loop_w0_exec st im x0 hxLen hrdX hload hnt hnp hpc hx2
  refine hW0.bind fun s1 m1 ⟨hrdA, hrdJ1, hld1, hnt1, hnp1, hpc1, hx2_1, hx10_1, hx11_1⟩ => ?_
  have hCallAdd := coreIoExec_jal 0 0x0630 .x1 (-1460) 2 0x0632#32 0x007c#32 s1 m1
    chk_c0W1Add (by decide) (by decide) hld1 hnt1 hnp1 hpc1
  refine hCallAdd.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2
  have hs2Regs : s2.regs.X1 = 0x0632#32 ∧ s2.regs.X2 = 0x0f90#32 ∧ s2.regs.X10 = 0x0fb0#32 ∧
      s2.regs.X11 = 0x0f90#32 ∧ s2.pc = 0x007c#32 := by
    rw [hs2]; dsimp [X25519_1Bio.setSReg, BioRegs.set]; exact ⟨rfl, hx2_1, hx10_1, hx11_1, rfl⟩
  have hAdd := fe_add_fifo_exec 0 (.inl rfl) s2 m1 aA inp.bB haL hbL
    (by rw [hs2Regs.2.2.1]; exact ⟨by decide, by decide, by decide⟩)
    (by rw [hs2Regs.2.2.2.1]; exact ⟨by decide, by decide⟩)
    (.inr (by rw [hs2Regs.2.2.1, hs2Regs.2.2.2.1]; exact .inr (by decide)))
    (by rw [hs2Regs.2.2.2.1]; exact hrdA)
    hld2 (by rw [hs2]; exact hnt1) (by rw [hs2]; exact hnp1) hs2Regs.2.2.2.2
  refine hAdd.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, _, hx2_3, _, _, _, _, _, _, _, _, hrdH',
      _⟩ => ?_
  rw [hs2Regs.2.2.1] at hm3 hrdH'
  rw [hs2Regs.2.1] at hx2_3
  have hpc3' : s3.pc = 0x0632#32 := by rw [hpc3, hs2Regs.1]; decide
  have hrdJ3 : m3.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hm3, readWord_writeWords_outside m1 0x0fb0#32 h' _ (by decide)
      (by rw [hhL]; decide) (.inr (by rw [hhL]; decide)), hrdJ1, hrdJ]
  have hLi1 := coreIoExec_of_slBlock 0 0x0632 1 _ s3 m3 [] dec_c0W1Li1
    hld3 hnt3 hnp3 hpc3' (by dsimp [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi1
  refine hLi1.bind fun s4 m4 ⟨hs4, hm4, hld4, _, _⟩ => ?_
  subst m4
  have hCallW := coreIoExec_jal 0 0x0634 .x1 (-118) 2 0x0636#32 0x05be#32 s4 m3
    chk_c0W1Wait (by decide) (by decide) hld4 (by rw [hs4]; exact hnt3)
    (by rw [hs4]; exact hnp3) (by rw [hs4]; dsimp only; rw [hpc3']; decide)
  refine hCallW.bind fun s5 m5 ⟨hs5, hm5, hld5, _, _⟩ => ?_
  subst m5
  have hWait := c0_wait_ev_exec s5 m3 1#32 0x0636#32 (by decide) (by decide) hld5
    (by rw [hs5, hs4]; exact hnt3) (by rw [hs5, hs4]; exact hnp3)
    (by rw [hs5]) (by rw [hs5]; rfl)
    (by rw [hs5, hs4]; dsimp [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hWait.bind fun s6 m6 ⟨hm6, hld6, hnt6, hnp6, hpc6, hx2_6, _, _⟩ => ?_
  subst m6
  rw [hs5, hs4] at hx2_6
  dsimp [X25519_1Bio.setSReg, BioRegs.set] at hx2_6
  rw [hx2_3] at hx2_6
  rcases s6 with ⟨pc6, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩,
    c26, c27, tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6
  subst tr6; subst pwb6; subst hpc6; subst c2
  let st6 : BioCoreState :=
    ⟨0x0636#32, ⟨c1, 0x0f90#32, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩,
     c26, c27, false, none⟩
  have hArgs := coreIoExec_of_slBlock 0 0x0636 2 _ st6 m3 [] dec_c0W1SubSArgs
    hld6 rfl rfl rfl (by
      dsimp [st6, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hArgs
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide,
    show (0x0f90#32 : BitVec 32) + 32#32 = 0x0fb0#32 by decide,
    show (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 by decide,
    show (0x0636#32 : BitVec 32) + 2#32 + 2#32 = 0x063a#32 by decide] at hArgs
  refine hArgs.bind fun s7 m7 ⟨hs7, hm7, hld7, _, _⟩ => ?_
  subst m7; subst hs7
  let st7 : BioCoreState :=
    ⟨0x063a#32,
      ⟨c1, 0x0f90#32, c3, c4, c5, c6, c7, c8, c9, 0x0fd0#32, 0x0fb0#32, c12, c13, c14, c15⟩,
     c26, c27, false, none⟩
  have hCallSubS := coreIoExec_jal 0 0x063a .x1 (-1370) 2 0x063c#32 0x00e0#32 st7 m3
    chk_c0W1SubS (by decide) (by decide) hld7 rfl rfl rfl
  dsimp only [st7, X25519_1Bio.setSReg, BioRegs.set] at hCallSubS
  refine hCallSubS.bind fun s8 m8 ⟨hs8, hm8, hld8, _, _⟩ => ?_
  subst m8; subst hs8
  let st8 : BioCoreState :=
    ⟨0x00e0#32, ⟨0x063c#32, 0x0f90#32, c3, c4, c5, c6, c7, c8, c9, 0x0fd0#32, 0x0fb0#32, c12, c13,
      c14, c15⟩, c26, c27, false, none⟩
  have hSubS := fe_sub_s_fifo_exec st8 m3 h' inp.sC2 hhL hsL
    ⟨by dsimp [st8]; decide, by dsimp [st8], by dsimp [st8]; decide⟩
    ⟨by dsimp [st8], by dsimp [st8]; decide⟩
    (.inr (.inr (by dsimp [st8]; decide))) hrdH'
    hld8 rfl rfl rfl
  dsimp only [st8] at hSubS
  refine hSubS.bind fun s9 m9 ⟨hm9, hld9, hnt9, hnp9, hpc9, _, hx2_9, _, _, _, _, _, _, _, _,
      hrdE', _⟩ => ?_
  have hpc9' : s9.pc = 0x063c#32 := by rw [hpc9]; decide
  have hAg9 : imemAgreeOutside m3 m9 (0x0fd0 / 4) (0x0fd0 / 4 + 8) := by
    rw [hm9]
    exact imemAgreeOutside_writeWords (by decide) (by decide)
      (by rw [heL]; decide) (by rw [heL]; decide)
  have hrdH9 : readWords m9 0x0fb0#32 8 = h' := by
    have hH3 : readWords m3 0x0fb0#32 8 = h' := hrdH'
    rw [← hH3]
    exact readWords_agree_out m3 m9 0x0fb0#32 8 (0x0fd0 / 4) (0x0fd0 / 4 + 8)
      (by decide) (by decide) hAg9 (.inl (by decide))
  have hrdJ9 : m9.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hm9, readWord_writeWords_outside m3 0x0fd0#32 e' _ (by decide)
      (by rw [heL]; decide) (.inr (by rw [heL]; decide)), hrdJ3]
  have hW12 := c0_loop_w1w2_exec s9 m9 h' e' inp.f' inp.cmdHi inp.cmdLo hhL heL hf'L
    hrdH9 hrdE' hld9 hnt9 hnp9 hpc9' hx2_9
  refine hW12.bind fun s10 m10 ⟨hrdX1, hrdJ10, hrdCl10, hld10, hnt10, hnp10, hpc10, hx2_10,
      hx14_10⟩ => ?_
  have hCallMcH := coreIoExec_jal 0 0x0658 .x1 (-134) 2 0x065a#32 0x05d2#32 s10 m10
    chk_c0CallMcHi (by decide) (by decide) hld10 hnt10 hnp10 hpc10
  refine hCallMcH.bind fun s11 m11 ⟨hs11, hm11, hld11, _, _⟩ => ?_
  subst m11
  have hs11Ra : s11.regs.X1 = 0x065a#32 := by rw [hs11]; rfl
  have hMcH := c0_madd_core_exec s11 m10 inp.cmdHi x1 inp.y1 inp.m1H hch hx1L hy1L hm1hL hrdX1
    hld11 (by rw [hs11]; exact hnt10) (by rw [hs11]; exact hnp10)
    (by rw [hs11]) (by rw [hs11]; exact hx2_10) (by rw [hs11]; exact hx14_10)
  refine hMcH.bind fun s12 m12 ⟨hrdEh, hrdJ12, hrdCl12, hld12, hnt12, hnp12, hpc12, hx2_12⟩ => ?_
  have hpc12' : s12.pc = 0x065a#32 := by rw [hpc12, hs11Ra]; decide
  have hW4 := c0_loop_w4_exec s12 m12 eH inp.fH hehL hfhL hrdEh hld12 hnt12 hnp12 hpc12' hx2_12
  refine hW4.bind fun s13 m13 ⟨hrdX2, hrdJ13, hrdCl13, hld13, hnt13, hnp13, hpc13, hx2_13⟩ => ?_
  exact c0_madd_lo_full_exec s13 m13 inp.cmdLo x2 inp.y2 inp.m1L inp.fL j
    hcl hx2L hy2L hm1lL hflL (by omega) hrdX2
    (hrdJ13.trans (hrdJ12.trans (hrdJ10.trans hrdJ9)))
    (hrdCl13.trans (hrdCl12.trans hrdCl10)) hld13 hnt13 hnp13 hpc13 hx2_13

private theorem c0_loop_run_exec (n : Nat) (iters : List C0IterInputs) (x0 : List (BitVec 32))
    (st : BioCoreState) (im : Imem) (hn1 : 1 ≤ n) (hn21 : n ≤ 21) (hLen : iters.length = n)
    (hxLen : x0.length = 8) (hAllV : ∀ inp ∈ iters, inp.Valid)
    (hrdX : readWords im 0x0f90#32 8 = x0)
    (hrdJ : im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 (n - 1))
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0624#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    let r := c0LoopRun x0 iters
    CoreIoExec (activeCoreId 0) r.1
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        r.2.length = 8 ∧ readWords m 0x0f90#32 8 = r.2 ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x068e#32 ∧ s.regs.X2 = 0x0f90#32) := by
  induction n generalizing iters x0 st im with
  | zero => omega
  | succ k ih =>
    cases iters with
    | nil => simp at hLen
    | cons inp rest =>
      dsimp only [c0LoopRun]
      have hV := hAllV inp (List.mem_cons_self ..)
      have hStep := c0_loop_iter_exec st im x0 inp k hxLen hV (by omega) hrdX
        (by simpa using hrdJ) hload hnt hnp hpc hx2
      refine hStep.bind fun s1 m1 ⟨hrdX1, hrdJ1, hld1, hnt1, hnp1, hpc1, hx2_1⟩ => ?_
      have hx1Len : (c0IterNextX x0 inp).length = 8 := by
        have := congrArg List.length hrdX1
        simpa [readWords_length] using this.symm
      cases k with
      | zero =>
        cases rest with
        | cons _ _ => simp at hLen
        | nil =>
          exact .nil fun s m ⟨hs, hm⟩ => by
            subst hs; subst hm
            exact ⟨hx1Len, hrdX1, hld1, hnt1, hnp1, by simpa using hpc1, hx2_1⟩
      | succ k' =>
        have hSub := ih rest (c0IterNextX x0 inp) s1 m1 (by omega) (by omega)
          (by simpa using hLen) hx1Len (fun a ha => hAllV a (List.mem_cons_of_mem _ ha))
          hrdX1 (by simpa using hrdJ1) hld1 hnt1 hnp1 (by simpa using hpc1) hx2_1
        exact hSub

/-- **Full Core 0 Comb + Phase 4 Prep Execution (`c0_comb_to_phase4_exec`, `0x0000 -> 0x06ac`):**
Runs `ed25519_3core_c0` from reset through scalar forward, `j = 21` init, `j = 21` `.Lc0_madd_lo`,
all 21 `.Lc0_loop` iterations, and `c0_phase4_prep`, leaving `X` at `0x0f90`, `d = 0` at `0x0fb0`,
`e = inv2` at `0x0fd0`, `0x0ff8 = 20`, `x26 = 96`, `sp = 0x0f50`, `pc = 0x06ac`. -/
theorem c0_comb_to_phase4_exec (st : BioCoreState) (im : Imem)
    (rs : List (BitVec 32)) (cmdHi21 cmdLo21 : BitVec 32)
    (ypx21 x2Init y2Init m1Lo21 fLo21 : List (BitVec 32)) (iters : List C0IterInputs)
    (inv2 : List (BitVec 32))
    (hrLen : rs.length = 8) (hch21 : isC2TblCmd cmdHi21) (hcl21 : isC2TblCmd cmdLo21)
    (hypxL : ypx21.length = 8) (hx2L : x2Init.length = 8) (hy2L : y2Init.length = 8)
    (hm1L : m1Lo21.length = 8) (hflL : fLo21.length = 8)
    (hItLen : iters.length = 21) (hAllV : ∀ inp ∈ iters, inp.Valid) (hinvL : inv2.length = 8)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    let r := c0CombToPhase4 rs cmdHi21 cmdLo21 ypx21 x2Init y2Init m1Lo21 fLo21 iters inv2
    CoreIoExec (activeCoreId 0) r.1
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        r.2.length = 8 ∧ readWords m 0x0f90#32 8 = r.2 ∧
        readWords m 0x0fb0#32 8 = List.replicate 8 0#32 ∧
        readWords m 0x0fd0#32 8 = inv2 ∧
        m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = 20#32 ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x06ac#32 ∧ s.regs.X2 = 0x0f50#32 ∧ s.gpioMask = 96#32) := by
  dsimp only [c0CombToPhase4]
  let eInit := pfSub8 ypx21 (c0TblWords cmdHi21)
  let eLo21 := (c0MaddCoreOut cmdLo21 x2Init y2Init m1Lo21).2
  let x21 := feMulWords fLo21 eLo21
  have htblL : (c0TblWords cmdHi21).length = 8 := c0TblWords_length cmdHi21 hch21
  have heInitL : eInit.length = 8 := (pfSub8_mod hypxL htblL).1
  have hTr :
      c0StartPopFwdTrace rs cmdHi21 cmdLo21 ++
        [(0x0610#32, .pure)] ++
        feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (c0TblWords cmdHi21) ypx21 ++
        c0InitTailTrace eInit x2Init ++
        [(0x0672#32, .pure), (0x0674#32, .pure)] ++
        c0MaddCoreTr cmdLo21 x2Init y2Init m1Lo21 ++
        c0MaddLoTailTrace fLo21 ++
        (c0LoopRun x21 iters).1 ++
        c0Phase4PrepTrace inv2 =
      c0StartPopFwdTrace rs cmdHi21 cmdLo21 ++
      ([(0x0610#32, .pure)] ++
       (feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (c0TblWords cmdHi21) ypx21 ++
        (c0InitTailTrace eInit x2Init ++
         (([(0x0672#32, .pure), (0x0674#32, .pure)] ++
           c0MaddCoreTr cmdLo21 x2Init y2Init m1Lo21 ++ c0MaddLoTailTrace fLo21) ++
          ((c0LoopRun x21 iters).1 ++ c0Phase4PrepTrace inv2))))) := by
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hStart := c0_start_pop_fwd_exec st im rs cmdHi21 cmdLo21 hrLen hload hnt hnp hpc
  refine hStart.bind fun s1 m1 ⟨hrdCl1, hld1, hnt1, hnp1, hpc1, hx2_1, hx10_1, hx11_1⟩ => ?_
  have hCallSub := coreIoExec_jal 0 0x0610 .x1 (-1544) 2 0x0612#32 0x0008#32 s1 m1
    chk_c0InitSub (by decide) (by decide) hld1 hnt1 hnp1 hpc1
  refine hCallSub.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  subst m2
  have hs2Regs : s2.regs.X1 = 0x0612#32 ∧ s2.regs.X2 = 0x0f90#32 ∧ s2.regs.X10 = 0x0fb0#32 ∧
      s2.regs.X11 = (cmdHi21 &&& 0x7ff#32) + 0x73c#32 ∧ s2.pc = 0x0008#32 := by
    rw [hs2]; dsimp [X25519_1Bio.setSReg, BioRegs.set]; exact ⟨rfl, hx2_1, hx10_1, hx11_1, rfl⟩
  have hTblRng : isLocalWordRange ((cmdHi21 &&& 0x7ff#32) + 0x73c#32) 8 ∧
      rangesDisjoint 0x0fb0#32 32 ((cmdHi21 &&& 0x7ff#32) + 0x73c#32) 32 := by
    rcases hch21 with ⟨hmod, hlt⟩
    have hToN : ((cmdHi21 &&& 0x7ff#32) + 0x73c#32).toNat =
        (cmdHi21 &&& 0x7ff#32).toNat + 0x73c := by
      rw [BitVec.toNat_add, show (0x73c#32 : BitVec 32).toNat = 0x73c by decide]; omega
    have hFb0 : (0x0fb0#32 : BitVec 32).toNat = 0x0fb0 := by decide
    exact ⟨⟨by omega, by omega⟩, .inr (by rw [hToN, hFb0]; omega)⟩
  have hSub := fe_sub_ba_fifo_exec 0 (.inl rfl) s2 m1 (c0TblWords cmdHi21) ypx21 htblL hypxL
    (by rw [hs2Regs.2.2.1]; exact ⟨by decide, by decide, by decide⟩)
    (by rw [hs2Regs.2.2.2.1]; exact hTblRng.1)
    (.inr (by rw [hs2Regs.2.2.1, hs2Regs.2.2.2.1]; exact hTblRng.2))
    (by rw [hs2Regs.2.2.2.1]; exact c0TblWords_rodata m1 cmdHi21 hld2 hch21)
    hld2 (by rw [hs2]; exact hnt1) (by rw [hs2]; exact hnp1) hs2Regs.2.2.2.2
  refine hSub.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, _, hx2_3, _, _, _, _, hx10_3, _, _, _,
      hrdE, _⟩ => ?_
  rw [hs2Regs.2.2.1] at hm3 hx10_3 hrdE
  rw [hs2Regs.2.1] at hx2_3
  have hpc3' : s3.pc = 0x0612#32 := by rw [hpc3, hs2Regs.1]; decide
  have hrdCl3 : m3.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hm3, readWord_writeWords_outside m1 0x0fb0#32 eInit _ (by decide)
      (by rw [heInitL]; decide) (.inr (by rw [heInitL]; decide)), hrdCl1]
  have hTail := c0_init_tail_exec s3 m3 eInit x2Init hx2L hrdE hld3 hnt3 hnp3 hpc3' hx2_3 hx10_3
  refine hTail.bind fun s4 m4 ⟨hrdX4, hrdJ4, hrdCl4, hld4, hnt4, hnp4, hpc4, hx2_4⟩ => ?_
  have hMl21 := c0_madd_lo_full_exec s4 m4 cmdLo21 x2Init y2Init m1Lo21 fLo21 21
    hcl21 hx2L hy2L hm1L hflL (by omega) hrdX4 hrdJ4 (hrdCl4.trans hrdCl3)
    hld4 hnt4 hnp4 hpc4 hx2_4
  refine hMl21.bind fun s5 m5 ⟨hrdX5, hrdJ5, hld5, hnt5, hnp5, hpc5, hx2_5⟩ => ?_
  have hx21L : x21.length = 8 := by
    have := congrArg List.length hrdX5
    simpa [readWords_length] using this.symm
  have hLp := c0_loop_run_exec 21 iters x21 s5 m5 (by omega) (by omega) hItLen hx21L hAllV
    hrdX5 (by simpa using hrdJ5) hld5 hnt5 hnp5 (by simpa using hpc5) hx2_5
  refine hLp.bind fun s6 m6 ⟨hxFinL, hrdXFin, hld6, hnt6, hnp6, hpc6, hx2_6⟩ => ?_
  have hP4 := c0_phase4_prep_exec s6 m6 inv2 hinvL hld6 hnt6 hnp6 hpc6 hx2_6
  refine hP4.conseq (fun _ _ h => h) fun s m ⟨hrdD, hrdE', hrdCnt, hAg, hld, hnt', hnp', hpc',
      hx2', hx26⟩ => ?_
  have hrdX7 : readWords m 0x0f90#32 8 = (c0LoopRun x21 iters).2 := by
    rw [← hrdXFin]
    exact readWords_agree_out m6 m 0x0f90#32 8 (0x0fb0 / 4) (0x0ffc / 4)
      (by decide) (by decide) hAg (.inl (by decide))
  exact ⟨hxFinL, hrdX7, hrdD, hrdE', hrdCnt, hld, hnt', hnp', hpc', hx2', hx26⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
