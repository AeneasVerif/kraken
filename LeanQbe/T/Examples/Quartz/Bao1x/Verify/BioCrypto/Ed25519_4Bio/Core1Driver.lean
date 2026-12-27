/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core1Ops
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 1 Full-Program Driver & Constant-Time Proofs (`Ed25519_4Bio.Core1Driver`)

Zero-Kraken-TCB instruction-by-instruction IO-traced execution (`CoreIoExec 1`) of
`ed25519_4core_c1.S` from reset (`pc = 0x0000`) through intentional BIO park (`pc = 0x0760`,
`CoreEndState 1`), together with:
1. Secret-independent FIFO/event communication trace (`c1FullTr_commEvents_ct`),
2. Exact PicoRV32 RTL-cycle balance across both branches of `c1_addsub_ct`
   (`26 + 455 = 481` cyc) and full-program cycle equality (`c1FullTr_picoRv32Cycles_ct`),
3. PC-uniformity everywhere outside `c1_addsub_ct` (`c1FullTr_outsideAddSubCt_pcs_ct`), and
4. Secret-independent data memory addresses across both branches of `c1_addsub_ct` and all
   stack/non-table accesses, plus strict private constant-latency local-SRAM bounds on
   `tbl_ypx` reads (`c1_addsub_ct_dataAddrs_ct`, `c1TblAddr_in_local_sram`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside readWords_eq_of_agreeOutside getSReg setSReg)

@[expose] public section

/-! ## 1. Structured Core 1 Input Stream & Pure Functional State Evolution -/

/-- One `c1_madd` peer input record (command index/sign from Core 2 + field streams `X, M0, G`). -/
structure C1MaddIn where
  idx  : Fin 32
  neg  : Bool
  X    : List (BitVec 32)
  M0   : List (BitVec 32)
  gEff : List (BitVec 32)
  deriving DecidableEq, Repr

/-- Length validity for one `c1_madd` input record. -/
def C1MaddIn.Valid (m : C1MaddIn) : Prop :=
  m.X.length = 8 ∧ m.M0.length = 8 ∧ m.gEff.length = 8

/-- One `.Lc1_loop` iteration input (`pt_dbl` peer streams `A, G_neg` + `madd_hi` + `madd_lo`). -/
structure C1CombRoundIn where
  A      : List (BitVec 32)
  gNeg   : List (BitVec 32)
  maddHi : C1MaddIn
  maddLo : C1MaddIn
  deriving DecidableEq, Repr

/-- Length validity for one `.Lc1_loop` round. -/
def C1CombRoundIn.Valid (rd : C1CombRoundIn) : Prop :=
  rd.A.length = 8 ∧ rd.gNeg.length = 8 ∧ rd.maddHi.Valid ∧ rd.maddLo.Valid

/-- One Phase 4 SafeGCD round input `(u, v)` from Core 2 and next `d` from Core 0. -/
structure C1SgRoundIn where
  u     : BitVec 32
  v     : BitVec 32
  dNext : List (BitVec 32)
  deriving DecidableEq, Repr

/-- Length validity for one SafeGCD round input. -/
def C1SgRoundIn.Valid (sg : C1SgRoundIn) : Prop :=
  sg.dNext.length = 8

/-- Complete input stream observed by Core 1 across Phases 2–5. -/
structure C1RunInputs where
  idx21      : Fin 32
  ymx21      : List (BitVec 32)
  maddLo21   : C1MaddIn
  combRounds : List C1CombRoundIn
  e0         : List (BitVec 32)
  sgRounds   : List C1SgRoundIn
  zInv       : List (BitVec 32)
  deriving DecidableEq, Repr

/-- Validity of `C1RunInputs` (8-word field elements, 21 comb rounds, 19 SafeGCD rounds). -/
def C1RunInputs.Valid (inp : C1RunInputs) : Prop :=
  inp.ymx21.length = 8 ∧
  inp.maddLo21.Valid ∧
  inp.combRounds.length = 21 ∧
  (∀ rd ∈ inp.combRounds, rd.Valid) ∧
  inp.e0.length = 8 ∧
  inp.sgRounds.length = 19 ∧
  (∀ sg ∈ inp.sgRounds, sg.Valid) ∧
  inp.zInv.length = 8

/-- Constant `2` in 8-limb little-endian representation (`[2, 0, 0, 0, 0, 0, 0, 0]`). -/
def c1TwoWords : List (BitVec 32) :=
  [2#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]

/-- Constant `0` in 8-limb little-endian representation. -/
def c1ZeroWords : List (BitVec 32) :=
  List.replicate 8 0#32

/-- Exact byte address of `tbl_ypx[h, idx]` inside Core 1's `.rodata` (`0x0764..0x0f64`). -/
def c1TblAddr (h : Fin 2) (idx : Fin 32) : BitVec 32 :=
  BitVec.ofNat 32 (1892 + 32 * (32 * h.val + idx.val))

/-- Pure functional `c1_madd` state update `Y ↦ Y'`. -/
def c1MaddY (h : Fin 2) (m : C1MaddIn) (Y : List (BitVec 32)) : List (BitVec 32) :=
  (c1MaddEval h m.idx m.neg Y m.X m.M0 m.gEff).2.2.2

/-- Exact IO trace of `c1_madd` evaluated from `Y` and `m : C1MaddIn`. -/
def c1MaddInTr (h : Fin 2) (m : C1MaddIn) (Y : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  c1MaddTr h m.idx m.neg Y m.X m.M0 m.gEff

/-- Pure functional `.Lc1_loop` one-round update `Y ↦ Y_lo`. -/
def c1CombRoundEval (rd : C1CombRoundIn) (Y : List (BitVec 32)) : List (BitVec 32) :=
  let Ydbl := (c1PtDblEval Y rd.A rd.gNeg).2.2
  let Yhi := c1MaddY ⟨1, by decide⟩ rd.maddHi Ydbl
  c1MaddY ⟨0, by decide⟩ rd.maddLo Yhi

/-- Pure functional `.Lc1_loop` multi-round state evolution. -/
def c1CombLoopEval : List C1CombRoundIn → List (BitVec 32) → List (BitVec 32)
  | [], Y => Y
  | rd :: rest, Y => c1CombLoopEval rest (c1CombRoundEval rd Y)

/-- Pure functional Phase 4 SafeGCD `(d, e)` state evolution across `sgRounds`. -/
def c1SgLoopEval :
    List C1SgRoundIn → List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32) × List (BitVec 32)
  | [], d, e => (d, e)
  | sg :: rest, d, e =>
    let e' := sgUpdateDeBv sg.u sg.v d e
    c1SgLoopEval rest sg.dNext e'

/-- Phase 2a `H21 = tbl_ypx[1, idx21] + ymx21`. -/
def c1InitH21 (inp : C1RunInputs) : List (BitVec 32) :=
  pfAdd8 (coreTblWords 1 ⟨1, by decide⟩ inp.idx21) inp.ymx21

/-- Phase 2a `Y_init = 2 * H21`. -/
def c1InitY (inp : C1RunInputs) : List (BitVec 32) :=
  reduce512_8 (win4Mul16 c1TwoWords (c1InitH21 inp))

/-- Phase 2b `Y_21 = madd_lo(Y_init)`. -/
def c1AfterJ21Y (inp : C1RunInputs) : List (BitVec 32) :=
  c1MaddY ⟨0, by decide⟩ inp.maddLo21 (c1InitY inp)

/-- Phase 3 final projective `Y` after all 21 comb rounds. -/
def c1FinalY (inp : C1RunInputs) : List (BitVec 32) :=
  c1CombLoopEval inp.combRounds (c1AfterJ21Y inp)

/-- Phase 5 final affine `y = Y_final * z_inv` pushed to Core 2 (`x19`). -/
def c1FinalAffY (inp : C1RunInputs) : List (BitVec 32) :=
  reduce512_8 (win4Mul16 (c1FinalY inp) inp.zInv)

/-! ## 2. Exact Full-Program IO Trace (`c1FullTr`) -/

/-- Exact IO trace of `_start` + Phase 2a + Phase 2b (`0x0000..0x06ca`). -/
def c1PreLoopTr (inp : C1RunInputs) : List (BitVec 32 × BioIoOp) :=
  let ypx21 := coreTblWords 1 ⟨1, by decide⟩ inp.idx21
  let H21 := c1InitH21 inp
  let Yinit := c1InitY inp
  purePcs [0x0000#32, 0x0004#32, 0x069e#32, 0x06a0#32, 0x06a4#32] ++
  c1WaitEvTr 128#32 ++
  [(0x06a6#32, .fifoPop 1 (combCmdWord ⟨1, by decide⟩ inp.idx21 false)),
   (0x06a8#32, .pure), (0x06ac#32, .pure), (0x06b0#32, .pure), (0x06b2#32, .pure)] ++
  feAddFifoTr 0 1 ypx21 inp.ymx21 ++
  [(0x06b4#32, .pure)] ++
  c1PushX19Tr H21 ++
  purePcs [0x06b6#32, 0x06b8#32] ++
  c1Zero8Tr ++
  purePcs [0x06ba#32, 0x06bc#32, 0x06be#32, 0x06c0#32, 0x06c2#32, 0x06c4#32] ++
  feMulTr 1 ++
  [(0x06c6#32, .pure)] ++
  c1MaddInTr ⟨0, by decide⟩ inp.maddLo21 Yinit ++
  purePcs [0x06c8#32, 0x06ca#32]

/-- Exact IO trace of one `.Lc1_loop` iteration (`0x06cc..0x070e`). -/
def c1CombRoundTr (rd : C1CombRoundIn) (Y : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  let Ydbl := (c1PtDblEval Y rd.A rd.gNeg).2.2
  let Yhi := c1MaddY ⟨1, by decide⟩ rd.maddHi Ydbl
  c1PtDblTr Y rd.A rd.gNeg ++
  [(0x0704#32, .pure)] ++
  c1MaddInTr ⟨1, by decide⟩ rd.maddHi Ydbl ++
  [(0x0706#32, .pure)] ++
  c1MaddInTr ⟨0, by decide⟩ rd.maddLo Yhi ++
  purePcs [0x0708#32, 0x070a#32, 0x070c#32, 0x070e#32]

/-- Exact IO trace of `.Lc1_loop` over `rounds`. -/
def c1CombLoopTr : List C1CombRoundIn → List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | [], _ => []
  | rd :: rest, Y => c1CombRoundTr rd Y ++ c1CombLoopTr rest (c1CombRoundEval rd Y)

/-- Exact IO trace of `.Lc1_e0` (`0x071a..0x0724`): pops `e0` from FIFO 1 & forwards to FIFO 0. -/
def c1E0FwdTr (ws : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  (ws.map fun w =>
    [(0x071a#32, .fifoPop 1 w), (0x071c#32, .pure), (0x071e#32, .fifoPush 0 w),
     (0x0720#32, .pure), (0x0722#32, .pure), (0x0724#32, .pure)]).flatten

/-- Exact IO trace of `.Lc1_sg_loop` over `sgRounds`. -/
def c1SgLoopTr :
    List C1SgRoundIn → List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | [], _, _ => []
  | sg :: rest, d, e =>
    let e' := sgUpdateDeBv sg.u sg.v d e
    c1SgIterTr sg.u sg.v d e sg.dNext ++ c1SgLoopTr rest sg.dNext e'

/-- Exact IO trace of Phase 4 + Phase 5 reaching `.Lc1_done` (`0x0710..0x075e`). -/
def c1PostLoopTr (inp : C1RunInputs) : List (BitVec 32 × BioIoOp) :=
  purePcs [0x0710#32, 0x0712#32, 0x0714#32] ++
  c1Zero8Tr ++
  purePcs [0x0716#32, 0x0718#32] ++
  c1E0FwdTr inp.e0 ++
  purePcs [0x0726#32, 0x0728#32] ++
  c1SgLoopTr inp.sgRounds c1ZeroWords inp.e0 ++
  purePcs [0x0750#32, 0x0752#32, 0x0754#32] ++
  c1PopX17Tr inp.zInv ++
  purePcs [0x0756#32, 0x0758#32, 0x075a#32, 0x075c#32] ++
  feMulTr 1 ++
  [(0x075e#32, .pure)] ++
  c1PushX19Tr (c1FinalAffY inp)

/-- Complete Core 1 IO trace from reset (`pc = 0x0000`) to intentional BIO park (`pc = 0x0760`). -/
def c1FullTr (inp : C1RunInputs) : List (BitVec 32 × BioIoOp) :=
  c1PreLoopTr inp ++
  c1CombLoopTr inp.combRounds (c1AfterJ21Y inp) ++
  c1PostLoopTr inp

/-! ## 3. Exact PicoRV32 RTL-Cycle Model (Decoded Directly from Linked RV32IMC Bytes) -/

/-- RV32IMC+Zmmul instruction class decoded directly from Core 1's linked halfwords. -/
inductive C1InsnClass where
  | alu | load | store | mul | jal | jalr | branch | halt
  deriving DecidableEq, Repr

/-- Exact instruction byte size (`2` or `4`) at `pc` in `ed25519_4core_c1`. -/
def c1InsnSizeAt (pc : BitVec 32) : BitVec 32 :=
  let lo := coreHwAt 1 (pc.toNat / 2)
  if lo.extractLsb' 0 2 == 3#2 then 4#32 else 2#32

/-- Pure RV32IMC+Zmmul opcode classifier directly on Core 1's linked bytes (`coreHwAt 1`). -/
def c1ClassifyPc (pc : BitVec 32) : C1InsnClass :=
  let idx := pc.toNat / 2
  let lo := coreHwAt 1 idx
  if lo == 0#16 then .halt
  else
    let q := lo.extractLsb' 0 2
    if q == 3#2 then
      let hi := coreHwAt 1 (idx + 1)
      let w : BitVec 32 := hi ++ lo
      let opc := w.extractLsb' 0 7
      if opc == 0x03#7 then .load
      else if opc == 0x23#7 then .store
      else if opc == 0x6f#7 then .jal
      else if opc == 0x67#7 then .jalr
      else if opc == 0x63#7 then .branch
      else if opc == 0x33#7 && w.extractLsb' 25 7 == 1#7 then .mul
      else .alu
    else
      let f3 := lo.extractLsb' 13 3
      if q == 0#2 then
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else .alu
      else if q == 1#2 then
        if f3 == 1#3 || f3 == 5#3 then .jal
        else if f3 == 6#3 || f3 == 7#3 then .branch
        else .alu
      else
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else if f3 == 4#3 && lo.extractLsb' 2 5 == 0#5 && lo.extractLsb' 7 5 != 0#5 then .jalr
        else .alu

/-- Exact PicoRV32 RTL cycle cost per instruction class (`COMPRESSED_ISA=1`,
`ENABLE_FAST_MUL=1`, `BARREL_SHIFTER=1`, `TWO_CYCLE_ALU=0`, `0`-mis32). -/
def c1InsnPicoCyc (cls : C1InsnClass) (taken : Bool) : Nat :=
  match cls with
  | .alu => 4
  | .load => 6
  | .store => 5
  | .mul => 5
  | .jal => 8
  | .jalr => 6
  | .branch => if taken then 10 else 6
  | .halt => 1

/-- Total PicoRV32 RTL cycle count over a PC trace terminating at `endPc`. -/
def c1PcsPicoCyc : List (BitVec 32) → BitVec 32 → Nat
  | [], _ => 0
  | [pc], endPc => c1InsnPicoCyc (c1ClassifyPc pc) (endPc != pc + c1InsnSizeAt pc)
  | pc :: nxt :: rest, endPc =>
    c1InsnPicoCyc (c1ClassifyPc pc) (nxt != pc + c1InsnSizeAt pc) +
      c1PcsPicoCyc (nxt :: rest) endPc

theorem c1PcsPicoCyc_append (xs ys : List (BitVec 32)) (endPc : BitVec 32) :
    c1PcsPicoCyc (xs ++ ys) endPc =
      match ys with
      | [] => c1PcsPicoCyc xs endPc
      | y :: _ => c1PcsPicoCyc xs y + c1PcsPicoCyc ys endPc := by
  induction xs with
  | nil => cases ys <;> simp [c1PcsPicoCyc]
  | cons x rest ih =>
    cases rest with
    | nil => cases ys <;> simp [c1PcsPicoCyc]
    | cons x2 rest2 =>
      cases ys with
      | nil => simp [c1PcsPicoCyc]
      | cons y ys' =>
        simp only [List.cons_append, c1PcsPicoCyc]
        rw [← List.cons_append, ih, Nat.add_assoc]

theorem c1PcsPicoCyc_append_cons (xs : List (BitVec 32)) (y : BitVec 32)
    (ys : List (BitVec 32)) (endPc : BitVec 32) :
    c1PcsPicoCyc (xs ++ y :: ys) endPc =
      c1PcsPicoCyc xs y + c1PcsPicoCyc (y :: ys) endPc :=
  c1PcsPicoCyc_append xs (y :: ys) endPc

/-- Exact dispatch-cycle equality of `c1_addsub_ct` (`26 == 26` cyc across both branches)
at both call sites (`0x0656` and `0x066a`). -/
theorem c1_addsub_ct_dispatch_cyc_eq (callPc : BitVec 32)
    (hcall : callPc = 0x0656#32 ∨ callPc = 0x066a#32) :
    c1PcsPicoCyc [callPc, 0x063c#32, 0x0640#32, 0x0642#32] 0x0088#32 = 26 ∧
    c1PcsPicoCyc [callPc, 0x063c#32, 0x0644#32] 0x0014#32 = 26 := by
  rcases hcall with rfl | rfl <;> decide

/-- Exact body-cycle equality of `fe_add_fifo` and `fe_sub_ba_fifo` (`455 == 455` cyc). -/
theorem c1_addsub_ct_body_cyc_eq (loc rem : List (BitVec 32)) (retPc : BitVec 32)
    (hl : loc.length = 8) (hr : rem.length = 8) :
    c1PcsPicoCyc ((feAddFifoTr 0 1 loc rem).map Prod.fst) retPc = 455 ∧
    c1PcsPicoCyc ((feSubBaFifoTr 0 1 loc rem).map Prod.fst) retPc = 455 := by
  rw [feAddFifoTr_pcs 0 1 loc rem hl hr, feSubBaFifoTr_pcs 0 1 loc rem hl hr]
  have hRet : ∀ r : BitVec 32, c1PcsPicoCyc [0x84#32] r = 6 := fun r => by
    dsimp only [c1PcsPicoCyc]
    have hc : c1ClassifyPc 0x84#32 = .jalr := by decide +kernel
    rw [hc]
    rfl
  have h1 : ∀ r : BitVec 32,
      c1PcsPicoCyc ((feAddFifoTr 0 1 c1ZeroWords c1ZeroWords).map Prod.fst) r = 455 := by
    intro r
    have hsplit : (feAddFifoTr 0 1 c1ZeroWords c1ZeroWords).map Prod.fst =
        ((feAddFifoTr 0 1 c1ZeroWords c1ZeroWords).map Prod.fst).dropLast ++ [0x84#32] := by
      decide +kernel
    rw [hsplit, c1PcsPicoCyc_append]
    dsimp only
    have hpre : c1PcsPicoCyc
        (((feAddFifoTr 0 1 c1ZeroWords c1ZeroWords).map Prod.fst).dropLast) 0x84#32 = 449 := by
      decide +kernel
    rw [hpre, hRet r]
  have h2 : ∀ r : BitVec 32,
      c1PcsPicoCyc ((feSubBaFifoTr 0 1 c1ZeroWords c1ZeroWords).map Prod.fst) r = 455 := by
    intro r
    have hsplit : (feSubBaFifoTr 0 1 c1ZeroWords c1ZeroWords).map Prod.fst =
        ((feSubBaFifoTr 0 1 c1ZeroWords c1ZeroWords).map Prod.fst).dropLast ++ [0x84#32] := by
      decide +kernel
    rw [hsplit, c1PcsPicoCyc_append]
    dsimp only
    have hpre : c1PcsPicoCyc
        (((feSubBaFifoTr 0 1 c1ZeroWords c1ZeroWords).map Prod.fst).dropLast) 0x84#32 = 449 := by
      decide +kernel
    rw [hpre, hRet r]
  exact ⟨h1 retPc, h2 retPc⟩

/-- **Exact PicoRV32 RTL-Cycle Balance of `c1_addsub_ct` (`455 + 26 == 481` cyc):**
Both `neg = false` (`fe_add_fifo`) and `neg = true` (`fe_sub_ba_fifo`) take identically
`26 + 455 = 481` cycles at both `c1_madd` call sites (`0x0656` and `0x066a`). -/
theorem c1_addsub_ct_total_cyc_eq (callPc retPc : BitVec 32)
    (hcall : callPc = 0x0656#32 ∨ callPc = 0x066a#32)
    (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    c1PcsPicoCyc (callPc :: (c1AddSubCtTr neg loc rem).map Prod.fst) retPc = 481 := by
  have ⟨hdF, hdT⟩ := c1_addsub_ct_dispatch_cyc_eq callPc hcall
  have ⟨hbF, hbT⟩ := c1_addsub_ct_body_cyc_eq loc rem retPc hl hr
  have hAddHd : ∃ tl, (feAddFifoTr 0 1 loc rem).map Prod.fst = 0x0088#32 :: tl := by
    rw [feAddFifoTr_pcs 0 1 loc rem hl hr]
    exact ⟨_, rfl⟩
  have hSubHd : ∃ tl, (feSubBaFifoTr 0 1 loc rem).map Prod.fst = 0x0014#32 :: tl := by
    rw [feSubBaFifoTr_pcs 0 1 loc rem hl hr]
    exact ⟨_, rfl⟩
  cases neg with
  | false =>
    rcases hAddHd with ⟨tl, htl⟩
    have hEq : callPc :: (c1AddSubCtTr false loc rem).map Prod.fst =
        [callPc, 0x063c#32, 0x0640#32, 0x0642#32] ++ (feAddFifoTr 0 1 loc rem).map Prod.fst := by
      simp [c1AddSubCtTr]
    rw [hEq, c1PcsPicoCyc_append, htl]
    dsimp only
    rw [hdF, ← htl, hbF]
  | true =>
    rcases hSubHd with ⟨tl, htl⟩
    have hEq : callPc :: (c1AddSubCtTr true loc rem).map Prod.fst =
        [callPc, 0x063c#32, 0x0644#32] ++ (feSubBaFifoTr 0 1 loc rem).map Prod.fst := by
      simp [c1AddSubCtTr]
    rw [hEq, c1PcsPicoCyc_append, htl]
    dsimp only
    rw [hdT, ← htl, hbT]

/-! ## 4. Communication-Trace, Cycle-Balance, Outside-`c1_addsub_ct` PC & Data-Address CT -/

/-- Project `tr` to all PCs outside `c1_addsub_ct` calls (`[0x0014, 0x00ec)` and
`[0x063c, 0x0646)`). -/
def c1OutsideAddSubCtPcs (tr : List (BitVec 32 × BioIoOp)) : List (BitVec 32) :=
  (tr.map Prod.fst).filter fun pc =>
    !(0x14 ≤ pc.toNat && pc.toNat < 0xec) && !(0x63c ≤ pc.toNat && pc.toNat < 0x646)

theorem c1OutsideAddSubCtPcs_append (t1 t2 : List (BitVec 32 × BioIoOp)) :
    c1OutsideAddSubCtPcs (t1 ++ t2) = c1OutsideAddSubCtPcs t1 ++ c1OutsideAddSubCtPcs t2 := by
  simp [c1OutsideAddSubCtPcs]

theorem c1AddSubCtTr_outsidePcs_nil (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    c1OutsideAddSubCtPcs (c1AddSubCtTr neg loc rem) = [] := by
  have hadd : c1OutsideAddSubCtPcs (feAddFifoTr 0 1 loc rem) = [] := by
    unfold c1OutsideAddSubCtPcs
    rw [feAddFifoTr_pcs 0 1 loc rem hl hr]
    decide
  have hsub : c1OutsideAddSubCtPcs (feSubBaFifoTr 0 1 loc rem) = [] := by
    unfold c1OutsideAddSubCtPcs
    rw [feSubBaFifoTr_pcs 0 1 loc rem hl hr]
    decide
  cases neg with
  | false =>
    simp only [c1AddSubCtTr, Bool.false_eq_true, ↓reduceIte, c1OutsideAddSubCtPcs_append, hadd,
      List.append_nil]
    decide
  | true =>
    simp only [c1AddSubCtTr, ↓reduceIte, c1OutsideAddSubCtPcs_append, hsub, List.append_nil]
    decide

private theorem pfAdd8_len (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    (pfAdd8 a b).length = 8 := (pfAdd8_mod ha hb).1

private theorem pfSub8_len (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    (pfSub8 a b).length = 8 := (pfSub8_mod ha hb).1

private theorem reduce512_8_win4Mul16_len (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    (reduce512_8 (win4Mul16 a b)).length = 8 := (feMul8_mod ha hb).1

private theorem sgUpdateDeBv_len (u v : BitVec 32) (d e : List (BitVec 32))
    (hd : d.length = 8) (he : e.length = 8) :
    (sgUpdateDeBv u v d e).length = 8 := by
  rcases d with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hd
  rcases e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases he
  rfl

private theorem c1MaddEval_lens (h : Fin 2) (m : C1MaddIn) (Y : List (BitVec 32))
    (hm : m.Valid) (hY : Y.length = 8) :
    let (u1, m1, hOut, yNew) := c1MaddEval h m.idx m.neg Y m.X m.M0 m.gEff
    u1.length = 8 ∧ m1.length = 8 ∧ hOut.length = 8 ∧ yNew.length = 8 := by
  dsimp only [c1MaddEval]
  let u1 := if m.neg then pfSub8 m.X Y else pfAdd8 Y m.X
  have hU : u1.length = 8 := by
    dsimp only [u1]
    cases m.neg
    · exact pfAdd8_len Y m.X hY hm.1
    · exact pfSub8_len m.X Y hm.1 hY
  let m1 := reduce512_8 (win4Mul16 u1 (coreTblWords 1 h m.idx))
  have hM1 : m1.length = 8 :=
    reduce512_8_win4Mul16_len u1 _ hU (coreTblWords_len 1 h m.idx rfl)
  let hOut := if m.neg then pfSub8 m.M0 m1 else pfAdd8 m1 m.M0
  have hH : hOut.length = 8 := by
    dsimp only [hOut]
    cases m.neg
    · exact pfAdd8_len m1 m.M0 hM1 hm.2.1
    · exact pfSub8_len m.M0 m1 hm.2.1 hM1
  exact ⟨hU, hM1, hH, reduce512_8_win4Mul16_len m.gEff hOut hm.2.2 hH⟩

private theorem c1MaddY_len (h : Fin 2) (m : C1MaddIn) (Y : List (BitVec 32))
    (hm : m.Valid) (hY : Y.length = 8) : (c1MaddY h m Y).length = 8 :=
  (c1MaddEval_lens h m Y hm hY).2.2.2

private theorem c1PtDblEval_lens (Y A gNeg : List (BitVec 32))
    (hY : Y.length = 8) (hA : A.length = 8) (hG : gNeg.length = 8) :
    let (b, h', yNew) := c1PtDblEval Y A gNeg
    b.length = 8 ∧ h'.length = 8 ∧ yNew.length = 8 := by
  dsimp only [c1PtDblEval]
  have hB := reduce512_8_win4Mul16_len Y Y hY hY
  have hH := pfAdd8_len _ A hB hA
  exact ⟨hB, hH, reduce512_8_win4Mul16_len gNeg _ hG hH⟩

private theorem c1CombRoundEval_len (rd : C1CombRoundIn) (Y : List (BitVec 32))
    (hrd : rd.Valid) (hY : Y.length = 8) : (c1CombRoundEval rd Y).length = 8 := by
  have hDbl := (c1PtDblEval_lens Y rd.A rd.gNeg hY hrd.1 hrd.2.1).2.2
  have hHi := c1MaddY_len ⟨1, by decide⟩ rd.maddHi _ hrd.2.2.1 hDbl
  exact c1MaddY_len ⟨0, by decide⟩ rd.maddLo _ hrd.2.2.2 hHi

private theorem c1CombLoopEval_len (rs : List C1CombRoundIn) (Y : List (BitVec 32))
    (hY : Y.length = 8) (hrs : ∀ rd ∈ rs, rd.Valid) :
    (c1CombLoopEval rs Y).length = 8 := by
  induction rs generalizing Y with
  | nil => exact hY
  | cons rd rest ih =>
    exact ih _ (c1CombRoundEval_len rd Y (hrs rd List.mem_cons_self) hY)
      (fun r hr => hrs r (List.mem_cons_of_mem _ hr))

private theorem c1PopX17Tr_ct (ws : List (BitVec 32)) (hw : ws.length = 8) :
    commTrace (c1PopX17Tr ws) = commTrace (c1PopX17Tr c1ZeroWords) ∧
    (c1PopX17Tr ws).map Prod.fst = (c1PopX17Tr c1ZeroWords).map Prod.fst := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hw
  exact ⟨rfl, rfl⟩

private theorem c1PushX19S1Tr_ct (w0 w1 w2 w3 w4 w5 w6 : BitVec 32) :
    commTrace (c1PushX19S1Tr w0 w1 w2 w3 w4 w5 w6) =
      commTrace (c1PushX19S1Tr 0#32 0#32 0#32 0#32 0#32 0#32 0#32) ∧
    (c1PushX19S1Tr w0 w1 w2 w3 w4 w5 w6).map Prod.fst =
      (c1PushX19S1Tr 0#32 0#32 0#32 0#32 0#32 0#32 0#32).map Prod.fst :=
  ⟨rfl, rfl⟩

private theorem c1PushX19Tr_ct (ws : List (BitVec 32)) (hw : ws.length = 8) :
    commTrace (c1PushX19Tr ws) = commTrace (c1PushX19Tr c1ZeroWords) ∧
    (c1PushX19Tr ws).map Prod.fst = (c1PushX19Tr c1ZeroWords).map Prod.fst := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hw
  exact ⟨rfl, rfl⟩

private theorem c1MaddPushHTr_ct (ws : List (BitVec 32)) (hw : ws.length = 8) :
    commTrace (c1MaddPushHTr ws) = commTrace (c1MaddPushHTr c1ZeroWords) ∧
    (c1MaddPushHTr ws).map Prod.fst = (c1MaddPushHTr c1ZeroWords).map Prod.fst := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hw
  exact ⟨rfl, rfl⟩

private theorem c1E0FwdTr_ct (ws : List (BitVec 32)) (hw : ws.length = 8) :
    commTrace (c1E0FwdTr ws) = commTrace (c1E0FwdTr c1ZeroWords) ∧
    (c1E0FwdTr ws).map Prod.fst = (c1E0FwdTr c1ZeroWords).map Prod.fst := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hw
  exact ⟨rfl, rfl⟩

private theorem feMulAFifoTr1_ct (ws : List (BitVec 32)) (hw : ws.length = 8) :
    commTrace (feMulAFifoTr 1 ws) = commTrace (feMulAFifoTr 1 c1ZeroWords) ∧
    (feMulAFifoTr 1 ws).map Prod.fst = (feMulAFifoTr 1 c1ZeroWords).map Prod.fst := by
  refine ⟨?_, feMulAFifoTr_pcs 1 ws hw⟩
  rcases ws with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hw
  have hPop : ∀ a b c d e f g h : BitVec 32,
      commTrace
        [(0x00ec#32, .pure), (0x00ee#32, .evWait 32#32), (0x00f0#32, .evClr 32#24),
         (0x00f2#32, .pure), (0x00f4#32, .pure),
         (0x00f6#32, .fifoPop 3 a), (0x00f8#32, .pure),
         (0x00f6#32, .fifoPop 3 b), (0x00f8#32, .pure),
         (0x00f6#32, .fifoPop 3 c), (0x00f8#32, .pure),
         (0x00f6#32, .fifoPop 3 d), (0x00f8#32, .pure),
         (0x00f6#32, .fifoPop 3 e), (0x00f8#32, .pure),
         (0x00f6#32, .fifoPop 3 f), (0x00f8#32, .pure),
         (0x00f6#32, .fifoPop 3 g), (0x00f8#32, .pure),
         (0x00f6#32, .fifoPop 3 h), (0x00f8#32, .pure)] =
      [.evWait 32#32, .evClr 32#24, .fifoPop 3, .fifoPop 3, .fifoPop 3, .fifoPop 3,
       .fifoPop 3, .fifoPop 3, .fifoPop 3, .fifoPop 3] := fun _ _ _ _ _ _ _ _ => rfl
  have h1 : ∀ a b c d e f g h : BitVec 32,
      commTrace (feMulAFifoTr 1 [a, b, c, d, e, f, g, h]) =
        commTrace (feMulAFifoTr 1 [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]) := by
    intro a b c d e f g h
    dsimp only [feMulAFifoTr]
    simp only [commTrace_append]
    congr 1
  exact h1 w0 w1 w2 w3 w4 w5 w6 w7

private theorem c1MaddTr_ct (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (y x m0 gEff : List (BitVec 32))
    (hY : y.length = 8) (hX : x.length = 8) (hM0 : m0.length = 8) (hG : gEff.length = 8) :
    let ref := c1MaddTr h ⟨0, by decide⟩ false c1ZeroWords c1ZeroWords c1ZeroWords c1ZeroWords
    commTrace (c1MaddTr h idx neg y x m0 gEff) = commTrace ref ∧
    c1OutsideAddSubCtPcs (c1MaddTr h idx neg y x m0 gEff) = c1OutsideAddSubCtPcs ref ∧
    (∀ retPc, c1PcsPicoCyc ((c1MaddTr h idx neg y x m0 gEff).map Prod.fst) retPc =
      c1PcsPicoCyc (ref.map Prod.fst) retPc) := by
  have hmV : (C1MaddIn.mk idx neg x m0 gEff).Valid := ⟨hX, hM0, hG⟩
  have hLens := c1MaddEval_lens h ⟨idx, neg, x, m0, gEff⟩ y hmV hY
  have hLensZ := c1MaddEval_lens h ⟨⟨0, by decide⟩, false, c1ZeroWords, c1ZeroWords, c1ZeroWords⟩
    c1ZeroWords ⟨rfl, rfl, rfl⟩ rfl
  dsimp only [c1MaddEval] at hLens hLensZ
  have hM1 := hLens.2.1
  have hH := hLens.2.2.1
  have hM1Z := hLensZ.2.1
  have hHZ := hLensZ.2.2.1
  have hCmdC : ∀ c : BitVec 32,
      commTrace [(0x064e#32, .fifoPop 1 c), (0x0650#32, .pure), (0x0652#32, .pure),
        (0x0654#32, .pure), (0x0656#32, .pure)] = [.fifoPop 1] := fun _ => rfl
  have hCmdP : ∀ c : BitVec 32,
      ([(0x064e#32, .fifoPop 1 c), (0x0650#32, .pure), (0x0652#32, .pure),
        (0x0654#32, .pure), (0x0656#32, .pure)] : List (BitVec 32 × BioIoOp)).map Prod.fst =
      [0x064e#32, 0x0650#32, 0x0652#32, 0x0654#32, 0x0656#32] := fun _ => rfl
  have hGct := feMulAFifoTr1_ct gEff hG
  have hOptCt : ∀ (w1 w2 : List (BitVec 32)), w1.length = 8 → w2.length = 8 →
      commTrace (if h.val = 1 then c1MaddPushHTr w1 else []) =
        commTrace (if h.val = 1 then c1MaddPushHTr w2 else []) ∧
      (if h.val = 1 then c1MaddPushHTr w1 else []).map Prod.fst =
        (if h.val = 1 then c1MaddPushHTr w2 else []).map Prod.fst := by
    intro w1 w2 hw1 hw2
    split
    · have c1 := c1MaddPushHTr_ct w1 hw1
      have c2 := c1MaddPushHTr_ct w2 hw2
      exact ⟨c1.1.trans c2.1.symm, c1.2.trans c2.2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hOpt := hOptCt _ _ hH hHZ
  refine ⟨?_, ?_, ?_⟩
  · simp only [c1MaddTr, c1MaddEval, commTrace_append, hCmdC,
      c1AddSubCtTr_comm neg y x hY hX,
      c1AddSubCtTr_comm false c1ZeroWords c1ZeroWords rfl rfl,
      c1AddSubCtTr_comm neg _ m0 hM1 hM0,
      c1AddSubCtTr_comm false _ c1ZeroWords hM1Z rfl,
      hOpt.1, hGct.1]
  · simp only [c1MaddTr, c1MaddEval, c1OutsideAddSubCtPcs_append,
      c1AddSubCtTr_outsidePcs_nil neg y x hY hX,
      c1AddSubCtTr_outsidePcs_nil false c1ZeroWords c1ZeroWords rfl rfl,
      c1AddSubCtTr_outsidePcs_nil neg _ m0 hM1 hM0,
      c1AddSubCtTr_outsidePcs_nil false _ c1ZeroWords hM1Z rfl]
    unfold c1OutsideAddSubCtPcs
    simp only [hCmdP, hOpt.2, hGct.2]
  · intro retPc
    have hSplit : ∀ (idx' : Fin 32) (neg' : Bool) (y' x' m0' g' : List (BitVec 32)),
        y'.length = 8 → x'.length = 8 → m0'.length = 8 → g'.length = 8 →
        let (_, m1', hOut', _) := c1MaddEval h idx' neg' y' x' m0' g'
        c1PcsPicoCyc ((c1MaddTr h idx' neg' y' x' m0' g').map Prod.fst) retPc =
          c1PcsPicoCyc ((purePcs [0x0646#32, 0x0648#32, 0x064c#32] ++ c1WaitEvTr 128#32).map
            Prod.fst ++ [0x064e#32, 0x0650#32, 0x0652#32, 0x0654#32]) 0x0656#32 +
          481 +
          c1PcsPicoCyc ((purePcs [0x0658#32, 0x065a#32, 0x065e#32, 0x0662#32, 0x0664#32] ++
            feMulTr 1).map Prod.fst ++ [0x0666#32, 0x0668#32]) 0x066a#32 +
          481 +
          c1PcsPicoCyc ((purePcs [0x066c#32, 0x066e#32, 0x0672#32] ++
            (if h.val = 1 then c1MaddPushHTr hOut' else []) ++
            purePcs [0x0690#32, 0x0694#32] ++ c1WaitEvTr 256#32 ++
            purePcs [0x0696#32, 0x0698#32, 0x069a#32, 0x069c#32] ++
            feMulAFifoTr 1 g').map Prod.fst) retPc := by
      intro idx' neg' y' x' m0' g' hy' hx' hm0' hg'
      have hl' := c1MaddEval_lens h ⟨idx', neg', x', m0', g'⟩ y' ⟨hx', hm0', hg'⟩ hy'
      dsimp only [c1MaddEval] at hl' ⊢
      let u1' := if neg' then pfSub8 x' y' else pfAdd8 y' x'
      let m1' := reduce512_8 (win4Mul16 u1' (coreTblWords 1 h idx'))
      let hOut' := if neg' then pfSub8 m0' m1' else pfAdd8 m1' m0'
      have hPcsEq : (c1MaddTr h idx' neg' y' x' m0' g').map Prod.fst =
          ((purePcs [0x0646#32, 0x0648#32, 0x064c#32] ++ c1WaitEvTr 128#32).map Prod.fst ++
            [0x064e#32, 0x0650#32, 0x0652#32, 0x0654#32]) ++
          (0x0656#32 :: (c1AddSubCtTr neg' y' x').map Prod.fst) ++
          ((purePcs [0x0658#32, 0x065a#32, 0x065e#32, 0x0662#32, 0x0664#32] ++
            feMulTr 1).map Prod.fst ++ [0x0666#32, 0x0668#32]) ++
          (0x066a#32 :: (c1AddSubCtTr neg' m1' m0').map Prod.fst) ++
          (purePcs [0x066c#32, 0x066e#32, 0x0672#32] ++
            (if h.val = 1 then c1MaddPushHTr hOut' else []) ++
            purePcs [0x0690#32, 0x0694#32] ++ c1WaitEvTr 256#32 ++
            purePcs [0x0696#32, 0x0698#32, 0x069a#32, 0x069c#32] ++
            feMulAFifoTr 1 g').map Prod.fst := by
        simp only [c1MaddTr, c1MaddEval, purePcs, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append, u1', m1', hOut']
      have hMidHd : ∃ tl,
          ((purePcs [0x0658#32, 0x065a#32, 0x065e#32, 0x0662#32, 0x0664#32] ++
            feMulTr 1).map Prod.fst ++ [0x0666#32, 0x0668#32]) = 0x0658#32 :: tl :=
        ⟨_, rfl⟩
      have hTailHd : ∃ tl,
          (purePcs [0x066c#32, 0x066e#32, 0x0672#32] ++
            (if h.val = 1 then c1MaddPushHTr hOut' else []) ++
            purePcs [0x0690#32, 0x0694#32] ++ c1WaitEvTr 256#32 ++
            purePcs [0x0696#32, 0x0698#32, 0x069a#32, 0x069c#32] ++
            feMulAFifoTr 1 g').map Prod.fst = 0x066c#32 :: tl :=
        ⟨_, by simp only [purePcs, List.map_append, List.map_cons, List.cons_append]; exact rfl⟩
      rcases hMidHd with ⟨mtl, hmtl⟩
      rcases hTailHd with ⟨ttl, httl⟩
      rw [hPcsEq, httl, c1PcsPicoCyc_append_cons, c1PcsPicoCyc_append_cons, hmtl,
        c1PcsPicoCyc_append_cons, c1PcsPicoCyc_append_cons, ← httl, ← hmtl]
      have h1 := c1_addsub_ct_total_cyc_eq 0x0656#32 0x0658#32 (.inl rfl) neg' y' x' hy' hx'
      have h2 := c1_addsub_ct_total_cyc_eq 0x066a#32 0x066c#32 (.inr rfl) neg' m1' m0' hl'.2.1 hm0'
      rw [h1, h2]
    rw [hSplit idx neg y x m0 gEff hY hX hM0 hG,
      hSplit ⟨0, by decide⟩ false c1ZeroWords c1ZeroWords c1ZeroWords c1ZeroWords rfl rfl rfl rfl]
    simp only [List.map_append, hOpt.2, hGct.2]

private theorem c1PtDblTr_ct (y a gNeg : List (BitVec 32))
    (hY : y.length = 8) (hA : a.length = 8) (hG : gNeg.length = 8) :
    let ref := c1PtDblTr c1ZeroWords c1ZeroWords c1ZeroWords
    commTrace (c1PtDblTr y a gNeg) = commTrace ref ∧
    (c1PtDblTr y a gNeg).map Prod.fst = ref.map Prod.fst ∧
    ∃ tl, (c1PtDblTr y a gNeg).map Prod.fst = 0x06cc#32 :: tl := by
  have hLens := c1PtDblEval_lens y a gNeg hY hA hG
  have hLensZ := c1PtDblEval_lens c1ZeroWords c1ZeroWords c1ZeroWords rfl rfl rfl
  dsimp only [c1PtDblTr, c1PtDblEval] at hLens hLensZ ⊢
  generalize hb1 : reduce512_8 (win4Mul16 y y) = b1 at hLens ⊢
  generalize hh1 : pfAdd8 b1 a = h1 at hLens ⊢
  generalize hb0 : reduce512_8 (win4Mul16 c1ZeroWords c1ZeroWords) = b0 at hLensZ ⊢
  generalize hh0 : pfAdd8 b0 c1ZeroWords = h0 at hLensZ ⊢
  rcases y with _ | ⟨y0,
    _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hY
  rcases h1 with _ | ⟨h0',
    _ | ⟨h1', _ | ⟨h2', _ | ⟨h3', _ | ⟨h4', _ | ⟨h5', _ | ⟨h6', _ | ⟨h7', _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hLens.2.1
  rcases h0 with _ | ⟨z0,
    _ | ⟨z1, _ | ⟨z2, _ | ⟨z3, _ | ⟨z4, _ | ⟨z5, _ | ⟨z6, _ | ⟨z7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hLensZ.2.1
  have hPop := c1PopX17Tr_ct gNeg hG
  have hAddC := feAddFifoTr_comm b1 a hLens.1 hA
  have hAddCZ := feAddFifoTr_comm b0 c1ZeroWords hLensZ.1 rfl
  have hAddP := feAddFifoTr_pcs 0 1 b1 a hLens.1 hA
  have hAddPZ := feAddFifoTr_pcs 0 1 b0 c1ZeroWords hLensZ.1 rfl
  have hS1y := c1PushX19S1Tr_ct y0 y1 y2 y3 y4 y5 y6
  have hS1h := c1PushX19S1Tr_ct h0' h1' h2' h3' h4' h5' h6'
  have hS1z := c1PushX19S1Tr_ct z0 z1 z2 z3 z4 z5 z6
  have hC1 : ∀ w : BitVec 32,
      commTrace [(0x06cc#32, .pure), (0x06ce#32, .fifoPush 3 w), (0x06d0#32, .pure),
        (0x06d4#32, .pure), (0x06d6#32, .pure)] = [.fifoPush 3] := fun _ => rfl
  have hC2 : ∀ w : BitVec 32,
      commTrace [(0x06ec#32, .pure), (0x06ee#32, .evSet 4#24),
        (0x06f0#32, .pure), (0x06f2#32, .fifoPush 3 w), (0x06f4#32, .pure),
        (0x06f8#32, .pure), (0x06fa#32, .pure)] = [.evSet 4#24, .fifoPush 3] := fun _ => rfl
  have hP1 : ∀ w : BitVec 32,
      ([(0x06cc#32, .pure), (0x06ce#32, .fifoPush 3 w), (0x06d0#32, .pure),
        (0x06d4#32, .pure), (0x06d6#32, .pure)] : List (BitVec 32 × BioIoOp)).map Prod.fst =
      [0x06cc#32, 0x06ce#32, 0x06d0#32, 0x06d4#32, 0x06d6#32] := fun _ => rfl
  have hP2 : ∀ w : BitVec 32,
      ([(0x06ec#32, .pure), (0x06ee#32, .evSet 4#24),
        (0x06f0#32, .pure), (0x06f2#32, .fifoPush 3 w), (0x06f4#32, .pure),
        (0x06f8#32, .pure), (0x06fa#32, .pure)] : List (BitVec 32 × BioIoOp)).map Prod.fst =
      [0x06ec#32, 0x06ee#32, 0x06f0#32, 0x06f2#32, 0x06f4#32, 0x06f8#32, 0x06fa#32] := fun _ => rfl
  have hz8 : c1ZeroWords = [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] := rfl
  refine ⟨?_, ?_, ⟨_, rfl⟩⟩
  · rw [hz8]
    dsimp only
    rw [← hz8]
    simp only [commTrace_append, hC1, hC2, hS1y.1, hS1h.1, hS1z.1, hAddC, hAddCZ, hPop.1]
  · rw [hz8]
    dsimp only
    rw [← hz8]
    simp only [List.map_append, hP1, hP2, hS1y.2, hS1h.2, hS1z.2, hAddP, hAddPZ, hPop.2]

private theorem c1CombLoopTr_ct (rs : List C1CombRoundIn) (Y : List (BitVec 32))
    (hY : Y.length = 8) (hrs : ∀ rd ∈ rs, rd.Valid) :
    let zM : C1MaddIn := ⟨⟨0, by decide⟩, false, c1ZeroWords, c1ZeroWords, c1ZeroWords⟩
    let zRd : C1CombRoundIn := ⟨c1ZeroWords, c1ZeroWords, zM, zM⟩
    let ref := c1CombLoopTr (List.replicate rs.length zRd) c1ZeroWords
    commTrace (c1CombLoopTr rs Y) = commTrace ref ∧
    c1OutsideAddSubCtPcs (c1CombLoopTr rs Y) = c1OutsideAddSubCtPcs ref ∧
    (∀ retPc : BitVec 32,
      c1PcsPicoCyc ((c1CombLoopTr rs Y).map Prod.fst) retPc =
        c1PcsPicoCyc (ref.map Prod.fst) retPc) ∧
    (rs ≠ [] → ∃ tl, (c1CombLoopTr rs Y).map Prod.fst = 0x06cc#32 :: tl) := by
  let zM : C1MaddIn := ⟨⟨0, by decide⟩, false, c1ZeroWords, c1ZeroWords, c1ZeroWords⟩
  let zRd : C1CombRoundIn := ⟨c1ZeroWords, c1ZeroWords, zM, zM⟩
  have hzValid : zRd.Valid := ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have hOne : ∀ (rd : C1CombRoundIn) (Yv : List (BitVec 32)), rd.Valid → Yv.length = 8 →
      commTrace (c1CombRoundTr rd Yv) = commTrace (c1CombRoundTr zRd c1ZeroWords) ∧
      c1OutsideAddSubCtPcs (c1CombRoundTr rd Yv) =
        c1OutsideAddSubCtPcs (c1CombRoundTr zRd c1ZeroWords) ∧
      (∀ retPc, c1PcsPicoCyc ((c1CombRoundTr rd Yv).map Prod.fst) retPc =
        c1PcsPicoCyc ((c1CombRoundTr zRd c1ZeroWords).map Prod.fst) retPc) ∧
      (∃ tl, (c1CombRoundTr rd Yv).map Prod.fst = 0x06cc#32 :: tl) := by
    intro rd Yv hrd hYv
    have hDblL : (c1PtDblEval Yv rd.A rd.gNeg).2.2.length = 8 :=
      (c1PtDblEval_lens Yv rd.A rd.gNeg hYv hrd.1 hrd.2.1).2.2
    have hHiL : (c1MaddY ⟨1, by decide⟩ rd.maddHi (c1PtDblEval Yv rd.A rd.gNeg).2.2).length = 8 :=
      c1MaddY_len ⟨1, by decide⟩ rd.maddHi _ hrd.2.2.1 hDblL
    have hDblLZ : (c1PtDblEval c1ZeroWords c1ZeroWords c1ZeroWords).2.2.length = 8 :=
      (c1PtDblEval_lens c1ZeroWords c1ZeroWords c1ZeroWords rfl rfl rfl).2.2
    have hHiLZ : (c1MaddY ⟨1, by decide⟩ zM
        (c1PtDblEval c1ZeroWords c1ZeroWords c1ZeroWords).2.2).length = 8 :=
      c1MaddY_len ⟨1, by decide⟩ zM _ ⟨rfl, rfl, rfl⟩ hDblLZ
    have hDbl := c1PtDblTr_ct Yv rd.A rd.gNeg hYv hrd.1 hrd.2.1
    have hMH := c1MaddTr_ct ⟨1, by decide⟩ rd.maddHi.idx rd.maddHi.neg
      (c1PtDblEval Yv rd.A rd.gNeg).2.2 rd.maddHi.X rd.maddHi.M0 rd.maddHi.gEff
      hDblL hrd.2.2.1.1 hrd.2.2.1.2.1 hrd.2.2.1.2.2
    have hML := c1MaddTr_ct ⟨0, by decide⟩ rd.maddLo.idx rd.maddLo.neg
      (c1MaddY ⟨1, by decide⟩ rd.maddHi (c1PtDblEval Yv rd.A rd.gNeg).2.2)
      rd.maddLo.X rd.maddLo.M0 rd.maddLo.gEff hHiL hrd.2.2.2.1 hrd.2.2.2.2.1 hrd.2.2.2.2.2
    have hMHz := c1MaddTr_ct ⟨1, by decide⟩ ⟨0, by decide⟩ false
      (c1PtDblEval c1ZeroWords c1ZeroWords c1ZeroWords).2.2 c1ZeroWords c1ZeroWords
      c1ZeroWords hDblLZ rfl rfl rfl
    have hMLz := c1MaddTr_ct ⟨0, by decide⟩ ⟨0, by decide⟩ false
      (c1MaddY ⟨1, by decide⟩ zM (c1PtDblEval c1ZeroWords c1ZeroWords c1ZeroWords).2.2)
      c1ZeroWords c1ZeroWords c1ZeroWords hHiLZ rfl rfl rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [c1CombRoundTr, c1MaddInTr, commTrace_append]
      dsimp only [zRd, zM] at hMHz hMLz ⊢
      rw [hDbl.1, hMH.1, hML.1, hMHz.1, hMLz.1]
    · have hDblOut : c1OutsideAddSubCtPcs (c1PtDblTr Yv rd.A rd.gNeg) =
          c1OutsideAddSubCtPcs (c1PtDblTr c1ZeroWords c1ZeroWords c1ZeroWords) := by
        unfold c1OutsideAddSubCtPcs
        rw [hDbl.2.1]
      simp only [c1CombRoundTr, c1MaddInTr, c1OutsideAddSubCtPcs_append]
      dsimp only [zRd, zM] at hMHz hMLz ⊢
      rw [hDblOut, hMH.2.1, hML.2.1, hMHz.2.1, hMLz.2.1]
    · intro retPc
      have hMHhd : ∀ h m Ym, ∃ tl, (c1MaddInTr h m Ym).map Prod.fst = 0x0646#32 :: tl :=
        fun _ _ _ => ⟨_, rfl⟩
      rcases hMHhd ⟨1, by decide⟩ rd.maddHi _ with ⟨t1, ht1⟩
      rcases hMHhd ⟨0, by decide⟩ rd.maddLo _ with ⟨t2, ht2⟩
      rcases hMHhd ⟨1, by decide⟩ zM _ with ⟨t1z, ht1z⟩
      rcases hMHhd ⟨0, by decide⟩ zM _ with ⟨t2z, ht2z⟩
      simp only [c1CombRoundTr, List.map_append, List.map_cons, List.map_nil, purePcs]
      rw [c1PcsPicoCyc_append_cons, ht2, c1PcsPicoCyc_append_cons, ← ht2,
        c1PcsPicoCyc_append_cons, ht1, c1PcsPicoCyc_append_cons, ← ht1,
        c1PcsPicoCyc_append_cons]
      rw [c1PcsPicoCyc_append_cons, ht2z, c1PcsPicoCyc_append_cons, ← ht2z,
        c1PcsPicoCyc_append_cons, ht1z, c1PcsPicoCyc_append_cons, ← ht1z,
        c1PcsPicoCyc_append_cons]
      dsimp only [c1MaddInTr, zRd, zM] at hMHz hMLz ⊢
      rw [hDbl.2.1, hMH.2.2, hMHz.2.2, hML.2.2, hMLz.2.2]
    · rcases hDbl.2.2 with ⟨tl, htl⟩
      simp only [c1CombRoundTr, List.map_append, List.append_assoc, htl, List.cons_append]
      exact ⟨_, rfl⟩
  have hrefEq : ∀ (n : Nat) (Yz : List (BitVec 32)), Yz.length = 8 →
      commTrace (c1CombLoopTr (List.replicate n zRd) Yz) =
        commTrace (c1CombLoopTr (List.replicate n zRd) c1ZeroWords) ∧
      c1OutsideAddSubCtPcs (c1CombLoopTr (List.replicate n zRd) Yz) =
        c1OutsideAddSubCtPcs (c1CombLoopTr (List.replicate n zRd) c1ZeroWords) ∧
      (∀ retPc, c1PcsPicoCyc ((c1CombLoopTr (List.replicate n zRd) Yz).map Prod.fst) retPc =
        c1PcsPicoCyc ((c1CombLoopTr (List.replicate n zRd) c1ZeroWords).map Prod.fst) retPc) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨rfl, rfl, fun _ => rfl⟩
    | succ k ihk =>
      intro Yz hYz
      have h1z := hOne zRd Yz hzValid hYz
      have hYz' := c1CombRoundEval_len zRd Yz hzValid hYz
      have hZ' := c1CombRoundEval_len zRd c1ZeroWords hzValid rfl
      have hk1 := ihk _ hYz'
      have hk2 := ihk _ hZ'
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.replicate_succ, c1CombLoopTr, commTrace_append, h1z.1, hk1.1, hk2.1]
      · simp only [List.replicate_succ, c1CombLoopTr, c1OutsideAddSubCtPcs_append,
          h1z.2.1, hk1.2.1, hk2.2.1]
      · intro retPc
        simp only [List.replicate_succ, c1CombLoopTr, List.map_append]
        cases k with
        | zero =>
          simp only [List.replicate_zero, c1CombLoopTr, List.map_nil, List.append_nil]
          exact h1z.2.2.1 retPc
        | succ k' =>
          rcases (hOne zRd _ hzValid hYz').2.2.2 with ⟨tl1, htl1⟩
          rcases (hOne zRd _ hzValid hZ').2.2.2 with ⟨tl2, htl2⟩
          have hL : (c1CombLoopTr (List.replicate (k' + 1) zRd)
              (c1CombRoundEval zRd Yz)).map Prod.fst = 0x06cc#32 :: (tl1 ++
              (c1CombLoopTr (List.replicate k' zRd)
                (c1CombRoundEval zRd (c1CombRoundEval zRd Yz))).map Prod.fst) := by
            simp only [List.replicate_succ, c1CombLoopTr, List.map_append, htl1, List.cons_append]
          have hR : (c1CombLoopTr (List.replicate (k' + 1) zRd)
              (c1CombRoundEval zRd c1ZeroWords)).map Prod.fst = 0x06cc#32 :: (tl2 ++
              (c1CombLoopTr (List.replicate k' zRd)
                (c1CombRoundEval zRd (c1CombRoundEval zRd c1ZeroWords))).map Prod.fst) := by
            simp only [List.replicate_succ, c1CombLoopTr, List.map_append, htl2, List.cons_append]
          rw [hL, c1PcsPicoCyc_append_cons, ← hL, hR, c1PcsPicoCyc_append_cons, ← hR,
            h1z.2.2.1 0x06cc#32, hk1.2.2 retPc, hk2.2.2 retPc]
  induction rs generalizing Y with
  | nil => exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
  | cons rd rest ih =>
    have hrd := hrs rd List.mem_cons_self
    have hY' := c1CombRoundEval_len rd Y hrd hY
    have h1 := hOne rd Y hrd hY
    have hrest := ih _ hY' (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
    have hZ' := c1CombRoundEval_len zRd c1ZeroWords hzValid rfl
    have hrefZ := hrefEq rest.length (c1CombRoundEval zRd c1ZeroWords) hZ'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.replicate_succ, c1CombLoopTr, commTrace_append]
      rw [h1.1, hrest.1, hrefZ.1]
    · simp only [List.length_cons, List.replicate_succ, c1CombLoopTr, c1OutsideAddSubCtPcs_append]
      rw [h1.2.1, hrest.2.1, hrefZ.2.1]
    · intro retPc
      cases rest with
      | nil =>
        simp only [List.length_singleton, List.replicate_succ, List.replicate_zero, c1CombLoopTr,
          List.append_nil]
        exact h1.2.2.1 retPc
      | cons rd2 rest2 =>
        have hStepL : c1CombLoopTr (rd :: rd2 :: rest2) Y =
            c1CombRoundTr rd Y ++ c1CombLoopTr (rd2 :: rest2) (c1CombRoundEval rd Y) := rfl
        have hlen : (rd :: rd2 :: rest2).length = (rest2.length + 1) + 1 := rfl
        have hStepR : c1CombLoopTr (zRd :: List.replicate (rest2.length + 1) zRd) c1ZeroWords =
            c1CombRoundTr zRd c1ZeroWords ++
              c1CombLoopTr (List.replicate (rest2.length + 1) zRd)
                (c1CombRoundEval zRd c1ZeroWords) := rfl
        rw [hStepL, hlen, List.replicate_succ, hStepR]
        simp only [List.map_append]
        rcases hrest.2.2.2 (List.cons_ne_nil _ _) with ⟨tl1, htl1⟩
        rcases (hOne zRd _ hzValid hZ').2.2.2 with ⟨tl2, htl2⟩
        have hR : (c1CombLoopTr (List.replicate (rest2.length + 1) zRd)
            (c1CombRoundEval zRd c1ZeroWords)).map Prod.fst = 0x06cc#32 :: (tl2 ++
            (c1CombLoopTr (List.replicate rest2.length zRd)
              (c1CombRoundEval zRd (c1CombRoundEval zRd c1ZeroWords))).map Prod.fst) := by
          simp only [List.replicate_succ, c1CombLoopTr, List.map_append, htl2, List.cons_append]
        have hrefZ' : c1PcsPicoCyc ((c1CombLoopTr (List.replicate (rest2.length + 1) zRd)
            (c1CombRoundEval zRd c1ZeroWords)).map Prod.fst) retPc =
            c1PcsPicoCyc ((c1CombLoopTr (List.replicate (rest2.length + 1) zRd)
              c1ZeroWords).map Prod.fst) retPc := hrefZ.2.2 retPc
        rw [htl1, c1PcsPicoCyc_append_cons, ← htl1, hR, c1PcsPicoCyc_append_cons, ← hR,
          h1.2.2.1 0x06cc#32, hrest.2.2.1 retPc, hrefZ']
        rfl
    · intro _
      rcases h1.2.2.2 with ⟨tl, htl⟩
      exact ⟨tl ++ (c1CombLoopTr rest (c1CombRoundEval rd Y)).map Prod.fst, by
        simp only [c1CombLoopTr, List.map_append, htl, List.cons_append]⟩

private theorem c1SgPushTr_ct (ws : List (BitVec 32)) (hw : ws.length = 8) :
    commTrace ((ws.map fun w => [(0x073e#32, BioIoOp.pure), (0x0740#32, .fifoPush 0 w),
      (0x0742#32, .pure), (0x0744#32, .pure), (0x0746#32, .pure)]).flatten) =
      List.replicate 8 (.fifoPush 0) ∧
    ((ws.map fun w => [(0x073e#32, BioIoOp.pure), (0x0740#32, .fifoPush 0 w),
      (0x0742#32, .pure), (0x0744#32, .pure), (0x0746#32, .pure)]).flatten).map Prod.fst =
      ((c1ZeroWords.map fun w => [(0x073e#32, BioIoOp.pure), (0x0740#32, .fifoPush 0 w),
        (0x0742#32, .pure), (0x0744#32, .pure), (0x0746#32, .pure)]).flatten).map Prod.fst := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hw
  exact ⟨rfl, rfl⟩

private theorem c1SgIterTr_ct (u v : BitVec 32) (d e dNext : List (BitVec 32))
    (hd : d.length = 8) (he : e.length = 8) (hdn : dNext.length = 8) :
    commTrace (c1SgIterTr u v d e dNext) =
      commTrace (c1SgIterTr 0#32 0#32 c1ZeroWords c1ZeroWords c1ZeroWords) ∧
    (c1SgIterTr u v d e dNext).map Prod.fst =
      (c1SgIterTr 0#32 0#32 c1ZeroWords c1ZeroWords c1ZeroWords).map Prod.fst := by
  have he' := sgUpdateDeBv_len u v d e hd he
  have hez' := sgUpdateDeBv_len 0#32 0#32 c1ZeroWords c1ZeroWords rfl rfl
  have hPop := c1PopX17Tr_ct dNext hdn
  have hPush := c1SgPushTr_ct _ he'
  have hPushZ := c1SgPushTr_ct _ hez'
  have hHdC : ∀ u' v' : BitVec 32,
      commTrace [(0x072a#32, .fifoPop 1 u'), (0x072c#32, .fifoPop 1 v'),
        (0x072e#32, .pure), (0x0730#32, .pure), (0x0732#32, .pure), (0x0734#32, .pure)] =
      [.fifoPop 1, .fifoPop 1] := fun _ _ => rfl
  have hHdP : ∀ u' v' : BitVec 32,
      ([(0x072a#32, .fifoPop 1 u'), (0x072c#32, .fifoPop 1 v'),
        (0x072e#32, .pure), (0x0730#32, .pure), (0x0732#32, .pure),
        (0x0734#32, .pure)] : List (BitVec 32 × BioIoOp)).map Prod.fst =
      [0x072a#32, 0x072c#32, 0x072e#32, 0x0730#32, 0x0732#32, 0x0734#32] := fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · simp only [c1SgIterTr, commTrace_append, hHdC, hPop.1, hPush.1, hPushZ.1]
  · simp only [c1SgIterTr, List.map_append, hHdP, hPop.2, hPush.2, hPushZ.2]

private theorem c1SgLoopTr_ct (sgs : List C1SgRoundIn) (d e : List (BitVec 32))
    (hd : d.length = 8) (he : e.length = 8) (hsgs : ∀ sg ∈ sgs, sg.Valid) :
    let zSg : C1SgRoundIn := ⟨0#32, 0#32, c1ZeroWords⟩
    commTrace (c1SgLoopTr sgs d e) =
      commTrace (c1SgLoopTr (List.replicate sgs.length zSg) c1ZeroWords c1ZeroWords) ∧
    (c1SgLoopTr sgs d e).map Prod.fst =
      (c1SgLoopTr (List.replicate sgs.length zSg) c1ZeroWords c1ZeroWords).map Prod.fst := by
  let zSg : C1SgRoundIn := ⟨0#32, 0#32, c1ZeroWords⟩
  have hRef : ∀ (n : Nat) (d1 e1 : List (BitVec 32)), d1.length = 8 → e1.length = 8 →
      commTrace (c1SgLoopTr (List.replicate n zSg) d1 e1) =
        commTrace (c1SgLoopTr (List.replicate n zSg) c1ZeroWords c1ZeroWords) ∧
      (c1SgLoopTr (List.replicate n zSg) d1 e1).map Prod.fst =
        (c1SgLoopTr (List.replicate n zSg) c1ZeroWords c1ZeroWords).map Prod.fst := by
    intro n
    induction n with
    | zero => intro _ _ _ _; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro d1 e1 hd1 he1
      have h1 := c1SgIterTr_ct 0#32 0#32 d1 e1 c1ZeroWords hd1 he1 rfl
      have hr1 := ih c1ZeroWords _ rfl (sgUpdateDeBv_len 0#32 0#32 d1 e1 hd1 he1)
      have hrz := ih c1ZeroWords _ rfl (sgUpdateDeBv_len 0#32 0#32 c1ZeroWords c1ZeroWords rfl rfl)
      simp only [List.replicate_succ, c1SgLoopTr, commTrace_append, List.map_append]
      dsimp only [zSg] at hr1 hrz ⊢
      rw [h1.1, h1.2, hr1.1, hrz.1, hr1.2, hrz.2]
      exact ⟨rfl, rfl⟩
  induction sgs generalizing d e with
  | nil => exact ⟨rfl, rfl⟩
  | cons sg rest ih =>
    have hsg := hsgs sg List.mem_cons_self
    have h1 := c1SgIterTr_ct sg.u sg.v d e sg.dNext hd he hsg
    have hrec := ih sg.dNext _ hsg (sgUpdateDeBv_len sg.u sg.v d e hd he)
      (fun s hs => hsgs s (List.mem_cons_of_mem _ hs))
    have hrz := hRef rest.length c1ZeroWords _ rfl
      (sgUpdateDeBv_len 0#32 0#32 c1ZeroWords c1ZeroWords rfl rfl)
    simp only [List.length_cons, List.replicate_succ, c1SgLoopTr, commTrace_append, List.map_append]
    dsimp only [zSg] at hrz ⊢
    rw [h1.1, h1.2, hrec.1, hrec.2, hrz.1, hrz.2]
    exact ⟨rfl, rfl⟩

/-- Canonical zero reference `C1RunInputs` for CT equality theorems. -/
def c1RefInputs : C1RunInputs :=
  let zM : C1MaddIn := ⟨⟨0, by decide⟩, false, c1ZeroWords, c1ZeroWords, c1ZeroWords⟩
  let zRd : C1CombRoundIn := ⟨c1ZeroWords, c1ZeroWords, zM, zM⟩
  let zSg : C1SgRoundIn := ⟨0#32, 0#32, c1ZeroWords⟩
  { idx21 := ⟨0, by decide⟩
    ymx21 := c1ZeroWords
    maddLo21 := zM
    combRounds := List.replicate 21 zRd
    e0 := c1ZeroWords
    sgRounds := List.replicate 19 zSg
    zInv := c1ZeroWords }

theorem c1RefInputs_valid : c1RefInputs.Valid := by
  refine ⟨rfl, ⟨rfl, rfl, rfl⟩, by simp [c1RefInputs], ?_, rfl, by simp [c1RefInputs], ?_, rfl⟩
  · intro rd hrd
    simp only [c1RefInputs, List.mem_replicate] at hrd
    rw [hrd.2]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · intro sg hsg
    simp only [c1RefInputs, List.mem_replicate] at hsg
    rw [hsg.2]
    rfl

private theorem c1InitY_len (inp : C1RunInputs) (hv : inp.Valid) :
    (c1InitY inp).length = 8 := by
  have hYpx := coreTblWords_len 1 ⟨1, by decide⟩ inp.idx21 rfl
  have hH21 := pfAdd8_len _ inp.ymx21 hYpx hv.1
  exact reduce512_8_win4Mul16_len c1TwoWords _ rfl hH21

private theorem c1AfterJ21Y_len (inp : C1RunInputs) (hv : inp.Valid) :
    (c1AfterJ21Y inp).length = 8 :=
  c1MaddY_len ⟨0, by decide⟩ inp.maddLo21 _ hv.2.1 (c1InitY_len inp hv)

private theorem c1PreLoopTr_ct (inp : C1RunInputs) (hv : inp.Valid) :
    commTrace (c1PreLoopTr inp) = commTrace (c1PreLoopTr c1RefInputs) ∧
    c1OutsideAddSubCtPcs (c1PreLoopTr inp) = c1OutsideAddSubCtPcs (c1PreLoopTr c1RefInputs) ∧
    (∀ retPc, c1PcsPicoCyc ((c1PreLoopTr inp).map Prod.fst) retPc =
      c1PcsPicoCyc ((c1PreLoopTr c1RefInputs).map Prod.fst) retPc) := by
  have hYpx := coreTblWords_len 1 ⟨1, by decide⟩ inp.idx21 rfl
  have hYpxR := coreTblWords_len 1 ⟨1, by decide⟩ c1RefInputs.idx21 rfl
  have hH21 : (c1InitH21 inp).length = 8 := pfAdd8_len _ inp.ymx21 hYpx hv.1
  have hH21R : (c1InitH21 c1RefInputs).length = 8 :=
    pfAdd8_len _ c1RefInputs.ymx21 hYpxR c1RefInputs_valid.1
  have hYi := c1InitY_len inp hv
  have hYiR := c1InitY_len c1RefInputs c1RefInputs_valid
  have hAddC := feAddFifoTr_comm _ inp.ymx21 hYpx hv.1
  have hAddCR := feAddFifoTr_comm _ c1RefInputs.ymx21 hYpxR c1RefInputs_valid.1
  have hAddP := feAddFifoTr_pcs 0 1 _ inp.ymx21 hYpx hv.1
  have hAddPR := feAddFifoTr_pcs 0 1 _ c1RefInputs.ymx21 hYpxR c1RefInputs_valid.1
  have hPush := c1PushX19Tr_ct (c1InitH21 inp) hH21
  have hPushR := c1PushX19Tr_ct (c1InitH21 c1RefInputs) hH21R
  have hM1 := c1MaddTr_ct ⟨0, by decide⟩ inp.maddLo21.idx inp.maddLo21.neg (c1InitY inp)
    inp.maddLo21.X inp.maddLo21.M0 inp.maddLo21.gEff hYi hv.2.1.1 hv.2.1.2.1 hv.2.1.2.2
  have hMR := c1MaddTr_ct ⟨0, by decide⟩ c1RefInputs.maddLo21.idx c1RefInputs.maddLo21.neg
    (c1InitY c1RefInputs) c1RefInputs.maddLo21.X c1RefInputs.maddLo21.M0
    c1RefInputs.maddLo21.gEff hYiR c1RefInputs_valid.2.1.1 c1RefInputs_valid.2.1.2.1
    c1RefInputs_valid.2.1.2.2
  have hCmdC : ∀ idx : Fin 32,
      commTrace [(0x06a6#32, .fifoPop 1 (combCmdWord ⟨1, by decide⟩ idx false)),
        (0x06a8#32, .pure), (0x06ac#32, .pure), (0x06b0#32, .pure), (0x06b2#32, .pure)] =
      [.fifoPop 1] := fun _ => rfl
  have hCmdP : ∀ idx : Fin 32,
      ([(0x06a6#32, .fifoPop 1 (combCmdWord ⟨1, by decide⟩ idx false)),
        (0x06a8#32, .pure), (0x06ac#32, .pure), (0x06b0#32, .pure),
        (0x06b2#32, .pure)] : List (BitVec 32 × BioIoOp)).map Prod.fst =
      [0x06a6#32, 0x06a8#32, 0x06ac#32, 0x06b0#32, 0x06b2#32] := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [c1PreLoopTr, c1MaddInTr, commTrace_append, hCmdC, hAddC, hAddCR,
      hPush.1, hPushR.1, hM1.1, hMR.1]
  · have hAddO : c1OutsideAddSubCtPcs (feAddFifoTr 0 1
          (coreTblWords 1 ⟨1, by decide⟩ inp.idx21) inp.ymx21) =
        c1OutsideAddSubCtPcs (feAddFifoTr 0 1
          (coreTblWords 1 ⟨1, by decide⟩ c1RefInputs.idx21) c1RefInputs.ymx21) := by
      unfold c1OutsideAddSubCtPcs
      rw [hAddP, hAddPR]
    have hPushO : c1OutsideAddSubCtPcs (c1PushX19Tr (c1InitH21 inp)) =
        c1OutsideAddSubCtPcs (c1PushX19Tr (c1InitH21 c1RefInputs)) := by
      unfold c1OutsideAddSubCtPcs
      rw [hPush.2, hPushR.2]
    have hCmdO : c1OutsideAddSubCtPcs
          [(0x06a6#32, .fifoPop 1 (combCmdWord ⟨1, by decide⟩ inp.idx21 false)),
           (0x06a8#32, .pure), (0x06ac#32, .pure), (0x06b0#32, .pure), (0x06b2#32, .pure)] =
        c1OutsideAddSubCtPcs
          [(0x06a6#32, .fifoPop 1 (combCmdWord ⟨1, by decide⟩ c1RefInputs.idx21 false)),
           (0x06a8#32, .pure), (0x06ac#32, .pure), (0x06b0#32, .pure), (0x06b2#32, .pure)] :=
      rfl
    simp only [c1PreLoopTr, c1MaddInTr, c1OutsideAddSubCtPcs_append, hCmdO, hAddO, hPushO,
      hM1.2.1, hMR.2.1]
  · intro retPc
    have hSplit : ∀ (i : C1RunInputs) (hvi : i.Valid),
        c1PcsPicoCyc ((c1PreLoopTr i).map Prod.fst) retPc =
          c1PcsPicoCyc
            ((purePcs [0x0000#32, 0x0004#32, 0x069e#32, 0x06a0#32, 0x06a4#32] ++
              c1WaitEvTr 128#32 ++
              [(0x06a6#32, BioIoOp.fifoPop 1 (combCmdWord ⟨1, by decide⟩ ⟨0, by decide⟩ false)),
               (0x06a8#32, .pure), (0x06ac#32, .pure), (0x06b0#32, .pure), (0x06b2#32, .pure)] ++
              feAddFifoTr 0 1 c1ZeroWords c1ZeroWords ++
              [(0x06b4#32, BioIoOp.pure)] ++ c1PushX19Tr c1ZeroWords ++
              purePcs [0x06b6#32, 0x06b8#32] ++ c1Zero8Tr ++
              purePcs [0x06ba#32, 0x06bc#32, 0x06be#32, 0x06c0#32, 0x06c2#32, 0x06c4#32] ++
              feMulTr 1 ++ [(0x06c6#32, BioIoOp.pure)]).map Prod.fst) 0x0646#32 +
          c1PcsPicoCyc ((c1MaddInTr ⟨0, by decide⟩ i.maddLo21 (c1InitY i)).map Prod.fst) 0x06c8#32 +
          c1PcsPicoCyc [0x06c8#32, 0x06ca#32] retPc := by
      intro i hvi
      have hY := coreTblWords_len 1 ⟨1, by decide⟩ i.idx21 rfl
      have hH : (c1InitH21 i).length = 8 := pfAdd8_len _ i.ymx21 hY hvi.1
      have hMHhd : ∃ tl, (c1MaddInTr ⟨0, by decide⟩ i.maddLo21 (c1InitY i)).map Prod.fst =
          0x0646#32 :: tl := ⟨_, rfl⟩
      rcases hMHhd with ⟨tl, htl⟩
      simp only [c1PreLoopTr, List.map_append, List.map_cons, List.map_nil, purePcs]
      rw [c1PcsPicoCyc_append_cons, htl, c1PcsPicoCyc_append_cons, ← htl]
      simp only [feAddFifoTr_pcs 0 1 _ i.ymx21 hY hvi.1,
        (c1PushX19Tr_ct (c1InitH21 i) hH).2, c1ZeroWords]
    rw [hSplit inp hv, hSplit c1RefInputs c1RefInputs_valid]
    dsimp only [c1MaddInTr]
    rw [hM1.2.2 0x06c8#32, hMR.2.2 0x06c8#32]

private theorem c1PostLoopTr_ct (inp : C1RunInputs) (hv : inp.Valid) :
    commTrace (c1PostLoopTr inp) = commTrace (c1PostLoopTr c1RefInputs) ∧
    (c1PostLoopTr inp).map Prod.fst = (c1PostLoopTr c1RefInputs).map Prod.fst := by
  have hYf : (c1FinalY inp).length = 8 :=
    c1CombLoopEval_len inp.combRounds _ (c1AfterJ21Y_len inp hv) hv.2.2.2.1
  have hYfR : (c1FinalY c1RefInputs).length = 8 :=
    c1CombLoopEval_len c1RefInputs.combRounds _ (c1AfterJ21Y_len c1RefInputs c1RefInputs_valid)
      c1RefInputs_valid.2.2.2.1
  have hAff := reduce512_8_win4Mul16_len _ inp.zInv hYf hv.2.2.2.2.2.2.2
  have hAffR := reduce512_8_win4Mul16_len _ c1RefInputs.zInv hYfR
    c1RefInputs_valid.2.2.2.2.2.2.2
  have hE0 := c1E0FwdTr_ct inp.e0 hv.2.2.2.2.1
  have hE0R := c1E0FwdTr_ct c1RefInputs.e0 c1RefInputs_valid.2.2.2.2.1
  have hSg := c1SgLoopTr_ct inp.sgRounds c1ZeroWords inp.e0 rfl hv.2.2.2.2.1 hv.2.2.2.2.2.2.1
  have hSgR := c1SgLoopTr_ct c1RefInputs.sgRounds c1ZeroWords c1RefInputs.e0 rfl
    c1RefInputs_valid.2.2.2.2.1 c1RefInputs_valid.2.2.2.2.2.2.1
  rw [hv.2.2.2.2.2.1] at hSg
  rw [c1RefInputs_valid.2.2.2.2.2.1] at hSgR
  have hZ := c1PopX17Tr_ct inp.zInv hv.2.2.2.2.2.2.2
  have hZR := c1PopX17Tr_ct c1RefInputs.zInv c1RefInputs_valid.2.2.2.2.2.2.2
  have hP := c1PushX19Tr_ct (c1FinalAffY inp) hAff
  have hPR := c1PushX19Tr_ct (c1FinalAffY c1RefInputs) hAffR
  refine ⟨?_, ?_⟩
  · simp only [c1PostLoopTr, commTrace_append, hE0.1, hE0R.1, hSg.1, hSgR.1, hZ.1, hZR.1,
      hP.1, hPR.1]
  · simp only [c1PostLoopTr, List.map_append, hE0.2, hE0R.2, hSg.2, hSgR.2, hZ.2, hZR.2,
      hP.2, hPR.2]

/-- **Headline Communication-Trace CT (`c1FullTr_commEvents_ct`):**
Core 1's complete FIFO/event communication sequence is 100% identical across all valid
secret scalars and peer inputs. -/
theorem c1FullTr_commEvents_ct (inp₁ inp₂ : C1RunInputs) (h₁ : inp₁.Valid) (h₂ : inp₂.Valid) :
    commTrace (c1FullTr inp₁) = commTrace (c1FullTr inp₂) := by
  have hToRef : ∀ inp, inp.Valid → commTrace (c1FullTr inp) = commTrace (c1FullTr c1RefInputs) := by
    intro inp hv
    have hPre := (c1PreLoopTr_ct inp hv).1
    have hPost := (c1PostLoopTr_ct inp hv).1
    have hLoop := (c1CombLoopTr_ct inp.combRounds (c1AfterJ21Y inp) (c1AfterJ21Y_len inp hv)
      hv.2.2.2.1).1
    have hLoopR := (c1CombLoopTr_ct c1RefInputs.combRounds (c1AfterJ21Y c1RefInputs)
      (c1AfterJ21Y_len c1RefInputs c1RefInputs_valid) c1RefInputs_valid.2.2.2.1).1
    rw [hv.2.2.1] at hLoop
    rw [c1RefInputs_valid.2.2.1] at hLoopR
    simp only [c1FullTr, commTrace_append, hPre, hPost, hLoop, hLoopR]
  exact (hToRef inp₁ h₁).trans (hToRef inp₂ h₂).symm

/-- **Headline Outside-`c1_addsub_ct` PC Uniformity (`c1FullTr_outsideAddSubCt_pcs_ct`):**
Every PC executed by Core 1 outside `c1_addsub_ct` is 100% secret-independent across all
valid inputs. -/
theorem c1FullTr_outsideAddSubCt_pcs_ct (inp₁ inp₂ : C1RunInputs)
    (h₁ : inp₁.Valid) (h₂ : inp₂.Valid) :
    c1OutsideAddSubCtPcs (c1FullTr inp₁) = c1OutsideAddSubCtPcs (c1FullTr inp₂) := by
  have hToRef : ∀ inp, inp.Valid →
      c1OutsideAddSubCtPcs (c1FullTr inp) = c1OutsideAddSubCtPcs (c1FullTr c1RefInputs) := by
    intro inp hv
    have hPre := (c1PreLoopTr_ct inp hv).2.1
    have hPost : c1OutsideAddSubCtPcs (c1PostLoopTr inp) =
        c1OutsideAddSubCtPcs (c1PostLoopTr c1RefInputs) := by
      unfold c1OutsideAddSubCtPcs
      rw [(c1PostLoopTr_ct inp hv).2]
    have hLoop := (c1CombLoopTr_ct inp.combRounds (c1AfterJ21Y inp) (c1AfterJ21Y_len inp hv)
      hv.2.2.2.1).2.1
    have hLoopR := (c1CombLoopTr_ct c1RefInputs.combRounds (c1AfterJ21Y c1RefInputs)
      (c1AfterJ21Y_len c1RefInputs c1RefInputs_valid) c1RefInputs_valid.2.2.2.1).2.1
    rw [hv.2.2.1] at hLoop
    rw [c1RefInputs_valid.2.2.1] at hLoopR
    simp only [c1FullTr, c1OutsideAddSubCtPcs_append, hPre, hPost, hLoop, hLoopR]
  exact (hToRef inp₁ h₁).trans (hToRef inp₂ h₂).symm

/-- **Headline Full-Program PicoRV32 RTL-Cycle CT (`c1FullTr_picoRv32Cycles_ct`):**
Core 1's exact total PicoRV32 RTL cycle count from `pc = 0x0000` to `.Lc1_done` (`pc = 0x0760`)
is 100% identical across all valid secret scalars and peer inputs. -/
theorem c1FullTr_picoRv32Cycles_ct (inp₁ inp₂ : C1RunInputs)
    (h₁ : inp₁.Valid) (h₂ : inp₂.Valid) :
    c1PcsPicoCyc ((c1FullTr inp₁).map Prod.fst) 0x0760#32 =
      c1PcsPicoCyc ((c1FullTr inp₂).map Prod.fst) 0x0760#32 := by
  have hToRef : ∀ inp, inp.Valid →
      c1PcsPicoCyc ((c1FullTr inp).map Prod.fst) 0x0760#32 =
        c1PcsPicoCyc ((c1FullTr c1RefInputs).map Prod.fst) 0x0760#32 := by
    intro inp hv
    have hPre := (c1PreLoopTr_ct inp hv).2.2
    have hPostPcs := (c1PostLoopTr_ct inp hv).2
    have hLoop := c1CombLoopTr_ct inp.combRounds (c1AfterJ21Y inp) (c1AfterJ21Y_len inp hv)
      hv.2.2.2.1
    have hLoopR := c1CombLoopTr_ct c1RefInputs.combRounds (c1AfterJ21Y c1RefInputs)
      (c1AfterJ21Y_len c1RefInputs c1RefInputs_valid) c1RefInputs_valid.2.2.2.1
    have hne : inp.combRounds ≠ [] := by intro h0; have := hv.2.2.1; simp [h0] at this
    have hneR : c1RefInputs.combRounds ≠ [] := by
      intro h0; have := c1RefInputs_valid.2.2.1; simp [h0] at this
    rcases hLoop.2.2.2 hne with ⟨tl1, htl1⟩
    rcases hLoopR.2.2.2 hneR with ⟨tl2, htl2⟩
    have hPostHd : ∀ i, ∃ tl, (c1PostLoopTr i).map Prod.fst = 0x0710#32 :: tl :=
      fun _ => ⟨_, rfl⟩
    rcases hPostHd inp with ⟨pt1, hpt1⟩
    rcases hPostHd c1RefInputs with ⟨pt2, hpt2⟩
    simp only [c1FullTr, List.map_append]
    rw [hpt1, c1PcsPicoCyc_append_cons, ← hpt1, htl1, c1PcsPicoCyc_append_cons, ← htl1]
    rw [hpt2, c1PcsPicoCyc_append_cons, ← hpt2, htl2, c1PcsPicoCyc_append_cons, ← htl2]
    rw [hPre 0x06cc#32, hPostPcs]
    have hL1 := hLoop.2.2.1 0x0710#32
    have hL2 := hLoopR.2.2.1 0x0710#32
    rw [hv.2.2.1] at hL1
    rw [c1RefInputs_valid.2.2.1] at hL2
    rw [hL1, hL2]
  exact (hToRef inp₁ h₁).trans (hToRef inp₂ h₂).symm

/-- Data memory access direction and byte address in Core 1's private 4 KiB local SRAM. -/
inductive C1DataMemAccess where
  | load (addr : BitVec 32)
  | store (addr : BitVec 32)
  deriving DecidableEq, Repr

/-- Exact 16-access data-memory address sequence of both `fe_add_fifo` and `fe_sub_ba_fifo`:
limb-7 first, then limbs `0..6` sequentially (8 loads from `inPtr`, 8 stores to `outPtr`). -/
def c1AddSubDataAddrs (outPtr inPtr : BitVec 32) : List C1DataMemAccess :=
  [.load (inPtr + 28#32)] ++
  ((List.range 7).map fun k =>
    [.load (inPtr + BitVec.ofNat 32 (4 * k)), .store (outPtr + BitVec.ofNat 32 (4 * k))]).flatten ++
  [.store (outPtr + 28#32)]

/-- Exact data memory address trace of `c1_addsub_ct` (identical on both `neg` branches). -/
def c1AddSubCtDataAddrs (_neg : Bool) (outPtr inPtr : BitVec 32) : List C1DataMemAccess :=
  c1AddSubDataAddrs outPtr inPtr

/-- Exact stack data-memory accesses of `c1_madd` (`sp = 0x0fb0`), depending only on public `h`. -/
def c1MaddStackDataAddrs (h : Fin 2) : List C1DataMemAccess :=
  [.store 0x0ff8#32, .store 0x0ff4#32] ++
  c1AddSubDataAddrs 0x0fd0#32 0x0fb0#32 ++
  [.load 0x0ff4#32, .load 0x0ff4#32] ++
  c1AddSubDataAddrs 0x0fd0#32 0x0fd0#32 ++
  [.load 0x0ff4#32] ++
  (if h.val = 1 then (List.range 8).map fun k => .load (0x0fd0#32 + BitVec.ofNat 32 (4 * k))
   else []) ++
  [.load 0x0ff8#32]

theorem c1_addsub_ct_dataAddrs_ct (outPtr inPtr : BitVec 32) :
    c1AddSubCtDataAddrs false outPtr inPtr = c1AddSubCtDataAddrs true outPtr inPtr := rfl

/-- Every `tbl_ypx[h, idx]` word read lies strictly inside Core 1's private constant-latency
4 KiB local SRAM `[0x0764, 0x0f64) ⊂ [0, 0x1000)` and is 4-byte aligned. -/
theorem c1TblAddr_in_local_sram (h : Fin 2) (idx : Fin 32) (k : Fin 8) :
    0x0764 ≤ (c1TblAddr h idx + BitVec.ofNat 32 (4 * k.val)).toNat ∧
    (c1TblAddr h idx + BitVec.ofNat 32 (4 * k.val)).toNat < 0x0f64 ∧
    (c1TblAddr h idx + BitVec.ofNat 32 (4 * k.val)).toNat % 4 = 0 := by
  have h1 : (c1TblAddr h idx).toNat = 1892 + 32 * (32 * h.val + idx.val) := by
    simp only [c1TblAddr, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
  omega

/-- Every `BioIoOp` in `c1FullTr inp` is a pure Core 1 BIO-ISA op with zero host/clock/any ops. -/
def c1IsPureCore1Op : BioIoOp → Bool
  | .pure | .fifoPush _ _ | .fifoPop _ _ | .evSet _ | .evClr _ | .evWait _ | .halt => true
  | .readClk | .fifoPushAny _ => false

private def c1TrAllPure (tr : List (BitVec 32 × BioIoOp)) : Bool :=
  tr.all fun e => c1IsPureCore1Op e.2

private theorem c1TrAllPure_append (t1 t2 : List (BitVec 32 × BioIoOp)) :
    c1TrAllPure (t1 ++ t2) = (c1TrAllPure t1 && c1TrAllPure t2) :=
  List.all_append

private theorem c1TrAllPure_purePcs (pcs : List (BitVec 32)) :
    c1TrAllPure (purePcs pcs) = true := by
  induction pcs with
  | nil => rfl
  | cons _ _ ih => simp [c1TrAllPure, purePcs, c1IsPureCore1Op]

private theorem c1TrAllPure_map_pure {α : Type} (f : α → BitVec 32) (xs : List α) :
    c1TrAllPure (xs.map fun x => (f x, BioIoOp.pure)) = true := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [c1TrAllPure, c1IsPureCore1Op]

private theorem c1TrAllPure_flatten_map {α : Type} (f : α → List (BitVec 32 × BioIoOp))
    (xs : List α) (hf : ∀ x, c1TrAllPure (f x) = true) :
    c1TrAllPure ((xs.map f).flatten) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, c1TrAllPure_append, hf x, ih, Bool.and_self]

theorem c1FullTr_no_readClk_or_any (inp : C1RunInputs) :
    ∀ e ∈ c1FullTr inp, c1IsPureCore1Op e.2 = true := by
  suffices h : c1TrAllPure (c1FullTr inp) = true from List.all_eq_true.mp h
  have hPop : ∀ ws, c1TrAllPure (c1PopX17Tr ws) = true := fun ws => by
    simp only [c1PopX17Tr, c1TrAllPure_append]
    rw [c1TrAllPure_flatten_map _ ws (fun _ => rfl)]
    rfl
  have hPush19 : ∀ ws, c1TrAllPure (c1PushX19Tr ws) = true := fun ws => by
    unfold c1PushX19Tr
    split <;> rfl
  have hPushS1 : ∀ a b c d e f g, c1TrAllPure (c1PushX19S1Tr a b c d e f g) = true :=
    fun _ _ _ _ _ _ _ => rfl
  have hPushH : ∀ ws, c1TrAllPure (c1MaddPushHTr ws) = true := fun ws => by
    unfold c1MaddPushHTr
    split <;> rfl
  have hP1 : ∀ b, c1TrAllPure (p1Loop7Tr b) = true := fun b => by
    dsimp only [p1Loop7Tr, p1Step3Tr, p1Step4Tr]
    simp only [c1TrAllPure_append, c1TrAllPure_map_pure, Bool.and_true, Bool.true_and]
    rfl
  have hP2 : ∀ b, c1TrAllPure (p2Loop8Tr b) = true := fun b => by
    dsimp only [p2Loop8Tr, p2Step3Tr, p2Step4Tr]
    simp only [c1TrAllPure_append, c1TrAllPure_map_pure, Bool.and_true, Bool.true_and]
    rfl
  have hRed : c1TrAllPure (red512Tr 1) = true := by
    have hne2 : ((1 : CoreId) = 2) = False := by decide
    dsimp only [red512Tr]
    simp only [hne2, ↓reduceIte, c1TrAllPure_purePcs]
  have hMul : c1TrAllPure (feMulTr 1) = true := by
    have hne2 : ((1 : CoreId) = 2) = False := by decide
    dsimp only [feMulTr]
    simp only [hne2, ↓reduceIte, c1TrAllPure_append, c1TrAllPure_purePcs, hP1, hP2, hRed,
      Bool.and_true]
  have hMulAF : ∀ ws, c1TrAllPure (feMulAFifoTr 1 ws) = true := fun ws => by
    unfold feMulAFifoTr
    split
    · simp only [c1TrAllPure_append, c1TrAllPure_purePcs, hP1, hP2, hRed, Bool.and_true,
        Bool.true_and]
      rfl
    · rfl
  have hAdd : ∀ a b, c1TrAllPure (feAddFifoTr 0 1 a b) = true := fun a b => by
    unfold feAddFifoTr
    split <;> rfl
  have hSub : ∀ a b, c1TrAllPure (feSubBaFifoTr 0 1 a b) = true := fun a b => by
    unfold feSubBaFifoTr
    split <;> rfl
  have hAS : ∀ neg a b, c1TrAllPure (c1AddSubCtTr neg a b) = true := fun neg a b => by
    cases neg
    · simp only [c1AddSubCtTr, Bool.false_eq_true, ↓reduceIte, c1TrAllPure_append, hAdd]
      rfl
    · simp only [c1AddSubCtTr, ↓reduceIte, c1TrAllPure_append, hSub]
      rfl
  have hW : ∀ m, c1TrAllPure (c1WaitEvTr m) = true := fun _ => rfl
  have hOpt : ∀ (h : Fin 2) ws, c1TrAllPure (if h.val = 1 then c1MaddPushHTr ws else []) = true :=
    by
    intro h ws
    split
    · exact hPushH ws
    · rfl
  have hMadd : ∀ h m Y, c1TrAllPure (c1MaddInTr h m Y) = true := fun h m Y => by
    dsimp only [c1MaddInTr, c1MaddTr]
    simp only [c1TrAllPure_append, c1TrAllPure_purePcs, hW, hAS, hMul, hOpt, hMulAF,
      Bool.and_true, Bool.true_and]
    rfl
  have hSqr : c1TrAllPure (feSqrTr 1) = true := by
    simp only [feSqrTr, c1TrAllPure_append, hMul]
    rfl
  have hDbl : ∀ Y A G, c1TrAllPure (c1PtDblTr Y A G) = true := fun Y A G => by
    unfold c1PtDblTr
    dsimp only
    split
    · simp only [c1TrAllPure_append, c1TrAllPure_purePcs, hPushS1, hSqr, hAdd, hPop, hMul,
        Bool.and_true]
      rfl
    · rfl
  have hComb : ∀ rs Y, c1TrAllPure (c1CombLoopTr rs Y) = true := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons rd rest ih =>
      intro Y
      simp only [c1CombLoopTr, c1CombRoundTr, c1TrAllPure_append, c1TrAllPure_purePcs,
        hDbl, hMadd, ih, Bool.and_true, Bool.true_and]
      rfl
  have hSgI : ∀ u v d e dn, c1TrAllPure (c1SgIterTr u v d e dn) = true := fun u v d e dn => by
    simp only [c1SgIterTr, sgDeTr, c1TrAllPure_append, c1TrAllPure_purePcs, hPop,
      Bool.and_true]
    rw [c1TrAllPure_flatten_map _ _ (fun _ => rfl)]
    rfl
  have hSg : ∀ sgs d e, c1TrAllPure (c1SgLoopTr sgs d e) = true := by
    intro sgs
    induction sgs with
    | nil => intro _ _; rfl
    | cons sg rest ih =>
      intro d e
      simp only [c1SgLoopTr, c1TrAllPure_append, hSgI, ih, Bool.and_true]
  have hE0 : ∀ ws, c1TrAllPure (c1E0FwdTr ws) = true := fun ws =>
    c1TrAllPure_flatten_map _ ws (fun _ => rfl)
  simp only [c1FullTr, c1PreLoopTr, c1PostLoopTr, c1Zero8Tr, c1TrAllPure_append,
    c1TrAllPure_purePcs, hW, hAdd, hPush19, hMul, hMadd, hComb, hE0, hSg, hPop,
    Bool.and_true, Bool.true_and]
  rfl

end

/-! ## 5. Private Decode Certificates & Full-Program `CoreIoExec 1` Proof -/

private noncomputable def c1SpSub80Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x069e, .imm .addi .x2 .x2 (-80), 2)]

private noncomputable def c1Li128Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x06a0, .imm .addi .x10 .x0 128, 4)]

private noncomputable def c1J21AddPrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x06a6, .fifoPop .x14 1, 2), (0x06a8, .imm .andi .x13 .x14 2047, 4),
   (0x06ac, .imm .addi .x11 .x13 1892, 4), (0x06b0, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c1MvA0SpOps : List (Nat × MiniOp4 × Nat) :=
  [(0x06b6, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c1J21MulPrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x06ba, .imm .addi .x13 .x0 2, 2), (0x06bc, .sw .x13 .x2 0, 2),
   (0x06be, .bin .add .x10 .x0 .x2, 2), (0x06c0, .bin .add .x11 .x0 .x2, 2),
   (0x06c2, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c1LoopInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x06c8, .imm .addi .x10 .x0 21, 2), (0x06ca, .sw .x10 .x2 64, 2)]

private noncomputable def c1LoopDec1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0708, .lw .x10 .x2 64, 2), (0x070a, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def c1LoopDec2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x070c, .sw .x10 .x2 64, 2)]

private noncomputable def c1SpSub32Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0710, .imm .addi .x2 .x2 (-32), 2)]

private noncomputable def c1SgZeroPrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0712, .imm .addi .x10 .x2 64, 2)]

private noncomputable def c1E0InitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0716, .bin .add .x10 .x0 .x2, 2), (0x0718, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1E0BodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x071a, .fifoPop .x14 1, 2), (0x071c, .sw .x14 .x10 0, 2),
   (0x071e, .fifoPush 0 .x14, 2), (0x0720, .imm .addi .x10 .x10 4, 2),
   (0x0722, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1SgIterInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0726, .imm .addi .x13 .x0 19, 2), (0x0728, .sw .x13 .x2 96, 2)]

private noncomputable def c1Phase5PrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0750, .imm .addi .x2 .x2 32, 2), (0x0752, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c1Phase5MulOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0756, .bin .add .x10 .x0 .x2, 2), (0x0758, .bin .add .x11 .x0 .x2, 2),
   (0x075a, .imm .addi .x12 .x2 32, 2)]

private theorem c1Pre_dec :
    decodeSLBlock4 1 0x0000 1 = some [(0x0000, .imm .lui .x2 .x0 1, 4)] ∧
    checkJal4At 1 0x0004 .x0 1690 2 = true ∧
    decodeSLBlock4 1 0x069e 1 = some c1SpSub80Ops ∧
    decodeSLBlock4 1 0x06a0 1 = some c1Li128Ops ∧
    checkJal4At 1 0x06a4 .x1 (-114) 2 = true ∧
    decodeSLBlock4 1 0x06a6 4 = some c1J21AddPrepOps ∧
    checkJal4At 1 0x06b2 .x1 (-1578) 2 = true ∧
    checkJal4At 1 0x06b4 .x1 (-162) 2 = true ∧
    decodeSLBlock4 1 0x06b6 1 = some c1MvA0SpOps ∧
    checkJal4At 1 0x06b8 .x1 (-148) 2 = true ∧
    decodeSLBlock4 1 0x06ba 5 = some c1J21MulPrepOps ∧
    checkJal4At 1 0x06c4 .x1 (-1480) 2 = true ∧
    checkJal4At 1 0x06c6 .x1 (-128) 2 = true ∧
    decodeSLBlock4 1 0x06c8 2 = some c1LoopInitOps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1LoopPost_dec :
    checkJal4At 1 0x0704 .x1 (-190) 2 = true ∧
    checkJal4At 1 0x0706 .x1 (-192) 2 = true ∧
    decodeSLBlock4 1 0x0708 2 = some c1LoopDec1Ops ∧
    decodeSLBlock4 1 0x070c 1 = some c1LoopDec2Ops ∧
    checkBranch4At 1 0x070e 1 .x10 .x0 (-66) 2 = true ∧
    decodeSLBlock4 1 0x0710 1 = some c1SpSub32Ops ∧
    decodeSLBlock4 1 0x0712 1 = some c1SgZeroPrepOps ∧
    checkJal4At 1 0x0714 .x1 (-240) 2 = true ∧
    decodeSLBlock4 1 0x0716 2 = some c1E0InitOps ∧
    decodeSLBlock4 1 0x071a 5 = some c1E0BodyOps ∧
    checkBranch4At 1 0x0724 1 .x11 .x0 (-10) 2 = true ∧
    decodeSLBlock4 1 0x0726 2 = some c1SgIterInitOps ∧
    decodeSLBlock4 1 0x0750 2 = some c1Phase5PrepOps ∧
    checkJal4At 1 0x0754 .x1 (-1870) 2 = true ∧
    decodeSLBlock4 1 0x0756 3 = some c1Phase5MulOps ∧
    checkJal4At 1 0x075c .x1 (-1632) 2 = true ∧
    checkJal4At 1 0x075e .x1 (-332) 2 = true ∧
    checkJal4At 1 0x0760 .x0 0 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem writeWord_agreeOutside_single1 (im : Imem) (p : BitVec 32) (v : BitVec 32)
    (hp : p.toNat < 0x1000) (hal : p.toNat % 4 = 0) {lo hi : Nat}
    (hlo : lo ≤ p.toNat / 4) (hhi : p.toNat / 4 < hi) :
    imemAgreeOutside im (im.writeWord (p.extractLsb' 2 10) v) lo hi := by
  intro idx hidx
  have hpi : (p.extractLsb' 2 10).toNat = p.toNat / 4 := by
    simpa [BitVec.add_zero] using bv32_idx_add_k p 0 hp hal
  have hne : idx ≠ p.extractLsb' 2 10 := by
    intro heq
    have := congrArg BitVec.toNat heq
    omega
  rw [readWord_writeWord_ite, beq_false_of_ne hne]
  rfl

private theorem isCoreStackAddr1 (a : BitVec 32)
    (hlo : coreStackBase 1 ≤ a.toNat) (hhi : a.toNat < 0x1000) (hal : a.toNat % 4 = 0) :
    isCoreStackAddr 1 a := ⟨hlo, hhi, hal⟩

private theorem isLocalWordAddr1 (a : BitVec 32)
    (hhi : a.toNat < 0x1000) (hal : a.toNat % 4 = 0) :
    isLocalWordAddr a := ⟨hhi, hal⟩

private theorem bv32_ne_zero_of_lt22 {k : Nat} (hk : k < 22) :
    (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
  by_cases h0 : k = 0
  · subst h0
    decide
  · simp only [h0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at ht
    omega

/-- Predicate at `.Lc1_loop` entry (`pc = 0x06cc`, `sp = 0x0fb0`, `0(sp) = Y`, `64(sp) = k`). -/
private def C1CombState (k : Nat) (Y : List (BitVec 32)) (c : BioCoreState) (im : Imem) : Prop :=
  readWords im 0x0fb0#32 8 = Y ∧
  im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 k ∧
  coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = 0x06cc#32 ∧ c.regs.X2 = 0x0fb0#32

/-- Predicate at `.Lc1_loop` exit (`pc = 0x0710`, `sp = 0x0fb0`, `0(sp) = Y`). -/
private def C1PostCombState (Y : List (BitVec 32)) (c : BioCoreState) (im : Imem) : Prop :=
  readWords im 0x0fb0#32 8 = Y ∧
  coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = 0x0710#32 ∧ c.regs.X2 = 0x0fb0#32

private theorem c1_preLoop_exec (c0 : BioCoreState) (im0 : Imem) (inp : C1RunInputs)
    (hv : inp.Valid)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0000#32) :
    CoreIoExec 1 (c1PreLoopTr inp)
      (fun c im => c = c0 ∧ im = im0)
      (C1CombState 21 (c1AfterJ21Y inp)) := by
  have h1_64 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h2_64 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have h21_64 : (21 : Int64).toBitVec.setWidth 32 = 21#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h128_64 : (128 : Int64).toBitVec.setWidth 32 = 128#32 := by decide
  have h2047_64 : (2047 : Int64).toBitVec.setWidth 32 = 0x7ff#32 := by decide
  have h1892_64 : (1892 : Int64).toBitVec.setWidth 32 = 1892#32 := by decide
  have hm80_64 : (-80 : Int64).toBitVec.setWidth 32 = 0xffffffb0#32 := by decide
  -- _start: lui sp, 1; j main
  have hS0 := coreIoExec_of_slBlock4 1 1 0x0000 [(0x0000, .imm .lui .x2 .x0 1, 4)] c0 im0 []
    c1Pre_dec.1 hload hnt hnp hpc (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set] at hS0
  rcases hS0 with ⟨hexS0, _, _, _, _⟩
  simp only [hpc, h1_64,
    show (0x0000#32 + 4#32 : BitVec 32) = 0x0004#32 from rfl,
    show (1#32 : BitVec 32) <<< 12 = 0x1000#32 from rfl] at hexS0
  let c1 : BioCoreState := { c0 with pc := 0x0004#32, regs := { c0.regs with X2 := 0x1000#32 } }
  have hJ0 := coreIoExec_jal4_tgt 1 0x0004 .x0 1690 2 0x0006#32 0x069e#32 c1 im0
    c1Pre_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
  dsimp only [setSReg] at hJ0
  -- main: addi sp, sp, -80; li a0, 128; jal c1_wait_ev
  have hSp := coreIoExec_of_slBlock4 1 1 0x069e c1SpSub80Ops { c1 with pc := 0x069e#32 } im0 []
    c1Pre_dec.2.2.1 hload hnt hnp rfl (by dsimp only [SLBlock4Pre, c1SpSub80Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1SpSub80Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c1] at hSp
  rcases hSp with ⟨hexSp, _, _, _, _⟩
  simp only [hm80_64,
    show (0x069e#32 + 2#32 : BitVec 32) = 0x06a0#32 from by decide,
    show (0x1000#32 + 0xffffffb0#32 : BitVec 32) = 0x0fb0#32 from by decide] at hexSp
  let c2 : BioCoreState := { c0 with pc := 0x06a0#32, regs := { c0.regs with X2 := 0x0fb0#32 } }
  have hLi := coreIoExec_of_slBlock4 1 1 0x06a0 c1Li128Ops c2 im0 []
    c1Pre_dec.2.2.2.1 hload hnt hnp rfl (by dsimp only [SLBlock4Pre, c1Li128Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1Li128Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c2] at hLi
  rcases hLi with ⟨hexLi, _, _, _, _⟩
  simp only [h128_64, BitVec.zero_add,
    show (0x06a0#32 + 4#32 : BitVec 32) = 0x06a4#32 from rfl] at hexLi
  let c2b : BioCoreState :=
    { c2 with pc := 0x06a4#32, regs := { c2.regs with X10 := 128#32 } }
  have hJ1 := coreIoExec_jal4_tgt 1 0x06a4 .x1 (-114) 2 0x06a6#32 0x0632#32 c2b im0
    c1Pre_dec.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
  dsimp only [setSReg, BioRegs.set] at hJ1
  let c2c : BioCoreState := { c2b with pc := 0x0632#32, regs := { c2b.regs with X1 := 0x06a6#32 } }
  have hW1 := c1_wait_ev_exec c2c im0 hload hnt hnp rfl (by dsimp only [c2c, c2b]; decide)
  -- After ev7 wait: pop cmd_hi_21, fe_add_fifo, c1_push_x19, c1_zero8, Y=2*H, c1_madd, iter=21
  have hPostW : CoreIoExec 1
      ([(0x06a6#32, .fifoPop 1 (combCmdWord ⟨1, by decide⟩ inp.idx21 false)),
        (0x06a8#32, .pure), (0x06ac#32, .pure), (0x06b0#32, .pure), (0x06b2#32, .pure)] ++
       feAddFifoTr 0 1 (coreTblWords 1 ⟨1, by decide⟩ inp.idx21) inp.ymx21 ++
       [(0x06b4#32, .pure)] ++ c1PushX19Tr (c1InitH21 inp) ++
       purePcs [0x06b6#32, 0x06b8#32] ++ c1Zero8Tr ++
       purePcs [0x06ba#32, 0x06bc#32, 0x06be#32, 0x06c0#32, 0x06c2#32, 0x06c4#32] ++
       feMulTr 1 ++ [(0x06c6#32, .pure)] ++
       c1MaddInTr ⟨0, by decide⟩ inp.maddLo21 (c1InitY inp) ++
       purePcs [0x06c8#32, 0x06ca#32])
      (fun c im =>
        im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c2c.regs.X1 &&& ~~~1#32 ∧ c.eventMask = c2c.regs.X10 ∧
        c.regs.X1 = c2c.regs.X1 ∧ c.regs.X2 = c2c.regs.X2 ∧ c.regs.X10 = c2c.regs.X10)
      (C1CombState 21 (c1AfterJ21Y inp)) := by
    refine coreIoExec_of_forall fun c3 im0' hS => ?_
    rcases hS with ⟨him0, hnt3, hnp3, hpc3', _, _, h3sp', _⟩
    subst im0'
    have hpc3 : c3.pc = 0x06a6#32 := hpc3'.trans (by dsimp only [c2c]; decide)
    have h3sp : c3.regs.X2 = 0x0fb0#32 := h3sp'
    let cmd21 := combCmdWord ⟨1, by decide⟩ inp.idx21 false
    have hRo1 : coreRodataBase 1 = 1892 := rfl
    have hTblAddr : (cmd21 &&& 0x7ff#32) + 1892#32 =
        BitVec.ofNat 32 (coreRodataBase 1 + 4 * (8 * (32 + inp.idx21.val))) := by
      dsimp only [cmd21]
      rw [combCmdWord_and_7ff ⟨1, by decide⟩ inp.idx21 false, hRo1]
      apply BitVec.eq_of_toNat_eq
      have hi := inp.idx21.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hB1 := coreIoExec_of_slBlock4 1 4 0x06a6 c1J21AddPrepOps c3 im0 [cmd21]
      c1Pre_dec.2.2.2.2.2.1 hload hnt3 hnp3 hpc3 (by
        dsimp only [SLBlock4Pre, c1J21AddPrepOps, Mini4Pre, execMini4, List.tail_cons]
        exact ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1J21AddPrepOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB1
    rcases hB1 with ⟨hexB1, _, _, _, _⟩
    simp only [hpc3, h3sp, h2047_64, h1892_64, h32_64, hTblAddr,
      show (0x06a6#32 + 2#32 + 4#32 + 4#32 + 2#32 : BitVec 32) = 0x06b2#32 from rfl,
      show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexB1
    let tblPtr := BitVec.ofNat 32 (coreRodataBase 1 + 4 * (8 * (32 + inp.idx21.val)))
    let c4 : BioCoreState :=
      { c3 with
        pc := 0x06b2#32
        regs := { c3.regs with
          X2 := 0x0fb0#32, X10 := 0x0fd0#32, X11 := tblPtr,
          X13 := cmd21 &&& 0x7ff#32, X14 := cmd21 } }
    have hJ2 := coreIoExec_jal4_tgt 1 0x06b2 .x1 (-1578) 2 0x06b4#32 0x0088#32 c4 im0
      c1Pre_dec.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt3 hnp3 rfl
    dsimp only [setSReg, BioRegs.set] at hJ2
    let c4b : BioCoreState := { c4 with pc := 0x0088#32, regs := { c4.regs with X1 := 0x06b4#32 } }
    have hTblNat : tblPtr.toNat = 1892 + 32 * (32 + inp.idx21.val) := by
      have hi := inp.idx21.isLt
      simp only [tblPtr, hRo1, BitVec.toNat_ofNat]
      omega
    have hTblRead : readWords im0 tblPtr 8 = coreTblWords 1 ⟨1, by decide⟩ inp.idx21 := by
      exact readWords_rodata 1 hload (8 * (32 + inp.idx21.val)) 8 (by
        have hi := inp.idx21.isLt
        change _ ≤ 512
        omega)
    have ⟨c5, im1, hexAdd, hH21, _, hld1, hnt5, hnp5, hpc5, _, h5sp, h5x10, _, _⟩ :=
      fe_add_fifo_exec 1 (.inr rfl) c4b im0 (coreTblWords 1 ⟨1, by decide⟩ inp.idx21) inp.ymx21
        hload hnt3 hnp3 rfl
        (by change tblPtr.toNat + 32 ≤ 0x1000; rw [hTblNat]; have := inp.idx21.isLt; omega)
        (by change tblPtr.toNat % 4 = 0; rw [hTblNat]; omega)
        (by dsimp only [c4b, c4, coreStackBase]; decide)
        (by dsimp only [c4b, c4]; decide) (by dsimp only [c4b, c4]; decide)
        (.inr (.inr (by
          change tblPtr.toNat + 32 ≤ (0x0fd0#32 : BitVec 32).toNat
          have hfd : (0x0fd0#32 : BitVec 32).toNat = 0x0fd0 := rfl
          rw [hTblNat, hfd]
          have := inp.idx21.isLt
          omega)))
        hTblRead hv.1
    change CoreIoExec 1 (feAddFifoTr 0 1 (coreTblWords 1 ⟨1, by decide⟩ inp.idx21) inp.ymx21)
      _ _ at hexAdd
    have hpc5' : c5.pc = 0x06b4#32 := hpc5.trans (by dsimp only [c4b, c4]; decide)
    have hJ3 := coreIoExec_jal4_tgt 1 0x06b4 .x1 (-162) 2 0x06b6#32 0x0612#32 c5 im1
      c1Pre_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt5 hnp5 hpc5'
    dsimp only [setSReg, BioRegs.set] at hJ3
    let c5b : BioCoreState := { c5 with pc := 0x0612#32, regs := { c5.regs with X1 := 0x06b6#32 } }
    have ⟨c6, hexPush, hnt6, hnp6, hpc6, _, h6sp, _, _⟩ :=
      c1_push_x19_exec c5b im1 (c1InitH21 inp) hld1 hnt5 hnp5 rfl
        (by change c5.regs.X10.toNat + 32 ≤ 0x1000; rw [h5x10]; dsimp only [c4b, c4]; decide)
        (by change c5.regs.X10.toNat % 4 = 0; rw [h5x10]; dsimp only [c4b, c4]; decide)
        (by change readWords im1 c5.regs.X10 8 = _; rw [h5x10]; exact hH21)
    have hpc6' : c6.pc = 0x06b6#32 := hpc6.trans (by dsimp only [c5b]; decide)
    have h6sp' : c6.regs.X2 = 0x0fb0#32 := h6sp.trans h5sp
    have hMv := coreIoExec_of_slBlock4 1 1 0x06b6 c1MvA0SpOps c6 im1 []
      c1Pre_dec.2.2.2.2.2.2.2.2.1 hld1 hnt6 hnp6 hpc6'
      (by dsimp only [SLBlock4Pre, c1MvA0SpOps, Mini4Pre]; trivial)
    dsimp only [evalSLBlock4, c1MvA0SpOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hMv
    rcases hMv with ⟨hexMv, _, _, _, _⟩
    simp only [hpc6', h6sp', BitVec.zero_add,
      show (0x06b6#32 + 2#32 : BitVec 32) = 0x06b8#32 from rfl] at hexMv
    let c6b : BioCoreState :=
      { c6 with pc := 0x06b8#32, regs := { c6.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32 } }
    have hJ4 := coreIoExec_jal4_tgt 1 0x06b8 .x1 (-148) 2 0x06ba#32 0x0624#32 c6b im1
      c1Pre_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt6 hnp6 rfl
    dsimp only [setSReg, BioRegs.set] at hJ4
    let c6c : BioCoreState := { c6b with pc := 0x0624#32, regs :=
      { c6b.regs with X1 := 0x06ba#32 } }
    have ⟨c7, im2, hexZ8, hZ8, hag12, hld2, hnt7, hnp7, hpc7, _, h7sp, _, _⟩ :=
      c1_zero8_exec c6c im1 hld1 hnt6 hnp6 rfl
        (by dsimp only [c6c, c6b, coreStackBase]; decide)
        (by dsimp only [c6c, c6b]; decide) (by dsimp only [c6c, c6b]; decide)
    have hpc7' : c7.pc = 0x06ba#32 := hpc7.trans (by dsimp only [c6c, c6b]; decide)
    have h7sp' : c7.regs.X2 = 0x0fb0#32 := h7sp
    have hMP := coreIoExec_of_slBlock4 1 5 0x06ba c1J21MulPrepOps c7 im2 []
      c1Pre_dec.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt7 hnp7 hpc7' (by
        dsimp only [SLBlock4Pre, c1J21MulPrepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h7sp', h0_64, BitVec.add_zero]
        exact ⟨trivial, isCoreStackAddr1 0x0fb0#32 (by decide) (by decide) (by decide),
          trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1J21MulPrepOps, execMini4, evalImmOp4, evalBinOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set] at hMP
    rcases hMP with ⟨hexMP, hld3, _, _, _⟩
    simp only [hpc7', h7sp', h2_64, h0_64, h32_64, BitVec.zero_add, BitVec.add_zero,
      show (0x06ba#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 : BitVec 32) = 0x06c4#32 from rfl,
      show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexMP hld3
    let im3 := im2.writeWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) 2#32
    let c7b : BioCoreState :=
      { c7 with
        pc := 0x06c4#32
        regs := { c7.regs with
          X2 := 0x0fb0#32, X10 := 0x0fb0#32, X11 := 0x0fb0#32, X12 := 0x0fd0#32, X13 := 2#32 } }
    have hag23 : imemAgreeOutside im2 im3 (0x0fb0 / 4) (0x0fb0 / 4 + 1) :=
      writeWord_agreeOutside_single1 im2 0x0fb0#32 2#32 (by decide) (by decide)
        (Nat.le_refl _) (by decide)
    have hTwoRead : readWords im3 0x0fb0#32 8 = c1TwoWords := by
      have htail : readWords im3 (0x0fb0#32 + 4#32) 7 = List.replicate 7 0#32 := by
        rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inr (by decide))]
        have hcons : readWords im2 0x0fb0#32 8 =
            im2.readWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) ::
              readWords im2 (0x0fb0#32 + 4#32) 7 := rfl
        rw [hcons] at hZ8
        injection hZ8
      change im3.readWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) ::
        readWords im3 (0x0fb0#32 + 4#32) 7 = c1TwoWords
      rw [htail]
      simp [im3, readWord_writeWord_ite, c1TwoWords]
    have hH21_3 : readWords im3 0x0fd0#32 8 = c1InitH21 inp := by
      rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inr (by decide)),
        readWords_eq_of_agreeOutside hag12 (by decide) (by decide)
          (.inr (by dsimp only [c6c, c6b]; decide))]
      exact hH21
    have hJ5 := coreIoExec_jal4_tgt 1 0x06c4 .x1 (-1480) 2 0x06c6#32 0x00fc#32 c7b im3
      c1Pre_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt7 hnp7 rfl
    dsimp only [setSReg, BioRegs.set] at hJ5
    let c7c : BioCoreState := { c7b with pc := 0x00fc#32, regs :=
      { c7b.regs with X1 := 0x06c6#32 } }
    have ⟨c8, im4, hexMul, hYi, _, hld4, hnt8, hnp8, hpc8, _, h8sp, _⟩ :=
      fe_mul_exec_all 1 c7c im3 c1TwoWords (c1InitH21 inp) hld3 hnt7 hnp7 rfl
        (by dsimp only [c7c, c7b, coreStackBase]; decide) (by dsimp only [c7c, c7b]; decide)
        (by dsimp only [c7c, c7b]; decide) (by dsimp only [c7c, c7b, coreStackBase]; decide)
        (by dsimp only [c7c, c7b]; decide) (by dsimp only [c7c, c7b]; decide)
        (by left; dsimp only [c7c, c7b]; decide) (by dsimp only [c7c, c7b]; decide)
        (by dsimp only [c7c, c7b]; decide) (by dsimp only [c7c, c7b]; decide)
        (by left; dsimp only [c7c, c7b]; decide) (by dsimp only [c7c, c7b]; decide)
        (by dsimp only [c7c, c7b]; decide) (by left; dsimp only [c7c, c7b]; decide)
        hTwoRead hH21_3
    have hpc8' : c8.pc = 0x06c6#32 := hpc8.trans (by dsimp only [c7c, c7b]; decide)
    have hJ6 := coreIoExec_jal4_tgt 1 0x06c6 .x1 (-128) 2 0x06c8#32 0x0646#32 c8 im4
      c1Pre_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt8 hnp8 hpc8'
    dsimp only [setSReg, BioRegs.set] at hJ6
    let c8b : BioCoreState := { c8 with pc := 0x0646#32, regs := { c8.regs with X1 := 0x06c8#32 } }
    have hMadd := c1_madd_exec c8b im4 ⟨0, by decide⟩ inp.maddLo21.idx inp.maddLo21.neg
      (c1InitY inp) inp.maddLo21.X inp.maddLo21.M0 inp.maddLo21.gEff
      hld4 hnt8 hnp8 rfl h8sp hYi hv.2.1.1 hv.2.1.2.1 hv.2.1.2.2
    have hSet21 : CoreIoExec 1 (purePcs [0x06c8#32, 0x06ca#32])
        (fun c im =>
          readWords im 0x0fb0#32 8 = c1AfterJ21Y inp ∧
          im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
            im4.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
          coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = c8b.regs.X1 &&& ~~~1#32 ∧ c.regs.X1 = c8b.regs.X1 ∧ c.regs.X2 = 0x0fb0#32)
        (C1CombState 21 (c1AfterJ21Y inp)) := by
      refine coreIoExec_of_forall fun cA imA hA => ?_
      rcases hA with ⟨hYA, _, hldA, hntA, hnpA, hpcA', _, hspA⟩
      have hpcA : cA.pc = 0x06c8#32 := hpcA'.trans (by dsimp only [c8b]; decide)
      have hL21 := coreIoExec_of_slBlock4 1 2 0x06c8 c1LoopInitOps cA imA []
        c1Pre_dec.2.2.2.2.2.2.2.2.2.2.2.2.2 hldA hntA hnpA hpcA (by
          dsimp only [SLBlock4Pre, c1LoopInitOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set]
          rw [hspA, h64_64]
          exact ⟨trivial,
            isCoreStackAddr1 (0x0fb0#32 + 64#32) (by decide) (by decide) (by decide), trivial⟩)
      dsimp only [evalSLBlock4, c1LoopInitOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at hL21
      rcases hL21 with ⟨hexL21, hldB, _, hntB, hnpB⟩
      simp only [hpcA, hspA, h21_64, h64_64, BitVec.zero_add,
        show (0x06c8#32 + 2#32 + 2#32 : BitVec 32) = 0x06cc#32 from rfl,
        show (0x0fb0#32 + 64#32 : BitVec 32) = 0x0ff0#32 from rfl] at hexL21 hldB
      exact hexL21.conseq (fun _ _ h => h) (by
        rintro c im ⟨rfl, rfl⟩
        have hag := writeWord_agreeOutside_single1 imA 0x0ff0#32 21#32 (lo := 0x0ff0 / 4)
          (hi := 0x0ff0 / 4 + 1) (by decide) (by decide) (Nat.le_refl _) (by decide)
        refine ⟨?_, by simp [readWord_writeWord_ite], hldB, hntB, hnpB, rfl, rfl⟩
        rw [readWords_eq_of_agreeOutside hag (by decide) (by decide) (.inl (by decide))]
        exact hYA)
    have hCh := (((((((((hexB1.trans hJ2).trans hexAdd).trans hJ3).trans hexPush).trans
      hexMv).trans hJ4).trans hexZ8).trans hexMP).trans hJ5).trans
      (((hexMul.trans hJ6).trans hMadd).trans hSet21)
    simpa only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc, c1MaddInTr] using hCh
  have hFront := (((((hexS0.trans hJ0).trans hexSp).trans hexLi).trans hJ1).trans hW1).trans hPostW
  dsimp only [c2c, c2b] at hFront
  simpa only [c1PreLoopTr, purePcs, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_assoc] using hFront

private theorem c1_combRound_exec (rd : C1CombRoundIn) (hrd : rd.Valid)
    (k : Nat) (hk1 : 1 ≤ k) (hk21 : k ≤ 21) (Y : List (BitVec 32)) :
    CoreIoExec 1 (c1CombRoundTr rd Y)
      (C1CombState k Y)
      (if k - 1 ≠ 0 then C1CombState (k - 1) (c1CombRoundEval rd Y)
       else C1PostCombState (c1CombRoundEval rd Y)) := by
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  refine coreIoExec_of_forall fun c0 im0 hSt => ?_
  rcases hSt with ⟨hY, hIter, hld0, hnt0, hnp0, hpc0, hsp0⟩
  have ⟨c1, im1, hexDbl, hYdbl, hIter1, hld1, hnt1, hnp1, hpc1, h1sp⟩ :=
    c1_pt_dbl_exec c0 im0 Y rd.A rd.gNeg hld0 hnt0 hnp0 hpc0 hsp0 hY hrd.1 hrd.2.1
  have hJ1 := coreIoExec_jal4_tgt 1 0x0704 .x1 (-190) 2 0x0706#32 0x0646#32 c1 im1
    c1LoopPost_dec.1 (by decide) (by decide) hld1 hnt1 hnp1 hpc1
  dsimp only [setSReg, BioRegs.set] at hJ1
  let c1b : BioCoreState := { c1 with pc := 0x0646#32, regs := { c1.regs with X1 := 0x0706#32 } }
  have hMH := c1_madd_exec c1b im1 ⟨1, by decide⟩ rd.maddHi.idx rd.maddHi.neg
    (c1PtDblEval Y rd.A rd.gNeg).2.2 rd.maddHi.X rd.maddHi.M0 rd.maddHi.gEff
    hld1 hnt1 hnp1 rfl h1sp hYdbl hrd.2.2.1.1 hrd.2.2.1.2.1 hrd.2.2.1.2.2
  have hAfterMH : CoreIoExec 1
      ([(0x0706#32, .pure)] ++
       c1MaddInTr ⟨0, by decide⟩ rd.maddLo
         (c1MaddY ⟨1, by decide⟩ rd.maddHi (c1PtDblEval Y rd.A rd.gNeg).2.2) ++
       purePcs [0x0708#32, 0x070a#32, 0x070c#32, 0x070e#32])
      (fun c im =>
        readWords im 0x0fb0#32 8 =
          c1MaddY ⟨1, by decide⟩ rd.maddHi (c1PtDblEval Y rd.A rd.gNeg).2.2 ∧
        im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          im1.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c1b.regs.X1 &&& ~~~1#32 ∧ c.regs.X1 = c1b.regs.X1 ∧ c.regs.X2 = 0x0fb0#32)
      (if k - 1 ≠ 0 then C1CombState (k - 1) (c1CombRoundEval rd Y)
       else C1PostCombState (c1CombRoundEval rd Y)) := by
    refine coreIoExec_of_forall fun c2 im2 hSt2 => ?_
    rcases hSt2 with ⟨hYhi, hIter2', hld2, hnt2, hnp2, hpc2', _, h2sp⟩
    have hpc2 : c2.pc = 0x0706#32 := hpc2'.trans (by dsimp only [c1b]; decide)
    have hIter2 : im2.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 k :=
      hIter2'.trans (hIter1.trans hIter)
    have hJ2 := coreIoExec_jal4_tgt 1 0x0706 .x1 (-192) 2 0x0708#32 0x0646#32 c2 im2
      c1LoopPost_dec.2.1 (by decide) (by decide) hld2 hnt2 hnp2 hpc2
    dsimp only [setSReg, BioRegs.set] at hJ2
    let c2b : BioCoreState := { c2 with pc := 0x0646#32, regs := { c2.regs with X1 := 0x0708#32 } }
    have hML := c1_madd_exec c2b im2 ⟨0, by decide⟩ rd.maddLo.idx rd.maddLo.neg
      (c1MaddY ⟨1, by decide⟩ rd.maddHi (c1PtDblEval Y rd.A rd.gNeg).2.2)
      rd.maddLo.X rd.maddLo.M0 rd.maddLo.gEff
      hld2 hnt2 hnp2 rfl h2sp hYhi hrd.2.2.2.1 hrd.2.2.2.2.1 hrd.2.2.2.2.2
    have hDecBr : CoreIoExec 1 (purePcs [0x0708#32, 0x070a#32, 0x070c#32, 0x070e#32])
        (fun c im =>
          readWords im 0x0fb0#32 8 = c1CombRoundEval rd Y ∧
          im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
            im2.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
          coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = c2b.regs.X1 &&& ~~~1#32 ∧ c.regs.X1 = c2b.regs.X1 ∧ c.regs.X2 = 0x0fb0#32)
        (if k - 1 ≠ 0 then C1CombState (k - 1) (c1CombRoundEval rd Y)
         else C1PostCombState (c1CombRoundEval rd Y)) := by
      refine coreIoExec_of_forall fun c3 im3 hSt3 => ?_
      rcases hSt3 with ⟨hYlo, hIter3', hld3, hnt3, hnp3, hpc3', _, h3sp⟩
      have hpc3 : c3.pc = 0x0708#32 := hpc3'.trans (by dsimp only [c2b]; decide)
      have hIter3 : im3.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 k :=
        hIter3'.trans hIter2
      have hDec1 := coreIoExec_of_slBlock4 1 2 0x0708 c1LoopDec1Ops c3 im3 []
        c1LoopPost_dec.2.2.1 hld3 hnt3 hnp3 hpc3 (by
          dsimp only [SLBlock4Pre, c1LoopDec1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
          rw [h3sp, h64_64]
          exact ⟨isLocalWordAddr1 (0x0fb0#32 + 64#32) (by decide) (by decide), trivial, trivial⟩)
      dsimp only [evalSLBlock4, c1LoopDec1Ops, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at hDec1
      rcases hDec1 with ⟨hexDec1, _, _, _, _⟩
      have hSub1 : BitVec.ofNat 32 k + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) :=
        bv32_ofNat_sub1 k hk1 (by omega)
      simp only [hpc3, h3sp, h64_64, hm1_64,
        show (0x0708#32 + 2#32 + 2#32 : BitVec 32) = 0x070c#32 from rfl,
        show (0x0fb0#32 + 64#32 : BitVec 32) = 0x0ff0#32 from rfl,
        hIter3, hSub1] at hexDec1
      let c3a : BioCoreState :=
        { c3 with pc := 0x070c#32
                  regs := { c3.regs with X2 := 0x0fb0#32, X10 := BitVec.ofNat 32 (k - 1) } }
      have hDec2 := coreIoExec_of_slBlock4 1 1 0x070c c1LoopDec2Ops c3a im3 []
        c1LoopPost_dec.2.2.2.1 hld3 hnt3 hnp3 rfl (by
          dsimp only [SLBlock4Pre, c1LoopDec2Ops, Mini4Pre, execMini4, getSReg, BioRegs.get, c3a]
          rw [h64_64]
          exact ⟨isCoreStackAddr1 (0x0fb0#32 + 64#32) (by decide) (by decide) (by decide), trivial⟩)
      dsimp only [evalSLBlock4, c1LoopDec2Ops, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c3a] at hDec2
      rcases hDec2 with ⟨hexDec2, hld4, _, _, _⟩
      simp only [h64_64,
        show (0x070c#32 + 2#32 : BitVec 32) = 0x070e#32 from rfl,
        show (0x0fb0#32 + 64#32 : BitVec 32) = 0x0ff0#32 from rfl] at hexDec2 hld4
      let im4 := im3.writeWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) (BitVec.ofNat 32 (k - 1))
      let c3b : BioCoreState :=
        { c3 with pc := 0x070e#32
                  regs := { c3.regs with X2 := 0x0fb0#32, X10 := BitVec.ofNat 32 (k - 1) } }
      have hBr := coreIoExec_branch4_tgt 1 0x070e 1 .x10 .x0 (-66) 2 0x06cc#32 0x0710#32 c3b im4
        c1LoopPost_dec.2.2.2.2.1 (by decide) (by decide) hld4 hnt3 hnp3 rfl
      dsimp only [getSReg, BioRegs.get, c3b] at hBr
      rw [bv32_ne_zero_of_lt22 (by omega)] at hBr
      have hag := writeWord_agreeOutside_single1 im3 0x0ff0#32 (BitVec.ofNat 32 (k - 1))
        (lo := 0x0ff0 / 4) (hi := 0x0ff0 / 4 + 1) (by decide) (by decide) (Nat.le_refl _)
        (by decide)
      have hY4 : readWords im4 0x0fb0#32 8 = c1CombRoundEval rd Y := by
        rw [readWords_eq_of_agreeOutside hag (by decide) (by decide) (.inl (by decide))]
        exact hYlo
      have hStep : CoreIoExec 1 (purePcs [0x0708#32, 0x070a#32, 0x070c#32, 0x070e#32])
          (fun c im => c = c3 ∧ im = im3)
          (fun c im => c = { c3b with pc := if decide (k - 1 ≠ 0) then 0x06cc#32 else 0x0710#32 } ∧
            im = im4) := by
        simpa only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.append_assoc] using (hexDec1.trans hexDec2).trans hBr
      exact hStep.conseq (fun _ _ h => h) (by
        rintro c im ⟨rfl, rfl⟩
        by_cases h0 : k - 1 = 0
        · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hY4, hld4, hnt3, hnp3, rfl, rfl⟩
        · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          exact ⟨hY4, by simp [im4, readWord_writeWord_ite], hld4, hnt3, hnp3, rfl, rfl⟩)
    simpa only [c1MaddInTr, List.append_assoc, List.cons_append, List.nil_append] using
      (hJ2.trans hML).trans hDecBr
  simpa only [c1CombRoundTr, c1MaddInTr, List.append_assoc, List.cons_append, List.nil_append] using
    (hexDbl.trans hJ1).trans (hMH.trans hAfterMH)

private theorem c1_combLoop_exec (rs : List C1CombRoundIn) (h1 : 1 ≤ rs.length)
    (h21 : rs.length ≤ 21) (hrs : ∀ rd ∈ rs, rd.Valid) (Y : List (BitVec 32)) :
    CoreIoExec 1 (c1CombLoopTr rs Y)
      (C1CombState rs.length Y)
      (C1PostCombState (c1CombLoopEval rs Y)) := by
  induction rs generalizing Y with
  | nil => simp at h1
  | cons rd rest ih =>
    have hrd := hrs rd List.mem_cons_self
    have hOne := c1_combRound_exec rd hrd (rd :: rest).length h1 h21 Y
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, ne_eq, not_true_eq_false, ↓reduceIte] at hOne
      simpa only [c1CombLoopTr, List.append_nil, c1CombLoopEval, List.length_singleton] using hOne
    | cons rd2 rest2 =>
      have hne : (rd :: rd2 :: rest2).length - 1 ≠ 0 := by simp
      have hlen : (rd :: rd2 :: rest2).length - 1 = (rd2 :: rest2).length := by simp
      split at hOne
      · rw [hlen] at hOne
        have hRest := ih (by simp) (by simp only [List.length_cons] at h21 ⊢; omega)
          (fun r hr => hrs r (List.mem_cons_of_mem _ hr)) (c1CombRoundEval rd Y)
        exact hOne.trans hRest
      · contradiction

private theorem c1_e0FwdLoop_exec :
    ∀ (ws : List (BitVec 32)) (c0 : BioCoreState) (im0 : Imem) (ptr : BitVec 32),
      1 ≤ ws.length → ws.length ≤ 8 →
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = 0x071a#32 → c0.regs.X10 = ptr → c0.regs.X11 = BitVec.ofNat 32 ws.length →
      coreStackBase 1 ≤ ptr.toNat → ptr.toNat + 4 * ws.length ≤ 0x1000 → ptr.toNat % 4 = 0 →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1 (c1E0FwdTr ws)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        readWords im1 ptr ws.length = ws ∧
        imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + ws.length) ∧
        coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0726#32 ∧ c1.regs.X2 = c0.regs.X2
  | [], _, _, _, h1, _, _, _, _, _, _, _, _, _, _ => absurd h1 (by decide)
  | w :: rest, c0, im0, ptr, _, h8, hld, hnt, hnp, hpc, hx10, hx11, hlo, hhi, hal => by
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    simp only [List.length_cons] at h8 hhi ⊢
    have hStk : isCoreStackAddr 1 (ptr + 0#32) := by
      rw [BitVec.add_zero]
      exact ⟨hlo, by omega, hal⟩
    have hB := coreIoExec_of_slBlock4 1 5 0x071a c1E0BodyOps c0 im0 [w]
      c1LoopPost_dec.2.2.2.2.2.2.2.2.2.1 hld hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c1E0BodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, List.tail_cons]
        rw [hx10, h0_64]
        exact ⟨List.cons_ne_nil _ _, hStk, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1E0BodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
    rcases hB with ⟨hexB, hldA, _, _, _⟩
    have hx11' : c0.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 rest.length := by
      rw [hx11, List.length_cons]
      exact bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega)
    have hPc720 : (0x071a#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 : BitVec 32) = 0x0724#32 := rfl
    simp only [hpc, hx10, h0_64, h4_64, hm1_64, BitVec.add_zero, hx11', hPc720] at hexB hldA
    let imA := im0.writeWord (ptr.extractLsb' 2 10) w
    let cA : BioCoreState :=
      { c0 with pc := 0x0724#32
                regs := { c0.regs with X10 := ptr + 4#32, X11 := BitVec.ofNat 32 rest.length,
                                       X14 := w } }
    have hBr := coreIoExec_branch4_tgt 1 0x0724 1 .x11 .x0 (-10) 2 0x071a#32 0x0726#32 cA imA
      c1LoopPost_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldA hnt hnp rfl
    dsimp only [getSReg, BioRegs.get, cA] at hBr
    have hagA := writeWord_agreeOutside_single1 im0 ptr w (lo := ptr.toNat / 4)
      (hi := ptr.toNat / 4 + 1) (by omega) hal (Nat.le_refl _) (by omega)
    cases rest with
    | nil =>
      simp only [List.length_nil, show (0#32 != 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ cA with pc := 0x0726#32 }, imA, ?_, ?_, hagA, hldA, hnt, hnp, rfl, rfl⟩
      · simpa only [c1E0FwdTr, cA, List.length_nil, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.cons_append, List.nil_append] using hexB.trans hBr
      · change imA.readWord (ptr.extractLsb' 2 10) :: [] = [w]
        simp [imA, readWord_writeWord_ite]
    | cons w2 rest2 =>
      simp only [List.length_cons] at h8 hhi
      have hne0 : (BitVec.ofNat 32 (rest2.length + 1) != 0#32) = true := by
        simpa using bv32_ne_zero_of_lt22 (k := rest2.length + 1) (by omega)
      simp only [List.length_cons, hne0, ↓reduceIte] at hBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := bv32_add_k_toNat ptr 4 (by omega)
      have ⟨cF, imF, hexR, hreadR, hagR, hldF, hntF, hnpF, hpcF, hfx2⟩ :=
        c1_e0FwdLoop_exec (w2 :: rest2) { cA with pc := 0x071a#32 } imA (ptr + 4#32)
          (by simp) (by simp; omega) hldA hnt hnp rfl rfl rfl (by omega) (by simp; omega)
          (by omega)
      have hpi : (ptr.extractLsb' 2 10).toNat = ptr.toNat / 4 := by
        simpa [BitVec.add_zero] using bv32_idx_add_k ptr 0 (by omega) hal
      have hr0 : imF.readWord (ptr.extractLsb' 2 10) = w := by
        rw [hagR _ (.inl (by rw [hpi, hp4]; omega))]
        simp [imA, readWord_writeWord_ite]
      refine ⟨cF, imF, ?_, ?_, ?_, hldF, hntF, hnpF, hpcF, hfx2⟩
      · simpa only [c1E0FwdTr, List.map_cons, List.flatten_cons, List.cons_append,
          List.nil_append, List.append_assoc] using (hexB.trans hBr).trans hexR
      · change imF.readWord (ptr.extractLsb' 2 10) ::
          readWords imF (ptr + 4#32) (rest2.length + 1) = w :: w2 :: rest2
        rw [hr0]
        exact congrArg (w :: ·) hreadR
      · intro idx hidx
        simp only [List.length_cons] at hidx
        have h1' : idx.toNat < ptr.toNat / 4 ∨ ptr.toNat / 4 + 1 ≤ idx.toNat := by
          rcases hidx with hl | hr
          · exact .inl hl
          · exact .inr (by omega)
        have h2' : idx.toNat < (ptr + 4#32).toNat / 4 ∨
            (ptr + 4#32).toNat / 4 + (w2 :: rest2).length ≤ idx.toNat := by
          simp only [List.length_cons, hp4]
          rcases hidx with hl | hr
          · exact .inl (by omega)
          · exact .inr (by omega)
        exact (hagR idx h2').trans (hagA idx h1')

private theorem c1_sgLoop_exec :
    ∀ (sgs : List C1SgRoundIn) (c0 : BioCoreState) (im0 : Imem) (d e : List (BitVec 32)),
      1 ≤ sgs.length → sgs.length ≤ 19 → (∀ sg ∈ sgs, sg.Valid) →
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = 0x072a#32 → c0.regs.X2 = 0x0f90#32 →
      readWords im0 0x0f90#32 8 = e → readWords im0 0x0fd0#32 8 = d →
      im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 sgs.length →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1 (c1SgLoopTr sgs d e)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        readWords im1 0x0fb0#32 8 = readWords im0 0x0fb0#32 8 ∧
        coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0750#32 ∧ c1.regs.X2 = 0x0f90#32
  | [], _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _ => absurd h1 (by decide)
  | sg :: rest, c0, im0, d, e, h1, h19, hsgs, hld, hnt, hnp, hpc, hsp, hE, hD, hCnt => by
    have hsg := hsgs sg List.mem_cons_self
    have ⟨cA, imA, hexA, hE', hYA, hD', hCntA, hldA, hntA, hnpA, hpcA, hAsp⟩ :=
      c1_sg_iter_exec c0 im0 sg.u sg.v d e sg.dNext (sg :: rest).length h1 h19
        hld hnt hnp hpc hsp hE hD hsg hCnt
    cases rest with
    | nil =>
      simp only [List.length_singleton, ↓reduceIte] at hpcA
      refine ⟨cA, imA, ?_, hYA, hldA, hntA, hnpA, hpcA, hAsp⟩
      simpa only [c1SgLoopTr, List.append_nil] using hexA
    | cons sg2 rest2 =>
      have hne1 : (sg :: sg2 :: rest2).length ≠ 1 := by simp
      simp only [hne1, ↓reduceIte] at hpcA
      have hsub : (sg :: sg2 :: rest2).length - 1 = (sg2 :: rest2).length := by simp
      rw [hsub] at hCntA
      have ⟨cF, imF, hexR, hYF, hldF, hntF, hnpF, hpcF, hFsp⟩ :=
        c1_sgLoop_exec (sg2 :: rest2) cA imA sg.dNext (sgUpdateDeBv sg.u sg.v d e)
          (by simp) (by simp only [List.length_cons] at h19 ⊢; omega)
          (fun s hs => hsgs s (List.mem_cons_of_mem _ hs))
          hldA hntA hnpA hpcA hAsp hE' hD' hCntA
      exact ⟨cF, imF, hexA.trans hexR, hYF.trans hYA, hldF, hntF, hnpF, hpcF, hFsp⟩

private theorem c1_sp_sub32_step (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0710#32) (hsp : c0.regs.X2 = 0x0fb0#32) :
    CoreIoExec 1 [(0x0710#32, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        c = { c0 with pc := 0x0712#32, regs := { c0.regs with X2 := 0x0f90#32 } } ∧
        im = im0) := by
  have hm32_64 : (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 := by decide
  have hadd : (0x0fb0#32 : BitVec 32) + 0xffffffe0#32 = 0x0f90#32 := by decide
  rcases c0 with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    gm0, em0, tr0, pw0⟩
  dsimp only at hnt hnp hpc hsp
  subst hnt hnp hpc hsp
  let cStart : BioCoreState :=
    ⟨0x0710#32, ⟨r1, 0x0fb0#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      gm0, em0, false, none⟩
  have hSp := coreIoExec_of_slBlock4 1 1 0x0710 c1SpSub32Ops cStart im0 []
    c1LoopPost_dec.2.2.2.2.2.1 hload rfl rfl rfl
    (by dsimp only [SLBlock4Pre, c1SpSub32Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1SpSub32Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cStart] at hSp
  have hex := hSp.1
  simp only [hm32_64, hadd,
    show (0x0710#32 + 2#32 : BitVec 32) = 0x0712#32 from by decide] at hex
  exact hex

private theorem c1_postLoop_exec (inp : C1RunInputs) (hv : inp.Valid) :
    CoreIoExec 1 (c1PostLoopTr inp)
      (C1PostCombState (c1FinalY inp))
      (fun c im =>
        CoreEndState 1 c im ∧ coreImemLoaded 1 im ∧ c.pc = 0x0760#32 ∧
        readWords im 0x0fb0#32 8 = c1FinalAffY inp) := by
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h19_64 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h96_64 : (96 : Int64).toBitVec.setWidth 32 = 96#32 := by decide
  refine coreIoExec_of_forall fun c0 im0 hSt => ?_
  rcases hSt with ⟨hYf, hld0, hnt0, hnp0, hpc0, hsp0⟩
  -- 1. addi sp, sp, -32; addi a0, sp, 64; jal c1_zero8 -> d = 0 at 0x0fd0
  have hexSp1 := c1_sp_sub32_step c0 im0 hld0 hnt0 hnp0 hpc0 hsp0
  let c1 : BioCoreState :=
    { c0 with pc := 0x0712#32, regs := { c0.regs with X2 := 0x0f90#32 } }
  have hZPrep := coreIoExec_of_slBlock4 1 1 0x0712 c1SgZeroPrepOps c1 im0 []
    c1LoopPost_dec.2.2.2.2.2.2.1 hld0 hnt0 hnp0 rfl
    (by dsimp only [SLBlock4Pre, c1SgZeroPrepOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1SgZeroPrepOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c1] at hZPrep
  rcases hZPrep with ⟨hexZPrep, _, _, _, _⟩
  simp only [h64_64,
    show (0x0712#32 + 2#32 : BitVec 32) = 0x0714#32 from rfl,
    show (0x0f90#32 + 64#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexZPrep
  let c1b : BioCoreState :=
    { c1 with pc := 0x0714#32, regs := { c1.regs with X10 := 0x0fd0#32 } }
  have hJ1 := coreIoExec_jal4_tgt 1 0x0714 .x1 (-240) 2 0x0716#32 0x0624#32 c1b im0
    c1LoopPost_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hld0 hnt0 hnp0 rfl
  dsimp only [setSReg, BioRegs.set] at hJ1
  let c1c : BioCoreState := { c1b with pc := 0x0624#32, regs := { c1b.regs with X1 := 0x0716#32 } }
  have ⟨c2, im1, hexZ8, hD0, hag01, hld1, hnt2, hnp2, hpc2, _, h2sp, _, _⟩ :=
    c1_zero8_exec c1c im0 hld0 hnt0 hnp0 rfl
      (by dsimp only [c1c, c1b, coreStackBase]; decide)
      (by dsimp only [c1c, c1b]; decide) (by dsimp only [c1c, c1b]; decide)
  have hpc2' : c2.pc = 0x0716#32 := hpc2.trans (by dsimp only [c1c, c1b]; decide)
  -- 2. .Lc1_e0: pop e0 -> 0x0f90 & forward -> x16
  have hE0I := coreIoExec_of_slBlock4 1 2 0x0716 c1E0InitOps c2 im1 []
    c1LoopPost_dec.2.2.2.2.2.2.2.2.1 hld1 hnt2 hnp2 hpc2'
    (by dsimp only [SLBlock4Pre, c1E0InitOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1E0InitOps, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hE0I
  rcases hE0I with ⟨hexE0I, _, _, _, _⟩
  simp only [hpc2', h2sp, h8_64, BitVec.zero_add,
    show (0x0716#32 + 2#32 + 2#32 : BitVec 32) = 0x071a#32 from rfl] at hexE0I
  let c2b : BioCoreState :=
    { c2 with pc := 0x071a#32
              regs := { c2.regs with X2 := 0x0f90#32, X10 := 0x0f90#32, X11 := 8#32 } }
  have ⟨c3, im2, hexE0, hE0, hag12, hld2, hnt3, hnp3, hpc3, h3sp⟩ :=
    c1_e0FwdLoop_exec inp.e0 c2b im1 0x0f90#32 (by rw [hv.2.2.2.2.1]; decide)
      (by rw [hv.2.2.2.2.1]; decide) hld1 hnt2 hnp2 rfl rfl (by simp [c2b, hv.2.2.2.2.1])
      (by decide) (by rw [hv.2.2.2.2.1]; decide) (by decide)
  have hE0' : readWords im2 0x0f90#32 8 = inp.e0 := by simpa [hv.2.2.2.2.1] using hE0
  have hag12' : imemAgreeOutside im1 im2 (0x0f90 / 4) (0x0f90 / 4 + 8) := by
    simpa [hv.2.2.2.2.1] using hag12
  -- 3. li a3, 19; sw a3, 96(sp); 19-round .Lc1_sg_loop
  have hSgI := coreIoExec_of_slBlock4 1 2 0x0726 c1SgIterInitOps c3 im2 []
    c1LoopPost_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt3 hnp3 hpc3 (by
      dsimp only [SLBlock4Pre, c1SgIterInitOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h3sp, h96_64]
      exact ⟨trivial,
        isCoreStackAddr1 (0x0f90#32 + 96#32) (by decide) (by decide) (by decide), trivial⟩)
  dsimp only [evalSLBlock4, c1SgIterInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hSgI
  rcases hSgI with ⟨hexSgI, hld3, _, _, _⟩
  simp only [hpc3, h3sp, h19_64, h96_64, BitVec.zero_add,
    show (0x0726#32 + 2#32 + 2#32 : BitVec 32) = 0x072a#32 from rfl] at hexSgI hld3
  let im3 := im2.writeWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) 19#32
  let c3b : BioCoreState :=
    { c3 with pc := 0x072a#32, regs := { c3.regs with X2 := 0x0f90#32, X13 := 19#32 } }
  have hag23 := writeWord_agreeOutside_single1 im2 0x0ff0#32 19#32 (lo := 0x0ff0 / 4)
    (hi := 0x0ff0 / 4 + 1) (by decide) (by decide) (Nat.le_refl _) (by decide)
  have hE0_3 : readWords im3 0x0f90#32 8 = inp.e0 := by
    rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inl (by decide))]
    exact hE0'
  have hD0_3 : readWords im3 0x0fd0#32 8 = c1ZeroWords := by
    rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inl (by decide)),
      readWords_eq_of_agreeOutside hag12' (by decide) (by decide) (.inr (by decide))]
    exact hD0
  have hYf_3 : readWords im3 0x0fb0#32 8 = c1FinalY inp := by
    rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inl (by decide)),
      readWords_eq_of_agreeOutside hag12' (by decide) (by decide) (.inr (by decide)),
      readWords_eq_of_agreeOutside hag01 (by decide) (by decide)
        (.inl (by dsimp only [c1c, c1b]; decide))]
    exact hYf
  have ⟨c4, im4, hexSg, hYf_4', hld4, hnt4, hnp4, hpc4, h4sp⟩ :=
    c1_sgLoop_exec inp.sgRounds c3b im3 c1ZeroWords inp.e0
      (by rw [hv.2.2.2.2.2.1]; decide) (by rw [hv.2.2.2.2.2.1]; decide) hv.2.2.2.2.2.2.1
      hld3 hnt3 hnp3 rfl rfl hE0_3 hD0_3
      (by rw [hv.2.2.2.2.2.1]; simp [im3, readWord_writeWord_ite])
  have hYf_4 : readWords im4 0x0fb0#32 8 = c1FinalY inp := hYf_4'.trans hYf_3
  -- 4. Phase 5: addi sp, sp, 32; pop z_inv -> 0x0fd0; fe_mul y = Y*z_inv -> 0x0fb0; push y -> x19
  have hP5P := coreIoExec_of_slBlock4 1 2 0x0750 c1Phase5PrepOps c4 im4 []
    c1LoopPost_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hld4 hnt4 hnp4 hpc4
    (by dsimp only [SLBlock4Pre, c1Phase5PrepOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1Phase5PrepOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hP5P
  rcases hP5P with ⟨hexP5P, _, _, _, _⟩
  simp only [hpc4, h4sp, h32_64,
    show (0x0750#32 + 2#32 + 2#32 : BitVec 32) = 0x0754#32 from rfl,
    show (0x0f90#32 + 32#32 : BitVec 32) = 0x0fb0#32 from rfl,
    show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexP5P
  let c4b : BioCoreState :=
    { c4 with pc := 0x0754#32, regs := { c4.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32 } }
  have hJ2 := coreIoExec_jal4_tgt 1 0x0754 .x1 (-1870) 2 0x0756#32 0x0006#32 c4b im4
    c1LoopPost_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt4 hnp4 rfl
  dsimp only [setSReg, BioRegs.set] at hJ2
  let c4c : BioCoreState := { c4b with pc := 0x0006#32, regs := { c4b.regs with X1 := 0x0756#32 } }
  have ⟨c5, im5, hexPopZ, hZinv, hag45, hld5, hnt5, hnp5, hpc5, _, h5sp, _, _⟩ :=
    c1_pop_x17_exec c4c im4 inp.zInv hv.2.2.2.2.2.2.2 hld4 hnt4 hnp4 rfl
      (by dsimp only [c4c, c4b, coreStackBase]; decide)
      (by dsimp only [c4c, c4b]; decide) (by dsimp only [c4c, c4b]; decide)
  have hpc5' : c5.pc = 0x0756#32 := hpc5.trans (by dsimp only [c4c, c4b]; decide)
  have hYf_5 : readWords im5 0x0fb0#32 8 = c1FinalY inp := by
    rw [readWords_eq_of_agreeOutside hag45 (by decide) (by decide)
      (.inl (by dsimp only [c4c, c4b]; decide))]
    exact hYf_4
  have hP5M := coreIoExec_of_slBlock4 1 3 0x0756 c1Phase5MulOps c5 im5 []
    c1LoopPost_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt5 hnp5 hpc5'
    (by dsimp only [SLBlock4Pre, c1Phase5MulOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1Phase5MulOps, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hP5M
  rcases hP5M with ⟨hexP5M, _, _, _, _⟩
  simp only [hpc5', h5sp, h32_64, BitVec.zero_add,
    show (0x0756#32 + 2#32 + 2#32 + 2#32 : BitVec 32) = 0x075c#32 from rfl] at hexP5M
  let c5b : BioCoreState :=
    { c5 with pc := 0x075c#32
              regs := { c5.regs with
                X2 := 0x0fb0#32, X10 := 0x0fb0#32, X11 := 0x0fb0#32, X12 := 0x0fd0#32 } }
  have hJ3 := coreIoExec_jal4_tgt 1 0x075c .x1 (-1632) 2 0x075e#32 0x00fc#32 c5b im5
    c1LoopPost_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt5 hnp5 rfl
  dsimp only [setSReg, BioRegs.set] at hJ3
  let c5c : BioCoreState := { c5b with pc := 0x00fc#32, regs := { c5b.regs with X1 := 0x075e#32 } }
  have ⟨c6, im6, hexMul, hAffY, _, hld6, hnt6, hnp6, hpc6, _, _, h6x10⟩ :=
    fe_mul_exec_all 1 c5c im5 (c1FinalY inp) inp.zInv hld5 hnt5 hnp5 rfl
      (by dsimp only [c5c, c5b, coreStackBase]; decide) (by dsimp only [c5c, c5b]; decide)
      (by dsimp only [c5c, c5b]; decide) (by dsimp only [c5c, c5b, coreStackBase]; decide)
      (by dsimp only [c5c, c5b]; decide) (by dsimp only [c5c, c5b]; decide)
      (by left; dsimp only [c5c, c5b]; decide) (by dsimp only [c5c, c5b]; decide)
      (by dsimp only [c5c, c5b]; decide) (by dsimp only [c5c, c5b]; decide)
      (by left; dsimp only [c5c, c5b]; decide) (by dsimp only [c5c, c5b]; decide)
      (by dsimp only [c5c, c5b]; decide) (by left; dsimp only [c5c, c5b]; decide)
      hYf_5 hZinv
  have hpc6' : c6.pc = 0x075e#32 := hpc6.trans (by dsimp only [c5c, c5b]; decide)
  have hJ4 := coreIoExec_jal4_tgt 1 0x075e .x1 (-332) 2 0x0760#32 0x0612#32 c6 im6
    c1LoopPost_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld6 hnt6 hnp6 hpc6'
  dsimp only [setSReg, BioRegs.set] at hJ4
  let c6b : BioCoreState := { c6 with pc := 0x0612#32, regs := { c6.regs with X1 := 0x0760#32 } }
  have ⟨cF, hexPushY, hntF, hnpF, hpcF, _, _, _, _⟩ :=
    c1_push_x19_exec c6b im6 (c1FinalAffY inp) hld6 hnt6 hnp6 rfl
      (by change c6.regs.X10.toNat + 32 ≤ 0x1000; rw [h6x10]; dsimp only [c5c, c5b]; decide)
      (by change c6.regs.X10.toNat % 4 = 0; rw [h6x10]; dsimp only [c5c, c5b]; decide)
      (by change readWords im6 c6.regs.X10 8 = _; rw [h6x10]; exact hAffY)
  have hpcF' : cF.pc = 0x0760#32 := hpcF.trans (by dsimp only [c6b]; decide)
  have hEnd : CoreEndState 1 cF im6 :=
    coreEndState_selfLoop 1 (by decide) 0x0760 2 cF im6
      c1LoopPost_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hld6 hntF hnpF hpcF'
  have hCh := (((((((((hexSp1.trans hexZPrep).trans hJ1).trans hexZ8).trans hexE0I).trans
    hexE0).trans hexSgI).trans hexSg).trans hexP5P).trans hJ2).trans
    (((((hexPopZ.trans hexP5M).trans hJ3).trans hexMul).trans hJ4).trans hexPushY)
  have hCh' : CoreIoExec 1 (c1PostLoopTr inp)
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = im6) := by
    simpa only [c1PostLoopTr, purePcs, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc] using hCh
  exact hCh'.conseq (fun _ _ h => h) (by rintro c im ⟨rfl, rfl⟩; exact ⟨hEnd, hld6, hpcF', hAffY⟩)

public section

/-- **Headline Core 1 Full-Program Execution (`c1_full_exec`):**
From reset (`pc = 0x0000`, `trapped = false`, `pendingWb = none`, `coreImemLoaded 1 im0`),
`ed25519_4core_c1.S` executes `c1FullTr inp` instruction-by-instruction with zero `.host _`
events and parks cleanly in `.Lc1_done` (`pc = 0x0760`, `CoreEndState 1`) after pushing
`y = Y_final * z_inv` (`c1FinalAffY inp`) to FIFO 3 (`x19`). -/
theorem c1_full_exec (c0 : BioCoreState) (im0 : Imem) (inp : C1RunInputs) (hv : inp.Valid)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0000#32) :
    CoreIoExec 1 (c1FullTr inp)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        CoreEndState 1 c im ∧ coreImemLoaded 1 im ∧ c.pc = 0x0760#32 ∧
        readWords im 0x0fb0#32 8 = c1FinalAffY inp) := by
  have hPre := c1_preLoop_exec c0 im0 inp hv hload hnt hnp hpc
  have hLoop := c1_combLoop_exec inp.combRounds (by rw [hv.2.2.1]; decide)
    (by rw [hv.2.2.1]; decide) hv.2.2.2.1 (c1AfterJ21Y inp)
  rw [hv.2.2.1] at hLoop
  have hPost := c1_postLoop_exec inp hv
  simpa only [c1FullTr, c1FinalY, List.append_assoc] using (hPre.trans hLoop).trans hPost

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
