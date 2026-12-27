/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core0Ops

/-!
# Core 0 Full-Program Trace, PicoRV32 Cycle Balance & CT Proofs (`Ed25519_4Bio.Core0Ct`)

Zero-Kraken-TCB instruction-by-instruction IO-traced execution (`CoreIoExec 0`) of
`ed25519_4core_c0.S` from reset (`pc = 0x0000`) through intentional BIO halt (`pc = 0x0760`),
together with:
1. Secret-independent FIFO/event communication trace (`c0FullTr_commEvents_ct`),
2. Exact PicoRV32 RTL-cycle balance across both branches of `c0_addsub_ct`
   (`26 + 455 = 481` cyc) and full-program cycle equality (`c0FullTr_picoRv32Cycles_ct`),
3. PC-uniformity everywhere outside `c0_addsub_ct` (`c0FullTr_outsideAddSubCt_pcs_ct`), and
4. Secret-independent data memory addresses across both branches of `c0_addsub_ct` and all
   stack/non-table accesses, plus strict private constant-latency local-SRAM bounds on
   `tbl_ymx` reads (`c0FullTr_dataAddrs_ct`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Structured Core 0 Input Stream & Pure Functional State Evolution -/

/-- One `c0_madd` peer input record (command index/sign from Core 2 + field streams `Y, M1, F`). -/
structure C0MaddIn where
  idx : Fin 32
  neg : Bool
  Y   : List (BitVec 32)
  M1  : List (BitVec 32)
  F   : List (BitVec 32)
  deriving DecidableEq, Repr

/-- Length validity for one `c0_madd` input record. -/
def C0MaddIn.Valid (m : C0MaddIn) : Prop :=
  m.Y.length = 8 ∧ m.M1.length = 8 ∧ m.F.length = 8

/-- One `.Lc0_loop` iteration input (`pt_dbl` peer streams + `madd_hi` + `madd_lo`). -/
structure C0CombRoundIn where
  B      : List (BitVec 32)
  F'     : List (BitVec 32)
  Eneg   : List (BitVec 32)
  maddHi : C0MaddIn
  maddLo : C0MaddIn
  deriving DecidableEq, Repr

/-- Length validity for one `.Lc0_loop` round. -/
def C0CombRoundIn.Valid (rd : C0CombRoundIn) : Prop :=
  rd.B.length = 8 ∧ rd.F'.length = 8 ∧ rd.Eneg.length = 8 ∧
  rd.maddHi.Valid ∧ rd.maddLo.Valid

/-- One Phase 4 SafeGCD round input `(u, v)` from Core 2 and next `e` from Core 1. -/
structure C0SgRoundIn where
  u     : BitVec 32
  v     : BitVec 32
  eNext : List (BitVec 32)
  deriving DecidableEq, Repr

/-- Length validity for one SafeGCD round input. -/
def C0SgRoundIn.Valid (sg : C0SgRoundIn) : Prop :=
  sg.eNext.length = 8

/-- Complete input stream observed by Core 0 across Phases 1–5. -/
structure C0RunInputs where
  scalarR    : List (BitVec 32)
  idx21      : Fin 32
  ypx21      : List (BitVec 32)
  maddLo21   : C0MaddIn
  combRounds : List C0CombRoundIn
  e0         : List (BitVec 32)
  sgRounds   : List C0SgRoundIn
  zInv       : List (BitVec 32)
  deriving DecidableEq, Repr

/-- Validity of `C0RunInputs` (8-word field elements, 21 comb rounds, 20 SafeGCD rounds). -/
def C0RunInputs.Valid (inp : C0RunInputs) : Prop :=
  inp.scalarR.length = 8 ∧
  inp.ypx21.length = 8 ∧
  inp.maddLo21.Valid ∧
  inp.combRounds.length = 21 ∧
  (∀ rd ∈ inp.combRounds, rd.Valid) ∧
  inp.e0.length = 8 ∧
  inp.sgRounds.length = 20 ∧
  (∀ sg ∈ inp.sgRounds, sg.Valid) ∧
  inp.zInv.length = 8

/-- Constant `2` in 8-limb little-endian representation (`[2, 0, 0, 0, 0, 0, 0, 0]`). -/
def c0TwoWords : List (BitVec 32) :=
  [2#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]

/-- Constant `0` in 8-limb little-endian representation. -/
def c0ZeroWords : List (BitVec 32) :=
  List.replicate 8 0#32

/-- Pure functional `c0_madd` state update `X ↦ X'`. -/
def c0MaddEval (h : Fin 2) (m : C0MaddIn) (X : List (BitVec 32)) : List (BitVec 32) :=
  let U0 := if m.neg then pfAdd8 X m.Y else pfSub8 m.Y X
  let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 h m.idx))
  let E := if m.neg then pfAdd8 M0 m.M1 else pfSub8 m.M1 M0
  reduce512_8 (win4Mul16 m.F E)

/-- Exact IO trace of `c0_madd` evaluated from `X` and `m : C0MaddIn`. -/
def c0MaddInTr (h : Fin 2) (m : C0MaddIn) (X : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  let U0 := if m.neg then pfAdd8 X m.Y else pfSub8 m.Y X
  let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 h m.idx))
  let E := if m.neg then pfAdd8 M0 m.M1 else pfSub8 m.M1 M0
  c0MaddTr h m.idx m.neg X m.Y M0 m.M1 E m.F

/-- Pure functional `.Lc0_loop` one-round update `X ↦ X_lo`. -/
def c0CombRoundEval (rd : C0CombRoundIn) (_X : List (BitVec 32)) : List (BitVec 32) :=
  let Xdbl := reduce512_8 (win4Mul16 rd.Eneg rd.F')
  let Xhi := c0MaddEval ⟨1, by decide⟩ rd.maddHi Xdbl
  c0MaddEval ⟨0, by decide⟩ rd.maddLo Xhi

/-- Pure functional `.Lc0_loop` multi-round state evolution. -/
def c0CombLoopEval : List C0CombRoundIn → List (BitVec 32) → List (BitVec 32)
  | [], X => X
  | rd :: rest, X => c0CombLoopEval rest (c0CombRoundEval rd X)

/-- Pure functional Phase 4 SafeGCD `d` state evolution across `sgRounds`. -/
def c0SgLoopEval : List C0SgRoundIn → List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | [], d, _ => d
  | sg :: rest, d, e =>
    let d' := sgUpdateDeBv sg.u sg.v d e
    match rest with
    | [] => d'
    | _ :: _ => c0SgLoopEval rest d' sg.eNext

/-- Phase 2a `E21 = ypx21 - tbl_ymx[1, idx21]`. -/
def c0InitE21 (inp : C0RunInputs) : List (BitVec 32) :=
  pfSub8 inp.ypx21 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21)

/-- Phase 2a `X_init = 2 * E21`. -/
def c0InitX (inp : C0RunInputs) : List (BitVec 32) :=
  reduce512_8 (win4Mul16 c0TwoWords (c0InitE21 inp))

/-- Phase 2b `X_21 = madd_lo(X_init)`. -/
def c0AfterJ21X (inp : C0RunInputs) : List (BitVec 32) :=
  c0MaddEval ⟨0, by decide⟩ inp.maddLo21 (c0InitX inp)

/-- Phase 3 final projective `X` after all 21 comb rounds. -/
def c0FinalX (inp : C0RunInputs) : List (BitVec 32) :=
  c0CombLoopEval inp.combRounds (c0AfterJ21X inp)

/-- Phase 4 final SafeGCD `d_20` pushed to Core 2 (`x18`). -/
def c0FinalD (inp : C0RunInputs) : List (BitVec 32) :=
  c0SgLoopEval inp.sgRounds c0ZeroWords inp.e0

/-- Phase 5 final affine `x = X_final * z_inv` pushed to Core 2 (`x18`). -/
def c0FinalAffX (inp : C0RunInputs) : List (BitVec 32) :=
  reduce512_8 (win4Mul16 (c0FinalX inp) inp.zInv)

/-! ## 2. Exact Full-Program IO Trace (`c0FullTr`) -/

/-- Exact IO trace of `_start` + Phase 1 + Phase 2a + Phase 2b (`0x0000..0x06c6`). -/
def c0PreLoopTr (inp : C0RunInputs) : List (BitVec 32 × BioIoOp) :=
  let ymx21 := coreTblWords 0 ⟨1, by decide⟩ inp.idx21
  let E21 := c0InitE21 inp
  let Xinit := c0InitX inp
  [(0x0#32, .pure), (0x4#32, .pure),
   (0x698#32, .pure), (0x69a#32, .pure), (0x69c#32, .pure)] ++
  c0PopX16Tr inp.scalarR ++
  [(0x69e#32, .pure)] ++
  c0PushX18Tr inp.scalarR ++
  [(0x6a0#32, .pure), (0x6a4#32, .pure)] ++
  c0WaitEvTr 64#32 ++
  [(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ inp.idx21 false)),
   (0x6a8#32, .pure)] ++
  c0TblA2Tr ++
  [(0x6aa#32, .pure), (0x6ac#32, .pure), (0x6ae#32, .pure)] ++
  feSubBaFifoTr 1 0 ymx21 inp.ypx21 ++
  [(0x6b0#32, .pure)] ++
  c0PushX18Tr E21 ++
  [(0x6b2#32, .pure), (0x6b4#32, .evSet 1#24), (0x6b6#32, .pure), (0x6b8#32, .pure)] ++
  c0Zero8Tr ++
  [(0x6ba#32, .pure), (0x6bc#32, .pure), (0x6be#32, .pure)] ++
  c0Mul032Tr ++
  [(0x6c0#32, .pure)] ++
  c0MaddInTr ⟨0, by decide⟩ inp.maddLo21 Xinit ++
  [(0x6c2#32, .pure), (0x6c4#32, .pure)]

/-- Exact IO trace of one `.Lc0_loop` iteration (`0x6c6..0x71c`). -/
def c0CombRoundTr (rd : C0CombRoundIn) (X : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  let A := reduce512_8 (win4Mul16 X X)
  let Gneg := pfSub8 rd.B A
  let Xdbl := reduce512_8 (win4Mul16 rd.Eneg rd.F')
  let Xhi := c0MaddEval ⟨1, by decide⟩ rd.maddHi Xdbl
  c0PtDblTr X A rd.B Gneg rd.F' rd.Eneg ++
  [(0x710#32, .pure)] ++
  c0MaddInTr ⟨1, by decide⟩ rd.maddHi Xdbl ++
  [(0x712#32, .pure)] ++
  c0MaddInTr ⟨0, by decide⟩ rd.maddLo Xhi ++
  [(0x714#32, .pure), (0x716#32, .pure), (0x718#32, .pure), (0x71a#32, .pure)]

/-- Exact IO trace of `.Lc0_loop` over `rounds`. -/
def c0CombLoopTr : List C0CombRoundIn → List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | [], _ => []
  | rd :: rest, X => c0CombRoundTr rd X ++ c0CombLoopTr rest (c0CombRoundEval rd X)

/-- Exact IO trace of one `.Lc0_sg_loop` push of `d` to FIFO1 (`0x744..0x74e`). -/
def c0SgPushX17Tr (ws : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  (ws.map fun w => [(0x744#32, .pure), (0x746#32, .fifoPush 1 w), (0x748#32, .pure),
    (0x74a#32, .pure), (0x74c#32, .pure)]).flatten

/-- Exact IO trace of `.Lc0_sg_loop` over `sgRounds`. -/
def c0SgLoopTr :
    List C0SgRoundIn → List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | [], _, _ => []
  | sg :: rest, d, e =>
    let d' := sgUpdateDeBv sg.u sg.v d e
    let head :=
      [(0x72a#32, .pure), (0x72c#32, .evSet 16#24),
       (0x72e#32, .fifoPop 0 sg.u), (0x730#32, .fifoPop 0 sg.v),
       (0x732#32, .pure), (0x734#32, .pure), (0x736#32, .pure), (0x738#32, .pure)] ++
      sgDeTr (sgDeBase 0) ++
      [(0x73a#32, .pure), (0x73c#32, .pure), (0x73e#32, .pure), (0x740#32, .pure)]
    match rest with
    | [] => head
    | _ :: _ =>
      head ++
      [(0x742#32, .pure)] ++
      c0SgPushX17Tr d' ++
      [(0x74e#32, .pure), (0x750#32, .pure)] ++
      c0PopX16Tr sg.eNext ++
      [(0x752#32, .pure)] ++
      c0SgLoopTr rest d' sg.eNext

/-- Exact IO trace of Phase 4 + Phase 5 through intentional halt (`0x71c..0x762`). -/
def c0PostLoopTr (inp : C0RunInputs) : List (BitVec 32 × BioIoOp) :=
  [(0x71c#32, .pure), (0x71e#32, .pure), (0x720#32, .pure)] ++
  c0Zero8Tr ++
  [(0x722#32, .pure), (0x724#32, .pure)] ++
  c0PopX16Tr inp.e0 ++
  [(0x726#32, .pure), (0x728#32, .pure)] ++
  c0SgLoopTr inp.sgRounds c0ZeroWords inp.e0 ++
  [(0x754#32, .pure)] ++
  c0PushX18Tr (c0FinalD inp) ++
  [(0x756#32, .pure), (0x758#32, .pure), (0x75a#32, .pure)] ++
  c0PopX16Tr inp.zInv ++
  [(0x75c#32, .pure)] ++
  c0Mul032Tr ++
  [(0x75e#32, .pure)] ++
  c0PushX18Tr (c0FinalAffX inp) ++
  [(0x760#32, .pure)] ++
  c0WaitEv2Tr ++
  [(0x762#32, .halt)]

/-- Complete Core 0 IO trace from reset (`pc = 0x0`) to halt (`pc = 0x762`). -/
def c0FullTr (inp : C0RunInputs) : List (BitVec 32 × BioIoOp) :=
  c0PreLoopTr inp ++
  c0CombLoopTr inp.combRounds (c0AfterJ21X inp) ++
  c0PostLoopTr inp

/-! ## 3. Exact PicoRV32 RTL-Cycle Model (Decoded Directly from Linked RV32IMC Bytes) -/

/-- RV32IMC+Zmmul instruction class decoded directly from Core 0's linked halfwords. -/
inductive C0InsnClass where
  | alu | load | store | mul | jal | jalr | branch | halt
  deriving DecidableEq, Repr

/-- Exact instruction byte size (`2` or `4`) at `pc` in `ed25519_4core_c0`. -/
def c0InsnSizeAt (pc : BitVec 32) : BitVec 32 :=
  let lo := coreHwAt 0 (pc.toNat / 2)
  if lo.extractLsb' 0 2 == 3#2 then 4#32 else 2#32

/-- Pure RV32IMC+Zmmul opcode classifier directly on Core 0's linked bytes (`coreHwAt 0`). -/
def c0ClassifyPc (pc : BitVec 32) : C0InsnClass :=
  let idx := pc.toNat / 2
  let lo := coreHwAt 0 idx
  if lo == 0#16 then .halt
  else
    let q := lo.extractLsb' 0 2
    if q == 3#2 then
      let hi := coreHwAt 0 (idx + 1)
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
def c0InsnPicoCyc (cls : C0InsnClass) (taken : Bool) : Nat :=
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
def c0PcsPicoCyc : List (BitVec 32) → BitVec 32 → Nat
  | [], _ => 0
  | [pc], endPc => c0InsnPicoCyc (c0ClassifyPc pc) (endPc != pc + c0InsnSizeAt pc)
  | pc :: nxt :: rest, endPc =>
    c0InsnPicoCyc (c0ClassifyPc pc) (nxt != pc + c0InsnSizeAt pc) +
      c0PcsPicoCyc (nxt :: rest) endPc

theorem c0PcsPicoCyc_append (xs ys : List (BitVec 32)) (endPc : BitVec 32) :
    c0PcsPicoCyc (xs ++ ys) endPc =
      match ys with
      | [] => c0PcsPicoCyc xs endPc
      | y :: _ => c0PcsPicoCyc xs y + c0PcsPicoCyc ys endPc := by
  induction xs with
  | nil =>
    cases ys <;> simp [c0PcsPicoCyc]
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => simp [c0PcsPicoCyc]
      | cons y ys' => simp [c0PcsPicoCyc]
    | cons x2 rest2 =>
      cases ys with
      | nil => simp [c0PcsPicoCyc]
      | cons y ys' =>
        simp only [List.cons_append, c0PcsPicoCyc]
        rw [← List.cons_append, ih, Nat.add_assoc]

theorem c0PcsPicoCyc_append_cons (xs : List (BitVec 32)) (y : BitVec 32)
    (ys : List (BitVec 32)) (endPc : BitVec 32) :
    c0PcsPicoCyc (xs ++ y :: ys) endPc =
      c0PcsPicoCyc xs y + c0PcsPicoCyc (y :: ys) endPc :=
  c0PcsPicoCyc_append xs (y :: ys) endPc

/-- Exact dispatch-cycle equality of `c0_addsub_ct` (`26 == 26` cyc across both branches)
at both call sites (`0x666` and `0x674`). -/
theorem c0_addsub_ct_dispatch_cyc_eq (callPc : BitVec 32)
    (hcall : callPc = 0x666#32 ∨ callPc = 0x674#32) :
    c0PcsPicoCyc [callPc, 0x64c#32, 0x650#32, 0x652#32] 0x14#32 = 26 ∧
    c0PcsPicoCyc [callPc, 0x64c#32, 0x654#32] 0x88#32 = 26 := by
  rcases hcall with rfl | rfl <;> decide

/-- Exact body-cycle equality of `fe_sub_ba_fifo` and `fe_add_fifo` (`455 == 455` cyc). -/
theorem c0_addsub_ct_body_cyc_eq (loc rem : List (BitVec 32)) (retPc : BitVec 32)
    (hl : loc.length = 8) (hr : rem.length = 8) :
    c0PcsPicoCyc ((feSubBaFifoTr 1 0 loc rem).map Prod.fst) retPc = 455 ∧
    c0PcsPicoCyc ((feAddFifoTr 1 0 loc rem).map Prod.fst) retPc = 455 := by
  rw [feSubBaFifoTr_pcs 1 0 loc rem hl hr, feAddFifoTr_pcs 1 0 loc rem hl hr]
  have h1 : ∀ r : BitVec 32,
      c0PcsPicoCyc ((feSubBaFifoTr 1 0 c0ZeroWords c0ZeroWords).map Prod.fst) r = 455 := by
    intro r
    have hsplit : (feSubBaFifoTr 1 0 c0ZeroWords c0ZeroWords).map Prod.fst =
        ((feSubBaFifoTr 1 0 c0ZeroWords c0ZeroWords).map Prod.fst).dropLast ++ [0x84#32] := by
      decide +kernel
    rw [hsplit, c0PcsPicoCyc_append]
    dsimp only
    have hpre : c0PcsPicoCyc
        (((feSubBaFifoTr 1 0 c0ZeroWords c0ZeroWords).map Prod.fst).dropLast) 0x84#32 = 449 := by
      decide +kernel
    have hret : c0PcsPicoCyc [0x84#32] r = 6 := by
      dsimp only [c0PcsPicoCyc]
      have hc : c0ClassifyPc 0x84#32 = .jalr := by decide +kernel
      rw [hc]
      rfl
    omega
  have h2 : ∀ r : BitVec 32,
      c0PcsPicoCyc ((feAddFifoTr 1 0 c0ZeroWords c0ZeroWords).map Prod.fst) r = 455 := by
    intro r
    have hsplit : (feAddFifoTr 1 0 c0ZeroWords c0ZeroWords).map Prod.fst =
        ((feAddFifoTr 1 0 c0ZeroWords c0ZeroWords).map Prod.fst).dropLast ++ [0x84#32] := by
      decide +kernel
    rw [hsplit, c0PcsPicoCyc_append]
    dsimp only
    have hpre : c0PcsPicoCyc
        (((feAddFifoTr 1 0 c0ZeroWords c0ZeroWords).map Prod.fst).dropLast) 0x84#32 = 449 := by
      decide +kernel
    have hret : c0PcsPicoCyc [0x84#32] r = 6 := by
      dsimp only [c0PcsPicoCyc]
      have hc : c0ClassifyPc 0x84#32 = .jalr := by decide +kernel
      rw [hc]
      rfl
    omega
  exact ⟨h1 retPc, h2 retPc⟩

/-- **Exact PicoRV32 RTL-Cycle Balance of `c0_addsub_ct` (`455 + 26 == 481` cyc):**
Both `neg = false` (`fe_sub_ba_fifo`) and `neg = true` (`fe_add_fifo`) take identically
`26 + 455 = 481` cycles at both `c0_madd` call sites (`0x666` and `0x674`). -/
theorem c0_addsub_ct_total_cyc_eq (callPc retPc : BitVec 32)
    (hcall : callPc = 0x666#32 ∨ callPc = 0x674#32)
    (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    c0PcsPicoCyc (callPc :: (c0AddSubCtTr neg loc rem).map Prod.fst) retPc = 481 := by
  have ⟨hdF, hdT⟩ := c0_addsub_ct_dispatch_cyc_eq callPc hcall
  have ⟨hbF, hbT⟩ := c0_addsub_ct_body_cyc_eq loc rem retPc hl hr
  have hSubHd : ∃ tl, (feSubBaFifoTr 1 0 loc rem).map Prod.fst = 0x14#32 :: tl := by
    rw [feSubBaFifoTr_pcs 1 0 loc rem hl hr]
    exact ⟨_, rfl⟩
  have hAddHd : ∃ tl, (feAddFifoTr 1 0 loc rem).map Prod.fst = 0x88#32 :: tl := by
    rw [feAddFifoTr_pcs 1 0 loc rem hl hr]
    exact ⟨_, rfl⟩
  cases neg with
  | false =>
    rcases hSubHd with ⟨tl, htl⟩
    have hEq : callPc :: (c0AddSubCtTr false loc rem).map Prod.fst =
        [callPc, 0x64c#32, 0x650#32, 0x652#32] ++ (feSubBaFifoTr 1 0 loc rem).map Prod.fst := by
      simp [c0AddSubCtTr]
    rw [hEq, c0PcsPicoCyc_append, htl]
    dsimp only
    rw [hdF, ← htl, hbF]
  | true =>
    rcases hAddHd with ⟨tl, htl⟩
    have hEq : callPc :: (c0AddSubCtTr true loc rem).map Prod.fst =
        [callPc, 0x64c#32, 0x654#32] ++ (feAddFifoTr 1 0 loc rem).map Prod.fst := by
      simp [c0AddSubCtTr]
    rw [hEq, c0PcsPicoCyc_append, htl]
    dsimp only
    rw [hdT, ← htl, hbT]

/-! ## 4. Communication-Trace, Cycle-Balance, Outside-`c0_addsub_ct` PC & Data-Address CT -/

/-- Project `tr` to all PCs outside `c0_addsub_ct` calls (`c0MaddTr` calls replace the two
`c0_addsub_ct` branches with their call sites `0x666`, `0x674`). -/
def c0OutsideAddSubCtPcs (tr : List (BitVec 32 × BioIoOp)) : List (BitVec 32) :=
  (tr.map Prod.fst).filter fun pc =>
    !(0x14 ≤ pc.toNat && pc.toNat < 0xec) && !(0x64c ≤ pc.toNat && pc.toNat < 0x656)

theorem c0OutsideAddSubCtPcs_append (t1 t2 : List (BitVec 32 × BioIoOp)) :
    c0OutsideAddSubCtPcs (t1 ++ t2) = c0OutsideAddSubCtPcs t1 ++ c0OutsideAddSubCtPcs t2 := by
  simp [c0OutsideAddSubCtPcs]

theorem c0AddSubCtTr_outsidePcs_nil (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    c0OutsideAddSubCtPcs (c0AddSubCtTr neg loc rem) = [] := by
  have hsub : c0OutsideAddSubCtPcs (feSubBaFifoTr 1 0 loc rem) = [] := by
    unfold c0OutsideAddSubCtPcs
    rw [feSubBaFifoTr_pcs 1 0 loc rem hl hr]
    decide
  have hadd : c0OutsideAddSubCtPcs (feAddFifoTr 1 0 loc rem) = [] := by
    unfold c0OutsideAddSubCtPcs
    rw [feAddFifoTr_pcs 1 0 loc rem hl hr]
    decide
  cases neg with
  | false =>
    simp only [c0AddSubCtTr, Bool.false_eq_true, ↓reduceIte, c0OutsideAddSubCtPcs_append, hsub,
      List.append_nil]
    decide
  | true =>
    simp only [c0AddSubCtTr, ↓reduceIte, c0OutsideAddSubCtPcs_append, hadd, List.append_nil]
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

private theorem c0MaddEval_len (h : Fin 2) (m : C0MaddIn) (X : List (BitVec 32))
    (hm : m.Valid) (hX : X.length = 8) :
    (c0MaddEval h m X).length = 8 := by
  let U0 := if m.neg then pfAdd8 X m.Y else pfSub8 m.Y X
  have hU : U0.length = 8 := by
    dsimp only [U0]
    cases m.neg
    · exact pfSub8_len m.Y X hm.1 hX
    · exact pfAdd8_len X m.Y hX hm.1
  let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 h m.idx))
  have hM0 : M0.length = 8 :=
    reduce512_8_win4Mul16_len U0 (coreTblWords 0 h m.idx) hU (coreTblWords_len 0 h m.idx rfl)
  let E := if m.neg then pfAdd8 M0 m.M1 else pfSub8 m.M1 M0
  have hE : E.length = 8 := by
    dsimp only [E]
    cases m.neg
    · exact pfSub8_len m.M1 M0 hm.2.1 hM0
    · exact pfAdd8_len M0 m.M1 hM0 hm.2.1
  exact reduce512_8_win4Mul16_len m.F E hm.2.2 hE

private theorem c0CombRoundEval_len (rd : C0CombRoundIn) (X : List (BitVec 32))
    (hrd : rd.Valid) :
    (c0CombRoundEval rd X).length = 8 := by
  have hDbl := reduce512_8_win4Mul16_len rd.Eneg rd.F' hrd.2.2.1 hrd.2.1
  have hHi := c0MaddEval_len ⟨1, by decide⟩ rd.maddHi _ hrd.2.2.2.1 hDbl
  exact c0MaddEval_len ⟨0, by decide⟩ rd.maddLo _ hrd.2.2.2.2 hHi

private theorem c0CombLoopEval_len (rs : List C0CombRoundIn) (X : List (BitVec 32))
    (hX : X.length = 8) (hrs : ∀ rd ∈ rs, rd.Valid) :
    (c0CombLoopEval rs X).length = 8 := by
  induction rs generalizing X with
  | nil => exact hX
  | cons rd rest ih =>
    exact ih _ (c0CombRoundEval_len rd X (hrs rd List.mem_cons_self))
      (fun r hr => hrs r (List.mem_cons_of_mem _ hr))

private theorem c0SgLoopEval_len (sgs : List C0SgRoundIn) (d e : List (BitVec 32))
    (hd : d.length = 8) (he : e.length = 8) (hsgs : ∀ sg ∈ sgs, sg.Valid) :
    (c0SgLoopEval sgs d e).length = 8 := by
  induction sgs generalizing d e with
  | nil => exact hd
  | cons sg rest ih =>
    have hd' : (sgUpdateDeBv sg.u sg.v d e).length = 8 := sgUpdateDeBv_len sg.u sg.v d e hd he
    cases rest with
    | nil => exact hd'
    | cons sg2 rest2 =>
      exact ih _ _ hd' (hsgs sg List.mem_cons_self)
        (fun s hs => hsgs s (List.mem_cons_of_mem _ hs))

private theorem c0MaddInTr_commEvents (h : Fin 2) (m : C0MaddIn) (X : List (BitVec 32))
    (hm : m.Valid) (hX : X.length = 8) :
    c0CommTrace (c0MaddInTr h m X) =
      c0CommTrace (c0MaddTr h ⟨0, by decide⟩ false c0ZeroWords c0ZeroWords
        c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords) := by
  let U0 := if m.neg then pfAdd8 X m.Y else pfSub8 m.Y X
  have hU : U0.length = 8 := by
    dsimp only [U0]
    cases m.neg
    · exact pfSub8_len m.Y X hm.1 hX
    · exact pfAdd8_len X m.Y hX hm.1
  let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 h m.idx))
  have hM0 : M0.length = 8 :=
    reduce512_8_win4Mul16_len U0 (coreTblWords 0 h m.idx) hU (coreTblWords_len 0 h m.idx rfl)
  let E := if m.neg then pfAdd8 M0 m.M1 else pfSub8 m.M1 M0
  have hE : E.length = 8 := by
    dsimp only [E]
    cases m.neg
    · exact pfSub8_len m.M1 M0 hm.2.1 hM0
    · exact pfAdd8_len M0 m.M1 hM0 hm.2.1
  exact c0MaddTr_commEvents h m.idx m.neg X m.Y M0 m.M1 E m.F hX hm.1 hM0 hm.2.1 hE hm.2.2

private theorem c0MaddTr_outsidePcs (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (X Y M0 M1 E F : List (BitVec 32))
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8)
    (hM1 : M1.length = 8) (hE : E.length = 8) (hF : F.length = 8) :
    c0OutsideAddSubCtPcs (c0MaddTr h idx neg X Y M0 M1 E F) =
      c0OutsideAddSubCtPcs (c0MaddTr h ⟨0, by decide⟩ false
        c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords) := by
  have hEmap : (E.map fun w => [(0x680#32, BioIoOp.pure), (0x682#32, .fifoPush 0 w),
      (0x684#32, .pure), (0x686#32, .pure), (0x688#32, .pure)]).flatten.map Prod.fst =
      (c0ZeroWords.map fun w => [(0x680#32, BioIoOp.pure), (0x682#32, .fifoPush 0 w),
      (0x684#32, .pure), (0x686#32, .pure), (0x688#32, .pure)]).flatten.map Prod.fst := by
    rcases E with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hE
    rfl
  have hFpcs : (feMulAFifoTr 0 F).map Prod.fst = (feMulAFifoTr 0 c0ZeroWords).map Prod.fst :=
    feMulAFifoTr_pcs 0 F hF
  have hrep : c0ZeroWords.length = 8 := rfl
  simp only [c0MaddTr, c0OutsideAddSubCtPcs_append,
    c0AddSubCtTr_outsidePcs_nil neg X Y hX hY,
    c0AddSubCtTr_outsidePcs_nil neg M0 M1 hM0 hM1,
    c0AddSubCtTr_outsidePcs_nil false c0ZeroWords c0ZeroWords hrep hrep]
  unfold c0OutsideAddSubCtPcs
  simp only [hFpcs]
  split
  · simp only [List.map_append, List.map_cons, hEmap]
  · rfl

private theorem c0MaddTr_picoCyc (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (X Y M0 M1 E F : List (BitVec 32)) (retPc : BitVec 32)
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8)
    (hM1 : M1.length = 8) (hE : E.length = 8) (hF : F.length = 8) :
    c0PcsPicoCyc ((c0MaddTr h idx neg X Y M0 M1 E F).map Prod.fst) retPc =
      c0PcsPicoCyc ((c0MaddTr h ⟨0, by decide⟩ false
        c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords).map Prod.fst)
        retPc := by
  have hEmap : (E.map fun w => [(0x680#32, BioIoOp.pure), (0x682#32, .fifoPush 0 w),
      (0x684#32, .pure), (0x686#32, .pure), (0x688#32, .pure)]).flatten.map Prod.fst =
      (c0ZeroWords.map fun w => [(0x680#32, BioIoOp.pure), (0x682#32, .fifoPush 0 w),
      (0x684#32, .pure), (0x686#32, .pure), (0x688#32, .pure)]).flatten.map Prod.fst := by
    rcases E with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hE
    rfl
  have hFpcs : (feMulAFifoTr 0 F).map Prod.fst = (feMulAFifoTr 0 c0ZeroWords).map Prod.fst :=
    feMulAFifoTr_pcs 0 F hF
  have hSplit : ∀ (idx' : Fin 32) (neg' : Bool) (X' Y' M0' M1' E' F' : List (BitVec 32)),
      X'.length = 8 → Y'.length = 8 → M0'.length = 8 → M1'.length = 8 →
      E'.length = 8 → F'.length = 8 →
      let tail :=
        (([(0x676#32, .pure), (0x678#32, .pure), (0x67c#32, .pure)] ++
          (if h.val = 1 then
            (0x67e#32, .pure) ::
            (E'.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
              (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
            [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
           else []) ++
          [(0x68e#32, .pure)] ++ c0WaitEv2Tr ++
          [(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
          feMulAFifoTr 0 F') : List (BitVec 32 × BioIoOp)).map Prod.fst
      c0PcsPicoCyc ((c0MaddTr h idx' neg' X' Y' M0' M1' E' F').map Prod.fst) retPc =
        c0PcsPicoCyc ([0x656#32, 0x658#32, 0x65c#32] ++ (c0WaitEvTr 64#32).map Prod.fst ++
          [0x65e#32, 0x660#32, 0x662#32, 0x664#32]) 0x666#32 +
        481 +
        c0PcsPicoCyc ([0x668#32, 0x66a#32] ++ c0TblA2Tr.map Prod.fst ++
          [0x66c#32, 0x66e#32] ++ (feMulTr 0).map Prod.fst ++ [0x670#32, 0x672#32]) 0x674#32 +
        481 +
        c0PcsPicoCyc tail retPc := by
    intro idx' neg' X' Y' M0' M1' E' F' hX' hY' hM0' hM1' hE' hF'
    dsimp only
    have hPcsEq : (c0MaddTr h idx' neg' X' Y' M0' M1' E' F').map Prod.fst =
        ([0x656#32, 0x658#32, 0x65c#32] ++ (c0WaitEvTr 64#32).map Prod.fst ++
          [0x65e#32, 0x660#32, 0x662#32, 0x664#32]) ++
        (0x666#32 :: (c0AddSubCtTr neg' X' Y').map Prod.fst) ++
        ([0x668#32, 0x66a#32] ++ c0TblA2Tr.map Prod.fst ++
          [0x66c#32, 0x66e#32] ++ (feMulTr 0).map Prod.fst ++ [0x670#32, 0x672#32]) ++
        (0x674#32 :: (c0AddSubCtTr neg' M0' M1').map Prod.fst) ++
        (([(0x676#32, .pure), (0x678#32, .pure), (0x67c#32, .pure)] ++
          (if h.val = 1 then
            (0x67e#32, .pure) ::
            (E'.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
              (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
            [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
           else []) ++
          [(0x68e#32, .pure)] ++ c0WaitEv2Tr ++
          [(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
          feMulAFifoTr 0 F') : List (BitVec 32 × BioIoOp)).map Prod.fst := by
      simp only [c0MaddTr, List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append]
    have hTailHd : ∃ tl,
        (([(0x676#32, .pure), (0x678#32, .pure), (0x67c#32, .pure)] ++
          (if h.val = 1 then
            (0x67e#32, .pure) ::
            (E'.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
              (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
            [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
           else []) ++
          [(0x68e#32, .pure)] ++ c0WaitEv2Tr ++
          [(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
          feMulAFifoTr 0 F') : List (BitVec 32 × BioIoOp)).map Prod.fst = 0x676#32 :: tl := by
      simp only [List.map_append, List.map_cons, List.cons_append]
      exact ⟨_, rfl⟩
    rcases hTailHd with ⟨ttl, httl⟩
    have hMidHd : ∃ tl,
        ([0x668#32, 0x66a#32] ++ c0TblA2Tr.map Prod.fst ++
          [0x66c#32, 0x66e#32] ++ (feMulTr 0).map Prod.fst ++ [0x670#32, 0x672#32]) =
          0x668#32 :: tl := by
      simp only [List.cons_append]
      exact ⟨_, rfl⟩
    rcases hMidHd with ⟨mtl, hmtl⟩
    rw [hPcsEq, httl, c0PcsPicoCyc_append_cons, c0PcsPicoCyc_append_cons, hmtl,
      c0PcsPicoCyc_append_cons, c0PcsPicoCyc_append_cons, ← httl, ← hmtl]
    have h1 := c0_addsub_ct_total_cyc_eq 0x666#32 0x668#32 (.inl rfl) neg' X' Y' hX' hY'
    have h2 := c0_addsub_ct_total_cyc_eq 0x674#32 0x676#32 (.inr rfl) neg' M0' M1' hM0' hM1'
    rw [h1, h2]
  rw [hSplit idx neg X Y M0 M1 E F hX hY hM0 hM1 hE hF,
      hSplit ⟨0, by decide⟩ false c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords
        c0ZeroWords c0ZeroWords rfl rfl rfl rfl rfl rfl]
  have hTailEq :
      (([(0x676#32, .pure), (0x678#32, .pure), (0x67c#32, .pure)] ++
        (if h.val = 1 then
          (0x67e#32, .pure) ::
          (E.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
            (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
          [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
         else []) ++
        [(0x68e#32, .pure)] ++ c0WaitEv2Tr ++
        [(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
        feMulAFifoTr 0 F) : List (BitVec 32 × BioIoOp)).map Prod.fst =
      (([(0x676#32, .pure), (0x678#32, .pure), (0x67c#32, .pure)] ++
        (if h.val = 1 then
          (0x67e#32, .pure) ::
          (c0ZeroWords.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w),
            (0x684#32, .pure), (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
          [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
         else []) ++
        [(0x68e#32, .pure)] ++ c0WaitEv2Tr ++
        [(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
        feMulAFifoTr 0 c0ZeroWords) : List (BitVec 32 × BioIoOp)).map Prod.fst := by
    simp only [List.map_append, List.map_cons, hFpcs]
    split
    · simp only [List.map_append, List.map_cons, hEmap]
    · rfl
  rw [hTailEq]

private theorem c0CombLoopTr_ct (rs : List C0CombRoundIn) (X : List (BitVec 32))
    (hX : X.length = 8) (hrs : ∀ rd ∈ rs, rd.Valid) :
    let zRd : C0CombRoundIn :=
      { B := c0ZeroWords, F' := c0ZeroWords, Eneg := c0ZeroWords
        maddHi := ⟨⟨0, by decide⟩, false, c0ZeroWords, c0ZeroWords, c0ZeroWords⟩
        maddLo := ⟨⟨0, by decide⟩, false, c0ZeroWords, c0ZeroWords, c0ZeroWords⟩ }
    let ref := c0CombLoopTr (List.replicate rs.length zRd) c0ZeroWords
    c0CommTrace (c0CombLoopTr rs X) = c0CommTrace ref ∧
    c0OutsideAddSubCtPcs (c0CombLoopTr rs X) = c0OutsideAddSubCtPcs ref ∧
    (∀ retPc : BitVec 32,
      c0PcsPicoCyc ((c0CombLoopTr rs X).map Prod.fst) retPc =
        c0PcsPicoCyc (ref.map Prod.fst) retPc) ∧
    (rs ≠ [] → ∃ tl, (c0CombLoopTr rs X).map Prod.fst = 0x6c6#32 :: tl) := by
  let zRd : C0CombRoundIn :=
    { B := c0ZeroWords, F' := c0ZeroWords, Eneg := c0ZeroWords
      maddHi := ⟨⟨0, by decide⟩, false, c0ZeroWords, c0ZeroWords, c0ZeroWords⟩
      maddLo := ⟨⟨0, by decide⟩, false, c0ZeroWords, c0ZeroWords, c0ZeroWords⟩ }
  have hzValid : zRd.Valid := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have hOne : ∀ (rd : C0CombRoundIn) (Xv : List (BitVec 32)), rd.Valid → Xv.length = 8 →
      c0CommTrace (c0CombRoundTr rd Xv) = c0CommTrace (c0CombRoundTr zRd c0ZeroWords) ∧
      c0OutsideAddSubCtPcs (c0CombRoundTr rd Xv) =
        c0OutsideAddSubCtPcs (c0CombRoundTr zRd c0ZeroWords) ∧
      (∀ retPc, c0PcsPicoCyc ((c0CombRoundTr rd Xv).map Prod.fst) retPc =
        c0PcsPicoCyc ((c0CombRoundTr zRd c0ZeroWords).map Prod.fst) retPc) ∧
      (∃ tl, (c0CombRoundTr rd Xv).map Prod.fst = 0x6c6#32 :: tl) := by
    intro rd Xv hrd hXv
    have hA := reduce512_8_win4Mul16_len Xv Xv hXv hXv
    have hG := pfSub8_len rd.B _ hrd.1 hA
    have hDbl := reduce512_8_win4Mul16_len rd.Eneg rd.F' hrd.2.2.1 hrd.2.1
    have hHi := c0MaddEval_len ⟨1, by decide⟩ rd.maddHi _ hrd.2.2.2.1 hDbl
    have hAz := reduce512_8_win4Mul16_len c0ZeroWords c0ZeroWords rfl rfl
    have hGz := pfSub8_len c0ZeroWords _ rfl hAz
    have hDblz := reduce512_8_win4Mul16_len c0ZeroWords c0ZeroWords rfl rfl
    have hHiz := c0MaddEval_len ⟨1, by decide⟩ zRd.maddHi _ hzValid.2.2.2.1 hDblz
    have hMaddCt : ∀ (h : Fin 2) (m : C0MaddIn) (Xm : List (BitVec 32)),
        m.Valid → Xm.length = 8 →
        c0CommTrace (c0MaddInTr h m Xm) =
          c0CommTrace (c0MaddTr h ⟨0, by decide⟩ false c0ZeroWords c0ZeroWords
            c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords) ∧
        c0OutsideAddSubCtPcs (c0MaddInTr h m Xm) =
          c0OutsideAddSubCtPcs (c0MaddTr h ⟨0, by decide⟩ false c0ZeroWords c0ZeroWords
            c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords) ∧
        ∀ retPc, c0PcsPicoCyc ((c0MaddInTr h m Xm).map Prod.fst) retPc =
          c0PcsPicoCyc ((c0MaddTr h ⟨0, by decide⟩ false c0ZeroWords c0ZeroWords
            c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords).map Prod.fst) retPc := by
      intro h m Xm hm hXm
      let U0 := if m.neg then pfAdd8 Xm m.Y else pfSub8 m.Y Xm
      have hU : U0.length = 8 := by
        dsimp only [U0]
        cases m.neg
        · exact pfSub8_len m.Y Xm hm.1 hXm
        · exact pfAdd8_len Xm m.Y hXm hm.1
      let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 h m.idx))
      have hM0 : M0.length = 8 :=
        reduce512_8_win4Mul16_len U0 (coreTblWords 0 h m.idx) hU (coreTblWords_len 0 h m.idx rfl)
      let E := if m.neg then pfAdd8 M0 m.M1 else pfSub8 m.M1 M0
      have hE : E.length = 8 := by
        dsimp only [E]
        cases m.neg
        · exact pfSub8_len m.M1 M0 hm.2.1 hM0
        · exact pfAdd8_len M0 m.M1 hM0 hm.2.1
      exact ⟨c0MaddTr_commEvents h m.idx m.neg Xm m.Y M0 m.M1 E m.F hXm hm.1 hM0 hm.2.1 hE hm.2.2,
        c0MaddTr_outsidePcs h m.idx m.neg Xm m.Y M0 m.M1 E m.F hXm hm.1 hM0 hm.2.1 hE hm.2.2,
        fun retPc =>
          c0MaddTr_picoCyc h m.idx m.neg Xm m.Y M0 m.M1 E m.F retPc hXm hm.1 hM0 hm.2.1 hE hm.2.2⟩
    have hMH := hMaddCt ⟨1, by decide⟩ rd.maddHi _ hrd.2.2.2.1 hDbl
    have hML := hMaddCt ⟨0, by decide⟩ rd.maddLo _ hrd.2.2.2.2 hHi
    have hMHz := hMaddCt ⟨1, by decide⟩ zRd.maddHi _ hzValid.2.2.2.1 hDblz
    have hMLz := hMaddCt ⟨0, by decide⟩ zRd.maddLo _ hzValid.2.2.2.2 hHiz
    have hDblPcs := c0PtDblTr_pcs Xv _ rd.B _ rd.F' rd.Eneg hXv hA hrd.1 hG hrd.2.1 hrd.2.2.1
    have hDblPcsZ := c0PtDblTr_pcs c0ZeroWords _ c0ZeroWords _ c0ZeroWords c0ZeroWords
      rfl hAz rfl hGz rfl rfl
    have hDblComm := c0PtDblTr_commEvents Xv _ rd.B _ rd.F' rd.Eneg
      hXv hA hrd.1 hG hrd.2.1 hrd.2.2.1
    have hDblCommZ := c0PtDblTr_commEvents c0ZeroWords _ c0ZeroWords _ c0ZeroWords c0ZeroWords
      rfl hAz rfl hGz rfl rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [c0CombRoundTr, c0CommTrace_append]
      rw [hDblComm, hMH.1, hML.1]
      dsimp only [zRd] at hMHz hMLz ⊢
      rw [hDblCommZ, hMHz.1, hMLz.1]
    · have hDblOut : c0OutsideAddSubCtPcs
            (c0PtDblTr Xv (reduce512_8 (win4Mul16 Xv Xv)) rd.B
              (pfSub8 rd.B (reduce512_8 (win4Mul16 Xv Xv))) rd.F' rd.Eneg) =
          c0OutsideAddSubCtPcs
            (c0PtDblTr c0ZeroWords (reduce512_8 (win4Mul16 c0ZeroWords c0ZeroWords)) c0ZeroWords
              (pfSub8 c0ZeroWords (reduce512_8 (win4Mul16 c0ZeroWords c0ZeroWords)))
              c0ZeroWords c0ZeroWords) := by
        unfold c0OutsideAddSubCtPcs
        rw [hDblPcs, hDblPcsZ]
      simp only [c0CombRoundTr, c0OutsideAddSubCtPcs_append]
      rw [hDblOut, hMH.2.1, hML.2.1]
      dsimp only [zRd] at hMHz hMLz ⊢
      rw [hMHz.2.1, hMLz.2.1]
    · intro retPc
      have hMHhd : ∀ h m Xm, ∃ tl, (c0MaddInTr h m Xm).map Prod.fst = 0x656#32 :: tl :=
        fun _ _ _ => ⟨_, rfl⟩
      rcases hMHhd ⟨1, by decide⟩ rd.maddHi _ with ⟨t1, ht1⟩
      rcases hMHhd ⟨0, by decide⟩ rd.maddLo _ with ⟨t2, ht2⟩
      rcases hMHhd ⟨1, by decide⟩ zRd.maddHi _ with ⟨t1z, ht1z⟩
      rcases hMHhd ⟨0, by decide⟩ zRd.maddLo _ with ⟨t2z, ht2z⟩
      simp only [c0CombRoundTr, List.map_append, List.map_cons, List.map_nil]
      rw [c0PcsPicoCyc_append_cons, ht2, c0PcsPicoCyc_append_cons, ← ht2,
        c0PcsPicoCyc_append_cons, ht1, c0PcsPicoCyc_append_cons, ← ht1,
        c0PcsPicoCyc_append_cons]
      rw [c0PcsPicoCyc_append_cons, ht2z, c0PcsPicoCyc_append_cons, ← ht2z,
        c0PcsPicoCyc_append_cons, ht1z, c0PcsPicoCyc_append_cons, ← ht1z,
        c0PcsPicoCyc_append_cons]
      rw [hDblPcs, hDblPcsZ, hMH.2.2, hMHz.2.2, hML.2.2, hMLz.2.2]
    · simp only [c0CombRoundTr, List.map_append]
      rw [hDblPcs]
      exact ⟨_, rfl⟩
  induction rs generalizing X with
  | nil => exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
  | cons rd rest ih =>
    have hrd := hrs rd List.mem_cons_self
    have hX' := c0CombRoundEval_len rd X hrd
    have h1 := hOne rd X hrd hX
    have hrest := ih _ hX' (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
    have hrefEq : ∀ (n : Nat) (Xz : List (BitVec 32)), Xz.length = 8 →
        c0CommTrace (c0CombLoopTr (List.replicate n zRd) Xz) =
          c0CommTrace (c0CombLoopTr (List.replicate n zRd) c0ZeroWords) ∧
        c0OutsideAddSubCtPcs (c0CombLoopTr (List.replicate n zRd) Xz) =
          c0OutsideAddSubCtPcs (c0CombLoopTr (List.replicate n zRd) c0ZeroWords) ∧
        (∀ retPc, c0PcsPicoCyc ((c0CombLoopTr (List.replicate n zRd) Xz).map Prod.fst) retPc =
          c0PcsPicoCyc ((c0CombLoopTr (List.replicate n zRd) c0ZeroWords).map Prod.fst) retPc) := by
      intro n
      induction n with
      | zero =>
        intro _ _
        exact ⟨rfl, rfl, fun _ => rfl⟩
      | succ k ihk =>
        intro Xz hXz
        have h1z := hOne zRd Xz hzValid hXz
        have hXz' := c0CombRoundEval_len zRd Xz hzValid
        have hZ' := c0CombRoundEval_len zRd c0ZeroWords hzValid
        have hk1 := ihk _ hXz'
        have hk2 := ihk _ hZ'
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.replicate_succ, c0CombLoopTr, c0CommTrace_append, h1z.1, hk1.1, hk2.1]
        · simp only [List.replicate_succ, c0CombLoopTr, c0OutsideAddSubCtPcs_append,
            h1z.2.1, hk1.2.1, hk2.2.1]
        · intro retPc
          simp only [List.replicate_succ, c0CombLoopTr, List.map_append]
          cases k with
          | zero =>
            simp only [List.replicate_zero, c0CombLoopTr, List.map_nil, List.append_nil]
            exact h1z.2.2.1 retPc
          | succ k' =>
            have hhd1 := (hOne zRd _ hzValid hXz').2.2.2
            have hhd2 := (hOne zRd _ hzValid hZ').2.2.2
            rcases hhd1 with ⟨tl1, htl1⟩
            rcases hhd2 with ⟨tl2, htl2⟩
            rw [c0PcsPicoCyc_append, c0PcsPicoCyc_append]
            have hL : (c0CombLoopTr (List.replicate (k' + 1) zRd) (c0CombRoundEval zRd Xz)).map
                Prod.fst = 0x6c6#32 :: (tl1 ++
                (c0CombLoopTr (List.replicate k' zRd)
                  (c0CombRoundEval zRd (c0CombRoundEval zRd Xz))).map Prod.fst) := by
              simp only [List.replicate_succ, c0CombLoopTr, List.map_append, htl1, List.cons_append]
            have hR : (c0CombLoopTr (List.replicate (k' + 1) zRd)
                (c0CombRoundEval zRd c0ZeroWords)).map Prod.fst = 0x6c6#32 :: (tl2 ++
                (c0CombLoopTr (List.replicate k' zRd)
                  (c0CombRoundEval zRd (c0CombRoundEval zRd c0ZeroWords))).map Prod.fst) := by
              simp only [List.replicate_succ, c0CombLoopTr, List.map_append, htl2, List.cons_append]
            rw [hL, hR]
            dsimp only
            rw [← hL, ← hR, h1z.2.2.1 0x6c6#32, hk1.2.2 retPc, hk2.2.2 retPc]
    have hZ' := c0CombRoundEval_len zRd c0ZeroWords hzValid
    have hrefZ := hrefEq rest.length (c0CombRoundEval zRd c0ZeroWords) hZ'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.replicate_succ, c0CombLoopTr, c0CommTrace_append]
      rw [h1.1, hrest.1, hrefZ.1]
    · simp only [List.length_cons, List.replicate_succ, c0CombLoopTr, c0OutsideAddSubCtPcs_append]
      rw [h1.2.1, hrest.2.1, hrefZ.2.1]
    · intro retPc
      cases rest with
      | nil =>
        simp only [List.length_singleton, List.replicate_succ, List.replicate_zero, c0CombLoopTr,
          List.append_nil]
        exact h1.2.2.1 retPc
      | cons rd2 rest2 =>
        have hStepL : c0CombLoopTr (rd :: rd2 :: rest2) X =
            c0CombRoundTr rd X ++ c0CombLoopTr (rd2 :: rest2) (c0CombRoundEval rd X) := rfl
        have hlen : (rd :: rd2 :: rest2).length = (rest2.length + 1) + 1 := rfl
        have hStepR : c0CombLoopTr (zRd :: List.replicate (rest2.length + 1) zRd) c0ZeroWords =
            c0CombRoundTr zRd c0ZeroWords ++
              c0CombLoopTr (List.replicate (rest2.length + 1) zRd)
                (c0CombRoundEval zRd c0ZeroWords) := rfl
        rw [hStepL, hlen, List.replicate_succ, hStepR]
        simp only [List.map_append]
        rcases hrest.2.2.2 (List.cons_ne_nil _ _) with ⟨tl1, htl1⟩
        have hhd2 := (hOne zRd _ hzValid hZ').2.2.2
        rcases hhd2 with ⟨tl2, htl2⟩
        have hR : (c0CombLoopTr (List.replicate (rest2.length + 1) zRd)
            (c0CombRoundEval zRd c0ZeroWords)).map Prod.fst = 0x6c6#32 :: (tl2 ++
            (c0CombLoopTr (List.replicate rest2.length zRd)
              (c0CombRoundEval zRd (c0CombRoundEval zRd c0ZeroWords))).map Prod.fst) := by
          simp only [List.replicate_succ, c0CombLoopTr, List.map_append, htl2, List.cons_append]
        have hrefZ' : c0PcsPicoCyc ((c0CombLoopTr (List.replicate (rest2.length + 1) zRd)
            (c0CombRoundEval zRd c0ZeroWords)).map Prod.fst) retPc =
            c0PcsPicoCyc ((c0CombLoopTr (List.replicate (rest2.length + 1) zRd)
            c0ZeroWords).map Prod.fst) retPc := hrefZ.2.2 retPc
        rw [htl1, c0PcsPicoCyc_append_cons, ← htl1, hR, c0PcsPicoCyc_append_cons, ← hR,
          h1.2.2.1 0x6c6#32, hrest.2.2.1 retPc, hrefZ']
        rfl
    · intro _
      rcases h1.2.2.2 with ⟨tl, htl⟩
      exact ⟨tl ++ (c0CombLoopTr rest (c0CombRoundEval rd X)).map Prod.fst, by
        simp only [c0CombLoopTr, List.map_append, htl, List.cons_append]⟩

private theorem c0SgPushX17Tr_ct (ws : List (BitVec 32)) (h : ws.length = 8) :
    c0CommTrace (c0SgPushX17Tr ws) = List.replicate 8 (.fifoPush 1) ∧
    (c0SgPushX17Tr ws).map Prod.fst = (c0SgPushX17Tr c0ZeroWords).map Prod.fst := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases h
  exact ⟨rfl, rfl⟩

private theorem c0SgLoopTr_ct (sgs : List C0SgRoundIn) (d e : List (BitVec 32))
    (hd : d.length = 8) (he : e.length = 8) (hsgs : ∀ sg ∈ sgs, sg.Valid) :
    let zSg : C0SgRoundIn := ⟨0#32, 0#32, c0ZeroWords⟩
    c0CommTrace (c0SgLoopTr sgs d e) =
      c0CommTrace (c0SgLoopTr (List.replicate sgs.length zSg) c0ZeroWords c0ZeroWords) ∧
    (c0SgLoopTr sgs d e).map Prod.fst =
      (c0SgLoopTr (List.replicate sgs.length zSg) c0ZeroWords c0ZeroWords).map Prod.fst := by
  let zSg : C0SgRoundIn := ⟨0#32, 0#32, c0ZeroWords⟩
  have hHd : ∀ u v : BitVec 32,
      c0CommTrace [(0x72a#32, .pure), (0x72c#32, .evSet 16#24),
        (0x72e#32, .fifoPop 0 u), (0x730#32, .fifoPop 0 v),
        (0x732#32, .pure), (0x734#32, .pure), (0x736#32, .pure), (0x738#32, .pure)] =
      [.evSet 16#24, .fifoPop 0, .fifoPop 0] ∧
      ([(0x72a#32, BioIoOp.pure), (0x72c#32, .evSet 16#24),
        (0x72e#32, .fifoPop 0 u), (0x730#32, .fifoPop 0 v),
        (0x732#32, .pure), (0x734#32, .pure), (0x736#32, .pure), (0x738#32, .pure)]).map
        Prod.fst =
      [0x72a#32, 0x72c#32, 0x72e#32, 0x730#32, 0x732#32, 0x734#32, 0x736#32, 0x738#32] :=
    fun _ _ => ⟨rfl, rfl⟩
  have hRefIndep : ∀ (n : Nat) (d1 e1 : List (BitVec 32)),
      d1.length = 8 → e1.length = 8 →
      c0CommTrace (c0SgLoopTr (List.replicate n zSg) d1 e1) =
        c0CommTrace (c0SgLoopTr (List.replicate n zSg) c0ZeroWords c0ZeroWords) ∧
      (c0SgLoopTr (List.replicate n zSg) d1 e1).map Prod.fst =
        (c0SgLoopTr (List.replicate n zSg) c0ZeroWords c0ZeroWords).map Prod.fst := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro d1 e1 hd1 he1
      have hd1' := sgUpdateDeBv_len 0#32 0#32 d1 e1 hd1 he1
      have hdz' := sgUpdateDeBv_len 0#32 0#32 c0ZeroWords c0ZeroWords rfl rfl
      cases k with
      | zero =>
        simp only [List.replicate_succ, List.replicate_zero, c0SgLoopTr]
        exact ⟨trivial, trivial⟩
      | succ k' =>
        have hp1 := c0SgPushX17Tr_ct _ hd1'
        have hpz := c0SgPushX17Tr_ct _ hdz'
        have hr1 := ih _ c0ZeroWords hd1' rfl
        have hrz := ih _ c0ZeroWords hdz' rfl
        rw [List.replicate_succ]
        dsimp only [c0SgLoopTr]
        have hcons : ∃ a b, List.replicate (k' + 1) zSg = a :: b :=
          ⟨zSg, List.replicate k' zSg, rfl⟩
        rcases hcons with ⟨a, b, hab⟩
        rw [hab]
        dsimp only
        rw [← hab]
        simp only [c0CommTrace_append, List.map_append]
        dsimp only [zSg] at hp1 hpz hr1 hrz ⊢
        rw [hp1.1, hpz.1, hp1.2, hpz.2, hr1.1, hrz.1, hr1.2, hrz.2]
        exact ⟨rfl, rfl⟩
  induction sgs generalizing d e with
  | nil => exact ⟨rfl, rfl⟩
  | cons sg rest ih =>
    have hd' := sgUpdateDeBv_len sg.u sg.v d e hd he
    have hdz' := sgUpdateDeBv_len 0#32 0#32 c0ZeroWords c0ZeroWords rfl rfl
    cases rest with
    | nil =>
      simp only [List.length_singleton, List.replicate_succ, List.replicate_zero, c0SgLoopTr,
        c0CommTrace_append, List.map_append, (hHd sg.u sg.v).1, (hHd sg.u sg.v).2]
      rw [(hHd 0#32 0#32).1, (hHd 0#32 0#32).2]
      exact ⟨rfl, rfl⟩
    | cons sg2 rest2 =>
      have hp := c0SgPushX17Tr_ct _ hd'
      have hpz := c0SgPushX17Tr_ct _ hdz'
      have hpopC := c0PopX16Tr_commEvents sg.eNext (hsgs sg List.mem_cons_self)
      have hpopCz := c0PopX16Tr_commEvents c0ZeroWords rfl
      have hpopP := c0PopX16Tr_pcs sg.eNext (hsgs sg List.mem_cons_self)
      have hrec := ih _ sg.eNext hd' (hsgs sg List.mem_cons_self)
        (fun s hs => hsgs s (List.mem_cons_of_mem _ hs))
      have hrz := hRefIndep (rest2.length + 1) _ c0ZeroWords hdz' rfl
      have hlen : (sg :: sg2 :: rest2).length = (rest2.length + 1) + 1 := rfl
      dsimp only
      rw [hlen, List.replicate_succ]
      dsimp only [c0SgLoopTr]
      have hcons : ∃ a b, List.replicate (rest2.length + 1) zSg = a :: b :=
        ⟨zSg, List.replicate rest2.length zSg, rfl⟩
      rcases hcons with ⟨a, b, hab⟩
      rw [hab]
      dsimp only
      rw [← hab]
      simp only [c0CommTrace_append, List.map_append, (hHd sg.u sg.v).1, (hHd sg.u sg.v).2]
      dsimp only [zSg] at hpz hrz ⊢
      rw [(hHd 0#32 0#32).1, (hHd 0#32 0#32).2, hp.1, hpz.1, hp.2, hpz.2, hpopC, hpopCz, hpopP]
      change _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ c0CommTrace (c0SgLoopTr (sg2 :: rest2) _ _) = _ ∧
        _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ (c0SgLoopTr (sg2 :: rest2) _ _).map Prod.fst = _
      rw [hrec.1, hrec.2, hrz.1, hrz.2]
      exact ⟨rfl, rfl⟩

/-- Canonical zero reference `C0RunInputs` for CT equality theorems. -/
def c0RefInputs : C0RunInputs :=
  let zM : C0MaddIn := ⟨⟨0, by decide⟩, false, c0ZeroWords, c0ZeroWords, c0ZeroWords⟩
  let zRd : C0CombRoundIn := ⟨c0ZeroWords, c0ZeroWords, c0ZeroWords, zM, zM⟩
  let zSg : C0SgRoundIn := ⟨0#32, 0#32, c0ZeroWords⟩
  { scalarR := c0ZeroWords
    idx21 := ⟨0, by decide⟩
    ypx21 := c0ZeroWords
    maddLo21 := zM
    combRounds := List.replicate 21 zRd
    e0 := c0ZeroWords
    sgRounds := List.replicate 20 zSg
    zInv := c0ZeroWords }

theorem c0RefInputs_valid : c0RefInputs.Valid := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, by simp [c0RefInputs], ?_, rfl, by simp [c0RefInputs], ?_, rfl⟩
  · intro rd hrd
    simp only [c0RefInputs, List.mem_replicate] at hrd
    rw [hrd.2]
    exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · intro sg hsg
    simp only [c0RefInputs, List.mem_replicate] at hsg
    rw [hsg.2]
    rfl

private theorem c0PreLoopTr_ct (inp : C0RunInputs) (hv : inp.Valid) :
    c0CommTrace (c0PreLoopTr inp) = c0CommTrace (c0PreLoopTr c0RefInputs) ∧
    c0OutsideAddSubCtPcs (c0PreLoopTr inp) = c0OutsideAddSubCtPcs (c0PreLoopTr c0RefInputs) ∧
    (∀ retPc, c0PcsPicoCyc ((c0PreLoopTr inp).map Prod.fst) retPc =
      c0PcsPicoCyc ((c0PreLoopTr c0RefInputs).map Prod.fst) retPc) := by
  have hYmx := coreTblWords_len 0 ⟨1, by decide⟩ inp.idx21 rfl
  have hYmxR := coreTblWords_len 0 ⟨1, by decide⟩ c0RefInputs.idx21 rfl
  have hE21 : (c0InitE21 inp).length = 8 := pfSub8_len inp.ypx21 _ hv.2.1 hYmx
  have hE21R : (c0InitE21 c0RefInputs).length = 8 :=
    pfSub8_len c0RefInputs.ypx21 _ c0RefInputs_valid.2.1 hYmxR
  have hXinit : (c0InitX inp).length = 8 := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21
  have hXinitR : (c0InitX c0RefInputs).length = 8 :=
    reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21R
  have hSubComm : c0CommTrace (feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21)
      inp.ypx21) =
      c0CommTrace (feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ c0RefInputs.idx21)
        c0RefInputs.ypx21) := by
    have h1 := c0AddSubCtTr_commEvents false _ inp.ypx21 hYmx hv.2.1
    have h2 := c0AddSubCtTr_commEvents false _ c0RefInputs.ypx21 hYmxR c0RefInputs_valid.2.1
    simp only [c0AddSubCtTr, Bool.false_eq_true, ↓reduceIte, c0CommTrace,
      c0BioIoOpCommEvent] at h1 h2
    exact h1.trans h2.symm
  have hSubPcs : (feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ inp.idx21) inp.ypx21).map
      Prod.fst =
      (feSubBaFifoTr 1 0 (coreTblWords 0 ⟨1, by decide⟩ c0RefInputs.idx21)
        c0RefInputs.ypx21).map Prod.fst := by
    rw [feSubBaFifoTr_pcs 1 0 _ _ hYmx hv.2.1,
      feSubBaFifoTr_pcs 1 0 _ _ hYmxR c0RefInputs_valid.2.1]
  have hU : ∀ (i : C0RunInputs), i.Valid → (c0InitX i).length = 8 →
      c0CommTrace (c0MaddInTr ⟨0, by decide⟩ i.maddLo21 (c0InitX i)) =
        c0CommTrace (c0MaddTr ⟨0, by decide⟩ ⟨0, by decide⟩ false c0ZeroWords c0ZeroWords
          c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords) ∧
      c0OutsideAddSubCtPcs (c0MaddInTr ⟨0, by decide⟩ i.maddLo21 (c0InitX i)) =
        c0OutsideAddSubCtPcs (c0MaddTr ⟨0, by decide⟩ ⟨0, by decide⟩ false c0ZeroWords c0ZeroWords
          c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords) ∧
      ∀ retPc, c0PcsPicoCyc ((c0MaddInTr ⟨0, by decide⟩ i.maddLo21 (c0InitX i)).map Prod.fst)
          retPc =
        c0PcsPicoCyc ((c0MaddTr ⟨0, by decide⟩ ⟨0, by decide⟩ false c0ZeroWords c0ZeroWords
          c0ZeroWords c0ZeroWords c0ZeroWords c0ZeroWords).map Prod.fst) retPc := by
    intro i hvi hXi
    let U0 := if i.maddLo21.neg then pfAdd8 (c0InitX i) i.maddLo21.Y
      else pfSub8 i.maddLo21.Y (c0InitX i)
    have hUi : U0.length = 8 := by
      dsimp only [U0]
      cases i.maddLo21.neg
      · exact pfSub8_len i.maddLo21.Y (c0InitX i) hvi.2.2.1.1 hXi
      · exact pfAdd8_len (c0InitX i) i.maddLo21.Y hXi hvi.2.2.1.1
    let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 ⟨0, by decide⟩ i.maddLo21.idx))
    have hM0i : M0.length = 8 :=
      reduce512_8_win4Mul16_len U0 (coreTblWords 0 ⟨0, by decide⟩ i.maddLo21.idx) hUi
        (coreTblWords_len 0 ⟨0, by decide⟩ i.maddLo21.idx rfl)
    let E := if i.maddLo21.neg then pfAdd8 M0 i.maddLo21.M1 else pfSub8 i.maddLo21.M1 M0
    have hEi : E.length = 8 := by
      dsimp only [E]
      cases i.maddLo21.neg
      · exact pfSub8_len i.maddLo21.M1 M0 hvi.2.2.1.2.1 hM0i
      · exact pfAdd8_len M0 i.maddLo21.M1 hM0i hvi.2.2.1.2.1
    exact ⟨c0MaddTr_commEvents ⟨0, by decide⟩ i.maddLo21.idx i.maddLo21.neg (c0InitX i)
        i.maddLo21.Y M0 i.maddLo21.M1 E i.maddLo21.F hXi hvi.2.2.1.1 hM0i hvi.2.2.1.2.1
        hEi hvi.2.2.1.2.2,
      c0MaddTr_outsidePcs ⟨0, by decide⟩ i.maddLo21.idx i.maddLo21.neg (c0InitX i)
        i.maddLo21.Y M0 i.maddLo21.M1 E i.maddLo21.F hXi hvi.2.2.1.1 hM0i hvi.2.2.1.2.1
        hEi hvi.2.2.1.2.2,
      fun retPc => c0MaddTr_picoCyc ⟨0, by decide⟩ i.maddLo21.idx i.maddLo21.neg (c0InitX i)
        i.maddLo21.Y M0 i.maddLo21.M1 E i.maddLo21.F retPc hXi hvi.2.2.1.1 hM0i hvi.2.2.1.2.1
        hEi hvi.2.2.1.2.2⟩
  have hM1 := hU inp hv hXinit
  have hMR := hU c0RefInputs c0RefInputs_valid hXinitR
  have hPushP : ∀ ws : List (BitVec 32), ws.length = 8 →
      (c0PushX18Tr ws).map Prod.fst = (c0PushX18Tr c0ZeroWords).map Prod.fst := fun ws hws => by
    simp only [c0PushX18Tr, List.map_cons, c0PushX18NTr_pcs ws, hws]
    rfl
  have hCmdComm : ∀ idx : Fin 32,
      c0CommTrace [(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ idx false)), (0x6a8#32, .pure)] =
      [.fifoPop 0] := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [c0PreLoopTr, c0CommTrace_append,
      c0PopX16Tr_commEvents inp.scalarR hv.1,
      c0PopX16Tr_commEvents c0RefInputs.scalarR c0RefInputs_valid.1,
      c0PushX18Tr_commEvents inp.scalarR hv.1,
      c0PushX18Tr_commEvents c0RefInputs.scalarR c0RefInputs_valid.1,
      c0PushX18Tr_commEvents _ hE21,
      c0PushX18Tr_commEvents _ hE21R,
      hSubComm, hCmdComm, hM1.1, hMR.1]
  · simp only [c0PreLoopTr, c0OutsideAddSubCtPcs_append]
    have hPopEq : c0OutsideAddSubCtPcs (c0PopX16Tr inp.scalarR) =
        c0OutsideAddSubCtPcs (c0PopX16Tr c0RefInputs.scalarR) := by
      unfold c0OutsideAddSubCtPcs
      rw [c0PopX16Tr_pcs inp.scalarR hv.1, c0PopX16Tr_pcs c0RefInputs.scalarR c0RefInputs_valid.1]
    have hPushEq1 : c0OutsideAddSubCtPcs (c0PushX18Tr inp.scalarR) =
        c0OutsideAddSubCtPcs (c0PushX18Tr c0RefInputs.scalarR) := by
      unfold c0OutsideAddSubCtPcs
      rw [hPushP inp.scalarR hv.1, hPushP c0RefInputs.scalarR c0RefInputs_valid.1]
    have hPushEq2 : c0OutsideAddSubCtPcs (c0PushX18Tr (c0InitE21 inp)) =
        c0OutsideAddSubCtPcs (c0PushX18Tr (c0InitE21 c0RefInputs)) := by
      unfold c0OutsideAddSubCtPcs
      rw [hPushP _ hE21, hPushP _ hE21R]
    have hSubEq : c0OutsideAddSubCtPcs (feSubBaFifoTr 1 0
          (coreTblWords 0 ⟨1, by decide⟩ inp.idx21) inp.ypx21) =
        c0OutsideAddSubCtPcs (feSubBaFifoTr 1 0
          (coreTblWords 0 ⟨1, by decide⟩ c0RefInputs.idx21) c0RefInputs.ypx21) := by
      unfold c0OutsideAddSubCtPcs
      rw [hSubPcs]
    have hPopCmd : c0OutsideAddSubCtPcs
          [(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ inp.idx21 false)), (0x6a8#32, .pure)] =
        c0OutsideAddSubCtPcs
          [(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ c0RefInputs.idx21 false)),
           (0x6a8#32, .pure)] := rfl
    rw [hPopEq, hPushEq1, hPushEq2, hSubEq, hPopCmd, hM1.2.1, hMR.2.1]
  · intro retPc
    have hPreEq : ∀ (i : C0RunInputs) (hvi : i.Valid),
        let ymx := coreTblWords 0 ⟨1, by decide⟩ i.idx21
        let E21 := c0InitE21 i
        (([(0x0#32, .pure), (0x4#32, .pure),
          (0x698#32, .pure), (0x69a#32, .pure), (0x69c#32, .pure)] ++
         c0PopX16Tr i.scalarR ++ [(0x69e#32, .pure)] ++ c0PushX18Tr i.scalarR ++
         [(0x6a0#32, .pure), (0x6a4#32, .pure)] ++ c0WaitEvTr 64#32 ++
         [(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ i.idx21 false)), (0x6a8#32, .pure)] ++
         c0TblA2Tr ++ [(0x6aa#32, .pure), (0x6ac#32, .pure), (0x6ae#32, .pure)] ++
         feSubBaFifoTr 1 0 ymx i.ypx21 ++ [(0x6b0#32, .pure)] ++ c0PushX18Tr E21 ++
         [(0x6b2#32, .pure), (0x6b4#32, .evSet 1#24), (0x6b6#32, .pure), (0x6b8#32, .pure)] ++
         c0Zero8Tr ++ [(0x6ba#32, .pure), (0x6bc#32, .pure), (0x6be#32, .pure)] ++
         c0Mul032Tr ++ [(0x6c0#32, .pure)]) : List (BitVec 32 × BioIoOp)).map Prod.fst =
        (([(0x0#32, .pure), (0x4#32, .pure),
          (0x698#32, .pure), (0x69a#32, .pure), (0x69c#32, .pure)] ++
         c0PopX16Tr c0ZeroWords ++ [(0x69e#32, .pure)] ++ c0PushX18Tr c0ZeroWords ++
         [(0x6a0#32, .pure), (0x6a4#32, .pure)] ++ c0WaitEvTr 64#32 ++
         [(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ ⟨0, by decide⟩ false)),
          (0x6a8#32, .pure)] ++
         c0TblA2Tr ++ [(0x6aa#32, .pure), (0x6ac#32, .pure), (0x6ae#32, .pure)] ++
         feSubBaFifoTr 1 0 c0ZeroWords c0ZeroWords ++ [(0x6b0#32, .pure)] ++
         c0PushX18Tr c0ZeroWords ++
         [(0x6b2#32, .pure), (0x6b4#32, .evSet 1#24), (0x6b6#32, .pure), (0x6b8#32, .pure)] ++
         c0Zero8Tr ++ [(0x6ba#32, .pure), (0x6bc#32, .pure), (0x6be#32, .pure)] ++
         c0Mul032Tr ++ [(0x6c0#32, .pure)]) : List (BitVec 32 × BioIoOp)).map Prod.fst := by
      intro i hvi
      have hY := coreTblWords_len 0 ⟨1, by decide⟩ i.idx21 rfl
      have hE : (c0InitE21 i).length = 8 := pfSub8_len i.ypx21 _ hvi.2.1 hY
      simp only [List.map_append, List.map_cons, List.map_nil,
        c0PopX16Tr_pcs i.scalarR hvi.1, hPushP i.scalarR hvi.1, hPushP (c0InitE21 i) hE,
        feSubBaFifoTr_pcs 1 0 _ _ hY hvi.2.1, c0ZeroWords]
    have hMHhd : ∀ m Xm, ∃ tl, (c0MaddInTr ⟨0, by decide⟩ m Xm).map Prod.fst = 0x656#32 :: tl :=
      fun _ _ => ⟨_, rfl⟩
    have hSplitPre : ∀ (i : C0RunInputs) (hvi : i.Valid),
        c0PcsPicoCyc ((c0PreLoopTr i).map Prod.fst) retPc =
          c0PcsPicoCyc
            ((([(0x0#32, .pure), (0x4#32, .pure),
              (0x698#32, .pure), (0x69a#32, .pure), (0x69c#32, .pure)] ++
             c0PopX16Tr c0ZeroWords ++ [(0x69e#32, .pure)] ++ c0PushX18Tr c0ZeroWords ++
             [(0x6a0#32, .pure), (0x6a4#32, .pure)] ++ c0WaitEvTr 64#32 ++
             [(0x6a6#32, .fifoPop 0 (c0CmdWord ⟨1, by decide⟩ ⟨0, by decide⟩ false)),
              (0x6a8#32, .pure)] ++
             c0TblA2Tr ++ [(0x6aa#32, .pure), (0x6ac#32, .pure), (0x6ae#32, .pure)] ++
             feSubBaFifoTr 1 0 c0ZeroWords c0ZeroWords ++ [(0x6b0#32, .pure)] ++
             c0PushX18Tr c0ZeroWords ++
             [(0x6b2#32, .pure), (0x6b4#32, .evSet 1#24), (0x6b6#32, .pure), (0x6b8#32, .pure)] ++
             c0Zero8Tr ++ [(0x6ba#32, .pure), (0x6bc#32, .pure), (0x6be#32, .pure)] ++
             c0Mul032Tr ++ [(0x6c0#32, .pure)]) : List (BitVec 32 × BioIoOp)).map Prod.fst)
            0x656#32 +
          c0PcsPicoCyc ((c0MaddInTr ⟨0, by decide⟩ i.maddLo21 (c0InitX i)).map Prod.fst) 0x6c2#32 +
          c0PcsPicoCyc [0x6c2#32, 0x6c4#32] retPc := by
      intro i hvi
      rcases hMHhd i.maddLo21 (c0InitX i) with ⟨tl, htl⟩
      have hpe := hPreEq i hvi
      simp only [c0PreLoopTr, List.map_append, List.map_cons, List.map_nil]
      rw [c0PcsPicoCyc_append_cons, htl, c0PcsPicoCyc_append_cons, ← htl]
      simp only [List.map_append, List.map_cons, List.map_nil] at hpe
      rw [hpe]
    rw [hSplitPre inp hv, hSplitPre c0RefInputs c0RefInputs_valid,
      hM1.2.2 0x6c2#32, hMR.2.2 0x6c2#32]

private theorem c0PostLoopTr_ct (inp : C0RunInputs) (hv : inp.Valid) :
    c0CommTrace (c0PostLoopTr inp) = c0CommTrace (c0PostLoopTr c0RefInputs) ∧
    (c0PostLoopTr inp).map Prod.fst = (c0PostLoopTr c0RefInputs).map Prod.fst := by
  have hD := c0SgLoopEval_len inp.sgRounds c0ZeroWords inp.e0 rfl hv.2.2.2.2.2.1
    hv.2.2.2.2.2.2.2.1
  have hDR := c0SgLoopEval_len c0RefInputs.sgRounds c0ZeroWords c0RefInputs.e0 rfl
    c0RefInputs_valid.2.2.2.2.2.1 c0RefInputs_valid.2.2.2.2.2.2.2.1
  have hXf : (c0FinalX inp).length = 8 := by
    have hYmx := coreTblWords_len 0 ⟨1, by decide⟩ inp.idx21 rfl
    have hE21 := pfSub8_len inp.ypx21 _ hv.2.1 hYmx
    have hXi := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21
    have h21 := c0MaddEval_len ⟨0, by decide⟩ inp.maddLo21 _ hv.2.2.1 hXi
    exact c0CombLoopEval_len inp.combRounds _ h21 hv.2.2.2.2.1
  have hXfR : (c0FinalX c0RefInputs).length = 8 := by
    have hYmx := coreTblWords_len 0 ⟨1, by decide⟩ c0RefInputs.idx21 rfl
    have hE21 := pfSub8_len c0RefInputs.ypx21 _ c0RefInputs_valid.2.1 hYmx
    have hXi := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21
    have h21 := c0MaddEval_len ⟨0, by decide⟩ c0RefInputs.maddLo21 _ c0RefInputs_valid.2.2.1 hXi
    exact c0CombLoopEval_len c0RefInputs.combRounds _ h21 c0RefInputs_valid.2.2.2.2.1
  have hAff := reduce512_8_win4Mul16_len _ inp.zInv hXf hv.2.2.2.2.2.2.2.2
  have hAffR := reduce512_8_win4Mul16_len _ c0RefInputs.zInv hXfR
    c0RefInputs_valid.2.2.2.2.2.2.2.2
  have hSg := c0SgLoopTr_ct inp.sgRounds c0ZeroWords inp.e0 rfl hv.2.2.2.2.2.1
    hv.2.2.2.2.2.2.2.1
  have hSgR := c0SgLoopTr_ct c0RefInputs.sgRounds c0ZeroWords c0RefInputs.e0 rfl
    c0RefInputs_valid.2.2.2.2.2.1 c0RefInputs_valid.2.2.2.2.2.2.2.1
  rw [hv.2.2.2.2.2.2.1] at hSg
  rw [c0RefInputs_valid.2.2.2.2.2.2.1] at hSgR
  have hPushP : ∀ ws : List (BitVec 32), ws.length = 8 →
      (c0PushX18Tr ws).map Prod.fst = (c0PushX18Tr c0ZeroWords).map Prod.fst := fun ws hws => by
    simp only [c0PushX18Tr, List.map_cons, c0PushX18NTr_pcs ws, hws]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [c0PostLoopTr, c0CommTrace_append,
      c0PopX16Tr_commEvents inp.e0 hv.2.2.2.2.2.1,
      c0PopX16Tr_commEvents c0RefInputs.e0 c0RefInputs_valid.2.2.2.2.2.1,
      c0PopX16Tr_commEvents inp.zInv hv.2.2.2.2.2.2.2.2,
      c0PopX16Tr_commEvents c0RefInputs.zInv c0RefInputs_valid.2.2.2.2.2.2.2.2,
      c0PushX18Tr_commEvents (c0FinalD inp) hD,
      c0PushX18Tr_commEvents (c0FinalD c0RefInputs) hDR,
      c0PushX18Tr_commEvents (c0FinalAffX inp) hAff,
      c0PushX18Tr_commEvents (c0FinalAffX c0RefInputs) hAffR,
      hSg.1, hSgR.1]
  · simp only [c0PostLoopTr, List.map_append,
      c0PopX16Tr_pcs inp.e0 hv.2.2.2.2.2.1,
      c0PopX16Tr_pcs c0RefInputs.e0 c0RefInputs_valid.2.2.2.2.2.1,
      c0PopX16Tr_pcs inp.zInv hv.2.2.2.2.2.2.2.2,
      c0PopX16Tr_pcs c0RefInputs.zInv c0RefInputs_valid.2.2.2.2.2.2.2.2,
      hPushP (c0FinalD inp) hD,
      hPushP (c0FinalD c0RefInputs) hDR,
      hPushP (c0FinalAffX inp) hAff,
      hPushP (c0FinalAffX c0RefInputs) hAffR,
      hSg.2, hSgR.2]

/-- **Headline Communication-Trace CT (`c0FullTr_commEvents_ct`):**
Core 0's complete FIFO/event/halt communication sequence is 100% identical across all valid
secret scalars `r` and peer inputs. -/
theorem c0FullTr_commEvents_ct (inp₁ inp₂ : C0RunInputs) (h₁ : inp₁.Valid) (h₂ : inp₂.Valid) :
    c0CommTrace (c0FullTr inp₁) = c0CommTrace (c0FullTr inp₂) := by
  have hToRef : ∀ inp, inp.Valid →
      c0CommTrace (c0FullTr inp) = c0CommTrace (c0FullTr c0RefInputs) := by
    intro inp hv
    have hPre := (c0PreLoopTr_ct inp hv).1
    have hPost := (c0PostLoopTr_ct inp hv).1
    have hYmx := coreTblWords_len 0 ⟨1, by decide⟩ inp.idx21 rfl
    have hE21 := pfSub8_len inp.ypx21 _ hv.2.1 hYmx
    have hXi := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21
    have h21 := c0MaddEval_len ⟨0, by decide⟩ inp.maddLo21 _ hv.2.2.1 hXi
    have hLoop := (c0CombLoopTr_ct inp.combRounds (c0AfterJ21X inp) h21 hv.2.2.2.2.1).1
    have hYmxR := coreTblWords_len 0 ⟨1, by decide⟩ c0RefInputs.idx21 rfl
    have hE21R := pfSub8_len c0RefInputs.ypx21 _ c0RefInputs_valid.2.1 hYmxR
    have hXiR := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21R
    have h21R := c0MaddEval_len ⟨0, by decide⟩ c0RefInputs.maddLo21 _ c0RefInputs_valid.2.2.1 hXiR
    have hLoopR := (c0CombLoopTr_ct c0RefInputs.combRounds (c0AfterJ21X c0RefInputs) h21R
      c0RefInputs_valid.2.2.2.2.1).1
    rw [hv.2.2.2.1] at hLoop
    rw [c0RefInputs_valid.2.2.2.1] at hLoopR
    simp only [c0FullTr, c0CommTrace_append, hPre, hPost, hLoop, hLoopR]
  exact (hToRef inp₁ h₁).trans (hToRef inp₂ h₂).symm

/-- **Headline Outside-`c0_addsub_ct` PC Uniformity (`c0FullTr_outsideAddSubCt_pcs_ct`):**
Every PC executed by Core 0 outside `c0_addsub_ct` is 100% secret-independent across all
valid inputs. -/
theorem c0FullTr_outsideAddSubCt_pcs_ct (inp₁ inp₂ : C0RunInputs)
    (h₁ : inp₁.Valid) (h₂ : inp₂.Valid) :
    c0OutsideAddSubCtPcs (c0FullTr inp₁) = c0OutsideAddSubCtPcs (c0FullTr inp₂) := by
  have hToRef : ∀ inp, inp.Valid →
      c0OutsideAddSubCtPcs (c0FullTr inp) = c0OutsideAddSubCtPcs (c0FullTr c0RefInputs) := by
    intro inp hv
    have hPre := (c0PreLoopTr_ct inp hv).2.1
    have hPostPcs := (c0PostLoopTr_ct inp hv).2
    have hPost : c0OutsideAddSubCtPcs (c0PostLoopTr inp) =
        c0OutsideAddSubCtPcs (c0PostLoopTr c0RefInputs) := by
      unfold c0OutsideAddSubCtPcs
      rw [hPostPcs]
    have hYmx := coreTblWords_len 0 ⟨1, by decide⟩ inp.idx21 rfl
    have hE21 := pfSub8_len inp.ypx21 _ hv.2.1 hYmx
    have hXi := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21
    have h21 := c0MaddEval_len ⟨0, by decide⟩ inp.maddLo21 _ hv.2.2.1 hXi
    have hLoop := (c0CombLoopTr_ct inp.combRounds (c0AfterJ21X inp) h21 hv.2.2.2.2.1).2.1
    have hYmxR := coreTblWords_len 0 ⟨1, by decide⟩ c0RefInputs.idx21 rfl
    have hE21R := pfSub8_len c0RefInputs.ypx21 _ c0RefInputs_valid.2.1 hYmxR
    have hXiR := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21R
    have h21R := c0MaddEval_len ⟨0, by decide⟩ c0RefInputs.maddLo21 _ c0RefInputs_valid.2.2.1 hXiR
    have hLoopR := (c0CombLoopTr_ct c0RefInputs.combRounds (c0AfterJ21X c0RefInputs) h21R
      c0RefInputs_valid.2.2.2.2.1).2.1
    rw [hv.2.2.2.1] at hLoop
    rw [c0RefInputs_valid.2.2.2.1] at hLoopR
    simp only [c0FullTr, c0OutsideAddSubCtPcs_append, hPre, hPost, hLoop, hLoopR]
  exact (hToRef inp₁ h₁).trans (hToRef inp₂ h₂).symm

/-- **Headline Full-Program PicoRV32 RTL-Cycle CT (`c0FullTr_picoRv32Cycles_ct`):**
Core 0's exact total PicoRV32 RTL cycle count from `pc = 0x0` through halt (`pc = 0x760`) is
100% identical across all valid secret scalars `r` and peer inputs. -/
theorem c0FullTr_picoRv32Cycles_ct (inp₁ inp₂ : C0RunInputs)
    (h₁ : inp₁.Valid) (h₂ : inp₂.Valid) :
    c0PcsPicoCyc ((c0FullTr inp₁).map Prod.fst) 0x762#32 =
      c0PcsPicoCyc ((c0FullTr inp₂).map Prod.fst) 0x762#32 := by
  have hToRef : ∀ inp, inp.Valid →
      c0PcsPicoCyc ((c0FullTr inp).map Prod.fst) 0x762#32 =
        c0PcsPicoCyc ((c0FullTr c0RefInputs).map Prod.fst) 0x762#32 := by
    intro inp hv
    have hPre := (c0PreLoopTr_ct inp hv).2.2
    have hPostPcs := (c0PostLoopTr_ct inp hv).2
    have hYmx := coreTblWords_len 0 ⟨1, by decide⟩ inp.idx21 rfl
    have hE21 := pfSub8_len inp.ypx21 _ hv.2.1 hYmx
    have hXi := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21
    have h21 := c0MaddEval_len ⟨0, by decide⟩ inp.maddLo21 _ hv.2.2.1 hXi
    have hLoop := c0CombLoopTr_ct inp.combRounds (c0AfterJ21X inp) h21 hv.2.2.2.2.1
    have hYmxR := coreTblWords_len 0 ⟨1, by decide⟩ c0RefInputs.idx21 rfl
    have hE21R := pfSub8_len c0RefInputs.ypx21 _ c0RefInputs_valid.2.1 hYmxR
    have hXiR := reduce512_8_win4Mul16_len c0TwoWords _ rfl hE21R
    have h21R := c0MaddEval_len ⟨0, by decide⟩ c0RefInputs.maddLo21 _ c0RefInputs_valid.2.2.1 hXiR
    have hLoopR := c0CombLoopTr_ct c0RefInputs.combRounds (c0AfterJ21X c0RefInputs) h21R
      c0RefInputs_valid.2.2.2.2.1
    have hne : inp.combRounds ≠ [] := by
      intro h0
      have := hv.2.2.2.1
      simp [h0] at this
    have hneR : c0RefInputs.combRounds ≠ [] := by
      intro h0
      have := c0RefInputs_valid.2.2.2.1
      simp [h0] at this
    rcases hLoop.2.2.2 hne with ⟨tl1, htl1⟩
    rcases hLoopR.2.2.2 hneR with ⟨tl2, htl2⟩
    have hPostHd : ∀ i, ∃ tl, (c0PostLoopTr i).map Prod.fst = 0x71c#32 :: tl :=
      fun _ => ⟨_, rfl⟩
    rcases hPostHd inp with ⟨pt1, hpt1⟩
    rcases hPostHd c0RefInputs with ⟨pt2, hpt2⟩
    simp only [c0FullTr, List.map_append]
    rw [hpt1, c0PcsPicoCyc_append_cons, ← hpt1, htl1, c0PcsPicoCyc_append_cons, ← htl1]
    rw [hpt2, c0PcsPicoCyc_append_cons, ← hpt2, htl2, c0PcsPicoCyc_append_cons, ← htl2]
    rw [hPre 0x6c6#32, hPostPcs]
    have hL1 := hLoop.2.2.1 0x71c#32
    have hL2 := hLoopR.2.2.1 0x71c#32
    rw [hv.2.2.2.1] at hL1
    rw [c0RefInputs_valid.2.2.2.1] at hL2
    rw [hL1, hL2]
  exact (hToRef inp₁ h₁).trans (hToRef inp₂ h₂).symm

/-- Exact data memory address trace of `c0_addsub_ct` (extracted from both branches):
both `neg = false` (`fe_sub_ba_fifo`) and `neg = true` (`fe_add_fifo`) perform the exact
same 16-access sequence `c0AddSubDataAddrs outPtr inPtr`. -/
def c0AddSubCtDataAddrs (_neg : Bool) (outPtr inPtr : BitVec 32) : List C0DataMemAccess :=
  c0AddSubDataAddrs outPtr inPtr

/-- Exact stack data-memory accesses of `c0_madd` (`sp = 0x0fb0`):
- prologue/epilogue saves & reloads `ra` (`72(sp)`) and `cmd` (`68(sp)`),
- two `c0_addsub_ct` calls (`c0AddSubDataAddrs 0x0fd0 0x0fb0` and
  `c0AddSubDataAddrs 0x0fd0 0x0fd0`),
- optional `h = 1` push of `E` (`8` loads from `0x0fd0..0x0fec`),
- `fe_mul` & `fe_mul_a_fifo` stack scratchpad (`0x0f70..0x0fb0`) and outputs (`0x0fd0`, `0x0fb0`).
Every stack address is 100% independent of `idx`, `neg`, and all secret field elements; the
sole `.rodata` read is `tbl_ymx[h, idx]` inside Core 0's private constant-latency 4 KiB
local SRAM `[0x0764, 0x0f64) ⊂ [0, 0x1000)`. -/
def c0MaddStackDataAddrs (h : Fin 2) : List C0DataMemAccess :=
  [.store 0x0ff8#32, .store 0x0ff4#32] ++
  c0AddSubDataAddrs 0x0fd0#32 0x0fb0#32 ++
  [.load 0x0ff4#32, .load 0x0ff4#32] ++
  c0AddSubDataAddrs 0x0fd0#32 0x0fd0#32 ++
  [.load 0x0ff4#32] ++
  (if h.val = 1 then (List.range 8).map fun k => .load (0x0fd0#32 + BitVec.ofNat 32 (4 * k))
   else []) ++
  [.load 0x0ff8#32]

theorem c0_addsub_ct_dataAddrs_ct (outPtr inPtr : BitVec 32) :
    c0AddSubCtDataAddrs false outPtr inPtr = c0AddSubCtDataAddrs true outPtr inPtr := rfl

theorem c0TblAddr_in_local_sram (h : Fin 2) (idx : Fin 32) (k : Fin 8) :
    0x0764 ≤ (c0TblAddr h idx + BitVec.ofNat 32 (4 * k.val)).toNat ∧
    (c0TblAddr h idx + BitVec.ofNat 32 (4 * k.val)).toNat < 0x0f64 ∧
    (c0TblAddr h idx + BitVec.ofNat 32 (4 * k.val)).toNat % 4 = 0 := by
  have h1 : (c0TblAddr h idx).toNat = 1892 + 32 * (32 * h.val + idx.val) := by
    simp only [c0TblAddr, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
  omega

/-- Every `BioIoOp` in `c0FullTr inp` is a Core 0 BIO-ISA op with zero host/clock/any ops. -/
def c0IsPureCore0Op : BioIoOp → Bool
  | .pure | .fifoPush _ _ | .fifoPop _ _ | .evSet _ | .evClr _ | .evWait _ | .halt => true
  | .readClk | .fifoPushAny _ => false

private noncomputable def c0TrAllPure (tr : List (BitVec 32 × BioIoOp)) : Bool :=
  tr.all fun e => c0IsPureCore0Op e.2

private theorem c0TrAllPure_append (t1 t2 : List (BitVec 32 × BioIoOp)) :
    c0TrAllPure (t1 ++ t2) = (c0TrAllPure t1 && c0TrAllPure t2) :=
  List.all_append

private theorem c0TrAllPure_purePcs (pcs : List (BitVec 32)) :
    c0TrAllPure (purePcs pcs) = true := by
  induction pcs with
  | nil => rfl
  | cons _ _ ih => simp [c0TrAllPure, purePcs, c0IsPureCore0Op]

private theorem c0TrAllPure_map_pure {α : Type} (f : α → BitVec 32) (xs : List α) :
    c0TrAllPure (xs.map fun x => (f x, BioIoOp.pure)) = true := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [c0TrAllPure, c0IsPureCore0Op]

private theorem c0TrAllPure_flatten_map {α : Type} (f : α → List (BitVec 32 × BioIoOp))
    (xs : List α) (hf : ∀ x, c0TrAllPure (f x) = true) :
    c0TrAllPure ((xs.map f).flatten) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, c0TrAllPure_append, hf x, ih, Bool.and_self]

theorem c0FullTr_no_readClk_or_any (inp : C0RunInputs) :
    ∀ e ∈ c0FullTr inp, c0IsPureCore0Op e.2 = true := by
  suffices h : c0TrAllPure (c0FullTr inp) = true from List.all_eq_true.mp h
  have hPop : ∀ ws, c0TrAllPure (c0PopX16Tr ws) = true := fun ws => by
    simp only [c0PopX16Tr, c0TrAllPure_append]
    rw [c0TrAllPure_flatten_map _ ws (fun _ => rfl)]
    rfl
  have hPushN : ∀ ws, c0TrAllPure (c0PushX18NTr ws) = true := fun ws => by
    simp only [c0PushX18NTr, c0TrAllPure_append]
    rw [c0TrAllPure_flatten_map _ ws (fun _ => rfl)]
    rfl
  have hPush : ∀ ws, c0TrAllPure (c0PushX18Tr ws) = true := fun ws => by
    simpa [c0PushX18Tr, c0TrAllPure, c0IsPureCore0Op] using hPushN ws
  have hP1 : ∀ b, c0TrAllPure (p1Loop7Tr b) = true := fun b => by
    dsimp only [p1Loop7Tr, p1Step3Tr, p1Step4Tr]
    simp only [c0TrAllPure_append, c0TrAllPure_map_pure, Bool.and_true, Bool.true_and]
    rfl
  have hP2 : ∀ b, c0TrAllPure (p2Loop8Tr b) = true := fun b => by
    dsimp only [p2Loop8Tr, p2Step3Tr, p2Step4Tr]
    simp only [c0TrAllPure_append, c0TrAllPure_map_pure, Bool.and_true, Bool.true_and]
    rfl
  have hRed : c0TrAllPure (red512Tr 0) = true := by
    have hne2 : ((0 : CoreId) = 2) = False := by decide
    dsimp only [red512Tr]
    simp only [hne2, ↓reduceIte, c0TrAllPure_purePcs]
  have hMul : c0TrAllPure (feMulTr 0) = true := by
    have hne2 : ((0 : CoreId) = 2) = False := by decide
    dsimp only [feMulTr]
    simp only [hne2, ↓reduceIte, c0TrAllPure_append, c0TrAllPure_purePcs, hP1, hP2, hRed,
      Bool.and_true]
  have hMulAF : ∀ ws, c0TrAllPure (feMulAFifoTr 0 ws) = true := fun ws => by
    match ws with
    | [_, _, _, _, _, _, _, _] =>
      dsimp only [feMulAFifoTr]
      simp only [c0TrAllPure_append, c0TrAllPure_purePcs, hP1, hP2, hRed, Bool.and_true,
        Bool.true_and]
      simp only [c0TrAllPure, c0IsPureCore0Op, List.all_cons, List.all_nil, Bool.and_true]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
  have hSub : ∀ a b, c0TrAllPure (feSubBaFifoTr 1 0 a b) = true := fun a b => by
    unfold feSubBaFifoTr
    split <;> rfl
  have hAdd : ∀ a b, c0TrAllPure (feAddFifoTr 1 0 a b) = true := fun a b => by
    unfold feAddFifoTr
    split <;> rfl
  have hAS : ∀ neg a b, c0TrAllPure (c0AddSubCtTr neg a b) = true := fun neg a b => by
    cases neg
    · simp only [c0AddSubCtTr, Bool.false_eq_true, ↓reduceIte, c0TrAllPure_append, hSub]
      rfl
    · simp only [c0AddSubCtTr, ↓reduceIte, c0TrAllPure_append, hAdd]
      rfl
  have hPushE : ∀ ws : List (BitVec 32),
      c0TrAllPure ((ws.map fun w => [(0x680#32, BioIoOp.pure), (0x682#32, .fifoPush 0 w),
        (0x684#32, .pure), (0x686#32, .pure), (0x688#32, .pure)]).flatten) = true :=
    fun ws => c0TrAllPure_flatten_map _ ws (fun _ => rfl)
  have hOptAll : ∀ (h : Fin 2) (ws : List (BitVec 32)),
      c0TrAllPure (if h.val = 1 then
        (0x67e#32, BioIoOp.pure) ::
        (ws.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
          (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
        [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
      else []) = true := fun h ws => by
    split
    · have h1 : c0TrAllPure ([(0x67e#32, BioIoOp.pure)] ++
          (ws.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
            (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
          [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]) = true := by
        simp only [c0TrAllPure_append, hPushE ws]
        rfl
      simpa only [List.cons_append, List.nil_append] using h1
    · rfl
  have hTbl : c0TrAllPure c0TblA2Tr = true := by
    simp only [c0TblA2Tr, c0TrAllPure_purePcs]
  have hW1 : c0TrAllPure (c0WaitEvTr 64#32) = true := rfl
  have hW2 : c0TrAllPure c0WaitEv2Tr = true := rfl
  have hMadd : ∀ h m X, c0TrAllPure (c0MaddInTr h m X) = true := fun h m X => by
    dsimp only [c0MaddInTr, c0MaddTr]
    simp only [c0TrAllPure_append, hAS, hMul, hMulAF, hOptAll, hTbl, hW1, hW2, Bool.and_true]
    simp only [c0TrAllPure, c0IsPureCore0Op, List.all_cons, List.all_nil, Bool.and_true]
  have hMul032 : c0TrAllPure c0Mul032Tr = true := by
    simp only [c0Mul032Tr, c0TrAllPure_append, c0TrAllPure_purePcs, hMul, Bool.and_true]
  have hSqr : c0TrAllPure (feSqrTr 0) = true := by
    simp only [feSqrTr, c0TrAllPure_append, hMul]
    rfl
  have hDbl : ∀ X A B G F E, c0TrAllPure (c0PtDblTr X A B G F E) = true := fun X A B G F E => by
    unfold c0PtDblTr
    split
    · simp only [c0TrAllPure_append, hPushN, hSqr, hSub, hPop, hW2, hMul032, Bool.and_true]
      rw [c0TrAllPure_flatten_map _ _ (fun _ => rfl), c0TrAllPure_flatten_map _ _ (fun _ => rfl)]
      simp only [c0TrAllPure, c0IsPureCore0Op, List.all_cons, List.all_nil, Bool.and_true]
    · rfl
  have hComb : ∀ rs X, c0TrAllPure (c0CombLoopTr rs X) = true := by
    intro rs
    induction rs with
    | nil =>
      intro _
      rfl
    | cons rd rest ih =>
      intro X
      simp only [c0CombLoopTr, c0CombRoundTr, c0TrAllPure_append, hDbl, hMadd, ih,
        Bool.and_true, Bool.true_and]
      rfl
  have hSg : ∀ sgs d e0, c0TrAllPure (c0SgLoopTr sgs d e0) = true := by
    intro sgs
    induction sgs with
    | nil =>
      intro _ _
      rfl
    | cons sg rest ih =>
      intro d e0
      dsimp only [c0SgLoopTr]
      cases rest with
      | nil =>
        simp only [c0TrAllPure_append, sgDeTr, c0TrAllPure_purePcs, Bool.and_true]
        rfl
      | cons sg2 rest2 =>
        simp only [c0TrAllPure_append, sgDeTr, c0TrAllPure_purePcs, c0SgPushX17Tr, hPop, ih,
          Bool.and_true]
        rw [c0TrAllPure_flatten_map _ _ (fun _ => rfl)]
        simp only [c0TrAllPure, c0IsPureCore0Op, List.all_cons, List.all_nil, Bool.and_true]
  simp only [c0FullTr, c0PreLoopTr, c0PostLoopTr, c0Zero8Tr, c0Mul032Tr, c0TblA2Tr,
    c0WaitEv2Tr, c0WaitEvTr, c0TrAllPure_append, hPop, hPush, hSub, hMul, hMadd, hComb, hSg,
    c0TrAllPure_purePcs, Bool.and_true]
  simp only [c0TrAllPure, c0IsPureCore0Op, List.all_cons, List.all_nil, Bool.and_true]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
