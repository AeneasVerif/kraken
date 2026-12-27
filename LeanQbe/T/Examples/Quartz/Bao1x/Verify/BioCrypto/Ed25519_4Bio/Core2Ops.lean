/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2FieldOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedMulWrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.EdwardsMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 2 Non-Field Subroutines (`Ed25519_4Bio.Core2Ops`)

Zero-Kraken-TCB `CoreIoExec 2` specifications for all remaining Core 2 subroutines:
- `c2_wait_ev` (`0x0af0`), `c2_bcast_cmd` (`0x0e96`),
- `c2_pop_x18` (`0x0ac0`), `c2_pop_x19` (`0x0adc`), `c2_push_x{16..19}` (`0x0b68..0x0b98`),
- `divsteps_swar_half` (`0x0710`, matching `SwarDivstepMath.divstepsSwarHalf`),
- `c2_sub_pop_x18_push_x16` (`0x0af8`, Duff's-2x fused `pfSub8`),
- `c2_get_cmd` (`0x0ba8`, matching `combDecodeCmd 6 (combExtractBits 6 22 ...)`),
- `c2_madd` (`0x0bf4`, with exact `qPicoRv32` RTL-cycle-balanced `360 + 3 == 363` `bltz a4`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside getSReg setSReg)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. Exact Core 2 Subroutine IO Traces & RTL-Cycle Model -/

/-- Exact IO trace of `c2_wait_ev` (`0x0af0 -> ret`). -/
def c2WaitEvTr (mask : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(0xaf0#32, .pure), (0xaf2#32, .evWait mask),
   (0xaf4#32, .evClr (mask.extractLsb' 0 24)), (0xaf6#32, .pure)]

/-- Exact IO trace of `c2_bcast_cmd` (`0x0e96 -> ret`). -/
def c2BcastCmdTr (cmd : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(0xe96#32, .fifoPush 0 cmd), (0xe98#32, .fifoPush 1 cmd), (0xe9a#32, .fifoPush 3 cmd),
   (0xe9c#32, .pure), (0xea0#32, .evSet 704#24), (0xea2#32, .pure)]

/-- Exact IO trace of `c2_pop_x18` (`0x0ac0 -> ret`, 4×-unrolled FIFO2 pop). -/
def c2PopX18Tr (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    let quad (a b c d : BitVec 32) : List (BitVec 32 × BioIoOp) :=
      [(0xac4#32, .fifoPop 2 a), (0xac6#32, .pure), (0xac8#32, .fifoPop 2 b), (0xaca#32, .pure),
       (0xacc#32, .fifoPop 2 c), (0xace#32, .pure), (0xad0#32, .fifoPop 2 d), (0xad2#32, .pure),
       (0xad4#32, .pure), (0xad6#32, .pure), (0xad8#32, .pure)]
    [(0xac0#32, .pure), (0xac2#32, .pure)] ++ quad x0 x1 x2 x3 ++ quad x4 x5 x6 x7 ++
      [(0xada#32, .pure)]
  | _ => []

/-- Exact IO trace of `c2_pop_x19` (`0x0adc -> ret`, 1×-looped FIFO3 pop). -/
def c2PopX19Tr (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0xadc#32, .pure), (0xade#32, .pure)] ++
  (xs.map fun v => [(0xae0#32, .fifoPop 3 v), (0xae2#32, .pure), (0xae4#32, .pure),
    (0xae6#32, .pure), (0xae8#32, .pure)]).flatten ++ [(0xaea#32, .pure)]

/-- Entry PC of `c2_push_x{16,17,18,19}` for `fid ∈ {0,1,2,3}`. -/
def c2PushBase (fid : FifoId) : Nat := 0xb68 + 16 * fid.val

/-- Exact IO trace of `c2_push_x{16..19}` (`c2PushBase fid -> ret`). -/
def c2PushFifoTr (fid : FifoId) (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let b := c2PushBase fid
  [(BitVec.ofNat 32 b, .pure), (BitVec.ofNat 32 (b + 2), .pure)] ++
  (xs.map fun v =>
    [(BitVec.ofNat 32 (b + 4), .pure), (BitVec.ofNat 32 (b + 6), .fifoPush fid v),
     (BitVec.ofNat 32 (b + 8), .pure), (BitVec.ofNat 32 (b + 10), .pure),
     (BitVec.ofNat 32 (b + 12), .pure)]).flatten ++
  [(BitVec.ofNat 32 (b + 14), .pure)]

/-- Exact pure-PC trace of one `DIVSTEP2_SWAR` block at base PC `b`. -/
def c2SwarStepPcs (b : Nat) : List (BitVec 32) :=
  [0x0, 0x4, 0x8, 0xa, 0xc, 0xe, 0x10, 0x14, 0x16, 0x18, 0x1c, 0x20, 0x24, 0x26, 0x28, 0x2c,
   0x2e, 0x30, 0x34, 0x36, 0x38, 0x3a].map fun o => BitVec.ofNat 32 (b + o)

/-- Exact pure-PC trace of `divsteps_swar_half` (`0x0710 -> ret`) for `is10 : Bool`
(`false` = 15 steps, `true` = 10 steps). -/
def c2DivstepsHalfTr (is10 : Bool) : List (BitVec 32 × BioIoOp) :=
  let startIdx := if is10 then 5 else 0
  let steps := ((List.range (15 - startIdx)).map fun i =>
    c2SwarStepPcs (0x718 + 60 * (startIdx + i))).flatten
  purePcs ([0x710#32, 0x712#32, 0x714#32] ++ steps ++
    ([0xa9c, 0xa9e, 0xaa0, 0xaa4, 0xaa6, 0xaa8, 0xaaa, 0xaac, 0xab0, 0xab2,
      0xab4, 0xab6, 0xab8, 0xaba, 0xabc, 0xabe].map (BitVec.ofNat 32)))

/-- Exact IO trace of `c2_sub_pop_x18_push_x16` (`0x0af8 -> ret`, limb-7-first). -/
def c2SubPopX18PushX16Tr (cVals gVals : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match pfSub8 cVals gVals, gVals with
  | [f0, f1, f2, f3, f4, f5, f6, f7], [g0, g1, g2, g3, g4, g5, g6, g7] =>
    let step (pc : Nat) (g f : BitVec 32) : List (BitVec 32 × BioIoOp) :=
      [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .fifoPop 2 g)] ++
      purePcs ([4, 8, 10, 12, 16, 18].map fun d => BitVec.ofNat 32 (pc + d)) ++
      [(BitVec.ofNat 32 (pc + 20), .fifoPush 0 f), (BitVec.ofNat 32 (pc + 22), .pure)]
    let tail := purePcs ([0xb54, 0xb56, 0xb58, 0xb5a].map (BitVec.ofNat 32))
    [(0xaf8#32, .pure), (0xafa#32, .fifoPop 2 g7)] ++
    purePcs ([0xafc, 0xb00, 0xb02, 0xb04, 0xb08, 0xb0a, 0xb0c, 0xb0e, 0xb10, 0xb14, 0xb18,
      0xb1c, 0xb1e, 0xb20, 0xb22].map (BitVec.ofNat 32)) ++
    step 0xb3c g0 f0 ++ tail ++
    step 0xb24 g1 f1 ++ step 0xb3c g2 f2 ++ tail ++
    step 0xb24 g3 f3 ++ step 0xb3c g4 f4 ++ tail ++
    step 0xb24 g5 f5 ++ step 0xb3c g6 f6 ++ tail ++
    [(0xb5c#32, .pure), (0xb60#32, .pure), (0xb62#32, .fifoPush 0 f7),
     (0xb64#32, .pure), (0xb66#32, .pure)]
  | _, _ => []

/-- Exact pure-PC trace of `c2_get_cmd` (`0x0ba8 -> ret`) for `isHi : Bool`. -/
def c2GetCmdTr (isHi : Bool) : List (BitVec 32 × BioIoOp) :=
  let hiPc := if isHi then [0xbac] else []
  let bitLoop := (List.replicate 6 [0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
    0xbd0, 0xbd2, 0xbd4, 0xbd6]).flatten
  purePcs (([0xba8, 0xbaa] ++ hiPc ++ [0xbb0, 0xbb4, 0xbb8, 0xbba] ++ bitLoop ++
    [0xbda, 0xbde, 0xbe0, 0xbe2, 0xbe4, 0xbe6, 0xbe8, 0xbea, 0xbec, 0xbf0]).map (BitVec.ofNat 32))

/-- Exact IO trace of `c2_madd` (`0x0bf4 -> ret`), capturing the RTL-cycle-balanced `bltz a4`. -/
noncomputable def c2MaddTr (neg : Bool) (isHi : Bool) (hasNext : Bool) (nextIsHi : Bool)
    (zVals cVals : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let dVals := pfDbl8 zVals
  let fEff := if neg then pfAdd8 dVals cVals else pfSub8 dVals cVals
  let gEff := if neg then pfSub8 dVals cVals else pfAdd8 dVals cVals
  let nextTr : List (BitVec 32 × BioIoOp) :=
    if hasNext then [(0xc0c#32, BioIoOp.pure), (0xc10#32, .pure)] ++ c2GetCmdTr nextIsHi ++
      [(0xc12#32, BioIoOp.pure)]
    else []
  let fArm : List (BitVec 32 × BioIoOp) :=
    if neg then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++ [(0xc30#32, BioIoOp.pure)]
    else [(0xc24#32, BioIoOp.pure)] ++ c2FeSubTr ++ [(0xc28#32, BioIoOp.pure), (0xc2a#32, .pure)]
  let gArm : List (BitVec 32 × BioIoOp) :=
    if neg then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++ [(0xc50#32, BioIoOp.pure)]
    else [(0xc44#32, BioIoOp.pure)] ++ c2FeAddTr ++ [(0xc48#32, BioIoOp.pure), (0xc4a#32, .pure)]
  let hiWait : List (BitVec 32 × BioIoOp) :=
    if isHi then [(0xc7c#32, BioIoOp.pure), (0xc7e#32, .pure)] ++ c2WaitEvTr 8#32 else []
  purePcs ([0xbf4, 0xbf6, 0xbf8, 0xbfa, 0xbfc, 0xbfe, 0xc00].map (BitVec.ofNat 32)) ++
  c2FeDblTr ++
  purePcs ([0xc04, 0xc08].map (BitVec.ofNat 32)) ++ nextTr ++
  purePcs ([0xc14, 0xc16].map (BitVec.ofNat 32)) ++ c2PopX18Tr cVals ++
  purePcs ([0xc18, 0xc1a, 0xc1c, 0xc1e, 0xc20].map (BitVec.ofNat 32)) ++ fArm ++
  [(0xc32#32, BioIoOp.pure)] ++ c2PushFifoTr 2 fEff ++
  [(0xc34#32, BioIoOp.pure), (0xc36#32, .evSet 4#24)] ++
  purePcs ([0xc38, 0xc3a, 0xc3c, 0xc3e, 0xc40].map (BitVec.ofNat 32)) ++ gArm ++
  [(0xc52#32, BioIoOp.pure)] ++ c2PushFifoTr 3 gEff ++
  [(0xc54#32, BioIoOp.pure), (0xc58#32, .evSet 256#24)] ++
  purePcs ([0xc5a, 0xc5e, 0xc62, 0xc66].map (BitVec.ofNat 32)) ++ feMulTr 2 ++
  [(0xc6a#32, BioIoOp.pure), (0xc6c#32, .pure)] ++ c2WaitEvTr 16#32 ++
  [(0xc6e#32, BioIoOp.pure), (0xc72#32, .pure)] ++ c2WaitEvTr 32#32 ++
  purePcs ([0xc74, 0xc76, 0xc7a].map (BitVec.ofNat 32)) ++ hiWait ++
  purePcs ([0xc80, 0xc82].map (BitVec.ofNat 32))

/-- Exact `qPicoRv32` zero-wait-state instruction cycle cost for Core 2's balanced `c2_madd`
dispatch (`fe_add` == `fe_sub` == 360 cycles; not-taken `bltz` + `c.nop` (+3 cyc) == taken `bltz`
(+3 cyc), so both arms execute in **363 cycles** + fixed `jal`/`j` overhead). -/
def c2RtlInsnCycles (pc nextPc : BitVec 32) : Nat :=
  match coreDecodeAt 2 pc.toNat with
  | none => 0
  | some d =>
    let mis32 := if d.size = 4 ∧ pc.toNat % 4 = 2 then 1 else 0
    match d.instr.op with
    | .BLT _ _ _ | .BEQ _ _ _ | .BNE _ _ _ | .BGE _ _ _ =>
      let taken := nextPc != pc + BitVec.ofNat 32 d.size
      (if taken then 6 else 3) + mis32
    | .JAL _ _ | .JALR _ _ _ => 4 + mis32
    | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _ => 7 + mis32
    | .LW _ _ | .SW _ _ => 5 + mis32
    | _ => 3 + mis32

/-- Sum of `qPicoRv32` RTL cycles along a PC trace `pcs` terminating at `endPc`. -/
def c2RtlTraceCycles : List (BitVec 32) → BitVec 32 → Nat
  | [], _ => 0
  | [p], endPc => c2RtlInsnCycles p endPc
  | p :: q :: rest, endPc => c2RtlInsnCycles p q + c2RtlTraceCycles (q :: rest) endPc

private theorem c2RtlTraceCycles_app (a b : List (BitVec 32)) (hb : b ≠ []) (endPc : BitVec 32) :
    c2RtlTraceCycles (a ++ b) endPc =
      c2RtlTraceCycles a (b.head hb) + c2RtlTraceCycles b endPc := by
  induction a with
  | nil => simp [c2RtlTraceCycles]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact absurd rfl hb
      | cons y ys => simp [c2RtlTraceCycles]
    | cons x2 xs2 =>
      simp only [List.cons_append, c2RtlTraceCycles]
      rw [← List.cons_append, ih, Nat.add_assoc]

private theorem c2RtlInsnCycles_0x106 (retPc : BitVec 32) :
    c2RtlInsnCycles 0x106#32 retPc = c2RtlInsnCycles 0x106#32 0#32 := rfl

private theorem c2RtlInsnCycles_0x1ba (retPc : BitVec 32) :
    c2RtlInsnCycles 0x1ba#32 retPc = c2RtlInsnCycles 0x1ba#32 0#32 := rfl

private theorem c2FeAdd_rtlCycles_0 (retPc : BitVec 32) :
    c2RtlTraceCycles (c2FeAddTr.map Prod.fst) retPc =
      c2RtlTraceCycles (c2FeAddTr.map Prod.fst) 0#32 := by
  have hAddSplit : c2FeAddTr.map Prod.fst =
      (c2FeAddTr.map Prod.fst).dropLast ++ [0x106#32] := rfl
  conv => lhs; rw [hAddSplit]
  conv => rhs; rw [hAddSplit]
  rw [c2RtlTraceCycles_app _ [0x106#32] (by decide),
    c2RtlTraceCycles_app _ [0x106#32] (by decide)]
  simp only [c2RtlTraceCycles, c2RtlInsnCycles_0x106]

private theorem c2FeSub_rtlCycles_0 (retPc : BitVec 32) :
    c2RtlTraceCycles (c2FeSubTr.map Prod.fst) retPc =
      c2RtlTraceCycles (c2FeSubTr.map Prod.fst) 0#32 := by
  have hSubSplit : c2FeSubTr.map Prod.fst =
      (c2FeSubTr.map Prod.fst).dropLast ++ [0x1ba#32] := rfl
  conv => lhs; rw [hSubSplit]
  conv => rhs; rw [hSubSplit]
  rw [c2RtlTraceCycles_app _ [0x1ba#32] (by decide),
    c2RtlTraceCycles_app _ [0x1ba#32] (by decide)]
  simp only [c2RtlTraceCycles, c2RtlInsnCycles_0x1ba]

/-- **Exact RTL-Cycle Balance of `fe_add` vs `fe_sub` (`c2FeAdd_eq_c2FeSub_rtlCycles`):**
Both `c2FeAddTr` and `c2FeSubTr` execute in identical `qPicoRv32` RTL cycle counts (360 cycles
with 0-wait local SRAM), and both arms of `c2_madd`'s `bltz a4` (`fe_sub + c.nop` vs taken
`bltz + fe_add`) take the exact same total RTL cycles (`360 + 3 == 363` + call/jump). -/
theorem c2FeAdd_eq_c2FeSub_rtlCycles (retPc : BitVec 32) :
    c2RtlTraceCycles (c2FeAddTr.map Prod.fst) retPc =
      c2RtlTraceCycles (c2FeSubTr.map Prod.fst) retPc := by
  have hEq0 : c2RtlTraceCycles (c2FeAddTr.map Prod.fst) 0#32 =
      c2RtlTraceCycles (c2FeSubTr.map Prod.fst) 0#32 := rfl
  rw [c2FeAdd_rtlCycles_0, c2FeSub_rtlCycles_0, hEq0]

theorem c2Madd_bltz_rtl_balanced (neg : Bool) :
    let fPcs := (if neg then [0xc20#32, 0xc2c#32] ++ c2FeAddTr.map Prod.fst ++ [0xc30#32]
      else [0xc20#32, 0xc24#32] ++ c2FeSubTr.map Prod.fst ++ [0xc28#32, 0xc2a#32])
    let gPcs := (if neg then [0xc40#32, 0xc4c#32] ++ c2FeSubTr.map Prod.fst ++ [0xc50#32]
      else [0xc40#32, 0xc44#32] ++ c2FeAddTr.map Prod.fst ++ [0xc48#32, 0xc4a#32])
    c2RtlTraceCycles fPcs 0xc32#32 = c2RtlTraceCycles
      ([0xc20#32, 0xc2c#32] ++ c2FeAddTr.map Prod.fst ++ [0xc30#32]) 0xc32#32 ∧
    c2RtlTraceCycles gPcs 0xc52#32 = c2RtlTraceCycles
      ([0xc40#32, 0xc4c#32] ++ c2FeSubTr.map Prod.fst ++ [0xc50#32]) 0xc52#32 := by
  have hAddNe : c2FeAddTr.map Prod.fst ≠ [] := by decide
  have hSubNe : c2FeSubTr.map Prod.fst ≠ [] := by decide
  have hAddH : (c2FeAddTr.map Prod.fst).head hAddNe = 0x54#32 := rfl
  have hSubH : (c2FeSubTr.map Prod.fst).head hSubNe = 0x108#32 := rfl
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rw [c2RtlTraceCycles_app _ [0xc28#32, 0xc2a#32] (by decide),
        c2RtlTraceCycles_app [0xc20#32, 0xc24#32] _ hSubNe,
        c2RtlTraceCycles_app _ [0xc30#32] (by decide),
        c2RtlTraceCycles_app [0xc20#32, 0xc2c#32] _ hAddNe,
        hSubH, hAddH,
        c2FeSub_rtlCycles_0, c2FeAdd_rtlCycles_0, c2FeAdd_eq_c2FeSub_rtlCycles 0#32]
      have h1 : c2RtlTraceCycles [0xc20#32, 0xc24#32] 0x108#32 +
          c2RtlTraceCycles [0xc28#32, 0xc2a#32] 0xc32#32 =
          c2RtlTraceCycles [0xc20#32, 0xc2c#32] 0x54#32 +
          c2RtlTraceCycles [0xc30#32] 0xc32#32 := rfl
      omega
    · rw [c2RtlTraceCycles_app _ [0xc48#32, 0xc4a#32] (by decide),
        c2RtlTraceCycles_app [0xc40#32, 0xc44#32] _ hAddNe,
        c2RtlTraceCycles_app _ [0xc50#32] (by decide),
        c2RtlTraceCycles_app [0xc40#32, 0xc4c#32] _ hSubNe,
        hAddH, hSubH,
        c2FeAdd_rtlCycles_0, c2FeSub_rtlCycles_0, c2FeAdd_eq_c2FeSub_rtlCycles 0#32]
      have h2 : c2RtlTraceCycles [0xc40#32, 0xc44#32] 0x54#32 +
          c2RtlTraceCycles [0xc48#32, 0xc4a#32] 0xc52#32 =
          c2RtlTraceCycles [0xc40#32, 0xc4c#32] 0x108#32 +
          c2RtlTraceCycles [0xc50#32] 0xc52#32 := rfl
      omega
  · exact ⟨rfl, rfl⟩

end

/-! ## 2. Decoded Blocks, Certificates & Basic Core 2 Subroutines -/

private noncomputable def c2WaitPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0xaf0, .bin .add .x27 .x0 .x10, 2)]

private noncomputable def c2WaitPostOps : List (Nat × MiniOp4 × Nat) :=
  [(0xaf4, .evClr .x10, 2)]

private noncomputable def c2BcastOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe96, .fifoPush 0 .x10, 2), (0xe98, .fifoPush 1 .x10, 2), (0xe9a, .fifoPush 3 .x10, 2),
   (0xe9c, .imm .addi .x13 .x0 704, 4), (0xea0, .evSet .x13, 2)]

private noncomputable def c2Pop18InitOps : List (Nat × MiniOp4 × Nat) :=
  [(0xac0, .bin .add .x12 .x0 .x10, 2), (0xac2, .imm .addi .x11 .x0 2, 2)]

private noncomputable def c2Pop18StepOps : List (Nat × MiniOp4 × Nat) :=
  [(0xac4, .fifoPop .x14 2, 2), (0xac6, .sw .x14 .x12 0, 2),
   (0xac8, .fifoPop .x14 2, 2), (0xaca, .sw .x14 .x12 4, 2),
   (0xacc, .fifoPop .x14 2, 2), (0xace, .sw .x14 .x12 8, 2),
   (0xad0, .fifoPop .x14 2, 2), (0xad2, .sw .x14 .x12 12, 2),
   (0xad4, .imm .addi .x12 .x12 16, 2), (0xad6, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c2Pop19InitOps : List (Nat × MiniOp4 × Nat) :=
  [(0xadc, .bin .add .x12 .x0 .x10, 2), (0xade, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c2Pop19StepOps : List (Nat × MiniOp4 × Nat) :=
  [(0xae0, .fifoPop .x14 3, 2), (0xae2, .sw .x14 .x12 0, 2),
   (0xae4, .imm .addi .x12 .x12 4, 2), (0xae6, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c2PushInitOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b, .bin .add .x12 .x0 .x10, 2), (b + 2, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c2PushStepOps (b : Nat) (fid : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(b + 4, .lw .x14 .x12 0, 2), (b + 6, .fifoPush fid .x14, 2),
   (b + 8, .imm .addi .x12 .x12 4, 2), (b + 10, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c2SwarInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x710, .imm .addi .x8 .x0 1, 2), (0x712, .imm .lui .x9 .x0 16, 2)]

private noncomputable def c2SwarStepOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b, .imm .slli .x13 .x12 31, 4), (b + 0x4, .imm .srai .x14 .x10 31, 4),
   (b + 0x8, .imm .srai .x13 .x13 31, 2), (b + 0xa, .bin .and .x14 .x14 .x13, 2),
   (b + 0xc, .bin .xor .x10 .x10 .x14, 2), (b + 0xe, .imm .addi .x10 .x10 (-1), 2),
   (b + 0x10, .bin .and .x15 .x11 .x13, 4), (b + 0x14, .bin .xor .x15 .x15 .x14, 2),
   (b + 0x16, .bin .sub .x15 .x15 .x14, 2), (b + 0x18, .bin .xor .x3 .x11 .x12, 4),
   (b + 0x1c, .bin .and .x3 .x3 .x14, 4), (b + 0x20, .bin .xor .x11 .x11 .x3, 4),
   (b + 0x24, .bin .add .x12 .x12 .x15, 2), (b + 0x26, .imm .srai .x12 .x12 1, 2),
   (b + 0x28, .bin .and .x15 .x8 .x13, 4), (b + 0x2c, .bin .xor .x15 .x15 .x14, 2),
   (b + 0x2e, .bin .sub .x15 .x15 .x14, 2), (b + 0x30, .bin .xor .x13 .x8 .x9, 4),
   (b + 0x34, .bin .and .x13 .x13 .x14, 2), (b + 0x36, .bin .xor .x8 .x8 .x13, 2),
   (b + 0x38, .bin .add .x9 .x9 .x15, 2), (b + 0x3a, .imm .slli .x8 .x8 1, 2)]

private noncomputable def c2SwarUnpackOps : List (Nat × MiniOp4 × Nat) :=
  [(0xa9c, .imm .lui .x14 .x0 6, 2), (0xa9e, .bin .add .x15 .x0 .x9, 2),
   (0xaa0, .bin .add .x13 .x8 .x14, 4), (0xaa4, .imm .slli .x13 .x13 16, 2),
   (0xaa6, .imm .srli .x13 .x13 16, 2), (0xaa8, .bin .sub .x13 .x13 .x14, 2),
   (0xaaa, .bin .sub .x8 .x8 .x13, 2), (0xaac, .imm .lui .x3 .x0 393216, 4),
   (0xab0, .bin .add .x8 .x8 .x3, 2), (0xab2, .imm .srli .x8 .x8 16, 2),
   (0xab4, .bin .sub .x8 .x8 .x14, 2), (0xab6, .imm .slli .x15 .x15 16, 2),
   (0xab8, .imm .srai .x15 .x15 16, 2), (0xaba, .bin .sub .x9 .x9 .x15, 2),
   (0xabc, .imm .srai .x9 .x9 16, 2)]

set_option maxRecDepth 4000 in
private theorem c2Basic_dec :
    decodeSLBlock4 2 0xaf0 1 = some c2WaitPreOps ∧
    checkEvWait4At 2 0xaf2 .x11 2 = true ∧
    decodeSLBlock4 2 0xaf4 1 = some c2WaitPostOps ∧
    checkJalr4At 2 0xaf6 .x1 = true ∧
    decodeSLBlock4 2 0xe96 5 = some c2BcastOps ∧
    checkJalr4At 2 0xea2 .x1 = true ∧
    decodeSLBlock4 2 0xac0 2 = some c2Pop18InitOps ∧
    decodeSLBlock4 2 0xac4 10 = some c2Pop18StepOps ∧
    checkBranch4At 2 0xad8 1 .x11 .x0 (-20) 2 = true ∧
    checkJalr4At 2 0xada .x1 = true ∧
    decodeSLBlock4 2 0xadc 2 = some c2Pop19InitOps ∧
    decodeSLBlock4 2 0xae0 4 = some c2Pop19StepOps ∧
    checkBranch4At 2 0xae8 1 .x11 .x0 (-8) 2 = true ∧
    checkJalr4At 2 0xaea .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c2Push_dec (fid : FifoId) :
    decodeSLBlock4 2 (c2PushBase fid) 2 = some (c2PushInitOps (c2PushBase fid)) ∧
    decodeSLBlock4 2 (c2PushBase fid + 4) 4 = some (c2PushStepOps (c2PushBase fid) fid) ∧
    checkBranch4At 2 (c2PushBase fid + 12) 1 .x11 .x0 (-8) 2 = true ∧
    checkJalr4At 2 (c2PushBase fid + 14) .x1 = true := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp only [c2PushBase]
    exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem c2Swar_dec :
    decodeSLBlock4 2 0x710 2 = some c2SwarInitOps ∧
    checkBranch4At 2 0x714 0 .x7 .x0 304 4 = true ∧
    (∀ i : Fin 15, decodeSLBlock4 2 (0x718 + 60 * i.val) 22 =
      some (c2SwarStepOps (0x718 + 60 * i.val))) ∧
    decodeSLBlock4 2 0xa9c 15 = some c2SwarUnpackOps ∧
    checkJalr4At 2 0xabe .x1 = true :=
  ⟨rfl, rfl, fun ⟨i, hi⟩ => by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
    | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => dsimp only; rfl,
   rfl, rfl⟩

public section

/-- **Core 2 `c2_wait_ev` (`0x0af0 -> ret`):** waits on `eventMask = a0`, clears `a0[23:0]`. -/
theorem c2_wait_ev_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0af0#32) (hmask : c0.regs.X10 ≠ 0#32) :
    CoreIoExec 2 (c2WaitEvTr c0.regs.X10)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => ∃ v : BitVec 32,
        c = { c0 with
          pc := c0.regs.X1 &&& ~~~1#32
          regs := { c0.regs with X11 := v }
          eventMask := c0.regs.X10 } ∧ im = im0) := by
  have h1 := coreIoExec_of_slBlock4 2 1 0xaf0 c2WaitPreOps c0 im0 [] c2Basic_dec.1
    hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c2WaitPreOps, Mini4Pre, execMini4]; trivial)
  have he1 := h1.1
  dsimp only [evalSLBlock4, c2WaitPreOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at he1
  simp only [hpc, BitVec.zero_add,
    show (0xaf0#32 : BitVec 32) + 2#32 = 0xaf2#32 from by decide] at he1
  let c1 : BioCoreState := { c0 with pc := 0xaf2#32, eventMask := c0.regs.X10 }
  have hW := coreIoExec_evWait4 2 0xaf2 .x11 2 0xaf4#32 c1 im0 c2Basic_dec.2.1 (by decide)
    hmask hload hnt hnp rfl
  have hPost : ∀ v : BitVec 32,
      CoreIoExec 2 [(0xaf4#32, .evClr (c0.regs.X10.extractLsb' 0 24)), (0xaf6#32, .pure)]
        (fun c im => c = { setSReg c1 .x11 v with pc := 0xaf4#32 } ∧ im = im0)
        (fun c im => ∃ v' : BitVec 32,
          c = { c0 with
            pc := c0.regs.X1 &&& ~~~1#32
            regs := { c0.regs with X11 := v' }
            eventMask := c0.regs.X10 } ∧ im = im0) := fun v => by
    let c2 : BioCoreState := { setSReg c1 .x11 v with pc := 0xaf4#32 }
    have h2 := coreIoExec_of_slBlock4 2 1 0xaf4 c2WaitPostOps c2 im0 [] c2Basic_dec.2.2.1
      hload hnt hnp rfl (by dsimp only [SLBlock4Pre, c2WaitPostOps, Mini4Pre, execMini4]; trivial)
    have he2 := h2.1
    dsimp only [evalSLBlock4, c2WaitPostOps, execMini4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c2, c1] at he2
    simp only [show (0xaf4#32 : BitVec 32) + 2#32 = 0xaf6#32 from by decide] at he2
    let c3 : BioCoreState := { c2 with pc := 0xaf6#32 }
    have hR := coreIoExec_jalr4 2 0xaf6 .x1 c3 im0 c2Basic_dec.2.2.2.1 hload hnt hnp rfl
    exact (he2.trans hR).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => ⟨v, hc, him⟩)
  exact ((he1.trans hW).trans ((coreIoExec_exists_left hPost).conseq
    (fun _ _ ⟨⟨v, hc⟩, him⟩ => ⟨v, hc, him⟩) (fun _ _ h => h)))

/-- **Core 2 `c2_bcast_cmd` (`0x0e96 -> ret`):** broadcasts `a0` to FIFO0/1/3, sets ev6|ev7. -/
theorem c2_bcast_cmd_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e96#32) :
    ∃ cF : BioCoreState,
      CoreIoExec 2 (c2BcastCmdTr c0.regs.X10) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = c0.regs.X1 &&& ~~~1#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X10 = c0.regs.X10 := by
  have h1 := coreIoExec_of_slBlock4 2 5 0xe96 c2BcastOps c0 im0 [] c2Basic_dec.2.2.2.2.1
    hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c2BcastOps, Mini4Pre, execMini4]; trivial)
  have he1 := h1.1
  dsimp only [evalSLBlock4, c2BcastOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at he1
  simp only [hpc, BitVec.zero_add,
    show (704 : Int64).toBitVec.setWidth 32 = 704#32 from by decide,
    show (704#32 : BitVec 32).extractLsb' 0 24 = 704#24 from by decide,
    show (0xe96#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 = 0xea2#32 from by decide] at he1
  let c1 : BioCoreState := { c0 with pc := 0xea2#32, regs := { c0.regs with X13 := 704#32 } }
  have hR := coreIoExec_jalr4 2 0xea2 .x1 c1 im0 c2Basic_dec.2.2.2.2.2.1 hload hnt hnp rfl
  exact ⟨_, he1.trans hR, hnt, hnp, rfl, rfl, rfl, rfl⟩

end

/-! ## 3. Core 2 FIFO Pop/Push & SWAR `divsteps_swar_half` -/

private theorem bv32_ofNat_sub1_c2 (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 32) :
    BitVec.ofNat 32 k + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
  have hm : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hm, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv32_idx_add_c2 (p : BitVec 32) (k : Nat)
    (hHi : p.toNat + 4 * k < 0x1000) (hAl : p.toNat % 4 = 0) :
    ((p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = p.toNat / 4 + k := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  omega

private theorem isCoreStackAddr_add_c2 {p : BitVec 32} {k : Nat}
    (hLo : coreStackBase 2 ≤ p.toNat) (hHi : p.toNat + 4 * k < 0x1000) (hAl : p.toNat % 4 = 0) :
    isCoreStackAddr 2 (p + BitVec.ofNat 32 (4 * k)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem isLocalWordAddr_add_c2 {p : BitVec 32} {k : Nat}
    (hHi : p.toNat + 4 * k < 0x1000) (hAl : p.toNat % 4 = 0) :
    isLocalWordAddr (p + BitVec.ofNat 32 (4 * k)) := by
  refine ⟨?_, ?_⟩ <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem writeWord_idx_ne_c2 {p q : BitVec 32} {i j : Nat}
    (hpHi : p.toNat + 4 * i < 0x1000) (hpAl : p.toNat % 4 = 0)
    (hqHi : q.toNat + 4 * j < 0x1000) (hqAl : q.toNat % 4 = 0)
    (hne : p.toNat / 4 + i ≠ q.toNat / 4 + j) :
    (p + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
      (q + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [bv32_idx_add_c2 p i hpHi hpAl, bv32_idx_add_c2 q j hqHi hqAl] at ht
  exact hne ht

private theorem pre_c2Pop19Step (c0 : BioCoreState) (im0 : Imem) (x : BitVec 32) (k : Int64)
    (hs : isCoreStackAddr 2 c0.regs.X12) :
    SLBlock4Pre 2 [(0xae0, .fifoPop .x14 3, 2), (0xae2, .sw .x14 .x12 0, 2),
      (0xae4, .imm .addi .x12 .x12 4, 2), (0xae6, .imm .addi .x11 .x11 k, 2)] c0 im0 [x] := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    h0, BitVec.add_zero]
  exact ⟨List.cons_ne_nil _ _, hs, trivial, trivial, trivial⟩

private theorem eval_c2Pop19Step (c0 : BioCoreState) (im0 : Imem) (x : BitVec 32)
    (hpc : c0.pc = 0xae0#32) (k : Int64) (p p' cnt' : BitVec 32)
    (hp : c0.regs.X12 = p) (hp' : p + 4#32 = p')
    (hcnt' : c0.regs.X11 + k.toBitVec.setWidth 32 = cnt') :
    evalSLBlock4 [(0xae0, .fifoPop .x14 3, 2), (0xae2, .sw .x14 .x12 0, 2),
        (0xae4, .imm .addi .x12 .x12 4, 2), (0xae6, .imm .addi .x11 .x11 k, 2)] c0 im0 [x] =
      ({ c0 with pc := 0xae8#32, regs := { c0.regs with X11 := cnt', X12 := p', X14 := x } },
       im0.writeWord (p.extractLsb' 2 10) x,
       [], [(0xae0#32, .fifoPop 3 x), (0xae2#32, .pure), (0xae4#32, .pure), (0xae6#32, .pure)]) :=
         by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hpc2 : (0xae0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0xae8#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    List.headD_cons, List.tail_cons, hpc, h0, h4, BitVec.add_zero, hp, hp', hcnt', hpc2]

private theorem pre_c2Pop18Step (c : BioCoreState) (im : Imem) (a b c' d : BitVec 32) (k : Int64)
    (h0 : isCoreStackAddr 2 c.regs.X12) (h1 : isCoreStackAddr 2 (c.regs.X12 + 4#32))
    (h2 : isCoreStackAddr 2 (c.regs.X12 + 8#32)) (h3 : isCoreStackAddr 2 (c.regs.X12 + 12#32)) :
    SLBlock4Pre 2 [(0xac4, .fifoPop .x14 2, 2), (0xac6, .sw .x14 .x12 0, 2),
      (0xac8, .fifoPop .x14 2, 2), (0xaca, .sw .x14 .x12 4, 2),
      (0xacc, .fifoPop .x14 2, 2), (0xace, .sw .x14 .x12 8, 2),
      (0xad0, .fifoPop .x14 2, 2), (0xad2, .sw .x14 .x12 12, 2),
      (0xad4, .imm .addi .x12 .x12 16, 2), (0xad6, .imm .addi .x11 .x11 k, 2)] c im [a, b, c', d] :=
        by
  have hz : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    List.tail_cons, hz, h4, h8, h12, BitVec.add_zero]
  exact ⟨List.cons_ne_nil _ _, h0, List.cons_ne_nil _ _, h1, List.cons_ne_nil _ _, h2,
    List.cons_ne_nil _ _, h3, trivial, trivial, trivial⟩

private theorem eval_c2Pop18Step (c : BioCoreState) (im : Imem) (a b c' d : BitVec 32)
    (hpc : c.pc = 0xac4#32) (k : Int64) (p0 p1 p2 p3 p' cnt' : BitVec 32)
    (hp0 : c.regs.X12 = p0) (hp1 : p0 + 4#32 = p1)
    (hp2 : p0 + 8#32 = p2) (hp3 : p0 + 12#32 = p3)
    (hp' : p0 + 16#32 = p') (hcnt' : c.regs.X11 + k.toBitVec.setWidth 32 = cnt') :
    evalSLBlock4 [(0xac4, .fifoPop .x14 2, 2), (0xac6, .sw .x14 .x12 0, 2),
        (0xac8, .fifoPop .x14 2, 2), (0xaca, .sw .x14 .x12 4, 2),
        (0xacc, .fifoPop .x14 2, 2), (0xace, .sw .x14 .x12 8, 2),
        (0xad0, .fifoPop .x14 2, 2), (0xad2, .sw .x14 .x12 12, 2),
        (0xad4, .imm .addi .x12 .x12 16, 2), (0xad6, .imm .addi .x11 .x11 k, 2)] c im [a, b, c',
          d] =
      ({ c with pc := 0xad8#32, regs := { c.regs with X11 := cnt', X12 := p', X14 := d } },
       (((im.writeWord (p0.extractLsb' 2 10) a).writeWord (p1.extractLsb' 2 10) b).writeWord
         (p2.extractLsb' 2 10) c').writeWord (p3.extractLsb' 2 10) d,
       [], [(0xac4#32, .fifoPop 2 a), (0xac6#32, .pure), (0xac8#32, .fifoPop 2 b),
         (0xaca#32, .pure),
         (0xacc#32, .fifoPop 2 c'), (0xace#32, .pure), (0xad0#32, .fifoPop 2 d), (0xad2#32, .pure),
         (0xad4#32, .pure), (0xad6#32, .pure)]) := by
  have hz : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hpc2 : (0xac4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 = 0xad8#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    List.headD_cons, List.tail_cons, hpc, hz, h4, h8, h12, h16, BitVec.add_zero,
    hp0, hp1, hp2, hp3, hp', hcnt', hpc2]

private theorem c2Pop19Loop_exec (p0 : BitVec 32)
    (hLo : coreStackBase 2 ≤ p0.toNat) (hHi : p0.toNat + 32 ≤ 0x1000) (hAl : p0.toNat % 4 = 0)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (c0 : BioCoreState) (im0 : Imem)
    (xs : List (BitVec 32)) (hxl : xs.length = k)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0xae0#32) (h11 : c0.regs.X11 = BitVec.ofNat 32 k)
    (h12 : c0.regs.X12 = p0 + BitVec.ofNat 32 (4 * (8 - k))) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2
        ((xs.map fun v => [(0xae0#32, .fifoPop 3 v), (0xae2#32, .pure), (0xae4#32, .pure),
          (0xae6#32, .pure), (0xae8#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (p0 + BitVec.ofNat 32 (4 * (8 - k))) k = xs ∧
      imemAgreeOutside im0 imF (p0.toNat / 4 + (8 - k)) (p0.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = 0xaea#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  induction k generalizing c0 im0 xs with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, rest⟩
    · simp at hxl
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hadd : p0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
        p0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hcnt' : c0.regs.X11 + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 m := by
      rw [h11, hm1]; exact bv32_ofNat_sub1_c2 (m + 1) (by omega) (by omega)
    have hp12' : c0.regs.X12 + 4#32 = p0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [h12, hadd]
    have hS := coreIoExec_of_slBlock4 2 4 0xae0 c2Pop19StepOps c0 im0 [x]
      c2Basic_dec.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
      (pre_c2Pop19Step c0 im0 x (-1) (by rw [h12]; exact isCoreStackAddr_add_c2 hLo (by omega) hAl))
    let im1 := im0.writeWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) x
    let c1 : BioCoreState := { c0 with
      pc := 0xae8#32
      regs := { c0.regs with
        X11 := BitVec.ofNat 32 m, X12 := p0 + BitVec.ofNat 32 (4 * (8 - m)), X14 := x } }
    have heqS : evalSLBlock4 c2Pop19StepOps c0 im0 [x] =
        (c1, im1, [], [(0xae0#32, .fifoPop 3 x), (0xae2#32, .pure),
          (0xae4#32, .pure), (0xae6#32, .pure)]) :=
      eval_c2Pop19Step c0 im0 x hpc (-1) _ _ _ h12 hadd hcnt'
    rw [heqS] at hS
    dsimp only at hS
    have heS := hS.1
    have hld1 := hS.2.1
    have hBr := coreIoExec_branch4_tgt 2 0xae8 1 .x11 .x0 (-8) 2 0xae0#32 0xaea#32 c1 im1
      c2Basic_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hIdx := bv32_idx_add_c2 p0 (8 - (m + 1)) (by omega) hAl
    have hag01 : imemAgreeOutside im0 im1 (p0.toNat / 4 + (8 - (m + 1)))
        (p0.toNat / 4 + (8 - (m + 1)) + 1) :=
      imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      subst hnil
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0xaea#32 }, im1, heS.trans hBr, ?_, hag01, hld1, hnt, hnp,
        rfl, rfl, rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      obtain ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0xae0#32 } im1 rest (by simpa using hxl)
          hld1 hnt hnp rfl rfl rfl
      refine ⟨cF, imF, by
          simpa [List.map_cons, List.flatten_cons, List.append_assoc] using
            (heS.trans hBr).trans heR,
        ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩
      conv => lhs; unfold readWords
      rw [hadd, hrR, hag1F _ (.inl (by omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]

private theorem c2Push_brTgt1 (fid : FifoId) :
    (BitVec.ofNat 32 (c2PushBase fid + 12) + (-8 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (c2PushBase fid + 4) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only [c2PushBase]; decide

private theorem c2Push_brTgt2 (fid : FifoId) :
    BitVec.ofNat 32 (c2PushBase fid + 12) + 2#32 = BitVec.ofNat 32 (c2PushBase fid + 14) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only [c2PushBase]; decide

private theorem c2PushLoop_exec (fid : FifoId) (p0 : BitVec 32)
    (hHi : p0.toNat + 32 ≤ 0x1000) (hAl : p0.toNat % 4 = 0)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (c0 : BioCoreState) (im0 : Imem)
    (xs : List (BitVec 32)) (hxl : xs.length = k)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (c2PushBase fid + 4))
    (h11 : c0.regs.X11 = BitVec.ofNat 32 k)
    (h12 : c0.regs.X12 = p0 + BitVec.ofNat 32 (4 * (8 - k)))
    (hX : readWords im0 (p0 + BitVec.ofNat 32 (4 * (8 - k))) k = xs) :
    let b := c2PushBase fid
    ∃ cF : BioCoreState,
      CoreIoExec 2
        ((xs.map fun v =>
          [(BitVec.ofNat 32 (b + 4), .pure), (BitVec.ofNat 32 (b + 6), .fifoPush fid v),
           (BitVec.ofNat 32 (b + 8), .pure), (BitVec.ofNat 32 (b + 10), .pure),
           (BitVec.ofNat 32 (b + 12), .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = BitVec.ofNat 32 (b + 14) ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X10 = c0.regs.X10 := by
  intro b
  induction k generalizing c0 xs with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, rest⟩
    · simp at hxl
    have hx : im0.readWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) = x := by
      simp only [readWords, List.cons.injEq] at hX; exact hX.1
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hadd : p0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
        p0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hS := coreIoExec_of_slBlock4 2 4 (b + 4) (c2PushStepOps b fid) c0 im0 []
      (c2Push_dec fid).2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2PushStepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h0, BitVec.add_zero, h12]
        exact ⟨isLocalWordAddr_add_c2 (by omega) hAl, trivial, trivial, trivial, trivial⟩)
    have heS := hS.1
    dsimp only [evalSLBlock4, c2PushStepOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at heS
    have hcnt' : c0.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [h11]; exact bv32_ofNat_sub1_c2 (m + 1) (by omega) (by omega)
    have hrx : im0.readWord ((c0.regs.X12 + 0#32).extractLsb' 2 10) = x := by
      rw [BitVec.add_zero, h12, hx]
    have hp12' : c0.regs.X12 + 4#32 = p0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [h12, hadd]
    have hpc12 : BitVec.ofNat 32 (c2PushBase fid + 4) + 2#32 + 2#32 + 2#32 + 2#32 =
        BitVec.ofNat 32 (c2PushBase fid + 12) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    simp only [h0, h4, hm1, hcnt', hpc, b, hpc12] at heS
    rw [hrx, hp12'] at heS
    let c1 : BioCoreState := { c0 with
      pc := BitVec.ofNat 32 (b + 12)
      regs := { c0.regs with
        X11 := BitVec.ofNat 32 m, X12 := p0 + BitVec.ofNat 32 (4 * (8 - m)), X14 := x } }
    have hBr := coreIoExec_branch4_tgt 2 (b + 12) 1 .x11 .x0 (-8) 2
      (BitVec.ofNat 32 (b + 4)) (BitVec.ofNat 32 (b + 14)) c1 im0 (c2Push_dec fid).2.2.1
      (c2Push_brTgt1 fid) (c2Push_brTgt2 fid) hload hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    cases m with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      subst hnil
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      exact ⟨{ c1 with pc := BitVec.ofNat 32 (b + 14) }, heS.trans hBr, hnt, hnp, rfl, rfl, rfl,
        rfl⟩
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      have hRest : readWords im0 (p0 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))) (m' + 1) = rest := by
        simp only [readWords, hadd, List.cons.injEq] at hX; exact hX.2
      obtain ⟨cF, heR, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩ :=
        ih (by omega) (by omega) { c1 with pc := BitVec.ofNat 32 (b + 4) } rest
          (by simpa using hxl) hnt hnp rfl rfl rfl hRest
      exact ⟨cF, by
          simpa [List.map_cons, List.flatten_cons, List.append_assoc] using
            (heS.trans hBr).trans heR,
        hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩

private theorem pre_c2SwarStep (b : Nat) (c0 : BioCoreState) (im0 : Imem) (k : Int64) :
    SLBlock4Pre 2
      [(b, .imm .slli .x13 .x12 31, 4), (b + 0x4, .imm .srai .x14 .x10 31, 4),
       (b + 0x8, .imm .srai .x13 .x13 31, 2), (b + 0xa, .bin .and .x14 .x14 .x13, 2),
       (b + 0xc, .bin .xor .x10 .x10 .x14, 2), (b + 0xe, .imm .addi .x10 .x10 k, 2),
       (b + 0x10, .bin .and .x15 .x11 .x13, 4), (b + 0x14, .bin .xor .x15 .x15 .x14, 2),
       (b + 0x16, .bin .sub .x15 .x15 .x14, 2), (b + 0x18, .bin .xor .x3 .x11 .x12, 4),
       (b + 0x1c, .bin .and .x3 .x3 .x14, 4), (b + 0x20, .bin .xor .x11 .x11 .x3, 4),
       (b + 0x24, .bin .add .x12 .x12 .x15, 2), (b + 0x26, .imm .srai .x12 .x12 1, 2),
       (b + 0x28, .bin .and .x15 .x8 .x13, 4), (b + 0x2c, .bin .xor .x15 .x15 .x14, 2),
       (b + 0x2e, .bin .sub .x15 .x15 .x14, 2), (b + 0x30, .bin .xor .x13 .x8 .x9, 4),
       (b + 0x34, .bin .and .x13 .x13 .x14, 2), (b + 0x36, .bin .xor .x8 .x8 .x13, 2),
       (b + 0x38, .bin .add .x9 .x9 .x15, 2), (b + 0x3a, .imm .slli .x8 .x8 1, 2)] c0 im0 [] := by
  simp only [SLBlock4Pre, Mini4Pre]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩

private theorem eval_c2SwarStep (b : Nat) (c0 : BioCoreState) (im0 : Imem) (st : SwarRegState)
    (k : Int64) (v : BitVec 32) (hv : k.toBitVec.setWidth 32 = v)
    (hpc : c0.pc = BitVec.ofNat 32 b)
    (hm : c0.regs.X10 = st.m) (hf : c0.regs.X11 = st.f0) (hg : c0.regs.X12 = st.g0)
    (huv : c0.regs.X8 = st.uv) (hqr : c0.regs.X9 = st.qr) :
    let gOdd := (st.g0 <<< 31).sshiftRight 31
    let swap := st.m.sshiftRight 31 &&& gOdd
    let m' := (st.m ^^^ swap) + v
    let t0 := ((st.f0 &&& gOdd) ^^^ swap) - swap
    let t1 := (st.f0 ^^^ st.g0) &&& swap
    let f' := st.f0 ^^^ t1
    let g' := (st.g0 + t0).sshiftRight 1
    let t2 := ((st.uv &&& gOdd) ^^^ swap) - swap
    let t3 := (st.uv ^^^ st.qr) &&& swap
    let uv' := (st.uv ^^^ t3) <<< 1
    let qr' := st.qr + t2
    evalSLBlock4
      [(b, .imm .slli .x13 .x12 31, 4), (b + 0x4, .imm .srai .x14 .x10 31, 4),
       (b + 0x8, .imm .srai .x13 .x13 31, 2), (b + 0xa, .bin .and .x14 .x14 .x13, 2),
       (b + 0xc, .bin .xor .x10 .x10 .x14, 2), (b + 0xe, .imm .addi .x10 .x10 k, 2),
       (b + 0x10, .bin .and .x15 .x11 .x13, 4), (b + 0x14, .bin .xor .x15 .x15 .x14, 2),
       (b + 0x16, .bin .sub .x15 .x15 .x14, 2), (b + 0x18, .bin .xor .x3 .x11 .x12, 4),
       (b + 0x1c, .bin .and .x3 .x3 .x14, 4), (b + 0x20, .bin .xor .x11 .x11 .x3, 4),
       (b + 0x24, .bin .add .x12 .x12 .x15, 2), (b + 0x26, .imm .srai .x12 .x12 1, 2),
       (b + 0x28, .bin .and .x15 .x8 .x13, 4), (b + 0x2c, .bin .xor .x15 .x15 .x14, 2),
       (b + 0x2e, .bin .sub .x15 .x15 .x14, 2), (b + 0x30, .bin .xor .x13 .x8 .x9, 4),
       (b + 0x34, .bin .and .x13 .x13 .x14, 2), (b + 0x36, .bin .xor .x8 .x8 .x13, 2),
       (b + 0x38, .bin .add .x9 .x9 .x15, 2), (b + 0x3a, .imm .slli .x8 .x8 1, 2)] c0 im0 [] =
      ({ c0 with pc := BitVec.ofNat 32 (b + 60), regs := { c0.regs with
          X3 := t1, X8 := uv', X9 := qr', X10 := m', X11 := f', X12 := g',
          X13 := t3, X14 := swap, X15 := t2 } },
       im0, [], purePcs (c2SwarStepPcs b)) := by
  have hpcN : BitVec.ofNat 32 b + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (b + 60) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hpc, hm, hf, hg, huv, hqr, hv, hpcN, Nat.add_zero,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    purePcs, c2SwarStepPcs, List.map_cons, List.map_nil]

private theorem c2SwarStep_exec (i : Fin 15) (c0 : BioCoreState) (im0 : Imem)
    (st : SwarRegState)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (0x718 + 60 * i.val))
    (hm : c0.regs.X10 = st.m) (hf : c0.regs.X11 = st.f0) (hg : c0.regs.X12 = st.g0)
    (huv : c0.regs.X8 = st.uv) (hqr : c0.regs.X9 = st.qr) :
    let st' := divstep2SwarStep st
    ∃ c1 : BioCoreState,
      CoreIoExec 2 (purePcs (c2SwarStepPcs (0x718 + 60 * i.val)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (0x718 + 60 * (i.val + 1)) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask ∧
      c1.regs.X10 = st'.m ∧ c1.regs.X11 = st'.f0 ∧ c1.regs.X12 = st'.g0 ∧
      c1.regs.X8 = st'.uv ∧ c1.regs.X9 = st'.qr := by
  have h1 := coreIoExec_of_slBlock4 2 22 (0x718 + 60 * i.val)
    (c2SwarStepOps (0x718 + 60 * i.val)) c0 im0 [] (c2Swar_dec.2.2.1 i) hload hnt hnp hpc
    (pre_c2SwarStep (0x718 + 60 * i.val) c0 im0 (-1))
  obtain ⟨neg1, hneg1⟩ : ∃ v : BitVec 32, v = BitVec.ofInt 32 (-1) := ⟨_, rfl⟩
  have hkm1 : (-1 : Int64).toBitVec.setWidth 32 = neg1 := by rw [hneg1]; decide
  have heq := eval_c2SwarStep (0x718 + 60 * i.val) c0 im0 st (-1) neg1 hkm1 hpc hm hf hg huv hqr
  change evalSLBlock4 (c2SwarStepOps (0x718 + 60 * i.val)) c0 im0 [] = _ at heq
  rw [heq] at h1
  rcases h1 with ⟨he1, -⟩
  refine ⟨_, he1, hnt, hnp, congrArg (BitVec.ofNat 32) (by omega),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  change (st.m ^^^ _) + neg1 = (divstep2SwarStep st).m
  dsimp only [divstep2SwarStep]
  rw [hneg1]

private theorem c2CoreIoExec_cast {cid : Fin 4} {tr1 tr2 : List (BitVec 32 × BioIoOp)}
    {P Q : BioCoreState → Imem → Prop} (h : tr1 = tr2) (he : CoreIoExec cid tr1 P Q) :
    CoreIoExec cid tr2 P Q := by
  subst h; exact he

private theorem c2SwarSteps_exec (startIdx : Nat) (k : Nat) (hBound : startIdx + k = 15)
    (c0 : BioCoreState) (im0 : Imem) (st : SwarRegState)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (0x718 + 60 * startIdx))
    (hm : c0.regs.X10 = st.m) (hf : c0.regs.X11 = st.f0) (hg : c0.regs.X12 = st.g0)
    (huv : c0.regs.X8 = st.uv) (hqr : c0.regs.X9 = st.qr) :
    let st' := divstep2SwarN k st
    ∃ cF : BioCoreState,
      CoreIoExec 2 (purePcs (((List.range k).map fun i =>
          c2SwarStepPcs (0x718 + 60 * (startIdx + i))).flatten))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = 0xa9c#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X5 = c0.regs.X5 ∧ cF.regs.X6 = c0.regs.X6 ∧ cF.regs.X7 = c0.regs.X7 ∧
      cF.gpioMask = c0.gpioMask ∧ cF.eventMask = c0.eventMask ∧
      cF.regs.X10 = st'.m ∧ cF.regs.X11 = st'.f0 ∧ cF.regs.X12 = st'.g0 ∧
      cF.regs.X8 = st'.uv ∧ cF.regs.X9 = st'.qr := by
  induction k generalizing startIdx c0 st with
  | zero =>
    have hpcEnd : c0.pc = 0xa9c#32 := by rw [hpc, show startIdx = 15 by omega]
    exact ⟨c0, CoreIoExec.nil fun _ _ h => h, hnt, hnp, hpcEnd,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm, hf, hg, huv, hqr⟩
  | succ m ih =>
    obtain ⟨c1, he1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x6, h1x7, h1gm, h1em,
      h1m, h1f, h1g, h1uv, h1qr⟩ :=
      c2SwarStep_exec ⟨startIdx, by omega⟩ c0 im0 st hload hnt hnp hpc hm hf hg huv hqr
    obtain ⟨cF, heR, hntF, hnpF, hpcF, hfx1, hfx2, hfx5, hfx6, hfx7, hfgm, hfem,
      hfm, hff, hfg, hfuv, hfqr⟩ :=
      ih (startIdx + 1) (by omega) c1 (divstep2SwarStep st) hnt1 hnp1 hpc1
        h1m h1f h1g h1uv h1qr
    have htr : purePcs (c2SwarStepPcs (0x718 + 60 * startIdx)) ++
        purePcs (((List.range m).map fun i =>
          c2SwarStepPcs (0x718 + 60 * (startIdx + 1 + i))).flatten) =
        purePcs (((List.range (m + 1)).map fun i =>
          c2SwarStepPcs (0x718 + 60 * (startIdx + i))).flatten) := by
      rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, purePcs, purePcs, purePcs,
        ← List.map_append]
      congr 1
      simp only [Nat.add_zero, List.map_map]
      congr 1
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, show startIdx + (i + 1) = startIdx + 1 + i by omega]
    refine ⟨cF, c2CoreIoExec_cast htr (he1.trans heR), hntF, hnpF, hpcF,
      hfx1.trans h1x1, hfx2.trans h1x2, hfx5.trans h1x5, hfx6.trans h1x6, hfx7.trans h1x7,
      hfgm.trans h1gm, hfem.trans h1em, ?_, ?_, ?_, ?_, ?_⟩
    · rw [divstep2SwarN]; exact hfm
    · rw [divstep2SwarN]; exact hff
    · rw [divstep2SwarN]; exact hfg
    · rw [divstep2SwarN]; exact hfuv
    · rw [divstep2SwarN]; exact hfqr

public section

/-- **Core 2 `c2_pop_x18` (`0x0ac0 -> ret`):** 4×-unrolled pop 8 words from FIFO2 to `a0[0..7]`. -/
theorem c2_pop_x18_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxl : xs.length = 8) (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x0ac0#32)
    (hLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 (c2PopX18Tr xs) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = xs ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  rcases xs with _ | ⟨x0,
    _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxl
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hI := coreIoExec_of_slBlock4 2 2 0xac0 c2Pop18InitOps c0 im0 []
    c2Basic_dec.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by dsimp only [SLBlock4Pre, c2Pop18InitOps, Mini4Pre, execMini4]; trivial)
  have heI := hI.1
  dsimp only [evalSLBlock4, c2Pop18InitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heI
  simp only [hpc, BitVec.zero_add,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from by decide,
    show (0xac0#32 : BitVec 32) + 2#32 + 2#32 = 0xac4#32 from by decide] at heI
  let c1 : BioCoreState :=
    { c0 with pc := 0xac4#32, regs := { c0.regs with X11 := 2#32, X12 := c0.regs.X10 } }
  have hS1 := coreIoExec_of_slBlock4 2 10 0xac4 c2Pop18StepOps c1 im0 [x0, x1, x2, x3]
    c2Basic_dec.2.2.2.2.2.2.2.1 hload hnt hnp rfl
    (pre_c2Pop18Step c1 im0 x0 x1 x2 x3 (-1)
      (show isCoreStackAddr 2 c0.regs.X10 from ⟨hLo, by omega, hAl⟩)
      (show isCoreStackAddr 2 (c0.regs.X10 + 4#32) from isCoreStackAddr_add_c2 (k :=
        1) hLo (by omega) hAl)
      (show isCoreStackAddr 2 (c0.regs.X10 + 8#32) from isCoreStackAddr_add_c2 (k :=
        2) hLo (by omega) hAl)
      (show isCoreStackAddr 2 (c0.regs.X10 + 12#32) from isCoreStackAddr_add_c2 (k :=
        3) hLo (by omega) hAl))
  let im1 := (((im0.writeWord (c0.regs.X10.extractLsb' 2 10) x0).writeWord
    ((c0.regs.X10 + 4#32).extractLsb' 2 10) x1).writeWord
    ((c0.regs.X10 + 8#32).extractLsb' 2 10) x2).writeWord
    ((c0.regs.X10 + 12#32).extractLsb' 2 10) x3
  let c2 : BioCoreState := { c1 with pc := 0xad8#32, regs := { c1.regs with
    X11 := 1#32, X12 := c0.regs.X10 + 16#32, X14 := x3 } }
  have heqS1 : evalSLBlock4 c2Pop18StepOps c1 im0 [x0, x1, x2, x3] =
      (c2, im1, [], [(0xac4#32, .fifoPop 2 x0), (0xac6#32, .pure), (0xac8#32, .fifoPop 2 x1),
        (0xaca#32, .pure), (0xacc#32, .fifoPop 2 x2), (0xace#32, .pure),
        (0xad0#32, .fifoPop 2 x3), (0xad2#32, .pure), (0xad4#32, .pure), (0xad6#32, .pure)]) :=
    eval_c2Pop18Step c1 im0 x0 x1 x2 x3 rfl (-1) _ _ _ _ _ 1#32 rfl rfl rfl rfl rfl
      (show (2#32 : BitVec 32) + (-1 : Int64).toBitVec.setWidth 32 = 1#32 from by decide)
  rw [heqS1] at hS1
  dsimp only at hS1
  have heS1 := hS1.1
  have hld1 := hS1.2.1
  have hB1 := coreIoExec_branch4_tgt 2 0xad8 1 .x11 .x0 (-20) 2 0xac4#32 0xada#32 c2 im1
    c2Basic_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  simp only [getSReg, BioRegs.get, c2, show (1#32 != 0#32) = true from rfl, ↓reduceIte] at hB1
  let c3 : BioCoreState := { c2 with pc := 0xac4#32 }
  have hS2 := coreIoExec_of_slBlock4 2 10 0xac4 c2Pop18StepOps c3 im1 [x4, x5, x6, x7]
    c2Basic_dec.2.2.2.2.2.2.2.1 hld1 hnt hnp rfl
    (pre_c2Pop18Step c3 im1 x4 x5 x6 x7 (-1)
      (isCoreStackAddr_add_c2 (k := 4) hLo (by omega) hAl)
      (by
        show isCoreStackAddr 2 (c0.regs.X10 + 16#32 + 4#32)
        rw [BitVec.add_assoc]
        exact isCoreStackAddr_add_c2 (k := 5) hLo (by omega) hAl)
      (by
        show isCoreStackAddr 2 (c0.regs.X10 + 16#32 + 8#32)
        rw [BitVec.add_assoc]
        exact isCoreStackAddr_add_c2 (k := 6) hLo (by omega) hAl)
      (by
        show isCoreStackAddr 2 (c0.regs.X10 + 16#32 + 12#32)
        rw [BitVec.add_assoc]
        exact isCoreStackAddr_add_c2 (k := 7) hLo (by omega) hAl))
  let im2 := (((im1.writeWord ((c0.regs.X10 + 16#32).extractLsb' 2 10) x4).writeWord
    ((c0.regs.X10 + 20#32).extractLsb' 2 10) x5).writeWord
    ((c0.regs.X10 + 24#32).extractLsb' 2 10) x6).writeWord
    ((c0.regs.X10 + 28#32).extractLsb' 2 10) x7
  let c4 : BioCoreState := { c3 with pc := 0xad8#32, regs := { c3.regs with
    X11 := 0#32, X12 := c0.regs.X10 + 32#32, X14 := x7 } }
  have heqS2 : evalSLBlock4 c2Pop18StepOps c3 im1 [x4, x5, x6, x7] =
      (c4, im2, [], [(0xac4#32, .fifoPop 2 x4), (0xac6#32, .pure), (0xac8#32, .fifoPop 2 x5),
        (0xaca#32, .pure), (0xacc#32, .fifoPop 2 x6), (0xace#32, .pure),
        (0xad0#32, .fifoPop 2 x7), (0xad2#32, .pure), (0xad4#32, .pure), (0xad6#32, .pure)]) :=
    eval_c2Pop18Step c3 im1 x4 x5 x6 x7 rfl (-1) _ _ _ _ _ 0#32 rfl
      (by show c0.regs.X10 + 16#32 + 4#32 = _; rw [BitVec.add_assoc]; rfl)
      (by show c0.regs.X10 + 16#32 + 8#32 = _; rw [BitVec.add_assoc]; rfl)
      (by show c0.regs.X10 + 16#32 + 12#32 = _; rw [BitVec.add_assoc]; rfl)
      (by show c0.regs.X10 + 16#32 + 16#32 = _; rw [BitVec.add_assoc]; rfl)
      (show (1#32 : BitVec 32) + (-1 : Int64).toBitVec.setWidth 32 = 0#32 from by decide)
  rw [heqS2] at hS2
  dsimp only at hS2
  have heS2 := hS2.1
  have hld2 := hS2.2.1
  have hB2 := coreIoExec_branch4_tgt 2 0xad8 1 .x11 .x0 (-20) 2 0xac4#32 0xada#32 c4 im2
    c2Basic_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt hnp rfl
  simp only [getSReg, BioRegs.get, c4, show (0#32 != 0#32) = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at hB2
  have hRet := coreIoExec_jalr4 2 0xada .x1 { c4 with pc := 0xada#32 } im2
    c2Basic_dec.2.2.2.2.2.2.2.2.2.1 hld2 hnt hnp rfl
  have hne : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ((c0.regs.X10 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ==
        (c0.regs.X10 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false :=
    fun i j hi hj hij =>
      beq_false_of_ne (writeWord_idx_ne_c2 (by omega) hAl (by omega) hAl (by omega))
  have hR : readWords im2 c0.regs.X10 8 = [x0, x1, x2, x3, x4, x5, x6, x7] := by
    simp only [readWords, BitVec.add_assoc,
      show (4#32 : BitVec 32) + 4#32 = 8#32 from by decide,
      show (8#32 : BitVec 32) + 4#32 = 12#32 from by decide,
      show (12#32 : BitVec 32) + 4#32 = 16#32 from by decide,
      show (16#32 : BitVec 32) + 4#32 = 20#32 from by decide,
      show (20#32 : BitVec 32) + 4#32 = 24#32 from by decide,
      show (24#32 : BitVec 32) + 4#32 = 28#32 from by decide]
    have h0j : ∀ j, 0 < j → j < 8 →
        (c0.regs.X10.extractLsb' 2 10 == (c0.regs.X10 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
          false := fun j h1 h2 => by simpa [BitVec.add_zero] using hne 0 j (by decide) h2 (by omega)
    simp only [im2, im1, readWord_writeWord_ite, beq_self_eq_true,
      h0j 1 (by decide) (by decide), h0j 2 (by decide) (by decide), h0j 3 (by decide) (by decide),
      h0j 4 (by decide) (by decide), h0j 5 (by decide) (by decide), h0j 6 (by decide) (by decide),
      h0j 7 (by decide) (by decide),
      hne 1 2 (by decide) (by decide) (by decide), hne 1 3 (by decide) (by decide) (by decide),
      hne 1 4 (by decide) (by decide) (by decide), hne 1 5 (by decide) (by decide) (by decide),
      hne 1 6 (by decide) (by decide) (by decide), hne 1 7 (by decide) (by decide) (by decide),
      hne 2 3 (by decide) (by decide) (by decide), hne 2 4 (by decide) (by decide) (by decide),
      hne 2 5 (by decide) (by decide) (by decide), hne 2 6 (by decide) (by decide) (by decide),
      hne 2 7 (by decide) (by decide) (by decide),
      hne 3 4 (by decide) (by decide) (by decide), hne 3 5 (by decide) (by decide) (by decide),
      hne 3 6 (by decide) (by decide) (by decide), hne 3 7 (by decide) (by decide) (by decide),
      hne 4 5 (by decide) (by decide) (by decide), hne 4 6 (by decide) (by decide) (by decide),
      hne 4 7 (by decide) (by decide) (by decide),
      hne 5 6 (by decide) (by decide) (by decide), hne 5 7 (by decide) (by decide) (by decide),
      hne 6 7 (by decide) (by decide) (by decide), Bool.false_eq_true, ↓reduceIte]
  have hag : imemAgreeOutside im0 im2 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    intro w hw
    have hnw : ∀ j < 8, (w == (c0.regs.X10 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false :=
      fun j hj => beq_false_of_ne fun heq => by
        have ht := congrArg BitVec.toNat heq
        rw [bv32_idx_add_c2 c0.regs.X10 j (by omega) hAl] at ht; omega
    have hnw0 : (w == c0.regs.X10.extractLsb' 2 10) = false := by
      simpa [BitVec.add_zero] using hnw 0 (by decide)
    simp only [im2, im1, readWord_writeWord_ite, hnw0,
      hnw 1 (by decide), hnw 2 (by decide), hnw 3 (by decide), hnw 4 (by decide),
      hnw 5 (by decide), hnw 6 (by decide), hnw 7 (by decide), Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, im2, (((heI.trans heS1).trans hB1).trans (heS2.trans hB2)).trans hRet,
    hR, hag, hld2, hnt, hnp, rfl, rfl, rfl, rfl⟩

/-- **Core 2 `c2_pop_x19` (`0x0adc -> ret`):** pops 8 words from FIFO3 to `a0[0..7]`. -/
theorem c2_pop_x19_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxl : xs.length = 8) (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x0adc#32)
    (hLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 (c2PopX19Tr xs) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = xs ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hI := coreIoExec_of_slBlock4 2 2 0xadc c2Pop19InitOps c0 im0 []
    c2Basic_dec.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by dsimp only [SLBlock4Pre, c2Pop19InitOps, Mini4Pre, execMini4]; trivial)
  have heI := hI.1
  dsimp only [evalSLBlock4, c2Pop19InitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heI
  simp only [hpc, BitVec.zero_add,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide,
    show (0xadc#32 : BitVec 32) + 2#32 + 2#32 = 0xae0#32 from by decide] at heI
  let c1 : BioCoreState :=
    { c0 with pc := 0xae0#32, regs := { c0.regs with X11 := 8#32, X12 := c0.regs.X10 } }
  obtain ⟨cL, imF, heL, hrL, hag, hldF, hntF, hnpF, hpcL, hlx1, hlx2, hlx10⟩ :=
    c2Pop19Loop_exec c0.regs.X10 hLo hHi hAl 8 (by decide) (by decide) c1 im0 xs hxl
      hload hnt hnp rfl rfl (by simp [c1])
  have hRet := coreIoExec_jalr4 2 0xaea .x1 cL imF
    c2Basic_dec.2.2.2.2.2.2.2.2.2.2.2.2.2 hldF hntF hnpF hpcL
  exact ⟨_, imF, (heI.trans heL).trans hRet, by simpa using hrL, by simpa using hag,
    hldF, hntF, hnpF, by change cL.regs.X1 &&& ~~~1#32 = _; rw [hlx1], hlx1, hlx2, hlx10⟩

/-- **Core 2 `c2_push_x{16..19}` (`c2PushBase fid -> ret`):** pushes `a0[0..7]` to FIFO `fid`. -/
theorem c2_push_fifo_exec (fid : FifoId) (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (c2PushBase fid))
    (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (hX : readWords im0 c0.regs.X10 8 = xs) :
    ∃ cF : BioCoreState,
      CoreIoExec 2 (c2PushFifoTr fid xs) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = c0.regs.X1 &&& ~~~1#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X10 = c0.regs.X10 := by
  have hxl : xs.length = 8 := by rw [← hX, readWords_length]
  have hI := coreIoExec_of_slBlock4 2 2 (c2PushBase fid) (c2PushInitOps (c2PushBase fid)) c0 im0 []
    (c2Push_dec fid).1 hload hnt hnp hpc
    (by dsimp only [SLBlock4Pre, c2PushInitOps, Mini4Pre, execMini4]; trivial)
  have heI := hI.1
  dsimp only [evalSLBlock4, c2PushInitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heI
  have hpc4 : BitVec.ofNat 32 (c2PushBase fid) + 2#32 + 2#32 =
      BitVec.ofNat 32 (c2PushBase fid + 4) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simp only [hpc, BitVec.zero_add,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide, hpc4] at heI
  let c1 : BioCoreState := { c0 with
    pc := BitVec.ofNat 32 (c2PushBase fid + 4)
    regs := { c0.regs with X11 := 8#32, X12 := c0.regs.X10 } }
  obtain ⟨cL, heL, hntF, hnpF, hpcL, hlx1, hlx2, hlx10⟩ :=
    c2PushLoop_exec fid c0.regs.X10 hHi hAl 8 (by decide) (by decide) c1 im0 xs hxl
      hload hnt hnp rfl rfl (by simp [c1]) (by simpa using hX)
  have hRet := coreIoExec_jalr4 2 (c2PushBase fid + 14) .x1 cL im0 (c2Push_dec fid).2.2.2
    hload hntF hnpF hpcL
  exact ⟨_, (heI.trans heL).trans hRet, hntF, hnpF,
    by change cL.regs.X1 &&& ~~~1#32 = _; rw [hlx1], hlx1, hlx2, hlx10⟩

private theorem pre_c2SwarUnpack (c : BioCoreState) (im : Imem) (k6 k60 : Int64) :
    SLBlock4Pre 2
      [(0xa9c, .imm .lui .x14 .x0 k6, 2), (0xa9e, .bin .add .x15 .x0 .x9, 2),
       (0xaa0, .bin .add .x13 .x8 .x14, 4), (0xaa4, .imm .slli .x13 .x13 16, 2),
       (0xaa6, .imm .srli .x13 .x13 16, 2), (0xaa8, .bin .sub .x13 .x13 .x14, 2),
       (0xaaa, .bin .sub .x8 .x8 .x13, 2), (0xaac, .imm .lui .x3 .x0 k60, 4),
       (0xab0, .bin .add .x8 .x8 .x3, 2), (0xab2, .imm .srli .x8 .x8 16, 2),
       (0xab4, .bin .sub .x8 .x8 .x14, 2), (0xab6, .imm .slli .x15 .x15 16, 2),
       (0xab8, .imm .srai .x15 .x15 16, 2), (0xaba, .bin .sub .x9 .x9 .x15, 2),
       (0xabc, .imm .srai .x9 .x9 16, 2)] c im [] := by
  simp only [SLBlock4Pre, Mini4Pre]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem eval_c2SwarUnpack (c : BioCoreState) (im : Imem) (hpc : c.pc = 0xa9c#32)
    (k6 k60 : Int64) (v6 v60 : BitVec 32)
    (h6 : k6.toBitVec.setWidth 32 <<< 12 = v6) (h60 : k60.toBitVec.setWidth 32 <<< 12 = v60) :
    let u := ((c.regs.X8 + v6) <<< 16).ushiftRight 16 - v6
    let v := (((c.regs.X8 - u) + v60).ushiftRight 16) - v6
    let q := (c.regs.X9 <<< 16).sshiftRight 16
    let r := (c.regs.X9 - q).sshiftRight 16
    evalSLBlock4
      [(0xa9c, .imm .lui .x14 .x0 k6, 2), (0xa9e, .bin .add .x15 .x0 .x9, 2),
       (0xaa0, .bin .add .x13 .x8 .x14, 4), (0xaa4, .imm .slli .x13 .x13 16, 2),
       (0xaa6, .imm .srli .x13 .x13 16, 2), (0xaa8, .bin .sub .x13 .x13 .x14, 2),
       (0xaaa, .bin .sub .x8 .x8 .x13, 2), (0xaac, .imm .lui .x3 .x0 k60, 4),
       (0xab0, .bin .add .x8 .x8 .x3, 2), (0xab2, .imm .srli .x8 .x8 16, 2),
       (0xab4, .bin .sub .x8 .x8 .x14, 2), (0xab6, .imm .slli .x15 .x15 16, 2),
       (0xab8, .imm .srai .x15 .x15 16, 2), (0xaba, .bin .sub .x9 .x9 .x15, 2),
       (0xabc, .imm .srai .x9 .x9 16, 2)] c im [] =
      ({ c with pc := 0xabe#32, regs := { c.regs with
          X3 := v60, X8 := v, X9 := r, X13 := u, X14 := v6, X15 := q } },
       im, [], purePcs ([0xa9c, 0xa9e, 0xaa0, 0xaa4, 0xaa6, 0xaa8, 0xaaa, 0xaac, 0xab0, 0xab2,
         0xab4, 0xab6, 0xab8, 0xaba, 0xabc].map (BitVec.ofNat 32))) := by
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hpc, BitVec.zero_add, h6, h60, show (16 : Int64).toBitVec.toNat = 16 from rfl,
    purePcs, List.map_cons, List.map_nil]
  rfl

/-- **Core 2 `divsteps_swar_half` (`0x0710 -> ret`):** executes 15 SWAR divsteps (when `t2 ≠ 0`)
or 10 SWAR divsteps (when `t2 = 0`) and unpacks `(m, f0, g0, u, v, q, r)` matching
`SwarDivstepMath.divstepsSwarHalf`. Preserves `ra, sp, t0, t1, t2, gpioMask, eventMask`. -/
theorem c2_divsteps_swar_half_exec (c0 : BioCoreState) (im0 : Imem) (is10 : Bool)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0710#32)
    (ht2 : (c0.regs.X7 == 0#32) = is10) :
    let res := divstepsSwarHalf (if is10 then 10 else 15) c0.regs.X10 c0.regs.X11 c0.regs.X12
    ∃ cF : BioCoreState,
      CoreIoExec 2 (c2DivstepsHalfTr is10) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = c0.regs.X1 &&& ~~~1#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X5 = c0.regs.X5 ∧ cF.regs.X6 = c0.regs.X6 ∧ cF.regs.X7 = c0.regs.X7 ∧
      cF.gpioMask = c0.gpioMask ∧ cF.eventMask = c0.eventMask ∧
      cF.regs.X10 = res.m ∧ cF.regs.X11 = res.f0 ∧ cF.regs.X12 = res.g0 ∧
      cF.regs.X13 = res.u ∧ cF.regs.X8 = res.v ∧ cF.regs.X15 = res.q ∧ cF.regs.X9 = res.r := by
  have hI := coreIoExec_of_slBlock4 2 2 0x710 c2SwarInitOps c0 im0 [] c2Swar_dec.1
    hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c2SwarInitOps, Mini4Pre, execMini4]; trivial)
  have heI := hI.1
  dsimp only [evalSLBlock4, c2SwarInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heI
  simp only [hpc, BitVec.zero_add,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from by decide,
    show (16 : Int64).toBitVec.setWidth 32 <<< 12 = 0x10000#32 from by decide,
    show (0x710#32 : BitVec 32) + 2#32 + 2#32 = 0x714#32 from by decide] at heI
  let c1 : BioCoreState :=
    { c0 with pc := 0x714#32, regs := { c0.regs with X8 := 1#32, X9 := 0x10000#32 } }
  have hBr := coreIoExec_branch4_tgt 2 0x714 0 .x7 .x0 304 4 0x844#32 0x718#32 c1 im0
    c2Swar_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
  simp only [getSReg, BioRegs.get, c1, ht2] at hBr
  let st0 : SwarRegState := ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, 1#32, 0x10000#32⟩
  let startIdx := if is10 then 5 else 0
  let k := if is10 then 10 else 15
  have hpcS : (if is10 = true then 0x844#32 else 0x718#32) =
      BitVec.ofNat 32 (0x718 + 60 * startIdx) := by
    cases is10 <;> decide
  let c2 : BioCoreState := { c1 with pc := BitVec.ofNat 32 (0x718 + 60 * startIdx) }
  have hBr' : CoreIoExec 2 [(0x714#32, .pure)] (fun c im => c = c1 ∧ im = im0)
      (fun c im => c = c2 ∧ im = im0) := by
    simpa [c2, hpcS] using hBr
  obtain ⟨c3, heS, hnt3, hnp3, hpc3, h3x1, h3x2, h3x5, h3x6, h3x7, h3gm, h3em,
    h3m, h3f, h3g, h3uv, h3qr⟩ :=
    c2SwarSteps_exec startIdx k (by cases is10 <;> decide) c2 im0 st0
      hload hnt hnp rfl rfl rfl rfl rfl rfl
  have hU := coreIoExec_of_slBlock4 2 15 0xa9c c2SwarUnpackOps c3 im0 [] c2Swar_dec.2.2.2.1
    hload hnt3 hnp3 hpc3 (pre_c2SwarUnpack c3 im0 6 393216)
  obtain ⟨v6, hv6⟩ : ∃ v : BitVec 32, v = 0x00006000#32 := ⟨_, rfl⟩
  obtain ⟨v60, hv60⟩ : ∃ v : BitVec 32, v = 0x60000000#32 := ⟨_, rfl⟩
  have h6eq : (6 : Int64).toBitVec.setWidth 32 <<< 12 = v6 := by rw [hv6]; decide
  have h60eq : (393216 : Int64).toBitVec.setWidth 32 <<< 12 = v60 := by rw [hv60]; decide
  have heqU := eval_c2SwarUnpack c3 im0 hpc3 6 393216 v6 v60 h6eq h60eq
  change evalSLBlock4 c2SwarUnpackOps c3 im0 [] = _ at heqU
  rw [heqU] at hU
  have heU := hU.1
  let uVal := ((c3.regs.X8 + v6) <<< 16).ushiftRight 16 - v6
  let vVal := (((c3.regs.X8 - uVal) + v60).ushiftRight 16) - v6
  let qVal := (c3.regs.X9 <<< 16).sshiftRight 16
  let rVal := (c3.regs.X9 - qVal).sshiftRight 16
  let c4 : BioCoreState := { c3 with
    pc := 0xabe#32
    regs :=
      { c3.regs with
        X3 := v60, X8 := vVal, X9 := rVal, X13 := uVal, X14 := v6, X15 := qVal } }
  have hRet := coreIoExec_jalr4 2 0xabe .x1 c4 im0 c2Swar_dec.2.2.2.2 hload hnt3 hnp3 rfl
  have hFull := (((heI.trans hBr').trans heS).trans heU).trans hRet
  have htr : (((([(0x710#32, BioIoOp.pure), (0x712#32, .pure)] ++ [(0x714#32, BioIoOp.pure)]) ++
      purePcs (((List.range k).map fun i =>
        c2SwarStepPcs (0x718 + 60 * (startIdx + i))).flatten)) ++
      purePcs ([0xa9c, 0xa9e, 0xaa0, 0xaa4, 0xaa6, 0xaa8, 0xaaa, 0xaac, 0xab0, 0xab2,
        0xab4, 0xab6, 0xab8, 0xaba, 0xabc].map (BitVec.ofNat 32))) ++ [(0xabe#32, BioIoOp.pure)]) =
      c2DivstepsHalfTr is10 := by
    dsimp only [c2DivstepsHalfTr, startIdx, k]
    cases is10 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize ((List.range _).map fun i => c2SwarStepPcs _).flatten = stTr
      simp only [purePcs, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append])
  refine ⟨_, c2CoreIoExec_cast htr hFull, hnt3, hnp3,
    by change c3.regs.X1 &&& ~~~1#32 = _; rw [h3x1],
    h3x1, h3x2, h3x5, h3x6, h3x7, h3gm, h3em, h3m, h3f, h3g, ?_, ?_, ?_, ?_⟩
  · change uVal = _; dsimp only [uVal]; rw [hv6, h3uv]; rfl
  · change vVal = _; dsimp only [vVal, uVal]; rw [hv6, hv60, h3uv]; rfl
  · change qVal = _; dsimp only [qVal]; rw [h3qr]; rfl
  · change rVal = _; dsimp only [rVal, qVal]; rw [h3qr]; rfl

end

/-! ## 4. Core 2 `c2_sub_pop_x18_push_x16` & `c2_get_cmd` -/

private noncomputable def c2SubInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0xaf8, .lw .x13 .x10 28, 2), (0xafa, .fifoPop .x14 2, 2),
   (0xafc, .bin .sltu .x8 .x13 .x14, 4), (0xb00, .bin .sub .x13 .x13 .x14, 2),
   (0xb02, .sw .x14 .x12 28, 2), (0xb04, .imm .srli .x9 .x13 31, 4),
   (0xb08, .imm .slli .x8 .x8 1, 2), (0xb0a, .bin .sub .x8 .x8 .x9, 2),
   (0xb0c, .imm .addi .x9 .x0 19, 2), (0xb0e, .imm .addi .x8 .x8 1, 2),
   (0xb10, .bin .mul .x8 .x8 .x9, 4), (0xb14, .imm .lui .x5 .x0 524288, 4),
   (0xb18, .bin .or .x5 .x5 .x13, 4), (0xb1c, .imm .addi .x10 .x10 (-4), 2),
   (0xb1e, .imm .addi .x12 .x12 (-4), 2), (0xb20, .imm .addi .x15 .x0 4, 2)]

private noncomputable def c2SubStepOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x10 ofs, 2), (pc + 2, .fifoPop .x14 2, 2),
   (pc + 4, .bin .sltu .x9 .x13 .x8, 4), (pc + 8, .bin .sub .x13 .x13 .x8, 2),
   (pc + 10, .sw .x14 .x12 ofs, 2), (pc + 12, .bin .sltu .x8 .x13 .x14, 4),
   (pc + 16, .bin .sub .x13 .x13 .x14, 2), (pc + 18, .sw .x13 .x10 ofs, 2),
   (pc + 20, .fifoPush 0 .x13, 2), (pc + 22, .bin .add .x8 .x8 .x9, 2)]

private noncomputable def c2SubTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0xb54, .imm .addi .x10 .x10 8, 2), (0xb56, .imm .addi .x12 .x12 8, 2),
   (0xb58, .imm .addi .x15 .x15 (-1), 2)]

private noncomputable def c2SubEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0xb5c, .bin .sub .x15 .x5 .x8, 4), (0xb60, .sw .x15 .x10 0, 2),
   (0xb62, .fifoPush 0 .x15, 2), (0xb64, .imm .addi .x10 .x10 (-28), 2)]

private noncomputable def c2CmdPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0xba8, .bin .add .x12 .x0 .x10, 2)]

private noncomputable def c2CmdHiOps : List (Nat × MiniOp4 × Nat) :=
  [(0xbac, .imm .addi .x12 .x12 132, 4)]

private noncomputable def c2CmdInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0xbb0, .imm .addi .x12 .x12 110, 4), (0xbb4, .imm .addi .x4 .x2 144, 4),
   (0xbb8, .imm .addi .x8 .x0 0, 2), (0xbba, .imm .addi .x6 .x0 6, 2)]

private noncomputable def c2CmdBitOps : List (Nat × MiniOp4 × Nat) :=
  [(0xbbc, .imm .srli .x13 .x12 5, 4), (0xbc0, .imm .slli .x13 .x13 2, 2),
   (0xbc2, .bin .add .x13 .x13 .x4, 2), (0xbc4, .lw .x14 .x13 0, 4),
   (0xbc8, .bin .srl .x14 .x14 .x12, 4), (0xbcc, .imm .andi .x14 .x14 1, 2),
   (0xbce, .imm .slli .x8 .x8 1, 2), (0xbd0, .bin .or .x8 .x8 .x14, 2),
   (0xbd2, .imm .addi .x12 .x12 (-22), 2), (0xbd4, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2CmdEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0xbda, .imm .srli .x13 .x8 5, 4), (0xbde, .imm .addi .x13 .x13 (-1), 2),
   (0xbe0, .bin .xor .x8 .x8 .x13, 2), (0xbe2, .imm .andi .x8 .x8 31, 2),
   (0xbe4, .imm .slli .x8 .x8 5, 2), (0xbe6, .imm .slli .x11 .x11 10, 2),
   (0xbe8, .bin .or .x8 .x8 .x11, 2), (0xbea, .imm .slli .x13 .x13 31, 2),
   (0xbec, .bin .or .x10 .x8 .x13, 4)]

set_option maxRecDepth 4000 in
private theorem c2SubCmd_dec :
    decodeSLBlock4 2 0xaf8 16 = some c2SubInitOps ∧
    checkJal4At 2 0xb22 .x0 26 2 = true ∧
    decodeSLBlock4 2 0xb24 10 = some (c2SubStepOps 0xb24 0) ∧
    decodeSLBlock4 2 0xb3c 10 = some (c2SubStepOps 0xb3c 4) ∧
    decodeSLBlock4 2 0xb54 3 = some c2SubTailOps ∧
    checkBranch4At 2 0xb5a 1 .x15 .x0 (-54) 2 = true ∧
    decodeSLBlock4 2 0xb5c 4 = some c2SubEndOps ∧
    checkJalr4At 2 0xb66 .x1 = true ∧
    decodeSLBlock4 2 0xba8 1 = some c2CmdPreOps ∧
    checkBranch4At 2 0xbaa 0 .x11 .x0 6 2 = true ∧
    decodeSLBlock4 2 0xbac 1 = some c2CmdHiOps ∧
    decodeSLBlock4 2 0xbb0 4 = some c2CmdInitOps ∧
    decodeSLBlock4 2 0xbbc 10 = some c2CmdBitOps ∧
    checkBranch4At 2 0xbd6 1 .x6 .x0 (-26) 4 = true ∧
    decodeSLBlock4 2 0xbda 9 = some c2CmdEndOps ∧
    checkJalr4At 2 0xbf0 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pre_c2SubInit (c0 : BioCoreState) (im0 : Imem) (g7 : BitVec 32) (k : Int64)
    (hl : isLocalWordAddr (c0.regs.X10 + 28#32)) (hs : isCoreStackAddr 2 (c0.regs.X12 + 28#32)) :
    SLBlock4Pre 2
      [(0xaf8, .lw .x13 .x10 28, 2), (0xafa, .fifoPop .x14 2, 2),
       (0xafc, .bin .sltu .x8 .x13 .x14, 4), (0xb00, .bin .sub .x13 .x13 .x14, 2),
       (0xb02, .sw .x14 .x12 28, 2), (0xb04, .imm .srli .x9 .x13 31, 4),
       (0xb08, .imm .slli .x8 .x8 1, 2), (0xb0a, .bin .sub .x8 .x8 .x9, 2),
       (0xb0c, .imm .addi .x9 .x0 19, 2), (0xb0e, .imm .addi .x8 .x8 1, 2),
       (0xb10, .bin .mul .x8 .x8 .x9, 4), (0xb14, .imm .lui .x5 .x0 524288, 4),
       (0xb18, .bin .or .x5 .x5 .x13, 4), (0xb1c, .imm .addi .x10 .x10 k, 2),
       (0xb1e, .imm .addi .x12 .x12 k, 2), (0xb20, .imm .addi .x15 .x0 4, 2)] c0 im0 [g7] := by
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set, h28]
  exact ⟨hl, List.cons_ne_nil _ _, trivial, trivial, hs, trivial, trivial, trivial, trivial,
    trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem eval_c2SubInit (c0 : BioCoreState) (im0 : Imem) (g7 s7 p10' p12' : BitVec 32)
    (hpc : c0.pc = 0xaf8#32) (k : Int64)
    (hr7 : im0.readWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) = s7)
    (hp10' : c0.regs.X10 + k.toBitVec.setWidth 32 = p10')
    (hp12' : c0.regs.X12 + k.toBitVec.setWidth 32 = p12') :
    let d7 := s7 - g7
    let u7 : BitVec 32 := if s7.ult g7 then 1#32 else 0#32
    let bor0 := ((u7 <<< 1) - d7.ushiftRight 31 + 1#32) * 19#32
    let hi7 := 0x80000000#32 ||| d7
    evalSLBlock4
      [(0xaf8, .lw .x13 .x10 28, 2), (0xafa, .fifoPop .x14 2, 2),
       (0xafc, .bin .sltu .x8 .x13 .x14, 4), (0xb00, .bin .sub .x13 .x13 .x14, 2),
       (0xb02, .sw .x14 .x12 28, 2), (0xb04, .imm .srli .x9 .x13 31, 4),
       (0xb08, .imm .slli .x8 .x8 1, 2), (0xb0a, .bin .sub .x8 .x8 .x9, 2),
       (0xb0c, .imm .addi .x9 .x0 19, 2), (0xb0e, .imm .addi .x8 .x8 1, 2),
       (0xb10, .bin .mul .x8 .x8 .x9, 4), (0xb14, .imm .lui .x5 .x0 524288, 4),
       (0xb18, .bin .or .x5 .x5 .x13, 4), (0xb1c, .imm .addi .x10 .x10 k, 2),
       (0xb1e, .imm .addi .x12 .x12 k, 2), (0xb20, .imm .addi .x15 .x0 4, 2)] c0 im0 [g7] =
      ({ c0 with pc := 0xb22#32, regs := { c0.regs with
          X5 := hi7, X8 := bor0, X9 := 19#32, X10 := p10', X12 := p12',
          X13 := d7, X14 := g7, X15 := 4#32 } },
       im0.writeWord ((c0.regs.X12 + 28#32).extractLsb' 2 10) g7, [],
       [(0xaf8#32, BioIoOp.pure), (0xafa#32, .fifoPop 2 g7)] ++
       purePcs ([0xafc, 0xb00, 0xb02, 0xb04, 0xb08, 0xb0a, 0xb0c, 0xb0e, 0xb10, 0xb14,
         0xb18, 0xb1c, 0xb1e, 0xb20].map (BitVec.ofNat 32))) := by
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h19 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h80 : (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 := by decide
  have hpc2 : (0xaf8#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0xb22#32 := by decide
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, List.headD_cons, List.tail_cons, hpc, BitVec.zero_add, h28, h1, h4, h19, h80,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    hr7, hp10', hp12', hpc2, purePcs, List.map_cons, List.map_nil, List.cons_append]
  rfl

private theorem pre_c2SubTail (c : BioCoreState) (im : Imem) (km1 : Int64) :
    SLBlock4Pre 2 [(0xb54, .imm .addi .x10 .x10 8, 2), (0xb56, .imm .addi .x12 .x12 8, 2),
      (0xb58, .imm .addi .x15 .x15 km1, 2)] c im [] := by
  simp only [SLBlock4Pre, Mini4Pre]
  exact ⟨trivial, trivial, trivial, trivial⟩

private theorem eval_c2SubTail (c : BioCoreState) (im : Imem) (hpc : c.pc = 0xb54#32)
    (km1 : Int64) (cnt' : BitVec 32) (h15' : c.regs.X15 + km1.toBitVec.setWidth 32 = cnt') :
    evalSLBlock4 [(0xb54, .imm .addi .x10 .x10 8, 2), (0xb56, .imm .addi .x12 .x12 8, 2),
        (0xb58, .imm .addi .x15 .x15 km1, 2)] c im [] =
      ({ c with pc := 0xb5a#32, regs := { c.regs with
          X10 := c.regs.X10 + 8#32, X12 := c.regs.X12 + 8#32, X15 := cnt' } },
       im, [], purePcs ([0xb54, 0xb56, 0xb58].map (BitVec.ofNat 32))) := by
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    hpc, h8, h15', purePcs, List.map_cons, List.map_nil]
  rfl

private theorem pre_c2CmdBit (c : BioCoreState) (im : Imem) (km22 km1 : Int64)
    (hl : isLocalWordAddr ((c.regs.X12.ushiftRight 5 <<< 2) + c.regs.X4)) :
    SLBlock4Pre 2
      [(0xbbc, .imm .srli .x13 .x12 5, 4), (0xbc0, .imm .slli .x13 .x13 2, 2),
       (0xbc2, .bin .add .x13 .x13 .x4, 2), (0xbc4, .lw .x14 .x13 0, 4),
       (0xbc8, .bin .srl .x14 .x14 .x12, 4), (0xbcc, .imm .andi .x14 .x14 1, 2),
       (0xbce, .imm .slli .x8 .x8 1, 2), (0xbd0, .bin .or .x8 .x8 .x14, 2),
       (0xbd2, .imm .addi .x12 .x12 km22, 2), (0xbd4, .imm .addi .x6 .x6 km1, 2)] c im [] := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, h0, BitVec.add_zero,
    show (5 : Int64).toBitVec.toNat = 5 from rfl, show (2 : Int64).toBitVec.toNat = 2 from rfl]
  exact ⟨trivial, trivial, trivial, hl, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial⟩

private theorem eval_c2CmdBit (c : BioCoreState) (im : Imem) (hpc : c.pc = 0xbbc#32)
    (km22 km1 : Int64) (addr w bit acc' p' cnt' : BitVec 32)
    (hAddr : (c.regs.X12.ushiftRight 5 <<< 2) + c.regs.X4 = addr)
    (hRd : im.readWord (addr.extractLsb' 2 10) = w)
    (hBit : w.ushiftRight (c.regs.X12.toNat % 32) &&& 1#32 = bit)
    (hAcc : (c.regs.X8 <<< 1) ||| bit = acc')
    (hP : c.regs.X12 + km22.toBitVec.setWidth 32 = p')
    (hCnt : c.regs.X6 + km1.toBitVec.setWidth 32 = cnt') :
    evalSLBlock4
      [(0xbbc, .imm .srli .x13 .x12 5, 4), (0xbc0, .imm .slli .x13 .x13 2, 2),
       (0xbc2, .bin .add .x13 .x13 .x4, 2), (0xbc4, .lw .x14 .x13 0, 4),
       (0xbc8, .bin .srl .x14 .x14 .x12, 4), (0xbcc, .imm .andi .x14 .x14 1, 2),
       (0xbce, .imm .slli .x8 .x8 1, 2), (0xbd0, .bin .or .x8 .x8 .x14, 2),
       (0xbd2, .imm .addi .x12 .x12 km22, 2), (0xbd4, .imm .addi .x6 .x6 km1, 2)] c im [] =
      ({ c with pc := 0xbd6#32, regs := { c.regs with
          X6 := cnt', X8 := acc', X12 := p', X13 := addr, X14 := bit } },
       im, [], purePcs ([0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
         0xbd0, 0xbd2, 0xbd4].map (BitVec.ofNat 32))) := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hpc, h0, h1, BitVec.add_zero,
    show (5 : Int64).toBitVec.toNat = 5 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    hAddr, hRd, hBit, hAcc, hP, hCnt, purePcs, List.map_cons, List.map_nil]
  rfl

private theorem pre_c2CmdEnd (c : BioCoreState) (im : Imem) (km1 : Int64) :
    SLBlock4Pre 2
      [(0xbda, .imm .srli .x13 .x8 5, 4), (0xbde, .imm .addi .x13 .x13 km1, 2),
       (0xbe0, .bin .xor .x8 .x8 .x13, 2), (0xbe2, .imm .andi .x8 .x8 31, 2),
       (0xbe4, .imm .slli .x8 .x8 5, 2), (0xbe6, .imm .slli .x11 .x11 10, 2),
       (0xbe8, .bin .or .x8 .x8 .x11, 2), (0xbea, .imm .slli .x13 .x13 31, 2),
       (0xbec, .bin .or .x10 .x8 .x13, 4)] c im [] := by
  simp only [SLBlock4Pre, Mini4Pre]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem eval_c2CmdEnd (c : BioCoreState) (im : Imem) (hpc : c.pc = 0xbda#32)
    (km1 : Int64) (x8v x11v vm1 : BitVec 32)
    (h8 : c.regs.X8 = x8v) (h11 : c.regs.X11 = x11v)
    (hm1 : km1.toBitVec.setWidth 32 = vm1) :
    let m := x8v.ushiftRight 5 + vm1
    let x8' := (((x8v ^^^ m) &&& 31#32) <<< 5) ||| (x11v <<< 10)
    let x13' := m <<< 31
    evalSLBlock4
      [(0xbda, .imm .srli .x13 .x8 5, 4), (0xbde, .imm .addi .x13 .x13 km1, 2),
       (0xbe0, .bin .xor .x8 .x8 .x13, 2), (0xbe2, .imm .andi .x8 .x8 31, 2),
       (0xbe4, .imm .slli .x8 .x8 5, 2), (0xbe6, .imm .slli .x11 .x11 10, 2),
       (0xbe8, .bin .or .x8 .x8 .x11, 2), (0xbea, .imm .slli .x13 .x13 31, 2),
       (0xbec, .bin .or .x10 .x8 .x13, 4)] c im [] =
      ({ c with pc := 0xbf0#32, regs := { c.regs with
          X8 := x8', X10 := x8' ||| x13', X11 := x11v <<< 10,
          X13 := x13' } },
       im, [], purePcs ([0xbda, 0xbde, 0xbe0, 0xbe2, 0xbe4, 0xbe6, 0xbe8, 0xbea, 0xbec].map
         (BitVec.ofNat 32))) := by
  have h31 : (31 : Int64).toBitVec.setWidth 32 = 31#32 := by decide
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hpc, h8, h11, hm1, h31,
    show (5 : Int64).toBitVec.toNat = 5 from rfl,
    show (10 : Int64).toBitVec.toNat = 10 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    purePcs, List.map_cons, List.map_nil]
  rfl

private theorem pre_c2SubEnd (c : BioCoreState) (im : Imem) (k : Int64)
    (hs : isCoreStackAddr 2 c.regs.X10) :
    SLBlock4Pre 2 [(0xb5c, .bin .sub .x15 .x5 .x8, 4), (0xb60, .sw .x15 .x10 0, 2),
      (0xb62, .fifoPush 0 .x15, 2), (0xb64, .imm .addi .x10 .x10 k, 2)] c im [] := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    h0, BitVec.add_zero]
  exact ⟨trivial, hs, trivial, trivial, trivial⟩

private theorem eval_c2SubEnd (c : BioCoreState) (im : Imem) (hpc : c.pc = 0xb5c#32)
    (k : Int64) (hi7 b7 p p' : BitVec 32)
    (h5 : c.regs.X5 = hi7) (h8 : c.regs.X8 = b7) (hp : c.regs.X10 = p)
    (hp' : p + k.toBitVec.setWidth 32 = p') :
    evalSLBlock4 [(0xb5c, .bin .sub .x15 .x5 .x8, 4), (0xb60, .sw .x15 .x10 0, 2),
        (0xb62, .fifoPush 0 .x15, 2), (0xb64, .imm .addi .x10 .x10 k, 2)] c im [] =
      ({ c with pc := 0xb66#32, regs := { c.regs with X10 := p', X15 := hi7 - b7 } },
       im.writeWord (p.extractLsb' 2 10) (hi7 - b7), [],
       [(0xb5c#32, BioIoOp.pure), (0xb60#32, .pure), (0xb62#32, .fifoPush 0 (hi7 - b7)),
         (0xb64#32, .pure)]) := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have hpc2 : (0xb5c#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 = 0xb66#32 := by decide
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hpc, h0, BitVec.add_zero, h5, h8, hp, hp', hpc2]

private theorem c2SubStep_exec (isA : Bool) (c0 : BioCoreState) (im0 : Imem)
    (outP dstP cVal gVal bor : BitVec 32)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = if isA then 0xb24#32 else 0xb3c#32)
    (h10 : c0.regs.X10 + (if isA then 0#32 else 4#32) = outP)
    (h12 : c0.regs.X12 + (if isA then 0#32 else 4#32) = dstP)
    (h8 : c0.regs.X8 = bor)
    (hOLo : coreStackBase 2 ≤ outP.toNat) (hOHi : outP.toNat < 0x1000) (hOAl : outP.toNat % 4 = 0)
    (hDLo : coreStackBase 2 ≤ dstP.toNat) (hDHi : dstP.toNat < 0x1000) (hDAl : dstP.toNat % 4 = 0)
    (hrC : im0.readWord (outP.extractLsb' 2 10) = cVal) :
    let st := pfSubStep cVal gVal bor
    let im1 := (im0.writeWord (dstP.extractLsb' 2 10) gVal).writeWord (outP.extractLsb' 2 10) st.1
    let pc : Nat := if isA then 0xb24 else 0xb3c
    let tr := [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .fifoPop 2 gVal)] ++
      purePcs ([4, 8, 10, 12, 16, 18].map fun d => BitVec.ofNat 32 (pc + d)) ++
      [(BitVec.ofNat 32 (pc + 20), .fifoPush 0 st.1), (BitVec.ofNat 32 (pc + 22), .pure)]
    ∃ c1 : BioCoreState,
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if isA then 0xb3c#32 else 0xb54#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X5 = c0.regs.X5 ∧
      c1.regs.X8 = st.2 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X15 = c0.regs.X15 := by
  cases isA
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpc h10 h12 ⊢
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hS := coreIoExec_of_slBlock4 2 10 0xb3c (c2SubStepOps 0xb3c 4) c0 im0 [gVal]
      c2SubCmd_dec.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2SubStepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h4, h10, h12]
        exact ⟨⟨hOHi, hOAl⟩, List.cons_ne_nil _ _, trivial, trivial, ⟨hDLo, hDHi, hDAl⟩, trivial,
          trivial, ⟨hOLo, hOHi, hOAl⟩, trivial, trivial, trivial⟩)
    have heS := hS.1
    have hld1 := hS.2.1
    dsimp only [evalSLBlock4, c2SubStepOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at heS hld1
    simp only [h4, h10, h12, h8, hrC, hpc,
      show (0xb3c#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 +
        2#32 = 0xb54#32
        from by decide] at heS hld1
    exact ⟨_, heS, hld1, hnt, hnp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at hpc h10 h12 ⊢
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hS := coreIoExec_of_slBlock4 2 10 0xb24 (c2SubStepOps 0xb24 0) c0 im0 [gVal]
      c2SubCmd_dec.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2SubStepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h0, h10, h12]
        exact ⟨⟨hOHi, hOAl⟩, List.cons_ne_nil _ _, trivial, trivial, ⟨hDLo, hDHi, hDAl⟩, trivial,
          trivial, ⟨hOLo, hOHi, hOAl⟩, trivial, trivial, trivial⟩)
    have heS := hS.1
    have hld1 := hS.2.1
    dsimp only [evalSLBlock4, c2SubStepOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at heS hld1
    simp only [h0, h10, h12, h8, hrC, hpc,
      show (0xb24#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 +
        2#32 = 0xb3c#32
        from by decide] at heS hld1
    exact ⟨_, heS, hld1, hnt, hnp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem limbs32Val_bit_at (bs : List (BitVec 32)) (hLen : bs.length = 9)
    (pos : Nat) (hPos : pos < 288) :
    ((bs.getD (pos / 32) 0#32).ushiftRight (pos % 32) &&& 1#32).toNat =
      natBit (limbs32Val bs) pos := by
  have hGo : ∀ (l : List (BitVec 32)) (p : Nat), p < 32 * l.length →
      ((l.getD (p / 32) 0#32).ushiftRight (p % 32) &&& 1#32).toNat =
        natBit (limbs32Val l) p := by
    intro l
    induction l with
    | nil => intro p hp; simp at hp
    | cons w rest ih =>
      intro p hp
      by_cases hlt : p < 32
      · have hd : p / 32 = 0 := Nat.div_eq_of_lt hlt
        have hm : p % 32 = p := Nat.mod_eq_of_lt hlt
        rw [hd, hm]
        simp only [List.getD_cons_zero, limbs32Val, natBit, BitVec.toNat_and, BitVec.toNat_ofNat]
        have hPow : 2 ^ 32 = 2 ^ p * 2 ^ (32 - p) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hDiv : (w.toNat + 2 ^ 32 * limbs32Val rest) / 2 ^ p =
            w.toNat / 2 ^ p + 2 ^ (32 - p) * limbs32Val rest := by
          rw [hPow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
        have hEv : 2 ∣ 2 ^ (32 - p) := by
          rw [show 32 - p = (31 - p) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
        obtain ⟨q, hq⟩ := hEv
        rw [hDiv, hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
        simp [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      · have hge : 1 ≤ p / 32 := by omega
        have hd : p / 32 = (p - 32) / 32 + 1 := by omega
        have hm : p % 32 = (p - 32) % 32 := by omega
        rw [hd, hm]
        simp only [List.getD_cons_succ]
        rw [ih (p - 32) (by simp only [List.length_cons] at hp; omega)]
        simp only [limbs32Val, natBit]
        have hPow : 2 ^ p = 2 ^ 32 * 2 ^ (p - 32) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hPow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt w.isLt, Nat.zero_add]
  exact hGo bs pos (by omega)

private theorem c2CmdBitLoop_exec (im0 : Imem) (base : BitVec 32) (bs : List (BitVec 32))
    (hbs : bs.length = 9)
    (hHi : base.toNat + 36 ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (hB : readWords im0 base 9 = bs)
    (h : Fin 2) (j : Nat) (hj : j < 22) (k : Nat) (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (c0 : BioCoreState) (acc : Nat) (haccLt : acc < 2 ^ (6 - k))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0xbbc#32)
    (h4 : c0.regs.X4 = base) (h6 : c0.regs.X6 = BitVec.ofNat 32 k)
    (h8 : c0.regs.X8 = BitVec.ofNat 32 acc)
    (h12 : c0.regs.X12 = BitVec.ofNat 32 (132 * h.val + 22 * (k - 1) + j)) :
    ∃ cF : BioCoreState,
      CoreIoExec 2
        (purePcs ((List.replicate k [0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
          0xbd0, 0xbd2, 0xbd4, 0xbd6]).flatten.map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = 0xbda#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X11 = c0.regs.X11 ∧
      cF.regs.X8 = BitVec.ofNat 32
        (acc * 2 ^ k + combExtractBitsAux 6 22 (limbs32Val bs) h.val j k) := by
  induction k generalizing c0 acc with
  | zero => omega
  | succ m ih =>
    let pos := 132 * h.val + 22 * m + j
    have hPosLt : pos < 264 := by
      have hh := h.isLt; unfold pos; omega
    have hIdxLt : pos / 32 < 9 := by omega
    have hAddr : ((BitVec.ofNat 32 pos).ushiftRight 5 <<< 2) + base =
        base + BitVec.ofNat 32 (4 * (pos / 32)) := by
      rw [BitVec.add_comm]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show ((BitVec.ofNat 32 pos).ushiftRight 5).toNat = pos / 32 by
        change (BitVec.ofNat 32 pos >>> 5).toNat = pos / 32
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        omega]
      omega
    have hRead : im0.readWord ((base + BitVec.ofNat 32 (4 * (pos / 32))).extractLsb' 2 10) =
        bs.getD (pos / 32) 0#32 := by
      have hGo : ∀ (l : List (BitVec 32)) (b : BitVec 32) (i : Nat),
          readWords im0 b l.length = l → i < l.length →
          im0.readWord ((b + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) = l.getD i 0#32 := by
        intro l; induction l with
        | nil => intro _ _ _ hi; simp at hi
        | cons a t iht =>
          intro b i hr hi
          cases i with
          | zero =>
            simp only [Nat.mul_zero, BitVec.add_zero, List.getD_cons_zero]
            simp only [List.length_cons, readWords, List.cons.injEq] at hr; exact hr.1
          | succ i' =>
            have h1 : b + BitVec.ofNat 32 (4 * (i' + 1)) = (b + 4#32) + BitVec.ofNat 32 (4 * i') :=
              by
              rw [BitVec.add_assoc]; congr 1
              rw [show 4 * (i' + 1) = 4 + 4 * i' by omega, BitVec.ofNat_add]
            simp only [List.length_cons, readWords, List.cons.injEq] at hr
            rw [h1]; exact iht (b + 4#32) i' hr.2 (Nat.lt_of_succ_lt_succ hi)
      exact hGo bs base (pos / 32) (hbs ▸ hB) (by omega)
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hm22 : (-22 : Int64).toBitVec.setWidth 32 = 0xffffffea#32 := by decide
    have h12' : c0.regs.X12 = BitVec.ofNat 32 pos := by simpa [pos, Nat.add_sub_cancel] using h12
    have hBit : ((bs.getD (pos / 32) 0#32).ushiftRight ((BitVec.ofNat 32 pos).toNat % 32) &&&
      1#32) =
        BitVec.ofNat 32 (natBit (limbs32Val bs) pos) := by
      have hMod32 : (BitVec.ofNat 32 pos).toNat % 32 = pos % 32 := by
        simp only [BitVec.toNat_ofNat]; omega
      rw [hMod32]
      apply BitVec.eq_of_toNat_eq
      rw [limbs32Val_bit_at bs hbs pos (by omega)]
      have hlt2 : natBit (limbs32Val bs) pos < 2 := Nat.mod_lt _ (by decide)
      simp only [BitVec.toNat_ofNat]
      omega
    let acc' := 2 * acc + natBit (limbs32Val bs) pos
    have hAccNext : (BitVec.ofNat 32 acc <<< 1) ||| BitVec.ofNat 32 (natBit (limbs32Val bs) pos) =
        BitVec.ofNat 32 acc' := by
      have hlt2 : natBit (limbs32Val bs) pos < 2 := Nat.mod_lt _ (by decide)
      have haccBound : acc < 2 ^ 6 :=
        Nat.lt_of_lt_of_le haccLt (Nat.pow_le_pow_right (by decide) (by omega))
      apply BitVec.eq_of_toNat_eq
      simp only [acc', BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : natBit (limbs32Val bs) pos < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 2 * acc + natBit (limbs32Val bs) pos < 2 ^ 32),
        Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega : acc * 2 < 2 ^ 32)]
      have hBit01 : natBit (limbs32Val bs) pos = 0 ∨ natBit (limbs32Val bs) pos = 1 := by omega
      rcases hBit01 with hb | hb
      · simp [hb]; omega
      · rw [hb, show acc * 2 ||| 1 = acc * 2 + 1 by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_or]
          cases i with
          | zero => simp [Nat.testBit_zero]
          | succ n =>
            simp only [Nat.testBit_succ, show (acc * 2 + 1) / 2 = acc by omega,
              show (acc * 2) / 2 = acc by omega, show (1 : Nat) / 2 = 0 by decide,
              Nat.zero_testBit, Bool.or_false]]
        omega
    have hcnt' : c0.regs.X6 + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 m := by
      rw [h6, hm1]; exact bv32_ofNat_sub1_c2 (m + 1) (by omega) (by omega)
    obtain ⟨posNext, hposNextEq⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 pos + 0xffffffea#32 :=
      ⟨_, rfl⟩
    have hpos' : posNext =
        if m = 0 then posNext
        else BitVec.ofNat 32 (132 * h.val + 22 * (m - 1) + j) := by
      split
      · rfl
      · rename_i hm0
        rw [hposNextEq]
        have hme : (0xffffffea#32 : BitVec 32).toNat = 2 ^ 32 - 22 := by decide
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hme, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        unfold pos
        omega
    have hS := coreIoExec_of_slBlock4 2 10 0xbbc c2CmdBitOps c0 im0 []
      c2SubCmd_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
      (pre_c2CmdBit c0 im0 (-22) (-1) (by
        rw [h12', h4, hAddr]; exact isLocalWordAddr_add_c2 (by omega) hAl))
    let c1 : BioCoreState := { c0 with
      pc := 0xbd6#32
      regs := { c0.regs with
        X6 := BitVec.ofNat 32 m
        X8 := BitVec.ofNat 32 acc'
        X12 := posNext
        X13 := base + BitVec.ofNat 32 (4 * (pos / 32))
        X14 := BitVec.ofNat 32 (natBit (limbs32Val bs) pos) } }
    have heqS : evalSLBlock4 c2CmdBitOps c0 im0 [] =
        (c1, im0, [], purePcs ([0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
          0xbd0, 0xbd2, 0xbd4].map (BitVec.ofNat 32))) :=
      eval_c2CmdBit c0 im0 hpc (-22) (-1)
        (base + BitVec.ofNat 32 (4 * (pos / 32))) (bs.getD (pos / 32) 0#32)
        (BitVec.ofNat 32 (natBit (limbs32Val bs) pos)) (BitVec.ofNat 32 acc')
        posNext (BitVec.ofNat 32 m)
        (by rw [h12', h4]; exact hAddr) hRead (by rw [h12']; exact hBit)
        (by rw [h8]; exact hAccNext) (by rw [h12', hm22, ← hposNextEq]) hcnt'
    rw [heqS] at hS
    dsimp only at hS
    have heS := hS.1
    have hBr := coreIoExec_branch4_tgt 2 0xbd6 1 .x6 .x0 (-26) 4 0xbbc#32 0xbda#32 c1 im0
      c2SubCmd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    cases m with
    | zero =>
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0xbda#32 }, heS.trans hBr, hnt, hnp, rfl, rfl, rfl, rfl, ?_⟩
      change BitVec.ofNat 32 acc' = _
      congr 1
      simp only [acc', combExtractBitsAux, pos]
      rw [show 6 * 22 * h.val + 22 * 0 + j = 132 * h.val + 22 * 0 + j by omega]
      omega
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      have hposNext : posNext =
          BitVec.ofNat 32 (132 * h.val + 22 * m' + j) := by
        simpa using hpos'
      have hacc'Lt : acc' < 2 ^ (6 - (m' + 1)) := by
        have hlt2 : natBit (limbs32Val bs) pos < 2 := Nat.mod_lt _ (by decide)
        have hpow : 2 ^ (6 - (m' + 1)) = 2 * 2 ^ (6 - (m' + 1 + 1)) := by
          rw [show 6 - (m' + 1) = (6 - (m' + 1 + 1)) + 1 by omega, Nat.pow_succ]; omega
        rw [hpow]; dsimp only [acc']; omega
      obtain ⟨cF, heR, hntF, hnpF, hpcF, hfx1, hfx2, hfx11, hfx8⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0xbbc#32 } acc' hacc'Lt hnt hnp rfl
          h4 rfl rfl (by simpa [c1] using hposNext)
      have htr : (purePcs ([0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
          0xbd0, 0xbd2, 0xbd4].map (BitVec.ofNat 32)) ++ [(0xbd6#32, BioIoOp.pure)]) ++
          purePcs ((List.replicate (m' + 1) [0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
            0xbd0, 0xbd2, 0xbd4, 0xbd6]).flatten.map (BitVec.ofNat 32)) =
          purePcs ((List.replicate (m' + 2) [0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
            0xbd0, 0xbd2, 0xbd4, 0xbd6]).flatten.map (BitVec.ofNat 32)) := by
        simp only [List.replicate_succ, List.flatten_cons, purePcs, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append]
      refine ⟨cF, c2CoreIoExec_cast htr ((heS.trans hBr).trans heR), hntF, hnpF, hpcF, hfx1, hfx2,
        hfx11, ?_⟩
      rw [hfx8]
      congr 1
      simp only [acc', combExtractBitsAux, pos, Nat.pow_succ]
      have h1 : 6 * 22 * h.val + 22 * (m' + 1) + j = 132 * h.val + 22 * (m' + 1) + j := by omega
      rw [h1]
      grind

public section

/-- **Core 2 `c2_get_cmd` (`0x0ba8 -> ret`):** extracts the 6-bit signed comb command for
`(j < 22, h : Fin 2)` from `b[0..8]` at `144(sp)`, returning `mkCombCmd h idx neg` where
`(neg, idx) = combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) h.val j)`. -/
theorem c2_get_cmd_exec (c0 : BioCoreState) (im0 : Imem) (bs : List (BitVec 32))
    (hbs : bs.length = 9) (h : Fin 2) (j : Nat) (hj : j < 22)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0ba8#32)
    (h10 : c0.regs.X10 = BitVec.ofNat 32 j) (h11 : c0.regs.X11 = BitVec.ofNat 32 h.val)
    (hspHi : c0.regs.X2.toNat + 180 ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hB : readWords im0 (c0.regs.X2 + 144#32) 9 = bs) :
    let bits := combExtractBits 6 22 (limbs32Val bs) h.val j
    let dec := combDecodeCmd 6 bits
    let cmd := (if dec.1 then 0x80000000#32 else 0#32) |||
      BitVec.ofNat 32 (32 * (32 * h.val + dec.2))
    ∃ cF : BioCoreState,
      CoreIoExec 2 (c2GetCmdTr (h.val = 1)) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = c0.regs.X1 &&& ~~~1#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X10 = cmd := by
  have hPre := coreIoExec_of_slBlock4 2 1 0xba8 c2CmdPreOps c0 im0 []
    c2SubCmd_dec.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by dsimp only [SLBlock4Pre, c2CmdPreOps, Mini4Pre, execMini4]; trivial)
  have hePre := hPre.1
  dsimp only [evalSLBlock4, c2CmdPreOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hePre
  simp only [hpc, BitVec.zero_add,
    show (0xba8#32 : BitVec 32) + 2#32 = 0xbaa#32 from by decide] at hePre
  let c1 : BioCoreState :=
    { c0 with pc := 0xbaa#32, regs := { c0.regs with X12 := BitVec.ofNat 32 j } }
  have hePre' : CoreIoExec 2 [(0xba8#32, BioIoOp.pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) := by
    simpa only [c1, ← h10] using hePre
  have hBr := coreIoExec_branch4_tgt 2 0xbaa 0 .x11 .x0 6 2 0xbb0#32 0xbac#32 c1 im0
    c2SubCmd_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
  let c2 : BioCoreState := { c1 with
    pc := 0xbb0#32, regs := { c1.regs with X12 := BitVec.ofNat 32 (132 * h.val + j) } }
  have hHiExec : CoreIoExec 2
      (purePcs (([0xbaa] ++ if h.val = 1 then [0xbac] else []).map (BitVec.ofNat 32)))
      (fun c im => c = c1 ∧ im = im0) (fun c im => c = c2 ∧ im = im0) := by
    rcases h with ⟨hv, hlt⟩
    have hv01 : hv = 0 ∨ hv = 1 := by omega
    rcases hv01 with rfl | rfl
    · have hcond : (getSReg c1 .x11 == getSReg c1 .x0) = true := by
        simp only [getSReg, BioRegs.get, c1, h11]; rfl
      rw [hcond] at hBr
      simp only [↓reduceIte] at hBr
      have hc2eq : { c1 with pc := 0xbb0#32 } = c2 := by simp [c2, c1]
      rw [← hc2eq]
      exact c2CoreIoExec_cast (by dsimp only; rfl) hBr
    · have hcond : (getSReg c1 .x11 == getSReg c1 .x0) = false := by
        simp only [getSReg, BioRegs.get, c1, h11]; rfl
      rw [hcond] at hBr
      simp only [Bool.false_eq_true, ↓reduceIte] at hBr
      have hH := coreIoExec_of_slBlock4 2 1 0xbac c2CmdHiOps { c1 with pc := 0xbac#32 } im0 []
        c2SubCmd_dec.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
        (by dsimp only [SLBlock4Pre, c2CmdHiOps, Mini4Pre, execMini4]; trivial)
      have heH := hH.1
      dsimp only [evalSLBlock4, c2CmdHiOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at heH
      have hj132 : c1.regs.X12 + (132 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (132 * 1 + j) := by
        change BitVec.ofNat 32 j + (132 : Int64).toBitVec.setWidth 32 = _
        rw [show (132 : Int64).toBitVec.setWidth 32 = 132#32 from by decide]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      simp only [hj132, show (0xbac#32 : BitVec 32) + 4#32 = 0xbb0#32 from by decide] at heH
      exact c2CoreIoExec_cast (by dsimp only; rfl) (hBr.trans heH)
  have hI := coreIoExec_of_slBlock4 2 4 0xbb0 c2CmdInitOps c2 im0 []
    c2SubCmd_dec.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
    (by dsimp only [SLBlock4Pre, c2CmdInitOps, Mini4Pre, execMini4]; trivial)
  have heI := hI.1
  dsimp only [evalSLBlock4, c2CmdInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c2, c1] at heI
  have h110 : BitVec.ofNat 32 (132 * h.val + j) + (110 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (132 * h.val + 22 * 5 + j) := by
    rw [show (110 : Int64).toBitVec.setWidth 32 = 110#32 from by decide]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  simp only [h110, BitVec.zero_add,
    show (144 : Int64).toBitVec.setWidth 32 = 144#32 from by decide,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
    show (6 : Int64).toBitVec.setWidth 32 = 6#32 from by decide,
    show (0xbb0#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 = 0xbbc#32 from by decide] at heI
  let c3 : BioCoreState := { c2 with
    pc := 0xbbc#32
    regs := { c2.regs with
      X4 := c0.regs.X2 + 144#32, X6 := 6#32, X8 := 0#32,
      X12 := BitVec.ofNat 32 (132 * h.val + 22 * 5 + j) } }
  have hbaseHi : (c0.regs.X2 + 144#32).toNat + 36 ≤ 0x1000 := by
    simp [BitVec.toNat_add]; omega
  have hbaseAl : (c0.regs.X2 + 144#32).toNat % 4 = 0 := by
    simp [BitVec.toNat_add]; omega
  obtain ⟨c4, heL, hnt4, hnp4, hpc4, h4x1, h4x2, h4x11, h4x8⟩ :=
    c2CmdBitLoop_exec im0 (c0.regs.X2 + 144#32) bs hbs hbaseHi hbaseAl hB h j hj 6
      (by decide) (by decide) c3 0 (by decide) hload hnt hnp rfl rfl rfl rfl rfl
  simp only [Nat.zero_mul, Nat.zero_add] at h4x8
  have hE := coreIoExec_of_slBlock4 2 9 0xbda c2CmdEndOps c4 im0 []
    c2SubCmd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt4 hnp4 hpc4
    (pre_c2CmdEnd c4 im0 (-1))
  let bits := combExtractBits 6 22 (limbs32Val bs) h.val j
  obtain ⟨vm1, hvm1⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  have hkm1 : (-1 : Int64).toBitVec.setWidth 32 = vm1 := by rw [hvm1]; decide
  have heqE := eval_c2CmdEnd c4 im0 hpc4 (-1) (BitVec.ofNat 32 bits) (BitVec.ofNat 32 h.val) vm1
    h4x8 (h4x11.trans h11) hkm1
  change evalSLBlock4 c2CmdEndOps c4 im0 [] = _ at heqE
  rw [heqE] at hE
  dsimp only at hE
  have heE := hE.1
  have hBitsLt : bits < 64 := by
    have hGo : ∀ m, combExtractBitsAux 6 22 (limbs32Val bs) h.val j m < 2 ^ m := by
      intro m; induction m with
      | zero => simp [combExtractBitsAux]
      | succ m ih =>
        simp only [combExtractBitsAux, Nat.pow_succ]
        have hlt2 : natBit (limbs32Val bs) (6 * 22 * h.val + 22 * m + j) < 2 :=
          Nat.mod_lt _ (by decide)
        have h01 : natBit (limbs32Val bs) (6 * 22 * h.val + 22 * m + j) = 0 ∨
            natBit (limbs32Val bs) (6 * 22 * h.val + 22 * m + j) = 1 := by omega
        rcases h01 with h0 | h0 <;> rw [h0] <;> omega
    exact hGo 6
  have hCmdEq :
      ((((BitVec.ofNat 32 bits ^^^ ((BitVec.ofNat 32 bits).ushiftRight 5 + vm1)) &&& 31#32) <<<
        5) ||| (BitVec.ofNat 32 h.val <<< 10)) |||
      (((BitVec.ofNat 32 bits).ushiftRight 5 + vm1) <<< 31) =
      ((if (combDecodeCmd 6 bits).1 then 0x80000000#32 else 0#32) |||
        BitVec.ofNat 32 (32 * (32 * h.val + (combDecodeCmd 6 bits).2))) := by
    rw [hvm1]
    have hOrSh : ∀ (hv : Fin 2) (iv : Nat), iv < 32 →
        ((BitVec.ofNat 32 iv <<< 5) ||| (BitVec.ofNat 32 hv.val <<< 10)) =
          BitVec.ofNat 32 (32 * (32 * hv.val + iv)) := by
      intro hv iv hiv
      have h01 : hv.val = 0 ∨ hv.val = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.zero_mod, Nat.zero_mul, Nat.or_zero]
        omega
      · rw [h1]
        have hOrNat : ∀ k : Fin 32, k.val * 32 ||| 1024 = 1024 + k.val * 32 := by decide
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : iv < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : iv * 2 ^ 5 < 2 ^ 32),
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 1 * 2 ^ 10 <
            2 ^ 32),
          Nat.mod_eq_of_lt (by omega : 32 * (32 * 1 + iv) < 2 ^ 32)]
        have hEq := hOrNat ⟨iv, hiv⟩
        dsimp only at hEq
        change iv * 32 ||| 1024 = 32 * (32 * 1 + iv)
        rw [hEq]; omega
    rcases Nat.lt_or_ge bits 32 with hlt | hge
    · have hsr : (BitVec.ofNat 32 bits).ushiftRight 5 = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.ofNat 32 bits >>> 5).toNat = 0
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
      have hSub : (BitVec.ofNat 32 bits ^^^ 0xffffffff#32) &&& 31#32 =
          BitVec.ofNat 32 (31 - bits) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from by decide,
          BitVec.xor_allOnes, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32),
          Nat.mod_eq_of_lt (by decide : 31 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : 31 - bits < 2 ^ 32),
          show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        omega
      have hDec : combDecodeCmd 6 bits = (true, 31 - bits) := by
        simp only [combDecodeCmd, show 2 ^ (6 - 1) = 32 by decide,
          show bits / 32 = 0 by omega, show bits % 32 = bits by omega, beq_self_eq_true, ↓reduceIte]
      rw [hsr, show (0#32 : BitVec 32) + 0xffffffff#32 = 0xffffffff#32 from by decide,
        hSub, hOrSh h (31 - bits) (by omega),
        show (0xffffffff#32 : BitVec 32) <<< 31 = 0x80000000#32 from by decide, hDec]
      simp only [↓reduceIte, BitVec.or_comm]
    · have hsr : (BitVec.ofNat 32 bits).ushiftRight 5 = 1#32 := by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.ofNat 32 bits >>> 5).toNat = 1
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
      have hAnd : (BitVec.ofNat 32 bits ^^^ 0#32) &&& 31#32 = BitVec.ofNat 32 (bits % 32) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.xor_zero, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32),
          Nat.mod_eq_of_lt (by decide : 31 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : bits % 32 < 2 ^ 32),
          show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have hDec : combDecodeCmd 6 bits = (false, bits % 32) := by
        simp only [combDecodeCmd, show 2 ^ (6 - 1) = 32 by decide,
          show bits / 32 = 1 by omega, show (1 == 0) =
            false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [hsr, show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from by decide,
        hAnd, hOrSh h (bits % 32) (by omega),
        show (0#32 : BitVec 32) <<< 31 = 0#32 from by decide, hDec]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_comm]
  let mMask := (BitVec.ofNat 32 bits).ushiftRight 5 + vm1
  let x8' := (((BitVec.ofNat 32 bits ^^^ mMask) &&& 31#32) <<< 5) ||| (BitVec.ofNat 32 h.val <<< 10)
  let x13' := mMask <<< 31
  let c5 : BioCoreState := { c4 with pc := 0xbf0#32, regs := { c4.regs with
    X8 := x8', X10 := x8' ||| x13', X11 := BitVec.ofNat 32 h.val <<< 10, X13 := x13' } }
  have hRet := coreIoExec_jalr4 2 0xbf0 .x1 c5 im0 c2SubCmd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hload hnt4 hnp4 rfl
  have hFull := ((((hePre'.trans hHiExec).trans heI).trans heL).trans heE).trans hRet
  have htr : (((([(0xba8#32, BioIoOp.pure)] ++
      purePcs (([0xbaa] ++ if h.val = 1 then [0xbac] else []).map (BitVec.ofNat 32))) ++
      purePcs ([0xbb0, 0xbb4, 0xbb8, 0xbba].map (BitVec.ofNat 32))) ++
      purePcs ((List.replicate 6 [0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
        0xbd0, 0xbd2, 0xbd4, 0xbd6]).flatten.map (BitVec.ofNat 32))) ++
      purePcs ([0xbda, 0xbde, 0xbe0, 0xbe2, 0xbe4, 0xbe6, 0xbe8, 0xbea, 0xbec].map
        (BitVec.ofNat 32))) ++ [(0xbf0#32, BioIoOp.pure)] = c2GetCmdTr (h.val = 1) := by
    dsimp only [c2GetCmdTr]
    generalize (List.replicate 6 [0xbbc, 0xbc0, 0xbc2, 0xbc4, 0xbc8, 0xbcc, 0xbce,
      0xbd0, 0xbd2, 0xbd4, 0xbd6]).flatten = bl
    rcases h with ⟨hv, hlt⟩
    have hv01 : hv = 0 ∨ hv = 1 := by omega
    rcases hv01 with rfl | rfl <;>
      simp only [purePcs, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append, show (0 = 1) = False from by decide,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, c2CoreIoExec_cast htr hFull,
    hnt4, hnp4, by change c4.regs.X1 &&& ~~~1#32 = _; rw [h4x1], h4x1, h4x2, hCmdEq⟩

private theorem c2SubTail_exec (c : BioCoreState) (im : Imem) (cnt : Nat)
    (hcnt : cnt = 4 ∨ cnt = 3 ∨ cnt = 2 ∨ cnt = 1)
    (hld : coreImemLoaded 2 im) (hnt' : c.trapped = false) (hnp' : c.pendingWb = none)
    (hpc' : c.pc = 0xb54#32) (h15' : c.regs.X15 = BitVec.ofNat 32 cnt) :
    CoreIoExec 2 (purePcs ([0xb54, 0xb56, 0xb58, 0xb5a].map (BitVec.ofNat 32)))
      (fun c' im' => c' = c ∧ im' = im)
      (fun c' im' => c' = { c with
        pc := if cnt = 1 then 0xb5c#32 else 0xb24#32
        regs := { c.regs with
          X10 := c.regs.X10 + 8#32, X12 := c.regs.X12 + 8#32,
          X15 := BitVec.ofNat 32 (cnt - 1) } } ∧ im' = im) := by
  have hcm1 : c.regs.X15 + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (cnt - 1) := by
    rw [h15']; rcases hcnt with rfl | rfl | rfl | rfl <;> decide
  have hT := coreIoExec_of_slBlock4 2 3 0xb54 c2SubTailOps c im [] c2SubCmd_dec.2.2.2.2.1
    hld hnt' hnp' hpc' (pre_c2SubTail c im (-1))
  let cT : BioCoreState := { c with pc := 0xb5a#32, regs := { c.regs with
    X10 := c.regs.X10 + 8#32, X12 := c.regs.X12 + 8#32, X15 := BitVec.ofNat 32 (cnt - 1) } }
  have heqT : evalSLBlock4 c2SubTailOps c im [] =
      (cT, im, [], purePcs ([0xb54, 0xb56, 0xb58].map (BitVec.ofNat 32))) :=
    eval_c2SubTail c im hpc' (-1) (BitVec.ofNat 32 (cnt - 1)) hcm1
  rw [heqT] at hT
  dsimp only at hT
  have heT := hT.1
  have hBr := coreIoExec_branch4_tgt 2 0xb5a 1 .x15 .x0 (-54) 2 0xb24#32 0xb5c#32 cT im
    c2SubCmd_dec.2.2.2.2.2.1 (by decide) (by decide) hld hnt' hnp' rfl
  have hpcT : (if (BitVec.ofNat 32 (cnt - 1) != 0#32) = true then 0xb24#32 else 0xb5c#32) =
      if cnt = 1 then 0xb5c#32 else 0xb24#32 := by
    rcases hcnt with rfl | rfl | rfl | rfl <;> decide
  have htrT : purePcs ([0xb54, 0xb56, 0xb58].map (BitVec.ofNat 32)) ++ [(0xb5a#32, BioIoOp.pure)] =
      purePcs ([0xb54, 0xb56, 0xb58, 0xb5a].map (BitVec.ofNat 32)) := rfl
  dsimp only [getSReg, BioRegs.get, cT] at hBr
  rw [hpcT] at hBr
  exact c2CoreIoExec_cast htrT (heT.trans hBr)

private def c2SubImF (im0 : Imem) (out0 dst0 : BitVec 32)
    (f0 f1 f2 f3 f4 f5 f6 f7 g0 g1 g2 g3 g4 g5 g6 g7 : BitVec 32) : Imem :=
  let imI := im0.writeWord ((dst0 + 28#32).extractLsb' 2 10) g7
  let imS0 := (imI.writeWord (dst0.extractLsb' 2 10) g0).writeWord (out0.extractLsb' 2 10) f0
  let imS1 := (imS0.writeWord ((dst0 + 4#32).extractLsb' 2 10) g1).writeWord
    ((out0 + 4#32).extractLsb' 2 10) f1
  let imS2 := (imS1.writeWord ((dst0 + 8#32).extractLsb' 2 10) g2).writeWord
    ((out0 + 8#32).extractLsb' 2 10) f2
  let imS3 := (imS2.writeWord ((dst0 + 12#32).extractLsb' 2 10) g3).writeWord
    ((out0 + 12#32).extractLsb' 2 10) f3
  let imS4 := (imS3.writeWord ((dst0 + 16#32).extractLsb' 2 10) g4).writeWord
    ((out0 + 16#32).extractLsb' 2 10) f4
  let imS5 := (imS4.writeWord ((dst0 + 20#32).extractLsb' 2 10) g5).writeWord
    ((out0 + 20#32).extractLsb' 2 10) f5
  let imS6 := (imS5.writeWord ((dst0 + 24#32).extractLsb' 2 10) g6).writeWord
    ((out0 + 24#32).extractLsb' 2 10) f6
  imS6.writeWord ((out0 + 28#32).extractLsb' 2 10) f7

private theorem c2Sub_mem_spec (im0 : Imem) (out0 dst0 : BitVec 32)
    (f0 f1 f2 f3 f4 f5 f6 f7 g0 g1 g2 g3 g4 g5 g6 g7 : BitVec 32)
    (hoHi : out0.toNat + 32 ≤ 0x1000) (hoAl : out0.toNat % 4 = 0)
    (hdHi : dst0.toNat + 32 ≤ 0x1000) (hdAl : dst0.toNat % 4 = 0)
    (hDisj : out0.toNat + 32 ≤ dst0.toNat ∨ dst0.toNat + 32 ≤ out0.toNat) :
    let imF := c2SubImF im0 out0 dst0 f0 f1 f2 f3 f4 f5 f6 f7 g0 g1 g2 g3 g4 g5 g6 g7
    readWords imF out0 8 = [f0, f1, f2, f3, f4, f5, f6, f7] ∧
    readWords imF dst0 8 = [g0, g1, g2, g3, g4, g5, g6, g7] ∧
    (∀ w : BitVec 10,
      (w.toNat < out0.toNat / 4 ∨ out0.toNat / 4 + 8 ≤ w.toNat) →
      (w.toNat < dst0.toNat / 4 ∨ dst0.toNat / 4 + 8 ≤ w.toNat) →
      imF.readWord w = im0.readWord w) := by
  intro imF
  have hWr : ∀ (m : Imem) (x w : BitVec 10) (v : BitVec 32) (k : Nat),
      x.toNat = k → (m.writeWord x v).readWord w = if w.toNat = k then v else m.readWord w := by
    intro m x w v k hx
    rw [readWord_writeWord_ite, ← hx]
    by_cases h : w = x
    · subst h; simp
    · have hn : w.toNat ≠ x.toNat := fun ht => h (BitVec.eq_of_toNat_eq ht)
      simp [beq_false_of_ne h, hn]
  have hOidx : ∀ j < 8, ((out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10).toNat =
      out0.toNat / 4 + j := fun j hj => bv32_idx_add_c2 out0 j (by omega) hoAl
  have hDidx : ∀ j < 8, ((dst0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10).toNat =
      dst0.toNat / 4 + j := fun j hj => bv32_idx_add_c2 dst0 j (by omega) hdAl
  have hO0 : (out0.extractLsb' 2 10).toNat = out0.toNat / 4 + 0 := by
    simpa [BitVec.add_zero] using hOidx 0 (by decide)
  have hD0 : (dst0.extractLsb' 2 10).toNat = dst0.toNat / 4 + 0 := by
    simpa [BitVec.add_zero] using hDidx 0 (by decide)
  have hFlat : ∀ w : BitVec 10, imF.readWord w =
      if w.toNat = out0.toNat / 4 + 7 then f7
      else if w.toNat = out0.toNat / 4 + 6 then f6
      else if w.toNat = dst0.toNat / 4 + 6 then g6
      else if w.toNat = out0.toNat / 4 + 5 then f5
      else if w.toNat = dst0.toNat / 4 + 5 then g5
      else if w.toNat = out0.toNat / 4 + 4 then f4
      else if w.toNat = dst0.toNat / 4 + 4 then g4
      else if w.toNat = out0.toNat / 4 + 3 then f3
      else if w.toNat = dst0.toNat / 4 + 3 then g3
      else if w.toNat = out0.toNat / 4 + 2 then f2
      else if w.toNat = dst0.toNat / 4 + 2 then g2
      else if w.toNat = out0.toNat / 4 + 1 then f1
      else if w.toNat = dst0.toNat / 4 + 1 then g1
      else if w.toNat = out0.toNat / 4 + 0 then f0
      else if w.toNat = dst0.toNat / 4 + 0 then g0
      else if w.toNat = dst0.toNat / 4 + 7 then g7
      else im0.readWord w := fun w => by
    dsimp only [imF, c2SubImF]
    rw [hWr _ _ w _ _ (hOidx 7 (by decide)), hWr _ _ w _ _ (hOidx 6 (by decide)),
      hWr _ _ w _ _ (hDidx 6 (by decide)), hWr _ _ w _ _ (hOidx 5 (by decide)),
      hWr _ _ w _ _ (hDidx 5 (by decide)), hWr _ _ w _ _ (hOidx 4 (by decide)),
      hWr _ _ w _ _ (hDidx 4 (by decide)), hWr _ _ w _ _ (hOidx 3 (by decide)),
      hWr _ _ w _ _ (hDidx 3 (by decide)), hWr _ _ w _ _ (hOidx 2 (by decide)),
      hWr _ _ w _ _ (hDidx 2 (by decide)), hWr _ _ w _ _ (hOidx 1 (by decide)),
      hWr _ _ w _ _ (hDidx 1 (by decide)), hWr _ _ w _ _ hO0,
      hWr _ _ w _ _ hD0, hWr _ _ w _ _ (hDidx 7 (by decide))]
  have hO : ∀ j (hj : j < 8), imF.readWord ((out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      [f0, f1, f2, f3, f4, f5, f6, f7][j]'(by simp; omega) := fun j hj => by
    rw [hFlat, hOidx j hj]
    have hcc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat (first | exact ite_eq_left rfl | rw [ite_eq_right (by omega)])
  have hD : ∀ j (hj : j < 8), imF.readWord ((dst0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      [g0, g1, g2, g3, g4, g5, g6, g7][j]'(by simp; omega) := fun j hj => by
    rw [hFlat, hDidx j hj]
    have hcc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat (first | exact ite_eq_left rfl | rw [ite_eq_right (by omega)])
  refine ⟨?_, ?_, fun w hwo hwd => ?_⟩
  · simp only [readWords, BitVec.add_assoc,
      show (4#32 : BitVec 32) + 4#32 = 8#32 from by decide,
      show (8#32 : BitVec 32) + 4#32 = 12#32 from by decide,
      show (12#32 : BitVec 32) + 4#32 = 16#32 from by decide,
      show (16#32 : BitVec 32) + 4#32 = 20#32 from by decide,
      show (20#32 : BitVec 32) + 4#32 = 24#32 from by decide,
      show (24#32 : BitVec 32) + 4#32 = 28#32 from by decide]
    rw [show imF.readWord (out0.extractLsb' 2 10) = f0 by
        simpa [BitVec.add_zero] using hO 0 (by decide),
      hO 1 (by decide), hO 2 (by decide), hO 3 (by decide), hO 4 (by decide),
      hO 5 (by decide), hO 6 (by decide), hO 7 (by decide)]
    rfl
  · simp only [readWords, BitVec.add_assoc,
      show (4#32 : BitVec 32) + 4#32 = 8#32 from by decide,
      show (8#32 : BitVec 32) + 4#32 = 12#32 from by decide,
      show (12#32 : BitVec 32) + 4#32 = 16#32 from by decide,
      show (16#32 : BitVec 32) + 4#32 = 20#32 from by decide,
      show (20#32 : BitVec 32) + 4#32 = 24#32 from by decide,
      show (24#32 : BitVec 32) + 4#32 = 28#32 from by decide]
    rw [show imF.readWord (dst0.extractLsb' 2 10) = g0 by
        simpa [BitVec.add_zero] using hD 0 (by decide),
      hD 1 (by decide), hD 2 (by decide), hD 3 (by decide), hD 4 (by decide),
      hD 5 (by decide), hD 6 (by decide), hD 7 (by decide)]
    rfl
  · rw [hFlat]
    repeat (rw [ite_eq_right (by omega)])

/-- **Core 2 `c2_sub_pop_x18_push_x16` (`0x0af8 -> ret`):** Duff's-2× fused limb-7-first
`F'(a0, ->FIFO0) = pfSub8 C (pop G_neg<-FIFO2 -> a2)`. Preserves `a0, sp, ra`. -/
theorem c2_sub_pop_x18_push_x16_exec (c0 : BioCoreState) (im0 : Imem)
    (cVals gVals : List (BitVec 32))
    (hgl : gVals.length = 8) (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x0af8#32)
    (ha0Lo : coreStackBase 2 ≤ c0.regs.X10.toNat) (ha0Hi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (ha0Al : c0.regs.X10.toNat % 4 = 0)
    (ha2Lo : coreStackBase 2 ≤ c0.regs.X12.toNat) (ha2Hi : c0.regs.X12.toNat + 32 ≤ 0x1000)
    (ha2Al : c0.regs.X12.toNat % 4 = 0)
    (hDisj : c0.regs.X10.toNat + 32 ≤ c0.regs.X12.toNat ∨
      c0.regs.X12.toNat + 32 ≤ c0.regs.X10.toNat)
    (hC : readWords im0 c0.regs.X10 8 = cVals) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 (c2SubPopX18PushX16Tr cVals gVals) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = pfSub8 cVals gVals ∧
      readWords imF c0.regs.X12 8 = gVals ∧
      (∀ w : BitVec 10,
        (w.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ w.toNat) →
        (w.toNat < c0.regs.X12.toNat / 4 ∨ c0.regs.X12.toNat / 4 + 8 ≤ w.toNat) →
        imF.readWord w = im0.readWord w) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hcl : cVals.length = 8 := by rw [← hC, readWords_length]
  rcases cVals with _ | ⟨s0,
    _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hcl
  rcases gVals with _ | ⟨g0,
    _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hgl
  let out0 := c0.regs.X10
  let dst0 := c0.regs.X12
  have hoLo : coreStackBase 2 ≤ out0.toNat := ha0Lo
  have hoHi : out0.toNat + 32 ≤ 0x1000 := ha0Hi
  have hoAl : out0.toNat % 4 = 0 := ha0Al
  have hdLo : coreStackBase 2 ≤ dst0.toNat := ha2Lo
  have hdHi : dst0.toNat + 32 ≤ 0x1000 := ha2Hi
  have hdAl : dst0.toNat % 4 = 0 := ha2Al
  have hodDisj : out0.toNat + 32 ≤ dst0.toNat ∨ dst0.toNat + 32 ≤ out0.toNat := hDisj
  have hNeOD : ∀ i j, i < 8 → j < 8 →
      (out0 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (dst0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := fun i j hi hj =>
    writeWord_idx_ne_c2 (by omega) hoAl (by omega) hdAl (by rcases hodDisj with h | h <;> omega)
  have hNeOO : ∀ i j, i < 8 → j < 8 → i ≠ j →
      (out0 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := fun i j hi hj hij =>
    writeWord_idx_ne_c2 (by omega) hoAl (by omega) hoAl (by omega)
  have hrC : ∀ k (hk : k < 8), im0.readWord ((out0 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [s0, s1, s2, s3, s4, s5, s6, s7][k]'(by simp; omega) := fun k hk => by
    have hGo : ∀ (l : List (BitVec 32)) (b : BitVec 32) (i : Nat) (hi : i < l.length),
        readWords im0 b l.length = l →
        im0.readWord ((b + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) = l[i]'hi := by
      intro l; induction l with
      | nil => intro _ _ hi; simp at hi
      | cons a t iht =>
        intro b i hi hr
        cases i with
        | zero =>
          simp only [Nat.mul_zero, BitVec.add_zero]
          simp only [List.length_cons, readWords, List.cons.injEq] at hr; exact hr.1
        | succ i' =>
          have h1 : b + BitVec.ofNat 32 (4 * (i' + 1)) = (b + 4#32) + BitVec.ofNat 32 (4 * i') := by
            rw [BitVec.add_assoc]; congr 1
            rw [show 4 * (i' + 1) = 4 + 4 * i' by omega, BitVec.ofNat_add]
          simp only [List.length_cons, readWords, List.cons.injEq] at hr
          rw [h1]; exact iht (b + 4#32) i' (Nat.lt_of_succ_lt_succ hi) hr.2
    exact hGo [s0, s1, s2, s3, s4, s5, s6, s7] out0 k (by simp; omega) hC
  let d7 := s7 - g7
  let u7 : BitVec 32 := if s7.ult g7 then 1#32 else 0#32
  let bor0 := ((u7 <<< 1) - d7.ushiftRight 31 + 1#32) * 19#32
  let hi7 := 0x80000000#32 ||| d7
  have hr7 : im0.readWord ((out0 + 28#32).extractLsb' 2 10) = s7 := hrC 7 (by decide)
  obtain ⟨outM4, houtM4⟩ : ∃ v : BitVec 32, v = out0 + 0xfffffffc#32 := ⟨_, rfl⟩
  obtain ⟨dstM4, hdstM4⟩ : ∃ v : BitVec 32, v = dst0 + 0xfffffffc#32 := ⟨_, rfl⟩
  have hm4 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  have hI := coreIoExec_of_slBlock4 2 16 0xaf8 c2SubInitOps c0 im0 [g7] c2SubCmd_dec.1
    hload hnt hnp hpc (pre_c2SubInit c0 im0 g7 (-4)
      (isLocalWordAddr_add_c2 (k := 7) (by omega) ha0Al)
      (isCoreStackAddr_add_c2 (k := 7) ha2Lo (by omega) ha2Al))
  let imI := im0.writeWord ((dst0 + 28#32).extractLsb' 2 10) g7
  let cI : BioCoreState := { c0 with
    pc := 0xb22#32
    regs := { c0.regs with
      X5 := hi7, X8 := bor0, X9 := 19#32, X10 := outM4,
      X12 := dstM4, X13 := d7, X14 := g7, X15 := 4#32 } }
  have heqI : evalSLBlock4 c2SubInitOps c0 im0 [g7] =
      (cI, imI, [],
       [(0xaf8#32, BioIoOp.pure), (0xafa#32, .fifoPop 2 g7)] ++
       purePcs ([0xafc, 0xb00, 0xb02, 0xb04, 0xb08, 0xb0a, 0xb0c, 0xb0e, 0xb10, 0xb14,
         0xb18, 0xb1c, 0xb1e, 0xb20].map (BitVec.ofNat 32))) :=
    eval_c2SubInit c0 im0 g7 s7 outM4 dstM4 hpc (-4) hr7 (by rw [hm4, ← houtM4]) (by rw [hm4,
      ← hdstM4])
  rw [heqI] at hI
  dsimp only at hI
  have heI := hI.1
  have hldI := hI.2.1
  have houtM4_4 : outM4 + 4#32 = out0 := by
    rw [houtM4, BitVec.add_assoc, show (0xfffffffc#32 : BitVec 32) + 4#32 = 0#32 from by decide,
      BitVec.add_zero]
  have hdstM4_4 : dstM4 + 4#32 = dst0 := by
    rw [hdstM4, BitVec.add_assoc, show (0xfffffffc#32 : BitVec 32) + 4#32 = 0#32 from by decide,
      BitVec.add_zero]
  have hJ := coreIoExec_jal4_tgt 2 0xb22 .x0 26 2 0xb24#32 0xb3c#32 cI imI
    c2SubCmd_dec.2.1 (by decide) (by decide) hldI hnt hnp rfl
  dsimp only [setSReg] at hJ
  have hTailStep := c2SubTail_exec
  -- Chain the 7 steps (0, then 1&2, then 3&4, then 5&6)
  rcases hst0 : pfSubStep s0 g0 bor0 with ⟨f0, b1⟩
  rcases hst1 : pfSubStep s1 g1 b1 with ⟨f1, b2⟩
  rcases hst2 : pfSubStep s2 g2 b2 with ⟨f2, b3⟩
  rcases hst3 : pfSubStep s3 g3 b3 with ⟨f3, b4⟩
  rcases hst4 : pfSubStep s4 g4 b4 with ⟨f4, b5⟩
  rcases hst5 : pfSubStep s5 g5 b5 with ⟨f5, b6⟩
  rcases hst6 : pfSubStep s6 g6 b6 with ⟨f6, b7⟩
  have hP : ∀ (p : BitVec 32) (a b c : BitVec 32), a + b = c → (p + a) + b = p + c := by
    intro p a b c h; rw [BitVec.add_assoc, h]
  have hO : ∀ (i : Nat), out0 + BitVec.ofNat 32 (4 * i) = out0 + BitVec.ofNat 32 (4 * i) := fun _ =>
    rfl
  -- Step 0 (isA=false, addr = out0+0, dst0+0)
  have hr0 : imI.readWord (out0.extractLsb' 2 10) = s0 := by
    simp only [imI, readWord_writeWord_ite,
      beq_false_of_ne (by simpa [BitVec.add_zero] using hNeOD 0 7 (by decide) (by decide)),
      Bool.false_eq_true, ↓reduceIte]
    simpa [BitVec.add_zero] using hrC 0 (by decide)
  obtain ⟨cS0, he0, hld0, hnt0, hnp0, hpc0, h0x1, h0x2, h0x5, h0x8, h0x10, h0x12, h0x15⟩ :=
    c2SubStep_exec false { cI with pc := 0xb3c#32 } imI out0 dst0 s0 g0 bor0 hldI hnt hnp rfl
      (by simpa [cI] using houtM4_4) (by simpa [cI] using hdstM4_4) rfl
      hoLo (by omega) hoAl hdLo (by omega) hdAl hr0
  rw [hst0] at he0 hld0 h0x8
  let imS0 := (imI.writeWord (dst0.extractLsb' 2 10) g0).writeWord (out0.extractLsb' 2 10) f0
  have heT0 := hTailStep cS0 imS0 4 (.inl rfl) hld0 hnt0 hnp0 hpc0 h0x15
  let cT0 : BioCoreState := { cS0 with pc := 0xb24#32, regs := { cS0.regs with
    X10 := out0 + 4#32, X12 := dst0 + 4#32, X15 := 3#32 } }
  have houtM4_8 : outM4 + 8#32 = out0 + 4#32 := by
    rw [houtM4, BitVec.add_assoc, show (0xfffffffc#32 : BitVec 32) + 8#32 = 4#32 from by decide]
  have hdstM4_8 : dstM4 + 8#32 = dst0 + 4#32 := by
    rw [hdstM4, BitVec.add_assoc, show (0xfffffffc#32 : BitVec 32) + 8#32 = 4#32 from by decide]
  have heT0' : CoreIoExec 2 (purePcs ([0xb54, 0xb56, 0xb58, 0xb5a].map (BitVec.ofNat 32)))
      (fun c im => c = cS0 ∧ im = imS0) (fun c im => c = cT0 ∧ im = imS0) := by
    simpa [cT0, cI, h0x10, h0x12, houtM4_8, hdstM4_8] using heT0
  -- Step 1 (isA=true, out0+4, dst0+4) & Step 2 (isA=false, out0+8, dst0+8)
  have hr1 : imS0.readWord ((out0 + 4#32).extractLsb' 2 10) = s1 := by
    simp only [imS0, imI, readWord_writeWord_ite,
      beq_false_of_ne (by
        simpa [BitVec.add_zero] using hNeOO 1 0 (by decide) (by decide) (by decide)),
      beq_false_of_ne (by simpa [BitVec.add_zero] using hNeOD 1 0 (by decide) (by decide)),
      beq_false_of_ne (hNeOD 1 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrC 1 (by decide)
  obtain ⟨cS1, he1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x8, h1x10, h1x12, h1x15⟩ :=
    c2SubStep_exec true cT0 imS0 (out0 + 4#32) (dst0 + 4#32) s1 g1 b1 hld0 hnt0 hnp0 rfl
      (by simp [cT0]) (by simp [cT0]) h0x8
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega)
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega) hr1
  rw [hst1] at he1 hld1 h1x8
  let imS1 := (imS0.writeWord ((dst0 + 4#32).extractLsb' 2 10) g1).writeWord ((out0 +
    4#32).extractLsb' 2 10) f1
  have hr2 : imS1.readWord ((out0 + 8#32).extractLsb' 2 10) = s2 := by
    simp only [imS1, imS0, imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 2 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 2 1 (by decide) (by decide)),
      beq_false_of_ne (by
        simpa [BitVec.add_zero] using hNeOO 2 0 (by decide) (by decide) (by decide)),
      beq_false_of_ne (by simpa [BitVec.add_zero] using hNeOD 2 0 (by decide) (by decide)),
      beq_false_of_ne (hNeOD 2 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrC 2 (by decide)
  obtain ⟨cS2, he2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x5, h2x8, h2x10, h2x12, h2x15⟩ :=
    c2SubStep_exec false cS1 imS1 (out0 + 8#32) (dst0 + 8#32) s2 g2 b2 hld1 hnt1 hnp1 hpc1
      (by rw [h1x10]; exact hP _ _ _ _ (by decide)) (by rw [h1x12]; exact hP _ _ _ _ (by decide))
        h1x8
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega)
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega) hr2
  rw [hst2] at he2 hld2 h2x8
  let imS2 := (imS1.writeWord ((dst0 + 8#32).extractLsb' 2 10) g2).writeWord ((out0 +
    8#32).extractLsb' 2 10) f2
  have heT1 := hTailStep cS2 imS2 3 (.inr (.inl rfl)) hld2 hnt2 hnp2 hpc2 (h2x15.trans h1x15)
  let cT1 : BioCoreState := { cS2 with pc := 0xb24#32, regs := { cS2.regs with
    X10 := out0 + 12#32, X12 := dst0 + 12#32, X15 := 2#32 } }
  have heT1' : CoreIoExec 2 (purePcs ([0xb54, 0xb56, 0xb58, 0xb5a].map (BitVec.ofNat 32)))
      (fun c im => c = cS2 ∧ im = imS2) (fun c im => c = cT1 ∧ im = imS2) := by
    simpa [cT1, cT0, h2x10, h1x10, h2x12, h1x12, BitVec.add_assoc] using heT1
  -- Step 3 (isA=true, out0+12) & Step 4 (isA=false, out0+16)
  have hr3 : imS2.readWord ((out0 + 12#32).extractLsb' 2 10) = s3 := by
    simp only [imS2, imS1, imS0, imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 3 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 3 2 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 3 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 3 1 (by decide) (by decide)),
      beq_false_of_ne (by
        simpa [BitVec.add_zero] using hNeOO 3 0 (by decide) (by decide) (by decide)),
      beq_false_of_ne (by simpa [BitVec.add_zero] using hNeOD 3 0 (by decide) (by decide)),
      beq_false_of_ne (hNeOD 3 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrC 3 (by decide)
  obtain ⟨cS3, he3, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x5, h3x8, h3x10, h3x12, h3x15⟩ :=
    c2SubStep_exec true cT1 imS2 (out0 + 12#32) (dst0 + 12#32) s3 g3 b3 hld2 hnt2 hnp2 rfl
      (by simp [cT1]) (by simp [cT1]) h2x8
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega)
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega) hr3
  rw [hst3] at he3 hld3 h3x8
  let imS3 := (imS2.writeWord ((dst0 + 12#32).extractLsb' 2 10) g3).writeWord ((out0 +
    12#32).extractLsb' 2 10) f3
  have hr4 : imS3.readWord ((out0 + 16#32).extractLsb' 2 10) = s4 := by
    simp only [imS3, imS2, imS1, imS0, imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 4 3 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 4 3 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 4 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 4 2 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 4 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 4 1 (by decide) (by decide)),
      beq_false_of_ne (by
        simpa [BitVec.add_zero] using hNeOO 4 0 (by decide) (by decide) (by decide)),
      beq_false_of_ne (by simpa [BitVec.add_zero] using hNeOD 4 0 (by decide) (by decide)),
      beq_false_of_ne (hNeOD 4 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrC 4 (by decide)
  obtain ⟨cS4, he4, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x5, h4x8, h4x10, h4x12, h4x15⟩ :=
    c2SubStep_exec false cS3 imS3 (out0 + 16#32) (dst0 + 16#32) s4 g4 b4 hld3 hnt3 hnp3 hpc3
      (by rw [h3x10]; exact hP _ _ _ _ (by decide)) (by rw [h3x12]; exact hP _ _ _ _ (by decide))
        h3x8
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega)
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega) hr4
  rw [hst4] at he4 hld4 h4x8
  let imS4 := (imS3.writeWord ((dst0 + 16#32).extractLsb' 2 10) g4).writeWord ((out0 +
    16#32).extractLsb' 2 10) f4
  have heT2 := hTailStep cS4 imS4 2 (.inr (.inr (.inl rfl))) hld4 hnt4 hnp4 hpc4 (h4x15.trans h3x15)
  let cT2 : BioCoreState := { cS4 with pc := 0xb24#32, regs := { cS4.regs with
    X10 := out0 + 20#32, X12 := dst0 + 20#32, X15 := 1#32 } }
  have heT2' : CoreIoExec 2 (purePcs ([0xb54, 0xb56, 0xb58, 0xb5a].map (BitVec.ofNat 32)))
      (fun c im => c = cS4 ∧ im = imS4) (fun c im => c = cT2 ∧ im = imS4) := by
    simpa [cT2, cT1, h4x10, h3x10, h4x12, h3x12, BitVec.add_assoc] using heT2
  -- Step 5 (isA=true, out0+20) & Step 6 (isA=false, out0+24)
  have hr5 : imS4.readWord ((out0 + 20#32).extractLsb' 2 10) = s5 := by
    simp only [imS4, imS3, imS2, imS1, imS0, imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 5 4 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 4 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 5 3 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 3 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 5 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 2 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 5 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 1 (by decide) (by decide)),
      beq_false_of_ne (by
        simpa [BitVec.add_zero] using hNeOO 5 0 (by decide) (by decide) (by decide)),
      beq_false_of_ne (by simpa [BitVec.add_zero] using hNeOD 5 0 (by decide) (by decide)),
      beq_false_of_ne (hNeOD 5 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrC 5 (by decide)
  obtain ⟨cS5, he5, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, h5x5, h5x8, h5x10, h5x12, h5x15⟩ :=
    c2SubStep_exec true cT2 imS4 (out0 + 20#32) (dst0 + 20#32) s5 g5 b5 hld4 hnt4 hnp4 rfl
      (by simp [cT2]) (by simp [cT2]) h4x8
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega)
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega) hr5
  rw [hst5] at he5 hld5 h5x8
  let imS5 := (imS4.writeWord ((dst0 + 20#32).extractLsb' 2 10) g5).writeWord ((out0 +
    20#32).extractLsb' 2 10) f5
  have hr6 : imS5.readWord ((out0 + 24#32).extractLsb' 2 10) = s6 := by
    simp only [imS5, imS4, imS3, imS2, imS1, imS0, imI, readWord_writeWord_ite,
      beq_false_of_ne (hNeOO 6 5 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 5 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 6 4 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 4 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 6 3 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 3 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 6 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 2 (by decide) (by decide)),
      beq_false_of_ne (hNeOO 6 1 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 1 (by decide) (by decide)),
      beq_false_of_ne (by
        simpa [BitVec.add_zero] using hNeOO 6 0 (by decide) (by decide) (by decide)),
      beq_false_of_ne (by simpa [BitVec.add_zero] using hNeOD 6 0 (by decide) (by decide)),
      beq_false_of_ne (hNeOD 6 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
    exact hrC 6 (by decide)
  obtain ⟨cS6, he6, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, h6x5, h6x8, h6x10, h6x12, h6x15⟩ :=
    c2SubStep_exec false cS5 imS5 (out0 + 24#32) (dst0 + 24#32) s6 g6 b6 hld5 hnt5 hnp5 hpc5
      (by rw [h5x10]; exact hP _ _ _ _ (by decide)) (by rw [h5x12]; exact hP _ _ _ _ (by decide))
        h5x8
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega)
      (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
        (by simp [BitVec.toNat_add]; omega) hr6
  rw [hst6] at he6 hld6 h6x8
  let imS6 := (imS5.writeWord ((dst0 + 24#32).extractLsb' 2 10) g6).writeWord ((out0 +
    24#32).extractLsb' 2 10) f6
  have heT3 := hTailStep cS6 imS6 1 (.inr (.inr (.inr rfl))) hld6 hnt6 hnp6 hpc6 (h6x15.trans h5x15)
  let cT3 : BioCoreState := { cS6 with pc := 0xb5c#32, regs := { cS6.regs with
    X10 := out0 + 28#32, X12 := dst0 + 28#32, X15 := 0#32 } }
  have heT3' : CoreIoExec 2 (purePcs ([0xb54, 0xb56, 0xb58, 0xb5a].map (BitVec.ofNat 32)))
      (fun c im => c = cS6 ∧ im = imS6) (fun c im => c = cT3 ∧ im = imS6) := by
    simpa [cT3, cT2, h6x10, h5x10, h6x12, h5x12, BitVec.add_assoc] using heT3
  -- End (0xb5c..0xb66)
  have h5eq : cT3.regs.X5 = hi7 := by
    change cS6.regs.X5 = hi7
    rw [h6x5, h5x5, h4x5, h3x5, h2x5, h1x5, h0x5]
  have h1eq : cT3.regs.X1 = c0.regs.X1 := by
    change cS6.regs.X1 = c0.regs.X1
    rw [h6x1, h5x1, h4x1, h3x1, h2x1, h1x1, h0x1]
  have h2eq : cT3.regs.X2 = c0.regs.X2 := by
    change cS6.regs.X2 = c0.regs.X2
    rw [h6x2, h5x2, h4x2, h3x2, h2x2, h1x2, h0x2]
  have h28m : out0 + 28#32 + (-28 : Int64).toBitVec.setWidth 32 = out0 := by
    rw [BitVec.add_assoc,
      show (28#32 : BitVec 32) + (-28 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
      BitVec.add_zero]
  have hE := coreIoExec_of_slBlock4 2 4 0xb5c c2SubEndOps cT3 imS6 [] c2SubCmd_dec.2.2.2.2.2.2.1
    hld6 hnt6 hnp6 rfl (pre_c2SubEnd cT3 imS6 (-28) (isCoreStackAddr_add_c2 (k :=
      7) hoLo (by omega) hoAl))
  let imF := imS6.writeWord ((out0 + 28#32).extractLsb' 2 10) (hi7 - b7)
  let cPre : BioCoreState := { cT3 with pc := 0xb66#32, regs := { cT3.regs with
    X10 := out0, X15 := hi7 - b7 } }
  have heqE : evalSLBlock4 c2SubEndOps cT3 imS6 [] =
      (cPre, imF, [], [(0xb5c#32, BioIoOp.pure), (0xb60#32, .pure),
        (0xb62#32, .fifoPush 0 (hi7 - b7)), (0xb64#32, .pure)]) :=
    eval_c2SubEnd cT3 imS6 rfl (-28) hi7 b7 (out0 + 28#32) out0 h5eq h6x8 rfl h28m
  rw [heqE] at hE
  dsimp only at hE
  have heE := hE.1
  have hldF := hE.2.1
  have hRet := coreIoExec_jalr4 2 0xb66 .x1 cPre imF c2SubCmd_dec.2.2.2.2.2.2.2.1 hldF hnt6 hnp6 rfl
  have hPfSub : pfSub8 [s0, s1, s2, s3, s4, s5, s6, s7] [g0, g1, g2, g3, g4, g5, g6, g7] =
      [f0, f1, f2, f3, f4, f5, f6, hi7 - b7] := by
    simp only [pfSub8, d7, u7, bor0, hi7, hst0, hst1, hst2, hst3, hst4, hst5, hst6]
  have hFull :=
    ((((((((((heI.trans hJ).trans he0).trans heT0').trans he1).trans he2).trans heT1').trans
    he3).trans he4).trans heT2').trans he5).trans ((he6.trans heT3').trans (heE.trans hRet))
  have hFull' : CoreIoExec 2 (c2SubPopX18PushX16Tr [s0, s1, s2, s3, s4, s5, s6, s7]
      [g0, g1, g2, g3, g4, g5, g6, g7]) (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { cPre with pc := cPre.regs.X1 &&& ~~~1#32 } ∧ im = imF) :=
    c2CoreIoExec_cast (by
      unfold c2SubPopX18PushX16Tr
      rw [hPfSub]
      simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Bool.false_eq_true, ↓reduceIte]) hFull
  obtain ⟨hrOut, hrDst, hFrame⟩ := c2Sub_mem_spec im0 out0 dst0
    f0 f1 f2 f3 f4 f5 f6 (hi7 - b7) g0 g1 g2 g3 g4 g5 g6 g7 hoHi hoAl hdHi hdAl hodDisj
  exact ⟨_, imF, hFull', hPfSub ▸ hrOut, hrDst, hFrame,
    hldF, hnt6, hnp6, by change cT3.regs.X1 &&& ~~~1#32 = _; rw [h1eq], h1eq, h2eq, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
