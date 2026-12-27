/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.RodataCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedFifoAddSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedMulWrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedSgDe
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 1 (`ed25519_4core_c1.S`) Subroutines & Timing-Balanced CT (`Ed25519_4Bio.Core1Ops`)

Zero-Kraken-TCB `CoreIoExec 1` theorems for all Core 1 helper functions, `c1_addsub_ct`, `c1_madd`,
`pt_dbl` body, and Phase 4 SafeGCD `e`-worker loop iteration:
1. `c1_pop_x17_exec`, `c1_push_x19_s1_exec`, `c1_push_x19_exec`, `c1_zero8_exec`, `c1_wait_ev_exec`.
2. `c1_addsub_ct_exec` + secret-independent `CommEvent` trace (`c1AddSubCtTr_comm`) and
   exact PicoRV32 RTL-cycle balance (`c1_addsub_ct_rtl_cycles_eq`).
3. `c1_madd_exec`, `c1_pt_dbl_exec`, `c1_sg_iter_exec` (reusing `SharedFifoAddSub`,
   `SharedMulWrap`, `SharedSgDe`, `StepEngine`, `RodataCert`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_eq_of_agreeOutside
   imemAgreeOutside imemAgreeOutside_writeWord getSReg setSReg)

@[expose] public section

/-! ## 1. Communication Trace Abstraction & Comb Command Encoding -/

/-- Value-erased external I/O event (FIFO channel + direction, event masks, clock, halt). -/
inductive CommEvent where
  | readClk
  | fifoPush (fid : FifoId)
  | fifoPop (fid : FifoId)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)
  | evWait (mask : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Erase secret limb payloads and pure internal steps from a `BioIoOp` trace. -/
def bioIoOpToComm? : BioIoOp → Option CommEvent
  | .pure => none
  | .readClk => some .readClk
  | .fifoPush fid _ => some (.fifoPush fid)
  | .fifoPushAny fid => some (.fifoPush fid)
  | .fifoPop fid _ => some (.fifoPop fid)
  | .evSet mask => some (.evSet mask)
  | .evClr mask => some (.evClr mask)
  | .evWait mask => some (.evWait mask)
  | .halt => some .halt

/-- Secret-erased communication event sequence of an IO-traced execution. -/
def commTrace (tr : List (BitVec 32 × BioIoOp)) : List CommEvent :=
  tr.filterMap fun p => bioIoOpToComm? p.2

theorem commTrace_append (tr1 tr2 : List (BitVec 32 × BioIoOp)) :
    commTrace (tr1 ++ tr2) = commTrace tr1 ++ commTrace tr2 := by
  simp [commTrace]

theorem commTrace_purePcs (pcs : List (BitVec 32)) : commTrace (purePcs pcs) = [] := by
  induction pcs with
  | nil => rfl
  | cons p ps ih => simp [purePcs, commTrace, bioIoOpToComm?]

/-- Canonical 32-bit comb command word broadcast by Core 2 (`(neg<<31)|(h<<10)|(idx<<5)`). -/
def combCmdWord (h : Fin 2) (idx : Fin 32) (neg : Bool) : BitVec 32 :=
  (if neg then 0x80000000#32 else 0#32) |||
    (BitVec.ofNat 32 h.val <<< 10) |||
    (BitVec.ofNat 32 idx.val <<< 5)

theorem combCmdWord_slt_zero (h : Fin 2) (idx : Fin 32) (neg : Bool) :
    (combCmdWord h idx neg).slt 0#32 = neg := by
  revert h idx neg
  decide +kernel

theorem combCmdWord_and_7ff (h : Fin 2) (idx : Fin 32) (neg : Bool) :
    (combCmdWord h idx neg &&& 0x7ff#32) =
      BitVec.ofNat 32 (32 * (32 * h.val + idx.val)) := by
  revert h idx neg
  decide +kernel

theorem combCmdWord_and_400_eq_zero (h : Fin 2) (idx : Fin 32) (neg : Bool) :
    ((combCmdWord h idx neg &&& 0x400#32) == 0#32) = (h.val == 0) := by
  revert h idx neg
  decide +kernel

/-! ## 2. Exact IO Traces of Core 1 Subroutines -/

/-- Exact IO trace of `c1_pop_x17` (`0x0006 -> ret`): pops 8 words from FIFO 1 (`x17`). -/
def c1PopX17Tr (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0006#32, .pure)] ++
  (xs.map fun w =>
    [(0x0008#32, .fifoPop 1 w), (0x000a#32, .pure), (0x000c#32, .pure),
     (0x000e#32, .pure), (0x0010#32, .pure)]).flatten ++
  [(0x0012#32, .pure)]

/-- Exact IO trace of `c1_push_x19_s1` (`0x0618 -> ret`): pushes 7 words `w0..w6` to FIFO 3. -/
def c1PushX19S1Tr (w0 w1 w2 w3 w4 w5 w6 : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  let tail (w : BitVec 32) : List (BitVec 32 × BioIoOp) :=
    [(0x0618#32, .pure), (0x061a#32, .fifoPush 3 w), (0x061c#32, .pure),
     (0x061e#32, .pure), (0x0620#32, .pure)]
  let pair (a b : BitVec 32) : List (BitVec 32 × BioIoOp) :=
    [(0x0614#32, .pure), (0x0616#32, .fifoPush 3 a)] ++ tail b
  tail w0 ++ pair w1 w2 ++ pair w3 w4 ++ pair w5 w6 ++ [(0x0622#32, .pure)]

/-- Exact IO trace of `c1_push_x19` (`0x0612 -> ret`): pushes 8 words to FIFO 3 (`x19`). -/
def c1PushX19Tr (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match xs with
  | [w0, w1, w2, w3, w4, w5, w6, w7] =>
    let pair (a b : BitVec 32) : List (BitVec 32 × BioIoOp) :=
      [(0x0614#32, .pure), (0x0616#32, .fifoPush 3 a),
       (0x0618#32, .pure), (0x061a#32, .fifoPush 3 b),
       (0x061c#32, .pure), (0x061e#32, .pure), (0x0620#32, .pure)]
    [(0x0612#32, .pure)] ++ pair w0 w1 ++ pair w2 w3 ++ pair w4 w5 ++ pair w6 w7 ++
      [(0x0622#32, .pure)]
  | _ => []

/-- Exact IO trace of `c1_zero8` (`0x0624 -> ret`): zeroes 8 stack words. -/
def c1Zero8Tr : List (BitVec 32 × BioIoOp) :=
  purePcs ([0x0624#32] ++
    (List.replicate 8 [0x0626#32, 0x062a#32, 0x062c#32, 0x062e#32]).flatten ++ [0x0630#32])

/-- Exact IO trace of `c1_wait_ev` (`0x0632 -> ret`): sets mask, waits, clears mask. -/
def c1WaitEvTr (mask : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(0x0632#32, .pure), (0x0634#32, .evWait mask),
   (0x0636#32, .evClr (mask.extractLsb' 0 24)), (0x0638#32, .pure)]

/-- Exact IO trace of `c1_addsub_ct` (`0x063c -> ret`):
- `neg = false`: `bltz` untaken + `c.nop` + `j fe_add_fifo` + `fe_add_fifo` (`pfAdd8 loc rem`),
- `neg = true`: `bltz` taken + `j fe_sub_ba_fifo` + `fe_sub_ba_fifo` (`pfSub8 rem loc`). -/
def c1AddSubCtTr (neg : Bool) (loc rem : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  if neg then
    [(0x063c#32, .pure), (0x0644#32, .pure)] ++ feSubBaFifoTr 0 1 loc rem
  else
    [(0x063c#32, .pure), (0x0640#32, .pure), (0x0642#32, .pure)] ++ feAddFifoTr 0 1 loc rem

/-- Exact IO trace of the optional `is_hi` push of `H` (`0x0674..0x068e`) in `c1_madd`. -/
def c1MaddPushHTr (hWords : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match hWords with
  | [h0, h1, h2, h3, h4, h5, h6, h7] =>
    let blk (a b c d : BitVec 32) : List (BitVec 32 × BioIoOp) :=
      [(0x0676#32, .pure), (0x0678#32, .fifoPush 1 a),
       (0x067a#32, .pure), (0x067c#32, .fifoPush 1 b),
       (0x067e#32, .pure), (0x0680#32, .fifoPush 1 c),
       (0x0682#32, .pure), (0x0684#32, .fifoPush 1 d),
       (0x0686#32, .pure), (0x0688#32, .pure), (0x068a#32, .pure)]
    [(0x0674#32, .pure)] ++ blk h0 h1 h2 h3 ++ blk h4 h5 h6 h7 ++
      [(0x068c#32, .pure), (0x068e#32, .evSet 2#24)]
  | _ => []

/-- Exact pure functional transition of `c1_madd` on Core 1's `Y` coordinate. -/
def c1MaddEval (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (y x m0 gEff : List (BitVec 32)) :
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) :=
  let u1 := if neg then pfSub8 x y else pfAdd8 y x
  let m1 := reduce512_8 (win4Mul16 u1 (coreTblWords 1 h idx))
  let hOut := if neg then pfSub8 m0 m1 else pfAdd8 m1 m0
  let yNew := reduce512_8 (win4Mul16 gEff hOut)
  (u1, m1, hOut, yNew)

/-- Exact IO trace of `c1_madd` (`0x0646 -> ret`). -/
def c1MaddTr (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (y x m0 gEff : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let (u1, m1, hOut, _) := c1MaddEval h idx neg y x m0 gEff
  let cmd := combCmdWord h idx neg
  let _ := u1
  purePcs [0x0646#32, 0x0648#32, 0x064c#32] ++ c1WaitEvTr 128#32 ++
  [(0x064e#32, .fifoPop 1 cmd), (0x0650#32, .pure), (0x0652#32, .pure),
   (0x0654#32, .pure), (0x0656#32, .pure)] ++
  c1AddSubCtTr neg y x ++
  purePcs [0x0658#32, 0x065a#32, 0x065e#32, 0x0662#32, 0x0664#32] ++
  feMulTr 1 ++
  purePcs [0x0666#32, 0x0668#32, 0x066a#32] ++
  c1AddSubCtTr neg m1 m0 ++
  purePcs [0x066c#32, 0x066e#32, 0x0672#32] ++
  (if h.val = 1 then c1MaddPushHTr hOut else []) ++
  purePcs [0x0690#32, 0x0694#32] ++ c1WaitEvTr 256#32 ++
  purePcs [0x0696#32, 0x0698#32, 0x069a#32, 0x069c#32] ++
  feMulAFifoTr 1 gEff

/-- Exact pure functional transition of `pt_dbl` on Core 1's `Y` coordinate. -/
def c1PtDblEval (y a gNeg : List (BitVec 32)) :
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) :=
  let b := reduce512_8 (win4Mul16 y y)
  let h' := pfAdd8 b a
  let yNew := reduce512_8 (win4Mul16 gNeg h')
  (b, h', yNew)

/-- Exact IO trace of `pt_dbl` (`0x06cc -> 0x0704`). -/
def c1PtDblTr (y a gNeg : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let (b, h', _) := c1PtDblEval y a gNeg
  match y, h' with
  | [y0, y1, y2, y3, y4, y5, y6, y7], [h0, h1, h2, h3, h4, h5, h6, h7] =>
    [(0x06cc#32, .pure), (0x06ce#32, .fifoPush 3 y7), (0x06d0#32, .pure),
     (0x06d4#32, .pure), (0x06d6#32, .pure)] ++
    c1PushX19S1Tr y0 y1 y2 y3 y4 y5 y6 ++
    [(0x06d8#32, .pure), (0x06da#32, .evSet 2#24),
     (0x06dc#32, .pure), (0x06de#32, .pure), (0x06e0#32, .pure)] ++
    feSqrTr 1 ++
    purePcs [0x06e2#32, 0x06e4#32, 0x06e6#32] ++
    feAddFifoTr 0 1 b a ++
    purePcs [0x06e8#32, 0x06ea#32] ++
    c1PopX17Tr gNeg ++
    [(0x06ec#32, .pure), (0x06ee#32, .evSet 4#24),
     (0x06f0#32, .pure), (0x06f2#32, .fifoPush 3 h7), (0x06f4#32, .pure),
     (0x06f8#32, .pure), (0x06fa#32, .pure)] ++
    c1PushX19S1Tr h0 h1 h2 h3 h4 h5 h6 ++
    purePcs [0x06fc#32, 0x06fe#32, 0x0700#32, 0x0702#32] ++
    feMulTr 1
  | _, _ => []

/-- Exact IO trace of one Phase 4 SafeGCD loop iteration (`0x072a..0x074e`). -/
def c1SgIterTr (u v : BitVec 32) (d e dNext : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  let e' := sgUpdateDeBv u v d e
  [(0x072a#32, .fifoPop 1 u), (0x072c#32, .fifoPop 1 v),
   (0x072e#32, .pure), (0x0730#32, .pure), (0x0732#32, .pure), (0x0734#32, .pure)] ++
  sgDeTr (sgDeBase 1) ++
  purePcs [0x0736#32, 0x0738#32] ++
  c1PopX17Tr dNext ++
  purePcs [0x073a#32, 0x073c#32] ++
  (e'.map fun w =>
    [(0x073e#32, .pure), (0x0740#32, .fifoPush 0 w),
     (0x0742#32, .pure), (0x0744#32, .pure), (0x0746#32, .pure)]).flatten ++
  purePcs [0x0748#32, 0x074a#32, 0x074c#32, 0x074e#32]

/-! ## 3. Communication-Trace & PicoRV32 RTL-Cycle CT for `c1_addsub_ct` -/

/-- Exact secret-erased communication trace of `c1_addsub_ct` (8 interleaved push-0 / pop-1). -/
def c1AddSubCtComm : List CommEvent :=
  (List.replicate 8 [CommEvent.fifoPush 0, CommEvent.fifoPop 1]).flatten

private theorem commTrace_subStep (pc : Nat) (a b : BitVec 32) :
    commTrace (subBaFifoStepTr pc 0 1 a b) = [.fifoPush 0, .fifoPop 1] := by
  simp [subBaFifoStepTr, commTrace, bioIoOpToComm?]

private theorem commTrace_addStepA (a b : BitVec 32) :
    commTrace (addFifoStepATr 0 1 a b) = [.fifoPush 0, .fifoPop 1] := by
  simp only [addFifoStepATr, commTrace_append, commTrace_purePcs, List.append_nil]
  rfl

private theorem commTrace_addStepB (a b : BitVec 32) :
    commTrace (addFifoStepBTr 0 1 a b) = [.fifoPush 0, .fifoPop 1] := by
  simp only [addFifoStepBTr, commTrace_append, commTrace_purePcs, List.append_nil]
  rfl

theorem feSubBaFifoTr_comm (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    commTrace (feSubBaFifoTr 0 1 loc rem) = c1AddSubCtComm := by
  rcases loc with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hl
  rcases rem with _ | ⟨b0,
    _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hr
  simp only [feSubBaFifoTr, commTrace_append, commTrace_purePcs, commTrace_subStep,
    List.append_nil]
  rfl

theorem feAddFifoTr_comm (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    commTrace (feAddFifoTr 0 1 loc rem) = c1AddSubCtComm := by
  rcases loc with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hl
  rcases rem with _ | ⟨b0,
    _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hr
  simp only [feAddFifoTr, commTrace_append, commTrace_purePcs, commTrace_addStepA,
    commTrace_addStepB, List.append_nil]
  rfl

/-- **Secret-independent communication trace of `c1_addsub_ct`:**
Both `neg = false` (`fe_add_fifo`) and `neg = true` (`fe_sub_ba_fifo`) emit the EXACT same
8-pair FIFO push/pop `CommEvent` sequence, independent of `neg`, `loc`, and `rem`. -/
theorem c1AddSubCtTr_comm (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    commTrace (c1AddSubCtTr neg loc rem) = c1AddSubCtComm := by
  cases neg
  · simpa [c1AddSubCtTr, commTrace, bioIoOpToComm?] using feAddFifoTr_comm loc rem hl hr
  · simpa [c1AddSubCtTr, commTrace, bioIoOpToComm?] using feSubBaFifoTr_comm loc rem hl hr

end

/-! ## 4. Decode Certificates & Helper Lemmas -/

private noncomputable def c1PopInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0006, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1PopBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0008, .fifoPop .x14 1, 2), (0x000a, .sw .x14 .x10 0, 2),
   (0x000c, .imm .addi .x10 .x10 4, 2), (0x000e, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1PushInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0612, .imm .addi .x11 .x0 4, 2)]

private noncomputable def c1PushA0Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0614, .lw .x14 .x10 0, 2), (0x0616, .fifoPush 3 .x14, 2)]

private noncomputable def c1PushS1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0618, .lw .x14 .x10 4, 2), (0x061a, .fifoPush 3 .x14, 2),
   (0x061c, .imm .addi .x10 .x10 8, 2), (0x061e, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1ZeroInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0624, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1ZeroBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0626, .sw .x0 .x10 0, 4), (0x062a, .imm .addi .x10 .x10 4, 2),
   (0x062c, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1WaitPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0632, .bin .add .x27 .x0 .x10, 2)]

private noncomputable def c1WaitPostOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0636, .evClr .x10, 2)]

private noncomputable def c1NopOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0640, .nop, 2)]

private noncomputable def c1MaddBlk1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0646, .sw .x1 .x2 72, 2), (0x0648, .imm .addi .x10 .x0 128, 4)]

private noncomputable def c1MaddBlk2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x064e, .fifoPop .x14 1, 2), (0x0650, .sw .x14 .x2 68, 2),
   (0x0652, .imm .addi .x10 .x2 32, 2), (0x0654, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c1MaddBlk3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0658, .lw .x14 .x2 68, 2), (0x065a, .imm .andi .x13 .x14 2047, 4),
   (0x065e, .imm .addi .x12 .x13 1892, 4), (0x0662, .bin .add .x11 .x0 .x10, 2)]

private noncomputable def c1MaddBlk4Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0666, .lw .x14 .x2 68, 2), (0x0668, .bin .add .x11 .x0 .x10, 2)]

private noncomputable def c1MaddBlk5Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x066c, .lw .x14 .x2 68, 2), (0x066e, .imm .andi .x14 .x14 1024, 4)]

private noncomputable def c1MaddPushInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0674, .imm .addi .x11 .x0 2, 2)]

private noncomputable def c1MaddPushBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0676, .lw .x14 .x10 0, 2), (0x0678, .fifoPush 1 .x14, 2),
   (0x067a, .lw .x14 .x10 4, 2), (0x067c, .fifoPush 1 .x14, 2),
   (0x067e, .lw .x14 .x10 8, 2), (0x0680, .fifoPush 1 .x14, 2),
   (0x0682, .lw .x14 .x10 12, 2), (0x0684, .fifoPush 1 .x14, 2),
   (0x0686, .imm .addi .x10 .x10 16, 2), (0x0688, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1MaddPushEvOps : List (Nat × MiniOp4 × Nat) :=
  [(0x068c, .imm .addi .x10 .x0 2, 2), (0x068e, .evSet .x10, 2)]

private noncomputable def c1MaddBlk6Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0690, .imm .addi .x10 .x0 256, 4)]

private noncomputable def c1MaddBlk7Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0696, .bin .add .x10 .x0 .x2, 2), (0x0698, .imm .addi .x12 .x2 32, 2),
   (0x069a, .lw .x1 .x2 72, 2)]

private noncomputable def c1DblBlk1aOps : List (Nat × MiniOp4 × Nat) :=
  [(0x06cc, .lw .x14 .x2 28, 2), (0x06ce, .fifoPush 3 .x14, 2),
   (0x06d0, .imm .addi .x10 .x2 (-4), 4)]

private noncomputable def c1DblBlk1bOps : List (Nat × MiniOp4 × Nat) :=
  [(0x06d4, .imm .addi .x11 .x0 4, 2)]

private noncomputable def c1DblBlk2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x06d8, .imm .addi .x10 .x0 2, 2), (0x06da, .evSet .x10, 2),
   (0x06dc, .imm .addi .x10 .x2 32, 2), (0x06de, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c1DblBlk3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x06e2, .bin .add .x10 .x0 .x2, 2), (0x06e4, .imm .addi .x11 .x2 32, 2)]

private noncomputable def c1DblBlk4Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x06e8, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c1DblEv2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x06ec, .imm .addi .x10 .x0 4, 2), (0x06ee, .evSet .x10, 2)]

private noncomputable def c1DblBlk5aOps : List (Nat × MiniOp4 × Nat) :=
  [(0x06f0, .lw .x14 .x2 28, 2), (0x06f2, .fifoPush 3 .x14, 2),
   (0x06f4, .imm .addi .x10 .x2 (-4), 4)]

private noncomputable def c1DblBlk5bOps : List (Nat × MiniOp4 × Nat) :=
  [(0x06f8, .imm .addi .x11 .x0 4, 2)]

private noncomputable def c1DblBlk6Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x06fc, .bin .add .x10 .x0 .x2, 2), (0x06fe, .imm .addi .x11 .x2 32, 2),
   (0x0700, .bin .add .x12 .x0 .x2, 2)]

private noncomputable def c1SgBlk1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x072a, .fifoPop .x8 1, 2), (0x072c, .fifoPop .x9 1, 2),
   (0x072e, .bin .add .x10 .x0 .x2, 2), (0x0730, .imm .addi .x11 .x2 64, 2),
   (0x0732, .bin .add .x12 .x0 .x2, 2)]

private noncomputable def c1SgBlk2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0736, .imm .addi .x10 .x2 64, 2)]

private noncomputable def c1SgBlk3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x073a, .bin .add .x10 .x0 .x2, 2), (0x073c, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1SgPushBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x073e, .lw .x14 .x10 0, 2), (0x0740, .fifoPush 0 .x14, 2),
   (0x0742, .imm .addi .x10 .x10 4, 2), (0x0744, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1SgDec1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0748, .lw .x10 .x2 96, 2), (0x074a, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def c1SgDec2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x074c, .sw .x10 .x2 96, 2)]

private theorem c1Helpers_dec :
    decodeSLBlock4 1 0x0006 1 = some c1PopInitOps ∧
    decodeSLBlock4 1 0x0008 4 = some c1PopBodyOps ∧
    checkBranch4At 1 0x0010 1 .x11 .x0 (-8) 2 = true ∧
    checkJalr4At 1 0x0012 .x1 = true ∧
    decodeSLBlock4 1 0x0612 1 = some c1PushInitOps ∧
    decodeSLBlock4 1 0x0614 2 = some c1PushA0Ops ∧
    decodeSLBlock4 1 0x0618 4 = some c1PushS1Ops ∧
    checkBranch4At 1 0x0620 1 .x11 .x0 (-12) 2 = true ∧
    checkJalr4At 1 0x0622 .x1 = true ∧
    decodeSLBlock4 1 0x0624 1 = some c1ZeroInitOps ∧
    decodeSLBlock4 1 0x0626 3 = some c1ZeroBodyOps ∧
    checkBranch4At 1 0x062e 1 .x11 .x0 (-8) 2 = true ∧
    checkJalr4At 1 0x0630 .x1 = true ∧
    decodeSLBlock4 1 0x0632 1 = some c1WaitPreOps ∧
    checkEvWait4At 1 0x0634 .x11 2 = true ∧
    decodeSLBlock4 1 0x0636 1 = some c1WaitPostOps ∧
    checkJalr4At 1 0x0638 .x1 = true ∧
    checkBranch4At 1 0x063c 2 .x14 .x0 8 4 = true ∧
    decodeSLBlock4 1 0x0640 1 = some c1NopOps ∧
    checkJal4At 1 0x0642 .x0 (-1466) 2 = true ∧
    checkJal4At 1 0x0644 .x0 (-1584) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1Madd_dec :
    decodeSLBlock4 1 0x0646 2 = some c1MaddBlk1Ops ∧
    checkJal4At 1 0x064c .x1 (-26) 2 = true ∧
    decodeSLBlock4 1 0x064e 4 = some c1MaddBlk2Ops ∧
    checkJal4At 1 0x0656 .x1 (-26) 2 = true ∧
    decodeSLBlock4 1 0x0658 4 = some c1MaddBlk3Ops ∧
    checkJal4At 1 0x0664 .x1 (-1384) 2 = true ∧
    decodeSLBlock4 1 0x0666 2 = some c1MaddBlk4Ops ∧
    checkJal4At 1 0x066a .x1 (-46) 2 = true ∧
    decodeSLBlock4 1 0x066c 2 = some c1MaddBlk5Ops ∧
    checkBranch4At 1 0x0672 0 .x14 .x0 30 2 = true ∧
    decodeSLBlock4 1 0x0674 1 = some c1MaddPushInitOps ∧
    decodeSLBlock4 1 0x0676 10 = some c1MaddPushBodyOps ∧
    checkBranch4At 1 0x068a 1 .x11 .x0 (-20) 2 = true ∧
    decodeSLBlock4 1 0x068c 2 = some c1MaddPushEvOps ∧
    decodeSLBlock4 1 0x0690 1 = some c1MaddBlk6Ops ∧
    checkJal4At 1 0x0694 .x1 (-98) 2 = true ∧
    decodeSLBlock4 1 0x0696 3 = some c1MaddBlk7Ops ∧
    checkJal4At 1 0x069c .x0 (-1456) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1DblSg_dec :
    decodeSLBlock4 1 0x06cc 3 = some c1DblBlk1aOps ∧
    checkJal4At 1 0x06d6 .x1 (-190) 2 = true ∧
    decodeSLBlock4 1 0x06d8 4 = some c1DblBlk2Ops ∧
    checkJal4At 1 0x06e0 .x1 (-1510) 2 = true ∧
    decodeSLBlock4 1 0x06e2 2 = some c1DblBlk3Ops ∧
    checkJal4At 1 0x06e6 .x1 (-1630) 2 = true ∧
    decodeSLBlock4 1 0x06e8 1 = some c1DblBlk4Ops ∧
    checkJal4At 1 0x06ea .x1 (-1764) 2 = true ∧
    decodeSLBlock4 1 0x06f0 3 = some c1DblBlk5aOps ∧
    checkJal4At 1 0x06fa .x1 (-226) 2 = true ∧
    decodeSLBlock4 1 0x06fc 3 = some c1DblBlk6Ops ∧
    checkJal4At 1 0x0702 .x1 (-1542) 2 = true ∧
    decodeSLBlock4 1 0x072a 5 = some c1SgBlk1Ops ∧
    checkJal4At 1 0x0734 .x1 (-428) 2 = true ∧
    decodeSLBlock4 1 0x0736 1 = some c1SgBlk2Ops ∧
    checkJal4At 1 0x0738 .x1 (-1842) 2 = true ∧
    decodeSLBlock4 1 0x073a 2 = some c1SgBlk3Ops ∧
    decodeSLBlock4 1 0x073e 4 = some c1SgPushBodyOps ∧
    checkBranch4At 1 0x0746 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 1 0x0748 2 = some c1SgDec1Ops ∧
    checkBranch4At 1 0x074e 1 .x10 .x0 (-36) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1DblSgB_dec :
    decodeSLBlock4 1 0x06d4 1 = some c1DblBlk1bOps ∧
    decodeSLBlock4 1 0x06f8 1 = some c1DblBlk5bOps ∧
    decodeSLBlock4 1 0x074c 1 = some c1SgDec2Ops ∧
    decodeSLBlock4 1 0x06ec 2 = some c1DblEv2Ops :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem imemAgreeOutside_trans' {im0 im1 im2 : Imem} {lo hi : Nat}
    (h1 : imemAgreeOutside im0 im1 lo hi) (h2 : imemAgreeOutside im1 im2 lo hi) :
    imemAgreeOutside im0 im2 lo hi :=
  fun idx h => (h2 idx h).trans (h1 idx h)

private theorem writeWord_agreeOutside_single (im : Imem) (p : BitVec 32) (v : BitVec 32)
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

private theorem isCoreStackAddr_1 (a : BitVec 32)
    (h1 : 0x0f70 ≤ a.toNat) (h2 : a.toNat < 0x1000) (h3 : a.toNat % 4 = 0) :
    isCoreStackAddr 1 a := ⟨h1, h2, h3⟩

private theorem isLocalWordAddr_mk (a : BitVec 32)
    (h1 : a.toNat < 0x1000) (h2 : a.toNat % 4 = 0) :
    isLocalWordAddr a := ⟨h1, h2⟩

/-- Lift a per-state `CoreIoExec` proof into an arbitrary precondition `P`. -/
public theorem coreIoExec_of_forall {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {P Q : BioCoreState → Imem → Prop}
    (h : ∀ c0 im0, P c0 im0 → CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0) Q) :
    CoreIoExec cid tr P Q := by
  refine CoreIoExec.conseq
    (P := fun c im => ∃ p : Σ' (c0 : BioCoreState) (im0 : Imem), P c0 im0, c = p.1 ∧ im = p.2.1)
    (fun c im hp => ⟨⟨c, im, hp⟩, rfl, rfl⟩) ?_ (fun _ _ hq => hq)
  exact coreIoExec_exists_left fun ⟨c0, im0, hp⟩ => h c0 im0 hp

private theorem coreIoExec_exists_and {α : Type} {cid : CoreId}
    {tr : List (BitVec 32 × BioIoOp)} {P : α → BioCoreState → Prop} {im0 : Imem}
    {Q : BioCoreState → Imem → Prop}
    (h : ∀ a, CoreIoExec cid tr (fun c im => P a c ∧ im = im0) Q) :
    CoreIoExec cid tr (fun c im => (∃ a, P a c) ∧ im = im0) Q :=
  CoreIoExec.conseq (fun _ _ ⟨⟨a, hp⟩, him⟩ => ⟨a, hp, him⟩)
    (coreIoExec_exists_left h) (fun _ _ hq => hq)

private theorem c1PopLoop_exec :
    ∀ (xs : List (BitVec 32)) (c0 : BioCoreState) (im0 : Imem) (ptr : BitVec 32),
      xs ≠ [] →
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = 0x0008#32 → c0.regs.X10 = ptr → c0.regs.X11 = BitVec.ofNat 32 xs.length →
      coreStackBase 1 ≤ ptr.toNat → ptr.toNat + 4 * xs.length ≤ 0x1000 → ptr.toNat % 4 = 0 →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1
          ((xs.map fun w =>
            [(0x0008#32, .fifoPop 1 w), (0x000a#32, .pure), (0x000c#32, .pure),
             (0x000e#32, .pure), (0x0010#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        readWords im1 ptr xs.length = xs ∧
        imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + xs.length) ∧
        coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0012#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
        c1.regs.X10 = ptr + BitVec.ofNat 32 (4 * xs.length) ∧
        c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask
  | [], _, _, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | w :: rest, c0, im0, ptr, _, hld, hnt, hnp, hpc, hx10, hx11, hlo, hhi, hal => by
    simp only [List.length_cons] at hhi
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hStk : isCoreStackAddr 1 (ptr + 0#32) := by
      rw [BitVec.add_zero]
      exact ⟨hlo, by omega, hal⟩
    have hB := coreIoExec_of_slBlock4 1 4 0x0008 c1PopBodyOps c0 im0 [w]
      c1Helpers_dec.2.1 hld hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c1PopBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [hx10, h0_64]
        exact ⟨List.cons_ne_nil _ _, hStk, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1PopBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    have hx11' : c0.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 rest.length := by
      rw [hx11, List.length_cons]
      exact bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega)
    simp only [hpc, hx10, h0_64, h4_64, hm1_64, BitVec.add_zero, hx11'] at hexB
    let cA : BioCoreState :=
      { c0 with
        pc := 0x0010#32
        regs := { c0.regs with X10 := ptr + 4#32, X11 := BitVec.ofNat 32 rest.length, X14 := w } }
    let imA : Imem := im0.writeWord (ptr.extractLsb' 2 10) w
    have hldA : coreImemLoaded 1 imA := by
      simpa [imA, hx10, h0_64, BitVec.add_zero] using hldB
    have hBr := coreIoExec_branch4_tgt 1 0x0010 1 .x11 .x0 (-8) 2 0x0008#32 0x0012#32
      cA imA c1Helpers_dec.2.2.1 (by decide) (by decide) hldA hnt hnp rfl
    have hag0A : imemAgreeOutside im0 imA (ptr.toNat / 4) (ptr.toNat / 4 + 1) :=
      writeWord_agreeOutside_single im0 ptr w (by omega) hal (Nat.le_refl _) (by omega)
    cases rest with
    | nil =>
      have hcond : (getSReg cA .x11 != getSReg cA .x0) = false := rfl
      dsimp only at hBr
      rw [hcond] at hBr
      simp only [Bool.false_eq_true, ↓reduceIte] at hBr
      have hcomp := hexB.trans hBr
      refine ⟨{ cA with pc := 0x0012#32 }, imA, ?_, ?_, hag0A,
        hldA, hnt, hnp, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.cons_append, List.nil_append] using hcomp
      · simp [readWords, imA, readWord_writeWord_ite]
    | cons w2 rest2 =>
      simp only [List.length_cons] at hhi
      have hlt32 : rest2.length + 1 < 2 ^ 32 := by omega
      have hne0 : (getSReg cA .x11 != getSReg cA .x0) = true := by
        dsimp only [cA, getSReg, BioRegs.get]
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt hlt32] at ht
        omega
      dsimp only at hBr
      rw [hne0] at hBr
      simp only [↓reduceIte] at hBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := bv32_add_k_toNat ptr 4 (by omega)
      have ⟨cF, imF, hexR, hreadR, hagR, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfgm, hfem⟩ :=
        c1PopLoop_exec (w2 :: rest2) { cA with pc := 0x0008#32 } imA (ptr + 4#32)
          (List.cons_ne_nil _ _) hldA hnt hnp rfl rfl rfl (by omega) (by simp; omega) (by omega)
      have hcomp := (hexB.trans hBr).trans hexR
      have htr : ((([(0x0008#32, BioIoOp.fifoPop 1 w), (0x000a#32, .pure), (0x000c#32, .pure),
          (0x000e#32, .pure)] ++ [(0x0010#32, .pure)]) ++
          ((w2 :: rest2).map fun x =>
            [(0x0008#32, .fifoPop 1 x), (0x000a#32, .pure), (0x000c#32, .pure),
             (0x000e#32, .pure), (0x0010#32, .pure)]).flatten)) =
          ((w :: w2 :: rest2).map fun x =>
            [(0x0008#32, .fifoPop 1 x), (0x000a#32, .pure), (0x000c#32, .pure),
             (0x000e#32, .pure), (0x0010#32, .pure)]).flatten := by
        simp
      rw [htr] at hcomp
      have hagAll : imemAgreeOutside im0 imF (ptr.toNat / 4) (ptr.toNat / 4 +
        (w :: w2 :: rest2).length) :=
        imemAgreeOutside_trans'
          (imemAgreeOutside_mono hag0A (Nat.le_refl _) (by simp))
          (imemAgreeOutside_mono hagR (by rw [hp4]; omega) (by rw [hp4]; simp; omega))
      have hw0 : imF.readWord (ptr.extractLsb' 2 10) = w := by
        have hidx : (ptr.extractLsb' 2 10).toNat < (ptr + 4#32).toNat / 4 := by
          have := bv32_idx_add_k ptr 0 (by omega) hal
          rw [BitVec.add_zero] at this
          omega
        rw [hagR _ (.inl hidx)]
        simp [imA, readWord_writeWord_ite]
      have hptrEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (w2 :: rest2).length) =
          ptr + BitVec.ofNat 32 (4 * (w :: w2 :: rest2).length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]
        omega
      refine ⟨cF, imF, hcomp, ?_, hagAll, hldF, hntF, hnpF, hpcF, hfx1, hfx2,
        by rw [hfx10, hptrEnd], hfgm, hfem⟩
      show imF.readWord (ptr.extractLsb' 2 10) :: readWords imF (ptr + 4#32) (w2 :: rest2).length =
        w :: w2 :: rest2
      rw [hw0, hreadR]

private theorem c1PushPairLoop_exec :
    ∀ (ps : List (BitVec 32 × BitVec 32)) (c0 : BioCoreState) (im0 : Imem) (ptr : BitVec 32),
      ps ≠ [] →
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = 0x0614#32 → c0.regs.X10 = ptr → c0.regs.X11 = BitVec.ofNat 32 ps.length →
      ptr.toNat + 8 * ps.length ≤ 0x1000 → ptr.toNat % 4 = 0 →
      readWords im0 ptr (2 * ps.length) = (ps.map fun p => [p.1, p.2]).flatten →
      ∃ c1 : BioCoreState,
        CoreIoExec 1
          ((ps.map fun p =>
            [(0x0614#32, .pure), (0x0616#32, .fifoPush 3 p.1),
             (0x0618#32, .pure), (0x061a#32, .fifoPush 3 p.2),
             (0x061c#32, .pure), (0x061e#32, .pure), (0x0620#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0622#32 ∧
        c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
        c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask
  | [], _, _, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | (a, b) :: rest, c0, im0, ptr, _, hld, hnt, hnp, hpc, hx10, hx11, hhi, hal, hread => by
    simp only [List.length_cons] at hhi
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hr0 : im0.readWord (ptr.extractLsb' 2 10) = a := by
      have h := readWord_of_readWords hread (by simp; omega) hal 0 (by simp)
      simpa [BitVec.add_zero] using h
    have hr1 : im0.readWord ((ptr + 4#32).extractLsb' 2 10) = b := by
      have h := readWord_of_readWords hread (by simp; omega) hal 1 (by simp; omega)
      simpa using h
    have hA := coreIoExec_of_slBlock4 1 2 0x0614 c1PushA0Ops c0 im0 []
      c1Helpers_dec.2.2.2.2.2.1 hld hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c1PushA0Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [hx10, h0_64, BitVec.add_zero]
        exact ⟨⟨by omega, hal⟩, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1PushA0Ops, execMini4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hA
    rcases hA with ⟨hexA, _, _, _, _⟩
    simp only [hpc, hx10, h0_64, BitVec.add_zero, hr0] at hexA
    let cA : BioCoreState := { c0 with pc := 0x0618#32, regs := { c0.regs with X14 := a } }
    have hS := coreIoExec_of_slBlock4 1 4 0x0618 c1PushS1Ops cA im0 []
      c1Helpers_dec.2.2.2.2.2.2.1 hld hnt hnp rfl (by
        dsimp only [SLBlock4Pre, c1PushS1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get, cA]
        rw [hx10, h4_64]
        exact ⟨isLocalWordAddr_add (by omega) hal (by decide), trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1PushS1Ops, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cA] at hS
    rcases hS with ⟨hexS, _, _, _, _⟩
    have hx11' : c0.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 rest.length := by
      rw [hx11, List.length_cons]
      exact bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega)
    simp only [hx10, h4_64, h8_64, hm1_64, hr1, hx11'] at hexS
    let cB : BioCoreState :=
      { c0 with
        pc := 0x0620#32
        regs := { c0.regs with X10 := ptr + 8#32, X11 := BitVec.ofNat 32 rest.length, X14 := b } }
    have hBr := coreIoExec_branch4_tgt 1 0x0620 1 .x11 .x0 (-12) 2 0x0614#32 0x0622#32
      cB im0 c1Helpers_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hld hnt hnp rfl
    cases rest with
    | nil =>
      have hcond : (getSReg cB .x11 != getSReg cB .x0) = false := rfl
      dsimp only at hBr
      rw [hcond] at hBr
      simp only [Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ cB with pc := 0x0622#32 }, ?_, hnt, hnp, rfl, rfl, rfl, rfl, rfl⟩
      simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.cons_append, List.nil_append] using (hexA.trans hexS).trans hBr
    | cons p2 rest2 =>
      simp only [List.length_cons] at hhi
      have hlt32 : rest2.length + 1 < 2 ^ 32 := by omega
      have hne0 : (getSReg cB .x11 != getSReg cB .x0) = true := by
        dsimp only [cB, getSReg, BioRegs.get]
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt hlt32] at ht
        omega
      dsimp only at hBr
      rw [hne0] at hBr
      simp only [↓reduceIte] at hBr
      have hp8 : (ptr + 8#32).toNat = ptr.toNat + 8 := bv32_add_k_toNat ptr 8 (by omega)
      have hreadR : readWords im0 (ptr + 8#32) (2 * (p2 :: rest2).length) =
          ((p2 :: rest2).map fun p => [p.1, p.2]).flatten := by
        have hstep : 2 * ((a, b) :: p2 :: rest2).length = 2 * (p2 :: rest2).length + 2 := by
          simp; omega
        rw [hstep] at hread
        simp only [readWords, List.map_cons, List.flatten_cons, List.cons_append,
          List.nil_append] at hread
        have h44 : ptr + 4#32 + 4#32 = ptr + 8#32 := by rw [BitVec.add_assoc]; rfl
        rw [h44] at hread
        exact (List.cons.inj (List.cons.inj hread).2).2
      have ⟨cF, hexR, hntF, hnpF, hpcF, hfx1, hfx2, hfgm, hfem⟩ :=
        c1PushPairLoop_exec (p2 :: rest2) { cB with pc := 0x0614#32 } im0 (ptr + 8#32)
          (List.cons_ne_nil _ _) hld hnt hnp rfl rfl rfl (by simp; omega) (by omega) hreadR
      have hcomp := ((hexA.trans hexS).trans hBr).trans hexR
      refine ⟨cF, ?_, hntF, hnpF, hpcF, hfx1, hfx2, hfgm, hfem⟩
      simpa [List.append_assoc] using hcomp

private theorem c1ZeroLoop_exec :
    ∀ (n : Nat) (c0 : BioCoreState) (im0 : Imem) (ptr : BitVec 32),
      1 ≤ n →
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = 0x0626#32 → c0.regs.X10 = ptr → c0.regs.X11 = BitVec.ofNat 32 n →
      coreStackBase 1 ≤ ptr.toNat → ptr.toNat + 4 * n ≤ 0x1000 → ptr.toNat % 4 = 0 →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1
          (purePcs (List.replicate n [0x0626#32, 0x062a#32, 0x062c#32, 0x062e#32]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        readWords im1 ptr n = List.replicate n 0#32 ∧
        imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + n) ∧
        coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0630#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
        c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask
  | 0, _, _, _, hn, _, _, _, _, _, _, _, _, _ => absurd hn (by decide)
  | k + 1, c0, im0, ptr, _, hld, hnt, hnp, hpc, hx10, hx11, hlo, hhi, hal => by
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hStk : isCoreStackAddr 1 (ptr + 0#32) := by
      rw [BitVec.add_zero]
      exact ⟨hlo, by omega, hal⟩
    have hB := coreIoExec_of_slBlock4 1 3 0x0626 c1ZeroBodyOps c0 im0 []
      c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.1 hld hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c1ZeroBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [hx10, h0_64]
        exact ⟨hStk, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1ZeroBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    have hx11' : c0.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 k := by
      rw [hx11]
      exact bv32_ofNat_sub1 (k + 1) (by omega) (by omega)
    simp only [hpc, hx10, h0_64, h4_64, hm1_64, BitVec.add_zero, hx11'] at hexB
    let cA : BioCoreState :=
      { c0 with pc := 0x062e#32, regs :=
        { c0.regs with X10 := ptr + 4#32, X11 := BitVec.ofNat 32 k } }
    let imA : Imem := im0.writeWord (ptr.extractLsb' 2 10) 0#32
    have hldA : coreImemLoaded 1 imA := by
      simpa [imA, hx10, h0_64, BitVec.add_zero] using hldB
    have hBr := coreIoExec_branch4_tgt 1 0x062e 1 .x11 .x0 (-8) 2 0x0626#32 0x0630#32
      cA imA c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldA hnt hnp rfl
    have hag0A : imemAgreeOutside im0 imA (ptr.toNat / 4) (ptr.toNat / 4 + 1) :=
      writeWord_agreeOutside_single im0 ptr 0#32 (by omega) hal (Nat.le_refl _) (by omega)
    cases k with
    | zero =>
      simp only [cA, getSReg, BioRegs.get, show (0#32 != 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ cA with pc := 0x0630#32 }, imA, by simpa [purePcs] using hexB.trans hBr,
        by simp [readWords, imA, readWord_writeWord_ite], hag0A, hldA, hnt, hnp, rfl, rfl, rfl,
        rfl, rfl⟩
    | succ k' =>
      have hlt32 : k' + 1 < 2 ^ 32 := by omega
      have hne0 : (BitVec.ofNat 32 (k' + 1) != 0#32) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at ht
        omega
      simp only [cA, getSReg, BioRegs.get, hne0, ↓reduceIte] at hBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := bv32_add_k_toNat ptr 4 (by omega)
      have ⟨cF, imF, hexR, hreadR, hagR, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfgm, hfem⟩ :=
        c1ZeroLoop_exec (k' + 1) { cA with pc := 0x0626#32 } imA (ptr + 4#32)
          (by omega) hldA hnt hnp rfl rfl rfl (by omega) (by omega) (by omega)
      have hagAll : imemAgreeOutside im0 imF (ptr.toNat / 4) (ptr.toNat / 4 + (k' + 2)) :=
        imemAgreeOutside_trans'
          (imemAgreeOutside_mono hag0A (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagR (by rw [hp4]; omega) (by rw [hp4]; omega))
      have hw0 : imF.readWord (ptr.extractLsb' 2 10) = 0#32 := by
        have hidx : (ptr.extractLsb' 2 10).toNat < (ptr + 4#32).toNat / 4 := by
          have := bv32_idx_add_k ptr 0 (by omega) hal
          rw [BitVec.add_zero] at this
          omega
        rw [hagR _ (.inl hidx)]
        simp [imA, readWord_writeWord_ite]
      refine ⟨cF, imF, ?_, ?_, hagAll, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfgm, hfem⟩
      · simpa [purePcs, List.replicate_succ, List.append_assoc] using (hexB.trans hBr).trans hexR
      · rw [readWords, List.replicate_succ, hw0, hreadR]

public section

/-! ## 5. Exported Core 1 Helper Theorems (`c1_pop_x17`, `c1_push_x19*`, `c1_zero8`, `c1_wait_ev`)
-/

/-- `c1_pop_x17` (`0x0006 -> ret`): pops 8 words from FIFO 1 (`x17`) to `a0[0..7]`. -/
theorem c1_pop_x17_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxs : xs.length = 8) (hload : coreImemLoaded 1 im0)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x0006#32)
    (hLo : coreStackBase 1 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (c1PopX17Tr xs)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = xs ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hI := coreIoExec_of_slBlock4 1 1 0x0006 c1PopInitOps c0 im0 []
    c1Helpers_dec.1 hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c1PopInitOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1PopInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, _, _, _, _⟩
  simp only [hpc, h8_64, BitVec.zero_add] at hexI
  let cI : BioCoreState := { c0 with pc := 0x0008#32, regs := { c0.regs with X11 := 8#32 } }
  have hne : xs ≠ [] := by intro h; rw [h] at hxs; cases hxs
  have ⟨cL, im1, hexL, hread, hag, hld1, hnt1, hnp1, hpcL, hlx1, hlx2, _, hlgm, hlem⟩ :=
    c1PopLoop_exec xs cI im0 c0.regs.X10 hne hload hnt hnp rfl rfl (by simp [cI, hxs])
      hLo (by omega) hAl
  have hRet := coreIoExec_jalr4 1 0x0012 .x1 cL im1 c1Helpers_dec.2.2.2.1 hld1 hnt1 hnp1 hpcL
  refine ⟨{ cL with pc := getSReg cL .x1 &&& ~~~1#32 }, im1,
    by simpa [c1PopX17Tr, List.append_assoc] using (hexI.trans hexL).trans hRet,
    by simpa [hxs] using hread, by simpa [hxs] using hag, hld1, hnt1, hnp1,
    by simp [getSReg, BioRegs.get, hlx1, cI], hlx1, hlx2, hlgm, hlem⟩

/-- `c1_push_x19_s1` (`0x0618 -> ret`): Duff's-2x entry pushing `w0..w6` (`4(a0)..28(a0)`) to FIFO
3. -/
theorem c1_push_x19_s1_exec (c0 : BioCoreState) (im0 : Imem) (base : BitVec 32)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0618#32)
    (ha0 : c0.regs.X10 = base + 0xfffffffc#32) (ha1 : c0.regs.X11 = 4#32)
    (hLo : 4 ≤ base.toNat) (hHi : base.toNat + 32 ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (hRead : readWords im0 base 8 = [w0, w1, w2, w3, w4, w5, w6, w7]) :
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (c1PushX19S1Tr w0 w1 w2 w3 w4 w5 w6)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have ha04 : c0.regs.X10 + 4#32 = base := by
    rw [ha0, BitVec.add_assoc, show (0xfffffffc#32 : BitVec 32) + 4#32 = 0#32 from by decide,
      BitVec.add_zero]
  have ha08 : c0.regs.X10 + 8#32 = base + 4#32 := by
    rw [ha0, BitVec.add_assoc, show (0xfffffffc#32 : BitVec 32) + 8#32 = 4#32 from by decide]
  have hr0 : im0.readWord (base.extractLsb' 2 10) = w0 := by
    have h := readWord_of_readWords hRead hHi hAl 0 (by decide)
    simpa [BitVec.add_zero] using h
  have hS := coreIoExec_of_slBlock4 1 4 0x0618 c1PushS1Ops c0 im0 []
    c1Helpers_dec.2.2.2.2.2.2.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c1PushS1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h4_64, ha04]
      exact ⟨⟨by omega, hAl⟩, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1PushS1Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hS
  rcases hS with ⟨hexS, _, _, _, _⟩
  simp only [hpc, h4_64, h8_64, hm1_64, ha04, ha08, ha1, hr0] at hexS
  let cA : BioCoreState :=
    { c0 with pc := 0x0620#32, regs := { c0.regs with X10 := base + 4#32, X11 := 3#32, X14 := w0 } }
  have hBr := coreIoExec_branch4_tgt 1 0x0620 1 .x11 .x0 (-12) 2 0x0614#32 0x0622#32
    cA im0 c1Helpers_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
  simp only [cA, getSReg, BioRegs.get, show (3#32 != 0#32) = true from rfl, ↓reduceIte] at hBr
  have hb4 : (base + 4#32).toNat = base.toNat + 4 := bv32_add_k_toNat base 4 (by omega)
  have hRead6 : readWords im0 (base + 4#32) 6 = [w1, w2, w3, w4, w5, w6] := by
    have hr := fun k (hk : k < 8) => readWord_of_readWords hRead hHi hAl k hk
    have hstep : ∀ k, base + 4#32 + BitVec.ofNat 32 (4 * k) =
      base + BitVec.ofNat 32 (4 * (k + 1)) :=
      fun k => by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [readWords]
    have h1 := hr 1 (by decide)
    have h2 := hr 2 (by decide)
    have h3 := hr 3 (by decide)
    have h4 := hr 4 (by decide)
    have h5 := hr 5 (by decide)
    have h6 := hr 6 (by decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h2 h3 h4 h5 h6
    have ha1' : base + 4#32 + 4#32 = base + 8#32 := by rw [BitVec.add_assoc]; rfl
    have ha2' : base + 8#32 + 4#32 = base + 12#32 := by rw [BitVec.add_assoc]; rfl
    have ha3' : base + 12#32 + 4#32 = base + 16#32 := by rw [BitVec.add_assoc]; rfl
    have ha4' : base + 16#32 + 4#32 = base + 20#32 := by rw [BitVec.add_assoc]; rfl
    have ha5' : base + 20#32 + 4#32 = base + 24#32 := by rw [BitVec.add_assoc]; rfl
    rw [h1, ha1', h2, ha2', h3, ha3', h4, ha4', h5, ha5', h6]
  have ⟨cL, hexL, hntL, hnpL, hpcL, hlx1, hlx2, hlgm, hlem⟩ :=
    c1PushPairLoop_exec [(w1, w2), (w3, w4), (w5, w6)] { cA with pc := 0x0614#32 } im0 (base + 4#32)
      (List.cons_ne_nil _ _) hload hnt hnp rfl rfl rfl (by simp; omega) (by omega) hRead6
  have hRet := coreIoExec_jalr4 1 0x0622 .x1 cL im0 c1Helpers_dec.2.2.2.2.2.2.2.2.1
    hload hntL hnpL hpcL
  refine ⟨{ cL with pc := getSReg cL .x1 &&& ~~~1#32 }, ?_, hntL, hnpL,
    by simp [getSReg, BioRegs.get, hlx1, cA], hlx1, hlx2, hlgm, hlem⟩
  simpa [c1PushX19S1Tr, List.append_assoc] using ((hexS.trans hBr).trans hexL).trans hRet

/-- `c1_push_x19` (`0x0612 -> ret`): pushes 8 words from `a0[0..7]` to FIFO 3 (`x19`). -/
theorem c1_push_x19_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0612#32)
    (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (hRead : readWords im0 c0.regs.X10 8 = xs) :
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (c1PushX19Tr xs)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have hlen : xs.length = 8 := by rw [← hRead, readWords_length]
  rcases xs with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hlen
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hI := coreIoExec_of_slBlock4 1 1 0x0612 c1PushInitOps c0 im0 []
    c1Helpers_dec.2.2.2.2.1 hload hnt hnp hpc
    (by dsimp only [SLBlock4Pre, c1PushInitOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1PushInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, _, _, _, _⟩
  simp only [hpc, h4_64, BitVec.zero_add] at hexI
  let cI : BioCoreState := { c0 with pc := 0x0614#32, regs := { c0.regs with X11 := 4#32 } }
  have ⟨cL, hexL, hntL, hnpL, hpcL, hlx1, hlx2, hlgm, hlem⟩ :=
    c1PushPairLoop_exec [(w0, w1), (w2, w3), (w4, w5), (w6, w7)] cI im0 c0.regs.X10
      (List.cons_ne_nil _ _) hload hnt hnp rfl rfl rfl (by simp; omega) hAl hRead
  have hRet := coreIoExec_jalr4 1 0x0622 .x1 cL im0 c1Helpers_dec.2.2.2.2.2.2.2.2.1
    hload hntL hnpL hpcL
  refine ⟨{ cL with pc := getSReg cL .x1 &&& ~~~1#32 }, ?_, hntL, hnpL,
    by simp [getSReg, BioRegs.get, hlx1, cI], hlx1, hlx2, hlgm, hlem⟩
  simpa [c1PushX19Tr, List.append_assoc] using (hexI.trans hexL).trans hRet

/-- `c1_zero8` (`0x0624 -> ret`): writes `0#32` to `a0[0..7]`. -/
theorem c1_zero8_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0624#32)
    (hLo : coreStackBase 1 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 c1Zero8Tr
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = List.replicate 8 0#32 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hI := coreIoExec_of_slBlock4 1 1 0x0624 c1ZeroInitOps c0 im0 []
    c1Helpers_dec.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by dsimp only [SLBlock4Pre, c1ZeroInitOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1ZeroInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, _, _, _, _⟩
  simp only [hpc, h8_64, BitVec.zero_add] at hexI
  let cI : BioCoreState := { c0 with pc := 0x0626#32, regs := { c0.regs with X11 := 8#32 } }
  have ⟨cL, im1, hexL, hread, hag, hld1, hnt1, hnp1, hpcL, hlx1, hlx2, hlgm, hlem⟩ :=
    c1ZeroLoop_exec 8 cI im0 c0.regs.X10 (by decide) hload hnt hnp rfl rfl rfl hLo hHi hAl
  have hRet := coreIoExec_jalr4 1 0x0630 .x1 cL im1 c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.1
    hld1 hnt1 hnp1 hpcL
  refine ⟨{ cL with pc := getSReg cL .x1 &&& ~~~1#32 }, im1, ?_, hread, hag, hld1, hnt1, hnp1,
    by simp [getSReg, BioRegs.get, hlx1, cI], hlx1, hlx2, hlgm, hlem⟩
  simpa [c1Zero8Tr, purePcs, List.append_assoc] using (hexI.trans hexL).trans hRet

/-- `c1_wait_ev` (`0x0632 -> ret`): sets event mask `a0`, waits on `x30`, clears `a0`, returns. -/
theorem c1_wait_ev_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0632#32) (hmask : c0.regs.X10 ≠ 0#32) :
    CoreIoExec 1 (c1WaitEvTr c0.regs.X10)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c0.regs.X1 &&& ~~~1#32 ∧ c.eventMask = c0.regs.X10 ∧
        c.regs.X1 = c0.regs.X1 ∧ c.regs.X2 = c0.regs.X2 ∧ c.regs.X10 = c0.regs.X10) := by
  have hPre := coreIoExec_of_slBlock4 1 1 0x0632 c1WaitPreOps c0 im0 []
    c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by dsimp only [SLBlock4Pre, c1WaitPreOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1WaitPreOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hPre
  rcases hPre with ⟨hexPre, _, _, _, _⟩
  simp only [hpc, BitVec.zero_add] at hexPre
  let c1 : BioCoreState := { c0 with pc := 0x0634#32, eventMask := c0.regs.X10 }
  have hW := coreIoExec_evWait4 1 0x0634 .x11 2 0x0636#32 c1 im0
    c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) hmask hload hnt hnp rfl
  have hPost : CoreIoExec 1
      [(0x0636#32, .evClr (c0.regs.X10.extractLsb' 0 24)), (0x0638#32, .pure)]
      (fun c im => (∃ aggVal : BitVec 32, c = { setSReg c1 .x11 aggVal with pc := 0x0636#32 }) ∧
        im = im0)
      (fun c im =>
        im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c0.regs.X1 &&& ~~~1#32 ∧ c.eventMask = c0.regs.X10 ∧
        c.regs.X1 = c0.regs.X1 ∧ c.regs.X2 = c0.regs.X2 ∧ c.regs.X10 = c0.regs.X10) := by
    refine coreIoExec_exists_and fun agg => ?_
    let c2 : BioCoreState := { setSReg c1 .x11 agg with pc := 0x0636#32 }
    have hClr := coreIoExec_of_slBlock4 1 1 0x0636 c1WaitPostOps c2 im0 []
      c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
      (by dsimp only [SLBlock4Pre, c1WaitPostOps, Mini4Pre]; trivial)
    dsimp only [evalSLBlock4, c1WaitPostOps, execMini4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c2, c1] at hClr
    rcases hClr with ⟨hexClr, _, _, _, _⟩
    let c3 : BioCoreState := { c2 with pc := 0x0638#32 }
    have hRet := coreIoExec_jalr4 1 0x0638 .x1 c3 im0
      c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
    refine (hexClr.trans hRet).conseq (fun _ _ h => h) ?_
    rintro c im ⟨rfl, rfl⟩
    exact ⟨rfl, hnt, hnp, rfl, rfl, rfl, rfl, rfl⟩
  simpa [c1WaitEvTr, List.append_assoc] using (hexPre.trans hW).trans hPost

/-! ## 6. `c1_addsub_ct` (`0x063c -> ret`) -/

/-- **`c1_addsub_ct` (`0x063c -> ret`):**
Branches on `neg = a4.slt 0#32`, tail-calling `fe_add_fifo` (`neg = false`) or
`fe_sub_ba_fifo` (`neg = true`). Preserves `ra`, `sp`, `a0`, and IMEM outside `a0[0..7]`. -/
theorem c1_addsub_ct_exec (c0 : BioCoreState) (im0 : Imem) (loc rem : List (BitVec 32))
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x063c#32)
    (hInLo : c0.regs.X11.toNat + 32 ≤ 0x1000) (hInAl : c0.regs.X11.toNat % 4 = 0)
    (hOutLo : coreStackBase 1 ≤ c0.regs.X10.toNat) (hOutHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : c0.regs.X10.toNat % 4 = 0)
    (hAlias : c0.regs.X10 = c0.regs.X11 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hLoc : readWords im0 c0.regs.X11 8 = loc) (hRemLen : rem.length = 8) :
    let neg := c0.regs.X14.slt 0#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (c1AddSubCtTr neg loc rem)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = (if neg then pfSub8 rem loc else pfAdd8 loc rem) ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have hBr := coreIoExec_branch4_tgt 1 0x063c 2 .x14 .x0 8 4 0x0644#32 0x0640#32 c0 im0
    c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp hpc
  dsimp only [getSReg, BioRegs.get] at hBr ⊢
  cases hneg : c0.regs.X14.slt 0#32 with
  | false =>
    simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hBr ⊢
    let c1 : BioCoreState := { c0 with pc := 0x0640#32 }
    have hNop := coreIoExec_of_slBlock4 1 1 0x0640 c1NopOps c1 im0 []
      c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
      (by dsimp only [SLBlock4Pre, c1NopOps, Mini4Pre]; trivial)
    dsimp only [evalSLBlock4, c1NopOps, execMini4, c1] at hNop
    rcases hNop with ⟨hexNop, _, _, _, _⟩
    let c2 : BioCoreState := { c0 with pc := 0x0642#32 }
    have hJ := coreIoExec_jal4_tgt 1 0x0642 .x0 (-1466) 2 0x0644#32 0x0088#32 c2 im0
      c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      hload hnt hnp rfl
    dsimp only [setSReg] at hJ
    let c3 : BioCoreState := { c0 with pc := 0x0088#32 }
    have ⟨cF, imF, hexF, hr, hag, hldF, hntF, hnpF, hpcF, hx1, hx2, hx10, hgm, hem⟩ :=
      fe_add_fifo_exec 1 (.inr rfl) c3 im0 loc rem hload hnt hnp rfl
        hInLo hInAl hOutLo hOutHi hOutAl hAlias hLoc hRemLen
    change CoreIoExec 1 (feAddFifoTr 0 1 loc rem) _ _ at hexF
    refine ⟨cF, imF, ?_, hr, hag, hldF, hntF, hnpF, hpcF, hx1, hx2, hx10, hgm, hem⟩
    simpa [c1AddSubCtTr, List.append_assoc] using ((hBr.trans hexNop).trans hJ).trans hexF
  | true =>
    simp only [hneg, ↓reduceIte] at hBr ⊢
    let c1 : BioCoreState := { c0 with pc := 0x0644#32 }
    have hJ := coreIoExec_jal4_tgt 1 0x0644 .x0 (-1584) 2 0x0646#32 0x0014#32 c1 im0
      c1Helpers_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide)
      hload hnt hnp rfl
    dsimp only [setSReg] at hJ
    let c2 : BioCoreState := { c0 with pc := 0x0014#32 }
    have ⟨cF, imF, hexF, hr, hag, hldF, hntF, hnpF, hpcF, hx1, hx2, hx10, hgm, hem⟩ :=
      fe_sub_ba_fifo_exec 1 (.inr rfl) c2 im0 loc rem hload hnt hnp rfl
        hInLo hInAl hOutLo hOutHi hOutAl hAlias hLoc hRemLen
    change CoreIoExec 1 (feSubBaFifoTr 0 1 loc rem) _ _ at hexF
    refine ⟨cF, imF, ?_, hr, hag, hldF, hntF, hnpF, hpcF, hx1, hx2, hx10, hgm, hem⟩
    simpa [c1AddSubCtTr, List.append_assoc] using (hBr.trans hJ).trans hexF

/-! ## 7. `c1_madd` (`0x0646 -> ret`), `pt_dbl` (`0x06cc -> 0x0700`), SafeGCD Loop Iter -/

private def c1MaddState (pc : BitVec 32) (raVal jVal cmd : BitVec 32)
    (buf0 : List (BitVec 32)) (needA0 : Bool) (c : BioCoreState) (im : Imem) : Prop :=
  readWords im 0x0fd0#32 8 = buf0 ∧
  im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = jVal ∧
  im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = cmd ∧
  im.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = raVal ∧
  coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = pc ∧ c.regs.X2 = 0x0fb0#32 ∧ (needA0 → c.regs.X10 = 0x0fd0#32)

private theorem c1MaddP1_exec (c0 : BioCoreState) (im0 : Imem)
    (h : Fin 2) (idx : Fin 32) (neg : Bool) (y x : List (BitVec 32))
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0646#32) (hsp : c0.regs.X2 = 0x0fb0#32)
    (hY : readWords im0 0x0fb0#32 8 = y) (hX : x.length = 8) :
    let cmd := combCmdWord h idx neg
    let u1 := if neg then pfSub8 x y else pfAdd8 y x
    CoreIoExec 1
      (purePcs [0x0646#32, 0x0648#32, 0x064c#32] ++ c1WaitEvTr 128#32 ++
       [(0x064e#32, .fifoPop 1 cmd), (0x0650#32, .pure), (0x0652#32, .pure),
        (0x0654#32, .pure), (0x0656#32, .pure)] ++ c1AddSubCtTr neg y x)
      (fun c im => c = c0 ∧ im = im0)
      (c1MaddState 0x0658#32 c0.regs.X1 (im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10))
        cmd u1 true) := by
  let cmd := combCmdWord h idx neg
  have h72_64 : (72 : Int64).toBitVec.setWidth 32 = 72#32 := by decide
  have h68_64 : (68 : Int64).toBitVec.setWidth 32 = 68#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h128_64 : (128 : Int64).toBitVec.setWidth 32 = 128#32 := by decide
  have hB1 := coreIoExec_of_slBlock4 1 2 0x0646 c1MaddBlk1Ops c0 im0 []
    c1Madd_dec.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c1MaddBlk1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp, h72_64]
      exact ⟨isCoreStackAddr_1 _ (by decide) (by decide) (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1MaddBlk1Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB1
  rcases hB1 with ⟨hexB1, hld1, _, _, _⟩
  simp only [hpc, hsp, h72_64, h128_64, BitVec.zero_add,
    show (0x0646#32 + 2#32 + 4#32 : BitVec 32) = 0x064c#32 from rfl,
    show (0x0fb0#32 + 72#32 : BitVec 32) = 0x0ff8#32 from rfl] at hexB1
  let im1 : Imem := im0.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) c0.regs.X1
  have hld1' : coreImemLoaded 1 im1 := by rw [hsp, h72_64] at hld1; exact hld1
  let c1 : BioCoreState :=
    { c0 with pc := 0x064c#32, regs := { c0.regs with X2 := 0x0fb0#32, X10 := 128#32 } }
  have hJ1 := coreIoExec_jal4_tgt 1 0x064c .x1 (-26) 2 0x064e#32 0x0632#32 c1 im1
    c1Madd_dec.2.1 (by decide) (by decide) hld1' hnt hnp rfl
  dsimp only [setSReg, BioRegs.set] at hJ1
  let c2 : BioCoreState := { c1 with pc := 0x0632#32, regs := { c1.regs with X1 := 0x064e#32 } }
  have hW1 := c1_wait_ev_exec c2 im1 hld1' hnt hnp rfl (show (128#32 : BitVec 32) ≠ 0#32 by decide)
  have hRest : CoreIoExec 1
      ([(0x064e#32, .fifoPop 1 cmd), (0x0650#32, .pure), (0x0652#32, .pure),
        (0x0654#32, .pure), (0x0656#32, .pure)] ++ c1AddSubCtTr neg y x)
      (fun c im =>
        im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c2.regs.X1 &&& ~~~1#32 ∧ c.eventMask = c2.regs.X10 ∧
        c.regs.X1 = c2.regs.X1 ∧ c.regs.X2 = c2.regs.X2 ∧ c.regs.X10 = c2.regs.X10)
      (c1MaddState 0x0658#32 c0.regs.X1 (im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10))
        cmd (if neg then pfSub8 x y else pfAdd8 y x) true) := by
    refine coreIoExec_of_forall fun c3 im1' hS => ?_
    rcases hS with ⟨rfl, hnt3', hnp3', hpc3', _, _, h3sp', _⟩
    have hpc3 : c3.pc = 0x064e#32 := hpc3'.trans (by dsimp only [c2]; decide)
    have h3sp : c3.regs.X2 = 0x0fb0#32 := h3sp'
    have hB2 := coreIoExec_of_slBlock4 1 4 0x064e c1MaddBlk2Ops c3 im1 [cmd]
      c1Madd_dec.2.2.1 hld1' hnt3' hnp3' hpc3 (by
        dsimp only [SLBlock4Pre, c1MaddBlk2Ops, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h3sp, h68_64]
        exact ⟨List.cons_ne_nil _ _, isCoreStackAddr_1 _ (by decide) (by decide) (by decide),
          trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1MaddBlk2Ops, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB2
    rcases hB2 with ⟨hexB2, hld2, _, _, _⟩
    simp only [hpc3, h3sp, h68_64, h32_64, BitVec.zero_add,
      show (0x064e#32 + 2#32 + 2#32 + 2#32 + 2#32 : BitVec 32) = 0x0656#32 from rfl,
      show (0x0fb0#32 + 68#32 : BitVec 32) = 0x0ff4#32 from rfl,
      show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexB2
    let im2 : Imem := im1.writeWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) cmd
    have hld2' : coreImemLoaded 1 im2 := by rw [h3sp, h68_64] at hld2; exact hld2
    let c4 : BioCoreState :=
      { c3 with
        pc := 0x0656#32
        regs := { c3.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32, X11 := 0x0fb0#32, X14 := cmd } }
    have hJ2 := coreIoExec_jal4_tgt 1 0x0656 .x1 (-26) 2 0x0658#32 0x063c#32 c4 im2
      c1Madd_dec.2.2.2.1 (by decide) (by decide) hld2' hnt3' hnp3' rfl
    dsimp only [setSReg, BioRegs.set] at hJ2
    let c5 : BioCoreState := { c4 with pc := 0x063c#32, regs := { c4.regs with X1 := 0x0658#32 } }
    have hag02 : imemAgreeOutside im0 im2 (0x0ff4 / 4) (0x0ffc / 4) := by
      intro j hj
      have h1 : j ≠ (0x0ff8#32 : BitVec 32).extractLsb' 2 10 := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [show ((0x0ff8#32 : BitVec 32).extractLsb' 2 10).toNat = 1022 from rfl] at ht; omega
      have h2 : j ≠ (0x0ff4#32 : BitVec 32).extractLsb' 2 10 := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [show ((0x0ff4#32 : BitVec 32).extractLsb' 2 10).toNat = 1021 from rfl] at ht; omega
      dsimp only [im2, im1]
      rw [readWord_writeWord_ite, beq_false_of_ne h2, readWord_writeWord_ite, beq_false_of_ne h1]
      rfl
    have hY2 : readWords im2 0x0fb0#32 8 = y := by
      rw [readWords_eq_of_agreeOutside hag02 (by decide) (by decide) (by decide)]; exact hY
    have ⟨c6, im3, hexAS1, hU1, hag23, hld3, hnt3, hnp3, hpc6, _, h6sp, h6x10, _, _⟩ :=
      c1_addsub_ct_exec c5 im2 y x hld2' hnt3' hnp3' rfl
        (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide)
        (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide)
        (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide) hY2 hX
    have hNegCmd : cmd.slt 0#32 = neg := combCmdWord_slt_zero h idx neg
    simp only [c5, c4, hNegCmd,
      show (0x0658#32 &&& ~~~1#32 : BitVec 32) = 0x0658#32 from rfl] at hexAS1 hU1 hpc6 h6sp h6x10
    have hComp : CoreIoExec 1
        ([(0x064e#32, .fifoPop 1 cmd), (0x0650#32, .pure), (0x0652#32, .pure),
          (0x0654#32, .pure), (0x0656#32, .pure)] ++ c1AddSubCtTr neg y x)
        (fun c im => c = c3 ∧ im = im1) (fun c im => c = c6 ∧ im = im3) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using
        (hexB2.trans hJ2).trans hexAS1
    refine hComp.conseq (fun _ _ hp => hp) ?_
    rintro c im ⟨rfl, rfl⟩
    refine ⟨hU1, ?_, ?_, ?_, hld3, hnt3, hnp3, hpc6, h6sp, fun _ => h6x10⟩
    · rw [hag23 _ (.inr (by dsimp only [c5, c4]; decide)), hag02 _ (.inl (by decide))]
    · rw [hag23 _ (.inr (by dsimp only [c5, c4]; decide))]; simp [im2, readWord_writeWord_ite]
    · rw [hag23 _ (.inr (by dsimp only [c5, c4]; decide))]; simp [im2, im1, readWord_writeWord_ite]
  simpa only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc] using ((hexB1.trans hJ1).trans hW1).trans hRest

private theorem c1MaddP2_exec (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (raVal jVal : BitVec 32) (u1 m0 : List (BitVec 32)) (hM0 : m0.length = 8) :
    let cmd := combCmdWord h idx neg
    let m1 := reduce512_8 (win4Mul16 u1 (coreTblWords 1 h idx))
    let hOut := if neg then pfSub8 m0 m1 else pfAdd8 m1 m0
    CoreIoExec 1
      (purePcs [0x0658#32, 0x065a#32, 0x065e#32, 0x0662#32, 0x0664#32] ++
       feMulTr 1 ++ purePcs [0x0666#32, 0x0668#32, 0x066a#32] ++
       c1AddSubCtTr neg m1 m0)
      (c1MaddState 0x0658#32 raVal jVal cmd u1 true)
      (c1MaddState 0x066c#32 raVal jVal cmd hOut true) := by
  dsimp only
  generalize hTblEq : coreTblWords 1 h idx = tblW
  generalize hm1Eq : reduce512_8 (win4Mul16 u1 tblW) = m1
  let cmd := combCmdWord h idx neg
  refine coreIoExec_of_forall fun c6 im3 hS => ?_
  rcases hS with ⟨hU1, hJ3, hCmd3, hRa3, hld3, hnt3, hnp3, hpc6, h6sp, h6x10'⟩
  have h6x10 : c6.regs.X10 = 0x0fd0#32 := h6x10' rfl
  have h68_64 : (68 : Int64).toBitVec.setWidth 32 = 68#32 := by decide
  have h2047_64 : (2047 : Int64).toBitVec.setWidth 32 = 0x7ff#32 := by decide
  have h1892_64 : (1892 : Int64).toBitVec.setWidth 32 = 1892#32 := by decide
  have hB3 := coreIoExec_of_slBlock4 1 4 0x0658 c1MaddBlk3Ops c6 im3 []
    c1Madd_dec.2.2.2.2.1 hld3 hnt3 hnp3 hpc6 (by
      dsimp only [SLBlock4Pre, c1MaddBlk3Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h6sp, h68_64]
      exact ⟨isLocalWordAddr_mk _ (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1MaddBlk3Ops, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB3
  rcases hB3 with ⟨hexB3, _, _, _, _⟩
  have hRoBase1 : coreRodataBase 1 = 1892 := rfl
  have hRoLen1 : coreRodataLen 1 = 512 := rfl
  have hTblAddr : (cmd &&& 0x7ff#32) + 1892#32 =
      BitVec.ofNat 32 (coreRodataBase 1 + 4 * (8 * (32 * h.val + idx.val))) := by
    rw [combCmdWord_and_7ff h idx neg, hRoBase1]
    apply BitVec.eq_of_toNat_eq
    have hh := h.isLt; have hi := idx.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [hpc6, h6sp, h6x10, h68_64, h2047_64, h1892_64,
    show (0x0658#32 + 2#32 + 4#32 + 4#32 + 2#32 : BitVec 32) = 0x0664#32 from rfl,
    show (0x0fb0#32 + 68#32 : BitVec 32) = 0x0ff4#32 from rfl,
    hCmd3, BitVec.zero_add] at hexB3
  rw [hTblAddr] at hexB3
  let tblPtr := BitVec.ofNat 32 (coreRodataBase 1 + 4 * (8 * (32 * h.val + idx.val)))
  let c7 : BioCoreState :=
    { c6 with
      pc := 0x0664#32
      regs := { c6.regs with
        X2 := 0x0fb0#32, X10 := 0x0fd0#32, X11 := 0x0fd0#32, X12 := tblPtr,
        X13 := cmd &&& 0x7ff#32, X14 := cmd } }
  have hJ3' := coreIoExec_jal4_tgt 1 0x0664 .x1 (-1384) 2 0x0666#32 0x00fc#32 c7 im3
    c1Madd_dec.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt3 hnp3 rfl
  dsimp only [setSReg, BioRegs.set] at hJ3'
  let c8 : BioCoreState := { c7 with pc := 0x00fc#32, regs := { c7.regs with X1 := 0x0666#32 } }
  have hTblPtrNat : tblPtr.toNat = 1892 + 32 * (32 * h.val + idx.val) := by
    have hh := h.isLt; have hi := idx.isLt
    simp only [tblPtr, hRoBase1, BitVec.toNat_ofNat]
    omega
  have hTblRead : readWords im3 tblPtr 8 = tblW := by
    rw [← hTblEq]
    exact readWords_rodata 1 hld3 (8 * (32 * h.val + idx.val)) 8 (by
      have hh := h.isLt; have hi := idx.isLt
      rw [hRoLen1]; omega)
  have ⟨c9, im4, hexMul, hM1, hag34, hld4, hnt4, hnp4, hpc9, _, h9sp, h9x10⟩ :=
    fe_mul_exec_all 1 c8 im3 u1 tblW hld3 hnt3 hnp3 rfl
      (by dsimp only [c8, c7]; decide) (by dsimp only [c8, c7]; decide)
      (by dsimp only [c8, c7]; decide)
      (by dsimp only [c8, c7]; decide) (by dsimp only [c8, c7]; decide)
      (by dsimp only [c8, c7]; decide) (by dsimp only [c8, c7]; decide)
      (by dsimp only [c8, c7]; decide) (by dsimp only [c8, c7]; decide)
      (by dsimp only [c8, c7]; decide) (by dsimp only [c8, c7]; decide)
      (by simp only [c8, c7, hTblPtrNat]; have hh := h.isLt; have hi := idx.isLt; omega)
      (by simp only [c8, c7, hTblPtrNat]; have hh := h.isLt; have hi := idx.isLt; omega)
      (by simp only [c8, c7, hTblPtrNat, show (0x0fb0#32 : BitVec 32).toNat = 4016 from rfl]
          have hh := h.isLt; have hi := idx.isLt; right; omega)
      hU1 hTblRead
  simp only [c8, c7, hm1Eq,
    show (0x0666#32 &&& ~~~1#32 : BitVec 32) = 0x0666#32 from rfl] at hM1 hpc9 h9sp h9x10
  have hCmd4 : im4.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = cmd := by
    rw [hag34 _ (by dsimp only [c8, c7]; right; decide) (by dsimp only [c8, c7]; right; decide)]
    exact hCmd3
  have hB4 := coreIoExec_of_slBlock4 1 2 0x0666 c1MaddBlk4Ops c9 im4 []
    c1Madd_dec.2.2.2.2.2.2.1 hld4 hnt4 hnp4 hpc9 (by
      dsimp only [SLBlock4Pre, c1MaddBlk4Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h9sp, h68_64]
      exact ⟨isLocalWordAddr_mk _ (by decide) (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1MaddBlk4Ops, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB4
  rcases hB4 with ⟨hexB4, _, _, _, _⟩
  simp only [hpc9, h9sp, h9x10, h68_64,
    show (0x0666#32 + 2#32 + 2#32 : BitVec 32) = 0x066a#32 from rfl,
    show (0x0fb0#32 + 68#32 : BitVec 32) = 0x0ff4#32 from rfl,
    hCmd4, BitVec.zero_add] at hexB4
  let c10 : BioCoreState :=
    { c9 with
      pc := 0x066a#32
      regs := { c9.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32, X11 := 0x0fd0#32, X14 := cmd } }
  have hJ4 := coreIoExec_jal4_tgt 1 0x066a .x1 (-46) 2 0x066c#32 0x063c#32 c10 im4
    c1Madd_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt4 hnp4 rfl
  dsimp only [setSReg, BioRegs.set] at hJ4
  let c11 : BioCoreState := { c10 with pc := 0x063c#32, regs := { c10.regs with X1 := 0x066c#32 } }
  have ⟨c12, im5, hexAS2, hH, hag45, hld5, hnt5, hnp5, hpc12, _, h12sp, h12x10, _, _⟩ :=
    c1_addsub_ct_exec c11 im4 m1 m0 hld4 hnt4 hnp4 rfl
      (by dsimp only [c11, c10]; decide) (by dsimp only [c11, c10]; decide)
      (by dsimp only [c11, c10]; decide) (by dsimp only [c11, c10]; decide)
      (by dsimp only [c11, c10]; decide) (by dsimp only [c11, c10]; exact .inl rfl) hM1 hM0
  have hNegCmd : cmd.slt 0#32 = neg := combCmdWord_slt_zero h idx neg
  simp only [c11, c10, hNegCmd,
    show (0x066c#32 &&& ~~~1#32 : BitVec 32) = 0x066c#32 from rfl] at hexAS2 hH hpc12 h12sp h12x10
  have hComp : CoreIoExec 1
      (purePcs [0x0658#32, 0x065a#32, 0x065e#32, 0x0662#32, 0x0664#32] ++
       feMulTr 1 ++ purePcs [0x0666#32, 0x0668#32, 0x066a#32] ++
       c1AddSubCtTr neg m1 m0)
      (fun c im => c = c6 ∧ im = im3) (fun c im => c = c12 ∧ im = im5) := by
    simpa only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc]
        using ((((hexB3.trans hJ3').trans hexMul).trans hexB4).trans hJ4).trans hexAS2
  refine hComp.conseq (fun _ _ hp => hp) ?_
  rintro c im ⟨rfl, rfl⟩
  refine ⟨hH, ?_, ?_, ?_, hld5, hnt5, hnp5, hpc12, h12sp, fun _ => h12x10⟩
  · rw [hag45 _ (.inr (by dsimp only [c11, c10]; decide)),
      hag34 _ (by dsimp only [c8, c7]; right; decide) (by dsimp only [c8, c7]; right; decide), hJ3]
  · rw [hag45 _ (.inr (by dsimp only [c11, c10]; decide)), hCmd4]
  · rw [hag45 _ (.inr (by dsimp only [c11, c10]; decide)),
      hag34 _ (by dsimp only [c8, c7]; right; decide) (by dsimp only [c8, c7]; right; decide), hRa3]

private theorem c1MaddP3_exec (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (raVal jVal : BitVec 32) (hOut : List (BitVec 32)) :
    let cmd := combCmdWord h idx neg
    CoreIoExec 1
      (purePcs [0x066c#32, 0x066e#32, 0x0672#32] ++
       (if h.val = 1 then c1MaddPushHTr hOut else []))
      (c1MaddState 0x066c#32 raVal jVal cmd hOut true)
      (c1MaddState 0x0690#32 raVal jVal cmd hOut false) := by
  let cmd := combCmdWord h idx neg
  refine coreIoExec_of_forall fun c12 im5 hS => ?_
  rcases hS with ⟨hH, hJ5, hCmd5, hRa5, hld5, hnt5, hnp5, hpc12, h12sp, h12x10'⟩
  have h12x10 : c12.regs.X10 = 0x0fd0#32 := h12x10' rfl
  have h68_64 : (68 : Int64).toBitVec.setWidth 32 = 68#32 := by decide
  have h1024_64 : (1024 : Int64).toBitVec.setWidth 32 = 0x400#32 := by decide
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12_64 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h16_64 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h2_64 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hB5 := coreIoExec_of_slBlock4 1 2 0x066c c1MaddBlk5Ops c12 im5 []
    c1Madd_dec.2.2.2.2.2.2.2.2.1 hld5 hnt5 hnp5 hpc12 (by
      dsimp only [SLBlock4Pre, c1MaddBlk5Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h12sp, h68_64]
      exact ⟨isLocalWordAddr_mk _ (by decide) (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1MaddBlk5Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB5
  rcases hB5 with ⟨hexB5, _, _, _, _⟩
  simp only [hpc12, h12sp, h12x10, h68_64, h1024_64,
    show (0x066c#32 + 2#32 + 4#32 : BitVec 32) = 0x0672#32 from rfl,
    show (0x0fb0#32 + 68#32 : BitVec 32) = 0x0ff4#32 from rfl, hCmd5] at hexB5
  let c13 : BioCoreState :=
    { c12 with
      pc := 0x0672#32
      regs := { c12.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32, X14 := cmd &&& 0x400#32 } }
  have hBrHi := coreIoExec_branch4_tgt 1 0x0672 0 .x14 .x0 30 2 0x0690#32 0x0674#32 c13 im5
    c1Madd_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt5 hnp5 rfl
  have hHiCond : ((cmd &&& 0x400#32) == 0#32) = (h.val == 0) :=
    combCmdWord_and_400_eq_zero h idx neg
  by_cases hh1 : h.val = 1
  · have hbrF : (getSReg c13 .x14 == getSReg c13 .x0) = false := by
      dsimp only [c13, getSReg, BioRegs.get]; rw [hHiCond, hh1]; rfl
    dsimp only at hBrHi
    rw [hbrF] at hBrHi
    simp only [Bool.false_eq_true, ↓reduceIte] at hBrHi
    have hHlen : hOut.length = 8 := by rw [← hH, readWords_length]
    rcases hOut with _ | ⟨hw0,
      _ | ⟨hw1, _ | ⟨hw2, _ | ⟨hw3, _ | ⟨hw4, _ | ⟨hw5, _ | ⟨hw6, _ | ⟨hw7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hHlen
    have hrH := fun k (hk : k < 8) => readWord_of_readWords hH (by decide) (by decide) k hk
    let cP0 : BioCoreState := { c13 with pc := 0x0674#32 }
    have hPI := coreIoExec_of_slBlock4 1 1 0x0674 c1MaddPushInitOps cP0 im5 []
      c1Madd_dec.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt5 hnp5 rfl
      (by dsimp only [SLBlock4Pre, c1MaddPushInitOps, Mini4Pre]; trivial)
    dsimp only [evalSLBlock4, c1MaddPushInitOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cP0] at hPI
    rcases hPI with ⟨hexPI, _, _, _, _⟩
    simp only [h2_64, BitVec.zero_add,
      show (0x0674#32 + 2#32 : BitVec 32) = 0x0676#32 from rfl] at hexPI
    let cP1 : BioCoreState := { cP0 with pc := 0x0676#32, regs := { cP0.regs with X11 := 2#32 } }
    have hPB1 := coreIoExec_of_slBlock4 1 10 0x0676 c1MaddPushBodyOps cP1 im5 []
      c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt5 hnp5 rfl (by
        dsimp only [SLBlock4Pre, c1MaddPushBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, cP1, cP0, c13]
        rw [h0_64, h4_64, h8_64, h12_64]
        exact ⟨isLocalWordAddr_mk _ (by decide) (by decide), trivial,
          isLocalWordAddr_mk _ (by decide) (by decide), trivial,
          isLocalWordAddr_mk _ (by decide) (by decide), trivial,
          isLocalWordAddr_mk _ (by decide) (by decide), trivial,
          trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1MaddPushBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cP1, cP0, c13] at hPB1
    rcases hPB1 with ⟨hexPB1, _, _, _, _⟩
    have hh0 : im5.readWord ((0x0fd0#32 + 0#32 : BitVec 32).extractLsb' 2 10) = hw0 := hrH 0 (by
      decide)
    have hh1' : im5.readWord ((0x0fd0#32 + 4#32 : BitVec 32).extractLsb' 2 10) = hw1 := hrH 1 (by
      decide)
    have hh2 : im5.readWord ((0x0fd0#32 + 8#32 : BitVec 32).extractLsb' 2 10) = hw2 := hrH 2 (by
      decide)
    have hh3 : im5.readWord ((0x0fd0#32 + 12#32 : BitVec 32).extractLsb' 2 10) = hw3 := hrH 3 (by
      decide)
    simp only [h0_64, h4_64, h8_64, h12_64, h16_64, hm1_64, hh0, hh1', hh2, hh3,
      show (0x0676#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 :
        BitVec 32) = 0x068a#32 from rfl,
      show (0x0fd0#32 + 16#32 : BitVec 32) = 0x0fe0#32 from rfl,
      show (2#32 + 0xffffffff#32 : BitVec 32) = 1#32 from rfl] at hexPB1
    let cP2 : BioCoreState :=
      { cP1 with pc := 0x068a#32, regs :=
        { cP1.regs with X10 := 0x0fe0#32, X11 := 1#32, X14 := hw3 } }
    have hPBr1 := coreIoExec_branch4_tgt 1 0x068a 1 .x11 .x0 (-20) 2 0x0676#32 0x068c#32 cP2 im5
      c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt5 hnp5 rfl
    have hpb1T : (getSReg cP2 .x11 != getSReg cP2 .x0) = true := rfl
    dsimp only at hPBr1
    rw [hpb1T] at hPBr1
    simp only [↓reduceIte] at hPBr1
    let cP3 : BioCoreState := { cP2 with pc := 0x0676#32 }
    have hPB2 := coreIoExec_of_slBlock4 1 10 0x0676 c1MaddPushBodyOps cP3 im5 []
      c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt5 hnp5 rfl (by
        dsimp only [SLBlock4Pre, c1MaddPushBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, cP3, cP2]
        rw [h0_64, h4_64, h8_64, h12_64]
        exact ⟨isLocalWordAddr_mk _ (by decide) (by decide), trivial,
          isLocalWordAddr_mk _ (by decide) (by decide), trivial,
          isLocalWordAddr_mk _ (by decide) (by decide), trivial,
          isLocalWordAddr_mk _ (by decide) (by decide), trivial,
          trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1MaddPushBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cP3, cP2] at hPB2
    rcases hPB2 with ⟨hexPB2, _, _, _, _⟩
    have hh4 : im5.readWord ((0x0fe0#32 + 0#32 : BitVec 32).extractLsb' 2 10) = hw4 := by
      rw [show (0x0fe0#32 + 0#32 : BitVec 32) = 0x0fd0#32 + BitVec.ofNat 32 (4 * 4) from rfl]
      exact hrH 4 (by decide)
    have hh5 : im5.readWord ((0x0fe0#32 + 4#32 : BitVec 32).extractLsb' 2 10) = hw5 := by
      rw [show (0x0fe0#32 + 4#32 : BitVec 32) = 0x0fd0#32 + BitVec.ofNat 32 (4 * 5) from rfl]
      exact hrH 5 (by decide)
    have hh6 : im5.readWord ((0x0fe0#32 + 8#32 : BitVec 32).extractLsb' 2 10) = hw6 := by
      rw [show (0x0fe0#32 + 8#32 : BitVec 32) = 0x0fd0#32 + BitVec.ofNat 32 (4 * 6) from rfl]
      exact hrH 6 (by decide)
    have hh7 : im5.readWord ((0x0fe0#32 + 12#32 : BitVec 32).extractLsb' 2 10) = hw7 := by
      rw [show (0x0fe0#32 + 12#32 : BitVec 32) = 0x0fd0#32 + BitVec.ofNat 32 (4 * 7) from rfl]
      exact hrH 7 (by decide)
    simp only [h0_64, h4_64, h8_64, h12_64, h16_64, hm1_64, hh4, hh5, hh6, hh7,
      show (0x0676#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 :
        BitVec 32) = 0x068a#32 from rfl,
      show (0x0fe0#32 + 16#32 : BitVec 32) = 0x0ff0#32 from rfl,
      show (1#32 + 0xffffffff#32 : BitVec 32) = 0#32 from rfl] at hexPB2
    let cP4 : BioCoreState :=
      { cP3 with pc := 0x068a#32, regs :=
        { cP3.regs with X10 := 0x0ff0#32, X11 := 0#32, X14 := hw7 } }
    have hPBr2 := coreIoExec_branch4_tgt 1 0x068a 1 .x11 .x0 (-20) 2 0x0676#32 0x068c#32 cP4 im5
      c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt5 hnp5 rfl
    have hpb2F : (getSReg cP4 .x11 != getSReg cP4 .x0) = false := rfl
    dsimp only at hPBr2
    rw [hpb2F] at hPBr2
    simp only [Bool.false_eq_true, ↓reduceIte] at hPBr2
    let cP5 : BioCoreState := { cP4 with pc := 0x068c#32 }
    have hPEv := coreIoExec_of_slBlock4 1 2 0x068c c1MaddPushEvOps cP5 im5 []
      c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt5 hnp5 rfl
      (by dsimp only [SLBlock4Pre, c1MaddPushEvOps, Mini4Pre]; trivial)
    dsimp only [evalSLBlock4, c1MaddPushEvOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cP5] at hPEv
    rcases hPEv with ⟨hexPEv, _, _, _, _⟩
    simp only [h2_64, BitVec.zero_add,
      show (0x068c#32 + 2#32 + 2#32 : BitVec 32) = 0x0690#32 from rfl,
      show (2#32 : BitVec 32).extractLsb' 0 24 = 2#24 from rfl] at hexPEv
    let c14 : BioCoreState :=
      { cP5 with pc := 0x0690#32, regs := { cP5.regs with X10 := 2#32 } }
    have hComp : CoreIoExec 1
        (purePcs [0x066c#32, 0x066e#32, 0x0672#32] ++
          (if h.val = 1 then c1MaddPushHTr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] else []))
        (fun c im => c = c12 ∧ im = im5) (fun c im => c = c14 ∧ im = im5) := by
      simpa only [hh1, ↓reduceIte, c1MaddPushHTr, purePcs, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_assoc] using
        ((((((hexB5.trans hBrHi).trans hexPI).trans hexPB1).trans hPBr1).trans hexPB2).trans
          hPBr2).trans hexPEv
    refine hComp.conseq (fun _ _ hp => hp) ?_
    rintro c im ⟨rfl, rfl⟩
    exact ⟨hH, hJ5, hCmd5, hRa5, hld5, hnt5, hnp5, rfl, rfl, fun hF => by cases hF⟩
  · have hh0 : h.val = 0 := by have := h.isLt; omega
    have hbrT : (getSReg c13 .x14 == getSReg c13 .x0) = true := by
      dsimp only [c13, getSReg, BioRegs.get]; rw [hHiCond, hh0]; rfl
    dsimp only at hBrHi
    rw [hbrT] at hBrHi
    simp only [↓reduceIte] at hBrHi
    have hComp : CoreIoExec 1
        (purePcs [0x066c#32, 0x066e#32, 0x0672#32] ++
          (if h.val = 1 then c1MaddPushHTr hOut else []))
        (fun c im => c = c12 ∧ im = im5)
        (fun c im => c = { c13 with pc := 0x0690#32 } ∧ im = im5) := by
      simpa only [hh1, ↓reduceIte, purePcs, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_nil] using hexB5.trans hBrHi
    refine hComp.conseq (fun _ _ hp => hp) ?_
    rintro c im ⟨rfl, rfl⟩
    exact ⟨hH, hJ5, hCmd5, hRa5, hld5, hnt5, hnp5, rfl, rfl, fun hF => by cases hF⟩

private theorem c1MaddP4_exec (raVal jVal cmd : BitVec 32)
    (hOut gEff : List (BitVec 32)) (hG : gEff.length = 8) :
    CoreIoExec 1
      (purePcs [0x0690#32, 0x0694#32] ++ c1WaitEvTr 256#32 ++
       purePcs [0x0696#32, 0x0698#32, 0x069a#32, 0x069c#32] ++ feMulAFifoTr 1 gEff)
      (c1MaddState 0x0690#32 raVal jVal cmd hOut false)
      (fun c im =>
        readWords im 0x0fb0#32 8 = reduce512_8 (win4Mul16 gEff hOut) ∧
        im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = jVal ∧
        coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = raVal &&& ~~~1#32 ∧ c.regs.X1 = raVal ∧ c.regs.X2 = 0x0fb0#32) := by
  refine coreIoExec_of_forall fun c14 im5 hS => ?_
  rcases hS with ⟨hH, hJcnt5, _, hRa5, hld5, hnt14, hnp14, hpc14, h14sp, _⟩
  have h256_64 : (256 : Int64).toBitVec.setWidth 32 = 256#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h72_64 : (72 : Int64).toBitVec.setWidth 32 = 72#32 := by decide
  have hB6 := coreIoExec_of_slBlock4 1 1 0x0690 c1MaddBlk6Ops c14 im5 []
    c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt14 hnp14 hpc14
    (by dsimp only [SLBlock4Pre, c1MaddBlk6Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1MaddBlk6Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB6
  rcases hB6 with ⟨hexB6, _, _, _, _⟩
  simp only [hpc14, h256_64, BitVec.zero_add,
    show (0x0690#32 + 4#32 : BitVec 32) = 0x0694#32 from rfl] at hexB6
  let c15 : BioCoreState := { c14 with pc := 0x0694#32, regs := { c14.regs with X10 := 256#32 } }
  have hJ5 := coreIoExec_jal4_tgt 1 0x0694 .x1 (-98) 2 0x0696#32 0x0632#32 c15 im5
    c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt14 hnp14 rfl
  dsimp only [setSReg, BioRegs.set] at hJ5
  let c16 : BioCoreState := { c15 with pc := 0x0632#32, regs := { c15.regs with X1 := 0x0696#32 } }
  have hW2 :=
    c1_wait_ev_exec c16 im5 hld5 hnt14 hnp14 rfl (show (256#32 : BitVec 32) ≠ 0#32 by decide)
  have hRest : CoreIoExec 1
      (purePcs [0x0696#32, 0x0698#32, 0x069a#32, 0x069c#32] ++ feMulAFifoTr 1 gEff)
      (fun c im =>
        im = im5 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c16.regs.X1 &&& ~~~1#32 ∧ c.eventMask = c16.regs.X10 ∧
        c.regs.X1 = c16.regs.X1 ∧ c.regs.X2 = c16.regs.X2 ∧ c.regs.X10 = c16.regs.X10)
      (fun c im =>
        readWords im 0x0fb0#32 8 = reduce512_8 (win4Mul16 gEff hOut) ∧
        im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = jVal ∧
        coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = raVal &&& ~~~1#32 ∧ c.regs.X1 = raVal ∧ c.regs.X2 = 0x0fb0#32) := by
    refine coreIoExec_of_forall fun c17 im5' hS => ?_
    rcases hS with ⟨rfl, hnt17, hnp17, hpc17', _, _, h17sp', _⟩
    have hpc17 : c17.pc = 0x0696#32 := hpc17'.trans (by dsimp only [c16]; decide)
    have h17sp : c17.regs.X2 = 0x0fb0#32 := h17sp'.trans h14sp
    have hB7 := coreIoExec_of_slBlock4 1 3 0x0696 c1MaddBlk7Ops c17 im5' []
      c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt17 hnp17 hpc17 (by
        dsimp only [SLBlock4Pre, c1MaddBlk7Ops, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h17sp, h72_64]
        exact ⟨trivial, trivial, isLocalWordAddr_mk _ (by decide) (by decide), trivial⟩)
    dsimp only [evalSLBlock4, c1MaddBlk7Ops, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB7
    rcases hB7 with ⟨hexB7, _, _, _, _⟩
    simp only [hpc17, h17sp, h32_64, h72_64,
      show (0x0696#32 + 2#32 + 2#32 + 2#32 : BitVec 32) = 0x069c#32 from rfl,
      show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl,
      show (0x0fb0#32 + 72#32 : BitVec 32) = 0x0ff8#32 from rfl,
      hRa5, BitVec.zero_add] at hexB7
    let c18 : BioCoreState :=
      { c17 with
        pc := 0x069c#32
        regs := { c17.regs with X1 := raVal, X2 := 0x0fb0#32, X10 := 0x0fb0#32, X12 := 0x0fd0#32 } }
    have hJ6 := coreIoExec_jal4_tgt 1 0x069c .x0 (-1456) 2 0x069e#32 0x00ec#32 c18 im5'
      c1Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) hld5 hnt17 hnp17 rfl
    dsimp only [setSReg] at hJ6
    let c19 : BioCoreState := { c18 with pc := 0x00ec#32 }
    have ⟨cF, imF, hexMF, hYnew, hag5F, hldF, hntF, hnpF, hpcF, hfx1, hfx2, _⟩ :=
      fe_mul_a_fifo_exec_all 1 (by decide) c19 im5' gEff hOut hG hld5 hnt17 hnp17 rfl
        (by dsimp only [c19, c18]; decide) (by dsimp only [c19, c18]; decide)
        (by dsimp only [c19, c18]; decide)
        (by dsimp only [c19, c18]; decide) (by dsimp only [c19, c18]; decide)
        (by dsimp only [c19, c18]; decide) (by dsimp only [c19, c18]; decide)
        (by dsimp only [c19, c18]; decide) (by dsimp only [c19, c18]; decide)
        (by dsimp only [c19, c18]; decide) hH
    have hJcntF : imF.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = jVal := by
      rw [hag5F _ (by dsimp only [c19, c18]; right; decide)
        (by dsimp only [c19, c18]; right; decide), hJcnt5]
    have hTmp : CoreIoExec 1
        (purePcs [0x0696#32, 0x0698#32, 0x069a#32, 0x069c#32] ++ feMulAFifoTr 1 gEff)
        (fun c im => c = c17 ∧ im = im5') (fun c im => c = cF ∧ im = imF) := by
      simpa only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
        (hexB7.trans hJ6).trans hexMF
    refine hTmp.conseq (fun _ _ hp => hp) ?_
    rintro c im ⟨rfl, rfl⟩
    exact ⟨hYnew, hJcntF, hldF, hntF, hnpF, hpcF, hfx1, by simpa [c19, c18] using hfx2⟩
  simpa only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc] using ((hexB6.trans hJ5).trans hW2).trans hRest

/-- **`c1_madd` (`0x0646 -> ret`):**
Executes one 4-core mixed twisted-Edwards addition step for Core 1 (`Y` coordinate) with
`sp = 0x0fb0#32` (`0(sp) = Y`, `32(sp) = buf0`, `64(sp) = j` preserved!). -/
theorem c1_madd_exec (c0 : BioCoreState) (im0 : Imem)
    (h : Fin 2) (idx : Fin 32) (neg : Bool) (y x m0 gEff : List (BitVec 32))
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0646#32) (hsp : c0.regs.X2 = 0x0fb0#32)
    (hY : readWords im0 0x0fb0#32 8 = y)
    (hX : x.length = 8) (hM0 : m0.length = 8) (hG : gEff.length = 8) :
    let (_, _, _, yNew) := c1MaddEval h idx neg y x m0 gEff
    CoreIoExec 1 (c1MaddTr h idx neg y x m0 gEff)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        readWords im 0x0fb0#32 8 = yNew ∧
        im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c0.regs.X1 &&& ~~~1#32 ∧ c.regs.X1 = c0.regs.X1 ∧ c.regs.X2 = 0x0fb0#32) := by
  dsimp only [c1MaddTr, c1MaddEval]
  generalize hu1 : (if neg then pfSub8 x y else pfAdd8 y x) = u1
  generalize hm1 : reduce512_8 (win4Mul16 u1 (coreTblWords 1 h idx)) = m1
  generalize hhOut : (if neg then pfSub8 m0 m1 else pfAdd8 m1 m0) = hOut
  have h1 := c1MaddP1_exec c0 im0 h idx neg y x hload hnt hnp hpc hsp hY hX
  have h2 := c1MaddP2_exec h idx neg c0.regs.X1
    (im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10)) u1 m0 hM0
  have h3 := c1MaddP3_exec h idx neg c0.regs.X1
    (im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10)) hOut
  have h4 := c1MaddP4_exec c0.regs.X1
    (im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10)) (combCmdWord h idx neg) hOut gEff hG
  rw [hu1] at h1
  dsimp only at h2
  rw [hm1, hhOut] at h2
  simpa only [List.append_assoc] using ((h1.trans h2).trans h3).trans h4

private theorem c1PtDblP1_exec (c0 : BioCoreState) (im0 : Imem)
    (y : List (BitVec 32)) (y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 32) (a b : List (BitVec 32))
    (hYeq : y = [y0, y1, y2, y3, y4, y5, y6, y7])
    (hbEq : reduce512_8 (win4Mul16 y y) = b)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x06cc#32) (hsp : c0.regs.X2 = 0x0fb0#32)
    (hY : readWords im0 0x0fb0#32 8 = y) (hA : a.length = 8) :
    ∃ (c9 : BioCoreState) (im2 : Imem),
      CoreIoExec 1
        ([(0x06cc#32, .pure), (0x06ce#32, .fifoPush 3 y7), (0x06d0#32, .pure),
          (0x06d4#32, .pure), (0x06d6#32, .pure)] ++
         c1PushX19S1Tr y0 y1 y2 y3 y4 y5 y6 ++
         [(0x06d8#32, .pure), (0x06da#32, .evSet 2#24),
          (0x06dc#32, .pure), (0x06de#32, .pure), (0x06e0#32, .pure)] ++
         feSqrTr 1 ++
         purePcs [0x06e2#32, 0x06e4#32, 0x06e6#32] ++
         feAddFifoTr 0 1 b a)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c9 ∧ im = im2) ∧
      readWords im2 0x0fb0#32 8 = pfAdd8 b a ∧
      im2.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
        im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
      coreImemLoaded 1 im2 ∧ c9.trapped = false ∧ c9.pendingWb = none ∧
      c9.pc = 0x06e8#32 ∧ c9.regs.X2 = 0x0fb0#32 := by
  have hY8 : readWords im0 0x0fb0#32 8 = [y0, y1, y2, y3, y4, y5, y6, y7] := hY.trans hYeq
  have h28_64 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hm4_64 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h2_64 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have hy7 : im0.readWord ((0x0fb0#32 + 28#32 : BitVec 32).extractLsb' 2 10) = y7 :=
    readWord_of_readWords hY8 (by decide) (by decide) 7 (by decide)
  have hB1a := coreIoExec_of_slBlock4 1 3 0x06cc c1DblBlk1aOps c0 im0 []
    c1DblSg_dec.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c1DblBlk1aOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp, h28_64]
      exact ⟨isLocalWordAddr_mk _ (by decide) (by decide), trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1DblBlk1aOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB1a
  have hexB1a := hB1a.1
  simp only [hpc, hsp, h28_64, hm4_64, hy7,
    show (0x06cc#32 + 2#32 + 2#32 + 4#32 : BitVec 32) = 0x06d4#32 from rfl] at hexB1a
  let c1a : BioCoreState :=
    { c0 with
      pc := 0x06d4#32
      regs := { c0.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32 + 0xfffffffc#32, X14 := y7 } }
  have hB1b := coreIoExec_of_slBlock4 1 1 0x06d4 c1DblBlk1bOps c1a im0 []
    c1DblSgB_dec.1 hload hnt hnp rfl
    (by dsimp only [SLBlock4Pre, c1DblBlk1bOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1DblBlk1bOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c1a] at hB1b
  have hexB1b := hB1b.1
  simp only [h4_64, BitVec.zero_add,
    show (0x06d4#32 + 2#32 : BitVec 32) = 0x06d6#32 from rfl] at hexB1b
  have hexB1 := hexB1a.trans hexB1b
  let c1 : BioCoreState :=
    { c0 with
      pc := 0x06d6#32
      regs := { c0.regs with
                X2 := 0x0fb0#32, X10 := 0x0fb0#32 + 0xfffffffc#32, X11 := 4#32, X14 := y7 } }
  have hJ1 := coreIoExec_jal4_tgt 1 0x06d6 .x1 (-190) 2 0x06d8#32 0x0618#32 c1 im0
    c1DblSg_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
  dsimp only [setSReg, BioRegs.set] at hJ1
  let c2 : BioCoreState := { c1 with pc := 0x0618#32, regs := { c1.regs with X1 := 0x06d8#32 } }
  obtain ⟨c3, hP1⟩ :=
    c1_push_x19_s1_exec c2 im0 0x0fb0#32 y0 y1 y2 y3 y4 y5 y6 y7 hload hnt hnp rfl
      rfl rfl (by decide) (by decide) (by decide) hY8
  have hexP1 := hP1.1
  have hnt3 := hP1.2.1
  have hnp3 := hP1.2.2.1
  have hpc3 : c3.pc = 0x06d8#32 := hP1.2.2.2.1.trans (by dsimp only [c2, c1]; decide)
  have h3sp : c3.regs.X2 = 0x0fb0#32 := hP1.2.2.2.2.2.1
  have hB2 := coreIoExec_of_slBlock4 1 4 0x06d8 c1DblBlk2Ops c3 im0 []
    c1DblSg_dec.2.2.1 hload hnt3 hnp3 hpc3
    (by dsimp only [SLBlock4Pre, c1DblBlk2Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1DblBlk2Ops, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB2
  have hexB2 := hB2.1
  simp only [hpc3, h3sp, h2_64, h32_64, BitVec.zero_add,
    show (0x06d8#32 + 2#32 + 2#32 + 2#32 + 2#32 : BitVec 32) = 0x06e0#32 from rfl,
    show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl,
    show (2#32 : BitVec 32).extractLsb' 0 24 = 2#24 from rfl] at hexB2
  let c4 : BioCoreState :=
    { c3 with pc := 0x06e0#32, regs :=
      { c3.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32, X11 := 0x0fb0#32 } }
  have hJ2 := coreIoExec_jal4_tgt 1 0x06e0 .x1 (-1510) 2 0x06e2#32 0x00fa#32 c4 im0
    c1DblSg_dec.2.2.2.1 (by decide) (by decide) hload hnt3 hnp3 rfl
  dsimp only [setSReg, BioRegs.set] at hJ2
  let c5 : BioCoreState := { c4 with pc := 0x00fa#32, regs := { c4.regs with X1 := 0x06e2#32 } }
  obtain ⟨c6, im1, hSqr⟩ :=
    fe_sqr_exec_all 1 c5 im0 y hload hnt3 hnp3 rfl
      (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide)
      (by dsimp only [c5, c4]; decide)
      (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide)
      (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide)
      (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide)
      (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide) hY
  have hexSqr := hSqr.1
  have hB : readWords im1 0x0fd0#32 8 = b := hSqr.2.1.trans hbEq
  have hag01 := hSqr.2.2.1
  have hld1 := hSqr.2.2.2.1
  have hnt6 := hSqr.2.2.2.2.1
  have hnp6 := hSqr.2.2.2.2.2.1
  have hpc6 : c6.pc = 0x06e2#32 := hSqr.2.2.2.2.2.2.1.trans (by dsimp only [c5, c4]; decide)
  have h6sp : c6.regs.X2 = 0x0fb0#32 := hSqr.2.2.2.2.2.2.2.2.1
  have hB3 := coreIoExec_of_slBlock4 1 2 0x06e2 c1DblBlk3Ops c6 im1 []
    c1DblSg_dec.2.2.2.2.1 hld1 hnt6 hnp6 hpc6
    (by dsimp only [SLBlock4Pre, c1DblBlk3Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1DblBlk3Ops, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB3
  have hexB3 := hB3.1
  simp only [hpc6, h6sp, h32_64, BitVec.zero_add,
    show (0x06e2#32 + 2#32 + 2#32 : BitVec 32) = 0x06e6#32 from rfl,
    show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexB3
  let c7 : BioCoreState :=
    { c6 with pc := 0x06e6#32, regs :=
      { c6.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32, X11 := 0x0fd0#32 } }
  have hJ3 := coreIoExec_jal4_tgt 1 0x06e6 .x1 (-1630) 2 0x06e8#32 0x0088#32 c7 im1
    c1DblSg_dec.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt6 hnp6 rfl
  dsimp only [setSReg, BioRegs.set] at hJ3
  let c8 : BioCoreState := { c7 with pc := 0x0088#32, regs := { c7.regs with X1 := 0x06e8#32 } }
  obtain ⟨c9, im2, hAdd⟩ :=
    fe_add_fifo_exec 1 (.inr rfl) c8 im1 b a hld1 hnt6 hnp6 rfl
      (by dsimp only [c8, c7]; decide) (by dsimp only [c8, c7]; decide)
      (by dsimp only [c8, c7]; decide) (by dsimp only [c8, c7]; decide)
      (by dsimp only [c8, c7]; decide) (by dsimp only [c8, c7]; decide) hB hA
  have hexAdd : CoreIoExec 1 (feAddFifoTr 0 1 b a) (fun c im => c = c8 ∧ im = im1)
      (fun c im => c = c9 ∧ im = im2) := hAdd.1
  have hHp : readWords im2 0x0fb0#32 8 = pfAdd8 b a := hAdd.2.1
  have hag12 := hAdd.2.2.1
  have hld2 := hAdd.2.2.2.1
  have hnt9 := hAdd.2.2.2.2.1
  have hnp9 := hAdd.2.2.2.2.2.1
  have hpc9 : c9.pc = 0x06e8#32 := hAdd.2.2.2.2.2.2.1.trans (by dsimp only [c8, c7]; decide)
  have h9sp : c9.regs.X2 = 0x0fb0#32 := hAdd.2.2.2.2.2.2.2.2.1
  have hJcnt : im2.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hag12 _ (.inr (by dsimp only [c8, c7]; decide)),
      hag01 _ (by dsimp only [c5, c4]; right; decide) (by dsimp only [c5, c4]; right; decide)]
  have hComp : CoreIoExec 1
      ([(0x06cc#32, .pure), (0x06ce#32, .fifoPush 3 y7), (0x06d0#32, .pure),
        (0x06d4#32, .pure), (0x06d6#32, .pure)] ++
       c1PushX19S1Tr y0 y1 y2 y3 y4 y5 y6 ++
       [(0x06d8#32, .pure), (0x06da#32, .evSet 2#24),
        (0x06dc#32, .pure), (0x06de#32, .pure), (0x06e0#32, .pure)] ++
       feSqrTr 1 ++ purePcs [0x06e2#32, 0x06e4#32, 0x06e6#32] ++ feAddFifoTr 0 1 b a)
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = c9 ∧ im = im2) := by
    simpa only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc] using
      (((((((hexB1.trans hJ1).trans hexP1).trans hexB2).trans hJ2).trans hexSqr).trans
        hexB3).trans hJ3).trans hexAdd
  exact ⟨c9, im2, hComp, hHp, hJcnt, hld2, hnt9, hnp9, hpc9, h9sp⟩

private theorem c1PtDblP2_exec (c9 : BioCoreState) (im2 : Imem)
    (h' : List (BitVec 32)) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 32) (gNeg : List (BitVec 32))
    (hHeq : h' = [h0, h1, h2, h3, h4, h5, h6, h7])
    (hld2 : coreImemLoaded 1 im2) (hnt9 : c9.trapped = false) (hnp9 : c9.pendingWb = none)
    (hpc9 : c9.pc = 0x06e8#32) (h9sp : c9.regs.X2 = 0x0fb0#32)
    (hHp : readWords im2 0x0fb0#32 8 = h') (hG : gNeg.length = 8) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 1
        (purePcs [0x06e8#32, 0x06ea#32] ++ c1PopX17Tr gNeg ++
         [(0x06ec#32, .pure), (0x06ee#32, .evSet 4#24),
          (0x06f0#32, .pure), (0x06f2#32, .fifoPush 3 h7), (0x06f4#32, .pure),
          (0x06f8#32, .pure), (0x06fa#32, .pure)] ++
         c1PushX19S1Tr h0 h1 h2 h3 h4 h5 h6 ++
         purePcs [0x06fc#32, 0x06fe#32, 0x0700#32, 0x0702#32] ++ feMulTr 1)
        (fun c im => c = c9 ∧ im = im2) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF 0x0fb0#32 8 = reduce512_8 (win4Mul16 gNeg h') ∧
      imF.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
        im2.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
      coreImemLoaded 1 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = 0x0704#32 ∧ cF.regs.X2 = 0x0fb0#32 := by
  have h28_64 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hm4_64 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have hB4 := coreIoExec_of_slBlock4 1 1 0x06e8 c1DblBlk4Ops c9 im2 []
    c1DblSg_dec.2.2.2.2.2.2.1 hld2 hnt9 hnp9 hpc9
    (by dsimp only [SLBlock4Pre, c1DblBlk4Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1DblBlk4Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB4
  have hexB4 := hB4.1
  simp only [hpc9, h9sp, h32_64,
    show (0x06e8#32 + 2#32 : BitVec 32) = 0x06ea#32 from rfl,
    show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexB4
  let c10 : BioCoreState :=
    { c9 with pc := 0x06ea#32, regs := { c9.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32 } }
  have hJ4 := coreIoExec_jal4_tgt 1 0x06ea .x1 (-1764) 2 0x06ec#32 0x0006#32 c10 im2
    c1DblSg_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt9 hnp9 rfl
  dsimp only [setSReg, BioRegs.set] at hJ4
  let c11 : BioCoreState := { c10 with pc := 0x0006#32, regs := { c10.regs with X1 := 0x06ec#32 } }
  obtain ⟨c12, im3, hPop⟩ :=
    c1_pop_x17_exec c11 im2 gNeg hG hld2 hnt9 hnp9 rfl
      (by dsimp only [c11, c10]; decide) (by dsimp only [c11, c10]; decide)
      (by dsimp only [c11, c10]; decide)
  have hexPop := hPop.1
  have hGneg : readWords im3 0x0fd0#32 8 = gNeg := hPop.2.1
  have hag23 := hPop.2.2.1
  have hld3 := hPop.2.2.2.1
  have hnt12 := hPop.2.2.2.2.1
  have hnp12 := hPop.2.2.2.2.2.1
  have hpc12 : c12.pc = 0x06ec#32 := hPop.2.2.2.2.2.2.1.trans (by dsimp only [c11, c10]; decide)
  have h12sp : c12.regs.X2 = 0x0fb0#32 := hPop.2.2.2.2.2.2.2.2.1
  have hHp3 : readWords im3 0x0fb0#32 8 = h' := by
    rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide)
      (by dsimp only [c11, c10]; decide)]
    exact hHp
  have hHp3_8 : readWords im3 0x0fb0#32 8 = [h0, h1, h2, h3, h4, h5, h6, h7] := hHp3.trans hHeq
  have hh7 : im3.readWord ((0x0fb0#32 + 28#32 : BitVec 32).extractLsb' 2 10) = h7 :=
    readWord_of_readWords hHp3_8 (by decide) (by decide) 7 (by decide)
  have hEv2 := coreIoExec_of_slBlock4 1 2 0x06ec c1DblEv2Ops c12 im3 []
    c1DblSgB_dec.2.2.2 hld3 hnt12 hnp12 hpc12
    (by dsimp only [SLBlock4Pre, c1DblEv2Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1DblEv2Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEv2
  have hexEv2 := hEv2.1
  simp only [hpc12, h12sp, h4_64, BitVec.zero_add,
    show (0x06ec#32 + 2#32 + 2#32 : BitVec 32) = 0x06f0#32 from rfl,
    show (4#32 : BitVec 32).extractLsb' 0 24 = 4#24 from rfl] at hexEv2
  let c12b : BioCoreState :=
    { c12 with pc := 0x06f0#32, regs := { c12.regs with X2 := 0x0fb0#32, X10 := 4#32 } }
  have hB5a := coreIoExec_of_slBlock4 1 3 0x06f0 c1DblBlk5aOps c12b im3 []
    c1DblSg_dec.2.2.2.2.2.2.2.2.1 hld3 hnt12 hnp12 rfl (by
      dsimp only [SLBlock4Pre, c1DblBlk5aOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c12b]
      rw [h28_64]
      exact ⟨isLocalWordAddr_mk _ (by decide) (by decide), trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1DblBlk5aOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c12b] at hB5a
  have hexB5a := hB5a.1
  simp only [h28_64, hm4_64, hh7,
    show (0x06f0#32 + 2#32 + 2#32 + 4#32 : BitVec 32) = 0x06f8#32 from rfl] at hexB5a
  let c13a : BioCoreState :=
    { c12 with
      pc := 0x06f8#32
      regs := { c12.regs with
        X2 := 0x0fb0#32, X10 := 0x0fb0#32 + 0xfffffffc#32, X14 := h7 } }
  have hB5b := coreIoExec_of_slBlock4 1 1 0x06f8 c1DblBlk5bOps c13a im3 []
    c1DblSgB_dec.2.1 hld3 hnt12 hnp12 rfl
    (by dsimp only [SLBlock4Pre, c1DblBlk5bOps, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1DblBlk5bOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c13a] at hB5b
  have hexB5b := hB5b.1
  simp only [h4_64, BitVec.zero_add,
    show (0x06f8#32 + 2#32 : BitVec 32) = 0x06fa#32 from rfl] at hexB5b
  have hexB5 := (hexEv2.trans hexB5a).trans hexB5b
  let c13 : BioCoreState :=
    { c12 with
      pc := 0x06fa#32
      regs := { c12.regs with
        X2 := 0x0fb0#32, X10 := 0x0fb0#32 + 0xfffffffc#32, X11 := 4#32, X14 := h7 } }
  have hJ5 := coreIoExec_jal4_tgt 1 0x06fa .x1 (-226) 2 0x06fc#32 0x0618#32 c13 im3
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt12 hnp12 rfl
  dsimp only [setSReg, BioRegs.set] at hJ5
  let c14 : BioCoreState := { c13 with pc := 0x0618#32, regs := { c13.regs with X1 := 0x06fc#32 } }
  obtain ⟨c15, hP2⟩ :=
    c1_push_x19_s1_exec c14 im3 0x0fb0#32 h0 h1 h2 h3 h4 h5 h6 h7 hld3 hnt12 hnp12 rfl
      rfl rfl (by decide) (by decide) (by decide) hHp3_8
  have hexP2 := hP2.1
  have hnt15 := hP2.2.1
  have hnp15 := hP2.2.2.1
  have hpc15 : c15.pc = 0x06fc#32 := hP2.2.2.2.1.trans (by dsimp only [c14, c13]; decide)
  have h15sp : c15.regs.X2 = 0x0fb0#32 := hP2.2.2.2.2.2.1
  have hB6 := coreIoExec_of_slBlock4 1 3 0x06fc c1DblBlk6Ops c15 im3 []
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.1 hld3 hnt15 hnp15 hpc15
    (by dsimp only [SLBlock4Pre, c1DblBlk6Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1DblBlk6Ops, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB6
  have hexB6 := hB6.1
  simp only [hpc15, h15sp, h32_64, BitVec.zero_add,
    show (0x06fc#32 + 2#32 + 2#32 + 2#32 : BitVec 32) = 0x0702#32 from rfl,
    show (0x0fb0#32 + 32#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexB6
  let c16 : BioCoreState :=
    { c15 with
      pc := 0x0702#32
      regs := { c15.regs with
                X2 := 0x0fb0#32, X10 := 0x0fb0#32, X11 := 0x0fd0#32, X12 := 0x0fb0#32 } }
  have hJ6 := coreIoExec_jal4_tgt 1 0x0702 .x1 (-1542) 2 0x0704#32 0x00fc#32 c16 im3
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt15 hnp15 rfl
  dsimp only [setSReg, BioRegs.set] at hJ6
  let c17 : BioCoreState := { c16 with pc := 0x00fc#32, regs := { c16.regs with X1 := 0x0704#32 } }
  obtain ⟨cF, imF, hMul⟩ :=
    fe_mul_exec_all 1 c17 im3 gNeg h' hld3 hnt15 hnp15 rfl
      (by dsimp only [c17, c16]; decide) (by dsimp only [c17, c16]; decide)
      (by dsimp only [c17, c16]; decide)
      (by dsimp only [c17, c16]; decide) (by dsimp only [c17, c16]; decide)
      (by dsimp only [c17, c16]; decide) (by dsimp only [c17, c16]; decide)
      (by dsimp only [c17, c16]; decide) (by dsimp only [c17, c16]; decide)
      (by dsimp only [c17, c16]; decide) (by dsimp only [c17, c16]; decide)
      (by dsimp only [c17, c16]; decide) (by dsimp only [c17, c16]; decide)
      (by dsimp only [c17, c16]; decide) hGneg hHp3
  have hexMul := hMul.1
  have hYnew : readWords imF 0x0fb0#32 8 = reduce512_8 (win4Mul16 gNeg h') := hMul.2.1
  have hag3F := hMul.2.2.1
  have hldF := hMul.2.2.2.1
  have hntF := hMul.2.2.2.2.1
  have hnpF := hMul.2.2.2.2.2.1
  have hpcF : cF.pc = 0x0704#32 := hMul.2.2.2.2.2.2.1.trans (by dsimp only [c17, c16]; decide)
  have hFsp : cF.regs.X2 = 0x0fb0#32 := hMul.2.2.2.2.2.2.2.2.1
  have hJcnt : imF.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      im2.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hag3F _ (by dsimp only [c17, c16]; right; decide) (by dsimp only [c17, c16]; right; decide),
      hag23 _ (.inr (by dsimp only [c11, c10]; decide))]
  have hComp : CoreIoExec 1
      (purePcs [0x06e8#32, 0x06ea#32] ++ c1PopX17Tr gNeg ++
       [(0x06ec#32, .pure), (0x06ee#32, .evSet 4#24),
        (0x06f0#32, .pure), (0x06f2#32, .fifoPush 3 h7), (0x06f4#32, .pure),
        (0x06f8#32, .pure), (0x06fa#32, .pure)] ++
       c1PushX19S1Tr h0 h1 h2 h3 h4 h5 h6 ++
       purePcs [0x06fc#32, 0x06fe#32, 0x0700#32, 0x0702#32] ++ feMulTr 1)
      (fun c im => c = c9 ∧ im = im2) (fun c im => c = cF ∧ im = imF) := by
    simpa only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc] using
      ((((((hexB4.trans hJ4).trans hexPop).trans hexB5).trans hJ5).trans hexP2).trans hexB6).trans
        (hJ6.trans hexMul)
  exact ⟨cF, imF, hComp, hYnew, hJcnt, hldF, hntF, hnpF, hpcF, hFsp⟩

/-- **Core 1 `pt_dbl` body (`0x06cc -> 0x0704`):**
Executes Core 1's projective-negation doubling (`B = Y^2`, `H' = B + A`, `Y_new = G_neg * H'`),
preserving `sp = 0x0fb0#32` and the loop counter at `64(sp) = 0x0ff0#32`. -/
theorem c1_pt_dbl_exec (c0 : BioCoreState) (im0 : Imem) (y a gNeg : List (BitVec 32))
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x06cc#32) (hsp : c0.regs.X2 = 0x0fb0#32)
    (hY : readWords im0 0x0fb0#32 8 = y)
    (hA : a.length = 8) (hG : gNeg.length = 8) :
    let (_, _, yNew) := c1PtDblEval y a gNeg
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (c1PtDblTr y a gNeg)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 0x0fb0#32 8 = yNew ∧
      im1.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
        im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0704#32 ∧ c1.regs.X2 = 0x0fb0#32 := by
  have hYlen : y.length = 8 := by rw [← hY, readWords_length]
  have ⟨y0, y1, y2, y3, y4, y5, y6, y7, hYeq⟩ :
      ∃ y0 y1 y2 y3 y4 y5 y6 y7, y = [y0, y1, y2, y3, y4, y5, y6, y7] := by
    rcases y with _ | ⟨y0,
      _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hYlen
    exact ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩
  dsimp only [c1PtDblTr, c1PtDblEval]
  generalize hbEq : reduce512_8 (win4Mul16 y y) = b
  generalize hhEq : pfAdd8 b a = h'
  obtain ⟨c9, im2, hP1⟩ :=
    c1PtDblP1_exec c0 im0 y y0 y1 y2 y3 y4 y5 y6 y7 a b hYeq hbEq hload hnt hnp hpc hsp hY hA
  have hHp : readWords im2 0x0fb0#32 8 = h' := hP1.2.1.trans hhEq
  have hHlen : h'.length = 8 := by rw [← hHp, readWords_length]
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, hHeq⟩ :
      ∃ h0 h1 h2 h3 h4 h5 h6 h7, h' = [h0, h1, h2, h3, h4, h5, h6, h7] := by
    rcases h' with _ | ⟨h0,
      _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hHlen
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  obtain ⟨cF, imF, hP2⟩ :=
    c1PtDblP2_exec c9 im2 h' h0 h1 h2 h3 h4 h5 h6 h7 gNeg hHeq
      hP1.2.2.2.1 hP1.2.2.2.2.1 hP1.2.2.2.2.2.1 hP1.2.2.2.2.2.2.1 hP1.2.2.2.2.2.2.2 hHp hG
  have hFull := hP1.1.trans hP2.1
  refine ⟨cF, imF, ?_, hP2.2.1, hP2.2.2.1.trans hP1.2.2.1,
    hP2.2.2.2.1, hP2.2.2.2.2.1, hP2.2.2.2.2.2.1, hP2.2.2.2.2.2.2.1, hP2.2.2.2.2.2.2.2⟩
  clear hY hYlen hbEq hhEq hHp hHlen hP1 hP2
  subst hYeq hHeq
  simpa only [List.append_assoc] using hFull

private theorem c1SgPushLoop_exec :
    ∀ (xs : List (BitVec 32)) (c0 : BioCoreState) (im0 : Imem) (ptr : BitVec 32),
      xs ≠ [] →
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = 0x073e#32 → c0.regs.X10 = ptr → c0.regs.X11 = BitVec.ofNat 32 xs.length →
      ptr.toNat + 4 * xs.length ≤ 0x1000 → ptr.toNat % 4 = 0 →
      readWords im0 ptr xs.length = xs →
      ∃ c1 : BioCoreState,
        CoreIoExec 1
          ((xs.map fun w =>
            [(0x073e#32, .pure), (0x0740#32, .fifoPush 0 w),
             (0x0742#32, .pure), (0x0744#32, .pure), (0x0746#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0748#32 ∧
        c1.regs.X2 = c0.regs.X2
  | [], _, _, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | w :: rest, c0, im0, ptr, _, hld, hnt, hnp, hpc, hx10, hx11, hhi, hal, hread => by
    simp only [List.length_cons] at hhi
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hr0 : im0.readWord (ptr.extractLsb' 2 10) = w := by
      have h := readWord_of_readWords hread (by simp; omega) hal 0 (by simp)
      simpa [BitVec.add_zero] using h
    have hB := coreIoExec_of_slBlock4 1 4 0x073e c1SgPushBodyOps c0 im0 []
      c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c1SgPushBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [hx10, h0_64, BitVec.add_zero]
        exact ⟨⟨by omega, hal⟩, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1SgPushBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hexB, _, _, _, _⟩
    have hx11' : c0.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 rest.length := by
      rw [hx11, List.length_cons]
      exact bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega)
    simp only [hpc, hx10, h0_64, h4_64, hm1_64, BitVec.add_zero, hr0, hx11'] at hexB
    let cA : BioCoreState :=
      { c0 with
        pc := 0x0746#32
        regs := { c0.regs with X10 := ptr + 4#32, X11 := BitVec.ofNat 32 rest.length, X14 := w } }
    have hBr := coreIoExec_branch4_tgt 1 0x0746 1 .x11 .x0 (-8) 2 0x073e#32 0x0748#32
      cA im0 c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      hld hnt hnp rfl
    cases rest with
    | nil =>
      have hcond : (getSReg cA .x11 != getSReg cA .x0) = false := rfl
      dsimp only at hBr
      rw [hcond] at hBr
      simp only [Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ cA with pc := 0x0748#32 }, ?_, hnt, hnp, rfl, rfl⟩
      simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.cons_append, List.nil_append] using hexB.trans hBr
    | cons w2 rest2 =>
      simp only [List.length_cons] at hhi
      have hlt32 : rest2.length + 1 < 2 ^ 32 := by omega
      have hne0 : (getSReg cA .x11 != getSReg cA .x0) = true := by
        dsimp only [cA, getSReg, BioRegs.get]
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt hlt32] at ht
        omega
      dsimp only at hBr
      rw [hne0] at hBr
      simp only [↓reduceIte] at hBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := bv32_add_k_toNat ptr 4 (by omega)
      have hreadR : readWords im0 (ptr + 4#32) (w2 :: rest2).length = w2 :: rest2 := by
        simp only [List.length_cons, readWords] at hread
        exact (List.cons.inj hread).2
      have ⟨cF, hexR, hntF, hnpF, hpcF, hfx2⟩ :=
        c1SgPushLoop_exec (w2 :: rest2) { cA with pc := 0x073e#32 } im0 (ptr + 4#32)
          (List.cons_ne_nil _ _) hld hnt hnp rfl rfl rfl (by simp; omega) (by omega) hreadR
      refine ⟨cF, ?_, hntF, hnpF, hpcF, hfx2⟩
      simpa [List.append_assoc] using (hexB.trans hBr).trans hexR

/-- **Core 1 Phase 4 SafeGCD loop iteration (`0x072a..0x074e`):**
With `sp = 0x0f90#32` (`0(sp)=e`, `32(sp)=Y`, `64(sp)=d`, `96(sp)=remIter ≥ 1`), pops `u, v`,
updates `e' = sgUpdateDeBv u v d e` in-place, pops `dNext -> 64(sp)`, pushes `e' -> x16`,
decrements `96(sp)`, and branches to `0x072a` if `remIter > 1` else falls through to `0x0750`.
Preserves `Y` at `32(sp) = 0x0fb0#32` completely! -/
theorem c1_sg_iter_exec (c0 : BioCoreState) (im0 : Imem)
    (u v : BitVec 32) (d e dNext : List (BitVec 32)) (remIter : Nat)
    (hrem1 : 1 ≤ remIter) (hremHi : remIter ≤ 19)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x072a#32) (hsp : c0.regs.X2 = 0x0f90#32)
    (hE : readWords im0 0x0f90#32 8 = e) (hD : readWords im0 0x0fd0#32 8 = d)
    (hDN : dNext.length = 8)
    (hCnt : im0.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 remIter) :
    let e' := sgUpdateDeBv u v d e
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (c1SgIterTr u v d e dNext)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 0x0f90#32 8 = e' ∧
      readWords im1 0x0fb0#32 8 = readWords im0 0x0fb0#32 8 ∧
      readWords im1 0x0fd0#32 8 = dNext ∧
      im1.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 (remIter - 1) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if remIter = 1 then 0x0750#32 else 0x072a#32) ∧ c1.regs.X2 = 0x0f90#32 := by
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h96_64 : (96 : Int64).toBitVec.setWidth 32 = 96#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  -- 1. pop u -> s0, v -> s1; a0=sp, a1=sp+64, a2=sp; jal sg_update_de
  have hB1 := coreIoExec_of_slBlock4 1 5 0x072a c1SgBlk1Ops c0 im0 [u, v]
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c1SgBlk1Ops, Mini4Pre, execMini4, List.tail_cons]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SgBlk1Ops, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB1
  have hexB1 := hB1.1
  simp only [hpc, hsp, h64_64, BitVec.zero_add,
    show (0x072a#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 : BitVec 32) = 0x0734#32 from rfl,
    show (0x0f90#32 + 64#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexB1
  let c1 : BioCoreState :=
    { c0 with
      pc := 0x0734#32
      regs := { c0.regs with
        X2 := 0x0f90#32, X8 := u, X9 := v, X10 := 0x0f90#32, X11 := 0x0fd0#32, X12 := 0x0f90#32 } }
  have hJ1 := coreIoExec_jal4_tgt 1 0x0734 .x1 (-428) 2 0x0736#32 0x0588#32 c1 im0
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
  dsimp only [setSReg, BioRegs.set] at hJ1
  let c2 : BioCoreState := { c1 with pc := 0x0588#32, regs := { c1.regs with X1 := 0x0736#32 } }
  obtain ⟨c3, im1, hSg⟩ :=
    sg_update_de_exec 1 (.inr rfl) c2 im0 d e hload hnt hnp rfl
      (by dsimp only [c2, c1]; decide) (by dsimp only [c2, c1]; decide)
      (by dsimp only [c2, c1]; decide) (by dsimp only [c2, c1]; decide)
      (by dsimp only [c2, c1]; decide) (by dsimp only [c2, c1]; decide)
      (by dsimp only [c2, c1]; decide) (by dsimp only [c2, c1]; decide)
      (by dsimp only [c2, c1]; decide) hD hE
  have hexSg := hSg.1
  have hE' : readWords im1 0x0f90#32 8 = sgUpdateDeBv u v d e := hSg.2.1
  have hag01 := hSg.2.2.1
  have hld1 := hSg.2.2.2.1
  have hnt3 := hSg.2.2.2.2.1
  have hnp3 := hSg.2.2.2.2.2.1
  have hpc3 : c3.pc = 0x0736#32 := hSg.2.2.2.2.2.2.1.trans (by dsimp only [c2, c1]; decide)
  have h3sp : c3.regs.X2 = 0x0f90#32 := hSg.2.2.2.2.2.2.2.2.1
  -- 2. a0=sp+64; jal c1_pop_x17 -> dNext at 0x0fd0
  have hB2 := coreIoExec_of_slBlock4 1 1 0x0736 c1SgBlk2Ops c3 im1 []
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld1 hnt3 hnp3 hpc3
    (by dsimp only [SLBlock4Pre, c1SgBlk2Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1SgBlk2Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB2
  have hexB2 := hB2.1
  simp only [hpc3, h3sp, h64_64,
    show (0x0736#32 + 2#32 : BitVec 32) = 0x0738#32 from rfl,
    show (0x0f90#32 + 64#32 : BitVec 32) = 0x0fd0#32 from rfl] at hexB2
  let c4 : BioCoreState :=
    { c3 with pc := 0x0738#32, regs := { c3.regs with X2 := 0x0f90#32, X10 := 0x0fd0#32 } }
  have hJ2 := coreIoExec_jal4_tgt 1 0x0738 .x1 (-1842) 2 0x073a#32 0x0006#32 c4 im1
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt3 hnp3 rfl
  dsimp only [setSReg, BioRegs.set] at hJ2
  let c5 : BioCoreState := { c4 with pc := 0x0006#32, regs := { c4.regs with X1 := 0x073a#32 } }
  obtain ⟨c6, im2, hPop⟩ :=
    c1_pop_x17_exec c5 im1 dNext hDN hld1 hnt3 hnp3 rfl
      (by dsimp only [c5, c4]; decide) (by dsimp only [c5, c4]; decide)
      (by dsimp only [c5, c4]; decide)
  have hexPop := hPop.1
  have hDn2 : readWords im2 0x0fd0#32 8 = dNext := hPop.2.1
  have hag12 := hPop.2.2.1
  have hld2 := hPop.2.2.2.1
  have hnt6 := hPop.2.2.2.2.1
  have hnp6 := hPop.2.2.2.2.2.1
  have hpc6 : c6.pc = 0x073a#32 := hPop.2.2.2.2.2.2.1.trans (by dsimp only [c5, c4]; decide)
  have h6sp : c6.regs.X2 = 0x0f90#32 := hPop.2.2.2.2.2.2.2.2.1
  -- 3. a0=sp; li a1, 8; loop pushing e' -> x16
  have hE'2 : readWords im2 0x0f90#32 8 = sgUpdateDeBv u v d e := by
    rw [readWords_eq_of_agreeOutside hag12 (by decide) (by decide)
      (by dsimp only [c5, c4]; decide)]
    exact hE'
  have hE'len : (sgUpdateDeBv u v d e).length = 8 := by rw [← hE'2, readWords_length]
  have hB3 := coreIoExec_of_slBlock4 1 2 0x073a c1SgBlk3Ops c6 im2 []
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt6 hnp6 hpc6
    (by dsimp only [SLBlock4Pre, c1SgBlk3Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, c1SgBlk3Ops, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB3
  have hexB3 := hB3.1
  simp only [hpc6, h6sp, h8_64, BitVec.zero_add,
    show (0x073a#32 + 2#32 + 2#32 : BitVec 32) = 0x073e#32 from rfl] at hexB3
  let c7 : BioCoreState :=
    { c6 with pc := 0x073e#32, regs :=
      { c6.regs with X2 := 0x0f90#32, X10 := 0x0f90#32, X11 := 8#32 } }
  have hE'ne : sgUpdateDeBv u v d e ≠ [] := by intro h; rw [h] at hE'len; cases hE'len
  obtain ⟨c8, hPush⟩ :=
    c1SgPushLoop_exec (sgUpdateDeBv u v d e) c7 im2 0x0f90#32 hE'ne hld2 hnt6 hnp6 rfl rfl
      (by simp [c7, hE'len]) (by rw [hE'len]; decide) (by decide) (by simpa [hE'len] using hE'2)
  have hexPush := hPush.1
  have hnt8 := hPush.2.1
  have hnp8 := hPush.2.2.1
  have hpc8 := hPush.2.2.2.1
  have h8sp : c8.regs.X2 = 0x0f90#32 := hPush.2.2.2.2
  -- 4. lw a0, 96(sp); addi a0, a0, -1; sw a0, 96(sp); bnez a0, 0x072a
  have hCnt2 : im2.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 remIter :=
    by
    rw [hag12 _ (.inr (by dsimp only [c5, c4]; decide)),
      hag01 _ (.inr (by dsimp only [c2, c1]; decide)), hCnt]
  have hDec1 := coreIoExec_of_slBlock4 1 2 0x0748 c1SgDec1Ops c8 im2 []
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt8 hnp8 hpc8 (by
      dsimp only [SLBlock4Pre, c1SgDec1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h8sp, h96_64]
      exact ⟨isLocalWordAddr_mk _ (by decide) (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SgDec1Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hDec1
  have hexDec1 := hDec1.1
  have hSub1 : BitVec.ofNat 32 remIter + 0xffffffff#32 = BitVec.ofNat 32 (remIter - 1) :=
    bv32_ofNat_sub1 remIter hrem1 (by omega)
  simp only [hpc8, h8sp, h96_64, hm1_64,
    show (0x0748#32 + 2#32 + 2#32 : BitVec 32) = 0x074c#32 from rfl,
    show (0x0f90#32 + 96#32 : BitVec 32) = 0x0ff0#32 from rfl,
    hCnt2, hSub1] at hexDec1
  let c8d : BioCoreState :=
    { c8 with
      pc := 0x074c#32
      regs := { c8.regs with X2 := 0x0f90#32, X10 := BitVec.ofNat 32 (remIter - 1) } }
  have hDec2 := coreIoExec_of_slBlock4 1 1 0x074c c1SgDec2Ops c8d im2 []
    c1DblSgB_dec.2.2.1 hld2 hnt8 hnp8 rfl (by
      dsimp only [SLBlock4Pre, c1SgDec2Ops, Mini4Pre, execMini4, getSReg, BioRegs.get, c8d]
      rw [h96_64]
      exact ⟨isCoreStackAddr_1 _ (by decide) (by decide) (by decide), trivial⟩)
  dsimp only [evalSLBlock4, c1SgDec2Ops, execMini4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c8d] at hDec2
  have hexDec2 := hDec2.1
  have hld3 := hDec2.2.1
  simp only [h96_64,
    show (0x074c#32 + 2#32 : BitVec 32) = 0x074e#32 from rfl,
    show (0x0f90#32 + 96#32 : BitVec 32) = 0x0ff0#32 from rfl] at hexDec2
  have hexDec := hexDec1.trans hexDec2
  let im3 : Imem :=
    im2.writeWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) (BitVec.ofNat 32 (remIter - 1))
  have hld3' : coreImemLoaded 1 im3 := by
    rw [h96_64, show (0x0f90#32 + 96#32 : BitVec 32) = 0x0ff0#32 from rfl] at hld3
    exact hld3
  let c9 : BioCoreState :=
    { c8 with
      pc := 0x074e#32
      regs := { c8.regs with X2 := 0x0f90#32, X10 := BitVec.ofNat 32 (remIter - 1) } }
  have hBr := coreIoExec_branch4_tgt 1 0x074e 1 .x10 .x0 (-36) 2 0x072a#32 0x0750#32 c9 im3
    c1DblSg_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide)
    hld3' hnt8 hnp8 rfl
  dsimp only at hBr
  have hag23 : imemAgreeOutside im2 im3 (0x0ff0 / 4) (0x0ff4 / 4) :=
    writeWord_agreeOutside_single im2 0x0ff0#32 _ (by decide) (by decide) (Nat.le_refl _) (by
      decide)
  have hE'3 : readWords im3 0x0f90#32 8 = sgUpdateDeBv u v d e := by
    rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (by decide)]; exact hE'2
  have hY3 : readWords im3 0x0fb0#32 8 = readWords im0 0x0fb0#32 8 := by
    rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag12 (by decide) (by decide) (by dsimp only [c5, c4]; decide),
      readWords_eq_of_agreeOutside hag01 (by decide) (by decide) (by dsimp only [c2, c1]; decide)]
  have hDn3 : readWords im3 0x0fd0#32 8 = dNext := by
    rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (by decide)]; exact hDn2
  have hCnt3 : im3.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
    BitVec.ofNat 32 (remIter - 1) := by
    simp [im3, readWord_writeWord_ite]
  have hPcEq : (if (getSReg c9 .x10 != getSReg c9 .x0) then 0x072a#32 else 0x0750#32) =
      (if remIter = 1 then 0x0750#32 else 0x072a#32) := by
    dsimp only [c9, getSReg, BioRegs.get]
    by_cases h1 : remIter = 1
    · subst h1; rfl
    · have hlt32 : remIter - 1 < 2 ^ 32 := by omega
      have hne : (BitVec.ofNat 32 (remIter - 1) != 0#32) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at ht
        omega
      simp [h1, hne]
  have hFull :=
    (((((((hexB1.trans hJ1).trans hexSg).trans hexB2).trans hJ2).trans hexPop).trans hexB3).trans
      hexPush).trans (hexDec.trans hBr)
  have hFull' : CoreIoExec 1 (c1SgIterTr u v d e dNext)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        c = { c9 with pc := if (getSReg c9 .x10 != getSReg c9 .x0) then 0x072a#32 else 0x0750#32 } ∧
        im = im3) := by
    simpa only [c1SgIterTr, purePcs, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc] using hFull
  exact ⟨{ c9 with pc := if (getSReg c9 .x10 != getSReg c9 .x0) then 0x072a#32 else 0x0750#32 },
    im3, hFull', hE'3, hY3, hDn3, hCnt3, hld3', hnt8, hnp8, hPcEq, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
