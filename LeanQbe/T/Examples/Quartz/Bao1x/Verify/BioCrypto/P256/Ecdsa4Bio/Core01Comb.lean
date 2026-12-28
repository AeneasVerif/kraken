/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01PointOps
import Kraken.RISCV.Regs
import Kraken.SeparationTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 Phase 1 Comb Engine (`Ecdsa4Bio.Core01Comb`)

Verifies the entire Phase 1 Signed 2×4 Comb engine **ONCE** for both `p256_4core_c0` and
`p256_4core_c1`:
1. `byteStepCT_bge_step` (signed `≥` branch for `.Lc4_loop`).
2. `CombTblAt tbl entries`: 8-entry 16-word precomputed comb table predicate with `O(1)` focus.
3. Exact `.rodata` bytecode tables `bcDblOps`, `bcMmaddOps`, `bcXyzzAddOps`, `bcE8C0POps`,
   `bcE8C0QOps`, `bcE8C0XOps` and `xyzzMaddBcOps`.
4. `c01_sl_xyzz_madd_io` (`c0: 0x0736`, `c1: 0x07fa`): all 17 XYZZ mixed-add field ops.
5. `c01_comb4c_madd_step_io` (`c0: 0x071c`, `c1: 0x07e0`): `comb4c_extract` + `lut8_cneg` +
   `sl_xyzz_madd`.
6. `c01_comb_run_4c_io` (`c0: 0x089c..0x0906`, `c1: 0x08da..0x944`): full `COMB_RUN_4C` macro
   (Step 0 `mmadd` + 7 iterations of `bc_dbl` + 2× `comb4c_madd_step`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. `BGE` Stepping Rule & 8-Entry Comb Table Predicate (`CombTblAt`) -/

/-- Exact 1-step `BGE` (signed `≥` branch) rule for `byteStepCT`. -/
theorem byteStepCT_bge_step {img : ByteArray} {base : BitVec 32}
    {off sz tgtOff : Nat} {rs1 rs2 : Reg} {imm : Int64}
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32} {tr : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.BGE rs1 rs2 (.int64 imm)⟩))
    (htgt : base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hTaken : (rf.get rs1).slt (rf.get rs2) = false →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨⟨rf, dm, csrs⟩, pcAt base tgtOff⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch true]⟩)
    (hFall : (rf.get rs1).slt (rf.get rs2) = true →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨⟨rf, dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch false]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff := by
    rw [← htgt]
    unfold pcAt
    generalize base + BitVec.ofNat 32 off = a
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]
    have hdiv : 2 ^ 32 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, Nat.mod_eq_of_lt ha]
  refine byteStepCT_fetch_step hfd ?_
  kstep_clean_norm
  simp only [↓reduceIte, pcAt_setWidth32]
  cases hlt : (rf.get rs1).slt (rf.get rs2)
  · simp only [Bool.not_false, ↓reduceIte]
    rw [hbranch, ite_eq_left heven]
    exact hTaken hlt
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pcAt_add]
    exact hFall hlt

/-- One 16-word (64-byte) precomputed affine point `(X, Y)` entry in `tbl_lo` or `tbl_hi`. -/
noncomputable def CombEntryAt (base : BitVec 32) (xy : List (BitVec 32) × List (BitVec 32)) :
    Mem 32 → Prop :=
  WordsAt base xy.1 ⋆ WordsAt (base + 32#32) xy.2

/-- 8-entry (512-byte) precomputed comb table `tbl_lo` or `tbl_hi`. -/
noncomputable def CombTblAt (tbl : BitVec 32)
    (e : Fin 8 → List (BitVec 32) × List (BitVec 32)) : Mem 32 → Prop :=
  CombEntryAt (tbl + 0#32) (e 0) ⋆ CombEntryAt (tbl + 64#32) (e 1) ⋆
  CombEntryAt (tbl + 128#32) (e 2) ⋆ CombEntryAt (tbl + 192#32) (e 3) ⋆
  CombEntryAt (tbl + 256#32) (e 4) ⋆ CombEntryAt (tbl + 320#32) (e 5) ⋆
  CombEntryAt (tbl + 384#32) (e 6) ⋆ CombEntryAt (tbl + 448#32) (e 7)

/-- All 8 table entries hold 8-word `X` and `Y` coordinates. -/
def CombTblWf (e : Fin 8 → List (BitVec 32) × List (BitVec 32)) : Prop :=
  ∀ i : Fin 8, (e i).1.length = 8 ∧ (e i).2.length = 8

private noncomputable def sepL (ps : List (Mem 32 → Prop)) : Mem 32 → Prop :=
  match ps with
  | [] => Std.ExtHashMap.emp
  | p :: rest => p ⋆ sepL rest

private theorem sepL_ins {i : Nat} (p : Mem 32 → Prop) (ps : List (Mem 32 → Prop)) :
    (p ⋆ sepL ps) = sepL (ps.take i ++ p :: ps.drop i) := by
  induction ps generalizing i with
  | nil => simp [sepL]
  | cons q rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, sepL]
      rw [Std.ExtHashMap.sep_comm_l p q, ih (i := k)]

/-- `O(1)` focus/unfocus of entry `i : Fin 8` inside `CombTblAt tbl e` (zero `ecancel`). -/
theorem combTblAt_focus (tbl : BitVec 32) (e : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (i : Fin 8) :
    ∃ Rest : Mem 32 → Prop,
      CombTblAt tbl e =
        (WordsAt (tbl + BitVec.ofNat 32 (64 * i.val)) (e i).1 ⋆
         WordsAt (tbl + BitVec.ofNat 32 (64 * i.val) + 32#32) (e i).2 ⋆ Rest) := by
  let all : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
  let others := (all.filter (· ≠ i)).map
    (fun k => CombEntryAt (tbl + BitVec.ofNat 32 (64 * k.val)) (e k))
  refine ⟨sepL others, ?_⟩
  have hEq : CombTblAt tbl e =
      sepL (all.map (fun k => CombEntryAt (tbl + BitVec.ofNat 32 (64 * k.val)) (e k))) := by
    unfold CombTblAt
    simp only [all, List.map, sepL, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_emp]
    rfl
  have hIns : (CombEntryAt (tbl + BitVec.ofNat 32 (64 * i.val)) (e i) ⋆ sepL others) =
      CombTblAt tbl e := by
    rw [hEq, sepL_ins (i := i.val)]
    congr 1
    have hfin : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      rcases i with ⟨v, hv⟩; omega
    rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  rw [← hIns, CombEntryAt, Std.ExtHashMap.sep_assoc]

/-- `Slots8At` focus on consecutive pair `(0, 1)` (used by Step 0 `lut8_cneg` into `S0..S1`). -/
theorem slots8At_focus01 (sp : BitVec 32) (s : Fin 8 → List (BitVec 32)) :
    Slots8At sp s =
      (WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆
       WordsAt (slotAddr sp 2) (s 2) ⋆ WordsAt (slotAddr sp 3) (s 3) ⋆
       WordsAt (slotAddr sp 4) (s 4) ⋆ WordsAt (slotAddr sp 5) (s 5) ⋆
       WordsAt (slotAddr sp 6) (s 6) ⋆ WordsAt (slotAddr sp 7) (s 7)) := by
  unfold Slots8At slotAddr
  simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero, Fin.val_one, Nat.mul_one]

/-- `Slots8At` focus on consecutive pair `(4, 5)` (used by `lut8_cneg` into `S4..S5`). -/
theorem slots8At_focus45 (sp : BitVec 32) (s : Fin 8 → List (BitVec 32)) :
    Slots8At sp s =
      (WordsAt (sp + 128#32) (s 4) ⋆ WordsAt (sp + 128#32 + 32#32) (s 5) ⋆
       WordsAt (slotAddr sp 0) (s 0) ⋆ WordsAt (slotAddr sp 1) (s 1) ⋆
       WordsAt (slotAddr sp 2) (s 2) ⋆ WordsAt (slotAddr sp 3) (s 3) ⋆
       WordsAt (slotAddr sp 6) (s 6) ⋆ WordsAt (slotAddr sp 7) (s 7)) := by
  have h160 : sp + 128#32 + 32#32 = slotAddr sp 5 := by unfold slotAddr; wnf_omega
  have h128 : sp + 128#32 = slotAddr sp 4 := rfl
  rw [h160, h128]
  unfold Slots8At
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l (WordsAt (slotAddr sp 3) (s 3)) (WordsAt (slotAddr sp 4) (s 4)),
    Std.ExtHashMap.sep_comm_l (WordsAt (slotAddr sp 2) (s 2)) (WordsAt (slotAddr sp 4) (s 4)),
    Std.ExtHashMap.sep_comm_l (WordsAt (slotAddr sp 1) (s 1)) (WordsAt (slotAddr sp 4) (s 4)),
    Std.ExtHashMap.sep_comm_l (WordsAt (slotAddr sp 0) (s 0)) (WordsAt (slotAddr sp 4) (s 4)),
    Std.ExtHashMap.sep_comm_l (WordsAt (slotAddr sp 3) (s 3)) (WordsAt (slotAddr sp 5) (s 5)),
    Std.ExtHashMap.sep_comm_l (WordsAt (slotAddr sp 2) (s 2)) (WordsAt (slotAddr sp 5) (s 5)),
    Std.ExtHashMap.sep_comm_l (WordsAt (slotAddr sp 1) (s 1)) (WordsAt (slotAddr sp 5) (s 5)),
    Std.ExtHashMap.sep_comm_l (WordsAt (slotAddr sp 0) (s 0)) (WordsAt (slotAddr sp 5) (s 5))]

/-- Update two consecutive slots `(a, b)` in `s`. -/
def slotsSet2 (s : Fin 8 → List (BitVec 32)) (a b : Fin 8) (va vb : List (BitVec 32)) :
    Fin 8 → List (BitVec 32) :=
  slotsSet (slotsSet s a va) b vb

theorem slots8Wf_set2 {s : Fin 8 → List (BitVec 32)} {a b : Fin 8} {va vb : List (BitVec 32)}
    (hs : Slots8Wf s) (ha : va.length = 8) (hb : vb.length = 8) :
    Slots8Wf (slotsSet2 s a b va vb) :=
  slots8Wf_set (slots8Wf_set hs ha) hb

theorem comb4cExtractSpec_idx_lt (w0 w1 jEff : BitVec 32) :
    (comb4cExtractSpec w0 w1 jEff).1.toNat < 8 := by
  unfold comb4cExtractSpec
  dsimp only
  wnf_omega

/-! ## 2. Exact `.rodata` Bytecode Tables (`bc_dbl`, `bc_mmadd`, `bc_xyzz_add`, `bc_e8_c0_*`) -/

/-- Exact 18-op `bc_dbl` bytecode sequence (without `0xFFFF` terminator). -/
def bcDblOps : List (BitVec 16) :=
  [ 0x1411#16, 0x0544#16, 0x0445#16, 0x0141#16, 0x0343#16, 0x0605#16, 0x1702#16, 0x2002#16,
    0x0252#16, 0x1400#16, 0x1440#16, 0x0774#16, 0x0077#16, 0x2006#16, 0x2006#16, 0x2460#16,
    0x0474#16, 0x2141#16 ]

/-- Exact 13-op `bc_mmadd` bytecode sequence (without `0xFFFF` terminator). -/
def bcMmaddOps : List (BitVec 16) :=
  [ 0x2640#16, 0x2751#16, 0x0266#16, 0x0362#16, 0x0602#16, 0x0077#16, 0x2003#16, 0x2006#16,
    0x2006#16, 0x2460#16, 0x0474#16, 0x0613#16, 0x2146#16 ]

/-- Exact 17-op `sl_xyzz_madd` bytecode equivalent (matching `SL_XYZZ_MADD_BODY` order). -/
def xyzzMaddBcOps : List (BitVec 16) :=
  [ 0x0642#16, 0x2660#16, 0x0753#16, 0x2771#16, 0x0466#16, 0x0564#16, 0x0604#16, 0x0224#16,
    0x0335#16, 0x0077#16, 0x2005#16, 0x2006#16, 0x2006#16, 0x2460#16, 0x0474#16, 0x0615#16,
    0x2146#16 ]

/-- Exact 2-op `bc_e8_c0_p` bytecode sequence (Core 0 E8 root merge). -/
def bcE8C0POps : List (BitVec 16) := [0x2776#16, 0x0177#16]

/-- Exact 2-op `bc_e8_c0_q` bytecode sequence (Core 0 E8 root merge). -/
def bcE8C0QOps : List (BitVec 16) := [0x0661#16, 0x0771#16]

/-- Exact 3-op `bc_e8_c0_x` bytecode sequence (Core 0 E8 root merge). -/
def bcE8C0XOps : List (BitVec 16) := [0x2007#16, 0x2006#16, 0x2006#16]

/-- Exact 21-op `bc_xyzz_add` bytecode sequence (Core 0 Phase 2 L1 merge). -/
def bcXyzzAddOps : List (BitVec 16) :=
  [ 0x0006#16, 0x0442#16, 0x0117#16, 0x0553#16, 0x0226#16, 0x0337#16, 0x2440#16, 0x2551#16,
    0x0644#16, 0x0746#16, 0x0226#16, 0x0337#16, 0x0606#16, 0x0055#16, 0x2007#16, 0x2006#16,
    0x2006#16, 0x2460#16, 0x0454#16, 0x0117#16, 0x2141#16 ]

theorem bcOps_all_valid :
    bcDblOps.all bcOpValid = true ∧ bcMmaddOps.all bcOpValid = true ∧
    xyzzMaddBcOps.all bcOpValid = true ∧ bcE8C0POps.all bcOpValid = true ∧
    bcE8C0QOps.all bcOpValid = true ∧ bcE8C0XOps.all bcOpValid = true ∧
    bcXyzzAddOps.all bcOpValid = true := by
  decide

/-! ## 3. Straight-Line XYZZ Mixed Addition `sl_xyzz_madd` (`c0: 0x0736`, `c1: 0x07fa`) -/

/-- Entry offset of `sl_xyzz_madd` on Core 0 (`0x0736`) and Core 1 (`0x07fa`). -/
def slMaddBase (cid : CoreId) : Nat :=
  if cid.val = 0 then 0x736 else 0x7fa

/-- Entry offset of `comb4c_madd_step` on Core 0 (`0x071c`) and Core 1 (`0x07e0`). -/
def combMaddBase (cid : CoreId) : Nat :=
  if cid.val = 0 then 0x71c else 0x7e0

/-- Address of `tbl_lo` in `.rodata` on Core 0 (`0x0acc`) and Core 1 (`0x0abc`). -/
def tblLoAddr (cid : CoreId) : BitVec 32 :=
  if cid.val = 0 then 0x0acc#32 else 0x0abc#32

/-- Address of `tbl_hi` in `.rodata` on Core 0 (`0x0ccc`) and Core 1 (`0x0cbc`). -/
def tblHiAddr (cid : CoreId) : BitVec 32 :=
  if cid.val = 0 then 0x0ccc#32 else 0x0cbc#32

/-- Signed 12-bit `%lo(tbl_lo)` immediate for `LA_RO`. -/
def tblLoImm (cid : CoreId) : Int64 :=
  if cid.val = 0 then -1332 else -1348

/-- Signed 12-bit `%lo(tbl_hi)` immediate for `LA_RO`. -/
def tblHiImm (cid : CoreId) : Int64 :=
  if cid.val = 0 then -820 else -836

/-- Compact descriptor for one call inside `SL_XYZZ_MADD_BODY`. -/
inductive MaddOp where
  | std3 (dst a b : Fin 8) (opc : Nat)
  | a1IsA0 (dst b : Fin 8) (opc : Nat)
  | sqr (dst a : Fin 8)
  | keepA0_a1a0 (dst b : Fin 8) (opc : Nat)
  | keepA0_a2a0 (dst a : Fin 8)

def MaddOp.dst : MaddOp → Fin 8
  | .std3 d _ _ _ | .a1IsA0 d _ _ | .sqr d _ | .keepA0_a1a0 d _ _ | .keepA0_a2a0 d _ => d

def MaddOp.srcA : MaddOp → Fin 8
  | .std3 _ a _ _ | .sqr _ a | .keepA0_a2a0 _ a => a
  | .a1IsA0 d _ _ | .keepA0_a1a0 d _ _ => d

def MaddOp.srcB : MaddOp → Fin 8
  | .std3 _ _ b _ | .a1IsA0 _ b _ | .keepA0_a1a0 _ b _ => b
  | .sqr _ a => a
  | .keepA0_a2a0 d _ => d

def MaddOp.opc : MaddOp → Nat
  | .std3 _ _ _ o | .a1IsA0 _ _ o | .keepA0_a1a0 _ _ o => o
  | .sqr _ _ | .keepA0_a2a0 _ _ => 0

def MaddOp.setupInsns (op : MaddOp) : List (Nat × Instr) :=
  let imm (i : Fin 8) : Int64 := Int64.ofNat (8 + 32 * i.val)
  match op with
  | .std3 d a b _ =>
    [ (2, ⟨.ADDI .a0 .sp (.int64 (imm d))⟩),
      (2, ⟨.ADDI .a1 .sp (.int64 (imm a))⟩),
      (2, ⟨.ADDI .a2 .sp (.int64 (imm b))⟩) ]
  | .a1IsA0 d b _ =>
    [ (2, ⟨.ADDI .a0 .sp (.int64 (imm d))⟩),
      (2, ⟨.ADD .a1 .x0 .a0⟩),
      (2, ⟨.ADDI .a2 .sp (.int64 (imm b))⟩) ]
  | .sqr d a =>
    [ (2, ⟨.ADDI .a0 .sp (.int64 (imm d))⟩),
      (2, ⟨.ADDI .a1 .sp (.int64 (imm a))⟩),
      (2, ⟨.ADD .a2 .x0 .a1⟩) ]
  | .keepA0_a1a0 _ b _ =>
    [ (2, ⟨.ADD .a1 .x0 .a0⟩),
      (2, ⟨.ADDI .a2 .sp (.int64 (imm b))⟩) ]
  | .keepA0_a2a0 _ a =>
    [ (2, ⟨.ADDI .a1 .sp (.int64 (imm a))⟩),
      (2, ⟨.ADD .a2 .x0 .a0⟩) ]

def MaddOp.setupBytes (op : MaddOp) : Nat :=
  2 * op.setupInsns.length

def MaddOp.totalBytes (op : MaddOp) : Nat :=
  op.setupBytes + 2

def MaddOp.needsPrevA0 : MaddOp → Option (Fin 8)
  | .keepA0_a1a0 d _ _ | .keepA0_a2a0 d _ => some d
  | _ => none

/-- Exact 17-element operation table of `SL_XYZZ_MADD_BODY`. -/
def slMaddOps : List MaddOp :=
  [ .std3 6 4 2 0, .keepA0_a1a0 6 0 2,
    .std3 7 5 3 0, .keepA0_a1a0 7 1 2,
    .sqr 4 6, .std3 5 6 4 0, .std3 6 0 4 0,
    .a1IsA0 2 4 0, .a1IsA0 3 5 0, .sqr 0 7,
    .keepA0_a1a0 0 5 2, .keepA0_a1a0 0 6 2, .keepA0_a1a0 0 6 2,
    .std3 4 6 0 2, .keepA0_a2a0 4 7,
    .std3 6 1 5 0, .std3 1 4 6 2 ]

/-- Pure 8-slot evaluation of a `MaddOp` sequence. -/
def evalMaddOps : List MaddOp → (Fin 8 → List (BitVec 32)) → (Fin 8 → List (BitVec 32))
  | [], s => s
  | op :: rest, s =>
    evalMaddOps rest (slotsSet s op.dst (bcOpWords op.opc (s op.srcA) (s op.srcB)))

theorem evalMaddOps_eq_xyzzMaddBcOps (s : Fin 8 → List (BitVec 32)) :
    evalMaddOps slMaddOps s = evalBcSlots xyzzMaddBcOps s := by
  have hStep : ∀ (op : MaddOp) (w : BitVec 16) (st : Fin 8 → List (BitVec 32)),
      decodeBcOp w = (op.opc, op.dst, op.srcA, op.srcB) →
      slotsSet st op.dst (bcOpWords op.opc (st op.srcA) (st op.srcB)) =
      (let (opc, dst, a, b) := decodeBcOp w; slotsSet st dst (bcOpWords opc (st a) (st b))) := by
    intro op w st h; rw [h]
  have hList : ∀ (ms : List MaddOp) (bs : List (BitVec 16)) (st : Fin 8 → List (BitVec 32)),
      ms.map (fun o => (o.opc, o.dst, o.srcA, o.srcB)) = bs.map decodeBcOp →
      evalMaddOps ms st = evalBcSlots bs st := by
    intro ms
    induction ms with
    | nil =>
      intro bs st h
      cases bs with
      | nil => rfl
      | cons _ _ => cases h
    | cons m mr ih =>
      intro bs st h
      cases bs with
      | nil => cases h
      | cons b br =>
        simp only [List.map_cons, List.cons.injEq] at h
        unfold evalMaddOps evalBcSlots
        rw [hStep m b st h.1.symm]
        exact ih br _ h.2
  exact hList slMaddOps xyzzMaddBcOps s (by decide)

/-- Exact secret-independent PC trace of a `MaddOp` sequence starting at `off`. -/
noncomputable def maddOpsPcs : Nat → List MaddOp → List (BitVec 32)
  | _, [] => []
  | off, op :: rest =>
    let n := op.setupInsns.length
    ((List.range (n + 1)).map fun k => BitVec.ofNat 32 (off + 2 * k)) ++
    bcOpPcs op.opc ++ maddOpsPcs (off + op.totalBytes) rest

/-- Exact private-FIFO I/O trace of a `MaddOp` sequence. -/
def maddOpsIoOps (fid : FifoId) : List MaddOp → (Fin 8 → List (BitVec 32)) → List BioIoOp
  | [], _ => []
  | op :: rest, s =>
    bcOpIoOps fid op.opc (s op.srcA) (s op.srcB) ++
    maddOpsIoOps fid rest (slotsSet s op.dst (bcOpWords op.opc (s op.srcA) (s op.srcB)))

/-- Exact secret-independent PC trace of `sl_xyzz_madd` (`maddBase .. +0x82`). -/
noncomputable def slMaddPcs (cid : CoreId) : List (BitVec 32) :=
  let b := slMaddBase cid
  maddOpsPcs b slMaddOps ++
  [BitVec.ofNat 32 (b + 0x7c), BitVec.ofNat 32 (b + 0x7e), BitVec.ofNat 32 (b + 0x80)]

private def maddOpsStream (off : Nat) : List MaddOp → List (Nat × Instr)
  | [] =>
    [ (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩),
      (2, ⟨.ADDI .sp .sp (.int64 8)⟩),
      (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ]
  | op :: rest =>
    let callOff := off + op.setupBytes
    let tgt : Int := (bcOpEntryPc op.opc).toNat
    let imm : Int64 := Int64.ofInt (tgt - callOff)
    op.setupInsns ++ [(2, ⟨.JAL .ra (.int64 imm)⟩)] ++ maddOpsStream (off + op.totalBytes) rest

private theorem c01_slMadd_stream_ok {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    checkHalfInsnStream ((wordsToHalfwords (c01TextWords cid)).drop (slMaddBase cid / 2))
      (maddOpsStream (slMaddBase cid) slMaddOps) = true ∧
    ((List.range 65).map fun k => BitVec.ofNat 32 (slMaddBase cid + 2 * k)).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

private theorem checkHalfInsnStream_append2 {hs : List (BitVec 16)} {xs ys : List (Nat × Instr)}
    (hsz : ∀ p ∈ xs, p.1 = 2)
    (h : checkHalfInsnStream hs (xs ++ ys) = true) :
    checkHalfInsnStream hs xs = true ∧ checkHalfInsnStream (hs.drop xs.length) ys = true := by
  induction xs generalizing hs with
  | nil => exact ⟨by cases hs <;> rfl, h⟩
  | cons p rest ih =>
    have hp2 : p.1 = 2 := hsz p (List.mem_cons_self ..)
    rcases p with ⟨sz, ins⟩
    dsimp only at hp2
    subst hp2
    cases hs with
    | nil => cases h
    | cons lo htl =>
      simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h ⊢
      obtain ⟨h1, h2⟩ := ih (fun q hq => hsz q (List.mem_cons_of_mem _ hq)) h.2
      exact ⟨⟨h.1, h1⟩, h2⟩

private theorem maddOp_setup_sz (op : MaddOp) : ∀ p ∈ op.setupInsns, p.1 = 2 := by
  cases op <;> simp [MaddOp.setupInsns]

private theorem maddOp_setup_off (sp : BitVec 32) (i : Fin 8) :
    sp + (-8#32) + (Int64.ofNat (8 + 32 * i.val)).toBitVec.setWidth 32 = slotAddr sp i := by
  rw [BitVec.add_assoc]
  unfold slotAddr
  congr 1
  have hfin : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    rcases i with ⟨v, hv⟩; omega
  rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem bcOpEntryPc_lt (opc : Nat) : (bcOpEntryPc opc).toNat < 0x1000 := by
  cases opc with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ _ => change (192#32 : BitVec 32).toNat < 0x1000; decide

private theorem bcOpEntryPc_even (opc : Nat) :
    ((0#32 : BitVec 32) + BitVec.ofNat 32 (bcOpEntryPc opc).toNat).toNat % 2 = 0 := by
  cases opc with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ _ => change ((0#32 : BitVec 32) +
      BitVec.ofNat 32 (192#32 : BitVec 32).toNat).toNat % 2 = 0; decide

private theorem maddOp_step_setup {cid : CoreId}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {off : Nat} {op : MaddOp} {sp : BitVec 32}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hloc : BioLocalSramDom ks.data.dmem)
    (heven : off % 2 = 0) (hoffLt : off + op.totalBytes < 0x1000)
    (hpc : ks.pc = pcAt 0#32 off)
    (hsp : ks.data.regs.get .sp = sp + (-8#32))
    (hprevA0 : ∀ d, op.needsPrevA0 = some d → ks.data.regs.get .a0 = slotAddr sp d)
    (hchkSetup : checkHalfInsnStream ((wordsToHalfwords (c01TextWords cid)).drop (off / 2))
      op.setupInsns = true)
    (hchkCall : checkHalfInsnStream
      ((wordsToHalfwords (c01TextWords cid)).drop ((off + op.setupBytes) / 2))
      [(2, ⟨.JAL .ra (.int64 (Int64.ofInt ((bcOpEntryPc op.opc).toNat - (off + op.setupBytes))))⟩)]
      = true)
    (hpure : ((List.range (op.setupInsns.length + 1)).map
      fun k => BitVec.ofNat 32 (off + 2 * k)).all (checkPurePcAt (c01TextWords cid) 0#32) = true) :
    let pcs := (List.range (op.setupInsns.length + 1)).map fun k => BitVec.ofNat 32 (off + 2 * k)
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c sh clks c' sh' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec ((bcOpEntryPc op.opc).zeroExtend 64) ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs.get .a0 = slotAddr sp op.dst ∧
      ks'.data.regs.get .a1 = slotAddr sp op.srcA ∧
      ks'.data.regs.get .a2 = slotAddr sp op.srcB ∧
      ks'.data.regs.get .sp = sp + (-8#32) ∧
      ks'.data.regs.get .ra = BitVec.ofNat 32 (off + op.totalBytes) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks.data.dmem) ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' ∧ sh'.fifos = sh.fifos := by
  let n := op.setupInsns.length
  let callOff := off + op.setupBytes
  let tgtOff := (bcOpEntryPc op.opc).toNat
  let imm := Int64.ofInt ((tgtOff : Int) - callOff)
  have hsb : op.setupBytes = 2 * n := rfl
  have htb : op.totalBytes = 2 * n + 2 := rfl
  have hsl : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 off)
      op.setupInsns = true :=
    c01_sl_of_half heven hchkSetup
  have hfd : fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 callOff) =
      some (2, ⟨.JAL .ra (.int64 imm)⟩) :=
    c01_fd_of_half (by omega) hchkCall
  have htgt : (0#32 : BitVec 32) + BitVec.ofNat 32 callOff + imm.toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 tgtOff := by
    have htgtLt : tgtOff < 0x1000 := bcOpEntryPc_lt op.opc
    have hcoLt : callOff < 0x1000 := by omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_ofNat, Int64.toBitVec_ofInt,
      BitVec.toNat_setWidth, BitVec.toNat_ofInt, imm]
    have hmod : ((tgtOff : Int) - callOff) % (2 ^ 64 : Int) % (2 ^ 32 : Int) =
        ((tgtOff : Int) - callOff) % (2 ^ 32 : Int) := by
      have hd : (2 ^ 32 : Int) ∣ 2 ^ 64 := by decide
      exact Int.emod_emod_of_dvd _ hd
    omega
  have htgtEven : ((0#32 : BitVec 32) + BitVec.ofNat 32 tgtOff).toNat % 2 = 0 :=
    bcOpEntryPc_even op.opc
  have hTgtPc : pcAt 0#32 tgtOff = Int64.ofBitVec ((bcOpEntryPc op.opc).zeroExtend 64) := by
    unfold pcAt tgtOff
    rw [BitVec.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let L : LeakTrace 32 :=
    ((List.range n).map fun k => LeakEvent.fetch (BitVec.ofNat 32 (off + 2 * k)) 2) ++
    [.fetch (BitVec.ofNat 32 callOff) 2, .jump]
  have hpcsEq : fetchPcsOfLeak L =
      (List.range (n + 1)).map fun k => BitVec.ofNat 32 (off + 2 * k) := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    have h1 : fetchPcsOfLeak ((List.range n).map fun k =>
        LeakEvent.fetch (BitVec.ofNat 32 (off + 2 * k)) 2) =
        (List.range n).map fun k => BitVec.ofNat 32 (off + 2 * k) := by
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton, fetchPcsOfLeak_append, ih]; rfl
    rw [show L = _ from rfl, fetchPcsOfLeak_append, h1]
    simp [fetchPcsOfLeak, callOff, hsb]
  obtain ⟨c', sh', ks', hE, hrel', hP, hdom', hoff', hfif'⟩ :=
    step_pure_ev (L := L)
      (pcs := (List.range (n + 1)).map fun k => BitVec.ofNat 32 (off + 2 * k))
      (P := fun ks' =>
        ks'.pc = Int64.ofBitVec ((bcOpEntryPc op.opc).zeroExtend 64) ∧
        ks'.data.dmem = ks.data.dmem ∧
        ks'.data.regs.get .a0 = slotAddr sp op.dst ∧
        ks'.data.regs.get .a1 = slotAddr sp op.srcA ∧
        ks'.data.regs.get .a2 = slotAddr sp op.srcB ∧
        ks'.data.regs.get .sp = sp + (-8#32) ∧
        ks'.data.regs.get .ra = BitVec.ofNat 32 (off + op.totalBytes))
      hrel hloc hpcsEq hpure (by
        rcases hks : ks with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks] at hpc hsp hprevA0
        dsimp only at hpc hsp hprevA0
        subst hpc
        have hSetup : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 callOff ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = slotAddr sp op.dst ∧
              st.ms.data.regs.get .a1 = slotAddr sp op.srcA ∧
              st.ms.data.regs.get .a2 = slotAddr sp op.srcB ∧
              st.ms.data.regs.get .sp = sp + (-8#32) ∧
              st.leak = (List.range n).map fun k =>
                LeakEvent.fetch (BitVec.ofNat 32 (off + 2 * k)) 2)
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 off⟩, []⟩ := by
          refine straightLineBlock_sound (cfg := Config.rv32imc) hsl ?_
          cases op with
          | std3 d a b o =>
            dsimp only [MaddOp.setupInsns, MaddOp.dst, MaddOp.srcA, MaddOp.srcB]
            refine sl_addi (v := slotAddr sp d) (by rw [hsp]; exact maddOp_setup_off sp d)
              fun r1 hr1 => ?_
            refine sl_addi (v := slotAddr sp a) (by
              rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp]; exact maddOp_setup_off sp a)
              fun r2 hr2 => ?_
            refine sl_addi (v := slotAddr sp b) (by
              rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp]; exact maddOp_setup_off sp b)
              fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp]
            · simp [n, MaddOp.setupInsns, List.range_succ, Nat.add_assoc, BitVec.zero_add]
          | a1IsA0 d b o =>
            dsimp only [MaddOp.setupInsns, MaddOp.dst, MaddOp.srcA, MaddOp.srcB]
            refine sl_addi (v := slotAddr sp d) (by rw [hsp]; exact maddOp_setup_off sp d)
              fun r1 hr1 => ?_
            refine sl_add (v := slotAddr sp d) (by
              rw [hr1, RegFile.get_x0, RegFile.get_set_same _ (by decide), BitVec.zero_add])
              fun r2 hr2 => ?_
            refine sl_addi (v := slotAddr sp b) (by
              rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp]; exact maddOp_setup_off sp b)
              fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp]
            · simp [n, MaddOp.setupInsns, List.range_succ, Nat.add_assoc, BitVec.zero_add]
          | sqr d a =>
            dsimp only [MaddOp.setupInsns, MaddOp.dst, MaddOp.srcA, MaddOp.srcB]
            refine sl_addi (v := slotAddr sp d) (by rw [hsp]; exact maddOp_setup_off sp d)
              fun r1 hr1 => ?_
            refine sl_addi (v := slotAddr sp a) (by
              rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp]; exact maddOp_setup_off sp a)
              fun r2 hr2 => ?_
            refine sl_add (v := slotAddr sp a) (by
              rw [hr2, RegFile.get_x0, RegFile.get_set_same _ (by decide), BitVec.zero_add])
              fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp]
            · simp [n, MaddOp.setupInsns, List.range_succ, Nat.add_assoc, BitVec.zero_add]
          | keepA0_a1a0 d b o =>
            have ha0 : rf0.get .a0 = slotAddr sp d := hprevA0 d rfl
            dsimp only [MaddOp.setupInsns, MaddOp.dst, MaddOp.srcA, MaddOp.srcB]
            refine sl_add (v := slotAddr sp d) (by rw [RegFile.get_x0, ha0, BitVec.zero_add])
              fun r1 hr1 => ?_
            refine sl_addi (v := slotAddr sp b) (by
              rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp]; exact maddOp_setup_off sp b)
              fun r2 hr2 => ?_
            refine ⟨by congr 1, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ha0]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp]
            · simp [n, MaddOp.setupInsns, List.range_succ, BitVec.zero_add]
          | keepA0_a2a0 d a =>
            have ha0 : rf0.get .a0 = slotAddr sp d := hprevA0 d rfl
            dsimp only [MaddOp.setupInsns, MaddOp.dst, MaddOp.srcA, MaddOp.srcB]
            refine sl_addi (v := slotAddr sp a) (by rw [hsp]; exact maddOp_setup_off sp a)
              fun r1 hr1 => ?_
            refine sl_add (v := slotAddr sp d) (by
              rw [hr1, RegFile.get_x0, RegFile.get_set_of_ne _ (by decide), ha0, BitVec.zero_add])
              fun r2 hr2 => ?_
            refine ⟨by congr 1, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ha0]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp]
            · simp [n, MaddOp.setupInsns, List.range_succ, BitVec.zero_add]
        refine eventually_trans _ _ _ _ hSetup fun st ⟨hp1, hdm1, ha01, ha11, ha21, hsp1, hl1⟩ => ?_
        rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
        dsimp only at hp1 hdm1 ha01 ha11 ha21 hsp1 hl1
        rw [hp1, hdm1, hl1]
        refine byteStepCT_jal_step (tgtOff := tgtOff) hfd htgt htgtEven ?_
        refine .done _ ⟨⟨hTgtPc, rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha01],
          by rw [RegFile.get_set_of_ne _ (by decide), ha11],
          by rw [RegFile.get_set_of_ne _ (by decide), ha21],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp1],
          by rw [RegFile.get_set_same _ (by decide), BitVec.zero_add]
             have h1 : BitVec.ofNat 32 (callOff + 2) = BitVec.ofNat 32 (off + op.totalBytes) := by
               congr 1
             exact h1⟩,
          by simp [L, BitVec.zero_add]⟩)
  rcases hP with ⟨hpc', hdm', ha0', ha1', ha2', hsp', hra'⟩
  exact ⟨c', sh', ks', hE, hrel', hpc', hdm', ha0', ha1', ha2', hsp', hra', hdom', hoff', hfif'⟩

private def maddChainOk (prevA0 : Option (Fin 8)) : List MaddOp → Bool
  | [] => true
  | op :: rest =>
    (match op.needsPrevA0 with | none => true | some d => prevA0 == some d) &&
    maddChainOk (some op.dst) rest

/-- **Unified `sl_xyzz_madd` (`c0: 0x0736`, `c1: 0x07fa`) Theorem.**
Executes all 17 XYZZ mixed-addition field ops on `Slots8At sp s` (`sp_cur = sp - 8`, with caller's
saved `ra` at `[sp - 8]`), restoring `ra` and `sp` and returning to `ra`! -/
theorem c01_sl_xyzz_madd_io {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp ra stk0 stk1 stk2 stk4 : BitVec 32} {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (slMaddBase cid))
    (hsWf : Slots8Wf s)
    (hsp : ks₀.data.regs.get .sp = sp + (-8#32))
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆ R)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (stk0' stk1' stk2' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (slMaddPcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (maddOpsIoOps (c01PrivFifo cid) slMaddOps s) (slMaddPcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec stk0').At (sp + (-20#32))) ⋆
        Eq ((UInt32.ofBitVec stk1').At (sp + (-16#32))) ⋆
        Eq ((UInt32.ofBitVec stk2').At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
        Slots8At sp (evalBcSlots xyzzMaddBcOps s) ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := slMaddBase cid
  let sp' := sp + (-8#32)
  have hsp'12 : sp' + (-12#32) = sp + (-20#32) := by dsimp only [sp']; wnf_omega
  have hsp'8 : sp' + (-8#32) = sp + (-16#32) := by dsimp only [sp']; wnf_omega
  have hsp'4 : sp' + (-4#32) = sp + (-12#32) := by dsimp only [sp']; wnf_omega
  have hsp'p8 : sp' + 8#32 = sp := by dsimp only [sp']; wnf_omega
  have halSp' : isAligned .W32 sp' = true := by
    have h8 : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by dsimp only [sp']; congr 1
    rw [h8]; exact isAligned_w32_add halSp (2 ^ 32 - 8) (by decide)
  obtain ⟨hStrmAll, hPureAll⟩ := c01_slMadd_stream_ok hcid
  have hPureAt : ∀ k < 65, checkPurePcAt (c01TextWords cid) 0#32 (BitVec.ofNat 32 (b + 2 * k)) =
      true := fun k hk =>
    (List.all_eq_true.mp hPureAll) _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  -- Inductive execution of any suffix `ops` of `slMaddOps` + epilogue!
  have hRun : ∀ (ops : List MaddOp) (rel : Nat) (prev : Option (Fin 8))
      (sCur : Fin 8 → List (BitVec 32)) (st0 st1 st2 : BitVec 32)
      (c : BioCoreState) (sh : BioSharedState) (ks : MachineState 32),
      rel % 2 = 0 → rel + (ops.foldl (fun a op => a + op.totalBytes) 0) = 0x7c →
      maddChainOk prev ops = true →
      (∀ d, prev = some d → ks.data.regs.get .a0 = slotAddr sp d) →
      checkHalfInsnStream ((wordsToHalfwords (c01TextWords cid)).drop ((b + rel) / 2))
        (maddOpsStream (b + rel) ops) = true →
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks →
      BioLocalSramDom ks.data.dmem →
      ks.pc = pcAt 0#32 (b + rel) →
      Slots8Wf sCur → ks.data.regs.get .sp = sp' →
      (ks.data.dmem =⋆
        Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
        Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
        Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
        Slots8At sp sCur ⋆ R) →
      (sh.fifos.get (c01PrivFifo cid)).entries = [] →
      ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
        (st0' st1' st2' : BitVec 32),
        (∀ clks : List (BitVec 30),
          clks.length = (maddOpsPcs (b + rel) ops ++
            [BitVec.ofNat 32 (b + 0x7c), BitVec.ofNat 32 (b + 0x7e),
             BitVec.ofNat 32 (b + 0x80)]).length →
          CoreIoExec cid c sh clks c' sh'
            (maddOpsIoOps (c01PrivFifo cid) ops sCur)
            (maddOpsPcs (b + rel) ops ++
              [BitVec.ofNat 32 (b + 0x7c), BitVec.ofNat 32 (b + 0x7e),
               BitVec.ofNat 32 (b + 0x80)])) ∧
        BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
        ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (ks'.data.dmem =⋆
          Eq ((UInt32.ofBitVec st0').At (sp + (-20#32))) ⋆
          Eq ((UInt32.ofBitVec st1').At (sp + (-16#32))) ⋆
          Eq ((UInt32.ofBitVec st2').At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
          Slots8At sp (evalMaddOps ops sCur) ⋆ R) ∧
        ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
        (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
        (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh.fifos.get f) ∧
        (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks.data.dmem) ∧
        bioOffDmemPreserved cid ks.data.dmem sh sh' := by
    intro ops
    induction ops with
    | nil =>
      intro rel prev sCur st0 st1 st2 c sh ks hEv hEnd _ _ hStrm hrel hloc hpc _ hspC hmemC hfifC
      have hrel7c : rel = 0x7c := by simpa using hEnd
      subst hrel7c
      have hEpiSplit := checkHalfInsnStream_append2
        (xs := [(2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.ADDI .sp .sp (.int64 8)⟩)])
        (ys := [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)]) (by simp) hStrm
      have hcEpi : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
          (pcAt 0#32 (b + 0x7c))
          [(2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.ADDI .sp .sp (.int64 8)⟩)] = true :=
        c01_sl_of_half (by rcases hcid with rfl | rfl <;> decide) hEpiSplit.1
      have hfdRet : fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x80)) =
          some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by
        have hIdx : (b + 0x7c) / 2 + 2 = (b + 0x80) / 2 := by rcases hcid with rfl | rfl <;> decide
        have hretChk : checkHalfInsnStream
            ((wordsToHalfwords (c01TextWords cid)).drop ((b + 0x80) / 2))
            [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by
          have h2 := hEpiSplit.2
          dsimp only [List.length_cons, List.length_nil] at h2
          rw [List.drop_drop, hIdx] at h2
          exact h2
        exact c01_fd_of_half (by rcases hcid with rfl | rfl <;> decide) hretChk
      let LEpi : LeakTrace 32 :=
        [ .fetch (BitVec.ofNat 32 (b + 0x7c)) 2, .load sp' .W32,
          .fetch (BitVec.ofNat 32 (b + 0x7e)) 2,
          .fetch (BitVec.ofNat 32 (b + 0x80)) 2, .jalr ra ]
      obtain ⟨c', sh', ks', hE, hrel', hP, hdom', hoff', hfif'⟩ :=
        step_pure_ev (L := LEpi)
          (pcs := [BitVec.ofNat 32 (b + 0x7c), BitVec.ofNat 32 (b + 0x7e),
                   BitVec.ofNat 32 (b + 0x80)])
          (P := fun ks' => ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
            ks'.data.dmem = ks.data.dmem ∧ ks'.data.regs.get .sp = sp ∧
            ks'.data.regs.get .ra = ra)
          hrel hloc (by simp [LEpi, fetchPcsOfLeak])
          (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
              exact ⟨hPureAt 62 (by omega), hPureAt 63 (by omega), hPureAt 64 (by omega)⟩)
          (by
            rcases hks : ks with ⟨⟨rfC, dmC, csrsC⟩, pcC⟩
            rw [hks] at hpc hspC hmemC
            dsimp only at hpc hspC hmemC
            subst hpc
            have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
                (fun st1 => st1.ms.pc = pcAt 0#32 (b + 0x80) ∧ st1.ms.data.dmem = dmC ∧
                  st1.ms.data.regs.get .sp = sp ∧ st1.ms.data.regs.get .ra = ra ∧
                  st1.leak = [.fetch (BitVec.ofNat 32 (b + 0x7c)) 2, .load sp' .W32,
                    .fetch (BitVec.ofNat 32 (b + 0x7e)) 2])
                ⟨⟨⟨rfC, dmC, csrsC⟩, pcAt 0#32 (b + 0x7c)⟩, []⟩ :=
              straightLineBlock_sound (cfg := Config.rv32imc) hcEpi (by
                refine sl_lw (a := sp') (v := ra)
                  (R := Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
                    Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
                    Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
                    Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆ Slots8At sp sCur ⋆ R)
                  (by rw [hspC, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
                    BitVec.add_zero])
                  (by dsimp only [sp']; ecancel) halSp' fun r1 hr1 => ?_
                refine sl_addi (v := sp) (by
                  rw [hr1, RegFile.get_set_of_ne _ (by decide),
                    hspC]; exact hsp'p8) fun r2 hr2 => ?_
                refine ⟨by congr 1, rfl, ?_, ?_, ?_⟩
                · rw [hr2, RegFile.get_set_same _ (by decide)]
                · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                    RegFile.get_set_same _ (by decide)]
                · simp [b, Nat.add_assoc, BitVec.zero_add])
            refine eventually_trans _ _ _ _ h1 fun st1 ⟨hp1, hdm1, hsp1, hra1, hl1⟩ => ?_
            rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
            dsimp only at hp1 hdm1 hsp1 hra1 hl1
            rw [hp1, hdm1, hl1]
            refine byteStepCT_jr_done hfdRet hra1 hraEven ?_
            exact ⟨⟨rfl, rfl, hsp1, hra1⟩, by simp [LEpi, b, BitVec.zero_add]⟩)
      rcases hP with ⟨hpc', hdm', hsp', hra'⟩
      exact ⟨c', sh', ks', st0, st1, st2, hE, hrel', hpc', hdm' ▸ hmemC, hsp', hra',
        by rw [hfif']; exact hfifC, fun _ _ => by rw [hfif'], hdom', hoff'⟩
    | cons op rest ih =>
      intro rel prev sCur st0 st1 st2 c sh ks hEv hEnd hCh hPrev hStrm hrel hloc hpc hsW hspC
        hmemC hfifC
      have hfold : ∀ (acc : Nat) (l : List MaddOp),
          l.foldl (fun a x => a + x.totalBytes) acc =
          acc + l.foldl (fun a x => a + x.totalBytes) 0 := by
        intro acc l
        induction l generalizing acc with
        | nil => simp
        | cons x r ihr =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihr (acc + x.totalBytes), ihr x.totalBytes, Nat.add_assoc]
      have hEnd' : rel + op.totalBytes + rest.foldl (fun a x => a + x.totalBytes) 0 = 0x7c := by
        simp only [List.foldl_cons, Nat.zero_add] at hEnd
        rw [hfold] at hEnd
        omega
      have hOpEv : op.totalBytes % 2 = 0 := by
        unfold MaddOp.totalBytes MaddOp.setupBytes; omega
      have hbEv : b % 2 = 0 := by rcases hcid with rfl | rfl <;> decide
      have hbLt : b + 0x7c < 0x1000 := by rcases hcid with rfl | rfl <;> decide
      have hSp1 := checkHalfInsnStream_append2 (xs := op.setupInsns)
        (ys := [(2, ⟨.JAL .ra (.int64 (Int64.ofInt ((bcOpEntryPc op.opc).toNat -
          ((b + rel + op.setupBytes : Nat) : Int))))⟩)] ++
          maddOpsStream (b + rel + op.totalBytes) rest)
        (maddOp_setup_sz op) (by simpa only [maddOpsStream, List.append_assoc] using hStrm)
      have hSp2 := checkHalfInsnStream_append2
        (xs := [(2, ⟨.JAL .ra (.int64 (Int64.ofInt ((bcOpEntryPc op.opc).toNat -
          ((b + rel + op.setupBytes : Nat) : Int))))⟩)])
        (ys := maddOpsStream (b + rel + op.totalBytes) rest) (by simp) hSp1.2
      have hDropC : ((wordsToHalfwords (c01TextWords cid)).drop ((b + rel) / 2)).drop
          op.setupInsns.length =
          (wordsToHalfwords (c01TextWords cid)).drop ((b + rel + op.setupBytes) / 2) := by
        have hI : (b + rel) / 2 + op.setupInsns.length = (b + rel + op.setupBytes) / 2 := by
          unfold MaddOp.setupBytes; omega
        rw [List.drop_drop, hI]
      have hPrevOp : ∀ d, op.needsPrevA0 = some d → ks.data.regs.get .a0 = slotAddr sp d := by
        intro d hd
        have hCh1 : (match op.needsPrevA0 with | none => true | some d => prev == some d) = true :=
          (Bool.and_eq_true ..).mp hCh |>.1
        rw [hd] at hCh1
        exact hPrev d (beq_iff_eq.mp hCh1)
      have hChRest : maddChainOk (some op.dst) rest = true :=
        (Bool.and_eq_true ..).mp hCh |>.2
      have hPureStep : ((List.range (op.setupInsns.length + 1)).map
          fun k => BitVec.ofNat 32 (b + rel + 2 * k)).all
          (checkPurePcAt (c01TextWords cid) 0#32) = true := by
        rw [List.all_eq_true]
        intro pc hpcM
        rw [List.mem_map] at hpcM
        rcases hpcM with ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        have hTot : rel + 2 * k < 0x7c := by
          unfold MaddOp.totalBytes MaddOp.setupBytes at hEnd'; omega
        have hk65 : rel / 2 + k < 65 := by omega
        have heq : b + rel + 2 * k = b + 2 * (rel / 2 + k) := by omega
        rw [heq]; exact hPureAt (rel / 2 + k) hk65
      -- Step A: setup + jal
      obtain ⟨cA, shA, ksA, hEA, hrelA, hpcA, hdmA, ha0A, ha1A, ha2A, hspA, hraA,
          hdomA, hoffA, hfifA⟩ :=
        maddOp_step_setup hrel hloc (by omega) (by omega) hpc hspC hPrevOp hSp1.1
          (hDropC ▸ hSp2.1) hPureStep
      -- Step B: field op via `c01_slot_op_io`
      have hlocA : BioLocalSramDom ksA.data.dmem := bioLocalSramDom_of_iff hloc hdomA
      have hraEvenA : (BitVec.ofNat 32 (b + rel + op.totalBytes)).getLsbD 0 = false := by
        simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega
      have hmemA' : ksA.data.dmem =⋆
          Eq ((UInt32.ofBitVec st0).At (sp' + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec st1).At (sp' + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec st2).At (sp' + (-4#32))) ⋆
          Slots8At sp sCur ⋆
          (Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
           Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆ R) := by
        rw [hdmA, hsp'12, hsp'8, hsp'4]; ecancel
      obtain ⟨cB, shB, ksB, st0B, st1B, st2B, hEB, hrelB, hpcB, hmemB, ha0B, hspB, _,
          hfifB, hfothB, hdomB, hoffB⟩ :=
        c01_slot_op_io hcid hrelA hlocA hpcA hsW ha0A ha1A ha2A hspA hraA
          (hslotNe0 op.srcA) halSp halSp' hraEvenA hmemA' (by rw [hfifA]; exact hfifC)
      -- Step C: inductive call on `rest`
      have hpcB' : ksB.pc = pcAt 0#32 (b + (rel + op.totalBytes)) := by
        rw [hpcB]; unfold pcAt; rw [BitVec.zero_add, Nat.add_assoc]
      have hmemB' : ksB.data.dmem =⋆
          Eq ((UInt32.ofBitVec st0B).At (sp + (-20#32))) ⋆
          Eq ((UInt32.ofBitVec st1B).At (sp + (-16#32))) ⋆
          Eq ((UInt32.ofBitVec st2B).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
          Slots8At sp (slotsSet sCur op.dst (bcOpWords op.opc (sCur op.srcA) (sCur op.srcB))) ⋆
            R := by
        rw [hsp'12, hsp'8, hsp'4] at hmemB; ecancel
      have hStrmR : checkHalfInsnStream
          ((wordsToHalfwords (c01TextWords cid)).drop ((b + (rel + op.totalBytes)) / 2))
          (maddOpsStream (b + (rel + op.totalBytes)) rest) = true := by
        have hIdx : (b + rel) / 2 + (op.setupInsns.length + 1) = (b + (rel + op.totalBytes)) / 2 :=
          by
          unfold MaddOp.totalBytes MaddOp.setupBytes; omega
        have hEqA : b + rel + op.totalBytes = b + (rel + op.totalBytes) := Nat.add_assoc ..
        have h2 := hSp2.2
        dsimp only [List.length_cons, List.length_nil] at h2
        rw [List.drop_drop, List.drop_drop, hIdx, hEqA] at h2
        exact h2
      obtain ⟨c', sh', ks', st0', st1', st2', hER, hrel', hpc', hmem', hsp', hra',
          hfif', hfoth', hdom', hoff'⟩ :=
        ih (rel + op.totalBytes) (some op.dst)
          (slotsSet sCur op.dst (bcOpWords op.opc (sCur op.srcA) (sCur op.srcB)))
          st0B st1B st2B cB shB ksB (by omega) hEnd' hChRest
          (fun d hd => by cases hd; exact ha0B) hStrmR hrelB (bioLocalSramDom_of_iff hlocA hdomB)
          hpcB' (slots8Wf_set hsW (bcOpWords_length op.opc (hsW op.srcA) (hsW op.srcB)))
          hspB hmemB' hfifB
      have hEall := coreIoExec_forall_trans (coreIoExec_forall_trans hEA hEB) hER
      have hflt : ∀ {ca cb sha shb ops pcs},
          (∀ clks : List (BitVec 30), clks.length = pcs.length →
            CoreIoExec cid ca sha clks cb shb ops pcs) → shb.filter = sha.filter := fun h =>
        ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
          (applyBioIoOps_filter _ _)
      have hdomAB : ∀ addr, addr ∈ ksB.data.dmem ↔ addr ∈ ks.data.dmem := fun addr =>
        (hdomB addr).trans (hdomA addr)
      refine ⟨c', sh', ks', st0', st1', st2', ?_, hrel', hpc', hmem', hsp', hra', hfif',
        fun f hf => (hfoth' f hf).trans (by rw [hfothB f hf, hfifA]),
        fun addr => (hdom' addr).trans (hdomAB addr),
        bioOffDmemPreserved_trans hdomAB ((hflt hEB).trans (hflt hEA))
          (bioOffDmemPreserved_trans hdomA (hflt hEA) hoffA hoffB) hoff'⟩
      simpa only [maddOpsPcs, maddOpsIoOps, List.nil_append, List.append_assoc, Nat.add_assoc]
        using hEall
  have h0 := hRun slMaddOps 0 none s stk0 stk1 stk2 c₀ sh₀ ks₀ rfl (by decide) (by decide)
    (fun _ h => nomatch h) (by simpa only [Nat.add_zero] using hStrmAll) hrel₀ hlocal₀
    (by simpa only [Nat.add_zero] using hpc₀) hsWf hsp hmem hfifEmpty
  rcases h0 with ⟨c', sh', ks', st0', st1', st2', hE, hrel', hpc', hmem', hsp', hra',
    hfif', hfoth', hdom', hoff'⟩
  rw [evalMaddOps_eq_xyzzMaddBcOps] at hmem'
  exact ⟨c', sh', ks', st0', st1', st2', by simpa only [slMaddPcs, b, Nat.add_zero] using hE,
    hrel', hpc', hmem', hsp', hra', hfif', hfoth', hdom', hoff'⟩

/-! ## 4. Unified `comb4c_madd_step` (`c0: 0x071c`, `c1: 0x07e0`) -/

/-- Intermediate 8-slot state after `comb4c_extract` + `lut8_cneg` into `S4..S5`. -/
def combMaddStepMid (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (jEff : Nat) (s : Fin 8 → List (BitVec 32)) :
    Fin 8 → List (BitVec 32) :=
  let ext := comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)
  let tbl := if jEff % 16 < 8 then tblLo else tblHi
  let pt := tbl ⟨ext.1.toNat, comb4cExtractSpec_idx_lt w0 w1 (BitVec.ofNat 32 jEff)⟩
  slotsSet2 s 4 5 pt.1 (feCnegPWords pt.2 (ext.2.getLsbD 0))

/-- Pure 8-slot result of `comb4c_madd_step(w0, w1, jEff)` using `(tblLo, tblHi)`. -/
def combMaddStepSlots (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (jEff : Nat) (s : Fin 8 → List (BitVec 32)) :
    Fin 8 → List (BitVec 32) :=
  evalBcSlots xyzzMaddBcOps (combMaddStepMid tblLo tblHi w0 w1 jEff s)

/-- Exact private-FIFO I/O trace of `comb4c_madd_step`. -/
def combMaddStepIoOps (fid : FifoId)
    (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (jEff : Nat) (s : Fin 8 → List (BitVec 32)) : List BioIoOp :=
  maddOpsIoOps fid slMaddOps (combMaddStepMid tblLo tblHi w0 w1 jEff s)

/-- Exact secret-independent PC trace of `comb4c_madd_step` (completely independent of `w0, w1,
jEff`!). -/
noncomputable def combMaddStepPcs (cid : CoreId) : List (BitVec 32) :=
  let b := combMaddBase cid
  ([0x00, 0x02, 0x04, 0x06]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32) ++
  ([0x08, 0x0a, 0x0e, 0x10, 0x12, 0x14, 0x16, 0x18]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32) ++
  slMaddPcs cid

private noncomputable def combMaddProInsns : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-8))⟩),
    (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩),
    (2, ⟨.SW .a2 ⟨.sp, .int64 4⟩⟩) ]

private noncomputable def combMaddMidInsns (cid : CoreId) : List (Nat × Instr) :=
  [ (2, ⟨.LUI .a1 (.int64 1)⟩),
    (4, ⟨.ADDI .a1 .a1 (.int64 (tblLoImm cid))⟩),
    (2, ⟨.LW .a3 ⟨.sp, .int64 4⟩⟩),
    (2, ⟨.ANDI .a3 .a3 (.int64 8)⟩),
    (2, ⟨.SLLI .a3 .a3 6⟩),
    (2, ⟨.ADD .a1 .a1 .a3⟩),
    (2, ⟨.ADDI .a0 .sp (.int64 136)⟩) ]

private theorem c01_combMadd_checks {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    let b := combMaddBase cid
    let lutOff : Int64 := if cid.val = 0 then -188 else -424
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 b)
      combMaddProInsns = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x06)) =
      some (2, ⟨.JAL .ra (.int64 (-50))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x08))
      (combMaddMidInsns cid) = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x18)) =
      some (2, ⟨.JAL .ra (.int64 lutOff)⟩) ∧
    (([0x00, 0x02, 0x04, 0x06]).map fun d => BitVec.ofNat 32 (b + d)).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    (([0x08, 0x0a, 0x0e, 0x10, 0x12, 0x14, 0x16, 0x18]).map fun d => BitVec.ofNat 32 (b + d)).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      by decide +kernel, by decide +kernel⟩

private theorem sep_comb_foc_lo (Stk A B SRest X Y TRest O R : Mem 32 → Prop) :
    (Stk ⋆ (A ⋆ B ⋆ SRest) ⋆ (X ⋆ Y ⋆ TRest) ⋆ O ⋆ R) =
    (A ⋆ B ⋆ X ⋆ Y ⋆ (Stk ⋆ SRest ⋆ TRest ⋆ O ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l SRest X, Std.ExtHashMap.sep_comm_l SRest Y,
    Std.ExtHashMap.sep_comm_l Stk A, Std.ExtHashMap.sep_comm_l Stk B,
    Std.ExtHashMap.sep_comm_l Stk X, Std.ExtHashMap.sep_comm_l Stk Y]

private theorem sep_comb_foc_hi (Stk A B SRest O X Y TRest R : Mem 32 → Prop) :
    (Stk ⋆ (A ⋆ B ⋆ SRest) ⋆ O ⋆ (X ⋆ Y ⋆ TRest) ⋆ R) =
    (A ⋆ B ⋆ X ⋆ Y ⋆ (Stk ⋆ SRest ⋆ O ⋆ TRest ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l O X, Std.ExtHashMap.sep_comm_l O Y,
    Std.ExtHashMap.sep_comm_l SRest X, Std.ExtHashMap.sep_comm_l SRest Y,
    Std.ExtHashMap.sep_comm_l Stk A, Std.ExtHashMap.sep_comm_l Stk B,
    Std.ExtHashMap.sep_comm_l Stk X, Std.ExtHashMap.sep_comm_l Stk Y]

private theorem combMadd_step1 {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp ra w0 w1 stk0 stk1 stk2 stk3 stk4 : BitVec 32} {jEff : Nat}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combMaddBase cid))
    (ha0 : ks₀.data.regs.get .a0 = w0) (ha1 : ks₀.data.regs.get .a1 = w1)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 jEff)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (halSp : isAligned .W32 sp = true)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec stk3).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) :
    let b := combMaddBase cid
    ∃ (c1 : BioCoreState) (sh1 : BioSharedState) (ks1 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec cid c₀ sh₀ clks c1 sh1 []
          (([0x00, 0x02, 0x04, 0x06]).map fun d => BitVec.ofNat 32 (b + d))) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c1 sh1 ks1 ∧
      ks1.pc = pcAt (combExtBase cid) 0 ∧
      (ks1.data.dmem =⋆
        Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
        Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
        Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
        Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) ∧
      ks1.data.regs.get .a0 = w0 ∧ ks1.data.regs.get .a1 = w1 ∧
      ks1.data.regs.get .a2 = BitVec.ofNat 32 jEff ∧
      ks1.data.regs.get .sp = sp + (-8#32) ∧ ks1.data.regs.get .ra = BitVec.ofNat 32 (b + 8) ∧
      (∀ a : BitVec 32, a ∈ ks1.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh1 ∧ sh1.fifos = sh₀.fifos := by
  let b := combMaddBase cid
  let sp' := sp + (-8#32)
  have hsp'p4 : sp' + 4#32 = sp + (-4#32) := by dsimp only [sp']; wnf_omega
  have halSp' : isAligned .W32 sp' = true := by
    have h8 : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by dsimp only [sp']; congr 1
    rw [h8]; exact isAligned_w32_add halSp (2 ^ 32 - 8) (by decide)
  obtain ⟨hcPro, hfdExt, _, _, hpPro, _⟩ := c01_combMadd_checks hcid
  let LPro : LeakTrace 32 :=
    [ .fetch (BitVec.ofNat 32 b) 2,
      .fetch (BitVec.ofNat 32 (b + 2)) 2, .store sp' .W32,
      .fetch (BitVec.ofNat 32 (b + 4)) 2, .store (sp + (-4#32)) .W32,
      .fetch (BitVec.ofNat 32 (b + 6)) 2, .jump ]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hP1, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := LPro) (pcs := ([0x00, 0x02, 0x04,
      0x06]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks =>
        ks.pc = pcAt (combExtBase cid) 0 ∧
        (ks.data.dmem =⋆
          Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
          Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
          Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
          Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) ∧
        ks.data.regs.get .a0 = w0 ∧ ks.data.regs.get .a1 = w1 ∧
        ks.data.regs.get .a2 = BitVec.ofNat 32 jEff ∧
        ks.data.regs.get .sp = sp' ∧ ks.data.regs.get .ra = BitVec.ofNat 32 (b + 8))
      hrel₀ hlocal₀ (by
        simp [LPro, fetchPcsOfLeak]) hpPro (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ ha0 ha1 ha2 hsp hra hmem
        dsimp only at hpc₀ ha0 ha1 ha2 hsp hra hmem
        subst hpc₀
        have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st1 => st1.ms.pc = pcAt 0#32 (b + 6) ∧
              (st1.ms.data.dmem =⋆
                Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
                Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
                Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆
                CombTblAt (tblHiAddr cid) tblHi ⋆ R) ∧
              st1.ms.data.regs.get .a0 = w0 ∧ st1.ms.data.regs.get .a1 = w1 ∧
              st1.ms.data.regs.get .a2 = BitVec.ofNat 32 jEff ∧ st1.ms.data.regs.get .sp = sp' ∧
              st1.leak = [.fetch (BitVec.ofNat 32 b) 2, .fetch (BitVec.ofNat 32 (b + 2)) 2,
                .store sp' .W32, .fetch (BitVec.ofNat 32 (b + 4)) 2,
                .store (sp + (-4#32)) .W32])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 b⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcPro (by
            unfold combMaddProInsns
            refine sl_addi (v := sp') (by rw [hsp]; rfl) fun r1 hr1 => ?_
            refine sl_sw (a := sp') (val := ra) (old := stk3)
              (R := Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
                Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆
                CombTblAt (tblHiAddr cid) tblHi ⋆ R)
              (by rw [hr1, RegFile.get_set_same _ (by decide),
                show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
              (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hra])
              (by dsimp only [sp']; ecancel) halSp' fun dm1 hdm1 => ?_
            refine sl_sw (a := sp + (-4#32)) (val := BitVec.ofNat 32 jEff) (old := stk4)
              (R := Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At sp') ⋆
                Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆
                CombTblAt (tblHiAddr cid) tblHi ⋆ R)
              (by rw [hr1, RegFile.get_set_same _ (by decide)]; exact hsp'p4)
              (by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha2])
              (by ecancel) (hsp'p4 ▸ isAligned_w32_add halSp' 4 (by decide)) fun dm2 hdm2 => ?_
            refine ⟨by congr 1, by dsimp only [sp'] at hdm2; ecancel,
              by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha0],
              by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha1],
              by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha2],
              by rw [hr1, RegFile.get_set_same _ (by decide)],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ h1 fun st1 ⟨hp1, hdm1, ha01, ha11, ha21, hsp1, hl1⟩ => ?_
        rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
        dsimp only at hp1 hdm1 ha01 ha11 ha21 hsp1 hl1
        rw [hp1, hl1]
        refine byteStepCT_jal_step (tgtOff := (combExtBase cid).toNat) hfdExt
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨by
            dsimp only; unfold pcAt
            rw [BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq], hdm1,
          by rw [RegFile.get_set_of_ne _ (by decide), ha01],
          by rw [RegFile.get_set_of_ne _ (by decide), ha11],
          by rw [RegFile.get_set_of_ne _ (by decide), ha21],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp1],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl |
            rfl <;> decide +kernel⟩,
          by simp [LPro, b, BitVec.zero_add]⟩)
  rcases hP1 with ⟨hpc1, hmem1, ha01, ha11, ha21, hsp1, hra1⟩
  exact ⟨c1, sh1, ks1, fun clks hlen => hE1 clks (by simpa using hlen), hrel1, hpc1, hmem1,
    ha01, ha11, ha21, hsp1, hra1, hdom1, hoff1, hfif1⟩

private theorem combMadd_step3 {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c2 : BioCoreState} {sh2 : BioSharedState} {ks2 : MachineState 32}
    {sp ra w0 w1 stk0 stk1 stk2 : BitVec 32} {jEff : Nat}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel2 : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c2 sh2 ks2)
    (hloc2 : BioLocalSramDom ks2.data.dmem)
    (hjLt : jEff < 16)
    (hpc2 : ks2.pc = Int64.ofBitVec ((BitVec.ofNat 32 (combMaddBase cid + 8)).zeroExtend 64))
    (ha22 : ks2.data.regs.get .a2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).1)
    (ht22 : ks2.data.regs.get .t2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).2)
    (hsp2 : ks2.data.regs.get .sp = sp + (-8#32))
    (halSp : isAligned .W32 sp = true)
    (hmem2 : ks2.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) :
    let b := combMaddBase cid
    let tblSelAddr : BitVec 32 := if jEff < 8 then tblLoAddr cid else tblHiAddr cid
    ∃ (c3 : BioCoreState) (sh3 : BioSharedState) (ks3 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = 8 →
        CoreIoExec cid c2 sh2 clks c3 sh3 []
          (([0x08, 0x0a, 0x0e, 0x10, 0x12, 0x14, 0x16, 0x18]).map fun d =>
            BitVec.ofNat 32 (b + d))) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c3 sh3 ks3 ∧
      ks3.pc = pcAt (cnegLutBase cid) 84 ∧ ks3.data.dmem = ks2.data.dmem ∧
      ks3.data.regs.get .a0 = sp + 128#32 ∧ ks3.data.regs.get .a1 = tblSelAddr ∧
      ks3.data.regs.get .a2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).1 ∧
      ks3.data.regs.get .t2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).2 ∧
      ks3.data.regs.get .sp = sp + (-8#32) ∧
      ks3.data.regs.get .ra = BitVec.ofNat 32 (slMaddBase cid) ∧
      (∀ a : BitVec 32, a ∈ ks3.data.dmem ↔ a ∈ ks2.data.dmem) ∧
      bioOffDmemPreserved cid ks2.data.dmem sh2 sh3 ∧ sh3.fifos = sh2.fifos := by
  let b := combMaddBase cid
  let sp' := sp + (-8#32)
  have hsp'p4 : sp' + 4#32 = sp + (-4#32) := by dsimp only [sp']; wnf_omega
  have hsp'p136 : sp' + 136#32 = sp + 128#32 := by dsimp only [sp']; wnf_omega
  have halSp' : isAligned .W32 sp' = true := by
    have h8 : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by dsimp only [sp']; congr 1
    rw [h8]; exact isAligned_w32_add halSp (2 ^ 32 - 8) (by decide)
  obtain ⟨_, _, hcMid, hfdLut, _, hpMid⟩ := c01_combMadd_checks hcid
  let tblSelAddr : BitVec 32 := if jEff < 8 then tblLoAddr cid else tblHiAddr cid
  have hTblBit : (0x1000#32 + (tblLoImm cid).toBitVec.setWidth 32) +
      (((BitVec.ofNat 32 jEff &&& 8#32) <<< 6)) = tblSelAddr := by
    have hLo : 0x1000#32 + (tblLoImm cid).toBitVec.setWidth 32 = tblLoAddr cid := by
      rcases hcid with rfl | rfl <;> decide +kernel
    have hDiff : tblLoAddr cid + 512#32 = tblHiAddr cid := by
      rcases hcid with rfl | rfl <;> decide +kernel
    rw [hLo]
    dsimp only [tblSelAddr]
    split
    · rename_i hlt
      have h0 : (BitVec.ofNat 32 jEff &&& 8#32) <<< 6 = 0#32 := by
        have h1 : jEff = 0 ∨ jEff = 1 ∨ jEff = 2 ∨ jEff = 3 ∨ jEff = 4 ∨ jEff = 5 ∨ jEff = 6 ∨
          jEff = 7 := by omega
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h0, BitVec.add_zero]
    · rename_i hge
      have h512 : (BitVec.ofNat 32 jEff &&& 8#32) <<< 6 = 512#32 := by
        have h1 : jEff = 8 ∨ jEff = 9 ∨ jEff = 10 ∨ jEff = 11 ∨ jEff = 12 ∨ jEff = 13 ∨ jEff = 14 ∨
          jEff = 15 := by omega
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h512, hDiff]
  let LMid : LeakTrace 32 :=
    [ .fetch (BitVec.ofNat 32 (b + 0x08)) 2, .fetch (BitVec.ofNat 32 (b + 0x0a)) 4,
      .fetch (BitVec.ofNat 32 (b + 0x0e)) 2, .load (sp + (-4#32)) .W32,
      .fetch (BitVec.ofNat 32 (b + 0x10)) 2, .fetch (BitVec.ofNat 32 (b + 0x12)) 2,
      .fetch (BitVec.ofNat 32 (b + 0x14)) 2, .fetch (BitVec.ofNat 32 (b + 0x16)) 2,
      .fetch (BitVec.ofNat 32 (b + 0x18)) 2, .jump ]
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hP3, hdom3, hoff3, hfif3⟩ :=
    step_pure_ev (L := LMid)
      (pcs := ([0x08, 0x0a, 0x0e, 0x10, 0x12, 0x14, 0x16, 0x18]).map fun d =>
        BitVec.ofNat 32 (b + d))
      (P := fun ks =>
        ks.pc = pcAt (cnegLutBase cid) 84 ∧ ks.data.dmem = ks2.data.dmem ∧
        ks.data.regs.get .a0 = sp + 128#32 ∧ ks.data.regs.get .a1 = tblSelAddr ∧
        ks.data.regs.get .a2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).1 ∧
        ks.data.regs.get .t2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).2 ∧
        ks.data.regs.get .sp = sp' ∧ ks.data.regs.get .ra = BitVec.ofNat 32 (slMaddBase cid))
      hrel2 hloc2 (by
        simp [LMid, fetchPcsOfLeak]) hpMid (by
        rcases hks2 : ks2 with ⟨⟨rf2, dm2, csrs2⟩, pc2⟩
        rw [hks2] at hpc2 ha22 ht22 hsp2 hmem2
        dsimp only at hpc2 ha22 ht22 hsp2 hmem2
        have hpc2' : pc2 = pcAt 0#32 (b + 8) := by
          rw [hpc2]; unfold pcAt; rw [BitVec.zero_add]
        rw [hpc2']
        have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st1 => st1.ms.pc = pcAt 0#32 (b + 0x18) ∧ st1.ms.data.dmem = dm2 ∧
              st1.ms.data.regs.get .a0 = sp + 128#32 ∧ st1.ms.data.regs.get .a1 = tblSelAddr ∧
              st1.ms.data.regs.get .a2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).1 ∧
              st1.ms.data.regs.get .t2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).2 ∧
              st1.ms.data.regs.get .sp = sp' ∧
              st1.leak = [.fetch (BitVec.ofNat 32 (b + 0x08)) 2,
                .fetch (BitVec.ofNat 32 (b + 0x0a)) 4, .fetch (BitVec.ofNat 32 (b + 0x0e)) 2,
                .load (sp + (-4#32)) .W32, .fetch (BitVec.ofNat 32 (b + 0x10)) 2,
                .fetch (BitVec.ofNat 32 (b + 0x12)) 2, .fetch (BitVec.ofNat 32 (b + 0x14)) 2,
                .fetch (BitVec.ofNat 32 (b + 0x16)) 2])
            ⟨⟨⟨rf2, dm2, csrs2⟩, pcAt 0#32 (b + 8)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcMid (by
            unfold combMaddMidInsns
            refine sl_lui (v := 0x1000#32) (by decide) fun r1 hr1 => ?_
            refine sl_addi (v := 0x1000#32 + (tblLoImm cid).toBitVec.setWidth 32) (by
              rw [hr1, RegFile.get_set_same _ (by decide)]) fun r2 hr2 => ?_
            refine sl_lw (a := sp + (-4#32)) (v := BitVec.ofNat 32 jEff)
              (R := Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
                Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆
                CombTblAt (tblHiAddr cid) tblHi ⋆ R)
              (by
                rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp2]; exact hsp'p4)
              (by ecancel) (hsp'p4 ▸ isAligned_w32_add halSp' 4 (by decide))
              fun r3 hr3 => ?_
            refine sl_andi (v := BitVec.ofNat 32 jEff &&& 8#32) (by
              rw [hr3, RegFile.get_set_same _ (by decide)]; rfl) fun r4 hr4 => ?_
            refine sl_slli (v := (BitVec.ofNat 32 jEff &&& 8#32) <<< 6) (by decide) (by
              rw [hr4, RegFile.get_set_same _ (by decide)]) fun r5 hr5 => ?_
            refine sl_add (v := tblSelAddr) (by
              have hA1 : r5.get .a1 = 0x1000#32 + (tblLoImm cid).toBitVec.setWidth 32 := by
                rw [hr5, RegFile.get_set_of_ne _ (by decide), hr4,
                  RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
                  hr2, RegFile.get_set_same _ (by decide)]
              have hA3 : r5.get .a3 = (BitVec.ofNat 32 jEff &&& 8#32) <<< 6 := by
                rw [hr5, RegFile.get_set_same _ (by decide)]
              rw [hA1, hA3]
              exact hTblBit) fun r6 hr6 => ?_
            refine sl_addi (v := sp + 128#32) (by
              rw [hr6, RegFile.get_set_of_ne _ (by decide), hr5,
                RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
                hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
                hsp2]; exact hsp'p136) fun r7 hr7 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr7, RegFile.get_set_same _ (by decide)],
              by rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6,
                RegFile.get_set_same _ (by decide)],
              by rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6,
                RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
                hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
                hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ha22],
              by rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6,
                RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
                hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
                hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ht22],
              by rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6,
                RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
                hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
                hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp2],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ h1 fun st1 ⟨hp1, hdm1, ha01, ha11, ha21, ht21, hsp1,
          hl1⟩ => ?_
        rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
        dsimp only at hp1 hdm1 ha01 ha11 ha21 ht21 hsp1 hl1
        rw [hp1, hdm1, hl1]
        refine byteStepCT_jal_step (tgtOff := (cnegLutBase cid).toNat + 84) hfdLut
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨by
            dsimp only; unfold pcAt
            rw [BitVec.zero_add]; congr 2, rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha01],
          by rw [RegFile.get_set_of_ne _ (by decide), ha11],
          by rw [RegFile.get_set_of_ne _ (by decide), ha21],
          by rw [RegFile.get_set_of_ne _ (by decide), ht21],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp1],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl |
            rfl <;> decide +kernel⟩,
          by simp [LMid, b, BitVec.zero_add]⟩)
  rcases hP3 with ⟨hpc3, hdm3, ha03, ha13, ha23, ht23, hsp3, hra3⟩
  exact ⟨c3, sh3, ks3, fun clks hlen => hE3 clks (by simpa using hlen), hrel3, hpc3, hdm3,
    ha03, ha13, ha23, ht23, hsp3, hra3, hdom3, hoff3, hfif3⟩

private theorem combMadd_step4 {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c3 : BioCoreState} {sh3 : BioSharedState} {ks3 : MachineState 32}
    {sp ra w0 w1 stk0 stk1 stk2 : BitVec 32} {jEff : Nat}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel3 : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c3 sh3 ks3)
    (hloc3 : BioLocalSramDom ks3.data.dmem)
    (hjLt : jEff < 16)
    (hsWf : Slots8Wf s) (hLoWf : CombTblWf tblLo) (hHiWf : CombTblWf tblHi)
    (hpc3 : ks3.pc = pcAt (cnegLutBase cid) 84)
    (ha03 : ks3.data.regs.get .a0 = sp + 128#32)
    (ha13 : ks3.data.regs.get .a1 = if jEff < 8 then tblLoAddr cid else tblHiAddr cid)
    (ha23 : ks3.data.regs.get .a2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).1)
    (ht23 : ks3.data.regs.get .t2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).2)
    (hsp3 : ks3.data.regs.get .sp = sp + (-8#32))
    (hra3 : ks3.data.regs.get .ra = BitVec.ofNat 32 (slMaddBase cid))
    (halSp : isAligned .W32 sp = true)
    (hmem3 : ks3.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) :
    let pcs := fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32)
    ∃ (c4 : BioCoreState) (sh4 : BioSharedState) (ks4 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c3 sh3 clks c4 sh4 [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c4 sh4 ks4 ∧
      ks4.pc = pcAt 0#32 (slMaddBase cid) ∧
      (ks4.data.dmem =⋆
        Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
        Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
        Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
        Slots8At sp (combMaddStepMid tblLo tblHi w0 w1 jEff s) ⋆
        (CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R)) ∧
      ks4.data.regs.get .sp = sp + (-8#32) ∧
      (∀ a : BitVec 32, a ∈ ks4.data.dmem ↔ a ∈ ks3.data.dmem) ∧
      bioOffDmemPreserved cid ks3.data.dmem sh3 sh4 ∧ sh4.fifos = sh3.fifos := by
  let tblSelAddr : BitVec 32 := if jEff < 8 then tblLoAddr cid else tblHiAddr cid
  let idx := (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).1
  let negM := (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).2
  have hidxLt : idx.toNat < 8 := comb4cExtractSpec_idx_lt w0 w1 (BitVec.ofNat 32 jEff)
  let iFin : Fin 8 := ⟨idx.toNat, hidxLt⟩
  let tblSel := if jEff < 8 then tblLo else tblHi
  have hSelWf : CombTblWf tblSel := by dsimp only [tblSel]; split <;> assumption
  obtain ⟨TRest, hTFoc⟩ := combTblAt_focus tblSelAddr tblSel iFin
  have hmod16 : jEff % 16 = jEff := Nat.mod_eq_of_lt hjLt
  let Stk5 : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
    Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
    Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
    Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
    Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32)))
  let SRest45 : Mem 32 → Prop :=
    WordsAt (slotAddr sp 0) (s 0) ⋆ WordsAt (slotAddr sp 1) (s 1) ⋆
    WordsAt (slotAddr sp 2) (s 2) ⋆ WordsAt (slotAddr sp 3) (s 3) ⋆
    WordsAt (slotAddr sp 6) (s 6) ⋆ WordsAt (slotAddr sp 7) (s 7)
  let Rlut : Mem 32 → Prop :=
    if jEff < 8 then Stk5 ⋆ SRest45 ⋆ TRest ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R
    else Stk5 ⋆ SRest45 ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ TRest ⋆ R
  have hmem3Foc : ks3.data.dmem =⋆
      WordsAt (sp + 128#32) (s 4) ⋆ WordsAt (sp + 128#32 + 32#32) (s 5) ⋆
      WordsAt (tblSelAddr + BitVec.ofNat 32 (64 * idx.toNat)) (tblSel iFin).1 ⋆
      WordsAt (tblSelAddr + BitVec.ofNat 32 (64 * idx.toNat) + 32#32) (tblSel iFin).2 ⋆ Rlut := by
    have h1 : (Stk5 ⋆ Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆
        CombTblAt (tblHiAddr cid) tblHi ⋆ R) ks3.data.dmem := by
      simpa only [Stk5, Std.ExtHashMap.sep_assoc] using hmem3
    have h45 : Slots8At sp s =
        (WordsAt (sp + 128#32) (s 4) ⋆ WordsAt (sp + 128#32 + 32#32) (s 5) ⋆ SRest45) := by
      rw [slots8At_focus45 sp s]; simp only [SRest45, Std.ExtHashMap.sep_assoc]
    rw [h45] at h1
    by_cases hlt : jEff < 8
    · dsimp only [tblSelAddr, tblSel, Rlut, iFin] at hTFoc ⊢
      simp only [hlt, ↓reduceIte] at hTFoc ⊢
      rw [hTFoc, sep_comb_foc_lo] at h1
      exact h1
    · dsimp only [tblSelAddr, tblSel, Rlut, iFin] at hTFoc ⊢
      simp only [hlt, ↓reduceIte] at hTFoc ⊢
      rw [hTFoc, sep_comb_foc_hi] at h1
      exact h1
  have ha23' : ks3.data.regs.get .a2 = BitVec.ofNat 32 idx.toNat := by
    rw [ha23, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have halTblSel : isAligned .W32 tblSelAddr = true := by
    dsimp only [tblSelAddr]; split <;> rcases hcid with rfl | rfl <;> decide
  obtain ⟨c4, sh4, ks4, hE4, hrel4, hpc4, hmem4, _, hoth4, hdom4, hoff4⟩ :=
    c01_lut8_cneg_io hrel3 hloc3 hpc3 hidxLt (hsWf 4) (hsWf 5)
      (hSelWf iFin).1 (hSelWf iFin).2 ha03 ha13 ha23' ht23 hra3
      (isAligned_w32_add halSp 128 (by decide)) halTblSel
      (by rcases hcid with rfl | rfl <;> decide) hmem3Foc
  have hfif4 : sh4.fifos = sh3.fifos :=
    (hE4 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
  let sMid := slotsSet2 s 4 5 (tblSel iFin).1 (feCnegPWords (tblSel iFin).2 (negM.getLsbD 0))
  have hMidEq : sMid = combMaddStepMid tblLo tblHi w0 w1 jEff s := by
    unfold combMaddStepMid
    dsimp only [sMid, tblSel, iFin, idx, negM]
    rw [hmod16]
  have hmem4' : ks4.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
      Slots8At sp (combMaddStepMid tblLo tblHi w0 w1 jEff s) ⋆
      (CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) := by
    rw [← hMidEq]
    have h45m : Slots8At sp sMid =
        (WordsAt (sp + 128#32) (tblSel iFin).1 ⋆
         WordsAt (sp + 128#32 + 32#32) (feCnegPWords (tblSel iFin).2 (negM.getLsbD 0)) ⋆
           SRest45) := by
      rw [slots8At_focus45 sp sMid]
      dsimp only [sMid, slotsSet2, slotsSet, SRest45]
      simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
    have hComb : (Stk5 ⋆ Slots8At sp sMid ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆
        CombTblAt (tblHiAddr cid) tblHi ⋆ R) ks4.data.dmem := by
      rw [h45m]
      by_cases hlt : jEff < 8
      · dsimp only [tblSelAddr, tblSel, Rlut, iFin] at hTFoc hmem4 ⊢
        simp only [hlt, ↓reduceIte] at hTFoc hmem4 ⊢
        rw [hTFoc, sep_comb_foc_lo]
        exact hmem4
      · dsimp only [tblSelAddr, tblSel, Rlut, iFin] at hTFoc hmem4 ⊢
        simp only [hlt, ↓reduceIte] at hTFoc hmem4 ⊢
        rw [hTFoc, sep_comb_foc_hi]
        exact hmem4
    simpa only [Stk5, Std.ExtHashMap.sep_assoc] using hComb
  refine ⟨c4, sh4, ks4, hE4, hrel4, by rw [hpc4]; unfold pcAt; rw [BitVec.zero_add], hmem4',
    (hoth4 .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hsp3, hdom4, hoff4, hfif4⟩

theorem coreIoExec_forall_nil_left {cid : CoreId}
    {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h1 : ∀ clks : List (BitVec 30), clks.length = pcs₁.length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ [] pcs₁)
    (h2 : ∀ clks : List (BitVec 30), clks.length = pcs₂.length →
      CoreIoExec cid c₁ sh₁ clks c₂ sh₂ ops₂ pcs₂) :
    ∀ clks : List (BitVec 30), clks.length = (pcs₁ ++ pcs₂).length →
      CoreIoExec cid c₀ sh₀ clks c₂ sh₂ ops₂ (pcs₁ ++ pcs₂) := fun clks hl => by
  have h := coreIoExec_forall_trans h1 h2 clks hl
  rw [List.nil_append] at h
  exact h

/-- **Unified `comb4c_madd_step` (`c0: 0x071c`, `c1: 0x07e0`) Theorem.** -/
theorem c01_comb4c_madd_step_io {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp ra w0 w1 stk0 stk1 stk2 stk3 stk4 : BitVec 32} {jEff : Nat}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combMaddBase cid))
    (hjLt : jEff < 16)
    (hsWf : Slots8Wf s) (hLoWf : CombTblWf tblLo) (hHiWf : CombTblWf tblHi)
    (ha0 : ks₀.data.regs.get .a0 = w0) (ha1 : ks₀.data.regs.get .a1 = w1)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 jEff)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec stk3).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆ CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (stk0' stk1' stk2' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (combMaddStepPcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (combMaddStepIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 jEff s) (combMaddStepPcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec stk0').At (sp + (-20#32))) ⋆
        Eq ((UInt32.ofBitVec stk1').At (sp + (-16#32))) ⋆
        Eq ((UInt32.ofBitVec stk2').At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
        Slots8At sp (combMaddStepSlots tblLo tblHi w0 w1 jEff s) ⋆
        CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := combMaddBase cid
  -- 1. Prologue (`b .. b + 0x06`, `jal comb4c_extract`)
  obtain ⟨c1, sh1, ks1, hE1_0, hrel1, hpc1, hmem1, ha01, ha11, ha21, hsp1, hra1,
      hdom1, hoff1, hfif1⟩ :=
    combMadd_step1 hcid hrel₀ hlocal₀ hpc₀ ha0 ha1 ha2 hsp hra halSp hmem
  have hE1 : ∀ clks : List (BitVec 30),
      clks.length = (([0x00, 0x02, 0x04, 0x06]).map fun d => BitVec.ofNat 32 (b + d)).length →
      CoreIoExec cid c₀ sh₀ clks c1 sh1 []
        (([0x00, 0x02, 0x04, 0x06]).map fun d => BitVec.ofNat 32 (b + d)) :=
    fun clks hl => hE1_0 clks (by simpa using hl)
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom1
  -- 2. `comb4c_extract`
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hdm2, ha22_0, ht22_0, hoth2, hoff2⟩ :=
    c01_comb4c_extract_io hrel1 hloc1 hpc1 hra1 (by rcases hcid with rfl | rfl <;> decide)
  have ha22 : ks2.data.regs.get .a2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).1 := by
    simpa only [comb4cExtractSpec, ha01, ha11, ha21] using ha22_0
  have ht22 : ks2.data.regs.get .t2 = (comb4cExtractSpec w0 w1 (BitVec.ofNat 32 jEff)).2 := by
    simpa only [comb4cExtractSpec, ha01, ha11, ha21] using ht22_0
  have hdom2 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks1.data.dmem := fun _ => by rw [hdm2]
  have hfif2 : sh2.fifos = sh1.fifos :=
    (hE2 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
  have hsp2 : ks2.data.regs.get .sp = sp + (-8#32) :=
    (hoth2 .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp1
  -- 3. Mid setup (`b + 0x08 .. b + 0x18`, `jal lut8_cneg`)
  obtain ⟨c3, sh3, ks3, hE3_0, hrel3, hpc3, hdm3, ha03, ha13, ha23, ht23, hsp3, hra3,
      hdom3, hoff3, hfif3⟩ :=
    combMadd_step3 hcid hrel2 (bioLocalSramDom_of_iff hloc1 hdom2) hjLt hpc2 ha22 ht22 hsp2 halSp
      (hdm2 ▸ hmem1)
  have hE3 : ∀ clks : List (BitVec 30),
      clks.length = (([0x08, 0x0a, 0x0e, 0x10, 0x12, 0x14, 0x16, 0x18]).map fun d =>
        BitVec.ofNat 32 (b + d)).length →
      CoreIoExec cid c2 sh2 clks c3 sh3 []
        (([0x08, 0x0a, 0x0e, 0x10, 0x12, 0x14, 0x16, 0x18]).map fun d =>
          BitVec.ofNat 32 (b + d)) :=
    fun clks hl => hE3_0 clks (by simpa using hl)
  have hloc3 : BioLocalSramDom ks3.data.dmem :=
    bioLocalSramDom_of_iff (bioLocalSramDom_of_iff hloc1 hdom2) hdom3
  -- 4. `lut8_cneg` into slots `(4, 5)`
  obtain ⟨c4, sh4, ks4, hE4, hrel4, hpc4, hmem4, hsp4, hdom4, hoff4, hfif4⟩ :=
    combMadd_step4 hcid hrel3 hloc3 hjLt hsWf hLoWf hHiWf hpc3 ha03 ha13 ha23 ht23 hsp3 hra3 halSp
      (hdm3 ▸ hdm2 ▸ hmem1)
  -- 5. Fall-through to `sl_xyzz_madd`
  have hMidWf : Slots8Wf (combMaddStepMid tblLo tblHi w0 w1 jEff s) := by
    unfold combMaddStepMid; dsimp only
    refine slots8Wf_set2 hsWf ?_ (by unfold feCnegPWords; rfl)
    split
    · exact (hLoWf _).1
    · exact (hHiWf _).1
  obtain ⟨c5, sh5, ks5, st0', st1', st2', hE5, hrel5, hpc5, hmem5, hsp5, hra5,
      hfif5, hfoth5, hdom5, hoff5⟩ :=
    c01_sl_xyzz_madd_io hcid hrel4 (bioLocalSramDom_of_iff hloc3 hdom4) hpc4 hMidWf hsp4
      hslotNe0 halSp hraEven hmem4 (by rw [hfif4, hfif3, hfif2, hfif1]; exact hfifEmpty)
  -- Stitch all 5 segments via `coreIoExec_forall_nil_left` (zero `whnf` on `maddOpsIoOps`!)
  have hEall := coreIoExec_forall_nil_left hE1 (coreIoExec_forall_nil_left hE2
    (coreIoExec_forall_nil_left hE3 (coreIoExec_forall_nil_left hE4 hE5)))
  have hPcsEq : (([0x00, 0x02, 0x04, 0x06]).map fun d => BitVec.ofNat 32 (b + d)) ++
      (fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32) ++
        ((([0x08, 0x0a, 0x0e, 0x10, 0x12, 0x14, 0x16,
          0x18]).map fun d => BitVec.ofNat 32 (b + d)) ++
          (fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32) ++
            slMaddPcs cid))) = combMaddStepPcs cid := by
    unfold combMaddStepPcs
    simp only [b, List.append_assoc]
  have hEall' : ∀ clks : List (BitVec 30), clks.length = (combMaddStepPcs cid).length →
      CoreIoExec cid c₀ sh₀ clks c5 sh5
        (combMaddStepIoOps (c01PrivFifo cid) tblLo tblHi w0 w1 jEff s) (combMaddStepPcs cid) := by
    rw [← hPcsEq]
    exact hEall
  have hflt : ∀ {ca cb sha shb ops pcs},
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid ca sha clks cb shb ops pcs) → shb.filter = sha.filter := fun h =>
    ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
      (applyBioIoOps_filter _ _)
  have hdom12 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom2 a).trans (hdom1 a)
  have hdom13 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom3 a).trans (hdom12 a)
  have hdom14 : ∀ a, a ∈ ks4.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom4 a).trans (hdom13 a)
  have hoffAll : bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh5 :=
    bioOffDmemPreserved_trans hdom14
      ((hflt hE4).trans ((hflt hE3).trans ((hflt hE2).trans (hflt hE1))))
      (bioOffDmemPreserved_trans hdom13 ((hflt hE3).trans ((hflt hE2).trans (hflt hE1)))
        (bioOffDmemPreserved_trans hdom12 ((hflt hE2).trans (hflt hE1))
          (bioOffDmemPreserved_trans hdom1 (hflt hE1) hoff1 hoff2) hoff3) hoff4) hoff5
  have hmem5' : ks5.data.dmem =⋆
      Eq ((UInt32.ofBitVec st0').At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec st1').At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec st2').At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 jEff)).At (sp + (-4#32))) ⋆
      Slots8At sp (combMaddStepSlots tblLo tblHi w0 w1 jEff s) ⋆
      CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R := by
    unfold combMaddStepSlots
    simpa only [Std.ExtHashMap.sep_assoc] using hmem5
  exact ⟨c5, sh5, ks5, st0', st1', st2', hEall', hrel5, hpc5, hmem5', hsp5, hra5, hfif5,
    fun f hf => (hfoth5 f hf).trans (by rw [hfif4, hfif3, hfif2, hfif1]),
    fun a => (hdom5 a).trans (hdom14 a), hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
