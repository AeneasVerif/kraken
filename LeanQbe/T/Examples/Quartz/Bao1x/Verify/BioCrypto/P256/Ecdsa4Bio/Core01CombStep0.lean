/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01Comb
import Kraken.RISCV.Regs
import Kraken.SeparationTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 Phase 1 `COMB_RUN_4C` Step 0 (`Ecdsa4Bio.Core01CombStep0`)

Verifies Step 0 (`j = 7`) of `COMB_RUN_4C` (`c0: 0x089c..0x08d4`, `c1: 0x08da..0x0912`) **ONCE**
for both `p256_4core_c0` and `p256_4core_c1`, along with the shared `CombRunMem` memory frame and
instruction-decode bundle for `Core01CombRun`.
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

/-- Entry offset of `COMB_RUN_4C` on Core 0 (`0x089c`) and Core 1 (`0x08da`). -/
def combRunBase (cid : CoreId) : Nat :=
  if cid.val = 0 then 0x89c else 0x8da

/-- Stack offset of `w0` (`c0: 264`, `c1: 256`). -/
def combW0Off (cid : CoreId) : Nat :=
  if cid.val = 0 then 264 else 256

/-- Stack offset of loop counter `j` (`c0: 272`, `c1: 264`). -/
def combJOff (cid : CoreId) : Nat :=
  if cid.val = 0 then 272 else 264

/-- Signed 12-bit `%lo(bc_dbl)` immediate (`c0: -1464`, `c1: -1528`). -/
def bcDblImm (cid : CoreId) : Int64 :=
  if cid.val = 0 then -1464 else -1528

/-- Signed 12-bit `%lo(bc_mmadd)` immediate (`c0: -1426`, `c1: -1490`). -/
def bcMmaddImm (cid : CoreId) : Int64 :=
  if cid.val = 0 then -1426 else -1490

/-- `.rodata` address of `bc_dbl` (`c0: 0x0a48`, `c1: 0x0a08`). -/
def bcDblAddr (cid : CoreId) : BitVec 32 :=
  if cid.val = 0 then 0x0a48#32 else 0x0a08#32

/-- `.rodata` address of `bc_mmadd` (`c0: 0x0a6e`, `c1: 0x0a2e`). -/
def bcMmaddAddr (cid : CoreId) : BitVec 32 :=
  if cid.val = 0 then 0x0a6e#32 else 0x0a2e#32

/-- Step-0 intermediate slots after loading `hi(7)` into `S0..S1`. -/
def comb4cStep0Hi (tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (s0 : Fin 8 → List (BitVec 32)) : Fin 8 → List (BitVec 32) :=
  let eH := comb4cExtractSpec w0 w1 15#32
  let pH := tblHi ⟨eH.1.toNat, comb4cExtractSpec_idx_lt w0 w1 15#32⟩
  slotsSet2 s0 0 1 pH.1 (feCnegPWords pH.2 (eH.2.getLsbD 0))

/-- Step-0 intermediate slots after loading `hi(7)` into `S0..S1` and `lo(7)` into `S4..S5`. -/
def comb4cStep0Mid (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (s0 : Fin 8 → List (BitVec 32)) : Fin 8 → List (BitVec 32) :=
  let s1 := comb4cStep0Hi tblHi w0 w1 s0
  let eL := comb4cExtractSpec w0 w1 7#32
  let pL := tblLo ⟨eL.1.toNat, comb4cExtractSpec_idx_lt w0 w1 7#32⟩
  slotsSet2 s1 4 5 pL.1 (feCnegPWords pL.2 (eL.2.getLsbD 0))

/-- Step-0 8-slot result of `COMB_RUN_4C` (`mmadd(hi(7), lo(7))`). -/
def comb4cStep0Slots (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (s0 : Fin 8 → List (BitVec 32)) : Fin 8 → List (BitVec 32) :=
  evalBcSlots bcMmaddOps (comb4cStep0Mid tblLo tblHi w0 w1 s0)

/-- Step-0 private-FIFO I/O trace of `COMB_RUN_4C`. -/
def comb4cStep0IoOps (fid : FifoId)
    (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (w0 w1 : BitVec 32) (s0 : Fin 8 → List (BitVec 32)) : List BioIoOp :=
  runBcIoOps fid bcMmaddOps (comb4cStep0Mid tblLo tblHi w0 w1 s0)

/-- Exact secret-independent PC trace of Step 0 of `COMB_RUN_4C`. -/
noncomputable def comb4cStep0Pcs (cid : CoreId) : List (BitVec 32) :=
  let b := combRunBase cid
  ([0x00, 0x04, 0x08, 0x0a]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32) ++
  ([0x0c, 0x0e, 0x10, 0x14]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32) ++
  ([0x16, 0x1a, 0x1e, 0x20]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32) ++
  ([0x22, 0x24, 0x26, 0x2a]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32) ++
  ([0x2c, 0x30]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  runBcPcs cid bcMmaddOps ++
  ([0x32, 0x34]).map (fun d => BitVec.ofNat 32 (b + d))

/-- Clean stack+rodata frame for `COMB_RUN_4C`: 5 scratch words `[sp-20..sp)`, `(w0, w1, j)` at
`combW0Off` / `combJOff`, 8 XYZZ slots `[sp..sp+256)`, plus `.rodata` (`bc_dbl`, `bc_mmadd`,
`tbl_lo`, `tbl_hi`) and caller frame `R`. -/
noncomputable def CombRunMem (cid : CoreId) (sp : BitVec 32)
    (st0 st1 st2 st3 st4 w0 w1 jVal : BitVec 32)
    (s : Fin 8 → List (BitVec 32))
    (tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (R : Mem 32 → Prop) : Mem 32 → Prop :=
  ((Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
    Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
    Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
    Eq ((UInt32.ofBitVec st3).At (sp + (-8#32))) ⋆
    Eq ((UInt32.ofBitVec st4).At (sp + (-4#32)))) ⋆
   (Eq ((UInt32.ofBitVec w0).At (sp + BitVec.ofNat 32 (combW0Off cid))) ⋆
    Eq ((UInt32.ofBitVec w1).At (sp + BitVec.ofNat 32 (combW0Off cid + 4))) ⋆
    Eq ((UInt32.ofBitVec jVal).At (sp + BitVec.ofNat 32 (combJOff cid))))) ⋆
  Slots8At sp s ⋆
  HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
  HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
  CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R

def combRunPureOffs : List Nat :=
  [0x00, 0x04, 0x08, 0x0a, 0x0c, 0x0e, 0x10, 0x14, 0x16, 0x1a, 0x1e, 0x20, 0x22, 0x24, 0x26,
   0x2a, 0x2c, 0x30, 0x32, 0x34, 0x38, 0x3c, 0x3e, 0x42, 0x46, 0x4a, 0x4c, 0x4e, 0x52, 0x56,
   0x5a, 0x5c, 0x60, 0x62, 0x66]

theorem c01_combRun_checks {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    let b := combRunBase cid
    let w0O : Int64 := Int64.ofNat (combW0Off cid)
    let w1O : Int64 := Int64.ofNat (combW0Off cid + 4)
    let jO : Int64 := Int64.ofNat (combJOff cid)
    let ext0 : Int64 := if cid.val = 0 then -438 else -304
    let lut0 : Int64 := if cid.val = 0 then -568 else -670
    let ext1 : Int64 := if cid.val = 0 then -460 else -326
    let lut1 : Int64 := if cid.val = 0 then -590 else -692
    let bc0 : Int64 := if cid.val = 0 then -560 else -662
    let bc1 : Int64 := if cid.val = 0 then -572 else -674
    let md0 : Int64 := if cid.val = 0 then -460 else -326
    let md1 : Int64 := if cid.val = 0 then -474 else -340
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 b)
      [(4, ⟨.LW .a0 ⟨.sp, .int64 w0O⟩⟩), (4, ⟨.LW .a1 ⟨.sp, .int64 w1O⟩⟩),
       (2, ⟨.ADDI .a2 .x0 (.int64 15)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x0a)) =
      some (2, ⟨.JAL .ra (.int64 ext0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x0c))
      [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.LUI .a1 (.int64 1)⟩),
       (4, ⟨.ADDI .a1 .a1 (.int64 (tblHiImm cid))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x14)) =
      some (2, ⟨.JAL .ra (.int64 lut0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x16))
      [(4, ⟨.LW .a0 ⟨.sp, .int64 w0O⟩⟩), (4, ⟨.LW .a1 ⟨.sp, .int64 w1O⟩⟩),
       (2, ⟨.ADDI .a2 .x0 (.int64 7)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x20)) =
      some (2, ⟨.JAL .ra (.int64 ext1)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x22))
      [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2, ⟨.LUI .a1 (.int64 1)⟩),
       (4, ⟨.ADDI .a1 .a1 (.int64 (tblLoImm cid))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x2a)) =
      some (2, ⟨.JAL .ra (.int64 lut1)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x2c))
      [(4, ⟨.ADDI .a0 .x0 (.int64 (bcMmaddImm cid))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x30)) =
      some (2, ⟨.JAL .ra (.int64 bc0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x32))
      [(2, ⟨.ADDI .a3 .x0 (.int64 6)⟩), (4, ⟨.SW .a3 ⟨.sp, .int64 jO⟩⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x38))
      [(4, ⟨.ADDI .a0 .x0 (.int64 (bcDblImm cid))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x3c)) =
      some (2, ⟨.JAL .ra (.int64 bc1)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x3e))
      [(4, ⟨.LW .a0 ⟨.sp, .int64 w0O⟩⟩), (4, ⟨.LW .a1 ⟨.sp, .int64 w1O⟩⟩),
       (4, ⟨.LW .a2 ⟨.sp, .int64 jO⟩⟩), (2, ⟨.ADDI .a2 .a2 (.int64 8)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x4c)) =
      some (2, ⟨.JAL .ra (.int64 md0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x4e))
      [(4, ⟨.LW .a0 ⟨.sp, .int64 w0O⟩⟩), (4, ⟨.LW .a1 ⟨.sp, .int64 w1O⟩⟩),
       (4, ⟨.LW .a2 ⟨.sp, .int64 jO⟩⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x5a)) =
      some (2, ⟨.JAL .ra (.int64 md1)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x5c))
      [(4, ⟨.LW .a3 ⟨.sp, .int64 jO⟩⟩), (2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩),
       (4, ⟨.SW .a3 ⟨.sp, .int64 jO⟩⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x66)) =
      some (4, ⟨.BGE .a3 .x0 (.int64 (-46))⟩) ∧
    (combRunPureOffs.map fun d => BitVec.ofNat 32 (b + d)).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      by decide +kernel⟩

theorem combRun_pure_sub {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) (xs : List Nat)
    (hxs : ∀ d ∈ xs, d ∈ combRunPureOffs) :
    (xs.map fun d => BitVec.ofNat 32 (combRunBase cid + d)).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  have hpAll := (c01_combRun_checks hcid).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [List.all_eq_true]
  intro pc hpc
  rw [List.mem_map] at hpc
  rcases hpc with ⟨d, hd, rfl⟩
  exact (List.all_eq_true.mp hpAll) _ (List.mem_map.mpr ⟨d, hxs d hd, rfl⟩)

theorem sep_foc_bc1 (S5 W3 Sl H1 H2 Lo Hi R : Mem 32 → Prop) :
    ((S5 ⋆ W3) ⋆ Sl ⋆ H1 ⋆ H2 ⋆ Lo ⋆ Hi ⋆ R) =
    (S5 ⋆ Sl ⋆ H1 ⋆ (W3 ⋆ H2 ⋆ Lo ⋆ Hi ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l W3 Sl, Std.ExtHashMap.sep_comm_l W3 H1]

theorem sep_foc_madd (S5 W3 Sl H1 H2 Lo Hi R : Mem 32 → Prop) :
    ((S5 ⋆ W3) ⋆ Sl ⋆ H1 ⋆ H2 ⋆ Lo ⋆ Hi ⋆ R) =
    (S5 ⋆ Sl ⋆ Lo ⋆ Hi ⋆ (W3 ⋆ H1 ⋆ H2 ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l H2 Lo, Std.ExtHashMap.sep_comm_l H1 Lo,
    Std.ExtHashMap.sep_comm_l H2 Hi, Std.ExtHashMap.sep_comm_l H1 Hi,
    Std.ExtHashMap.sep_comm_l W3 Sl, Std.ExtHashMap.sep_comm_l W3 Lo,
    Std.ExtHashMap.sep_comm_l W3 Hi]

theorem sep_w01j (S5 w0 w1 j Sl H1 H2 Lo Hi R : Mem 32 → Prop) :
    ((S5 ⋆ (w0 ⋆ w1 ⋆ j)) ⋆ Sl ⋆ H1 ⋆ H2 ⋆ Lo ⋆ Hi ⋆ R) =
    (w0 ⋆ (w1 ⋆ (j ⋆ (S5 ⋆ Sl ⋆ H1 ⋆ H2 ⋆ Lo ⋆ Hi ⋆ R)))) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l S5 w0, Std.ExtHashMap.sep_comm_l S5 w1,
    Std.ExtHashMap.sep_comm_l S5 j]

theorem evalBcSlots_wf {ops : List (BitVec 16)} {s : Fin 8 → List (BitVec 32)}
    (hs : Slots8Wf s) : Slots8Wf (evalBcSlots ops s) := by
  induction ops generalizing s with
  | nil => exact hs
  | cons w rest ih =>
    unfold evalBcSlots
    rcases decodeBcOp w with ⟨opc, dst, a, b⟩
    exact ih (slots8Wf_set hs (bcOpWords_length opc (hs a) (hs b)))

theorem combMaddStepSlots_wf {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)}
    {w0 w1 : BitVec 32} {jEff : Nat} {s : Fin 8 → List (BitVec 32)}
    (hs : Slots8Wf s) (hLo : CombTblWf tblLo) (hHi : CombTblWf tblHi) :
    Slots8Wf (combMaddStepSlots tblLo tblHi w0 w1 jEff s) := by
  unfold combMaddStepSlots combMaddStepMid
  dsimp only
  refine evalBcSlots_wf (slots8Wf_set2 hs ?_ (by unfold feCnegPWords; rfl))
  split
  · exact (hLo _).1
  · exact (hHi _).1

theorem comb4cStep0Slots_wf {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)}
    {w0 w1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    (hs : Slots8Wf s) (hLo : CombTblWf tblLo) (hHi : CombTblWf tblHi) :
    Slots8Wf (comb4cStep0Slots tblLo tblHi w0 w1 s) := by
  unfold comb4cStep0Slots comb4cStep0Mid comb4cStep0Hi
  dsimp only
  exact evalBcSlots_wf (slots8Wf_set2
    (slots8Wf_set2 hs (hHi _).1 (by unfold feCnegPWords; rfl))
    (hLo _).1 (by unfold feCnegPWords; rfl))

theorem coreIoExec_forall_nil_right {cid : CoreId}
    {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {ops₁ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h1 : ∀ clks : List (BitVec 30), clks.length = pcs₁.length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops₁ pcs₁)
    (h2 : ∀ clks : List (BitVec 30), clks.length = pcs₂.length →
      CoreIoExec cid c₁ sh₁ clks c₂ sh₂ [] pcs₂) :
    ∀ clks : List (BitVec 30), clks.length = (pcs₁ ++ pcs₂).length →
      CoreIoExec cid c₀ sh₀ clks c₂ sh₂ ops₁ (pcs₁ ++ pcs₂) := fun clks hl => by
  have h := coreIoExec_forall_trans h1 h2 clks hl
  rw [List.append_nil] at h
  exact h

theorem c01_flt {cid : CoreId} {ca cb : BioCoreState} {sha shb : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : ∀ clks : List (BitVec 30), clks.length = pcs.length →
      CoreIoExec cid ca sha clks cb shb ops pcs) : shb.filter = sha.filter :=
  ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
    (applyBioIoOps_filter _ _)

private theorem sep_foc_lut_hi (Stk A B SRest H1 H2 Lo X Y TRest R : Mem 32 → Prop) :
    (Stk ⋆ (A ⋆ B ⋆ SRest) ⋆ H1 ⋆ H2 ⋆ Lo ⋆ (X ⋆ Y ⋆ TRest) ⋆ R) =
    (A ⋆ B ⋆ X ⋆ Y ⋆ (Stk ⋆ SRest ⋆ H1 ⋆ H2 ⋆ Lo ⋆ TRest ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l Lo X, Std.ExtHashMap.sep_comm_l Lo Y,
    Std.ExtHashMap.sep_comm_l H2 X, Std.ExtHashMap.sep_comm_l H2 Y,
    Std.ExtHashMap.sep_comm_l H1 X, Std.ExtHashMap.sep_comm_l H1 Y,
    Std.ExtHashMap.sep_comm_l SRest X, Std.ExtHashMap.sep_comm_l SRest Y,
    Std.ExtHashMap.sep_comm_l Stk A, Std.ExtHashMap.sep_comm_l Stk B,
    Std.ExtHashMap.sep_comm_l Stk X, Std.ExtHashMap.sep_comm_l Stk Y]

private theorem sep_foc_lut_lo (Stk A B SRest H1 H2 X Y TRest Hi R : Mem 32 → Prop) :
    (Stk ⋆ (A ⋆ B ⋆ SRest) ⋆ H1 ⋆ H2 ⋆ (X ⋆ Y ⋆ TRest) ⋆ Hi ⋆ R) =
    (A ⋆ B ⋆ X ⋆ Y ⋆ (Stk ⋆ SRest ⋆ H1 ⋆ H2 ⋆ TRest ⋆ Hi ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l H2 X, Std.ExtHashMap.sep_comm_l H2 Y,
    Std.ExtHashMap.sep_comm_l H1 X, Std.ExtHashMap.sep_comm_l H1 Y,
    Std.ExtHashMap.sep_comm_l SRest X, Std.ExtHashMap.sep_comm_l SRest Y,
    Std.ExtHashMap.sep_comm_l Stk A, Std.ExtHashMap.sep_comm_l Stk B,
    Std.ExtHashMap.sep_comm_l Stk X, Std.ExtHashMap.sep_comm_l Stk Y]

private theorem sep_foc_bc2 (S5 W3 Sl H1 H2 Lo Hi R : Mem 32 → Prop) :
    ((S5 ⋆ W3) ⋆ Sl ⋆ H1 ⋆ H2 ⋆ Lo ⋆ Hi ⋆ R) =
    (S5 ⋆ Sl ⋆ H2 ⋆ (W3 ⋆ H1 ⋆ Lo ⋆ Hi ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l H1 H2, Std.ExtHashMap.sep_comm_l W3 Sl,
    Std.ExtHashMap.sep_comm_l W3 H2]

private noncomputable def combStep0HiPcs (cid : CoreId) : List (BitVec 32) :=
  let b := combRunBase cid
  ([0x00, 0x04, 0x08, 0x0a]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32) ++
  ([0x0c, 0x0e, 0x10, 0x14]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32)

private noncomputable def combStep0LoPcs (cid : CoreId) : List (BitVec 32) :=
  let b := combRunBase cid
  ([0x16, 0x1a, 0x1e, 0x20]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32) ++
  ([0x22, 0x24, 0x26, 0x2a]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32)

private noncomputable def combStep0MmPcs (cid : CoreId) : List (BitVec 32) :=
  let b := combRunBase cid
  ([0x2c, 0x30]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  runBcPcs cid bcMmaddOps ++
  ([0x32, 0x34]).map (fun d => BitVec.ofNat 32 (b + d))

private theorem comb_step0_hi {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 jOld st0 st1 st2 st3 st4 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid))
    (hsWf : Slots8Wf s) (hHiWf : CombTblWf tblHi)
    (hsp : ks₀.data.regs.get .sp = sp) (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld s tblLo tblHi R ks₀.data.dmem) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (combStep0HiPcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh' [] (combStep0HiPcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (combRunBase cid + 0x16) ∧
      CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld (comb4cStep0Hi tblHi w0 w1 s)
        tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ sh'.fifos = sh₀.fifos ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := combRunBase cid
  let w0A := sp + BitVec.ofNat 32 (combW0Off cid)
  let w1A := sp + BitVec.ofNat 32 (combW0Off cid + 4)
  let jA := sp + BitVec.ofNat 32 (combJOff cid)
  have halW0 : isAligned .W32 w0A = true :=
    isAligned_w32_add halSp (combW0Off cid) (by rcases hcid with rfl | rfl <;> decide)
  have halW1 : isAligned .W32 w1A = true :=
    isAligned_w32_add halSp (combW0Off cid + 4) (by rcases hcid with rfl | rfl <;> decide)
  have hw0Imm : (Int64.ofNat (combW0Off cid)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combW0Off cid) := by rcases hcid with rfl | rfl <;> decide +kernel
  have hw1Imm : (Int64.ofNat (combW0Off cid + 4)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combW0Off cid + 4) := by rcases hcid with rfl | rfl <;> decide +kernel
  obtain ⟨hc1, hfd1, hc2, hfd2, _⟩ := c01_combRun_checks hcid
  let L1 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 b) 4, .load w0A .W32, .fetch (BitVec.ofNat 32 (b + 4)) 4,
     .load w1A .W32, .fetch (BitVec.ofNat 32 (b + 8)) 2,
     .fetch (BitVec.ofNat 32 (b + 10)) 2, .jump]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hP1, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := L1) (pcs := ([0x00, 0x04, 0x08, 0x0a]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt (combExtBase cid) 0 ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = w0 ∧ ks.data.regs.get .a1 = w1 ∧
        ks.data.regs.get .a2 = 15#32 ∧ ks.data.regs.get .sp = sp ∧
        ks.data.regs.get .ra = BitVec.ofNat 32 (b + 0x0c))
      hrel₀ hlocal₀ (by
        simp [L1, fetchPcsOfLeak]) (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ hsp hmem
        dsimp only at hpc₀ hsp hmem
        subst hpc₀
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 10) ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = w0 ∧ st.ms.data.regs.get .a1 = w1 ∧
              st.ms.data.regs.get .a2 = 15#32 ∧ st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 b) 4, .load w0A .W32,
                .fetch (BitVec.ofNat 32 (b + 4)) 4, .load w1A .W32,
                .fetch (BitVec.ofNat 32 (b + 8)) 2])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 b⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hc1 (by
            unfold CombRunMem at hmem
            rw [sep_w01j] at hmem
            refine sl_lw (a := w0A) (v := w0) (R := _)
              (by rw [hsp, hw0Imm]) hmem halW0 fun r1 hr1 => ?_
            refine sl_lw (a := w1A) (v := w1) (R := _)
              (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp, hw1Imm])
              (by rwa [Std.ExtHashMap.sep_comm_l] at hmem) halW1 fun r2 hr2 => ?_
            refine sl_addi (v := 15#32) (by rw [RegFile.get_x0]; rfl) fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide), hsp],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, ha1, ha2, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
        dsimp only at hp hdm ha0 ha1 ha2 hsp' hl
        rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := (combExtBase cid).toNat) hfd1
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨by
            dsimp only; unfold pcAt
            rw [BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), ha1],
          by rw [RegFile.get_set_of_ne _ (by decide), ha2],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp'],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl |
            rfl <;> decide +kernel⟩,
          by simp [L1, b, BitVec.zero_add]⟩)
  rcases hP1 with ⟨hpc1, hdm1, ha01, ha11, ha21, hsp1, hra1⟩
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom1
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hdm2, ha22_0, ht22_0, hoth2, hoff2⟩ :=
    c01_comb4c_extract_io hrel1 hloc1 hpc1 hra1 (by rcases hcid with rfl | rfl <;> decide)
  have ha22 : ks2.data.regs.get .a2 = (comb4cExtractSpec w0 w1 15#32).1 := by
    simpa only [comb4cExtractSpec, ha01, ha11, ha21] using ha22_0
  have ht22 : ks2.data.regs.get .t2 = (comb4cExtractSpec w0 w1 15#32).2 := by
    simpa only [comb4cExtractSpec, ha01, ha11, ha21] using ht22_0
  have hsp2 : ks2.data.regs.get .sp = sp :=
    (hoth2 .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp1
  have hdom2 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks1.data.dmem := fun _ => by rw [hdm2]
  have hfif2 : sh2.fifos = sh1.fifos :=
    (hE2 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
  have hHiImmEq : 0x1000#32 + (tblHiImm cid).toBitVec.setWidth 32 = tblHiAddr cid := by
    rcases hcid with rfl | rfl <;> decide +kernel
  let L3 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x0c)) 2, .fetch (BitVec.ofNat 32 (b + 0x0e)) 2,
     .fetch (BitVec.ofNat 32 (b + 0x10)) 4, .fetch (BitVec.ofNat 32 (b + 0x14)) 2, .jump]
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hP3, hdom3, hoff3, hfif3⟩ :=
    step_pure_ev (L := L3) (pcs := ([0x0c, 0x0e, 0x10, 0x14]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt (cnegLutBase cid) 84 ∧ ks.data.dmem = ks2.data.dmem ∧
        ks.data.regs.get .a0 = sp ∧ ks.data.regs.get .a1 = tblHiAddr cid ∧
        ks.data.regs.get .a2 = (comb4cExtractSpec w0 w1 15#32).1 ∧
        ks.data.regs.get .t2 = (comb4cExtractSpec w0 w1 15#32).2 ∧
        ks.data.regs.get .sp = sp ∧ ks.data.regs.get .ra = BitVec.ofNat 32 (b + 0x16))
      hrel2 (bioLocalSramDom_of_iff hloc1 hdom2) (by simp [L3, fetchPcsOfLeak])
      (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks2 : ks2 with ⟨⟨rf2, dm2, csrs2⟩, pc2⟩
        rw [hks2] at hpc2 ha22 ht22 hsp2
        dsimp only at hpc2 ha22 ht22 hsp2
        have hpc2' : pc2 = pcAt 0#32 (b + 0x0c) := by rw [hpc2]; unfold pcAt; rw [BitVec.zero_add]
        rw [hpc2']
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x14) ∧ st.ms.data.dmem = dm2 ∧
              st.ms.data.regs.get .a0 = sp ∧ st.ms.data.regs.get .a1 = tblHiAddr cid ∧
              st.ms.data.regs.get .a2 = (comb4cExtractSpec w0 w1 15#32).1 ∧
              st.ms.data.regs.get .t2 = (comb4cExtractSpec w0 w1 15#32).2 ∧
              st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x0c)) 2,
                .fetch (BitVec.ofNat 32 (b + 0x0e)) 2, .fetch (BitVec.ofNat 32 (b + 0x10)) 4])
            ⟨⟨⟨rf2, dm2, csrs2⟩, pcAt 0#32 (b + 0x0c)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hc2 (by
            refine sl_add (v := sp) (by rw [RegFile.get_x0, hsp2, BitVec.zero_add]) fun r1 hr1 => ?_
            refine sl_lui (v := 0x1000#32) (by decide) fun r2 hr2 => ?_
            refine sl_addi (v := tblHiAddr cid) (by
              rw [hr2, RegFile.get_set_same _ (by decide)]; exact hHiImmEq) fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ha22],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ht22],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp2],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, ha1, ha2, ht2, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
        dsimp only at hp hdm ha0 ha1 ha2 ht2 hsp' hl
        rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := (cnegLutBase cid).toNat + 84) hfd2
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨by dsimp only; unfold pcAt; rw [BitVec.zero_add]; congr 2, rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), ha1],
          by rw [RegFile.get_set_of_ne _ (by decide), ha2],
          by rw [RegFile.get_set_of_ne _ (by decide), ht2],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp'],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl |
            rfl <;> decide +kernel⟩,
          by simp [L3, b, BitVec.zero_add]⟩)
  rcases hP3 with ⟨hpc3, hdm3, ha03, ha13, ha23, ht23, hsp3, hra3⟩
  let eH := comb4cExtractSpec w0 w1 15#32
  let iH : Fin 8 := ⟨eH.1.toNat, comb4cExtractSpec_idx_lt w0 w1 15#32⟩
  let s1 := comb4cStep0Hi tblHi w0 w1 s
  obtain ⟨TRestH, hTFocH⟩ := combTblAt_focus (tblHiAddr cid) tblHi iH
  let StkAll : Mem 32 → Prop :=
    (Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
     Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
     Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
     Eq ((UInt32.ofBitVec st3).At (sp + (-8#32))) ⋆
     Eq ((UInt32.ofBitVec st4).At (sp + (-4#32)))) ⋆
    (Eq ((UInt32.ofBitVec w0).At w0A) ⋆ Eq ((UInt32.ofBitVec w1).At w1A) ⋆
     Eq ((UInt32.ofBitVec jOld).At jA))
  let SRest01 : Mem 32 → Prop :=
    WordsAt (slotAddr sp 2) (s 2) ⋆ WordsAt (slotAddr sp 3) (s 3) ⋆
    WordsAt (slotAddr sp 4) (s 4) ⋆ WordsAt (slotAddr sp 5) (s 5) ⋆
    WordsAt (slotAddr sp 6) (s 6) ⋆ WordsAt (slotAddr sp 7) (s 7)
  have hmem3F : ks3.data.dmem =⋆
      WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆
      WordsAt (tblHiAddr cid + BitVec.ofNat 32 (64 * eH.1.toNat)) (tblHi iH).1 ⋆
      WordsAt (tblHiAddr cid + BitVec.ofNat 32 (64 * eH.1.toNat) + 32#32) (tblHi iH).2 ⋆
      (StkAll ⋆ SRest01 ⋆ HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
       HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
       CombTblAt (tblLoAddr cid) tblLo ⋆ TRestH ⋆ R) := by
    rw [hdm3, hdm2, hdm1]
    have h01 : Slots8At sp s = (WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆ SRest01) := by
      rw [slots8At_focus01 sp s]; simp only [SRest01, Std.ExtHashMap.sep_assoc]
    unfold CombRunMem at hmem
    change (StkAll ⋆ Slots8At sp s ⋆ HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
      HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) ks₀.data.dmem at hmem
    rw [h01, hTFocH, sep_foc_lut_hi] at hmem
    exact hmem
  have hloc3 : BioLocalSramDom ks3.data.dmem :=
    bioLocalSramDom_of_iff (bioLocalSramDom_of_iff hloc1 hdom2) hdom3
  obtain ⟨c4, sh4, ks4, hE4, hrel4, hpc4, hmem4, _, hoth4, hdom4, hoff4⟩ :=
    c01_lut8_cneg_io hrel3 hloc3 hpc3 (comb4cExtractSpec_idx_lt w0 w1 15#32) (hsWf 0) (hsWf 1)
      (hHiWf iH).1 (hHiWf iH).2 ha03 ha13
      (by rw [ha23, BitVec.ofNat_toNat, BitVec.setWidth_eq]) ht23 hra3 halSp
      (by rcases hcid with rfl | rfl <;> decide)
      (by rcases hcid with rfl | rfl <;> decide) hmem3F
  have hmem4' : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld s1 tblLo tblHi R ks4.data.dmem :=
    by
    unfold CombRunMem
    change (StkAll ⋆ Slots8At sp s1 ⋆ HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
      HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) ks4.data.dmem
    have h01' : Slots8At sp s1 =
        (WordsAt sp (tblHi iH).1 ⋆
         WordsAt (sp + 32#32) (feCnegPWords (tblHi iH).2 (eH.2.getLsbD 0)) ⋆ SRest01) := by
      rw [slots8At_focus01 sp s1]
      dsimp only [s1, comb4cStep0Hi, slotsSet2, slotsSet, SRest01, eH, iH]
      simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
    rw [h01', hTFocH, sep_foc_lut_hi]
    exact hmem4
  have hsp4 : ks4.data.regs.get .sp = sp :=
    (hoth4 .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hsp3
  have hfif4 : sh4.fifos = sh3.fifos :=
    (hE4 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
  have hEall := coreIoExec_forall_nil_left hE1
    (coreIoExec_forall_nil_left hE2 (coreIoExec_forall_nil_left hE3 hE4))
  have hPcs : (([0x00, 0x04, 0x08, 0x0a]).map fun d => BitVec.ofNat 32 (b + d)) ++
      (fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32) ++
        ((([0x0c, 0x0e, 0x10, 0x14]).map fun d => BitVec.ofNat 32 (b + d)) ++
          fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32))) =
      combStep0HiPcs cid := by
    unfold combStep0HiPcs; simp only [b, List.append_assoc]
  have hd12 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom2 a).trans (hdom1 a)
  have hd13 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom3 a).trans (hd12 a)
  have hf12 : sh2.filter = sh₀.filter := (c01_flt hE2).trans (c01_flt hE1)
  have hf13 : sh3.filter = sh₀.filter := (c01_flt hE3).trans hf12
  exact ⟨c4, sh4, ks4, fun clks hl => hPcs ▸ hEall clks (hPcs.symm ▸ hl), hrel4,
    by rw [hpc4]; unfold pcAt; rw [BitVec.zero_add], hmem4', hsp4,
    by rw [hfif4, hfif3, hfif2, hfif1], fun a => (hdom4 a).trans (hd13 a),
    bioOffDmemPreserved_trans hd13 hf13
      (bioOffDmemPreserved_trans hd12 hf12
        (bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2) hoff3) hoff4⟩

private theorem comb_step0_lo {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 jOld st0 st1 st2 st3 st4 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid + 0x16))
    (hsWf : Slots8Wf s) (hLoWf : CombTblWf tblLo)
    (hsp : ks₀.data.regs.get .sp = sp) (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld s tblLo tblHi R ks₀.data.dmem) :
    let eL := comb4cExtractSpec w0 w1 7#32
    let pL := tblLo ⟨eL.1.toNat, comb4cExtractSpec_idx_lt w0 w1 7#32⟩
    let sNext := slotsSet2 s 4 5 pL.1 (feCnegPWords pL.2 (eL.2.getLsbD 0))
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (combStep0LoPcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh' [] (combStep0LoPcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (combRunBase cid + 0x2c) ∧
      CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld sNext tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ sh'.fifos = sh₀.fifos ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := combRunBase cid
  let w0A := sp + BitVec.ofNat 32 (combW0Off cid)
  let w1A := sp + BitVec.ofNat 32 (combW0Off cid + 4)
  let jA := sp + BitVec.ofNat 32 (combJOff cid)
  have halW0 : isAligned .W32 w0A = true :=
    isAligned_w32_add halSp (combW0Off cid) (by rcases hcid with rfl | rfl <;> decide)
  have halW1 : isAligned .W32 w1A = true :=
    isAligned_w32_add halSp (combW0Off cid + 4) (by rcases hcid with rfl | rfl <;> decide)
  have hw0Imm : (Int64.ofNat (combW0Off cid)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combW0Off cid) := by rcases hcid with rfl | rfl <;> decide +kernel
  have hw1Imm : (Int64.ofNat (combW0Off cid + 4)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combW0Off cid + 4) := by rcases hcid with rfl | rfl <;> decide +kernel
  obtain ⟨_, _, _, _, hc3, hfd3, hc4, hfd4, _⟩ := c01_combRun_checks hcid
  let L5 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x16)) 4, .load w0A .W32,
     .fetch (BitVec.ofNat 32 (b + 0x1a)) 4, .load w1A .W32,
     .fetch (BitVec.ofNat 32 (b + 0x1e)) 2, .fetch (BitVec.ofNat 32 (b + 0x20)) 2, .jump]
  obtain ⟨c5, sh5, ks5, hE5, hrel5, hP5, hdom5, hoff5, hfif5⟩ :=
    step_pure_ev (L := L5) (pcs := ([0x16, 0x1a, 0x1e, 0x20]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt (combExtBase cid) 0 ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = w0 ∧ ks.data.regs.get .a1 = w1 ∧
        ks.data.regs.get .a2 = 7#32 ∧ ks.data.regs.get .sp = sp ∧
        ks.data.regs.get .ra = BitVec.ofNat 32 (b + 0x22))
      hrel₀ hlocal₀ (by
        simp [L5, fetchPcsOfLeak]) (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ hsp hmem
        dsimp only at hpc₀ hsp hmem
        subst hpc₀
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x20) ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = w0 ∧ st.ms.data.regs.get .a1 = w1 ∧
              st.ms.data.regs.get .a2 = 7#32 ∧ st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x16)) 4, .load w0A .W32,
                .fetch (BitVec.ofNat 32 (b + 0x1a)) 4, .load w1A .W32,
                .fetch (BitVec.ofNat 32 (b + 0x1e)) 2])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 (b + 0x16)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hc3 (by
            unfold CombRunMem at hmem
            rw [sep_w01j] at hmem
            refine sl_lw (a := w0A) (v := w0) (R := _)
              (by rw [hsp, hw0Imm]) hmem halW0 fun r1 hr1 => ?_
            refine sl_lw (a := w1A) (v := w1) (R := _)
              (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp, hw1Imm])
              (by rwa [Std.ExtHashMap.sep_comm_l] at hmem) halW1 fun r2 hr2 => ?_
            refine sl_addi (v := 7#32) (by rw [RegFile.get_x0]; rfl) fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide), hsp],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, ha1, ha2, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr5⟩
        dsimp only at hp hdm ha0 ha1 ha2 hsp' hl
        rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := (combExtBase cid).toNat) hfd3
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨by
            dsimp only; unfold pcAt
            rw [BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), ha1],
          by rw [RegFile.get_set_of_ne _ (by decide), ha2],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp'],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl |
            rfl <;> decide +kernel⟩,
          by simp [L5, b, BitVec.zero_add]⟩)
  rcases hP5 with ⟨hpc5, hdm5, ha05, ha15, ha25, hsp5, hra5⟩
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom5
  obtain ⟨c6, sh6, ks6, hE6, hrel6, hpc6, hdm6, ha26_0, ht26_0, hoth6, hoff6⟩ :=
    c01_comb4c_extract_io hrel5 hloc5 hpc5 hra5 (by rcases hcid with rfl | rfl <;> decide)
  have ha26 : ks6.data.regs.get .a2 = (comb4cExtractSpec w0 w1 7#32).1 := by
    simpa only [comb4cExtractSpec, ha05, ha15, ha25] using ha26_0
  have ht26 : ks6.data.regs.get .t2 = (comb4cExtractSpec w0 w1 7#32).2 := by
    simpa only [comb4cExtractSpec, ha05, ha15, ha25] using ht26_0
  have hsp6 : ks6.data.regs.get .sp = sp :=
    (hoth6 .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp5
  have hdom6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks5.data.dmem := fun _ => by rw [hdm6]
  have hfif6 : sh6.fifos = sh5.fifos :=
    (hE6 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
  have hLoImmEq : 0x1000#32 + (tblLoImm cid).toBitVec.setWidth 32 = tblLoAddr cid := by
    rcases hcid with rfl | rfl <;> decide +kernel
  let L7 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x22)) 2, .fetch (BitVec.ofNat 32 (b + 0x24)) 2,
     .fetch (BitVec.ofNat 32 (b + 0x26)) 4, .fetch (BitVec.ofNat 32 (b + 0x2a)) 2, .jump]
  obtain ⟨c7, sh7, ks7, hE7, hrel7, hP7, hdom7, hoff7, hfif7⟩ :=
    step_pure_ev (L := L7) (pcs := ([0x22, 0x24, 0x26, 0x2a]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt (cnegLutBase cid) 84 ∧ ks.data.dmem = ks6.data.dmem ∧
        ks.data.regs.get .a0 = sp + 128#32 ∧ ks.data.regs.get .a1 = tblLoAddr cid ∧
        ks.data.regs.get .a2 = (comb4cExtractSpec w0 w1 7#32).1 ∧
        ks.data.regs.get .t2 = (comb4cExtractSpec w0 w1 7#32).2 ∧
        ks.data.regs.get .sp = sp ∧ ks.data.regs.get .ra = BitVec.ofNat 32 (b + 0x2c))
      hrel6 (bioLocalSramDom_of_iff hloc5 hdom6) (by simp [L7, fetchPcsOfLeak])
      (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks6 : ks6 with ⟨⟨rf6, dm6, csrs6⟩, pc6⟩
        rw [hks6] at hpc6 ha26 ht26 hsp6
        dsimp only at hpc6 ha26 ht26 hsp6
        have hpc6' : pc6 = pcAt 0#32 (b + 0x22) := by rw [hpc6]; unfold pcAt; rw [BitVec.zero_add]
        rw [hpc6']
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x2a) ∧ st.ms.data.dmem = dm6 ∧
              st.ms.data.regs.get .a0 = sp + 128#32 ∧ st.ms.data.regs.get .a1 = tblLoAddr cid ∧
              st.ms.data.regs.get .a2 = (comb4cExtractSpec w0 w1 7#32).1 ∧
              st.ms.data.regs.get .t2 = (comb4cExtractSpec w0 w1 7#32).2 ∧
              st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x22)) 2,
                .fetch (BitVec.ofNat 32 (b + 0x24)) 2, .fetch (BitVec.ofNat 32 (b + 0x26)) 4])
            ⟨⟨⟨rf6, dm6, csrs6⟩, pcAt 0#32 (b + 0x22)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hc4 (by
            refine sl_addi (v := sp + 128#32) (by rw [hsp6]; rfl) fun r1 hr1 => ?_
            refine sl_lui (v := 0x1000#32) (by decide) fun r2 hr2 => ?_
            refine sl_addi (v := tblLoAddr cid) (by
              rw [hr2, RegFile.get_set_same _ (by decide)]; exact hLoImmEq) fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_same _ (by decide)],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ha26],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ht26],
              by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp6],
              by simp [b, Nat.add_assoc, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, ha1, ha2, ht2, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf7, dm7, csrs7⟩, pc7⟩, tr7⟩
        dsimp only at hp hdm ha0 ha1 ha2 ht2 hsp' hl
        rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := (cnegLutBase cid).toNat + 84) hfd4
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨by dsimp only; unfold pcAt; rw [BitVec.zero_add]; congr 2, rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), ha1],
          by rw [RegFile.get_set_of_ne _ (by decide), ha2],
          by rw [RegFile.get_set_of_ne _ (by decide), ht2],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp'],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl |
            rfl <;> decide +kernel⟩,
          by simp [L7, b, BitVec.zero_add]⟩)
  rcases hP7 with ⟨hpc7, hdm7, ha07, ha17, ha27, ht27, hsp7, hra7⟩
  let eL := comb4cExtractSpec w0 w1 7#32
  let iL : Fin 8 := ⟨eL.1.toNat, comb4cExtractSpec_idx_lt w0 w1 7#32⟩
  let s2 := slotsSet2 s 4 5 (tblLo iL).1 (feCnegPWords (tblLo iL).2 (eL.2.getLsbD 0))
  obtain ⟨TRestL, hTFocL⟩ := combTblAt_focus (tblLoAddr cid) tblLo iL
  let StkAll : Mem 32 → Prop :=
    (Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
     Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
     Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
     Eq ((UInt32.ofBitVec st3).At (sp + (-8#32))) ⋆
     Eq ((UInt32.ofBitVec st4).At (sp + (-4#32)))) ⋆
    (Eq ((UInt32.ofBitVec w0).At w0A) ⋆ Eq ((UInt32.ofBitVec w1).At w1A) ⋆
     Eq ((UInt32.ofBitVec jOld).At jA))
  let SRest45 : Mem 32 → Prop :=
    WordsAt (slotAddr sp 0) (s 0) ⋆ WordsAt (slotAddr sp 1) (s 1) ⋆
    WordsAt (slotAddr sp 2) (s 2) ⋆ WordsAt (slotAddr sp 3) (s 3) ⋆
    WordsAt (slotAddr sp 6) (s 6) ⋆ WordsAt (slotAddr sp 7) (s 7)
  have hmem7F : ks7.data.dmem =⋆
      WordsAt (sp + 128#32) (s 4) ⋆ WordsAt (sp + 128#32 + 32#32) (s 5) ⋆
      WordsAt (tblLoAddr cid + BitVec.ofNat 32 (64 * eL.1.toNat)) (tblLo iL).1 ⋆
      WordsAt (tblLoAddr cid + BitVec.ofNat 32 (64 * eL.1.toNat) + 32#32) (tblLo iL).2 ⋆
      (StkAll ⋆ SRest45 ⋆ HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
       HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
       TRestL ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) := by
    rw [hdm7, hdm6, hdm5]
    have h45 : Slots8At sp s =
        (WordsAt (sp + 128#32) (s 4) ⋆ WordsAt (sp + 128#32 + 32#32) (s 5) ⋆ SRest45) := by
      rw [slots8At_focus45 sp s]; simp only [SRest45, Std.ExtHashMap.sep_assoc]
    unfold CombRunMem at hmem
    change (StkAll ⋆ Slots8At sp s ⋆ HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
      HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) ks₀.data.dmem at hmem
    rw [h45, hTFocL, sep_foc_lut_lo] at hmem
    exact hmem
  have hloc7 : BioLocalSramDom ks7.data.dmem :=
    bioLocalSramDom_of_iff (bioLocalSramDom_of_iff hloc5 hdom6) hdom7
  obtain ⟨c8, sh8, ks8, hE8, hrel8, hpc8, hmem8, _, hoth8, hdom8, hoff8⟩ :=
    c01_lut8_cneg_io hrel7 hloc7 hpc7 (comb4cExtractSpec_idx_lt w0 w1 7#32) (hsWf 4) (hsWf 5)
      (hLoWf iL).1 (hLoWf iL).2 ha07 ha17
      (by rw [ha27, BitVec.ofNat_toNat, BitVec.setWidth_eq]) ht27 hra7
      (isAligned_w32_add halSp 128 (by decide))
      (by rcases hcid with rfl | rfl <;> decide)
      (by rcases hcid with rfl | rfl <;> decide) hmem7F
  have hmem8' : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld s2 tblLo tblHi R ks8.data.dmem :=
    by
    unfold CombRunMem
    change (StkAll ⋆ Slots8At sp s2 ⋆ HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
      HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) ks8.data.dmem
    have h45' : Slots8At sp s2 =
        (WordsAt (sp + 128#32) (tblLo iL).1 ⋆
         WordsAt (sp + 128#32 + 32#32) (feCnegPWords (tblLo iL).2 (eL.2.getLsbD 0)) ⋆ SRest45) := by
      rw [slots8At_focus45 sp s2]
      dsimp only [s2, slotsSet2, slotsSet, SRest45]
      simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
    rw [h45', hTFocL, sep_foc_lut_lo]
    exact hmem8
  have hsp8 : ks8.data.regs.get .sp = sp :=
    (hoth8 .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hsp7
  have hfif8 : sh8.fifos = sh7.fifos :=
    (hE8 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
  have hEall := coreIoExec_forall_nil_left hE5
    (coreIoExec_forall_nil_left hE6 (coreIoExec_forall_nil_left hE7 hE8))
  have hPcs : (([0x16, 0x1a, 0x1e, 0x20]).map fun d => BitVec.ofNat 32 (b + d)) ++
      (fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32) ++
        ((([0x22, 0x24, 0x26, 0x2a]).map fun d => BitVec.ofNat 32 (b + d)) ++
          fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32))) =
      combStep0LoPcs cid := by
    unfold combStep0LoPcs; simp only [b, List.append_assoc]
  have hd56 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom6 a).trans (hdom5 a)
  have hd57 : ∀ a, a ∈ ks7.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom7 a).trans (hd56 a)
  have hf56 : sh6.filter = sh₀.filter := (c01_flt hE6).trans (c01_flt hE5)
  have hf57 : sh7.filter = sh₀.filter := (c01_flt hE7).trans hf56
  exact ⟨c8, sh8, ks8, fun clks hl => hPcs ▸ hEall clks (hPcs.symm ▸ hl), hrel8,
    by rw [hpc8]; unfold pcAt; rw [BitVec.zero_add], hmem8', hsp8,
    by rw [hfif8, hfif7, hfif6, hfif5], fun a => (hdom8 a).trans (hd57 a),
    bioOffDmemPreserved_trans hd57 hf57
      (bioOffDmemPreserved_trans hd56 hf56
        (bioOffDmemPreserved_trans hdom5 (c01_flt hE5) hoff5 hoff6) hoff7) hoff8⟩

private theorem comb_step0_mmadd {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 jOld st0 st1 st2 st3 st4 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid + 0x2c))
    (hsWf : Slots8Wf s) (hsp : ks₀.data.regs.get .sp = sp)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld s tblLo tblHi R ks₀.data.dmem)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (st0' st1' st2' st3' st4' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (combStep0MmPcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (runBcIoOps (c01PrivFifo cid) bcMmaddOps s) (combStep0MmPcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (combRunBase cid + 0x38) ∧
      CombRunMem cid sp st0' st1' st2' st3' st4' w0 w1 6#32
        (evalBcSlots bcMmaddOps s) tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := combRunBase cid
  let w0A := sp + BitVec.ofNat 32 (combW0Off cid)
  let w1A := sp + BitVec.ofNat 32 (combW0Off cid + 4)
  let jA := sp + BitVec.ofNat 32 (combJOff cid)
  have halJ : isAligned .W32 jA = true :=
    isAligned_w32_add halSp (combJOff cid) (by rcases hcid with rfl | rfl <;> decide)
  have hjImm : (Int64.ofNat (combJOff cid)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (combJOff cid) := by rcases hcid with rfl | rfl <;> decide +kernel
  obtain ⟨_, _, _, _, _, _, _, _, hc5, hfd5, hc6, _⟩ := c01_combRun_checks hcid
  let L9 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x2c)) 4, .fetch (BitVec.ofNat 32 (b + 0x30)) 2, .jump]
  obtain ⟨c9, sh9, ks9, hE9, hrel9, hP9, hdom9, hoff9, hfif9⟩ :=
    step_pure_ev (L := L9) (pcs := ([0x2c, 0x30]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt 0#32 (runBcBase cid) ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = (bcMmaddImm cid).toBitVec.setWidth 32 ∧
        ks.data.regs.get .sp = sp ∧ ks.data.regs.get .ra = BitVec.ofNat 32 (b + 0x32))
      hrel₀ hlocal₀ (by
        simp [L9, fetchPcsOfLeak]) (combRun_pure_sub hcid _ (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ hsp
        dsimp only at hpc₀ hsp
        subst hpc₀
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x30) ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = (bcMmaddImm cid).toBitVec.setWidth 32 ∧
              st.ms.data.regs.get .sp = sp ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x2c)) 4])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 (b + 0x2c)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hc5 (by
            refine sl_addi (v := (bcMmaddImm cid).toBitVec.setWidth 32)
              (by rw [RegFile.get_x0, BitVec.zero_add]) fun r1 hr1 => ?_
            refine ⟨by congr 1, rfl,
              by rw [hr1, RegFile.get_set_same _ (by decide)],
              by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp],
              by simp [b, BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf9, dm9, csrs9⟩, pc9⟩, tr9⟩
        dsimp only at hp hdm ha0 hsp' hl
        rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := runBcBase cid) hfd5
          (by rcases hcid with rfl | rfl <;> decide +kernel)
          (by rcases hcid with rfl | rfl <;> decide +kernel) ?_
        refine .done _ ⟨⟨rfl, rfl,
          by rw [RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), hsp'],
          by rw [RegFile.get_set_same _ (by decide)]; rcases hcid with rfl |
            rfl <;> decide +kernel⟩,
          by simp [L9, b, BitVec.zero_add]⟩)
  rcases hP9 with ⟨hpc9, hdm9, ha09, hsp9, hra9⟩
  have hMmAddr : (bcMmaddImm cid).toBitVec.setWidth 32 + 0x1000#32 = bcMmaddAddr cid := by
    rcases hcid with rfl | rfl <;> decide +kernel
  have hmem9F : ks9.data.dmem =⋆
      Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec st3).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec st4).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆
      HalfsAt ((bcMmaddImm cid).toBitVec.setWidth 32 + 0x1000#32) (bcMmaddOps ++ [0xFFFF#16]) ⋆
      ((Eq ((UInt32.ofBitVec w0).At w0A) ⋆ Eq ((UInt32.ofBitVec w1).At w1A) ⋆
        Eq ((UInt32.ofBitVec jOld).At jA)) ⋆
       HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
       CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R) := by
    rw [hdm9, hMmAddr]
    unfold CombRunMem at hmem
    rw [sep_foc_bc2] at hmem
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  have hloc9 : BioLocalSramDom ks9.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom9
  obtain ⟨c10, sh10, ks10, st0', st1', st2', st4', hE10, hrel10, hpc10, hmem10, hsp10, _,
      hfif10, hfoth10, hdom10, hoff10⟩ :=
    c01_run_bc_io hcid hrel9 hloc9 hpc9 hsWf bcOps_all_valid.2.1 ha09 hsp9 hra9 hslotNe0
      (by rw [hMmAddr]; rcases hcid with rfl | rfl <;> decide) halSp
      (by rcases hcid with rfl | rfl <;> decide) hmem9F (by rw [hfif9]; exact hfifEmpty)
  have hpc10' : ks10.pc = pcAt 0#32 (b + 0x32) := by rw [hpc10]; unfold pcAt; rw [BitVec.zero_add]
  let L11 : LeakTrace 32 :=
    [.fetch (BitVec.ofNat 32 (b + 0x32)) 2, .fetch (BitVec.ofNat 32 (b + 0x34)) 4, .store jA .W32]
  obtain ⟨c11, sh11, ks11, hE11, hrel11, hP11, hdom11, hoff11, hfif11⟩ :=
    step_pure_block (L := L11) (pcs := ([0x32, 0x34]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks => ks.pc = pcAt 0#32 (b + 0x38) ∧
        CombRunMem cid sp st0' st1' st2' (BitVec.ofNat 32 (b + 0x32)) st4' w0 w1 6#32
          (evalBcSlots bcMmaddOps s) tblLo tblHi R ks.data.dmem ∧
        ks.data.regs.get .sp = sp)
      hrel10 (bioLocalSramDom_of_iff hloc9 hdom10) (by simp [L11, fetchPcsOfLeak])
      (combRun_pure_sub hcid _ (by decide)) (by rw [hpc10']; exact hc6)
      (by
        rcases hks10 : ks10 with ⟨⟨rf10, dm10, csrs10⟩, pc10⟩
        rw [hks10] at hpc10' hsp10 hmem10
        dsimp only at hpc10' hsp10 hmem10
        rw [hpc10']
        refine sl_addi (v := 6#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
        have hM10 : (Eq ((UInt32.ofBitVec jOld).At jA) ⋆
            (Eq ((UInt32.ofBitVec w0).At w0A) ⋆ (Eq ((UInt32.ofBitVec w1).At w1A) ⋆
             ((Eq ((UInt32.ofBitVec st0').At (sp + (-20#32))) ⋆
               Eq ((UInt32.ofBitVec st1').At (sp + (-16#32))) ⋆
               Eq ((UInt32.ofBitVec st2').At (sp + (-12#32))) ⋆
               Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (b + 0x32))).At (sp + (-8#32))) ⋆
               Eq ((UInt32.ofBitVec st4').At (sp + (-4#32)))) ⋆
              Slots8At sp (evalBcSlots bcMmaddOps s) ⋆
              HalfsAt (bcDblAddr cid) (bcDblOps ++ [0xFFFF#16]) ⋆
              HalfsAt (bcMmaddAddr cid) (bcMmaddOps ++ [0xFFFF#16]) ⋆
              CombTblAt (tblLoAddr cid) tblLo ⋆ CombTblAt (tblHiAddr cid) tblHi ⋆ R)))) dm10 := by
          rw [hMmAddr] at hmem10
          have h10 : CombRunMem cid sp st0' st1' st2' (BitVec.ofNat 32 (b + 0x32)) st4' w0 w1 jOld
              (evalBcSlots bcMmaddOps s) tblLo tblHi R dm10 := by
            unfold CombRunMem; rw [sep_foc_bc2]
            simpa only [Std.ExtHashMap.sep_assoc] using hmem10
          unfold CombRunMem at h10
          rw [sep_w01j, Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At w1A)),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At w0A))] at h10
          exact h10
        refine sl_sw (a := jA) (val := 6#32) (old := jOld) (R := _)
          (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp10, hjImm])
          (by rw [hr1, RegFile.get_set_same _ (by decide)]) hM10 halJ fun dm11 hdm11 => ?_
        refine ⟨⟨by congr 1, ?_,
          by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp10]⟩,
          by simp [L11, b, Nat.add_assoc, BitVec.zero_add]⟩
        unfold CombRunMem
        rw [sep_w01j, Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At w1A)),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At w0A))]
        exact hdm11)
  rcases hP11 with ⟨hpc11, hmem11, hsp11⟩
  have hEall := coreIoExec_forall_nil_left hE9 (coreIoExec_forall_nil_right hE10 hE11)
  have hPcs : (([0x2c, 0x30]).map fun d => BitVec.ofNat 32 (b + d)) ++
      (runBcPcs cid bcMmaddOps ++ (([0x32, 0x34]).map fun d => BitVec.ofNat 32 (b + d))) =
      combStep0MmPcs cid := by
    unfold combStep0MmPcs; simp only [b, List.append_assoc]
  have hd910 : ∀ a, a ∈ ks10.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom10 a).trans (hdom9 a)
  have hf910 : sh10.filter = sh₀.filter := (c01_flt hE10).trans (c01_flt hE9)
  exact ⟨c11, sh11, ks11, st0', st1', st2', BitVec.ofNat 32 (b + 0x32), st4',
    fun clks hl => hPcs ▸ hEall clks (hPcs.symm ▸ hl), hrel11, hpc11, hmem11, hsp11,
    by rw [hfif11]; exact hfif10, fun f hf => by rw [hfif11, hfoth10 f hf, hfif9],
    fun a => (hdom11 a).trans (hd910 a),
    bioOffDmemPreserved_trans hd910 hf910
      (bioOffDmemPreserved_trans hdom9 (c01_flt hE9) hoff9 hoff10) hoff11⟩

/-- **Unified Phase 1 Step 0 (`comb_step0_exec`)** for `COMB_RUN_4C`. -/
theorem comb_step0_exec {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp w0 w1 jOld st0 st1 st2 st3 st4 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)}
    {tblLo tblHi : Fin 8 → List (BitVec 32) × List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (combRunBase cid))
    (hsWf : Slots8Wf s) (hLoWf : CombTblWf tblLo) (hHiWf : CombTblWf tblHi)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halSp : isAligned .W32 sp = true)
    (hmem : CombRunMem cid sp st0 st1 st2 st3 st4 w0 w1 jOld s tblLo tblHi R ks₀.data.dmem)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (st0' st1' st2' st3' st4' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (comb4cStep0Pcs cid).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (comb4cStep0IoOps (c01PrivFifo cid) tblLo tblHi w0 w1 s) (comb4cStep0Pcs cid)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (combRunBase cid + 0x38) ∧
      CombRunMem cid sp st0' st1' st2' st3' st4' w0 w1 6#32
        (comb4cStep0Slots tblLo tblHi w0 w1 s) tblLo tblHi R ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hpc1, hmem1, hsp1, hfif1, hdom1, hoff1⟩ :=
    comb_step0_hi hcid hrel₀ hlocal₀ hpc₀ hsWf hHiWf hsp halSp hmem
  have hs1Wf : Slots8Wf (comb4cStep0Hi tblHi w0 w1 s) :=
    slots8Wf_set2 hsWf (hHiWf _).1 (by unfold feCnegPWords; rfl)
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom1
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hmem2, hsp2, hfif2, hdom2, hoff2⟩ :=
    comb_step0_lo hcid hrel1 hloc1 hpc1 hs1Wf hLoWf hsp1 halSp hmem1
  have hs2Wf : Slots8Wf (comb4cStep0Mid tblLo tblHi w0 w1 s) :=
    slots8Wf_set2 hs1Wf (hLoWf _).1 (by unfold feCnegPWords; rfl)
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1 hdom2
  obtain ⟨c3, sh3, ks3, st0', st1', st2', st3', st4', hE3, hrel3, hpc3, hmem3, hsp3,
      hfif3, hfoth3, hdom3, hoff3⟩ :=
    comb_step0_mmadd hcid hrel2 hloc2 hpc2 hs2Wf hsp2 hslotNe0 halSp hmem2
      (by rw [hfif2, hfif1]; exact hfifEmpty)
  have hEall := coreIoExec_forall_nil_left hE1 (coreIoExec_forall_nil_left hE2 hE3)
  have hPcs : combStep0HiPcs cid ++ (combStep0LoPcs cid ++ combStep0MmPcs cid) =
      comb4cStep0Pcs cid := by
    unfold combStep0HiPcs combStep0LoPcs combStep0MmPcs comb4cStep0Pcs
    simp only [List.append_assoc]
  have hd12 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom2 a).trans (hdom1 a)
  have hf12 : sh2.filter = sh₀.filter := (c01_flt hE2).trans (c01_flt hE1)
  exact ⟨c3, sh3, ks3, st0', st1', st2', st3', st4',
    fun clks hl => hPcs ▸ hEall clks (hPcs.symm ▸ hl), hrel3, hpc3, hmem3, hsp3, hfif3,
    fun f hf => by rw [hfoth3 f hf, hfif2, hfif1],
    fun a => (hdom3 a).trans (hd12 a),
    bioOffDmemPreserved_trans hd12 hf12
      (bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2) hoff3⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
