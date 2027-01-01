/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Auditable IHP SG13G2 (130nm BiCMOS) Open-PDK Standard-Cell & SRAM Library
(`LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2`)

Strictly Tier-0, `<= std3` (`0` `sorry`, `0` `native_decide`, `0` custom axioms) formalization
of the official LibreLane-pinned IHP `ihp-sg13g2` (`c4b8b4e5e7a05f375cca3815d51b3a37721fbf5c`)
digital standard-cell library (`sg13g2_stdcell.v`, `84` total foundry cells) and hard SRAM macros:
- **54** functional combinational / buffer / tie / delay cells across **27** unique Boolean
  equations (`eq01`..`eq27`), verified against `sg13g2_stdcell_typ_1p20V_25C.lib` and
  `sg13g2_stdcell.v`.
- **8** zero-output physical filler / decap / antenna / sighold cells emitted by OpenROAD P&R
  (`sg13g2_fill_{1,2,4,8}`, `sg13g2_decap_{4,8}`, `sg13g2_antennanp`, `sg13g2_sighold`).
- **12** sequential / ICG / resetless-latch primitives (`9` DFF/SDFF, `2` ICG, `1` resetless latch)
  across **8** archetypes.
- **10** excluded cells (`6` tristate `sg13g2_ebufn_*`/`sg13g2_einvn_*`, plus `4` async-reset
  latches `sg13g2_dlhr_1`/`sg13g2_dlhrq_1`/`sg13g2_dllr_1`/`sg13g2_dllrq_1` whose `RESET_B` pin is
  not modeled by `LatchSpec`) so no tristate or unmodeled reset pin can silently lower
  (`54 + 8 + 12 + 6 + 4 = 84`).
- **11** official foundry 1P SRAM blackbox macros (`RM_IHPSG13_1P_*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2

open LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. Pinned Official IHP SG13G2 PDK Metadata -/

/-- Pinned LibreLane 3.0.17 / Ciel `ihp-sg13g2` PDK commit hash. -/
def ihpSg13g2PdkCommit : String :=
  "c4b8b4e5e7a05f375cca3815d51b3a37721fbf5c"

/-- Pinned SHA-256 of official `sg13g2_stdcell/verilog/sg13g2_stdcell.v` (`53,835` B). -/
def sha256_sg13g2StdcellV : String :=
  "28343754a828972d614c15b7db27892e92a8c16e49fc06ed69d858a659942ed4"

/-! ## 2. The 27 Unique Combinational / Tie / Delay Equations (`54` Cells) -/

/-- Eq 01 (`a21o_{1,2}`): `X = (A1 & A2) | B1` -/
def eq01_a21o : CellKind :=
  .comb { inputs := ["A1", "A2", "B1"]
        , outputs := [("X", .or (.and (.pin "A1") (.pin "A2")) (.pin "B1"))] }

/-- Eq 02 (`a21oi_{1,2}`): `Y = ~((A1 & A2) | B1)` -/
def eq02_a21oi : CellKind :=
  .comb { inputs := ["A1", "A2", "B1"]
        , outputs := [("Y", .not (.or (.and (.pin "A1") (.pin "A2")) (.pin "B1")))] }

/-- Eq 03 (`a221oi_1`): `Y = ~((A1 & A2) | (B1 & B2) | C1)` -/
def eq03_a221oi : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2", "C1"]
        , outputs := [("Y", .not (.or (.or (.and (.pin "A1") (.pin "A2"))
            (.and (.pin "B1") (.pin "B2"))) (.pin "C1")))] }

/-- Eq 04 (`a22oi_1`): `Y = ~((A1 & A2) | (B1 & B2))` -/
def eq04_a22oi : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"]
        , outputs := [("Y", .not (.or (.and (.pin "A1") (.pin "A2"))
            (.and (.pin "B1") (.pin "B2"))))] }

/-- Eq 05 (`and2_{1,2}`): `X = A & B` -/
def eq05_and2 : CellKind :=
  .comb { inputs := ["A", "B"], outputs := [("X", .and (.pin "A") (.pin "B"))] }

/-- Eq 06 (`and3_{1,2}`): `X = A & B & C` -/
def eq06_and3 : CellKind :=
  .comb { inputs := ["A", "B", "C"]
        , outputs := [("X", .and (.and (.pin "A") (.pin "B")) (.pin "C"))] }

/-- Eq 07 (`and4_{1,2}`): `X = A & B & C & D` -/
def eq07_and4 : CellKind :=
  .comb { inputs := ["A", "B", "C", "D"]
        , outputs := [("X", .and (.and (.and (.pin "A") (.pin "B")) (.pin "C")) (.pin "D"))] }

/-- Eq 08 (`buf_{1,2,4,8,16}`, `dlygate4sd{1,2,3}_1`): `X = A` -/
def eq08_buf : CellKind :=
  .comb { inputs := ["A"], outputs := [("X", .pin "A")] }

/-- Eq 09 (`inv_{1,2,4,8,16}`): `Y = ~A` -/
def eq09_inv : CellKind :=
  .comb { inputs := ["A"], outputs := [("Y", .not (.pin "A"))] }

/-- Eq 10 (`mux2_{1,2}`): `X = S ? A1 : A0` -/
def eq10_mux2 : CellKind :=
  .comb { inputs := ["A0", "A1", "S"]
        , outputs := [("X", .ite (.pin "S") (.pin "A1") (.pin "A0"))] }

/-- Eq 11 (`mux4_1`): `X = S1 ? (S0 ? A3 : A2) : (S0 ? A1 : A0)` -/
def eq11_mux4 : CellKind :=
  .comb { inputs := ["A0", "A1", "A2", "A3", "S0", "S1"]
        , outputs := [("X", .ite (.pin "S1")
            (.ite (.pin "S0") (.pin "A3") (.pin "A2"))
            (.ite (.pin "S0") (.pin "A1") (.pin "A0")))] }

/-- Eq 12 (`nand2_{1,2}`): `Y = ~(A & B)` -/
def eq12_nand2 : CellKind :=
  .comb { inputs := ["A", "B"], outputs := [("Y", .not (.and (.pin "A") (.pin "B")))] }

/-- Eq 13 (`nand2b_{1,2}`): `Y = ~(~A_N & B)` -/
def eq13_nand2b : CellKind :=
  .comb { inputs := ["A_N", "B"]
        , outputs := [("Y", .not (.and (.not (.pin "A_N")) (.pin "B")))] }

/-- Eq 14 (`nand3_1`): `Y = ~(A & B & C)` -/
def eq14_nand3 : CellKind :=
  .comb { inputs := ["A", "B", "C"]
        , outputs := [("Y", .not (.and (.and (.pin "A") (.pin "B")) (.pin "C")))] }

/-- Eq 15 (`nand3b_1`): `Y = ~(~A_N & B & C)` -/
def eq15_nand3b : CellKind :=
  .comb { inputs := ["A_N", "B", "C"]
        , outputs := [("Y", .not (.and (.and (.not (.pin "A_N")) (.pin "B")) (.pin "C")))] }

/-- Eq 16 (`nand4_1`): `Y = ~(A & B & C & D)` -/
def eq16_nand4 : CellKind :=
  .comb { inputs := ["A", "B", "C", "D"]
        , outputs := [("Y", .not (.and (.and (.and (.pin "A") (.pin "B"))
            (.pin "C")) (.pin "D")))] }

/-- Eq 17 (`nor2_{1,2}`): `Y = ~(A | B)` -/
def eq17_nor2 : CellKind :=
  .comb { inputs := ["A", "B"], outputs := [("Y", .not (.or (.pin "A") (.pin "B")))] }

/-- Eq 18 (`nor2b_{1,2}`): `Y = ~(A | ~B_N)` -/
def eq18_nor2b : CellKind :=
  .comb { inputs := ["A", "B_N"]
        , outputs := [("Y", .not (.or (.pin "A") (.not (.pin "B_N"))))] }

/-- Eq 19 (`nor3_{1,2}`): `Y = ~(A | B | C)` -/
def eq19_nor3 : CellKind :=
  .comb { inputs := ["A", "B", "C"]
        , outputs := [("Y", .not (.or (.or (.pin "A") (.pin "B")) (.pin "C")))] }

/-- Eq 20 (`nor4_{1,2}`): `Y = ~(A | B | C | D)` -/
def eq20_nor4 : CellKind :=
  .comb { inputs := ["A", "B", "C", "D"]
        , outputs := [("Y", .not (.or (.or (.or (.pin "A") (.pin "B"))
            (.pin "C")) (.pin "D")))] }

/-- Eq 21 (`o21ai_1`): `Y = ~((A1 | A2) & B1)` -/
def eq21_o21ai : CellKind :=
  .comb { inputs := ["A1", "A2", "B1"]
        , outputs := [("Y", .not (.and (.or (.pin "A1") (.pin "A2")) (.pin "B1")))] }

/-- Eq 22 (`or2_{1,2}`): `X = A | B` -/
def eq22_or2 : CellKind :=
  .comb { inputs := ["A", "B"], outputs := [("X", .or (.pin "A") (.pin "B"))] }

/-- Eq 23 (`or3_{1,2}`): `X = A | B | C` -/
def eq23_or3 : CellKind :=
  .comb { inputs := ["A", "B", "C"]
        , outputs := [("X", .or (.or (.pin "A") (.pin "B")) (.pin "C"))] }

/-- Eq 24 (`or4_{1,2}`): `X = A | B | C | D` -/
def eq24_or4 : CellKind :=
  .comb { inputs := ["A", "B", "C", "D"]
        , outputs := [("X", .or (.or (.or (.pin "A") (.pin "B")) (.pin "C")) (.pin "D"))] }

/-- Eq 25 (`tiehi`): `L_HI = 1` -/
def eq25_tiehi : CellKind :=
  .comb { inputs := [], outputs := [("L_HI", .const true)] }

/-- Eq 26 (`tielo`): `L_LO = 0` -/
def eq26_tielo : CellKind :=
  .comb { inputs := [], outputs := [("L_LO", .const false)] }

/-- Eq 27 (`xnor2_1`, `xor2_1`): `Y = ~(A ^ B)` / `X = A ^ B` -/
def eq27_xnor2 : CellKind :=
  .comb { inputs := ["A", "B"], outputs := [("Y", .not (.xor (.pin "A") (.pin "B")))] }

def eq28_xor2 : CellKind :=
  .comb { inputs := ["A", "B"], outputs := [("X", .xor (.pin "A") (.pin "B"))] }

/-- All `54` functional combinational standard cells in `sg13g2_stdcell`. -/
def sg13g2CombEntries : List (String × CellKind) :=
  [ ("sg13g2_a21o_1", eq01_a21o), ("sg13g2_a21o_2", eq01_a21o)
  , ("sg13g2_a21oi_1", eq02_a21oi), ("sg13g2_a21oi_2", eq02_a21oi)
  , ("sg13g2_a221oi_1", eq03_a221oi)
  , ("sg13g2_a22oi_1", eq04_a22oi)
  , ("sg13g2_and2_1", eq05_and2), ("sg13g2_and2_2", eq05_and2)
  , ("sg13g2_and3_1", eq06_and3), ("sg13g2_and3_2", eq06_and3)
  , ("sg13g2_and4_1", eq07_and4), ("sg13g2_and4_2", eq07_and4)
  , ("sg13g2_buf_1", eq08_buf), ("sg13g2_buf_2", eq08_buf)
  , ("sg13g2_buf_4", eq08_buf), ("sg13g2_buf_8", eq08_buf), ("sg13g2_buf_16", eq08_buf)
  , ("sg13g2_dlygate4sd1_1", eq08_buf), ("sg13g2_dlygate4sd2_1", eq08_buf)
  , ("sg13g2_dlygate4sd3_1", eq08_buf)
  , ("sg13g2_inv_1", eq09_inv), ("sg13g2_inv_2", eq09_inv)
  , ("sg13g2_inv_4", eq09_inv), ("sg13g2_inv_8", eq09_inv), ("sg13g2_inv_16", eq09_inv)
  , ("sg13g2_mux2_1", eq10_mux2), ("sg13g2_mux2_2", eq10_mux2)
  , ("sg13g2_mux4_1", eq11_mux4)
  , ("sg13g2_nand2_1", eq12_nand2), ("sg13g2_nand2_2", eq12_nand2)
  , ("sg13g2_nand2b_1", eq13_nand2b), ("sg13g2_nand2b_2", eq13_nand2b)
  , ("sg13g2_nand3_1", eq14_nand3)
  , ("sg13g2_nand3b_1", eq15_nand3b)
  , ("sg13g2_nand4_1", eq16_nand4)
  , ("sg13g2_nor2_1", eq17_nor2), ("sg13g2_nor2_2", eq17_nor2)
  , ("sg13g2_nor2b_1", eq18_nor2b), ("sg13g2_nor2b_2", eq18_nor2b)
  , ("sg13g2_nor3_1", eq19_nor3), ("sg13g2_nor3_2", eq19_nor3)
  , ("sg13g2_nor4_1", eq20_nor4), ("sg13g2_nor4_2", eq20_nor4)
  , ("sg13g2_o21ai_1", eq21_o21ai)
  , ("sg13g2_or2_1", eq22_or2), ("sg13g2_or2_2", eq22_or2)
  , ("sg13g2_or3_1", eq23_or3), ("sg13g2_or3_2", eq23_or3)
  , ("sg13g2_or4_1", eq24_or4), ("sg13g2_or4_2", eq24_or4)
  , ("sg13g2_tiehi", eq25_tiehi), ("sg13g2_tielo", eq26_tielo)
  , ("sg13g2_xnor2_1", eq27_xnor2), ("sg13g2_xor2_1", eq28_xor2)
  ]

/-! ## 3. Zero-Output Physical Cells Emitted by Post-P&R (`8` Cells) -/

/-- Zero-pin physical cell (`fill`, `decap`). -/
def physNoPin : CellKind := .comb { inputs := [], outputs := [] }

/-- One-input zero-output antenna protection diode (`antennanp`). -/
def physAntenna : CellKind := .comb { inputs := ["A"], outputs := [] }

/-- Bus-keeper / sighold cell (`sighold`). -/
def physSighold : CellKind := .comb { inputs := ["SH"], outputs := [] }

/-- All `8` zero-output physical cells present in post-P&R `sg13g2` netlists. -/
def sg13g2PhysEntries : List (String × CellKind) :=
  [ ("sg13g2_fill_1", physNoPin), ("sg13g2_fill_2", physNoPin)
  , ("sg13g2_fill_4", physNoPin), ("sg13g2_fill_8", physNoPin)
  , ("sg13g2_decap_4", physNoPin), ("sg13g2_decap_8", physNoPin)
  , ("sg13g2_antennanp", physAntenna), ("sg13g2_sighold", physSighold)
  ]

/-! ## 4. Sequential / ICG / Resetless-Latch Primitives (`12` Cells) -/

/-- Active-low asynchronous clear (`RESET_B = 0 => Q := 0`). -/
def rstBAsyncClear : DffResetSpec :=
  { kind := .async, pin := some "RESET_B", pol := .low, resetVal := false }

/-- Active-low asynchronous preset (`SET_B = 0 => Q := 1`). -/
def setBAsyncSet : DffResetSpec :=
  { kind := .async, pin := some "SET_B", pol := .low, resetVal := true }

/-- Standard IHP scan-mux specification (`SCE` active-high, `SCD` scan-data). -/
def ihpScanSpec : DffScanSpec :=
  { sePin := "SCE", sePol := .high, siPin := "SCD" }

def arch_dfrbp : CellKind :=
  .dff { clkPin := "CLK", clkPol := .posedge
       , lanes := [{ dPin := "D", qPin := "Q", qnPin := some "Q_N"
                   , rst := rstBAsyncClear, preset := {}, scan := none }] }

def arch_dfrbpq : CellKind :=
  .dff { clkPin := "CLK", clkPol := .posedge
       , lanes := [{ dPin := "D", qPin := "Q", qnPin := none
                   , rst := rstBAsyncClear, preset := {}, scan := none }] }

def arch_sdfrbp : CellKind :=
  .dff { clkPin := "CLK", clkPol := .posedge
       , lanes := [{ dPin := "D", qPin := "Q", qnPin := some "Q_N"
                   , rst := rstBAsyncClear, preset := {}, scan := some ihpScanSpec }] }

def arch_sdfrbpq : CellKind :=
  .dff { clkPin := "CLK", clkPol := .posedge
       , lanes := [{ dPin := "D", qPin := "Q", qnPin := none
                   , rst := rstBAsyncClear, preset := {}, scan := some ihpScanSpec }] }

def arch_sdfbbp : CellKind :=
  .dff { clkPin := "CLK", clkPol := .posedge
       , lanes := [{ dPin := "D", qPin := "Q", qnPin := some "Q_N"
                   , rst := rstBAsyncClear, preset := setBAsyncSet
                   , scan := some ihpScanSpec }] }

def arch_lgcp : CellKind :=
  .icg { clkPin := "CLK", enPin := "GATE", enPol := .high
       , tePin := none, gclkPin := "GCLK", edgePol := .posedge }

def arch_slgcp : CellKind :=
  .icg { clkPin := "CLK", enPin := "GATE", enPol := .high
       , tePin := some "SCE", gclkPin := "GCLK", edgePol := .posedge }

def arch_dlhq : CellKind :=
  .latch { dPin := "D", enPin := "GATE", enPol := .high
         , qPin := "Q", qnPin := none, transparent := true }

/-- Foundry active-high, active-low-async-clear level-sensitive latch (`sg13*_dlhrq_1`),
matching Liberty `latch (IQ, IQN) { clear : "!RESET_B"; data_in : "D"; enable : "GATE"; }`.
Marked `transparent := false, stateHolding := true` so direct single-edge lowering rejects
it unless reduced through verified `LatchPhaseReduction`. -/
def arch_dlhrq : CellKind :=
  .latch { dPin := "D", enPin := "GATE", enPol := .high
         , qPin := "Q", qnPin := none, transparent := false
         , rst := { kind := .async, pin := some "RESET_B", pol := .low, resetVal := false }
         , stateHolding := true }

/-- All `12` sequential / ICG / resetless-latch cells in `sg13g2_stdcell`. -/
def sg13g2SeqEntries : List (String × CellKind) :=
  [ ("sg13g2_dfrbp_1", arch_dfrbp), ("sg13g2_dfrbp_2", arch_dfrbp)
  , ("sg13g2_dfrbpq_1", arch_dfrbpq), ("sg13g2_dfrbpq_2", arch_dfrbpq)
  , ("sg13g2_sdfrbp_1", arch_sdfrbp), ("sg13g2_sdfrbp_2", arch_sdfrbp)
  , ("sg13g2_sdfrbpq_1", arch_sdfrbpq), ("sg13g2_sdfrbpq_2", arch_sdfrbpq)
  , ("sg13g2_sdfbbp_1", arch_sdfbbp)
  , ("sg13g2_lgcp_1", arch_lgcp), ("sg13g2_slgcp_1", arch_slgcp)
  , ("sg13g2_dlhq_1", arch_dlhq)
  ]

/-- Opt-in `13`-entry sequential list extending `sg13g2SeqEntries` with `sg13g2_dlhrq_1`
for verified pulsed-ICG latch register files (`LatchPhaseReduction`). -/
def sg13g2LatchSeqEntries : List (String × CellKind) :=
  sg13g2SeqEntries ++ [("sg13g2_dlhrq_1", arch_dlhrq)]

/-- Remaining `3` async-reset latch cells still excluded even in opt-in latch-RF mode. -/
def sg13g2LatchExcludedAsyncLatchNames : List String :=
  [ "sg13g2_dlhr_1", "sg13g2_dllr_1", "sg13g2_dllrq_1" ]

/-- The `6` tristate cells intentionally excluded from `sg13g2Lib`. -/
def sg13g2ExcludedTristateNames : List String :=
  [ "sg13g2_ebufn_2", "sg13g2_ebufn_4", "sg13g2_ebufn_8"
  , "sg13g2_einvn_2", "sg13g2_einvn_4", "sg13g2_einvn_8"
  ]

/-- The `4` async-reset latch cells intentionally excluded from `sg13g2Lib` so an unmodeled
`RESET_B` pin on a latch can never silently lower. -/
def sg13g2ExcludedAsyncLatchNames : List String :=
  [ "sg13g2_dlhr_1", "sg13g2_dlhrq_1", "sg13g2_dllr_1", "sg13g2_dllrq_1" ]

/-! ## 5. Official IHP SG13G2 Hard SRAM Macro Blackboxes (`8` Macros) -/

/-- Construct a `RM_IHPSG13_1P_<depth>x<width>_c2_bm_bist` blackbox spec. -/
def mkIhpSram1pBmBist (addrW dataW : Nat) : CellKind :=
  .blackbox
    { ports :=
        [ { name := "A_CLK", dir := .input, width := 1 }
        , { name := "A_MEN", dir := .input, width := 1 }
        , { name := "A_WEN", dir := .input, width := 1 }
        , { name := "A_REN", dir := .input, width := 1 }
        , { name := "A_ADDR", dir := .input, width := addrW }
        , { name := "A_DIN", dir := .input, width := dataW }
        , { name := "A_DLY", dir := .input, width := 1 }
        , { name := "A_DOUT", dir := .output, width := dataW }
        , { name := "A_BM", dir := .input, width := dataW }
        , { name := "A_BIST_CLK", dir := .input, width := 1 }
        , { name := "A_BIST_EN", dir := .input, width := 1 }
        , { name := "A_BIST_MEN", dir := .input, width := 1 }
        , { name := "A_BIST_WEN", dir := .input, width := 1 }
        , { name := "A_BIST_REN", dir := .input, width := 1 }
        , { name := "A_BIST_ADDR", dir := .input, width := addrW }
        , { name := "A_BIST_DIN", dir := .input, width := dataW }
        , { name := "A_BIST_BM", dir := .input, width := dataW }
        ] }

/-- Official IHP SG13G2 1P SRAM blackbox entries (`512B`..`16KB`). -/
def sg13g2SramEntries : List (String × CellKind) :=
  [ ("RM_IHPSG13_1P_256x16_c2_bm_bist", mkIhpSram1pBmBist 8 16)
  , ("RM_IHPSG13_1P_512x16_c2_bm_bist", mkIhpSram1pBmBist 9 16)
  , ("RM_IHPSG13_1P_256x32_c2_bm_bist", mkIhpSram1pBmBist 8 32)
  , ("RM_IHPSG13_1P_512x32_c2_bm_bist", mkIhpSram1pBmBist 9 32)
  , ("RM_IHPSG13_1P_1024x32_c2_bm_bist", mkIhpSram1pBmBist 10 32)
  , ("RM_IHPSG13_1P_256x48_c2_bm_bist", mkIhpSram1pBmBist 8 48)
  , ("RM_IHPSG13_1P_256x64_c2_bm_bist", mkIhpSram1pBmBist 8 64)
  , ("RM_IHPSG13_1P_512x64_c2_bm_bist", mkIhpSram1pBmBist 9 64)
  , ("RM_IHPSG13_1P_1024x64_c2_bm_bist", mkIhpSram1pBmBist 10 64)
  , ("RM_IHPSG13_1P_2048x64_c2_bm_bist", mkIhpSram1pBmBist 11 64)
  , ("RM_IHPSG13_1P_64x64_c2_bm_bist", mkIhpSram1pBmBist 6 64)
  ]

/-! ## 6. Complete `sg13g2Lib` & Kernel-Checked TCB Audit (`<= std3`) -/

/-- Complete `85`-entry IHP SG13G2 lookup list (`54` comb + `8` phys + `12` seq + `11` SRAM). -/
def sg13g2Entries : List (String × CellKind) :=
  sg13g2CombEntries ++ sg13g2PhysEntries ++ sg13g2SeqEntries ++ sg13g2SramEntries

/-- Fast `HashMap`-backed `CellLib` for whole-netlist elaboration. -/
def sg13g2Lib : CellLib := CellLib.ofList sg13g2Entries

/-- Pure `List`-backed `CellLib` for kernel-reducible audit proofs. -/
def sg13g2LibPure : CellLib :=
  ⟨fun name => (sg13g2Entries.find? (fun e => e.1 == name)).map Prod.snd⟩

def hasNoDups : List String → Bool
  | [] => true
  | x :: rest => if rest.contains x then false else hasNoDups rest

def combCellWf : CellKind → Bool
  | .comb spec =>
    hasNoDups spec.inputs && !(spec.outputs.isEmpty) &&
    hasNoDups (spec.outputs.map Prod.fst) &&
    spec.outputs.all fun (_, expr) => expr.pins.all fun p => spec.inputs.contains p
  | _ => false

def physCellWf : CellKind → Bool
  | .comb spec => hasNoDups spec.inputs && spec.outputs.isEmpty
  | _ => false

theorem sg13g2_inventory_accounting :
    sg13g2CombEntries.length = 54 ∧
    sg13g2PhysEntries.length = 8 ∧
    sg13g2SeqEntries.length = 12 ∧
    sg13g2ExcludedTristateNames.length = 6 ∧
    sg13g2ExcludedAsyncLatchNames.length = 4 ∧
    sg13g2CombEntries.length + sg13g2PhysEntries.length +
      sg13g2SeqEntries.length + sg13g2ExcludedTristateNames.length +
      sg13g2ExcludedAsyncLatchNames.length = 84 ∧
    sg13g2SramEntries.length = 11 ∧
    sg13g2Entries.length = 85 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sg13g2_names_nodup :
    hasNoDups (sg13g2Entries.map Prod.fst) = true := by decide

theorem sg13g2_tristate_excluded :
    sg13g2ExcludedTristateNames.all (fun n => !((sg13g2Entries.map Prod.fst).contains n)) =
      true ∧
    sg13g2ExcludedAsyncLatchNames.all (fun n => !((sg13g2Entries.map Prod.fst).contains n)) =
      true := ⟨rfl, rfl⟩

theorem sg13g2_comb_all_wf :
    sg13g2CombEntries.all (fun e => combCellWf e.2) = true := rfl

theorem sg13g2_phys_all_wf :
    sg13g2PhysEntries.all (fun e => physCellWf e.2) = true := rfl

def evalCombOut (cellName outPin : String) (env : String → Bool) : Option Bool :=
  match sg13g2LibPure.lookup cellName with
  | some (.comb spec) => (spec.outputs.find? (fun o => o.1 == outPin)).map fun o => o.2.eval env
  | _ => none

theorem sg13g2_key_gates_truth_table (a b c d : Bool) :
    let env : String → Bool
      | "A" | "A1" | "A0" | "A_N" => a
      | "B" | "A2" | "B_N" => b
      | "C" | "B1" | "S" | "S0" => c
      | "D" | "B2" | "S1" => d
      | _ => false
    evalCombOut "sg13g2_and2_1" "X" env = some (a && b) ∧
    evalCombOut "sg13g2_or2_1" "X" env = some (a || b) ∧
    evalCombOut "sg13g2_inv_1" "Y" env = some (!a) ∧
    evalCombOut "sg13g2_buf_1" "X" env = some a ∧
    evalCombOut "sg13g2_dlygate4sd3_1" "X" env = some a ∧
    evalCombOut "sg13g2_nand2_1" "Y" env = some (!(a && b)) ∧
    evalCombOut "sg13g2_nand2b_1" "Y" env = some (!((!a) && b)) ∧
    evalCombOut "sg13g2_nor2_1" "Y" env = some (!(a || b)) ∧
    evalCombOut "sg13g2_nor2b_1" "Y" env = some (!(a || (!b))) ∧
    evalCombOut "sg13g2_xor2_1" "X" env = some (a ^^ b) ∧
    evalCombOut "sg13g2_xnor2_1" "Y" env = some (!(a ^^ b)) ∧
    evalCombOut "sg13g2_a21o_1" "X" env = some ((a && b) || c) ∧
    evalCombOut "sg13g2_a21oi_1" "Y" env = some (!((a && b) || c)) ∧
    evalCombOut "sg13g2_o21ai_1" "Y" env = some (!((a || b) && c)) ∧
    evalCombOut "sg13g2_tiehi" "L_HI" env = some true ∧
    evalCombOut "sg13g2_tielo" "L_LO" env = some false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sg13g2_mux_truth_table (a0 a1 a2 a3 s0 s1 : Bool) :
    let env : String → Bool
      | "A0" => a0 | "A1" => a1 | "A2" => a2 | "A3" => a3
      | "S0" => s0 | "S1" => s1 | "S" => s0 | _ => false
    evalCombOut "sg13g2_mux2_1" "X" env = some (if s0 then a1 else a0) ∧
    evalCombOut "sg13g2_mux4_1" "X" env =
      some (if s1 then (if s0 then a3 else a2) else (if s0 then a1 else a0)) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases s0 <;> cases s1 <;> decide

theorem sg13g2_dfrbpq_async_clear_truth_table (clkActive d rstB curQ : Bool) :
    sg13g2LibPure.lookup "sg13g2_dfrbpq_1" = some arch_dfrbpq ∧
    let env : NetId → Bool | 0 => d | 1 => rstB | _ => false
    let f : ElabFlop :=
      { instName := "u_ff", laneIdx := 0, qId := 2, dSig := .net 0, enConds := []
      , rst := { kind := .async, sig? := some (.net 1), active := false, resetVal := false }
      , rootClock := .const false, clkPol := .posedge }
    evalFlopNext clkActive env f curQ =
      (if !rstB then false else if clkActive then d else curQ) := by
  refine ⟨rfl, ?_⟩
  cases clkActive <;> cases d <;> cases rstB <;> cases curQ <;> rfl

/-- Dual-output `dfrbp_{1,2}` (`Q` + `Q_N`) and `dfrbpq_{1,2}` lookup & `qnPin` parity (`R38-M2`,
matching `StdCellsIhpSg13cmos5l`). -/
theorem sg13g2_dfrbp_variants_parity :
    sg13g2LibPure.lookup "sg13g2_dfrbpq_1" = some arch_dfrbpq ∧
    sg13g2LibPure.lookup "sg13g2_dfrbpq_2" = some arch_dfrbpq ∧
    sg13g2LibPure.lookup "sg13g2_dfrbp_1" = some arch_dfrbp ∧
    sg13g2LibPure.lookup "sg13g2_dfrbp_2" = some arch_dfrbp ∧
    (match arch_dfrbp with
     | .dff spec => spec.lanes.map (·.qnPin) == [some "Q_N"]
     | _ => false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#assert_std3 sg13g2_inventory_accounting
#assert_std3 sg13g2_names_nodup
#assert_std3 sg13g2_tristate_excluded
#assert_std3 sg13g2_comb_all_wf
#assert_std3 sg13g2_phys_all_wf
#assert_std3 sg13g2_key_gates_truth_table
#assert_std3 sg13g2_mux_truth_table
#assert_std3 sg13g2_dfrbpq_async_clear_truth_table
#assert_std3 sg13g2_dfrbp_variants_parity

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
