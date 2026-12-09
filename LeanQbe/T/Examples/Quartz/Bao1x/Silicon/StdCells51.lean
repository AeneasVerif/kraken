module

public import LeanQbe.T.Examples.Cec.Netlist.Cells

/-!
# Human-Auditable 51-Equation Combinational Standard-Cell Library (`StdCells51`)

Strictly local Baochip/VexRiscv taped-out netlist standard-cell table generated from
`vex-sim/lib/netlist/stdcells_rtl.v` and exhaustively validated (87 cells, 682 truth-table
rows, 0 mismatches) for zero-Yosys structural lowering via `LeanQbe.T.Examples.Cec.Netlist`.

- **51** unique combinational Boolean equations (`eq01` .. `eq51`)
- **87** distinct combinational standard cells covering 100% of combinational leaf
  instances across all `597` modules (`373,584` lines) of `vex-redacted-clean.v`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCells51

open LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. The 51 Unique Combinational Standard-Cell Equations -/

/-- Eq 01 (AN2D): `Z = A1 & A2` -/
def eq01_AN2D : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("Z", .and (.pin "A1") (.pin "A2"))] }

/-- Eq 02 (AN3D): `Z = A1 & A2 & A3` -/
def eq02_AN3D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"], outputs := [("Z",
    .and (.and (.pin "A1") (.pin "A2")) (.pin "A3"))] }

/-- Eq 03 (AN4D): `Z = A1 & A2 & A3 & A4` -/
def eq03_AN4D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"], outputs := [("Z",
    .and (.and (.and (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "A4"))] }

/-- Eq 04 (AO211D): `Z = (A1 & A2) | B | C` -/
def eq04_AO211D : CellKind :=
  .comb { inputs := ["A1", "A2", "B", "C"], outputs := [("Z",
    .or (.or (.and (.pin "A1") (.pin "A2")) (.pin "B")) (.pin "C"))] }

/-- Eq 05 (AO21D): `Z = (A1 & A2) | B` -/
def eq05_AO21D : CellKind :=
  .comb { inputs := ["A1", "A2", "B"], outputs := [("Z",
    .or (.and (.pin "A1") (.pin "A2")) (.pin "B"))] }

/-- Eq 06 (AO22D): `Z = (A1 & A2) | (B1 & B2)` -/
def eq06_AO22D : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"], outputs := [("Z",
    .or (.and (.pin "A1") (.pin "A2")) (.and (.pin "B1") (.pin "B2")))] }

/-- Eq 07 (AOI21, AOI21D, AOI21OPTREPBD): `ZN = ~((A1 & A2) | B)` -/
def eq07_AOI21 : CellKind :=
  .comb { inputs := ["A1", "A2", "B"], outputs := [("ZN",
    .not (.or (.and (.pin "A1") (.pin "A2")) (.pin "B")))] }

/-- Eq 08 (AOI211D, AOI211OPTREPBD): `ZN = ~((A1 & A2) | B | C)` -/
def eq08_AOI211D : CellKind :=
  .comb { inputs := ["A1", "A2", "B", "C"], outputs := [("ZN",
    .not (.or (.or (.and (.pin "A1") (.pin "A2")) (.pin "B")) (.pin "C")))] }

/-- Eq 09 (AOI22, AOI22D): `ZN = ~((A1 & A2) | (B1 & B2))` -/
def eq09_AOI22 : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"], outputs := [("ZN",
    .not (.or (.and (.pin "A1") (.pin "A2")) (.and (.pin "B1") (.pin "B2"))))] }

/-- Eq 10 (AOI31D): `ZN = ~((A1 & A2 & A3) | B)` -/
def eq10_AOI31D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "B"], outputs := [("ZN",
    .not (.or (.and (.and (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "B")))] }

/-- Eq 11 (BUFF, BUFFD, CKBD, DCCKBD, DEL025D, DEL050MD, DEL100MD): `Z = I` -/
def eq11_BUFF : CellKind :=
  .comb { inputs := ["I"], outputs := [("Z", .pin "I")] }

/-- Eq 12 (CKMUX2D, MUX2D, MUX2OPTD): `Z = S ? I1 : I0` -/
def eq12_CKMUX2D : CellKind :=
  .comb { inputs := ["I0", "I1", "S"], outputs := [("Z", .ite (.pin "S") (.pin "I1") (.pin "I0"))] }

/-- Eq 13 (DCCKND, INV, INVD): `ZN = ~I` -/
def eq13_DCCKND : CellKind :=
  .comb { inputs := ["I"], outputs := [("ZN", .not (.pin "I"))] }

/-- Eq 14 (FA1D, FA1OPTCD, FA1OPTSD): `S = A ^ B ^ CI; CO = (A & B) | (A & CI) | (B & CI)` -/
def eq14_FA1D : CellKind :=
  .comb { inputs := ["A", "B", "CI"], outputs := [("S",
    .xor (.xor (.pin "A") (.pin "B")) (.pin "CI")), ("CO",
      .or (.or (.and (.pin "A") (.pin "B")) (.and (.pin "A") (.pin "CI"))) (.and (.pin "B") (.pin
        "CI")))] }

/-- Eq 15 (HA1D): `S = A ^ B; CO = A & B` -/
def eq15_HA1D : CellKind :=
  .comb { inputs := ["A", "B"], outputs := [("S", .xor (.pin "A") (.pin "B")), ("CO",
    .and (.pin "A") (.pin "B"))] }

/-- Eq 16 (IAO21D): `ZN = ~((~A1 & ~A2) | B)` -/
def eq16_IAO21D : CellKind :=
  .comb { inputs := ["A1", "A2", "B"], outputs := [("ZN",
    .not (.or (.and (.not (.pin "A1")) (.not (.pin "A2"))) (.pin "B")))] }

/-- Eq 17 (IAO22D): `ZN = ~((~A1 & ~A2) | (B1 & B2))` -/
def eq17_IAO22D : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"], outputs := [("ZN",
    .not (.or (.and (.not (.pin "A1")) (.not (.pin "A2"))) (.and (.pin "B1") (.pin "B2"))))] }

/-- Eq 18 (IND2D): `ZN = ~(~A1 & B1)` -/
def eq18_IND2D : CellKind :=
  .comb { inputs := ["A1", "B1"], outputs := [("ZN", .not (.and (.not (.pin "A1")) (.pin "B1")))] }

/-- Eq 19 (IND3D): `ZN = ~(~A1 & B1 & B2)` -/
def eq19_IND3D : CellKind :=
  .comb { inputs := ["A1", "B1", "B2"], outputs := [("ZN",
    .not (.and (.and (.not (.pin "A1")) (.pin "B1")) (.pin "B2")))] }

/-- Eq 20 (IND4D): `ZN = ~(~A1 & B1 & B2 & B3)` -/
def eq20_IND4D : CellKind :=
  .comb { inputs := ["A1", "B1", "B2", "B3"], outputs := [("ZN",
    .not (.and (.and (.and (.not (.pin "A1")) (.pin "B1")) (.pin "B2")) (.pin "B3")))] }

/-- Eq 21 (INR2D): `ZN = ~(~A1 | B1)` -/
def eq21_INR2D : CellKind :=
  .comb { inputs := ["A1", "B1"], outputs := [("ZN", .not (.or (.not (.pin "A1")) (.pin "B1")))] }

/-- Eq 22 (INR3D): `ZN = ~(~A1 | B1 | B2)` -/
def eq22_INR3D : CellKind :=
  .comb { inputs := ["A1", "B1", "B2"], outputs := [("ZN",
    .not (.or (.or (.not (.pin "A1")) (.pin "B1")) (.pin "B2")))] }

/-- Eq 23 (IOA21D): `ZN = ~(~(A1 & A2) & B)` -/
def eq23_IOA21D : CellKind :=
  .comb { inputs := ["A1", "A2", "B"], outputs := [("ZN",
    .not (.and (.not (.and (.pin "A1") (.pin "A2"))) (.pin "B")))] }

/-- Eq 24 (IOA22D): `ZN = (A1 & A2) | ~(B1 | B2)` -/
def eq24_IOA22D : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"], outputs := [("ZN",
    .or (.and (.pin "A1") (.pin "A2")) (.not (.or (.pin "B1") (.pin "B2"))))] }

/-- Eq 25 (MAOI222D): `ZN = ~((A & B) | (A & C) | (B & C))` -/
def eq25_MAOI222D : CellKind :=
  .comb { inputs := ["A", "B", "C"], outputs := [("ZN",
    .not (.or (.or (.and (.pin "A") (.pin "B")) (.and (.pin "A") (.pin "C"))) (.and (.pin "B") (.pin
      "C"))))] }

/-- Eq 26 (MAOI22D): `ZN = ~(A1 & A2) & (B1 | B2)` -/
def eq26_MAOI22D : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"], outputs := [("ZN",
    .and (.not (.and (.pin "A1") (.pin "A2"))) (.or (.pin "B1") (.pin "B2")))] }

/-- Eq 27 (MOAI22D): `ZN = ~(A1 | A2) | (B1 & B2)` -/
def eq27_MOAI22D : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"], outputs := [("ZN",
    .or (.not (.or (.pin "A1") (.pin "A2"))) (.and (.pin "B1") (.pin "B2")))] }

/-- Eq 28 (MUX2NOPTD): `ZN = ~(S ? I1 : I0)` -/
def eq28_MUX2NOPTD : CellKind :=
  .comb { inputs := ["I0", "I1", "S"], outputs := [("ZN",
    .not (.ite (.pin "S") (.pin "I1") (.pin "I0")))] }

/-- Eq 29 (ND2, ND2D, ND2OPTD, ND2OPTIBD, ND2OPTPAD): `ZN = ~(A1 & A2)` -/
def eq29_ND2 : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("ZN", .not (.and (.pin "A1") (.pin "A2")))] }

/-- Eq 30 (ND3, ND3D, ND3OPTPAD): `ZN = ~(A1 & A2 & A3)` -/
def eq30_ND3 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"], outputs := [("ZN",
    .not (.and (.and (.pin "A1") (.pin "A2")) (.pin "A3")))] }

/-- Eq 31 (ND4D): `ZN = ~(A1 & A2 & A3 & A4)` -/
def eq31_ND4D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"], outputs := [("ZN",
    .not (.and (.and (.and (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "A4")))] }

/-- Eq 32 (NR2, NR2D, NR2OPTD, NR2OPTIBD, NR2OPTPAD): `ZN = ~(A1 | A2)` -/
def eq32_NR2 : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("ZN", .not (.or (.pin "A1") (.pin "A2")))] }

/-- Eq 33 (NR3, NR3D, NR3OPTPAD): `ZN = ~(A1 | A2 | A3)` -/
def eq33_NR3 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"], outputs := [("ZN",
    .not (.or (.or (.pin "A1") (.pin "A2")) (.pin "A3")))] }

/-- Eq 34 (NR4D): `ZN = ~(A1 | A2 | A3 | A4)` -/
def eq34_NR4D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"], outputs := [("ZN",
    .not (.or (.or (.or (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "A4")))] }

/-- Eq 35 (OA211D): `Z = (A1 | A2) & B & C` -/
def eq35_OA211D : CellKind :=
  .comb { inputs := ["A1", "A2", "B", "C"], outputs := [("Z",
    .and (.and (.or (.pin "A1") (.pin "A2")) (.pin "B")) (.pin "C"))] }

/-- Eq 36 (OA21D): `Z = (A1 | A2) & B` -/
def eq36_OA21D : CellKind :=
  .comb { inputs := ["A1", "A2", "B"], outputs := [("Z",
    .and (.or (.pin "A1") (.pin "A2")) (.pin "B"))] }

/-- Eq 37 (OA22D): `Z = (A1 | A2) & (B1 | B2)` -/
def eq37_OA22D : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"], outputs := [("Z",
    .and (.or (.pin "A1") (.pin "A2")) (.or (.pin "B1") (.pin "B2")))] }

/-- Eq 38 (OAI21, OAI21D, OAI21OPTREPBD): `ZN = ~((A1 | A2) & B)` -/
def eq38_OAI21 : CellKind :=
  .comb { inputs := ["A1", "A2", "B"], outputs := [("ZN",
    .not (.and (.or (.pin "A1") (.pin "A2")) (.pin "B")))] }

/-- Eq 39 (OAI211D, OAI211OPTD, OAI211OPTREPBD): `ZN = ~((A1 | A2) & B & C)` -/
def eq39_OAI211D : CellKind :=
  .comb { inputs := ["A1", "A2", "B", "C"], outputs := [("ZN",
    .not (.and (.and (.or (.pin "A1") (.pin "A2")) (.pin "B")) (.pin "C")))] }

/-- Eq 40 (OAI22, OAI22D, OAI22OPTPBD): `ZN = ~((A1 | A2) & (B1 | B2))` -/
def eq40_OAI22 : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"], outputs := [("ZN",
    .not (.and (.or (.pin "A1") (.pin "A2")) (.or (.pin "B1") (.pin "B2"))))] }

/-- Eq 41 (OAI31D): `ZN = ~((A1 | A2 | A3) & B)` -/
def eq41_OAI31D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "B"], outputs := [("ZN",
    .not (.and (.or (.or (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "B")))] }

/-- Eq 42 (OR2D): `Z = A1 | A2` -/
def eq42_OR2D : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("Z", .or (.pin "A1") (.pin "A2"))] }

/-- Eq 43 (OR3D): `Z = A1 | A2 | A3` -/
def eq43_OR3D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"], outputs := [("Z",
    .or (.or (.pin "A1") (.pin "A2")) (.pin "A3"))] }

/-- Eq 44 (OR4D): `Z = A1 | A2 | A3 | A4` -/
def eq44_OR4D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"], outputs := [("Z",
    .or (.or (.or (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "A4"))] }

/-- Eq 45 (TIEH): `Z = 1'b1` -/
def eq45_TIEH : CellKind :=
  .comb { inputs := [], outputs := [("Z", .const true)] }

/-- Eq 46 (TIEL): `ZN = 1'b0` -/
def eq46_TIEL : CellKind :=
  .comb { inputs := [], outputs := [("ZN", .const false)] }

/-- Eq 47 (XNR2D, XNR2OPTND): `ZN = ~(A1 ^ A2)` -/
def eq47_XNR2D : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("ZN", .not (.xor (.pin "A1") (.pin "A2")))] }

/-- Eq 48 (XNR4D): `ZN = ~(A1 ^ A2 ^ A3 ^ A4)` -/
def eq48_XNR4D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"], outputs := [("ZN",
    .not (.xor (.xor (.xor (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "A4")))] }

/-- Eq 49 (XOR2D, XOR2OPTND): `Z = A1 ^ A2` -/
def eq49_XOR2D : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("Z", .xor (.pin "A1") (.pin "A2"))] }

/-- Eq 50 (XOR3D): `Z = A1 ^ A2 ^ A3` -/
def eq50_XOR3D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"], outputs := [("Z",
    .xor (.xor (.pin "A1") (.pin "A2")) (.pin "A3"))] }

/-- Eq 51 (XOR4D): `Z = A1 ^ A2 ^ A3 ^ A4` -/
def eq51_XOR4D : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"], outputs := [("Z",
    .xor (.xor (.xor (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "A4"))] }

/-! ## 2. Complete 87-Cell Lookup Table (`stdCells51Lib : CellLib`) -/

def stdCells51Entries : List (String × CellKind) :=
  [ ("AN2D", eq01_AN2D)
  , ("AN3D", eq02_AN3D)
  , ("AN4D", eq03_AN4D)
  , ("AO211D", eq04_AO211D)
  , ("AO21D", eq05_AO21D)
  , ("AO22D", eq06_AO22D)
  , ("AOI21", eq07_AOI21)
  , ("AOI211D", eq08_AOI211D)
  , ("AOI211OPTREPBD", eq08_AOI211D)
  , ("AOI21D", eq07_AOI21)
  , ("AOI21OPTREPBD", eq07_AOI21)
  , ("AOI22", eq09_AOI22)
  , ("AOI22D", eq09_AOI22)
  , ("AOI31D", eq10_AOI31D)
  , ("BUFF", eq11_BUFF)
  , ("BUFFD", eq11_BUFF)
  , ("CKBD", eq11_BUFF)
  , ("CKMUX2D", eq12_CKMUX2D)
  , ("DCCKBD", eq11_BUFF)
  , ("DCCKND", eq13_DCCKND)
  , ("DEL025D", eq11_BUFF)
  , ("DEL050MD", eq11_BUFF)
  , ("DEL100MD", eq11_BUFF)
  , ("FA1D", eq14_FA1D)
  , ("FA1OPTCD", eq14_FA1D)
  , ("FA1OPTSD", eq14_FA1D)
  , ("HA1D", eq15_HA1D)
  , ("IAO21D", eq16_IAO21D)
  , ("IAO22D", eq17_IAO22D)
  , ("IND2D", eq18_IND2D)
  , ("IND3D", eq19_IND3D)
  , ("IND4D", eq20_IND4D)
  , ("INR2D", eq21_INR2D)
  , ("INR3D", eq22_INR3D)
  , ("INV", eq13_DCCKND)
  , ("INVD", eq13_DCCKND)
  , ("IOA21D", eq23_IOA21D)
  , ("IOA22D", eq24_IOA22D)
  , ("MAOI222D", eq25_MAOI222D)
  , ("MAOI22D", eq26_MAOI22D)
  , ("MOAI22D", eq27_MOAI22D)
  , ("MUX2D", eq12_CKMUX2D)
  , ("MUX2NOPTD", eq28_MUX2NOPTD)
  , ("MUX2OPTD", eq12_CKMUX2D)
  , ("ND2", eq29_ND2)
  , ("ND2D", eq29_ND2)
  , ("ND2OPTD", eq29_ND2)
  , ("ND2OPTIBD", eq29_ND2)
  , ("ND2OPTPAD", eq29_ND2)
  , ("ND3", eq30_ND3)
  , ("ND3D", eq30_ND3)
  , ("ND3OPTPAD", eq30_ND3)
  , ("ND4D", eq31_ND4D)
  , ("NR2", eq32_NR2)
  , ("NR2D", eq32_NR2)
  , ("NR2OPTD", eq32_NR2)
  , ("NR2OPTIBD", eq32_NR2)
  , ("NR2OPTPAD", eq32_NR2)
  , ("NR3", eq33_NR3)
  , ("NR3D", eq33_NR3)
  , ("NR3OPTPAD", eq33_NR3)
  , ("NR4D", eq34_NR4D)
  , ("OA211D", eq35_OA211D)
  , ("OA21D", eq36_OA21D)
  , ("OA22D", eq37_OA22D)
  , ("OAI21", eq38_OAI21)
  , ("OAI211D", eq39_OAI211D)
  , ("OAI211OPTD", eq39_OAI211D)
  , ("OAI211OPTREPBD", eq39_OAI211D)
  , ("OAI21D", eq38_OAI21)
  , ("OAI21OPTREPBD", eq38_OAI21)
  , ("OAI22", eq40_OAI22)
  , ("OAI22D", eq40_OAI22)
  , ("OAI22OPTPBD", eq40_OAI22)
  , ("OAI31D", eq41_OAI31D)
  , ("OR2D", eq42_OR2D)
  , ("OR3D", eq43_OR3D)
  , ("OR4D", eq44_OR4D)
  , ("TIEH", eq45_TIEH)
  , ("TIEL", eq46_TIEL)
  , ("XNR2D", eq47_XNR2D)
  , ("XNR2OPTND", eq47_XNR2D)
  , ("XNR4D", eq48_XNR4D)
  , ("XOR2D", eq49_XOR2D)
  , ("XOR2OPTND", eq49_XOR2D)
  , ("XOR3D", eq50_XOR3D)
  , ("XOR4D", eq51_XOR4D)
  ]

def stdCells51Lib : CellLib := CellLib.ofList stdCells51Entries

/-- Sanity check: all 87 combinational cells registered in `stdCells51Entries`. -/
theorem stdCells51Entries_length : stdCells51Entries.length = 87 := rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCells51
