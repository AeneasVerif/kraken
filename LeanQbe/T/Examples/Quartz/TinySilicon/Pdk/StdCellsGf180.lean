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
# Auditable GlobalFoundries GF180MCU (180nm 7T 5V/3.3V) Open-PDK Standard-Cell & SRAM Library
(`LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180`)

Strictly Tier-0, `<= std3` (`0` `sorry`, `0` `native_decide`, `0` custom axioms) formalization
of the official LibreLane-pinned GlobalFoundries `gf180mcuD`
(`54435919abffb937387ec956209f9cf5fd2dfbee`) 7-track digital standard-cell library
(`gf180mcu_fd_sc_mcu7t5v0`, `229` total Liberty cells) plus GF180 SRAM blackbox macros:
- **145** functional combinational / buffer / tie / delay cells across **37** unique equations.
- **16** zero-output physical filler / decap / endcap / tie-fill / antenna cells emitted by
  OpenROAD P&R.
- **54** sequential / ICG / latch primitives (`36` DFF/SDFF, `6` ICG, `12` latch) across **18**
  archetypes.
- **14** tristate cells (`bufz_*`, `invz_*`) explicitly excluded for soundness
  (`145 + 16 + 54 + 14 = 229`).
- **5** GF180 SRAM blackbox macros (`sram{64,128,256,512}x8m8wm1` + community 3.3V
  `gf180mcu_ocd_ip_sram__sram1024x8m8wm1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180

open LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. Pinned Official GF180MCU PDK Metadata -/

/-- Pinned LibreLane 3.0.17 / Ciel `gf180mcu` PDK commit hash. -/
def gf180PdkCommit : String :=
  "54435919abffb937387ec956209f9cf5fd2dfbee"

/-- Pinned SHA-256 of official `gf180mcu_fd_sc_mcu7t5v0/verilog/gf180mcu_fd_sc_mcu7t5v0.v`. -/
def sha256_gf180Mcu7tV : String :=
  "9a21c5f98200acfe77d8ba52067164e0802284dc1c1e117f0e64fb6ac42eb64b"

def pfx7t : String := "gf180mcu_fd_sc_mcu7t5v0__"

def expand3 (stem : String) (ck : CellKind) : List (String × CellKind) :=
  [(pfx7t ++ stem ++ "_1", ck), (pfx7t ++ stem ++ "_2", ck), (pfx7t ++ stem ++ "_4", ck)]

/-! ## 2. The 37 Unique Combinational / Tie / Delay Equations (`145` Cells) -/

def eq_addf : CellKind :=
  .comb { inputs := ["A", "B", "CI"]
        , outputs :=
            [ ("CO", .or (.or (.and (.pin "A") (.pin "B"))
                (.and (.pin "A") (.pin "CI"))) (.and (.pin "B") (.pin "CI")))
            , ("S", .xor (.xor (.pin "A") (.pin "B")) (.pin "CI")) ] }

def eq_addh : CellKind :=
  .comb { inputs := ["A", "B"]
        , outputs := [("CO", .and (.pin "A") (.pin "B")), ("S", .xor (.pin "A") (.pin "B"))] }

def eq_and2 : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("Z", .and (.pin "A1") (.pin "A2"))] }

def eq_and3 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"]
        , outputs := [("Z", .and (.and (.pin "A1") (.pin "A2")) (.pin "A3"))] }

def eq_and4 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"]
        , outputs := [("Z", .and (.and (.and (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "A4"))] }

def eq_aoi21 : CellKind :=
  .comb { inputs := ["A1", "A2", "B"]
        , outputs := [("ZN", .not (.or (.and (.pin "A1") (.pin "A2")) (.pin "B")))] }

def eq_aoi211 : CellKind :=
  .comb { inputs := ["A1", "A2", "B", "C"]
        , outputs := [("ZN", .not (.or (.or (.and (.pin "A1") (.pin "A2"))
            (.pin "B")) (.pin "C")))] }

def eq_aoi22 : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"]
        , outputs := [("ZN", .not (.or (.and (.pin "A1") (.pin "A2"))
            (.and (.pin "B1") (.pin "B2"))))] }

def eq_aoi221 : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2", "C"]
        , outputs := [("ZN", .not (.or (.or (.and (.pin "A1") (.pin "A2"))
            (.and (.pin "B1") (.pin "B2"))) (.pin "C")))] }

def eq_aoi222 : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2", "C1", "C2"]
        , outputs := [("ZN", .not (.or (.or (.and (.pin "A1") (.pin "A2"))
            (.and (.pin "B1") (.pin "B2"))) (.and (.pin "C1") (.pin "C2"))))] }

def eq_buf : CellKind :=
  .comb { inputs := ["I"], outputs := [("Z", .pin "I")] }

def eq_inv : CellKind :=
  .comb { inputs := ["I"], outputs := [("ZN", .not (.pin "I"))] }

def eq_mux2 : CellKind :=
  .comb { inputs := ["I0", "I1", "S"]
        , outputs := [("Z", .ite (.pin "S") (.pin "I1") (.pin "I0"))] }

def eq_mux4 : CellKind :=
  .comb { inputs := ["I0", "I1", "I2", "I3", "S0", "S1"]
        , outputs := [("Z", .ite (.pin "S1")
            (.ite (.pin "S0") (.pin "I3") (.pin "I2"))
            (.ite (.pin "S0") (.pin "I1") (.pin "I0")))] }

def eq_nand2 : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("ZN", .not (.and (.pin "A1") (.pin "A2")))] }

def eq_nand3 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"]
        , outputs := [("ZN", .not (.and (.and (.pin "A1") (.pin "A2")) (.pin "A3")))] }

def eq_nand4 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"]
        , outputs := [("ZN", .not (.and (.and (.and (.pin "A1") (.pin "A2"))
            (.pin "A3")) (.pin "A4")))] }

def eq_nor2 : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("ZN", .not (.or (.pin "A1") (.pin "A2")))] }

def eq_nor3 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"]
        , outputs := [("ZN", .not (.or (.or (.pin "A1") (.pin "A2")) (.pin "A3")))] }

def eq_nor4 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"]
        , outputs := [("ZN", .not (.or (.or (.or (.pin "A1") (.pin "A2"))
            (.pin "A3")) (.pin "A4")))] }

def eq_oai21 : CellKind :=
  .comb { inputs := ["A1", "A2", "B"]
        , outputs := [("ZN", .not (.and (.or (.pin "A1") (.pin "A2")) (.pin "B")))] }

def eq_oai211 : CellKind :=
  .comb { inputs := ["A1", "A2", "B", "C"]
        , outputs := [("ZN", .not (.and (.and (.or (.pin "A1") (.pin "A2"))
            (.pin "B")) (.pin "C")))] }

def eq_oai22 : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2"]
        , outputs := [("ZN", .not (.and (.or (.pin "A1") (.pin "A2"))
            (.or (.pin "B1") (.pin "B2"))))] }

def eq_oai221 : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2", "C"]
        , outputs := [("ZN", .not (.and (.and (.or (.pin "A1") (.pin "A2"))
            (.or (.pin "B1") (.pin "B2"))) (.pin "C")))] }

def eq_oai222 : CellKind :=
  .comb { inputs := ["A1", "A2", "B1", "B2", "C1", "C2"]
        , outputs := [("ZN", .not (.and (.and (.or (.pin "A1") (.pin "A2"))
            (.or (.pin "B1") (.pin "B2"))) (.or (.pin "C1") (.pin "C2"))))] }

def eq_oai31 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "B"]
        , outputs := [("ZN", .not (.and (.or (.or (.pin "A1") (.pin "A2"))
            (.pin "A3")) (.pin "B")))] }

def eq_oai32 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "B1", "B2"]
        , outputs := [("ZN", .not (.and (.or (.or (.pin "A1") (.pin "A2"))
            (.pin "A3")) (.or (.pin "B1") (.pin "B2"))))] }

def eq_oai33 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "B1", "B2", "B3"]
        , outputs := [("ZN", .not (.and (.or (.or (.pin "A1") (.pin "A2")) (.pin "A3"))
            (.or (.or (.pin "B1") (.pin "B2")) (.pin "B3"))))] }

def eq_or2 : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("Z", .or (.pin "A1") (.pin "A2"))] }

def eq_or3 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"]
        , outputs := [("Z", .or (.or (.pin "A1") (.pin "A2")) (.pin "A3"))] }

def eq_or4 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3", "A4"]
        , outputs := [("Z", .or (.or (.or (.pin "A1") (.pin "A2")) (.pin "A3")) (.pin "A4"))] }

def eq_tieh : CellKind :=
  .comb { inputs := [], outputs := [("Z", .const true)] }

def eq_tiel : CellKind :=
  .comb { inputs := [], outputs := [("ZN", .const false)] }

def eq_xnor2 : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("ZN", .not (.xor (.pin "A1") (.pin "A2")))] }

def eq_xnor3 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"]
        , outputs := [("ZN", .not (.xor (.xor (.pin "A1") (.pin "A2")) (.pin "A3")))] }

def eq_xor2 : CellKind :=
  .comb { inputs := ["A1", "A2"], outputs := [("Z", .xor (.pin "A1") (.pin "A2"))] }

def eq_xor3 : CellKind :=
  .comb { inputs := ["A1", "A2", "A3"]
        , outputs := [("Z", .xor (.xor (.pin "A1") (.pin "A2")) (.pin "A3"))] }

def bufStems : List String :=
  [ "buf_1", "buf_2", "buf_3", "buf_4", "buf_8", "buf_12", "buf_16", "buf_20"
  , "clkbuf_1", "clkbuf_2", "clkbuf_3", "clkbuf_4"
  , "clkbuf_8", "clkbuf_12", "clkbuf_16", "clkbuf_20"
  , "dlya_1", "dlya_2", "dlya_4", "dlyb_1", "dlyb_2", "dlyb_4"
  , "dlyc_1", "dlyc_2", "dlyc_4", "dlyd_1", "dlyd_2", "dlyd_4" ]

def invStems : List String :=
  [ "inv_1", "inv_2", "inv_3", "inv_4", "inv_8", "inv_12", "inv_16", "inv_20"
  , "clkinv_1", "clkinv_2", "clkinv_3", "clkinv_4"
  , "clkinv_8", "clkinv_12", "clkinv_16", "clkinv_20" ]

/-- All `145` functional combinational standard cells in `gf180mcu_fd_sc_mcu7t5v0`. -/
def gf180CombEntries : List (String × CellKind) :=
  expand3 "addf" eq_addf ++ expand3 "addh" eq_addh ++
  expand3 "and2" eq_and2 ++ expand3 "and3" eq_and3 ++ expand3 "and4" eq_and4 ++
  expand3 "aoi21" eq_aoi21 ++ expand3 "aoi211" eq_aoi211 ++
  expand3 "aoi22" eq_aoi22 ++ expand3 "aoi221" eq_aoi221 ++ expand3 "aoi222" eq_aoi222 ++
  (bufStems.map fun s => (pfx7t ++ s, eq_buf)) ++
  (invStems.map fun s => (pfx7t ++ s, eq_inv)) ++
  expand3 "mux2" eq_mux2 ++ expand3 "mux4" eq_mux4 ++
  expand3 "nand2" eq_nand2 ++ expand3 "nand3" eq_nand3 ++ expand3 "nand4" eq_nand4 ++
  expand3 "nor2" eq_nor2 ++ expand3 "nor3" eq_nor3 ++ expand3 "nor4" eq_nor4 ++
  expand3 "oai21" eq_oai21 ++ expand3 "oai211" eq_oai211 ++
  expand3 "oai22" eq_oai22 ++ expand3 "oai221" eq_oai221 ++ expand3 "oai222" eq_oai222 ++
  expand3 "oai31" eq_oai31 ++ expand3 "oai32" eq_oai32 ++ expand3 "oai33" eq_oai33 ++
  expand3 "or2" eq_or2 ++ expand3 "or3" eq_or3 ++ expand3 "or4" eq_or4 ++
  [(pfx7t ++ "tieh", eq_tieh), (pfx7t ++ "tiel", eq_tiel)] ++
  expand3 "xnor2" eq_xnor2 ++ expand3 "xnor3" eq_xnor3 ++
  expand3 "xor2" eq_xor2 ++ expand3 "xor3" eq_xor3

/-! ## 3. Zero-Output Physical Cells (`16` Cells) -/

def physNoPin : CellKind := .comb { inputs := [], outputs := [] }
def physAntenna : CellKind := .comb { inputs := ["I"], outputs := [] }

def physNoPinStems : List String :=
  [ "endcap", "fill_1", "fill_2", "fill_4", "fill_8", "fill_16", "fill_32", "fill_64"
  , "fillcap_4", "fillcap_8", "fillcap_16", "fillcap_32", "fillcap_64", "filltie", "hold" ]

def gf180PhysEntries : List (String × CellKind) :=
  (pfx7t ++ "antenna", physAntenna) :: (physNoPinStems.map fun s => (pfx7t ++ s, physNoPin))

/-! ## 4. Sequential / ICG / Latch Primitives (`54` Cells) -/

def rnAsyncClear : DffResetSpec :=
  { kind := .async, pin := some "RN", pol := .low, resetVal := false }

def setnAsyncSet : DffResetSpec :=
  { kind := .async, pin := some "SETN", pol := .low, resetVal := true }

def gfScanSpec : DffScanSpec :=
  { sePin := "SE", sePol := .high, siPin := "SI" }

def mkGfDff (clkPin : String) (clkPol : ClockPolarity)
    (rst preset : DffResetSpec) (scan : Option DffScanSpec) : CellKind :=
  .dff { clkPin := clkPin, clkPol := clkPol
       , lanes := [{ dPin := "D", qPin := "Q", qnPin := none
                   , rst := rst, preset := preset, scan := scan }] }

def arch_icgtp : CellKind :=
  .icg { clkPin := "CLK", enPin := "E", enPol := .high
       , tePin := some "TE", gclkPin := "Q", edgePol := .posedge }

def arch_icgtn : CellKind :=
  .icg { clkPin := "CLKN", enPin := "E", enPol := .high
       , tePin := some "TE", gclkPin := "Q", edgePol := .negedge }

def arch_latq : CellKind :=
  .latch { dPin := "D", enPin := "E", enPol := .high
         , qPin := "Q", qnPin := none, transparent := true }

def gf180SeqEntries : List (String × CellKind) :=
  expand3 "dffq" (mkGfDff "CLK" .posedge {} {} none) ++
  expand3 "dffrnq" (mkGfDff "CLK" .posedge rnAsyncClear {} none) ++
  expand3 "dffsnq" (mkGfDff "CLK" .posedge {} setnAsyncSet none) ++
  expand3 "dffrsnq" (mkGfDff "CLK" .posedge rnAsyncClear setnAsyncSet none) ++
  expand3 "dffnq" (mkGfDff "CLKN" .negedge {} {} none) ++
  expand3 "dffnrnq" (mkGfDff "CLKN" .negedge rnAsyncClear {} none) ++
  expand3 "dffnsnq" (mkGfDff "CLKN" .negedge {} setnAsyncSet none) ++
  expand3 "dffnrsnq" (mkGfDff "CLKN" .negedge rnAsyncClear setnAsyncSet none) ++
  expand3 "sdffq" (mkGfDff "CLK" .posedge {} {} (some gfScanSpec)) ++
  expand3 "sdffrnq" (mkGfDff "CLK" .posedge rnAsyncClear {} (some gfScanSpec)) ++
  expand3 "sdffsnq" (mkGfDff "CLK" .posedge {} setnAsyncSet (some gfScanSpec)) ++
  expand3 "sdffrsnq" (mkGfDff "CLK" .posedge rnAsyncClear setnAsyncSet (some gfScanSpec)) ++
  expand3 "icgtp" arch_icgtp ++
  expand3 "icgtn" arch_icgtn ++
  expand3 "latq" arch_latq ++
  expand3 "latrnq" arch_latq ++
  expand3 "latsnq" arch_latq ++
  expand3 "latrsnq" arch_latq

def gf180ExcludedTristateNames : List String :=
  ([ "bufz_1", "bufz_2", "bufz_3", "bufz_4", "bufz_8", "bufz_12", "bufz_16"
   , "invz_1", "invz_2", "invz_3", "invz_4", "invz_8", "invz_12", "invz_16" ]).map (pfx7t ++ ·)

/-! ## 5. GF180MCU Hard SRAM Macro Blackboxes (`5` Macros) -/

def mkGfSram8 (addrW : Nat) : CellKind :=
  .blackbox
    { ports :=
        [ { name := "CLK", dir := .input, width := 1 }
        , { name := "CEN", dir := .input, width := 1 }
        , { name := "GWEN", dir := .input, width := 1 }
        , { name := "WEN", dir := .input, width := 8 }
        , { name := "A", dir := .input, width := addrW }
        , { name := "D", dir := .input, width := 8 }
        , { name := "Q", dir := .output, width := 8 }
        ] }

def gf180SramEntries : List (String × CellKind) :=
  [ ("gf180mcu_fd_ip_sram__sram64x8m8wm1", mkGfSram8 6)
  , ("gf180mcu_fd_ip_sram__sram128x8m8wm1", mkGfSram8 7)
  , ("gf180mcu_fd_ip_sram__sram256x8m8wm1", mkGfSram8 8)
  , ("gf180mcu_fd_ip_sram__sram512x8m8wm1", mkGfSram8 9)
  , ("gf180mcu_ocd_ip_sram__sram1024x8m8wm1", mkGfSram8 10)
  ]

/-! ## 6. Complete `gf180Lib` & Kernel-Checked TCB Audit (`<= std3`) -/

def gf180Entries : List (String × CellKind) :=
  gf180CombEntries ++ gf180PhysEntries ++ gf180SeqEntries ++ gf180SramEntries

def gf180Lib : CellLib := CellLib.ofList gf180Entries

def gf180LibPure : CellLib :=
  ⟨fun name => (gf180Entries.find? (fun e => e.1 == name)).map Prod.snd⟩

def hasNoDups : List String → Bool
  | [] => true
  | x :: rest => if rest.contains x then false else hasNoDups rest

def combCellWf : CellKind → Bool
  | .comb spec =>
    hasNoDups spec.inputs && !(spec.outputs.isEmpty) &&
    hasNoDups (spec.outputs.map Prod.fst) &&
    spec.outputs.all fun (_, expr) => expr.pins.all fun p => spec.inputs.contains p
  | _ => false

/-- All `37` unique combinational cell archetypes in `gf180mcu_fd_sc_mcu7t5v0`. -/
def gf180CombArchetypes : List CellKind :=
  [ eq_addf, eq_addh, eq_and2, eq_and3, eq_and4
  , eq_aoi21, eq_aoi211, eq_aoi22, eq_aoi221, eq_aoi222
  , eq_buf, eq_inv, eq_mux2, eq_mux4
  , eq_nand2, eq_nand3, eq_nand4, eq_nor2, eq_nor3, eq_nor4
  , eq_oai21, eq_oai211, eq_oai22, eq_oai221, eq_oai222, eq_oai31, eq_oai32, eq_oai33
  , eq_or2, eq_or3, eq_or4, eq_tieh, eq_tiel, eq_xnor2, eq_xnor3, eq_xor2, eq_xor3 ]

theorem gf180_inventory_accounting :
    gf180CombArchetypes.length = 37 ∧
    gf180CombEntries.length = 145 ∧
    gf180PhysEntries.length = 16 ∧
    gf180SeqEntries.length = 54 ∧
    gf180ExcludedTristateNames.length = 14 ∧
    gf180CombEntries.length + gf180PhysEntries.length +
      gf180SeqEntries.length + gf180ExcludedTristateNames.length = 229 ∧
    gf180SramEntries.length = 5 ∧
    gf180Entries.length = 220 := by
  have hc : gf180CombEntries.length = 145 := by
    simp [gf180CombEntries, expand3, bufStems, invStems]
  have hp : gf180PhysEntries.length = 16 := by
    simp [gf180PhysEntries, physNoPinStems]
  have hs : gf180SeqEntries.length = 54 := by
    simp [gf180SeqEntries, expand3]
  have he : gf180ExcludedTristateNames.length = 14 := rfl
  have hsr : gf180SramEntries.length = 5 := rfl
  have hall : gf180Entries.length = 220 := by
    simp [gf180Entries, hc, hp, hs, hsr]
  exact ⟨rfl, hc, hp, hs, he, by omega, hsr, hall⟩

theorem gf180_comb_archetypes_all_wf :
    gf180CombArchetypes.all combCellWf = true := rfl

theorem gf180_tristate_excluded :
    gf180ExcludedTristateNames.all (fun n => !((gf180Entries.map Prod.fst).contains n)) =
      true := by
  decide

def evalCombOut (cellName outPin : String) (env : String → Bool) : Option Bool :=
  match gf180LibPure.lookup cellName with
  | some (.comb spec) => (spec.outputs.find? (fun o => o.1 == outPin)).map fun o => o.2.eval env
  | _ => none

theorem gf180_key_gates_truth_table (a b c : Bool) :
    let env : String → Bool
      | "A1" | "A" | "I" | "I0" => a
      | "A2" | "B" | "I1" => b
      | "CI" | "S" => c
      | _ => false
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__and2_1" "Z" env = some (a && b) ∧
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__or2_1" "Z" env = some (a || b) ∧
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__inv_1" "ZN" env = some (!a) ∧
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__buf_1" "Z" env = some a ∧
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__mux2_1" "Z" env = some (if c then b else a) ∧
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__addf_1" "S" env = some ((a ^^ b) ^^ c) ∧
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__addf_1" "CO" env =
      some (((a && b) || (a && c)) || (b && c)) ∧
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__tieh" "Z" env = some true ∧
    evalCombOut "gf180mcu_fd_sc_mcu7t5v0__tiel" "ZN" env = some false := by
  cases a <;> cases b <;> cases c <;> decide

theorem gf180_dffrnq_async_clear_truth_table (clkActive d rn curQ : Bool) :
    let env : NetId → Bool | 0 => d | 1 => rn | _ => false
    let f : ElabFlop :=
      { instName := "u_ff", laneIdx := 0, qId := 2, dSig := .net 0, enConds := []
      , rst := { kind := .async, sig? := some (.net 1), active := false, resetVal := false }
      , rootClock := .const false, clkPol := .posedge }
    evalFlopNext clkActive env f curQ =
      (if !rn then false else if clkActive then d else curQ) := by
  cases clkActive <;> cases d <;> cases rn <;> cases curQ <;> rfl

#assert_std3 gf180_inventory_accounting
#assert_std3 gf180_comb_archetypes_all_wf
#assert_std3 gf180_tristate_excluded
#assert_std3 gf180_key_gates_truth_table
#assert_std3 gf180_dffrnq_async_clear_truth_table

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180
