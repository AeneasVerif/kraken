/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Auditable IHP `ihp-sg13cmos5l` (TTIHP27a) Standard-Cell & Unified SG13 Library
(`LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l`)

Strictly Tier-0, `<= std3` (`0` `sorry`, `0` `native_decide`, `0` custom axioms) formalization
of the official Ciel/LibreLane-pinned IHP **`ihp-sg13cmos5l`**
(`e73adb4045731ddec21634146d536380057f6a26`) digital standard-cell library
(`sg13cmos5l_stdcell.v`, `84` total foundry cells, exact 1-to-1 Boolean & pin-polarity match with
`sg13g2_stdcell.v`) plus the **`11`** shared foundry `RM_IHPSG13_1P_*` SRAM macros:
- **`sg13cmos5lLib` (`85` entries):** `54` comb + `8` phys + `12` seq/ICG/latch + `11` SRAM;
  `6` tristate + `4` async-reset latch cells explicitly excluded (`54 + 8 + 12 + 6 + 4 = 84`).
- **`ihpSg13AllLib` (`159` entries):** unified zero-collision IHP SG13 library supporting **BOTH**
  `sg13g2_*` (`ihp-sg13g2`) **AND** `sg13cmos5l_*` (`TTIHP27a` `ihp-sg13cmos5l`) plus all `11`
  `RM_IHPSG13_1P_*` SRAM macros so one clean Zero-Gap cert validates either IHP target!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l

open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2

@[expose] public section

/-! ## 1. Pinned Official IHP `ihp-sg13cmos5l` (TTIHP27a) PDK Metadata -/

/-- Pinned Ciel `ihp-sg13cmos5l` PDK commit hash. -/
def ihpSg13cmos5lPdkCommit : String :=
  "e73adb4045731ddec21634146d536380057f6a26"

/-- Pinned SHA-256 of official `sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v` (`103,859` B). -/
def sha256_sg13cmos5lStdcellV : String :=
  "485945f1b167daa68354548f46c95bdbff7d931516fc5b4edd47f2e2cd555735"

/-! ## 2. Exact Prefix Renaming (`sg13g2_` → `sg13cmos5l_`) Across All `84` Foundry Cells -/

/-- Rename a `"sg13g2_<suffix>"` cell name to `"sg13cmos5l_<suffix>"` (kernel-reducible). -/
def toCmos5lName (name : String) : String :=
  match name.toList with
  | 's' :: 'g' :: '1' :: '3' :: 'g' :: '2' :: '_' :: rest =>
    String.ofList ("sg13cmos5l_".toList ++ rest)
  | _ => name

def mapEntriesToCmos5l (es : List (String × CellKind)) : List (String × CellKind) :=
  es.map fun (nm, ck) => (toCmos5lName nm, ck)

/-- All `54` functional combinational standard cells in `sg13cmos5l_stdcell`. -/
def sg13cmos5lCombEntries : List (String × CellKind) :=
  mapEntriesToCmos5l sg13g2CombEntries

/-- All `8` zero-output physical filler/decap/antenna/sighold cells in `sg13cmos5l_stdcell`. -/
def sg13cmos5lPhysEntries : List (String × CellKind) :=
  mapEntriesToCmos5l sg13g2PhysEntries

/-- All `12` sequential / ICG / resetless-latch cells in `sg13cmos5l_stdcell`. -/
def sg13cmos5lSeqEntries : List (String × CellKind) :=
  mapEntriesToCmos5l sg13g2SeqEntries

/-- Opt-in `13`-entry sequential list extending `sg13cmos5lSeqEntries` with `sg13cmos5l_dlhrq_1`
for verified pulsed-ICG latch register files (`LatchPhaseReduction`). -/
def sg13cmos5lLatchSeqEntries : List (String × CellKind) :=
  mapEntriesToCmos5l sg13g2LatchSeqEntries

/-- The `6` tristate cells intentionally excluded from `sg13cmos5lLib`. -/
def sg13cmos5lExcludedTristateNames : List String :=
  sg13g2ExcludedTristateNames.map toCmos5lName

/-- The `4` async-reset latch cells intentionally excluded from `sg13cmos5lLib`. -/
def sg13cmos5lExcludedAsyncLatchNames : List String :=
  sg13g2ExcludedAsyncLatchNames.map toCmos5lName

/-- Remaining `3` async-reset latch cells still excluded in opt-in latch-RF mode (`dlhr_1`,
`dllr_1`, `dllrq_1`). -/
def sg13cmos5lLatchExcludedAsyncLatchNames : List String :=
  sg13g2LatchExcludedAsyncLatchNames.map toCmos5lName

/-! ## 3. Standalone `sg13cmos5lLib` (`85`), Opt-In `sg13cmos5lLatchLib` (`86`),
& Unified `ihpSg13AllLib` (`159` / `161`) -/

/-- Complete `85`-entry `ihp-sg13cmos5l` lookup list (`54` comb + `8` phys + `12` seq + 11 SRAM). -/
def sg13cmos5lEntries : List (String × CellKind) :=
  sg13cmos5lCombEntries ++ sg13cmos5lPhysEntries ++ sg13cmos5lSeqEntries ++ sg13g2SramEntries

/-- Fast `HashMap`-backed `CellLib` for `ihp-sg13cmos5l` (TTIHP27a) whole-netlist elaboration. -/
def sg13cmos5lLib : CellLib := CellLib.ofList sg13cmos5lEntries

/-- Pure `List`-backed `CellLib` for kernel-reducible `sg13cmos5l` audit proofs. -/
def sg13cmos5lLibPure : CellLib :=
  ⟨fun name => (sg13cmos5lEntries.find? (fun e => e.1 == name)).map Prod.snd⟩

/-- Opt-in `86`-entry `ihp-sg13cmos5l` lookup list adding `sg13cmos5l_dlhrq_1` (`27.216 µm²`,
`transparent := false`, `stateHolding := true`) for verified pulsed-ICG latch register files. -/
def sg13cmos5lLatchEntries : List (String × CellKind) :=
  sg13cmos5lCombEntries ++ sg13cmos5lPhysEntries ++ sg13cmos5lLatchSeqEntries ++ sg13g2SramEntries

/-- Fast `HashMap`-backed opt-in `ihp-sg13cmos5l` latch-RF `CellLib`. -/
def sg13cmos5lLatchLib : CellLib := CellLib.ofList sg13cmos5lLatchEntries

/-- Pure `List`-backed opt-in `ihp-sg13cmos5l` latch-RF `CellLib` for kernel proofs. -/
def sg13cmos5lLatchLibPure : CellLib :=
  ⟨fun name => (sg13cmos5lLatchEntries.find? (fun e => e.1 == name)).map Prod.snd⟩

/-- Unified `159`-entry IHP SG13 lookup list supporting BOTH `sg13g2_*` (`74` stdcells) AND
`sg13cmos5l_*` (`74` stdcells) plus all `11` shared `RM_IHPSG13_1P_*` foundry SRAM macros. -/
def ihpSg13AllEntries : List (String × CellKind) :=
  sg13g2CombEntries ++ sg13g2PhysEntries ++ sg13g2SeqEntries ++
  sg13cmos5lCombEntries ++ sg13cmos5lPhysEntries ++ sg13cmos5lSeqEntries ++
  sg13g2SramEntries

/-- Fast `HashMap`-backed unified IHP SG13 (`sg13g2` + `sg13cmos5l` + SRAM) `CellLib`. -/
def ihpSg13AllLib : CellLib := CellLib.ofList ihpSg13AllEntries

/-- Pure `List`-backed unified IHP SG13 `CellLib` for kernel-reducible audit proofs. -/
def ihpSg13AllLibPure : CellLib :=
  ⟨fun name => (ihpSg13AllEntries.find? (fun e => e.1 == name)).map Prod.snd⟩

/-- Unified `161`-entry IHP SG13 opt-in latch-RF lookup list (`sg13g2_dlhrq_1` +
`sg13cmos5l_dlhrq_1`). -/
def ihpSg13AllLatchEntries : List (String × CellKind) :=
  sg13g2CombEntries ++ sg13g2PhysEntries ++ sg13g2LatchSeqEntries ++
  sg13cmos5lCombEntries ++ sg13cmos5lPhysEntries ++ sg13cmos5lLatchSeqEntries ++
  sg13g2SramEntries

/-- Fast `HashMap`-backed unified IHP SG13 opt-in latch-RF `CellLib`. -/
def ihpSg13AllLatchLib : CellLib := CellLib.ofList ihpSg13AllLatchEntries

/-- Pure `List`-backed unified IHP SG13 opt-in latch-RF `CellLib` for kernel proofs. -/
def ihpSg13AllLatchLibPure : CellLib :=
  ⟨fun name => (ihpSg13AllLatchEntries.find? (fun e => e.1 == name)).map Prod.snd⟩

/-! ## 4. Kernel-Checked Inventory, Exclusion, WF, & Truth-Table Audit (`<= std3`) -/

theorem sg13cmos5l_inventory_accounting :
    sg13cmos5lCombEntries.length = 54 ∧
    sg13cmos5lPhysEntries.length = 8 ∧
    sg13cmos5lSeqEntries.length = 12 ∧
    sg13cmos5lExcludedTristateNames.length = 6 ∧
    sg13cmos5lExcludedAsyncLatchNames.length = 4 ∧
    sg13cmos5lCombEntries.length + sg13cmos5lPhysEntries.length +
      sg13cmos5lSeqEntries.length + sg13cmos5lExcludedTristateNames.length +
      sg13cmos5lExcludedAsyncLatchNames.length = 84 ∧
    sg13cmos5lEntries.length = 85 ∧
    ihpSg13AllEntries.length = 159 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sg13cmos5l_names_nodup :
    hasNoDups (sg13cmos5lEntries.map Prod.fst) = true := by decide

set_option maxRecDepth 2048 in
theorem ihpSg13All_names_nodup :
    hasNoDups (ihpSg13AllEntries.map Prod.fst) = true := by decide

theorem sg13cmos5l_tristate_excluded :
    sg13cmos5lExcludedTristateNames.all
      (fun n => !((sg13cmos5lEntries.map Prod.fst).contains n)) = true ∧
    sg13cmos5lExcludedAsyncLatchNames.all
      (fun n => !((sg13cmos5lEntries.map Prod.fst).contains n)) = true ∧
    sg13cmos5lExcludedTristateNames.all
      (fun n => !((ihpSg13AllEntries.map Prod.fst).contains n)) = true ∧
    sg13cmos5lExcludedAsyncLatchNames.all
      (fun n => !((ihpSg13AllEntries.map Prod.fst).contains n)) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sg13cmos5l_comb_all_wf :
    sg13cmos5lCombEntries.all (fun e => combCellWf e.2) = true := rfl

theorem sg13cmos5l_phys_all_wf :
    sg13cmos5lPhysEntries.all (fun e => physCellWf e.2) = true := rfl

def evalCmos5lCombOut (cellName outPin : String) (env : String → Bool) : Option Bool :=
  match sg13cmos5lLibPure.lookup cellName with
  | some (.comb spec) => (spec.outputs.find? (fun o => o.1 == outPin)).map fun o => o.2.eval env
  | _ => none

theorem sg13cmos5l_key_gates_truth_table (a b c d : Bool) :
    let env : String → Bool
      | "A" | "A1" | "A0" | "A_N" => a
      | "B" | "A2" | "B_N" => b
      | "C" | "B1" | "S" | "S0" => c
      | "D" | "B2" | "S1" => d
      | _ => false
    evalCmos5lCombOut "sg13cmos5l_and2_1" "X" env = some (a && b) ∧
    evalCmos5lCombOut "sg13cmos5l_or2_1" "X" env = some (a || b) ∧
    evalCmos5lCombOut "sg13cmos5l_inv_1" "Y" env = some (!a) ∧
    evalCmos5lCombOut "sg13cmos5l_buf_1" "X" env = some a ∧
    evalCmos5lCombOut "sg13cmos5l_dlygate4sd3_1" "X" env = some a ∧
    evalCmos5lCombOut "sg13cmos5l_nand2_1" "Y" env = some (!(a && b)) ∧
    evalCmos5lCombOut "sg13cmos5l_nand2b_1" "Y" env = some (!((!a) && b)) ∧
    evalCmos5lCombOut "sg13cmos5l_nor2_1" "Y" env = some (!(a || b)) ∧
    evalCmos5lCombOut "sg13cmos5l_nor2b_1" "Y" env = some (!(a || (!b))) ∧
    evalCmos5lCombOut "sg13cmos5l_xor2_1" "X" env = some (a ^^ b) ∧
    evalCmos5lCombOut "sg13cmos5l_xnor2_1" "Y" env = some (!(a ^^ b)) ∧
    evalCmos5lCombOut "sg13cmos5l_a21o_1" "X" env = some ((a && b) || c) ∧
    evalCmos5lCombOut "sg13cmos5l_a21oi_1" "Y" env = some (!((a && b) || c)) ∧
    evalCmos5lCombOut "sg13cmos5l_o21ai_1" "Y" env = some (!((a || b) && c)) ∧
    evalCmos5lCombOut "sg13cmos5l_tiehi" "L_HI" env = some true ∧
    evalCmos5lCombOut "sg13cmos5l_tielo" "L_LO" env = some false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exhaustive truth-table verification of ALL `51` non-mux combinational cells in `sg13cmos5l`
(every drive strength `_{1,2,4,8,16}`, all `3` delay buffers, `a221oi`, `a22oi`, `and{2,3,4}`,
`nand{2,2b,3,3b,4}`, `nor{2,2b,3,4}`, `or{2,3,4}`, `o21ai`, `xor2`, `xnor2`, `tiehi`, `tielo`).
Combined with `sg13cmos5l_mux_truth_table` (`mux2_1`, `mux2_2`, `mux4_1`), covers **`54/54`**! -/
theorem sg13cmos5l_all51_logic_truth_table (a b c d e : Bool) :
    let env : String → Bool
      | "A" | "A1" | "A_N" => a
      | "B" | "A2" | "B_N" => b
      | "C" | "B1" => c
      | "D" | "B2" => d
      | "C1" => e
      | _ => false
    let chk (cells : List String) (pin : String) (v : Bool) : Bool :=
      cells.all fun nm => evalCmos5lCombOut nm pin env == some v
    chk ["sg13cmos5l_a21o_1", "sg13cmos5l_a21o_2"] "X" ((a && b) || c) = true ∧
    chk ["sg13cmos5l_a21oi_1", "sg13cmos5l_a21oi_2"] "Y" (!((a && b) || c)) = true ∧
    chk ["sg13cmos5l_a221oi_1"] "Y" (!(((a && b) || (c && d)) || e)) = true ∧
    chk ["sg13cmos5l_a22oi_1"] "Y" (!((a && b) || (c && d))) = true ∧
    chk ["sg13cmos5l_and2_1", "sg13cmos5l_and2_2"] "X" (a && b) = true ∧
    chk ["sg13cmos5l_and3_1", "sg13cmos5l_and3_2"] "X" (a && b && c) = true ∧
    chk ["sg13cmos5l_and4_1", "sg13cmos5l_and4_2"] "X" (a && b && c && d) = true ∧
    chk ["sg13cmos5l_buf_1", "sg13cmos5l_buf_2", "sg13cmos5l_buf_4", "sg13cmos5l_buf_8",
         "sg13cmos5l_buf_16", "sg13cmos5l_dlygate4sd1_1", "sg13cmos5l_dlygate4sd2_1",
         "sg13cmos5l_dlygate4sd3_1"] "X" a = true ∧
    chk ["sg13cmos5l_inv_1", "sg13cmos5l_inv_2", "sg13cmos5l_inv_4", "sg13cmos5l_inv_8",
         "sg13cmos5l_inv_16"] "Y" (!a) = true ∧
    chk ["sg13cmos5l_nand2_1", "sg13cmos5l_nand2_2"] "Y" (!(a && b)) = true ∧
    chk ["sg13cmos5l_nand2b_1", "sg13cmos5l_nand2b_2"] "Y" (!((!a) && b)) = true ∧
    chk ["sg13cmos5l_nand3_1"] "Y" (!(a && b && c)) = true ∧
    chk ["sg13cmos5l_nand3b_1"] "Y" (!((!a) && b && c)) = true ∧
    chk ["sg13cmos5l_nand4_1"] "Y" (!(a && b && c && d)) = true ∧
    chk ["sg13cmos5l_nor2_1", "sg13cmos5l_nor2_2"] "Y" (!(a || b)) = true ∧
    chk ["sg13cmos5l_nor2b_1", "sg13cmos5l_nor2b_2"] "Y" (!(a || (!b))) = true ∧
    chk ["sg13cmos5l_nor3_1", "sg13cmos5l_nor3_2"] "Y" (!(a || b || c)) = true ∧
    chk ["sg13cmos5l_nor4_1", "sg13cmos5l_nor4_2"] "Y" (!(a || b || c || d)) = true ∧
    chk ["sg13cmos5l_o21ai_1"] "Y" (!((a || b) && c)) = true ∧
    chk ["sg13cmos5l_or2_1", "sg13cmos5l_or2_2"] "X" (a || b) = true ∧
    chk ["sg13cmos5l_or3_1", "sg13cmos5l_or3_2"] "X" (a || b || c) = true ∧
    chk ["sg13cmos5l_or4_1", "sg13cmos5l_or4_2"] "X" (a || b || c || d) = true ∧
    chk ["sg13cmos5l_tiehi"] "L_HI" true = true ∧
    chk ["sg13cmos5l_tielo"] "L_LO" false = true ∧
    chk ["sg13cmos5l_xnor2_1"] "Y" (!(a ^^ b)) = true ∧
    chk ["sg13cmos5l_xor2_1"] "X" (a ^^ b) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem sg13cmos5l_mux_truth_table (a0 a1 a2 a3 s0 s1 : Bool) :
    let env : String → Bool
      | "A0" => a0 | "A1" => a1 | "A2" => a2 | "A3" => a3
      | "S0" => s0 | "S1" => s1 | "S" => s0 | _ => false
    evalCmos5lCombOut "sg13cmos5l_mux2_1" "X" env = some (if s0 then a1 else a0) ∧
    evalCmos5lCombOut "sg13cmos5l_mux2_2" "X" env = some (if s0 then a1 else a0) ∧
    evalCmos5lCombOut "sg13cmos5l_mux4_1" "X" env =
      some (if s1 then (if s0 then a3 else a2) else (if s0 then a1 else a0)) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases s0 <;> cases s1 <;> decide

/-- Exhaustive `12/12` sequential, ICG (`lgcp_1`, `slgcp_1` `GATE | SCE`), scan-DFF
(`sdfrbp_{1,2}`, `sdfrbpq_{1,2}`), and resetless-latch (`dlhq_1`, forbidden by
`PostPnrStructuralAudit`) lookup & truth-table audit (`<= std3`). -/
theorem sg13cmos5l_seq_icg_latch_truth_table (clkActive d scd sce gate rstB curQ : Bool) :
    sg13cmos5lLibPure.lookup "sg13cmos5l_dfrbp_1" = some arch_dfrbp ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_dfrbp_2" = some arch_dfrbp ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_dfrbpq_1" = some arch_dfrbpq ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_dfrbpq_2" = some arch_dfrbpq ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_sdfrbp_1" = some arch_sdfrbp ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_sdfrbp_2" = some arch_sdfrbp ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_sdfrbpq_1" = some arch_sdfrbpq ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_sdfrbpq_2" = some arch_sdfrbpq ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_sdfbbp_1" = some arch_sdfbbp ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_lgcp_1" = some arch_lgcp ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_slgcp_1" = some arch_slgcp ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_dlhq_1" = some arch_dlhq ∧
    let env : NetId → Bool
      | 0 => d | 1 => rstB | 2 => gate | 3 => sce | 4 => scd | _ => false
    let enSlgcp : ElabEnable :=
      { enSig := .net 2, enActive := true, teSig? := some (.net 3) }
    enSlgcp.eval env = (gate || sce) ∧
    let fScan : ElabFlop :=
      { instName := "u_sff", laneIdx := 0, qId := 5
      , dSig := .net (if sce then 4 else 0), enConds := [enSlgcp]
      , rst := { kind := .async, sig? := some (.net 1), active := false, resetVal := false }
      , rootClock := .const false, clkPol := .posedge }
    evalFlopNext clkActive env fScan curQ =
      (if !rstB then false
       else if clkActive && (gate || sce) then (if sce then scd else d) else curQ) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · cases gate <;> cases sce <;> rfl
  · cases clkActive <;> cases d <;> cases scd <;> cases sce <;> cases gate <;>
      cases rstB <;> cases curQ <;> rfl

theorem sg13cmos5l_dfrbpq_async_clear_truth_table (clkActive d rstB curQ : Bool) :
    sg13cmos5lLibPure.lookup "sg13cmos5l_dfrbpq_1" = some arch_dfrbpq ∧
    ihpSg13AllLibPure.lookup "sg13cmos5l_dfrbpq_1" = some arch_dfrbpq ∧
    ihpSg13AllLibPure.lookup "sg13g2_dfrbpq_1" = some arch_dfrbpq ∧
    ihpSg13AllLibPure.lookup "sg13cmos5l_lgcp_1" = some arch_lgcp ∧
    ihpSg13AllLibPure.lookup "sg13g2_lgcp_1" = some arch_lgcp ∧
    ihpSg13AllLibPure.lookup "RM_IHPSG13_1P_256x32_c2_bm_bist" = some (mkIhpSram1pBmBist 8 32) ∧
    let env : NetId → Bool | 0 => d | 1 => rstB | _ => false
    let f : ElabFlop :=
      { instName := "u_ff", laneIdx := 0, qId := 2, dSig := .net 0, enConds := []
      , rst := { kind := .async, sig? := some (.net 1), active := false, resetVal := false }
      , rootClock := .const false, clkPol := .posedge }
    evalFlopNext clkActive env f curQ =
      (if !rstB then false else if clkActive then d else curQ) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases clkActive <;> cases d <;> cases rstB <;> cases curQ <;> rfl

/-- Opt-in latch-RF inventory accounting (`54` comb + `8` phys + `13` seq + `6` tristate +
`3` remaining excluded async latches = `84` foundry cells; `86` entries incl. `11` SRAM). -/
theorem sg13cmos5l_latch_inventory_accounting :
    sg13cmos5lLatchSeqEntries.length = 13 ∧
    sg13cmos5lLatchExcludedAsyncLatchNames.length = 3 ∧
    sg13cmos5lCombEntries.length + sg13cmos5lPhysEntries.length +
      sg13cmos5lLatchSeqEntries.length + sg13cmos5lExcludedTristateNames.length +
      sg13cmos5lLatchExcludedAsyncLatchNames.length = 84 ∧
    sg13cmos5lLatchEntries.length = 86 ∧
    ihpSg13AllLatchEntries.length = 161 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sg13cmos5l_latch_names_nodup :
    hasNoDups (sg13cmos5lLatchEntries.map Prod.fst) = true := by decide

theorem sg13cmos5l_latch_exclusions_ok :
    sg13cmos5lExcludedTristateNames.all
      (fun n => !((sg13cmos5lLatchEntries.map Prod.fst).contains n)) = true ∧
    sg13cmos5lLatchExcludedAsyncLatchNames.all
      (fun n => !((sg13cmos5lLatchEntries.map Prod.fst).contains n)) = true :=
  ⟨rfl, rfl⟩

/-- Exhaustive truth-table audit of `sg13cmos5l_dlhrq_1` matching foundry Liberty
`latch (IQ, IQN) { clear : "!RESET_B"; data_in : "D"; enable : "GATE"; }` (`<= std3`). -/
theorem sg13cmos5l_dlhrq_truth_table (rstB gate d curQ : Bool) :
    sg13cmos5lLatchLibPure.lookup "sg13cmos5l_dlhrq_1" = some arch_dlhrq ∧
    ihpSg13AllLatchLibPure.lookup "sg13cmos5l_dlhrq_1" = some arch_dlhrq ∧
    sg13cmos5lLibPure.lookup "sg13cmos5l_dlhrq_1" = none ∧
    match arch_dlhrq with
    | .latch spec =>
      spec.transparent = false ∧ spec.stateHolding = true ∧
      spec.evalPhase (spec.rst.pol.isActive rstB) (spec.enPol.isActive gate) d curQ =
        (if !rstB then false else if gate then d else curQ)
    | _ => False := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases rstB <;> cases gate <;> cases d <;> cases curQ <;> rfl

/-- Exhaustive two-phase truth-table audit of `sg13cmos5l_lgcp_1` matching foundry Liberty
`statetable ("CLK GATE", "int_GATE")` (`L L -> L`, `L H -> H`, `H - -> N`) and
`GCLK = CLK * int_GATE` (`<= std3`). -/
theorem sg13cmos5l_lgcp_two_phase_truth_table (clkHigh gate intGate : Bool) :
    sg13cmos5lLatchLibPure.lookup "sg13cmos5l_lgcp_1" = some arch_lgcp ∧
    IcgCellSpec.evalPhase clkHigh gate intGate =
      (if clkHigh then (intGate, intGate) else (gate, false)) := by
  refine ⟨rfl, ?_⟩
  cases clkHigh <;> cases gate <;> cases intGate <;> rfl

#assert_std3 sg13cmos5l_inventory_accounting
#assert_std3 sg13cmos5l_names_nodup
#assert_std3 ihpSg13All_names_nodup
#assert_std3 sg13cmos5l_tristate_excluded
#assert_std3 sg13cmos5l_comb_all_wf
#assert_std3 sg13cmos5l_phys_all_wf
#assert_std3 sg13cmos5l_key_gates_truth_table
#assert_std3 sg13cmos5l_all51_logic_truth_table
#assert_std3 sg13cmos5l_mux_truth_table
#assert_std3 sg13cmos5l_seq_icg_latch_truth_table
#assert_std3 sg13cmos5l_dfrbpq_async_clear_truth_table
#assert_std3 sg13cmos5l_latch_inventory_accounting
#assert_std3 sg13cmos5l_latch_names_nodup
#assert_std3 sg13cmos5l_latch_exclusions_ok
#assert_std3 sg13cmos5l_dlhrq_truth_table
#assert_std3 sg13cmos5l_lgcp_two_phase_truth_table

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l
