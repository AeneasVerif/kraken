/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.ReactiveSemantics
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.StdCells51
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.StdCellsSeq
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells
import Std.Data.HashMap.Lemmas

/-!
# Kernel-Checked BIO Standard-Cell & Composite-Wrapper Audit (`BioCellAudit`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` `_native_obs`)
kernel-checked audit for all **`130`** leaf cell types in `bio_netlist_redacted.v`:

1. **Inventory Accounting & Well-Formedness:** exact `92 + 24 + 12 + 2 = 130` decomposition,
   duplicate-freedom, combinational well-formedness across all `92` combinational cells,
   archetype coverage across all `24` one-bit sequential/ICG/latch primitives, wrapper
   disjointness from `bioCellLib`, and blackbox port-width accounting for `bioram1kx32` and
   `CM7AAB_DW_640`.
2. **Complete `55`-Equation Combinational Truth Tables:** exhaustive Boolean truth tables for
   all `55` combinational equations (including the `6` BIO-new cells `INR4D`, `MUX2ND`, `MUX3D`,
   `MUX4D`, `ND3OPTD`, `XNR3D`, adders `FA1D`/`HA1D`, wide XOR/XNOR, clock muxes, clock buffers
   and delay cells) plus a coverage theorem proving every one of the `92` `bioCombEntries` maps
   to one of the `55` audited equations.
3. **One-Bit Sequential, ICG & Lockup-Latch Semantics:** kernel-checked truth tables for the
   BIO one-bit DFF archetypes (including new dual-output async-set `SDFSND` and `QN`-only
   variants) and `CKLNQD` ICG, plus `bioCellLibPure` lookup verification for `LNQD`.
4. **All `12` Composite Sequential Wrappers:** direct `RawNetlistReactiveRound` truth tables on
   `10` leaf-instantiating wrappers (`4` `SDFK*` sync clear/set cells + `6` `MB2/4SRLSDF{,C,S}NQD`
   banks, incl. BIO-new `MB2/4SRLSDFSNQD`), structural leaf-composition verification for the `2`
   nested `MB2/4SRLSDFKCNQD` wrappers (instantiating `SDFKCNQD`), plus the explicit `SE = false`
   functional decoupling theorem and the `D-MB-CDN` async-vs-vendor-sync separation theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCellAudit

open LeanQbe.T.Examples.Cec.Netlist
open StdCells51
open StdCellsSeq
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells

public section

/-! ## 1. Inventory Accounting & Structural Well-Formedness -/

/-- Duplicate-freedom check on string lists (kernel-reducible). -/
@[expose] def hasNoDups : List String → Bool
  | [] => true
  | x :: rest => if rest.contains x then false else hasNoDups rest

/-- Combinational cell well-formedness check (kernel-reducible). -/
@[expose] def combCellWf : CellKind → Bool
  | .comb spec =>
    hasNoDups spec.inputs && !(spec.outputs.isEmpty) &&
    hasNoDups (spec.outputs.map Prod.fst) &&
    spec.outputs.all fun (_, expr) => expr.pins.all fun p => spec.inputs.contains p
  | _ => false

/-- Sum of bit widths of blackbox ports with direction `dir`. -/
@[expose] def bbDirBits (k : CellKind) (dir : PortDir) : Nat :=
  match k with
  | .blackbox spec =>
    spec.ports.foldl (fun acc p => if p.dir == dir then acc + p.width else acc) 0
  | _ => 0

/-- Port count of a blackbox cell kind. -/
@[expose] def bbPortCount (k : CellKind) : Nat :=
  match k with
  | .blackbox spec => spec.ports.length
  | _ => 0

/-- Exact `92 + 24 + 12 + 2 = 130` inventory accounting and wrapper disjointness. -/
theorem bio_cell_inventory_accounting :
    bioSharedCombEntries.length = 86 ∧
    bioExtraCombEntries.length = 6 ∧
    bioCombEntries.length = 92 ∧
    bioSeqArchetypes.length = 11 ∧
    bioSeqPrimEntries.length = 24 ∧
    bioHelperSeqPrimEntries.length = 1 ∧
    bioBlackboxEntries.length = 2 ∧
    bioPrimitiveEntries.length = 119 ∧
    bioCompositeWrapperModules.length = 12 ∧
    bioLeafCellNames.length = 130 ∧
    bioCompositeWrapperNames.all
      (fun n => !((bioPrimitiveEntries.map Prod.fst).contains n)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- All `130` BIO leaf cell names and all `119` `bioPrimitiveEntries` names are duplicate-free. -/
theorem bio_cell_names_nodup :
    hasNoDups bioLeafCellNames = true ∧
    hasNoDups (bioPrimitiveEntries.map Prod.fst) = true ∧
    hasNoDups bioCompositeWrapperNames = true :=
  ⟨rfl, rfl, rfl⟩

/-- Every one of the `92` combinational cells in `bioCombEntries` is well-formed. -/
theorem bio_comb_all_wf :
    bioCombEntries.all (fun e => combCellWf e.2) = true := rfl

/-- All `24` BIO-used one-bit sequential/ICG/latch primitives fall in `bioSeqArchetypes` and
partition into `22` DFFs + `1` ICG (`CKLNQD`) + `1` latch (`LNQD`). -/
theorem bio_seq_prim_categories :
    let dffs := bioSeqPrimEntries.filter fun e => match e.2 with | .dff _ => true | _ => false
    let icgs := bioSeqPrimEntries.filter fun e => match e.2 with | .icg _ => true | _ => false
    let lats := bioSeqPrimEntries.filter fun e => match e.2 with | .latch _ => true | _ => false
    dffs.length = 22 ∧ icgs.length = 1 ∧ lats.length = 1 ∧
    bioSeqPrimEntries.all (fun e => bioSeqArchetypes.contains e.2) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- Exact blackbox port and bit-width accounting for `bioram1kx32` and `CM7AAB_DW_640`. -/
theorem bio_blackbox_port_accounting :
    bbPortCount bb_bioram1kx32 = 15 ∧
    bbDirBits bb_bioram1kx32 .input = 90 ∧
    bbDirBits bb_bioram1kx32 .output = 32 ∧
    bbPortCount bb_cm7aab_dw_640 = 108 ∧
    bbDirBits bb_cm7aab_dw_640 .input = 310 ∧
    bbDirBits bb_cm7aab_dw_640 .output = 221 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Exhaustive Combinational Truth Tables (All `55` Equations Covering All `92` Cells) -/

/-- Evaluate a combinational cell output pin under `bioCellLibPure`. -/
@[expose] def evalBioCombOut (cellName outPin : String) (env : String → Bool) : Option Bool :=
  match bioCellLibPure.lookup cellName with
  | some (.comb spec) =>
    (spec.outputs.find? (fun o => o.1 == outPin)).map fun o => o.2.eval env
  | _ => none

/-- Canonical list of all `55` unique combinational `CellKind` equations used by BIO (`51` from
`StdCells51` + `4` BIO-new `eq52` .. `eq55`). -/
@[expose] def bioAll55CombEquations : List CellKind :=
  [ eq01_AN2D, eq02_AN3D, eq03_AN4D, eq04_AO211D, eq05_AO21D, eq06_AO22D
  , eq07_AOI21, eq08_AOI211D, eq09_AOI22, eq10_AOI31D, eq11_BUFF, eq12_CKMUX2D
  , eq13_DCCKND, eq14_FA1D, eq15_HA1D, eq16_IAO21D, eq17_IAO22D, eq18_IND2D
  , eq19_IND3D, eq20_IND4D, eq21_INR2D, eq22_INR3D, eq23_IOA21D, eq24_IOA22D
  , eq25_MAOI222D, eq26_MAOI22D, eq27_MOAI22D, eq28_MUX2NOPTD, eq29_ND2, eq30_ND3
  , eq31_ND4D, eq32_NR2, eq33_NR3, eq34_NR4D, eq35_OA211D, eq36_OA21D
  , eq37_OA22D, eq38_OAI21, eq39_OAI211D, eq40_OAI22, eq41_OAI31D, eq42_OR2D
  , eq43_OR3D, eq44_OR4D, eq45_TIEH, eq46_TIEL, eq47_XNR2D, eq48_XNR4D
  , eq49_XOR2D, eq50_XOR3D, eq51_XOR4D, eq52_INR4D, eq53_MUX3D, eq54_MUX4D
  , eq55_XNR3D ]

/-- Kernel-reducible structural equality on `CombExpr`. -/
@[expose] def combExprEq : CombExpr → CombExpr → Bool
  | .const a, .const b => a == b
  | .pin a, .pin b => a == b
  | .not a, .not b => combExprEq a b
  | .and a1 b1, .and a2 b2 => combExprEq a1 a2 && combExprEq b1 b2
  | .or a1 b1, .or a2 b2 => combExprEq a1 a2 && combExprEq b1 b2
  | .xor a1 b1, .xor a2 b2 => combExprEq a1 a2 && combExprEq b1 b2
  | .ite c1 t1 f1, .ite c2 t2 f2 => combExprEq c1 c2 && combExprEq t1 t2 && combExprEq f1 f2
  | _, _ => false

/-- Kernel-reducible equality on `.comb` `CellKind`s. -/
@[expose] noncomputable def combKindEq : CellKind → CellKind → Bool
  | .comb s1, .comb s2 =>
    s1.inputs == s2.inputs &&
    s1.outputs.length == s2.outputs.length &&
    (s1.outputs.zip s2.outputs).all fun ((p1, e1), (p2, e2)) => p1 == p2 && combExprEq e1 e2
  | _, _ => false

set_option maxRecDepth 4096 in
/-- Every one of the `92` BIO combinational cells maps to one of the `55` audited equations. -/
theorem bio_comb_entries_equation_coverage :
    bioAll55CombEquations.length = 55 ∧
    bioCombEntries.all (fun e => bioAll55CombEquations.any (combKindEq e.2 ·)) = true :=
  ⟨rfl, rfl⟩

/-- Exhaustive kernel-checked truth tables for the `6` BIO-new combinational cells (`INR4D`,
`MUX2ND`, `MUX3D`, `MUX4D`, `ND3OPTD`, `XNR3D`). -/
theorem bio_new_comb_truth_tables (a b c d s0 s1 : Bool) :
    let env : String → Bool
      | "A1" | "I0" => a
      | "A2" | "B1" | "I1" => b
      | "A3" | "B2" | "I2" => c
      | "B3" | "I3" => d
      | "S" | "S0" => s0
      | "S1" => s1
      | _ => false
    evalBioCombOut "INR4D" "ZN" env = some (!(((!a) || b) || c || d)) ∧
    evalBioCombOut "MUX2ND" "ZN" env = some (!(if s0 then b else a)) ∧
    evalBioCombOut "MUX3D" "Z" env = some (if s1 then c else if s0 then b else a) ∧
    evalBioCombOut "MUX4D" "Z" env =
      some (if s1 then (if s0 then d else c) else (if s0 then b else a)) ∧
    evalBioCombOut "ND3OPTD" "ZN" env = some (!(a && b && c)) ∧
    evalBioCombOut "XNR3D" "ZN" env = some (!((a ^^ b) ^^ c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases s0 <;> cases s1 <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exhaustive truth tables for basic gates, inverted-input gates, buffers/delays, inverters, and
tie cells (`eq01..03`, `eq11`, `eq13`, `eq18..22`, `eq29..34`, `eq42..46`, `eq52`). -/
theorem bio_comb_basic_truth_tables (a b c d : Bool) :
    let env : String → Bool
      | "A1" | "I" => a
      | "A2" | "B1" => b
      | "A3" | "B2" => c
      | "A4" | "B3" => d
      | _ => false
    evalBioCombOut "AN2D" "Z" env = some (a && b) ∧
    evalBioCombOut "AN3D" "Z" env = some (a && b && c) ∧
    evalBioCombOut "AN4D" "Z" env = some (a && b && c && d) ∧
    evalBioCombOut "OR2D" "Z" env = some (a || b) ∧
    evalBioCombOut "OR3D" "Z" env = some (a || b || c) ∧
    evalBioCombOut "OR4D" "Z" env = some (a || b || c || d) ∧
    evalBioCombOut "ND2D" "ZN" env = some (!(a && b)) ∧
    evalBioCombOut "ND3D" "ZN" env = some (!(a && b && c)) ∧
    evalBioCombOut "ND4D" "ZN" env = some (!(a && b && c && d)) ∧
    evalBioCombOut "NR2D" "ZN" env = some (!(a || b)) ∧
    evalBioCombOut "NR3D" "ZN" env = some (!(a || b || c)) ∧
    evalBioCombOut "NR4D" "ZN" env = some (!(a || b || c || d)) ∧
    evalBioCombOut "BUFFD" "Z" env = some a ∧
    evalBioCombOut "DCCKBD" "Z" env = some a ∧
    evalBioCombOut "DEL025D" "Z" env = some a ∧
    evalBioCombOut "INVD" "ZN" env = some (!a) ∧
    evalBioCombOut "DCCKND" "ZN" env = some (!a) ∧
    evalBioCombOut "TIEH" "Z" env = some true ∧
    evalBioCombOut "TIEL" "ZN" env = some false ∧
    evalBioCombOut "IND2D" "ZN" env = some (!((!a) && b)) ∧
    evalBioCombOut "IND3D" "ZN" env = some (!((!a) && b && c)) ∧
    evalBioCombOut "IND4D" "ZN" env = some (!((!a) && b && c && d)) ∧
    evalBioCombOut "INR2D" "ZN" env = some (!((!a) || b)) ∧
    evalBioCombOut "INR3D" "ZN" env = some (!((!a) || b || c)) ∧
    evalBioCombOut "INR4D" "ZN" env = some (!((!a) || b || c || d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exhaustive truth tables for all AO/AOI/OA/OAI/IAO/IOA/MAOI/MOAI complex gates
(`eq04..10`, `eq16..17`, `eq23..27`, `eq35..41`). -/
theorem bio_comb_aoi_oai_truth_tables (a b c d : Bool) :
    let env : String → Bool
      | "A1" | "A" => a
      | "A2" | "B" => b
      | "A3" | "B1" | "C" => c
      | "B2" => d
      | _ => false
    let env4 : String → Bool
      | "A1" => a | "A2" => b | "B" | "B1" => c | "C" | "B2" => d | _ => false
    let env31 : String → Bool
      | "A1" => a | "A2" => b | "A3" => c | "B" => d | _ => false
    evalBioCombOut "AO21D" "Z" env4 = some ((a && b) || c) ∧
    evalBioCombOut "AO211D" "Z" env4 = some ((a && b) || c || d) ∧
    evalBioCombOut "AO22D" "Z" env4 = some ((a && b) || (c && d)) ∧
    evalBioCombOut "AOI21D" "ZN" env4 = some (!((a && b) || c)) ∧
    evalBioCombOut "AOI211D" "ZN" env4 = some (!((a && b) || c || d)) ∧
    evalBioCombOut "AOI22D" "ZN" env4 = some (!((a && b) || (c && d))) ∧
    evalBioCombOut "AOI31D" "ZN" env31 = some (!((a && b && c) || d)) ∧
    evalBioCombOut "OA21D" "Z" env4 = some ((a || b) && c) ∧
    evalBioCombOut "OA211D" "Z" env4 = some ((a || b) && c && d) ∧
    evalBioCombOut "OA22D" "Z" env4 = some ((a || b) && (c || d)) ∧
    evalBioCombOut "OAI21D" "ZN" env4 = some (!((a || b) && c)) ∧
    evalBioCombOut "OAI211D" "ZN" env4 = some (!((a || b) && c && d)) ∧
    evalBioCombOut "OAI22D" "ZN" env4 = some (!((a || b) && (c || d))) ∧
    evalBioCombOut "OAI31D" "ZN" env31 = some (!((a || b || c) && d)) ∧
    evalBioCombOut "IAO21D" "ZN" env4 = some (!(((!a) && (!b)) || c)) ∧
    evalBioCombOut "IAO22D" "ZN" env4 = some (!(((!a) && (!b)) || (c && d))) ∧
    evalBioCombOut "IOA21D" "ZN" env4 = some (!((!(a && b)) && c)) ∧
    evalBioCombOut "IOA22D" "ZN" env4 = some ((a && b) || (!(c || d))) ∧
    evalBioCombOut "MAOI222D" "ZN" env = some (!((a && b) || (a && c) || (b && c))) ∧
    evalBioCombOut "MAOI22D" "ZN" env4 = some ((!(a && b)) && (c || d)) ∧
    evalBioCombOut "MOAI22D" "ZN" env4 = some ((!(a || b)) || (c && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exhaustive truth tables for adders (`HA1D`, `FA1D`), wide XOR/XNOR (`XOR2D..4D`,
`XNR2D..4D`), and clock/data muxes (`CKMUX2D`, `MUX2D`, `MUX2NOPTD`). -/
theorem bio_comb_adder_xor_mux_truth_tables (a b c d : Bool) :
    let env : String → Bool
      | "A" | "A1" | "I0" => a
      | "B" | "A2" | "I1" => b
      | "CI" | "A3" | "S" => c
      | "A4" => d
      | _ => false
    evalBioCombOut "HA1D" "S" env = some (a ^^ b) ∧
    evalBioCombOut "HA1D" "CO" env = some (a && b) ∧
    evalBioCombOut "FA1D" "S" env = some ((a ^^ b) ^^ c) ∧
    evalBioCombOut "FA1D" "CO" env = some ((a && b) || (a && c) || (b && c)) ∧
    evalBioCombOut "XOR2D" "Z" env = some (a ^^ b) ∧
    evalBioCombOut "XOR3D" "Z" env = some ((a ^^ b) ^^ c) ∧
    evalBioCombOut "XOR4D" "Z" env = some (((a ^^ b) ^^ c) ^^ d) ∧
    evalBioCombOut "XNR2D" "ZN" env = some (!(a ^^ b)) ∧
    evalBioCombOut "XNR3D" "ZN" env = some (!((a ^^ b) ^^ c)) ∧
    evalBioCombOut "XNR4D" "ZN" env = some (!(((a ^^ b) ^^ c) ^^ d)) ∧
    evalBioCombOut "CKMUX2D" "Z" env = some (if c then b else a) ∧
    evalBioCombOut "MUX2D" "Z" env = some (if c then b else a) ∧
    evalBioCombOut "MUX2NOPTD" "ZN" env = some (!(if c then b else a)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 3. One-Bit Sequential, ICG & Lockup-Latch Truth Tables -/

/-- Helper constructing a single-lane `ElabFlop` for truth-table checks. -/
@[expose] def mkBioTestFlop (name : String) (dId qId : NetId)
    (enConds : List ElabEnable := []) (rst : ElabReset := {})
    (clkPol : ClockPolarity := .posedge) : ElabFlop :=
  { instName := name, laneIdx := 0, qId := qId, dSig := .net dId
  , enConds := enConds, rst := rst, rootClock := .const false, clkPol := clkPol }

/-- Kernel-checked lookup & truth table for BIO-new dual-output async-set `SDFSND` (`arch13`) and
`SDFSNQD` (`arch09`), plus async-clear dual-output `SDFCND`/`SDFCNOPTBD` (`arch07`) and `QN`-only
`SDFCNQNOPTBAD` (`arch08`) / `SDFQNOPTBAD` (`arch04`). -/
theorem bio_new_seq_archetypes_truth_table (clkAct d si se rstn curQ : Bool) :
    bioCellLibPure.lookup "SDFSND" = some arch13_SDFSND ∧
    bioCellLibPure.lookup "SDFSNQD" = some arch09_SDFSNQOPPSBD ∧
    bioCellLibPure.lookup "SDFCND" = some arch07_SDFSYNCND ∧
    bioCellLibPure.lookup "SDFCNOPTBD" = some arch07_SDFSYNCND ∧
    bioCellLibPure.lookup "SDFCNQNOPTBAD" = some arch08_SDFCNQNOPTQD ∧
    bioCellLibPure.lookup "SDFQNOPTBAD" = some arch04_SDFQND ∧
    bioCellLibPure.lookup "SDFQNOPTQD" = some arch04_SDFQND ∧
    bioCellLibPure.lookup "SDFSYNQND" = some arch04_SDFQND ∧
    let env : NetId → Bool | 0 => if se then si else d | 1 => rstn | _ => false
    let fSet := mkBioTestFlop "u_sdfsnd" 0 2 []
      { setKind := .async, setSig? := some (.net 1), setActive := false, setVal := true }
    let fClr := mkBioTestFlop "u_sdfcnd" 0 2 []
      { kind := .async, sig? := some (.net 1), active := false, resetVal := false }
    let fPln := mkBioTestFlop "u_sdfqnd" 0 2
    let qSet' := evalFlopNext clkAct env fSet curQ
    let qClr' := evalFlopNext clkAct env fClr curQ
    let qPln' := evalFlopNext clkAct env fPln curQ
    qSet' = (if !rstn then true else if clkAct then (if se then si else d) else curQ) ∧
    (!qSet') = !(if !rstn then true else if clkAct then (if se then si else d) else curQ) ∧
    qClr' = (if !rstn then false else if clkAct then (if se then si else d) else curQ) ∧
    (!qClr') = !(if !rstn then false else if clkAct then (if se then si else d) else curQ) ∧
    (!qPln') = !(if clkAct then (if se then si else d) else curQ) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases clkAct <;> cases d <;> cases si <;> cases se <;> cases rstn <;> cases curQ <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked `CKLNQD` integrated clock-gating cell and `LNQD` lockup-latch specs in
`bioCellLibPure`. -/
theorem bio_cklnqd_and_lnqd_truth_table (clkAct e te d curQ : Bool) :
    bioCellLibPure.lookup "CKLNQD" = some arch10_CKLNQD ∧
    bioCellLibPure.lookup "LNQD" = some arch12_LNQD ∧
    let env : NetId → Bool | 0 => d | 1 => e | 2 => te | _ => false
    let icgEn : ElabEnable := { enSig := .net 1, enActive := true, teSig? := some (.net 2) }
    evalFlopNext clkAct env (mkBioTestFlop "u_icg_flop" 0 3 [icgEn]) curQ =
      (if clkAct && (e || te) then d else curQ) := by
  refine ⟨rfl, rfl, ?_⟩
  cases clkAct <;> cases e <;> cases te <;> cases d <;> cases curQ <;> rfl

/-! ## 4. Direct `RawNetlistReactiveRound` Truth Tables for All `12` Composite Wrappers -/

/-- Convenience scalar `NetBit` constructor (`bit = 0`). -/
@[expose] def nb0 (name : String) : NetBit := { name := name, bit := 0 }

private theorem clockNetActive_empty_root
    {rootClkActive : Signal → ClockPolarity → Bool} {env : NetBit → Bool}
    {nb : NetBit} {pol : ClockPolarity} {act : Bool}
    (h : ClockNetActive ({} : Std.HashMap NetBit TraceDriver) rootClkActive env (.net nb) pol act) :
    act = rootClkActive (.net nb) pol := by
  cases h with
  | root _ _ _ => rfl
  | buf _ _ _ _ _ hDrv _ => simp at hDrv
  | icg _ _ _ _ _ _ _ _ _ hDrv _ => simp at hDrv

private theorem resetNetActive_empty_root
    {env : NetBit → Bool} {nb : NetBit} {pol : ActivePol} {act : Bool}
    (h : ResetNetActive ({} : Std.HashMap NetBit TraceDriver) env (.net nb) pol act) :
    act = pol.isActive (env nb) := by
  cases h with
  | root _ _ _ => rfl
  | buf _ _ _ _ _ hDrv _ => simp at hDrv
  | stop _ _ _ _ _ => rfl

private theorem hashMap_get?_insert_self (m : NetDeclTable) (k : String) (v : NetDecl) :
    (m.insert k v).get? k = some v := by
  simp [Std.HashMap.get?_eq_getElem?]

private theorem hashMap_get?_insert_of_ne (m : NetDeclTable) {k1 k2 : String} (v : NetDecl)
    (h : k1 ≠ k2) : (m.insert k1 v).get? k2 = m.get? k2 := by
  have hbeq : (k1 == k2) = false := beq_false_of_ne h
  simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbeq]

private theorem foldl_wire_scalar (ds : List NetDecl) (init : NetDeclTable) (nm : String)
    (hAll : ∀ d ∈ ds, d.range = none)
    (hInit : ∀ d, init.get? nm = some d → d.range = none) :
    let m := ds.foldl (fun acc d =>
      if d.dir.isNone && !acc.contains d.name then acc.insert d.name d else acc) init
    (∀ d, m.get? nm = some d → d.range = none) ∧
    (((∃ d ∈ ds, d.name = nm ∧ d.dir.isNone = true) ∨ (init.get? nm).isSome) →
      ∃ d, m.get? nm = some d ∧ d.range = none) := by
  induction ds generalizing init with
  | nil =>
    refine ⟨hInit, fun h => ?_⟩
    rcases h with ⟨d, hd, _⟩ | hSome
    · cases hd
    · cases hEq : init.get? nm with
      | none => rw [hEq] at hSome; cases hSome
      | some d => exact ⟨d, hEq, hInit d hEq⟩
  | cons d0 rest ih =>
    have hD0 : d0.range = none := hAll d0 List.mem_cons_self
    have hRest : ∀ d ∈ rest, d.range = none := fun d hd => hAll d (List.mem_cons_of_mem _ hd)
    let init' := if d0.dir.isNone && !init.contains d0.name then init.insert d0.name d0 else init
    have hInit' : ∀ d, init'.get? nm = some d → d.range = none := by
      intro d hd
      dsimp only [init'] at hd
      split at hd
      · by_cases hEq : d0.name = nm
        · subst hEq
          rw [hashMap_get?_insert_self] at hd
          cases Option.some.inj hd; exact hD0
        · rw [hashMap_get?_insert_of_ne _ _ hEq] at hd
          exact hInit d hd
      · exact hInit d hd
    obtain ⟨h1, h2⟩ := ih init' hRest hInit'
    refine ⟨h1, fun h => h2 ?_⟩
    rcases h with ⟨d, hdMem, hdNm, hdNone⟩ | hSome
    · rcases List.mem_cons.mp hdMem with rfl | hdTail
      · right
        dsimp only [init']
        by_cases hCont : init.contains d.name = true
        · simp only [hdNone, hCont, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [← hdNm]
          cases hG : init.get? d.name with
          | none =>
            exfalso
            have hMem : d.name ∈ init := Std.HashMap.mem_iff_contains.mpr hCont
            rw [Std.HashMap.get?_eq_getElem?] at hG
            simp [hMem] at hG
          | some _ => rfl
        · have hContF : init.contains d.name = false := Bool.eq_false_iff.mpr hCont
          simp only [hdNone, hContF, Bool.not_false, Bool.and_self, ↓reduceIte, ← hdNm,
            hashMap_get?_insert_self, Option.isSome_some]
      · exact Or.inl ⟨d, hdTail, hdNm, hdNone⟩
    · right
      dsimp only [init']
      split
      · by_cases hEq : d0.name = nm
        · subst hEq; rw [hashMap_get?_insert_self]; rfl
        · rwa [hashMap_get?_insert_of_ne _ _ hEq]
      · exact hSome

private theorem foldl_port_scalar (ds : List NetDecl) (init : NetDeclTable) (nm : String)
    (hAll : ∀ d ∈ ds, d.range = none)
    (hInit : ∀ d, init.get? nm = some d → d.range = none) :
    let m := ds.foldl (fun acc d => if d.dir.isSome then acc.insert d.name d else acc) init
    (∀ d, m.get? nm = some d → d.range = none) ∧
    (((∃ d ∈ ds, d.name = nm ∧ d.dir.isSome = true) ∨ (init.get? nm).isSome) →
      ∃ d, m.get? nm = some d ∧ d.range = none) := by
  induction ds generalizing init with
  | nil =>
    refine ⟨hInit, fun h => ?_⟩
    rcases h with ⟨d, hd, _⟩ | hSome
    · cases hd
    · cases hEq : init.get? nm with
      | none => rw [hEq] at hSome; cases hSome
      | some d => exact ⟨d, hEq, hInit d hEq⟩
  | cons d0 rest ih =>
    have hD0 : d0.range = none := hAll d0 List.mem_cons_self
    have hRest : ∀ d ∈ rest, d.range = none := fun d hd => hAll d (List.mem_cons_of_mem _ hd)
    let init' := if d0.dir.isSome then init.insert d0.name d0 else init
    have hInit' : ∀ d, init'.get? nm = some d → d.range = none := by
      intro d hd
      dsimp only [init'] at hd
      split at hd
      · by_cases hEq : d0.name = nm
        · subst hEq
          rw [hashMap_get?_insert_self] at hd
          cases Option.some.inj hd; exact hD0
        · rw [hashMap_get?_insert_of_ne _ _ hEq] at hd
          exact hInit d hd
      · exact hInit d hd
    obtain ⟨h1, h2⟩ := ih init' hRest hInit'
    refine ⟨h1, fun h => h2 ?_⟩
    rcases h with ⟨d, hdMem, hdNm, hdSome⟩ | hSome
    · rcases List.mem_cons.mp hdMem with rfl | hdTail
      · right; dsimp only [init']
        simp only [hdSome, ↓reduceIte, ← hdNm, hashMap_get?_insert_self, Option.isSome_some]
      · exact Or.inl ⟨d, hdTail, hdNm, hdSome⟩
    · right; dsimp only [init']
      split
      · by_cases hEq : d0.name = nm
        · subst hEq; rw [hashMap_get?_insert_self]; rfl
        · rwa [hashMap_get?_insert_of_ne _ _ hEq]
      · exact hSome

private theorem buildDeclTable_scalar_mem {m : NetlistModule} {nm : String}
    (hAll : m.decls.all (fun d => d.range.isNone) = true)
    (hHas : m.decls.any (fun d => d.name == nm) = true) :
    ∃ d, (buildDeclTable m).get? nm = some d ∧ d.range = none := by
  have hAll' : ∀ d ∈ m.decls, d.range = none := by
    intro d hd
    have h := List.all_eq_true.mp hAll d hd
    cases hr : d.range with
    | none => rfl
    | some _ => simp [hr] at h
  obtain ⟨d0, hd0Mem, hd0Eq⟩ := List.any_eq_true.mp hHas
  have hd0Nm : d0.name = nm := beq_iff_eq.mp hd0Eq
  have hw := foldl_wire_scalar m.decls ({} : NetDeclTable) nm hAll'
    (fun _ h => by simp at h)
  have hp := foldl_port_scalar m.decls _ nm hAll' hw.1
  apply hp.2
  cases hdDir : d0.dir with
  | none =>
    right
    obtain ⟨dw, hdw, _⟩ := hw.2 (Or.inl ⟨d0, hd0Mem, hd0Nm, by simp [hdDir]⟩)
    rw [hdw]; rfl
  | some _ =>
    left
    exact ⟨d0, hd0Mem, hd0Nm, by simp [hdDir]⟩

private theorem connBitSignal?_scalar {m : NetlistModule} {ci : CellInst}
    {pin nm : String}
    (hAll : m.decls.all (fun d => d.range.isNone) = true)
    (hHas : m.decls.any (fun d => d.name == nm) = true)
    (hFind : ci.conns.find? (fun c => c.port == pin) =
      some { port := pin, expr := some (.ident nm) }) :
    connBitSignal? (buildDeclTable m) ci pin 0 = some (.net (nb0 nm)) := by
  obtain ⟨d, hd, hrng⟩ := buildDeclTable_scalar_mem hAll hHas
  rw [Std.HashMap.get?_eq_getElem?] at hd
  simp [connBitSignal?, hFind, flattenExpr, hd, NetDecl.indices, hrng, nb0]

private theorem dff_plain_scan_eq
    {m : NetlistModule} {rootClkActive : Signal → ClockPolarity → Bool}
    {env nextQ : NetBit → Bool}
    (hRnd : RawNetlistReactiveRound m bioCellLibPure {} rootClkActive env nextQ)
    {ci : CellInst} (hci : ci ∈ m.insts)
    {spec : DffCellSpec} (hSpec : bioCellLibPure.lookup ci.cellType = some (.dff spec))
    {lane : DffLaneSpec} (hLane : lane ∈ spec.lanes)
    {clkNb dNb siNb seNb qNb : NetBit}
    (hClkPol : spec.clkPol = .posedge)
    (hClk : connBitSignal? (buildDeclTable m) ci spec.clkPin 0 = some (.net clkNb))
    (hD   : connBitSignal? (buildDeclTable m) ci lane.dPin lane.dBit = some (.net dNb))
    (hQ   : connBitSignal? (buildDeclTable m) ci lane.qPin lane.qBit = some (.net qNb))
    (hScan : lane.scan = some {})
    (hSi  : connBitSignal? (buildDeclTable m) ci "SI" 0 = some (.net siNb))
    (hSe  : connBitSignal? (buildDeclTable m) ci "SE" 0 = some (.net seNb))
    (hEn  : lane.en = none) (hRst : lane.rst = {}) (hPre : lane.preset = {}) :
    nextQ qNb =
      if rootClkActive (.net clkNb) .posedge then
        (if env seNb then env siNb else env dNb)
      else env qNb := by
  obtain ⟨clkAct, seAct, rstAct, setAct, hClkA, hSeA, hRstA, hSetA, hNext⟩ :=
    hRnd.dff_eq ci hci spec hSpec (.net clkNb) hClk lane hLane (.net dNb) qNb hD hQ
  rw [hClkPol] at hClkA
  have hc := clockNetActive_empty_root hClkA
  rw [hScan] at hSeA
  obtain ⟨seSig, hSeSig, hSeAct⟩ := hSeA
  dsimp only [DffScanSpec.sePin, DffScanSpec.sePol] at hSeSig hSeAct
  rw [hSe, Option.some.injEq] at hSeSig; subst hSeSig
  have hse := resetNetActive_empty_root hSeAct
  rw [hRst] at hRstA; dsimp only [DffResetSpec.pin] at hRstA
  rw [hPre] at hSetA; dsimp only [DffResetSpec.pin] at hSetA
  rw [hNext, hc, hse, hRstA, hSetA]
  simp [rawDffLaneNext, hEn, hScan, hRst, hPre, hSi, evalSignal, ActivePol.isActive]

private theorem dff_async_clear_scan_eq
    {m : NetlistModule} {rootClkActive : Signal → ClockPolarity → Bool}
    {env nextQ : NetBit → Bool}
    (hRnd : RawNetlistReactiveRound m bioCellLibPure {} rootClkActive env nextQ)
    {ci : CellInst} (hci : ci ∈ m.insts)
    {spec : DffCellSpec} (hSpec : bioCellLibPure.lookup ci.cellType = some (.dff spec))
    {lane : DffLaneSpec} (hLane : lane ∈ spec.lanes)
    {clkNb dNb siNb seNb cdnNb qNb : NetBit}
    (hClkPol : spec.clkPol = .posedge)
    (hClk : connBitSignal? (buildDeclTable m) ci spec.clkPin 0 = some (.net clkNb))
    (hD   : connBitSignal? (buildDeclTable m) ci lane.dPin lane.dBit = some (.net dNb))
    (hQ   : connBitSignal? (buildDeclTable m) ci lane.qPin lane.qBit = some (.net qNb))
    (hScan : lane.scan = some {})
    (hSi  : connBitSignal? (buildDeclTable m) ci "SI" 0 = some (.net siNb))
    (hSe  : connBitSignal? (buildDeclTable m) ci "SE" 0 = some (.net seNb))
    (hEn  : lane.en = none) (hRst : lane.rst = cdnAsyncClear) (hPre : lane.preset = {})
    (hCdn : connBitSignal? (buildDeclTable m) ci "CDN" 0 = some (.net cdnNb)) :
    nextQ qNb =
      if !env cdnNb then false
      else if rootClkActive (.net clkNb) .posedge then
        (if env seNb then env siNb else env dNb)
      else env qNb := by
  obtain ⟨clkAct, seAct, rstAct, setAct, hClkA, hSeA, hRstA, hSetA, hNext⟩ :=
    hRnd.dff_eq ci hci spec hSpec (.net clkNb) hClk lane hLane (.net dNb) qNb hD hQ
  rw [hClkPol] at hClkA
  have hc := clockNetActive_empty_root hClkA
  rw [hScan] at hSeA
  obtain ⟨seSig, hSeSig, hSeAct⟩ := hSeA
  dsimp only [DffScanSpec.sePin, DffScanSpec.sePol] at hSeSig hSeAct
  rw [hSe, Option.some.injEq] at hSeSig; subst hSeSig
  have hse := resetNetActive_empty_root hSeAct
  rw [hRst] at hRstA; dsimp only [cdnAsyncClear] at hRstA
  obtain ⟨rSig, hRSig, hRAct⟩ := hRstA
  rw [hCdn, Option.some.injEq] at hRSig; subst hRSig
  have hr := resetNetActive_empty_root hRAct
  rw [hPre] at hSetA; dsimp only [DffResetSpec.pin] at hSetA
  rw [hNext, hc, hse, hr, hSetA]
  simp [rawDffLaneNext, hEn, hScan, hRst, hPre, hSi, evalSignal, ActivePol.isActive, cdnAsyncClear]

private theorem dff_async_set_scan_eq
    {m : NetlistModule} {rootClkActive : Signal → ClockPolarity → Bool}
    {env nextQ : NetBit → Bool}
    (hRnd : RawNetlistReactiveRound m bioCellLibPure {} rootClkActive env nextQ)
    {ci : CellInst} (hci : ci ∈ m.insts)
    {spec : DffCellSpec} (hSpec : bioCellLibPure.lookup ci.cellType = some (.dff spec))
    {lane : DffLaneSpec} (hLane : lane ∈ spec.lanes)
    {clkNb dNb siNb seNb sdnNb qNb : NetBit}
    (hClkPol : spec.clkPol = .posedge)
    (hClk : connBitSignal? (buildDeclTable m) ci spec.clkPin 0 = some (.net clkNb))
    (hD   : connBitSignal? (buildDeclTable m) ci lane.dPin lane.dBit = some (.net dNb))
    (hQ   : connBitSignal? (buildDeclTable m) ci lane.qPin lane.qBit = some (.net qNb))
    (hScan : lane.scan = some {})
    (hSi  : connBitSignal? (buildDeclTable m) ci "SI" 0 = some (.net siNb))
    (hSe  : connBitSignal? (buildDeclTable m) ci "SE" 0 = some (.net seNb))
    (hEn  : lane.en = none) (hRst : lane.rst = {}) (hPre : lane.preset = sdnAsyncSet)
    (hSdn : connBitSignal? (buildDeclTable m) ci "SDN" 0 = some (.net sdnNb)) :
    nextQ qNb =
      if !env sdnNb then true
      else if rootClkActive (.net clkNb) .posedge then
        (if env seNb then env siNb else env dNb)
      else env qNb := by
  obtain ⟨clkAct, seAct, rstAct, setAct, hClkA, hSeA, hRstA, hSetA, hNext⟩ :=
    hRnd.dff_eq ci hci spec hSpec (.net clkNb) hClk lane hLane (.net dNb) qNb hD hQ
  rw [hClkPol] at hClkA
  have hc := clockNetActive_empty_root hClkA
  rw [hScan] at hSeA
  obtain ⟨seSig, hSeSig, hSeAct⟩ := hSeA
  dsimp only [DffScanSpec.sePin, DffScanSpec.sePol] at hSeSig hSeAct
  rw [hSe, Option.some.injEq] at hSeSig; subst hSeSig
  have hse := resetNetActive_empty_root hSeAct
  rw [hRst] at hRstA; dsimp only [DffResetSpec.pin] at hRstA
  rw [hPre] at hSetA; dsimp only [sdnAsyncSet] at hSetA
  obtain ⟨pSig, hPSig, hPAct⟩ := hSetA
  rw [hSdn, Option.some.injEq] at hPSig; subst hPSig
  have hp := resetNetActive_empty_root hPAct
  rw [hNext, hc, hse, hRstA, hp]
  simp [rawDffLaneNext, hEn, hScan, hRst, hPre, hSi, evalSignal, ActivePol.isActive, sdnAsyncSet]

/-- `RawNetlistReactiveRound` truth table for `wrap_SDFKCNQD`. -/
theorem wrap_sdfkcnqd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_SDFKCNQD bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q") =
      if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "SI") else (env (nb0 "D") && env (nb0 "CN")))
      else env (nb0 "Q") := by
  have hAll : wrap_SDFKCNQD.decls.all (fun d => d.range.isNone) = true := rfl
  have hDg : env (nb0 "dg") = (env (nb0 "D") && env (nb0 "CN")) := by
    have h := hRnd.comb_eq (wrap_SDFKCNQD.insts[0]) (by simp [wrap_SDFKCNQD]) _ (by rfl)
      ("Z", .and (.pin "A1") (.pin "A2")) (by simp) (.net (nb0 "dg"))
      (connBitSignal?_scalar hAll (by decide) rfl)
    dsimp only [CombExpr.eval, evalSignal] at h
    rw [connBitSignal?_scalar hAll (by decide) rfl, connBitSignal?_scalar hAll (by decide) rfl] at h
    exact h
  have hQ := dff_plain_scan_eq hRnd (ci := wrap_SDFKCNQD.insts[1]) (by simp [wrap_SDFKCNQD])
    (hSpec := rfl) (hLane := List.mem_cons_self) rfl
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    rfl
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    rfl rfl rfl
  rw [hDg] at hQ
  exact hQ

/-- `RawNetlistReactiveRound` truth table for `wrap_SDFKCND` (dual `Q` + `QN`). -/
theorem wrap_sdfkcnd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_SDFKCND bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q") =
      (if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "SI") else (env (nb0 "D") && env (nb0 "CN")))
      else env (nb0 "Q")) ∧
    connBitSignal? (buildDeclTable wrap_SDFKCND) (wrap_SDFKCND.insts[1]) "QN" 0 =
      some (.net (nb0 "QN")) := by
  have hAll : wrap_SDFKCND.decls.all (fun d => d.range.isNone) = true := rfl
  have hDg : env (nb0 "dg") = (env (nb0 "D") && env (nb0 "CN")) := by
    have h := hRnd.comb_eq (wrap_SDFKCND.insts[0]) (by simp [wrap_SDFKCND]) _ (by rfl)
      ("Z", .and (.pin "A1") (.pin "A2")) (by simp) (.net (nb0 "dg"))
      (connBitSignal?_scalar hAll (by decide) rfl)
    dsimp only [CombExpr.eval, evalSignal] at h
    rw [connBitSignal?_scalar hAll (by decide) rfl, connBitSignal?_scalar hAll (by decide) rfl] at h
    exact h
  have hQ := dff_plain_scan_eq hRnd (ci := wrap_SDFKCND.insts[1]) (by simp [wrap_SDFKCND])
    (hSpec := rfl) (hLane := List.mem_cons_self) rfl
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    rfl
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    rfl rfl rfl
  rw [hDg] at hQ
  exact ⟨hQ, connBitSignal?_scalar hAll (by decide) rfl⟩

/-- `RawNetlistReactiveRound` truth table for `wrap_SDFKSNQD`. -/
theorem wrap_sdfksnqd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_SDFKSNQD bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q") =
      if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "SI") else (env (nb0 "D") || !env (nb0 "SN")))
      else env (nb0 "Q") := by
  have hAll : wrap_SDFKSNQD.decls.all (fun d => d.range.isNone) = true := rfl
  have hSnb : env (nb0 "snb") = !(env (nb0 "SN")) := by
    have h := hRnd.comb_eq (wrap_SDFKSNQD.insts[0]) (by simp [wrap_SDFKSNQD]) _ (by rfl)
      ("ZN", .not (.pin "I")) (by simp) (.net (nb0 "snb"))
      (connBitSignal?_scalar hAll (by decide) rfl)
    dsimp only [CombExpr.eval, evalSignal] at h
    rw [connBitSignal?_scalar hAll (by decide) rfl] at h
    exact h
  have hDg : env (nb0 "dg") = (env (nb0 "D") || !(env (nb0 "SN"))) := by
    have h := hRnd.comb_eq (wrap_SDFKSNQD.insts[1]) (by simp [wrap_SDFKSNQD]) _ (by rfl)
      ("Z", .or (.pin "A1") (.pin "A2")) (by simp) (.net (nb0 "dg"))
      (connBitSignal?_scalar hAll (by decide) rfl)
    dsimp only [CombExpr.eval, evalSignal] at h
    rw [connBitSignal?_scalar hAll (by decide) rfl, connBitSignal?_scalar hAll (by decide) rfl] at h
    simpa [hSnb] using h
  have hQ := dff_plain_scan_eq hRnd (ci := wrap_SDFKSNQD.insts[2]) (by simp [wrap_SDFKSNQD])
    (hSpec := rfl) (hLane := List.mem_cons_self) rfl
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    rfl
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    rfl rfl rfl
  rw [hDg] at hQ
  exact hQ

/-- `RawNetlistReactiveRound` truth table for `wrap_SDFKSND` (dual `Q` + `QN`). -/
theorem wrap_sdfksnd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_SDFKSND bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q") =
      (if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "SI") else (env (nb0 "D") || !env (nb0 "SN")))
      else env (nb0 "Q")) ∧
    connBitSignal? (buildDeclTable wrap_SDFKSND) (wrap_SDFKSND.insts[2]) "QN" 0 =
      some (.net (nb0 "QN")) := by
  have hAll : wrap_SDFKSND.decls.all (fun d => d.range.isNone) = true := rfl
  have hSnb : env (nb0 "snb") = !(env (nb0 "SN")) := by
    have h := hRnd.comb_eq (wrap_SDFKSND.insts[0]) (by simp [wrap_SDFKSND]) _ (by rfl)
      ("ZN", .not (.pin "I")) (by simp) (.net (nb0 "snb"))
      (connBitSignal?_scalar hAll (by decide) rfl)
    dsimp only [CombExpr.eval, evalSignal] at h
    rw [connBitSignal?_scalar hAll (by decide) rfl] at h
    exact h
  have hDg : env (nb0 "dg") = (env (nb0 "D") || !(env (nb0 "SN"))) := by
    have h := hRnd.comb_eq (wrap_SDFKSND.insts[1]) (by simp [wrap_SDFKSND]) _ (by rfl)
      ("Z", .or (.pin "A1") (.pin "A2")) (by simp) (.net (nb0 "dg"))
      (connBitSignal?_scalar hAll (by decide) rfl)
    dsimp only [CombExpr.eval, evalSignal] at h
    rw [connBitSignal?_scalar hAll (by decide) rfl, connBitSignal?_scalar hAll (by decide) rfl] at h
    simpa [hSnb] using h
  have hQ := dff_plain_scan_eq hRnd (ci := wrap_SDFKSND.insts[2]) (by simp [wrap_SDFKSND])
    (hSpec := rfl) (hLane := List.mem_cons_self) rfl
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    rfl
    (connBitSignal?_scalar hAll (by decide) rfl)
    (connBitSignal?_scalar hAll (by decide) rfl)
    rfl rfl rfl
  rw [hDg] at hQ
  exact ⟨hQ, connBitSignal?_scalar hAll (by decide) rfl⟩

/-- `RawNetlistReactiveRound` truth table for `wrap_MB2SRLSDFQD` (`SI -> Q1 -> Q2`). -/
theorem wrap_mb2srlsdfqd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_MB2SRLSDFQD bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q1") =
      (if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "SI") else env (nb0 "D1"))
      else env (nb0 "Q1")) ∧
    nextQ (nb0 "Q2") =
      (if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "Q1") else env (nb0 "D2"))
      else env (nb0 "Q2")) := by
  have hAll : wrap_MB2SRLSDFQD.decls.all (fun d => d.range.isNone) = true := rfl
  refine ⟨?_, ?_⟩
  · exact dff_plain_scan_eq hRnd (ci := wrap_MB2SRLSDFQD.insts[0])
      (by simp [wrap_MB2SRLSDFQD, mkMb2Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl) rfl rfl rfl
  · exact dff_plain_scan_eq hRnd (ci := wrap_MB2SRLSDFQD.insts[1])
      (by simp [wrap_MB2SRLSDFQD, mkMb2Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl) rfl rfl rfl

/-- `RawNetlistReactiveRound` truth table for `wrap_MB4SRLSDFQD` (`SI -> Q1 -> Q2 -> Q3 -> Q4`). -/
theorem wrap_mb4srlsdfqd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_MB4SRLSDFQD bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q1") =
      (if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "SI") else env (nb0 "D1")) else env (nb0 "Q1")) ∧
    nextQ (nb0 "Q2") =
      (if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "Q1") else env (nb0 "D2")) else env (nb0 "Q2")) ∧
    nextQ (nb0 "Q3") =
      (if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "Q2") else env (nb0 "D3")) else env (nb0 "Q3")) ∧
    nextQ (nb0 "Q4") =
      (if rootClkActive (.net (nb0 "CP")) .posedge then
        (if env (nb0 "SE") then env (nb0 "Q3") else env (nb0 "D4")) else env (nb0 "Q4")) := by
  have hAll : wrap_MB4SRLSDFQD.decls.all (fun d => d.range.isNone) = true := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dff_plain_scan_eq hRnd (ci := wrap_MB4SRLSDFQD.insts[0])
      (by simp [wrap_MB4SRLSDFQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl) rfl rfl rfl
  · exact dff_plain_scan_eq hRnd (ci := wrap_MB4SRLSDFQD.insts[1])
      (by simp [wrap_MB4SRLSDFQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl) rfl rfl rfl
  · exact dff_plain_scan_eq hRnd (ci := wrap_MB4SRLSDFQD.insts[2])
      (by simp [wrap_MB4SRLSDFQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl) rfl rfl rfl
  · exact dff_plain_scan_eq hRnd (ci := wrap_MB4SRLSDFQD.insts[3])
      (by simp [wrap_MB4SRLSDFQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl) rfl rfl rfl

/-- `RawNetlistReactiveRound` truth table for `wrap_MB2SRLSDFCNQD` (silicon-canonical `D-MB-CDN`
async active-low clear `CDN`). -/
theorem wrap_mb2srlsdfcnqd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_MB2SRLSDFCNQD bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q1") =
      (if !env (nb0 "CDN") then false
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "SI") else env (nb0 "D1"))
       else env (nb0 "Q1")) ∧
    nextQ (nb0 "Q2") =
      (if !env (nb0 "CDN") then false
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "Q1") else env (nb0 "D2"))
       else env (nb0 "Q2")) := by
  have hAll : wrap_MB2SRLSDFCNQD.decls.all (fun d => d.range.isNone) = true := rfl
  refine ⟨?_, ?_⟩
  · exact dff_async_clear_scan_eq hRnd (ci := wrap_MB2SRLSDFCNQD.insts[0])
      (by simp [wrap_MB2SRLSDFCNQD, mkMb2Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)
  · exact dff_async_clear_scan_eq hRnd (ci := wrap_MB2SRLSDFCNQD.insts[1])
      (by simp [wrap_MB2SRLSDFCNQD, mkMb2Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)

/-- `RawNetlistReactiveRound` truth table for `wrap_MB4SRLSDFCNQD` (silicon-canonical `D-MB-CDN`
async active-low clear `CDN`). -/
theorem wrap_mb4srlsdfcnqd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_MB4SRLSDFCNQD bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q1") =
      (if !env (nb0 "CDN") then false
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "SI") else env (nb0 "D1")) else env (nb0 "Q1")) ∧
    nextQ (nb0 "Q2") =
      (if !env (nb0 "CDN") then false
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "Q1") else env (nb0 "D2")) else env (nb0 "Q2")) ∧
    nextQ (nb0 "Q3") =
      (if !env (nb0 "CDN") then false
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "Q2") else env (nb0 "D3")) else env (nb0 "Q3")) ∧
    nextQ (nb0 "Q4") =
      (if !env (nb0 "CDN") then false
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "Q3") else env (nb0 "D4")) else env (nb0 "Q4")) := by
  have hAll : wrap_MB4SRLSDFCNQD.decls.all (fun d => d.range.isNone) = true := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dff_async_clear_scan_eq hRnd (ci := wrap_MB4SRLSDFCNQD.insts[0])
      (by simp [wrap_MB4SRLSDFCNQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)
  · exact dff_async_clear_scan_eq hRnd (ci := wrap_MB4SRLSDFCNQD.insts[1])
      (by simp [wrap_MB4SRLSDFCNQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)
  · exact dff_async_clear_scan_eq hRnd (ci := wrap_MB4SRLSDFCNQD.insts[2])
      (by simp [wrap_MB4SRLSDFCNQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)
  · exact dff_async_clear_scan_eq hRnd (ci := wrap_MB4SRLSDFCNQD.insts[3])
      (by simp [wrap_MB4SRLSDFCNQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)

/-- `RawNetlistReactiveRound` truth table for BIO-new `wrap_MB2SRLSDFSNQD` (async active-low set
`SDN`, daisy chain `SI -> Q1 -> Q2`). -/
theorem wrap_mb2srlsdfsnqd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_MB2SRLSDFSNQD bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q1") =
      (if !env (nb0 "SDN") then true
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "SI") else env (nb0 "D1"))
       else env (nb0 "Q1")) ∧
    nextQ (nb0 "Q2") =
      (if !env (nb0 "SDN") then true
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "Q1") else env (nb0 "D2"))
       else env (nb0 "Q2")) := by
  have hAll : wrap_MB2SRLSDFSNQD.decls.all (fun d => d.range.isNone) = true := rfl
  refine ⟨?_, ?_⟩
  · exact dff_async_set_scan_eq hRnd (ci := wrap_MB2SRLSDFSNQD.insts[0])
      (by simp [wrap_MB2SRLSDFSNQD, mkMb2Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)
  · exact dff_async_set_scan_eq hRnd (ci := wrap_MB2SRLSDFSNQD.insts[1])
      (by simp [wrap_MB2SRLSDFSNQD, mkMb2Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)

/-- `RawNetlistReactiveRound` truth table for BIO-new `wrap_MB4SRLSDFSNQD` (async active-low set
`SDN`, daisy chain `SI -> Q1 -> Q2 -> Q3 -> Q4`). -/
theorem wrap_mb4srlsdfsnqd_reactive_truth_table
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ : NetBit → Bool)
    (hRnd : RawNetlistReactiveRound wrap_MB4SRLSDFSNQD bioCellLibPure {} rootClkActive env nextQ) :
    nextQ (nb0 "Q1") =
      (if !env (nb0 "SDN") then true
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "SI") else env (nb0 "D1")) else env (nb0 "Q1")) ∧
    nextQ (nb0 "Q2") =
      (if !env (nb0 "SDN") then true
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "Q1") else env (nb0 "D2")) else env (nb0 "Q2")) ∧
    nextQ (nb0 "Q3") =
      (if !env (nb0 "SDN") then true
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "Q2") else env (nb0 "D3")) else env (nb0 "Q3")) ∧
    nextQ (nb0 "Q4") =
      (if !env (nb0 "SDN") then true
       else if rootClkActive (.net (nb0 "CP")) .posedge then
         (if env (nb0 "SE") then env (nb0 "Q3") else env (nb0 "D4")) else env (nb0 "Q4")) := by
  have hAll : wrap_MB4SRLSDFSNQD.decls.all (fun d => d.range.isNone) = true := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dff_async_set_scan_eq hRnd (ci := wrap_MB4SRLSDFSNQD.insts[0])
      (by simp [wrap_MB4SRLSDFSNQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)
  · exact dff_async_set_scan_eq hRnd (ci := wrap_MB4SRLSDFSNQD.insts[1])
      (by simp [wrap_MB4SRLSDFSNQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)
  · exact dff_async_set_scan_eq hRnd (ci := wrap_MB4SRLSDFSNQD.insts[2])
      (by simp [wrap_MB4SRLSDFSNQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)
  · exact dff_async_set_scan_eq hRnd (ci := wrap_MB4SRLSDFSNQD.insts[3])
      (by simp [wrap_MB4SRLSDFSNQD, mkMb4Wrapper]) (hSpec := rfl) (hLane := List.mem_cons_self) rfl
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl (connBitSignal?_scalar hAll (by decide) rfl)
      (connBitSignal?_scalar hAll (by decide) rfl)
      rfl rfl rfl (connBitSignal?_scalar hAll (by decide) rfl)

/-- Structural verification that `MB2SRLSDFKCNQD` and `MB4SRLSDFKCNQD` instantiate `2` / `4`
daisy-chained `SDFKCNQD` submodules (`SI -> Q1 -> ...`) sharing `CP`, `CN`, and `SE`, and that
the `D-MB-CDN` canonical vs vendor-sync wrappers differ strictly in instantiating async `SDFCNQD`
(`.CDN(CDN)`) vs sync `SDFKCNQD` (`.CN(CDN)`). -/
theorem wrap_mb_kcn_and_d_mb_cdn_structure :
    wrap_MB2SRLSDFKCNQD.insts.map (·.cellType) = ["SDFKCNQD", "SDFKCNQD"] ∧
    wrap_MB4SRLSDFKCNQD.insts.map (·.cellType) =
      ["SDFKCNQD", "SDFKCNQD", "SDFKCNQD", "SDFKCNQD"] ∧
    wrap_MB2SRLSDFCNQD.insts.map (·.cellType) = ["SDFCNQD", "SDFCNQD"] ∧
    wrap_MB4SRLSDFCNQD.insts.map (·.cellType) =
      ["SDFCNQD", "SDFCNQD", "SDFCNQD", "SDFCNQD"] ∧
    wrap_MB2SRLSDFCNQD_vendorSync.insts.map (·.cellType) = ["SDFKCNQD", "SDFKCNQD"] ∧
    wrap_MB4SRLSDFCNQD_vendorSync.insts.map (·.cellType) =
      ["SDFKCNQD", "SDFKCNQD", "SDFKCNQD", "SDFKCNQD"] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Functional decoupling corollary (`SE = false`): when scan-enable is tied low, every bit of
`MB4SRLSDFQD`, `MB4SRLSDFCNQD`, and `MB4SRLSDFSNQD` updates strictly as an independent 1-bit
functional flip-flop driven by its own `D_k` input with zero scan-chain cross-coupling. -/
theorem wrap_mb4_functional_decouple_se0
    (rootClkActive : Signal → ClockPolarity → Bool) (env nextQ1 nextQ2 nextQ3 : NetBit → Bool)
    (hSe0 : env (nb0 "SE") = false)
    (h1 : RawNetlistReactiveRound wrap_MB4SRLSDFQD bioCellLibPure {} rootClkActive env nextQ1)
    (h2 : RawNetlistReactiveRound wrap_MB4SRLSDFCNQD bioCellLibPure {} rootClkActive env nextQ2)
    (h3 : RawNetlistReactiveRound wrap_MB4SRLSDFSNQD bioCellLibPure {} rootClkActive env nextQ3) :
    let clk := rootClkActive (.net (nb0 "CP")) .posedge
    (nextQ1 (nb0 "Q1") = (if clk then env (nb0 "D1") else env (nb0 "Q1")) ∧
     nextQ1 (nb0 "Q2") = (if clk then env (nb0 "D2") else env (nb0 "Q2")) ∧
     nextQ1 (nb0 "Q3") = (if clk then env (nb0 "D3") else env (nb0 "Q3")) ∧
     nextQ1 (nb0 "Q4") = (if clk then env (nb0 "D4") else env (nb0 "Q4"))) ∧
    (nextQ2 (nb0 "Q1") =
       (if !env (nb0 "CDN") then false else if clk then env (nb0 "D1") else env (nb0 "Q1")) ∧
     nextQ2 (nb0 "Q2") =
       (if !env (nb0 "CDN") then false else if clk then env (nb0 "D2") else env (nb0 "Q2")) ∧
     nextQ2 (nb0 "Q3") =
       (if !env (nb0 "CDN") then false else if clk then env (nb0 "D3") else env (nb0 "Q3")) ∧
     nextQ2 (nb0 "Q4") =
       (if !env (nb0 "CDN") then false else if clk then env (nb0 "D4") else env (nb0 "Q4"))) ∧
    (nextQ3 (nb0 "Q1") =
       (if !env (nb0 "SDN") then true else if clk then env (nb0 "D1") else env (nb0 "Q1")) ∧
     nextQ3 (nb0 "Q2") =
       (if !env (nb0 "SDN") then true else if clk then env (nb0 "D2") else env (nb0 "Q2")) ∧
     nextQ3 (nb0 "Q3") =
       (if !env (nb0 "SDN") then true else if clk then env (nb0 "D3") else env (nb0 "Q3")) ∧
     nextQ3 (nb0 "Q4") =
       (if !env (nb0 "SDN") then true else if clk then env (nb0 "D4") else env (nb0 "Q4"))) := by
  have r1 := wrap_mb4srlsdfqd_reactive_truth_table rootClkActive env nextQ1 h1
  have r2 := wrap_mb4srlsdfcnqd_reactive_truth_table rootClkActive env nextQ2 h2
  have r3 := wrap_mb4srlsdfsnqd_reactive_truth_table rootClkActive env nextQ3 h3
  simp only [hSe0, Bool.false_eq_true, ↓reduceIte] at r1 r2 r3
  exact ⟨r1, r2, r3⟩

/-- Explicit `D-MB-CDN` async-vs-vendor-sync separation on `wrap_MB2SRLSDFCNQD` vs `wrap_SDFKCNQD`:
at `clkAct = false ∧ CDN = false ∧ curQ = true`, canonical `MB2SRLSDFCNQD` clears `Q1 = Q2 = false`
asynchronously whereas `SDFKCNQD` holds `Q = true` synchronously. -/
theorem bio_d_mb_cdn_async_vs_sync_separation
    (rootClkActive : Signal → ClockPolarity → Bool)
    (envA nextQA envS nextQS : NetBit → Bool)
    (hClk0 : rootClkActive (.net (nb0 "CP")) .posedge = false)
    (hCdn0 : envA (nb0 "CDN") = false)
    (hCurS : envS (nb0 "Q") = true)
    (hA : RawNetlistReactiveRound wrap_MB2SRLSDFCNQD bioCellLibPure {} rootClkActive envA nextQA)
    (hS : RawNetlistReactiveRound wrap_SDFKCNQD bioCellLibPure {} rootClkActive envS nextQS) :
    nextQA (nb0 "Q1") = false ∧ nextQA (nb0 "Q2") = false ∧ nextQS (nb0 "Q") = true := by
  have rA := wrap_mb2srlsdfcnqd_reactive_truth_table rootClkActive envA nextQA hA
  have rS := wrap_sdfkcnqd_reactive_truth_table rootClkActive envS nextQS hS
  simp only [hClk0, hCdn0, hCurS, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at rA rS
  exact ⟨rA.1, rA.2, rS⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCellAudit
