/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Seq.Compose
import LeanQbe.T.Examples.Cec.Seq.FieldCompose
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Netlist.Parser
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
import LeanQbe.T.Examples.Cec.Netlist.AigLower
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Examples.Cec.Netlist.Hier
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
meta import LeanQbe.T.Examples.Cec.Netlist.AigLower
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.Hier

/-!
# End-to-End Multi-Module Structural Verilog Hierarchical CEC Tests (`CecNetlistHierTest`)

Exercises:
1. Multi-module structural Verilog parsing (`Hier.parseDesign`) and automatic `PortLayout`
   extraction (`modulePortLayout`) on a 3-slot hierarchical design:
   - Two identical child instances (`lane_node u_lane0`, `lane_node u_lane1`) with different
     constant-tied configuration pins (`cfg_id = 1'b0` vs `cfg_id = 1'b1`) and shared
     constant-tied `test_en = 1'b0` input assumption;
   - A third child instance (`hs_router u_router`) with bidirectional `valid`/`ready`
     handshake buses (`32`-bit data + `valid` + `ready`).
2. Full Verilog lowering (`lowerHierDesign`) checked via `#guard` (verifying `constPins`,
   AIG-computed `fieldDep`, `checkFieldAcyclic`, and bit-exact correspondence).
3. Kernel-certified `lowerElabHier` with `checkFieldAcyclic ... = true` proved by `rfl`,
   `lowerHier_fieldAcyclic_sound`, `lowerHier_reuse_traceEquiv` (exercising
   `compose_reuse_identical_of_fieldAcyclic` + automatic constant-pin assumption discharge),
   `lowerHier_traceEquiv` (exercising `compose_equiv_of_fieldAcyclic`), non-vacuous
   multi-cycle execution witness, and `#assert_std3` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecNetlistHierTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.Hier

section

/-! ## 1. Multi-Module Structural Verilog Fixtures (32-Bit Valid/Ready + Constant-Tied Pins) -/

private def mkLaneVerilog (isImpl : Bool) : String :=
  let body :=
    if !isImpl then
      "  INV u_inv_qv (.A(q_v), .Y(nq_v));\n" ++
      "  OR2 u_in_rdy (.A(nq_v), .B(out_ready), .Y(in_ready));\n" ++
      "  AND2 u_en (.A(in_valid), .B(in_ready), .Y(en_w));\n" ++
      "  MUX2 u_v_mux (.A(q_v), .B(1'b1), .S(test_en), .Y(out_valid));\n" ++
      "  DFF u_ff_v (.CLK(clk), .D(in_valid), .Q(q_v), .QN());\n" ++
      "  XOR2 u_tag (.A(q_d[0]), .B(cfg_id), .Y(out_data[0]));\n"
    else
      "  INV u_inv_or (.A(out_ready), .Y(n_or));\n" ++
      "  NAND2 u_in_rdy (.A(q_v), .B(n_or), .Y(in_ready));\n" ++
      "  AND2 u_en (.A(in_valid), .B(in_ready), .Y(en_w));\n" ++
      "  BUF u_v_buf (.A(q_v), .Y(out_valid));\n" ++
      "  DFF u_ff_v (.CLK(clk), .D(in_valid), .Q(q_v), .QN());\n" ++
      "  AOI21 u_aoi (.A1(q_d[0]), .A2(cfg_id), .B(1'b0), .Y(aoi_w));\n" ++
      "  OAI21 u_oai (.A1(q_d[0]), .A2(cfg_id), .B(aoi_w), .Y(oai_w));\n" ++
      "  INV u_tag (.A(oai_w), .Y(out_data[0]));\n"
  let dataBits := (List.range 32).foldl (fun acc i => acc ++
    s!"  DFF_EN u_d{i} (.CLK(clk), .EN(en_w), .D(in_data[{i}]), .Q(q_d[{i}]), .QN());\n") ""
  let outAssigns := (List.range 31).foldl (fun a k => let idx := k + 1
    if !isImpl then a ++ s!"  BUF u_ob{idx} (.A(q_d[{idx}]), .Y(out_data[{idx}]));\n"
    else a ++ s!"  INV u_ob_a{idx} (.A(q_d[{idx}]), .Y(inv_d[{idx}]));\n" ++
        s!"  INV u_ob_b{idx} (.A(inv_d[{idx}]), .Y(out_data[{idx}]));\n") ""
  let wires :=
    if !isImpl then "  wire q_v, nq_v, en_w;\n  wire [31:0] q_d;\n"
    else "  wire q_v, n_or, en_w, aoi_w, oai_w;\n  wire [31:0] q_d;\n  wire [31:0] inv_d;\n"
  "module lane_node (\n  input clk, input test_en, input cfg_id,\n" ++
  "  input in_valid, input [31:0] in_data, input out_ready,\n" ++
  "  output in_ready, output out_valid, output [31:0] out_data\n);\n" ++
  wires ++ body ++ dataBits ++ outAssigns ++ "endmodule\n"

private def mkRouterVerilog (isImpl : Bool) : String :=
  let ctrl :=
    if !isImpl then
      "  INV u_nf (.A(full), .Y(n_full));\n" ++
      "  OR2 u_urdy (.A(n_full), .B(dn_ready), .Y(up_ready));\n" ++
      "  OR2 u_dvld (.A(full), .B(up_valid), .Y(dn_valid));\n" ++
      "  AND2 u_a0 (.A(up_valid), .B(up_ready), .Y(acc_w));\n" ++
      "  INV u_ndr (.A(dn_ready), .Y(n_dn_rdy));\n" ++
      "  AND2 u_enq (.A(acc_w), .B(n_dn_rdy), .Y(enq_w));\n" ++
      "  AND2 u_hold (.A(full), .B(n_dn_rdy), .Y(hold_w));\n" ++
      "  OR2 u_nf_nxt (.A(hold_w), .B(enq_w), .Y(next_full));\n" ++
      "  DFF u_ff_full (.CLK(clk), .D(next_full), .Q(full), .QN());\n"
    else
      "  INV u_ndr (.A(dn_ready), .Y(n_dn_rdy));\n" ++
      "  NAND2 u_urdy (.A(full), .B(n_dn_rdy), .Y(up_ready));\n" ++
      "  INV u_nf (.A(full), .Y(n_full));\n  INV u_nuv (.A(up_valid), .Y(n_up_vld));\n" ++
      "  NAND2 u_dvld (.A(n_full), .B(n_up_vld), .Y(dn_valid));\n" ++
      "  AND2 u_a0 (.A(up_valid), .B(up_ready), .Y(acc_w));\n" ++
      "  AND2 u_enq (.A(acc_w), .B(n_dn_rdy), .Y(enq_w));\n" ++
      "  AND2 u_hold (.A(full), .B(n_dn_rdy), .Y(hold_w));\n" ++
      "  OR2 u_nf_nxt (.A(hold_w), .B(enq_w), .Y(next_full));\n" ++
      "  DFF u_ff_full (.CLK(clk), .D(next_full), .Q(full), .QN());\n"
  let dataPath := (List.range 32).foldl (fun acc i => acc ++
    s!"  DFF_EN u_buf{i} " ++
      s!"(.CLK(clk), .EN(enq_w), .D(up_data[{i}]), .Q(buf_d[{i}]), .QN());\n" ++
    if !isImpl then
      s!"  MUX2 u_mx{i} (.A(up_data[{i}]), .B(buf_d[{i}]), .S(full), .Y(dn_data[{i}]));\n"
    else
      s!"  MUX2 u_mx{i} (.A(buf_d[{i}]), .B(up_data[{i}]), .S(n_full), .Y(dn_data[{i}]));\n") ""
  let wires :=
    if !isImpl then
      "  wire full, n_full, n_dn_rdy, acc_w, enq_w, hold_w, next_full;\n  wire [31:0] buf_d;\n"
    else
      "  wire full, n_full, n_up_vld, n_dn_rdy, acc_w, enq_w, hold_w, next_full;\n" ++
      "  wire [31:0] buf_d;\n"
  "module hs_router (\n  input clk, input up_valid, input [31:0] up_data, input dn_ready,\n" ++
  "  output up_ready, output dn_valid, output [31:0] dn_data\n);\n" ++
  wires ++ ctrl ++ dataPath ++ "endmodule\n"

private def topHierVerilog : String :=
  "module top_hier (\n  input clk, input in_valid, input [31:0] in_data, input out_ready,\n" ++
  "  output in_ready, output out_valid, output [31:0] out_data\n);\n" ++
  "  wire v0, r0, v1, r1;\n  wire [31:0] d0, d1;\n" ++
  "  lane_node u_lane0 (.clk(clk), .test_en(1'b0), .cfg_id(1'b0), .in_valid(in_valid),\n" ++
  "    .in_data(in_data), .out_ready(r0), .in_ready(in_ready), .out_valid(v0), .out_data(d0));\n" ++
  "  lane_node u_lane1 (.clk(clk), .test_en(1'b0), .cfg_id(1'b1), .in_valid(v0),\n" ++
  "    .in_data(d0), .out_ready(r1), .in_ready(r0), .out_valid(v1), .out_data(d1));\n" ++
  "  hs_router u_router (.clk(clk), .up_valid(v1), .up_data(d1), .dn_ready(out_ready),\n" ++
  "    .up_ready(r1), .dn_valid(out_valid), .dn_data(out_data));\nendmodule\n"

private def goldDesignSrc :=
  mkLaneVerilog false ++ "\n" ++ mkRouterVerilog false ++ "\n" ++ topHierVerilog
private def implDesignSrc :=
  mkLaneVerilog true ++ "\n" ++ mkRouterVerilog true ++ "\n" ++ topHierVerilog

private def checkParsedAndLowered : Bool :=
  match Hier.parseDesign goldDesignSrc, Hier.parseDesign implDesignSrc with
  | .ok mG, .ok mI => match lowerHierDesign mG "top_hier", lowerHierDesign mI "top_hier" with
    | .ok hG, .ok hI =>
      if hk : hG.k = 3 ∧ hI.k = 3 then
        let pins (h : LoweredHier) i (hi : i < h.k) :=
          (h.constPins ⟨i, hi⟩).map fun (p, b) => (p.val, b)
        hG.slotModNames ⟨0, by omega⟩ == "lane_node" &&
        hG.slotModNames ⟨1, by omega⟩ == "lane_node" &&
        hG.slotModNames ⟨2, by omega⟩ == "hs_router" &&
        pins hG 0 (by omega) == [(1, false), (2, false)] &&
        pins hG 1 (by omega) == [(1, false), (2, true)] && (pins hG 2 (by omega)).isEmpty &&
        pins hI 0 (by omega) == [(1, false), (2, false)] &&
        pins hI 1 (by omega) == [(1, false), (2, true)] && (pins hI 2 (by omega)).isEmpty &&
        checkFieldAcyclic hG.spec.edges hG.spec.ranks &&
        checkFieldAcyclic hI.spec.edges hI.spec.ranks
      else false
    | _, _ => false
  | _, _ => false

#guard checkParsedAndLowered

/-! ## 2. Kernel-Reducible Elaborated Models & Automatic PortLayouts -/

private def mkSimpleAst (nm : String)
    (ins outs : List (String × Option BitRange)) : NetlistModule where
  name := nm; ports := ins.map (·.1) ++ outs.map (·.1)
  decls := ins.map (fun (p, r) => { dir := some .input, range := r, name := p }) ++
    outs.map (fun (p, r) => { dir := some .output, range := r, name := p })

private def laneModAst : NetlistModule := mkSimpleAst "lane_node"
  [("clk", none), ("test_en", none), ("cfg_id", none), ("in_valid", none),
   ("in_data", some ⟨31, 0⟩), ("out_ready", none)]
  [("in_ready", none), ("out_valid", none), ("out_data", some ⟨31, 0⟩)]
private def routerModAst : NetlistModule := mkSimpleAst "hs_router"
  [("clk", none), ("up_valid", none), ("up_data", some ⟨31, 0⟩), ("dn_ready", none)]
  [("up_ready", none), ("dn_valid", none), ("dn_data", some ⟨31, 0⟩)]
private def topModAst : NetlistModule := mkSimpleAst "top_hier"
  [("clk", none), ("in_valid", none), ("in_data", some ⟨31, 0⟩), ("out_ready", none)]
  [("in_ready", none), ("out_valid", none), ("out_data", some ⟨31, 0⟩)]

private def unwrapLayout (m : NetlistModule) : ModulePortLayout :=
  match modulePortLayout m with
  | .ok pl => pl
  | .error _ => ⟨m.name, [], [], PortLayout.empty, PortLayout.empty⟩

private def laneLayout : ModulePortLayout := unwrapLayout laneModAst
private def routerLayout : ModulePortLayout := unwrapLayout routerModAst
private def topLayout : ModulePortLayout := unwrapLayout topModAst

private theorem topLayout_in_n : topLayout.iface.nIn = 35 := rfl
private theorem topLayout_out_n : topLayout.iface.nOut = 34 := rfl

-- Lane net IDs:
-- PIs: 0=clk, 1=test_en, 2=cfg_id, 3=in_valid, 4..35=in_data[31..0], 36=out_ready (37 PIs)
-- POs: 37=in_ready, 38=out_valid, 39..70=out_data[31..0] (34 POs)
-- Flops: 71=q_v, 72..103=q_d[31..0] (33 flops)
-- Drivers: 104=in_ready_drv? No, 37 is in_ready! 38 is out_valid! 39..70 are out_data!
-- Temp nets: 104=en_w, 105=aoi_w, 106=oai_w, 107=n_or
private def laneFlops : Array ElabFlop :=
  #[⟨"u_ff_v", 0, 71, .net 3, [], {}, .net 0, .posedge⟩] ++
  Array.ofFn (n := 32) fun k => ⟨s!"u_d{k.val}", 0, 72 + k.val, .net (4 + k.val),
    [{ enSig := .net 104, enActive := true }], {}, .net 0, .posedge⟩
private def routerFlops : Array ElabFlop :=
  #[⟨"u_ff_full", 0, 69, .net 107, [], {}, .net 0, .posedge⟩] ++
  Array.ofFn (n := 32) fun k => ⟨s!"u_buf{k.val}", 0, 70 + k.val, .net (2 + k.val),
    [{ enSig := .net 105, enActive := true }], {}, .net 0, .posedge⟩

private def laneGoldElab : ElabNetlist where
  numNets := 108; piIds := Array.ofFn (n := 37) (·.val)
  poSigs := Array.ofFn (n := 34) (fun j => .net (37 + j.val)); flops := laneFlops
  drivers := [ { outId := 37, expr := .or (.not (.net 71)) (.net 36) }
    , { outId := 104, expr := .and (.net 3) (.net 37) }
    , { outId := 38, expr := .ite (.net 1) (.const true) (.net 71) }
    , { outId := 70, expr := .xor (.net 103) (.net 2) } ] ++
    (List.range 31).map fun k => { outId := 39 + k, expr := .net (72 + k) }

private def laneImplElab : ElabNetlist where
  numNets := 108; piIds := Array.ofFn (n := 37) (·.val)
  poSigs := Array.ofFn (n := 34) (fun j => .net (37 + j.val)); flops := laneFlops
  drivers := [ { outId := 107, expr := .not (.net 36) }
    , { outId := 37, expr := .not (.and (.net 71) (.net 107)) }
    , { outId := 104, expr := .and (.net 3) (.net 37) }, { outId := 38, expr := .net 71 }
    , { outId := 105, expr := .not (.or (.and (.net 103) (.net 2)) (.const false)) }
    , { outId := 106, expr := .not (.and (.or (.net 103) (.net 2)) (.net 105)) }
    , { outId := 70, expr := .not (.net 106) } ] ++
    (List.range 31).map fun k => { outId := 39 + k, expr := .not (.not (.net (72 + k))) }

-- Router net IDs: PIs 0..34, POs 35..68, Flops 69..101, Temps 102..107
private def routerGoldElab : ElabNetlist where
  numNets := 108; piIds := Array.ofFn (n := 35) (·.val)
  poSigs := Array.ofFn (n := 34) (fun j => .net (35 + j.val)); flops := routerFlops
  drivers := [ { outId := 102, expr := .not (.net 69) }
    , { outId := 35, expr := .or (.net 102) (.net 34) }
    , { outId := 36, expr := .or (.net 69) (.net 1) }
    , { outId := 104, expr := .and (.net 1) (.net 35) }, { outId := 103, expr := .not (.net 34) }
    , { outId := 105, expr := .and (.net 104) (.net 103) }
    , { outId := 106, expr := .and (.net 69) (.net 103) }
    , { outId := 107, expr := .or (.net 106) (.net 105) } ] ++
    (List.range 32).map fun k =>
      { outId := 37 + k, expr := .ite (.net 69) (.net (70 + k)) (.net (2 + k)) }

private def routerImplElab : ElabNetlist where
  numNets := 108; piIds := Array.ofFn (n := 35) (·.val)
  poSigs := Array.ofFn (n := 34) (fun j => .net (35 + j.val)); flops := routerFlops
  drivers := [ { outId := 103, expr := .not (.net 34) }
    , { outId := 35, expr := .not (.and (.net 69) (.net 103)) }
    , { outId := 102, expr := .not (.net 69) }
    , { outId := 36, expr := .not (.and (.net 102) (.not (.net 1))) }
    , { outId := 104, expr := .and (.net 1) (.net 35) }
    , { outId := 105, expr := .and (.net 104) (.net 103) }
    , { outId := 106, expr := .and (.net 69) (.net 103) }
    , { outId := 107, expr := .or (.net 106) (.net 105) } ] ++
    (List.range 32).map fun k =>
      { outId := 37 + k, expr := .ite (.net 102) (.net (2 + k)) (.net (70 + k)) }

-- Glue net IDs:
-- Top PIs (35): 0=clk, 1=in_valid, 2..33=in_data[31..0], 34=out_ready
-- Slot 0..2 outs: 35..68 (s0), 69..102 (s1), 103..136 (s2); Total glue PIs: 137, POs: 143
private def topGlueElab : ElabNetlist where
  numNets := 137; piIds := Array.ofFn (n := 137) (fun i => i.val); flops := #[]; drivers := []
  poSigs :=
    (#[NetSig.net 35, .net 104] ++ Array.ofFn (n := 32) (fun k => .net (105 + k.val))) ++
    (#[NetSig.net 0, .const false, .const false, .net 1] ++
      Array.ofFn (n := 32) (fun k => .net (2 + k.val)) ++ #[.net 69]) ++
    (#[NetSig.net 0, .const false, .const true, .net 36] ++
      Array.ofFn (n := 32) (fun k => .net (37 + k.val)) ++ #[.net 103]) ++
    (#[NetSig.net 0, .net 70] ++ Array.ofFn (n := 32) (fun k => .net (71 + k.val)) ++ #[.net 34])

private theorem laneGold_wf : checkElabWf laneGoldElab = true := by decide
private theorem laneImpl_wf : checkElabWf laneImplElab = true := by decide
private theorem routerGold_wf : checkElabWf routerGoldElab = true := by decide
private theorem routerImpl_wf : checkElabWf routerImplElab = true := by decide
private theorem topGlue_wf : checkElabWf topGlueElab = true := by
  have hPiB : ∀ id ∈ topGlueElab.piIds.toList, id < 137 := fun id hid => by
    dsimp only [topGlueElab] at hid; rw [Array.toList_ofFn, List.mem_ofFn] at hid
    rcases hid with ⟨i, rfl⟩; exact i.isLt
  have hPiN : topGlueElab.piIds.toList.Nodup := by
    dsimp only [topGlueElab]
    rw [Array.toList_ofFn, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j _ _ hij hEq; rw [List.getElem_ofFn, List.getElem_ofFn] at hEq
    exact Nat.ne_of_lt hij hEq
  have hOfFn : ∀ (base : Nat), base + 32 ≤ 137 →
      (Array.ofFn (n := 32) fun k => NetSig.net (base + k.val)).toList.all
        (fun s => s.deps.all (fun id => decide (id < 137))) = true := fun base hb => by
    rw [List.all_eq_true]; intro s hs; rw [Array.toList_ofFn, List.mem_ofFn] at hs
    rcases hs with ⟨k, rfl⟩
    simp [NetSig.deps, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt base) hb]
  have hPo : topGlueElab.poSigs.toList.all
      (fun s => s.deps.all (fun id => decide (id < topGlueElab.numNets))) = true := by
    change topGlueElab.poSigs.toList.all (fun s => s.deps.all (fun id => decide (id < 137))) = true
    simp only [topGlueElab, Array.toList_append, List.all_append, hOfFn 105 (by omega),
      hOfFn 2 (by omega), hOfFn 37 (by omega), hOfFn 71 (by omega)]; decide
  have hFl : topGlueElab.flops.toList = [] := rfl; have hDr : topGlueElab.drivers = [] := rfl
  unfold checkElabWf checkSourcesWf
  have hPiA : topGlueElab.piIds.toList.all (fun id => decide (id < topGlueElab.numNets)) = true :=
    List.all_eq_true.mpr fun id hid => decide_eq_true (hPiB id hid)
  have hPiQ : topGlueElab.piIds.toList.all
      (fun id => !(topGlueElab.flops.toList.map (·.qId)).contains id) = true := by
    rw [hFl]; exact List.all_eq_true.mpr fun _ _ => rfl
  rw [hPiA, hPo, hFl, hDr]
  simp only [List.all_nil, List.map_nil, hPiN, List.nodup_nil, decide_true,
    isTopoDrivers, Bool.true_and, Bool.and_true]; exact hPiQ

private def goldSlots : Array ElabHierSlot :=
  #[ ⟨"lane_node", "u_lane0", laneLayout, laneGoldElab, laneGold_wf, rfl, rfl⟩
   , ⟨"lane_node", "u_lane1", laneLayout, laneGoldElab, laneGold_wf, rfl, rfl⟩
   , ⟨"hs_router", "u_router", routerLayout, routerGoldElab, routerGold_wf, rfl, rfl⟩ ]

private def implSlots : Array ElabHierSlot :=
  #[ ⟨"lane_node", "u_lane0", laneLayout, laneImplElab, laneImpl_wf, rfl, rfl⟩
   , ⟨"lane_node", "u_lane1", laneLayout, laneImplElab, laneImpl_wf, rfl, rfl⟩
   , ⟨"hs_router", "u_router", routerLayout, routerImplElab, routerImpl_wf, rfl, rfl⟩ ]

-- Explicit topological field ranks (16 inFields + 9 outFields = 25 nodes):
--   Forward:  slot 0 out -> slot 1 in -> slot 2 in -> slot 2 out
--   Backward: slot 2 dn_ready -> slot 2 up_ready -> slot 1 out_ready -> slot 0 in_ready
private def hierFieldRanks : Array Nat :=
  #[ 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 5, 1, 1, 3, 1, 1, 1, 3, 3 ]

private def buildHier (slots : Array ElabHierSlot) : LoweredHier :=
  match lowerElabHierWithWf "top_hier" topLayout topGlueElab topGlue_wf
      slots (some hierFieldRanks) with
  | Except.ok h => h
  | Except.error _ =>
    let gEl : ElabNetlist :=
      { numNets := 35, piIds := Array.ofFn (n := 35) (·.val)
      , poSigs := Array.replicate 34 (.const false), flops := #[], drivers := [] }
    let g0 : Aig := ⟨35, #[]⟩
    let glue := mkElabGlueCircuit Fin.elim0 topLayout.iface.nIn topLayout.iface.nOut
      gEl rfl g0 #[] (Array.replicate 34 0)
    { topName := "err", topPortLayout := topLayout, k := 0
    , slotModNames := Fin.elim0, slotInstNames := Fin.elim0, ifaces := Fin.elim0
    , inLayouts := (Fin.elim0 ·), outLayouts := (Fin.elim0 ·), glueElab := gEl, glueAig := g0
    , glueNextLits := #[], glueOutLits := Array.replicate 34 0
    , glueLowEq := by simp [gEl, g0, lowerElabToAig, initLitMap, lowerDrivers, lowerFlopsAux,
        bind, Except.bind, lowerNetSig]
    , glueWf := by decide, glueInEq := rfl, glueOutEq := rfl
    , subElabs := Fin.elim0, subAigs := Fin.elim0, subNextLits := (Fin.elim0 ·)
    , subOutLits := (Fin.elim0 ·), subLowEq := (Fin.elim0 ·), subWf := (Fin.elim0 ·)
    , subInEq := (Fin.elim0 ·), subOutEq := (Fin.elim0 ·)
    , constPins := (Fin.elim0 ·), constPinsEq := (Fin.elim0 ·)
    , specGlueEq := rfl, acyclicOk := rfl
    , spec :=
      { inLayouts := (Fin.elim0 ·), outLayouts := (Fin.elim0 ·), glue := glue
      , subs := (Fin.elim0 ·), subInOk := (Fin.elim0 ·), subOutOk := (Fin.elim0 ·)
      , fieldDep := { subDep := (Fin.elim0 ·), glueDep := (Fin.elim0 ·) }, edges := #[]
      , ranks := #[], subDepCovered := (Fin.elim0 ·), glueDepCovered := (Fin.elim0 ·)
      , subRespectsField := (Fin.elim0 ·), glueRespectsField := (Fin.elim0 ·) } }

private def goldHier : LoweredHier := buildHier goldSlots
private def implHier : LoweredHier := buildHier implSlots
#guard (lowerElabHierWithWf "top_hier" topLayout topGlueElab topGlue_wf
  goldSlots (some hierFieldRanks)).isOk
#guard (lowerElabHierWithWf "top_hier" topLayout topGlueElab topGlue_wf
  implSlots (some hierFieldRanks)).isOk

private abbrev laneInL : PortLayout 37 :=
  ⟨#[⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 32⟩, ⟨36, 1⟩], rfl⟩
private abbrev laneOutL : PortLayout 34 := ⟨#[⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 32⟩], rfl⟩
private abbrev routerInL : PortLayout 35 := ⟨#[⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 32⟩, ⟨34, 1⟩], rfl⟩
private abbrev routerOutL : PortLayout 34 := ⟨#[⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 32⟩], rfl⟩
#guard laneInL.fields == laneLayout.inLayout.fields &&
  laneOutL.fields == laneLayout.outLayout.fields &&
  routerInL.fields == routerLayout.inLayout.fields &&
  routerOutL.fields == routerLayout.outLayout.fields

private abbrev hierIfaces : Fin 3 → BlackboxIface
  | ⟨0, _⟩ | ⟨1, _⟩ => ⟨37, 34⟩ | ⟨2, _⟩ => ⟨35, 34⟩
private abbrev hierInLayouts : (s : Fin 3) → PortLayout (hierIfaces s).nIn
  | ⟨0, _⟩ | ⟨1, _⟩ => laneInL | ⟨2, _⟩ => routerInL
private abbrev hierOutLayouts : (s : Fin 3) → PortLayout (hierIfaces s).nOut
  | ⟨0, _⟩ | ⟨1, _⟩ => laneOutL | ⟨2, _⟩ => routerOutL

private abbrev hierInFieldsConst (s : Fin 3) : Nat := (hierInLayouts s).fields.size
private abbrev hierOutFieldsConst (s : Fin 3) : Nat := (hierOutLayouts s).fields.size
private abbrev fSub (s : Fin 3) (f : Fin (hierInFieldsConst s)) (g : Fin (hierOutFieldsConst s)) :
    FieldEdge := FieldEdge.sub hierInFieldsConst hierOutFieldsConst s f g
private abbrev fGlue (s : Fin 3) (g : Fin (hierOutFieldsConst s)) (s' : Fin 3)
    (f' : Fin (hierInFieldsConst s')) : FieldEdge :=
  FieldEdge.glue hierInFieldsConst hierOutFieldsConst s g s' f'

private abbrev goldFieldEdges : Array FieldEdge :=
  #[ fSub 0 ⟨5, by decide⟩ ⟨0, by decide⟩, fSub 0 ⟨1, by decide⟩ ⟨1, by decide⟩,
     fSub 0 ⟨2, by decide⟩ ⟨2, by decide⟩, fSub 1 ⟨5, by decide⟩ ⟨0, by decide⟩,
     fSub 1 ⟨1, by decide⟩ ⟨1, by decide⟩, fSub 1 ⟨2, by decide⟩ ⟨2, by decide⟩,
     fSub 2 ⟨3, by decide⟩ ⟨0, by decide⟩, fSub 2 ⟨1, by decide⟩ ⟨1, by decide⟩,
     fSub 2 ⟨2, by decide⟩ ⟨2, by decide⟩,
     fGlue 1 ⟨0, by decide⟩ 0 ⟨5, by decide⟩, fGlue 0 ⟨1, by decide⟩ 1 ⟨3, by decide⟩,
     fGlue 0 ⟨2, by decide⟩ 1 ⟨4, by decide⟩, fGlue 2 ⟨0, by decide⟩ 1 ⟨5, by decide⟩,
     fGlue 1 ⟨1, by decide⟩ 2 ⟨1, by decide⟩, fGlue 1 ⟨2, by decide⟩ 2 ⟨2, by decide⟩ ]
private abbrev implFieldEdges : Array FieldEdge :=
  #[ fSub 0 ⟨5, by decide⟩ ⟨0, by decide⟩, fSub 0 ⟨2, by decide⟩ ⟨2, by decide⟩,
     fSub 1 ⟨5, by decide⟩ ⟨0, by decide⟩, fSub 1 ⟨2, by decide⟩ ⟨2, by decide⟩,
     fSub 2 ⟨3, by decide⟩ ⟨0, by decide⟩, fSub 2 ⟨1, by decide⟩ ⟨1, by decide⟩,
     fSub 2 ⟨2, by decide⟩ ⟨2, by decide⟩,
     fGlue 1 ⟨0, by decide⟩ 0 ⟨5, by decide⟩, fGlue 0 ⟨1, by decide⟩ 1 ⟨3, by decide⟩,
     fGlue 0 ⟨2, by decide⟩ 1 ⟨4, by decide⟩, fGlue 2 ⟨0, by decide⟩ 1 ⟨5, by decide⟩,
     fGlue 1 ⟨1, by decide⟩ 2 ⟨1, by decide⟩, fGlue 1 ⟨2, by decide⟩ 2 ⟨2, by decide⟩ ]

theorem gold_fieldAcyclic_rfl : checkFieldAcyclic goldFieldEdges hierFieldRanks = true := rfl
theorem impl_fieldAcyclic_rfl : checkFieldAcyclic implFieldEdges hierFieldRanks = true := rfl
#guard goldHier.spec.edges == goldFieldEdges && implHier.spec.edges == implFieldEdges
theorem gold_fieldAcyclic : checkFieldAcyclic goldHier.spec.edges goldHier.spec.ranks = true :=
  goldHier.acyclicOk
theorem impl_fieldAcyclic : checkFieldAcyclic implHier.spec.edges implHier.spec.ranks = true :=
  implHier.acyclicOk
theorem gold_portAcyclic :
    PortAcyclic
      (liftSubDep goldHier.spec.inLayouts goldHier.spec.outLayouts goldHier.spec.fieldDep.subDep)
      (liftGlueDep goldHier.spec.inLayouts goldHier.spec.outLayouts goldHier.spec.fieldDep.glueDep)
      (liftRank goldHier.spec.inLayouts goldHier.spec.outLayouts
        (FieldRank.ofArray (fun s => (goldHier.spec.inLayouts s).fields.size)
          (fun s => (goldHier.spec.outLayouts s).fields.size) goldHier.spec.ranks)) :=
  lowerHier_fieldAcyclic_sound goldHier.spec gold_fieldAcyclic

/-! ## 3. Leaf `StepMiterHolds` Proofs (Uniform Across 32-Bit Buses) & End-to-End `TraceEquiv` -/

private theorem list_nodup_getElem_inj {l : List Nat} (hn : l.Nodup) {a b : Nat}
    (ha : a < l.length) (hb : b < l.length) (h : l[a] = l[b]) : a = b := by
  induction l generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hn; rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · rw [List.getElem_cons_zero, List.getElem_cons_succ] at h
      exact False.elim (hn.1 (h ▸ List.getElem_mem (by simpa using hb)))
    · rw [List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact False.elim (hn.1 (h.symm ▸ List.getElem_mem (by simpa using ha)))
    · exact congrArg Nat.succ (ih hn.2 (by simpa using ha) (by simpa using hb) (by simpa using h))

private theorem evalDrivers_initEnv_piId {nl : ElabNetlist} (hsrc : checkSourcesWf nl = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) (i : Fin nl.piIds.size) :
    evalDrivers (initEnv nl inp st) nl.drivers nl.piIds[i] = inp i := by
  unfold checkSourcesWf at hsrc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsrc
  rcases hsrc with ⟨⟨⟨hpiNodup, _⟩, _⟩, hdrvDisj⟩
  have hpiMem : nl.piIds[i] ∈ nl.piIds.toList := Array.getElem_mem_toList i.isLt
  have hNotDrv : !(nl.drivers.any (fun d => d.outId == nl.piIds[i])) = true := by
    rw [Bool.not_eq_true']
    simp only [decide_eq_false_iff_not, List.any_eq_true, not_exists, not_and]
    intro d hd heq; have hd' := List.all_eq_true.mp hdrvDisj d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd'
    have hcont : nl.piIds.toList.contains d.outId = true :=
      List.contains_iff_mem.mpr (by rw [beq_iff_eq.mp heq]; exact hpiMem)
    simp_all
  rw [evalDrivers_preserves (initEnv nl inp st) nl.drivers nl.piIds[i] hNotDrv]; unfold initEnv
  cases hFind : (List.finRange nl.piIds.size).find? (fun i' => nl.piIds[i'] == nl.piIds[i]) with
  | none => have hF := List.find?_eq_none.mp hFind i (List.mem_finRange i); simp at hF
  | some i' =>
    have hpEq : nl.piIds[i'] = nl.piIds[i] := beq_iff_eq.mp (by simpa using List.find?_some hFind)
    have : i' = i :=
      Fin.ext (list_nodup_getElem_inj hpiNodup (by simp) (by simp) (by simpa using hpEq))
    subst this; rfl

private theorem fin3_cases (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  rcases s with ⟨_ | _ | _ | _, _⟩ <;> simp <;> omega

private abbrev elabSeq (nl : ElabNetlist) (nIn nOut nReg : Nat)
    (hIn : nl.piIds.size = nIn) (hOut : nl.poSigs.size = nOut) (hReg : nl.flops.size = nReg)
    (assumeFn : Bits nIn → Bits nReg → Prop := fun _ _ => True) : SeqCircuit where
  nIn := nIn; nOut := nOut; nReg := nReg; assume := assumeFn
  nextState := fun inp st =>
    Bits.cast hReg (evalNetlistNext true nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st))
  outFn := fun inp st =>
    Bits.cast hOut (evalNetlistOut nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st))

private theorem laneGold_nIn : laneGoldElab.piIds.size = 37 := by simp [laneGoldElab]
private theorem laneGold_nOut : laneGoldElab.poSigs.size = 34 := by simp [laneGoldElab]
private theorem laneGold_nReg : laneGoldElab.flops.size = 33 := by simp [laneGoldElab, laneFlops]
private theorem laneImpl_nIn : laneImplElab.piIds.size = 37 := by simp [laneImplElab]
private theorem laneImpl_nOut : laneImplElab.poSigs.size = 34 := by simp [laneImplElab]
private theorem laneImpl_nReg : laneImplElab.flops.size = 33 := by simp [laneImplElab, laneFlops]
private theorem routerGold_nIn : routerGoldElab.piIds.size = 35 := by simp [routerGoldElab]
private theorem routerGold_nOut : routerGoldElab.poSigs.size = 34 := by simp [routerGoldElab]
private theorem routerGold_nReg : routerGoldElab.flops.size = 33 := by
  simp [routerGoldElab, routerFlops]
private theorem routerImpl_nIn : routerImplElab.piIds.size = 35 := by simp [routerImplElab]
private theorem routerImpl_nOut : routerImplElab.poSigs.size = 34 := by simp [routerImplElab]
private theorem routerImpl_nReg : routerImplElab.flops.size = 33 := by
  simp [routerImplElab, routerFlops]

private abbrev laneGoldCirc : SeqCircuit :=
  elabSeq laneGoldElab 37 34 33 laneGold_nIn laneGold_nOut laneGold_nReg
    (fun inp _ => inp ⟨1, by decide⟩ = false)
private abbrev laneImplCirc : SeqCircuit :=
  elabSeq laneImplElab 37 34 33 laneImpl_nIn laneImpl_nOut laneImpl_nReg
private abbrev routerGoldCirc : SeqCircuit :=
  elabSeq routerGoldElab 35 34 33 routerGold_nIn routerGold_nOut routerGold_nReg
private abbrev routerImplCirc : SeqCircuit :=
  elabSeq routerImplElab 35 34 33 routerImpl_nIn routerImpl_nOut routerImpl_nReg

private theorem topGlue_nIn : topGlueElab.piIds.size = 137 := by simp [topGlueElab]
private theorem topGlue_nOut : topGlueElab.poSigs.size = 143 := by simp [topGlueElab]
private theorem topGlue_in_eq :
    topGlueElab.piIds.size = 35 + prefixSum (fun s => (hierIfaces s).nOut) 3 := by
  simp [topGlueElab, prefixSum]
private theorem topGlue_out_eq :
    topGlueElab.poSigs.size = 34 + prefixSum (fun s => (hierIfaces s).nIn) 3 := by
  simp [topGlueElab, prefixSum]

private def topGlueCirc : GlueCircuit 3 hierIfaces where
  nIn := 35; nOut := 34; nReg := 0
  nextState := fun _ gSt _ => gSt
  outFn := fun inp gSt subOut j =>
    let packed := Bits.cast topGlue_in_eq.symm
      (packState (fun s => (hierIfaces s).nOut) 35 inp subOut)
    evalNetlistOut topGlueElab packed gSt ⟨j.val, by rw [topGlue_out_eq]; omega⟩
  subInFn := fun inp gSt subOut s i =>
    let packed := Bits.cast topGlue_in_eq.symm
      (packState (fun s => (hierIfaces s).nOut) 35 inp subOut)
    let idx := 34 + prefixSum (fun t => (hierIfaces t).nIn) s.val + i.val
    have hlt := prefixSum_slot_lt (fun t => (hierIfaces t).nIn) s i.isLt
    evalNetlistOut topGlueElab packed gSt ⟨idx, by rw [topGlue_out_eq]; omega⟩

private theorem eval_pi_ofFn {nl : ElabNetlist} (hsrc : checkSourcesWf nl = true) {n : Nat}
    (hSz : nl.piIds.size = n) (hPi : nl.piIds = Array.ofFn (n := n) (fun i => i.val))
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) (id : Nat) (hid : id < nl.piIds.size) :
    evalDrivers (initEnv nl inp st) nl.drivers id = inp ⟨id, hid⟩ := by
  have h1 := evalDrivers_initEnv_piId hsrc inp st ⟨id, hid⟩
  have hId : nl.piIds[(⟨id, hid⟩ : Fin nl.piIds.size)] = id := by
    change nl.piIds[id]'hid = id
    have hLt : id < (Array.ofFn (n := n) fun (i : Fin n) => i.val).size := by simpa [hSz] using hid
    have h2 : (Array.ofFn (n := n) fun (i : Fin n) => i.val)[id]'hLt = id := by
      rw [Array.getElem_ofFn]
    simp [hPi, h2]
  rwa [hId] at h1

private theorem eval_pi_at {nl : ElabNetlist} {nIn : Nat} (hsrc : checkSourcesWf nl = true)
    (hIn : nl.piIds.size = nIn) (hPi : nl.piIds = Array.ofFn (n := nIn) (fun i => i.val))
    (inp : Bits nIn) (st : Bits nl.flops.size) (id : Nat) (hid : id < nIn) :
    evalDrivers (initEnv nl (Bits.cast hIn.symm inp) st) nl.drivers id = inp ⟨id, hid⟩ := by
  have h1 := eval_pi_ofFn hsrc hIn hPi (Bits.cast hIn.symm inp) st id (by rw [hIn]; exact hid)
  simpa [Bits.cast_apply] using h1

private theorem eval_flop_qId {nl : ElabNetlist} {nIn nReg idx qId : Nat}
    (hsrc : checkSourcesWf nl = true) (hIn : nl.piIds.size = nIn) (hReg : nl.flops.size = nReg)
    (hIdx : idx < nReg) (hq : (nl.flops[idx]'(by omega)).qId = qId)
    (inp : Bits nIn) (st : Bits nReg) :
    evalDrivers (initEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)) nl.drivers qId =
      st ⟨idx, hIdx⟩ := by
  have h1 := initEnv_flop_qId hsrc (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)
    ⟨idx, by rw [hReg]; exact hIdx⟩
  change evalDrivers (initEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)) nl.drivers
    (nl.flops[idx]'(by omega)).qId = (Bits.cast hReg.symm st) ⟨idx, by rw [hReg]; exact hIdx⟩ at h1
  rw [hq] at h1; simpa [Bits.cast_apply] using h1

private theorem eval_drv {nl : ElabNetlist} (htopo : isTopoDrivers nl.drivers = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) (id : Nat) (e : CombNetExpr)
    (hd : { outId := id, expr := e } ∈ nl.drivers) :
    evalDrivers (initEnv nl inp st) nl.drivers id =
      e.eval (evalDrivers (initEnv nl inp st) nl.drivers) :=
  evalDrivers_fixpoint (initEnv nl inp st) nl.drivers htopo _ hd

private theorem eval_po_net {nl : ElabNetlist} {nIn nOut nReg : Nat}
    {hIn : nl.piIds.size = nIn} {hOut : nl.poSigs.size = nOut} {hReg : nl.flops.size = nReg}
    {assumeFn : Bits nIn → Bits nReg → Prop} (inp : Bits nIn) (st : Bits nReg)
    (j : Nat) (hj : j < nOut) {p : Nat} (hpo : nl.poSigs[j]'(by omega) = .net p) :
    (elabSeq nl nIn nOut nReg hIn hOut hReg assumeFn).outFn inp st ⟨j, hj⟩ =
      evalDrivers (initEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)) nl.drivers p := by
  dsimp only [elabSeq, Bits.cast_apply, evalNetlistOut]
  change NetSig.eval _ (nl.poSigs[j]'_) = _; rw [hpo]; rfl

private theorem eval_po_ofFn {nl : ElabNetlist} {nIn nOut nReg : Nat}
    {hIn : nl.piIds.size = nIn} {hOut : nl.poSigs.size = nOut} {hReg : nl.flops.size = nReg}
    {assumeFn : Bits nIn → Bits nReg → Prop} {base : Nat}
    (hPo : nl.poSigs = Array.ofFn (n := nOut) (fun j => NetSig.net (base + j.val)))
    (inp : Bits nIn) (st : Bits nReg) (j : Nat) (hj : j < nOut) :
    (elabSeq nl nIn nOut nReg hIn hOut hReg assumeFn).outFn inp st ⟨j, hj⟩ =
    evalDrivers (initEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st))
      nl.drivers (base + j) := by
  refine eval_po_net inp st j hj ?_
  have hLt : j < (Array.ofFn (n := nOut) fun j => NetSig.net (base + j.val)).size := by
    simpa [hOut] using hj
  have h1 : nl.poSigs[j]'(by omega) =
      (Array.ofFn (n := nOut) fun j => NetSig.net (base + j.val))[j]'hLt := by simp [hPo]
  rw [h1, Array.getElem_ofFn]

private theorem eval_flop0_uncond {nl : ElabNetlist} {nIn nOut nReg qId dId : Nat}
    {hIn : nl.piIds.size = nIn} {hOut : nl.poSigs.size = nOut} {hReg : nl.flops.size = nReg}
    {assumeFn : Bits nIn → Bits nReg → Prop} (hPos : 0 < nReg) (name : String)
    (hFl0 : nl.flops[0]'(by omega) =
      { instName := name, laneIdx := 0, qId := qId, dSig := .net dId
      , enConds := [], rst := {}, rootClock := .net 0, clkPol := .posedge })
    (inp : Bits nIn) (st : Bits nReg) :
    (elabSeq nl nIn nOut nReg hIn hOut hReg assumeFn).nextState inp st ⟨0, hPos⟩ =
      evalDrivers (initEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st))
        nl.drivers dId := by
  dsimp only [elabSeq, Bits.cast_apply, evalNetlistNext]
  change evalFlopNext true _ (nl.flops[0]'_) _ = _
  rw [hFl0]; simp only [evalFlopNext, List.all_nil, Bool.and_self, ↓reduceIte, NetSig.eval]

private theorem eval_flop_en {nl : ElabNetlist} {nIn nOut nReg : Nat}
    {hIn : nl.piIds.size = nIn} {hOut : nl.poSigs.size = nOut} {hReg : nl.flops.size = nReg}
    {assumeFn : Bits nIn → Bits nReg → Prop} (name : String) {idx qId dId enId : Nat}
    (hIdx : idx < nReg) (hFlk : nl.flops[idx]'(by omega) =
      { instName := name, laneIdx := 0, qId := qId, dSig := .net dId
      , enConds := [{ enSig := .net enId, enActive := true }]
      , rst := {}, rootClock := .net 0, clkPol := .posedge }) (inp : Bits nIn) (st : Bits nReg) :
    (elabSeq nl nIn nOut nReg hIn hOut hReg assumeFn).nextState inp st ⟨idx, hIdx⟩ =
      if evalDrivers (initEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)) nl.drivers enId
      then evalDrivers (initEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st))
          nl.drivers dId
      else st ⟨idx, hIdx⟩ := by
  dsimp only [elabSeq, Bits.cast_apply, evalNetlistNext]
  change evalFlopNext true _ (nl.flops[idx]'_) _ = _; rw [hFlk]
  simp only [evalFlopNext, ElabEnable.eval, NetSig.eval, List.all_cons, List.all_nil,
    Bool.and_true, Bool.true_and, Bool.or_false]
  cases evalDrivers (initEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st))
      nl.drivers enId <;> simp <;> try exact congrArg st (Fin.ext rfl)

private theorem lane_flops_spec (nl : ElabNetlist) (hSz : nl.flops.size = 33)
    (hFl : nl.flops = laneFlops) : (nl.flops[0]'(by omega)).qId = 71 ∧
    (∀ (k : Nat) (hk : k < 32), (nl.flops[1 + k]'(by omega)).qId = 72 + k) ∧
    (∀ (k : Nat) (hk : k < 32), nl.flops[1 + k]'(by omega) =
      ⟨s!"u_d{k}", 0, 72 + k, .net (4 + k), [{ enSig := .net 104, enActive := true }], {},
        .net 0, .posedge⟩) := by
  have hAt : ∀ (k : Nat) (hk : k < 32), nl.flops[1 + k]'(by omega) =
      ⟨s!"u_d{k}", 0, 72 + k, .net (4 + k), [{ enSig := .net 104, enActive := true }], {},
        .net 0, .posedge⟩ := fun k hk => by
    simp only [hFl, laneFlops]; rw [Array.getElem_append_right (by simp), Array.getElem_ofFn]; simp
  exact ⟨by simp [hFl, laneFlops], fun k hk => congrArg ElabFlop.qId (hAt k hk), hAt⟩

private theorem laneGold_eval (inp : Bits 37) (st : Bits 33) :
    (laneGoldCirc.outFn inp st 0 = (!(st 0) || inp 36)) ∧
    (laneGoldCirc.outFn inp st 1 = (if inp 1 then true else st 0)) ∧
    (laneGoldCirc.outFn inp st 33 = (st 32 ^^ inp 2)) ∧
    (∀ (k : Nat) (hk : k < 31),
      laneGoldCirc.outFn inp st ⟨2 + k, by change 2 + k < 34; omega⟩ = st ⟨1 + k, by omega⟩) ∧
    (laneGoldCirc.nextState inp st 0 = inp 3) ∧
    (∀ (k : Nat) (hk : k < 32),
      laneGoldCirc.nextState inp st ⟨1 + k, by change 1 + k < 33; omega⟩ =
        if inp 3 && (!(st 0) || inp 36) then inp ⟨4 + k, by omega⟩ else st ⟨1 + k, by omega⟩) := by
  have hP := checkElabWf_parts laneGold_wf; have hsrc := hP.2.2.2.2.1; have htp := hP.2.2.2.2.2
  let inp' := Bits.cast laneGold_nIn.symm inp; let st' := Bits.cast laneGold_nReg.symm st
  let env := evalDrivers (initEnv laneGoldElab inp' st') laneGoldElab.drivers
  have ed : ∀ id e, { outId := id, expr := e } ∈ laneGoldElab.drivers → env id = e.eval env :=
    fun id e hm => eval_drv htp inp' st' id e hm
  have hPi : ∀ id (hid : id < 37), env id = inp ⟨id, hid⟩ :=
    fun id hid => eval_pi_at hsrc laneGold_nIn rfl inp st' id hid
  have hQ := lane_flops_spec laneGoldElab laneGold_nReg rfl
  have hQ0 : env 71 = st 0 := eval_flop_qId hsrc laneGold_nIn laneGold_nReg (by decide) hQ.1 inp st
  have hQk : ∀ (k : Nat) (hk : k < 32), env (72 + k) = st ⟨1 + k, by omega⟩ :=
    fun k hk => eval_flop_qId hsrc laneGold_nIn laneGold_nReg (by omega) (hQ.2.1 k hk) inp st
  have h37 : env 37 = (!(st 0) || inp 36) := by
    simpa [CombNetExpr.eval, hQ0, hPi 36 (by decide)] using
      ed 37 (.or (.not (.net 71)) (.net 36)) (by decide)
  have h104 : env 104 = (inp 3 && (!(st 0) || inp 36)) := by
    simpa [CombNetExpr.eval, hPi 3 (by decide), h37] using
      ed 104 (.and (.net 3) (.net 37)) (by decide)
  have h38 : env 38 = (if inp 1 then true else st 0) := by
    simpa [CombNetExpr.eval, hPi 1 (by decide), hQ0] using
      ed 38 (.ite (.net 1) (.const true) (.net 71)) (by decide)
  have h70 : env 70 = (st 32 ^^ inp 2) := by
    simpa [CombNetExpr.eval, hQk 31 (by decide), hPi 2 (by decide)] using
      ed 70 (.xor (.net 103) (.net 2)) (by decide)
  refine ⟨(eval_po_net inp st 0 (by decide) rfl).trans h37,
    (eval_po_net inp st 1 (by decide) rfl).trans h38,
    (eval_po_net inp st 33 (by decide) rfl).trans h70, ?_,
    (eval_flop0_uncond (by decide) "u_ff_v" rfl inp st).trans (hPi 3 (by decide)), ?_⟩
  · intro k hk
    have h1 := eval_po_ofFn (assumeFn := fun inp _ => inp ⟨1, by decide⟩ = false)
      (hIn := laneGold_nIn) (hOut := laneGold_nOut) (hReg := laneGold_nReg)
      (base := 37) rfl inp st (2 + k) (by omega)
    have hm : { outId := 39 + k, expr := .net (72 + k) } ∈ laneGoldElab.drivers :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    rw [show (37 + (2 + k) : Nat) = 39 + k by omega] at h1
    simpa [elabSeq, CombNetExpr.eval, hQk k (by omega)] using h1.trans (ed _ _ hm)
  · intro k hk; have h4k : 4 + k < 37 := by omega
    have hFl : laneGoldCirc.nextState inp st ⟨1 + k, by change 1 + k < 33; omega⟩ =
        if env 104 then env (4 + k) else st ⟨1 + k, by omega⟩ :=
      eval_flop_en (assumeFn := fun inp _ => inp ⟨1, by decide⟩ = false)
        (hIn := laneGold_nIn) (hOut := laneGold_nOut) (hReg := laneGold_nReg)
        s!"u_d{k}" (by omega) (hQ.2.2 k hk) inp st
    rw [hFl, h104, hPi (4 + k) h4k]

private theorem laneImpl_eval (inp : Bits 37) (st : Bits 33) :
    (laneImplCirc.outFn inp st 0 = !((st 0) && !(inp 36))) ∧
    (laneImplCirc.outFn inp st 1 = st 0) ∧
    (laneImplCirc.outFn inp st 33 = !(!((st 32 || inp 2) && !(st 32 && inp 2)))) ∧
    (∀ (k : Nat) (hk : k < 31),
      laneImplCirc.outFn inp st ⟨2 + k, by change 2 + k < 34; omega⟩ =
        !(!(st ⟨1 + k, by omega⟩))) ∧
    (laneImplCirc.nextState inp st 0 = inp 3) ∧
    (∀ (k : Nat) (hk : k < 32),
      laneImplCirc.nextState inp st ⟨1 + k, by change 1 + k < 33; omega⟩ =
        if inp 3 && !((st 0) && !(inp 36)) then inp ⟨4 + k, by omega⟩
        else st ⟨1 + k, by omega⟩) := by
  have hP := checkElabWf_parts laneImpl_wf; have hsrc := hP.2.2.2.2.1; have htp := hP.2.2.2.2.2
  let inp' := Bits.cast laneImpl_nIn.symm inp; let st' := Bits.cast laneImpl_nReg.symm st
  let env := evalDrivers (initEnv laneImplElab inp' st') laneImplElab.drivers
  have ed : ∀ id e, { outId := id, expr := e } ∈ laneImplElab.drivers → env id = e.eval env :=
    fun id e hm => eval_drv htp inp' st' id e hm
  have hPi : ∀ id (hid : id < 37), env id = inp ⟨id, hid⟩ :=
    fun id hid => eval_pi_at hsrc laneImpl_nIn rfl inp st' id hid
  have hQ := lane_flops_spec laneImplElab laneImpl_nReg rfl
  have hQ0 : env 71 = st 0 := eval_flop_qId hsrc laneImpl_nIn laneImpl_nReg (by decide) hQ.1 inp st
  have hQk : ∀ (k : Nat) (hk : k < 32), env (72 + k) = st ⟨1 + k, by omega⟩ :=
    fun k hk => eval_flop_qId hsrc laneImpl_nIn laneImpl_nReg (by omega) (hQ.2.1 k hk) inp st
  have h107 : env 107 = !(inp 36) := by
    simpa [CombNetExpr.eval, hPi 36 (by decide)] using ed 107 (.not (.net 36)) (by decide)
  have h37 : env 37 = !((st 0) && !(inp 36)) := by
    simpa [CombNetExpr.eval, hQ0, h107] using
      ed 37 (.not (.and (.net 71) (.net 107))) (by decide)
  have h104 : env 104 = (inp 3 && !((st 0) && !(inp 36))) := by
    simpa [CombNetExpr.eval, hPi 3 (by decide), h37] using
      ed 104 (.and (.net 3) (.net 37)) (by decide)
  have h38 : env 38 = st 0 := by simpa [CombNetExpr.eval, hQ0] using ed 38 (.net 71) (by decide)
  have h103 : env 103 = st 32 := hQk 31 (by decide)
  have h105 : env 105 = !((st 32 && inp 2) || false) := by
    simpa [CombNetExpr.eval, h103, hPi 2 (by decide)] using
      ed 105 (.not (.or (.and (.net 103) (.net 2)) (.const false))) (by decide)
  have h106 : env 106 = !((st 32 || inp 2) && !((st 32 && inp 2) || false)) := by
    simpa [CombNetExpr.eval, h103, hPi 2 (by decide), h105] using
      ed 106 (.not (.and (.or (.net 103) (.net 2)) (.net 105))) (by decide)
  have h70 : env 70 = !(!((st 32 || inp 2) && !(st 32 && inp 2))) := by
    simpa [CombNetExpr.eval, h106, Bool.or_false] using ed 70 (.not (.net 106)) (by decide)
  refine ⟨(eval_po_net inp st 0 (by decide) rfl).trans h37,
    (eval_po_net inp st 1 (by decide) rfl).trans h38,
    (eval_po_net inp st 33 (by decide) rfl).trans h70, ?_,
    (eval_flop0_uncond (by decide) "u_ff_v" rfl inp st).trans (hPi 3 (by decide)), ?_⟩
  · intro k hk
    have h1 := eval_po_ofFn (assumeFn := fun _ _ => True) (hIn := laneImpl_nIn)
      (hOut := laneImpl_nOut) (hReg := laneImpl_nReg) (base := 37) rfl inp st (2 + k) (by omega)
    have hm : { outId := 39 + k, expr := .not (.not (.net (72 + k))) } ∈ laneImplElab.drivers :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    rw [show (37 + (2 + k) : Nat) = 39 + k by omega] at h1
    simpa [CombNetExpr.eval, hQk k (by omega)] using h1.trans (ed _ _ hm)
  · intro k hk; have h4k : 4 + k < 37 := by omega
    have hFl : laneImplCirc.nextState inp st ⟨1 + k, by change 1 + k < 33; omega⟩ =
        if env 104 then env (4 + k) else st ⟨1 + k, by omega⟩ :=
      eval_flop_en (assumeFn := fun _ _ => True) (hIn := laneImpl_nIn) (hOut := laneImpl_nOut)
        (hReg := laneImpl_nReg) s!"u_d{k}" (by omega) (hQ.2.2 k hk) inp st
    rw [hFl, h104, hPi (4 + k) h4k]

private theorem router_flops_spec (nl : ElabNetlist) (hSz : nl.flops.size = 33)
    (hFl : nl.flops = routerFlops) : (nl.flops[0]'(by omega)).qId = 69 ∧
    (∀ (k : Nat) (hk : k < 32), (nl.flops[1 + k]'(by omega)).qId = 70 + k) ∧
    (∀ (k : Nat) (hk : k < 32), nl.flops[1 + k]'(by omega) =
      ⟨s!"u_buf{k}", 0, 70 + k, .net (2 + k), [{ enSig := .net 105, enActive := true }], {},
        .net 0, .posedge⟩) := by
  have hAt : ∀ (k : Nat) (hk : k < 32), nl.flops[1 + k]'(by omega) =
      ⟨s!"u_buf{k}", 0, 70 + k, .net (2 + k), [{ enSig := .net 105, enActive := true }], {},
        .net 0, .posedge⟩ := fun k hk => by
    simp only [hFl, routerFlops]
    rw [Array.getElem_append_right (by simp), Array.getElem_ofFn]; simp
  exact ⟨by simp [hFl, routerFlops], fun k hk => congrArg ElabFlop.qId (hAt k hk), hAt⟩

private theorem routerGold_eval (inp : Bits 35) (st : Bits 33) :
    (routerGoldCirc.outFn inp st 0 = (!(st 0) || inp 34)) ∧
    (routerGoldCirc.outFn inp st 1 = (st 0 || inp 1)) ∧
    (∀ (k : Nat) (hk : k < 32),
      routerGoldCirc.outFn inp st ⟨2 + k, by change 2 + k < 34; omega⟩ =
        if st 0 then st ⟨1 + k, by omega⟩ else inp ⟨2 + k, by omega⟩) ∧
    (routerGoldCirc.nextState inp st 0 =
      ((st 0 && !(inp 34)) || (inp 1 && (!(st 0) || inp 34) && !(inp 34)))) ∧
    (∀ (k : Nat) (hk : k < 32),
      routerGoldCirc.nextState inp st ⟨1 + k, by change 1 + k < 33; omega⟩ =
        if inp 1 && (!(st 0) || inp 34) && !(inp 34) then inp ⟨2 + k, by omega⟩
        else st ⟨1 + k, by omega⟩) := by
  have hP := checkElabWf_parts routerGold_wf; have hsrc := hP.2.2.2.2.1; have htp := hP.2.2.2.2.2
  let inp' := Bits.cast routerGold_nIn.symm inp; let st' := Bits.cast routerGold_nReg.symm st
  let env := evalDrivers (initEnv routerGoldElab inp' st') routerGoldElab.drivers
  have ed : ∀ id e, { outId := id, expr := e } ∈ routerGoldElab.drivers → env id = e.eval env :=
    fun id e hm => eval_drv htp inp' st' id e hm
  have hPi : ∀ id (hid : id < 35), env id = inp ⟨id, hid⟩ :=
    fun id hid => eval_pi_at hsrc routerGold_nIn rfl inp st' id hid
  have hQ := router_flops_spec routerGoldElab routerGold_nReg rfl
  have hQ0 : env 69 = st 0 :=
    eval_flop_qId hsrc routerGold_nIn routerGold_nReg (by decide) hQ.1 inp st
  have hQk : ∀ (k : Nat) (hk : k < 32), env (70 + k) = st ⟨1 + k, by omega⟩ :=
    fun k hk => eval_flop_qId hsrc routerGold_nIn routerGold_nReg (by omega) (hQ.2.1 k hk) inp st
  have h102 : env 102 = !(st 0) := by
    simpa [CombNetExpr.eval, hQ0] using ed 102 (.not (.net 69)) (by decide)
  have h35 : env 35 = (!(st 0) || inp 34) := by
    simpa [CombNetExpr.eval, h102, hPi 34 (by decide)] using
      ed 35 (.or (.net 102) (.net 34)) (by decide)
  have h36 : env 36 = (st 0 || inp 1) := by
    simpa [CombNetExpr.eval, hQ0, hPi 1 (by decide)] using
      ed 36 (.or (.net 69) (.net 1)) (by decide)
  have h104 : env 104 = (inp 1 && (!(st 0) || inp 34)) := by
    simpa [CombNetExpr.eval, hPi 1 (by decide), h35] using
      ed 104 (.and (.net 1) (.net 35)) (by decide)
  have h103 : env 103 = !(inp 34) := by
    simpa [CombNetExpr.eval, hPi 34 (by decide)] using ed 103 (.not (.net 34)) (by decide)
  have h105 : env 105 = (inp 1 && (!(st 0) || inp 34) && !(inp 34)) := by
    simpa [CombNetExpr.eval, h104, h103] using
      ed 105 (.and (.net 104) (.net 103)) (by decide)
  have h106 : env 106 = (st 0 && !(inp 34)) := by
    simpa [CombNetExpr.eval, hQ0, h103] using
      ed 106 (.and (.net 69) (.net 103)) (by decide)
  have h107 : env 107 =
      ((st 0 && !(inp 34)) || (inp 1 && (!(st 0) || inp 34) && !(inp 34))) := by
    simpa [CombNetExpr.eval, h106, h105] using
      ed 107 (.or (.net 106) (.net 105)) (by decide)
  refine ⟨(eval_po_net inp st 0 (by decide) rfl).trans h35,
    (eval_po_net inp st 1 (by decide) rfl).trans h36, ?_,
    (eval_flop0_uncond (by decide) "u_ff_full" rfl inp st).trans h107, ?_⟩
  · intro k hk; have h2k : 2 + k < 35 := by omega
    have h1 := eval_po_ofFn (assumeFn := fun _ _ => True) (hIn := routerGold_nIn)
      (hOut := routerGold_nOut) (hReg := routerGold_nReg) (base := 35) rfl inp st (2 + k) (by omega)
    have hm : { outId := 37 + k, expr := .ite (.net 69) (.net (70 + k)) (.net (2 + k)) } ∈
        routerGoldElab.drivers :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    have hd := ed _ _ hm; dsimp only [CombNetExpr.eval] at hd
    change env (37 + k) = if env 69 then env (70 + k) else env (2 + k) at hd
    rw [hQ0, hQk k hk, hPi (2 + k) h2k] at hd
    rw [show (35 + (2 + k) : Nat) = 37 + k by omega] at h1; exact h1.trans hd
  · intro k hk; have h2k : 2 + k < 35 := by omega
    have hFl : routerGoldCirc.nextState inp st ⟨1 + k, by change 1 + k < 33; omega⟩ =
        if env 105 then env (2 + k) else st ⟨1 + k, by omega⟩ :=
      eval_flop_en (assumeFn := fun _ _ => True) (hIn := routerGold_nIn)
        (hOut := routerGold_nOut) (hReg := routerGold_nReg) s!"u_buf{k}" (by omega)
        (hQ.2.2 k hk) inp st
    rw [hFl, h105, hPi (2 + k) h2k]

private theorem routerImpl_eval (inp : Bits 35) (st : Bits 33) :
    (routerImplCirc.outFn inp st 0 = !((st 0) && !(inp 34))) ∧
    (routerImplCirc.outFn inp st 1 = !(!(st 0) && !(inp 1))) ∧
    (∀ (k : Nat) (hk : k < 32),
      routerImplCirc.outFn inp st ⟨2 + k, by change 2 + k < 34; omega⟩ =
        if !(st 0) then inp ⟨2 + k, by omega⟩ else st ⟨1 + k, by omega⟩) ∧
    (routerImplCirc.nextState inp st 0 =
      ((st 0 && !(inp 34)) || (inp 1 && !((st 0) && !(inp 34)) && !(inp 34)))) ∧
    (∀ (k : Nat) (hk : k < 32),
      routerImplCirc.nextState inp st ⟨1 + k, by change 1 + k < 33; omega⟩ =
        if inp 1 && !((st 0) && !(inp 34)) && !(inp 34) then inp ⟨2 + k, by omega⟩
        else st ⟨1 + k, by omega⟩) := by
  have hP := checkElabWf_parts routerImpl_wf; have hsrc := hP.2.2.2.2.1; have htp := hP.2.2.2.2.2
  let inp' := Bits.cast routerImpl_nIn.symm inp; let st' := Bits.cast routerImpl_nReg.symm st
  let env := evalDrivers (initEnv routerImplElab inp' st') routerImplElab.drivers
  have ed : ∀ id e, { outId := id, expr := e } ∈ routerImplElab.drivers → env id = e.eval env :=
    fun id e hm => eval_drv htp inp' st' id e hm
  have hPi : ∀ id (hid : id < 35), env id = inp ⟨id, hid⟩ :=
    fun id hid => eval_pi_at hsrc routerImpl_nIn rfl inp st' id hid
  have hQ := router_flops_spec routerImplElab routerImpl_nReg rfl
  have hQ0 : env 69 = st 0 :=
    eval_flop_qId hsrc routerImpl_nIn routerImpl_nReg (by decide) hQ.1 inp st
  have hQk : ∀ (k : Nat) (hk : k < 32), env (70 + k) = st ⟨1 + k, by omega⟩ :=
    fun k hk => eval_flop_qId hsrc routerImpl_nIn routerImpl_nReg (by omega) (hQ.2.1 k hk) inp st
  have h103 : env 103 = !(inp 34) := by
    simpa [CombNetExpr.eval, hPi 34 (by decide)] using ed 103 (.not (.net 34)) (by decide)
  have h35 : env 35 = !((st 0) && !(inp 34)) := by
    simpa [CombNetExpr.eval, hQ0, h103] using
      ed 35 (.not (.and (.net 69) (.net 103))) (by decide)
  have h102 : env 102 = !(st 0) := by
    simpa [CombNetExpr.eval, hQ0] using ed 102 (.not (.net 69)) (by decide)
  have h36 : env 36 = !(!(st 0) && !(inp 1)) := by
    simpa [CombNetExpr.eval, h102, hPi 1 (by decide)] using
      ed 36 (.not (.and (.net 102) (.not (.net 1)))) (by decide)
  have h104 : env 104 = (inp 1 && !((st 0) && !(inp 34))) := by
    simpa [CombNetExpr.eval, hPi 1 (by decide), h35] using
      ed 104 (.and (.net 1) (.net 35)) (by decide)
  have h105 : env 105 = (inp 1 && !((st 0) && !(inp 34)) && !(inp 34)) := by
    simpa [CombNetExpr.eval, h104, h103] using
      ed 105 (.and (.net 104) (.net 103)) (by decide)
  have h106 : env 106 = (st 0 && !(inp 34)) := by
    simpa [CombNetExpr.eval, hQ0, h103] using
      ed 106 (.and (.net 69) (.net 103)) (by decide)
  have h107 : env 107 =
      ((st 0 && !(inp 34)) || (inp 1 && !((st 0) && !(inp 34)) && !(inp 34))) := by
    simpa [CombNetExpr.eval, h106, h105] using
      ed 107 (.or (.net 106) (.net 105)) (by decide)
  refine ⟨(eval_po_net inp st 0 (by decide) rfl).trans h35,
    (eval_po_net inp st 1 (by decide) rfl).trans h36, ?_,
    (eval_flop0_uncond (by decide) "u_ff_full" rfl inp st).trans h107, ?_⟩
  · intro k hk; have h2k : 2 + k < 35 := by omega
    have h1 := eval_po_ofFn (assumeFn := fun _ _ => True) (hIn := routerImpl_nIn)
      (hOut := routerImpl_nOut) (hReg := routerImpl_nReg) (base := 35) rfl inp st (2 + k) (by omega)
    have hm : { outId := 37 + k, expr := .ite (.net 102) (.net (2 + k)) (.net (70 + k)) } ∈
        routerImplElab.drivers :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    have hd := ed _ _ hm; dsimp only [CombNetExpr.eval] at hd
    change env (37 + k) = if env 102 then env (2 + k) else env (70 + k) at hd
    rw [h102, hPi (2 + k) h2k, hQk k hk] at hd
    rw [show (35 + (2 + k) : Nat) = 37 + k by omega] at h1; exact h1.trans hd
  · intro k hk; have h2k : 2 + k < 35 := by omega
    have hFl : routerImplCirc.nextState inp st ⟨1 + k, by change 1 + k < 33; omega⟩ =
        if env 105 then env (2 + k) else st ⟨1 + k, by omega⟩ :=
      eval_flop_en (assumeFn := fun _ _ => True) (hIn := routerImpl_nIn)
        (hOut := routerImpl_nOut) (hReg := routerImpl_nReg) s!"u_buf{k}" (by omega)
        (hQ.2.2 k hk) inp st
    rw [hFl, h105, hPi (2 + k) h2k]

private theorem fin_swap (m : Nat) (f : Fin m → Bool) {a b : Nat} (ha : a + b < m := by omega)
    (hb : b + a < m := by omega) : f ⟨a + b, ha⟩ = f ⟨b + a, hb⟩ :=
  congrArg f (Fin.ext (Nat.add_comm a b))

private theorem lane_step_miter :
    StepMiterHolds laneGoldCirc laneImplCirc rfl rfl (RegCorr.id 33).Rel (fun _ _ => True) := by
  intro inp sG sI inpI hAG _ hR _
  rw [(RegCorr.id_rel sG sI).mp hR, show inpI = inp from rfl]
  have hG := laneGold_eval inp sG; have hI := laneImpl_eval inp sG
  refine ⟨?_, ?_, trivial⟩
  · funext ⟨jv, hj⟩; match jv with
    | 0 => change laneImplCirc.outFn inp sG 0 = laneGoldCirc.outFn inp sG 0
           rw [hG.1, hI.1]; cases sG 0 <;> cases inp 36 <;> rfl
    | 1 => change laneImplCirc.outFn inp sG 1 = laneGoldCirc.outFn inp sG 1
           rw [hG.2.1, hI.2.1]; simp [show inp 1 = false from hAG]
    | j' + 2 =>
      by_cases hlt : j' < 31
      · change laneImplCirc.outFn inp sG ⟨j' + 2, hj⟩ = laneGoldCirc.outFn inp sG ⟨j' + 2, hj⟩
        rw [fin_swap 34 (laneImplCirc.outFn inp sG), fin_swap 34 (laneGoldCirc.outFn inp sG),
          hG.2.2.2.1 j' hlt, hI.2.2.2.1 j' hlt, Bool.not_not]
      · have hj31 : j' = 31 := by change j' + 2 < 34 at hj; omega
        subst hj31; change laneImplCirc.outFn inp sG 33 = laneGoldCirc.outFn inp sG 33
        rw [hG.2.2.1, hI.2.2.1]; cases sG 32 <;> cases inp 2 <;> rfl
  · rw [RegCorr.id_rel]; funext ⟨iv, hi⟩; match iv with
    | 0 => change laneImplCirc.nextState inp sG 0 = laneGoldCirc.nextState inp sG 0
           rw [hG.2.2.2.2.1, hI.2.2.2.2.1]
    | k + 1 =>
      have hk : k < 32 := by change k + 1 < 33 at hi; omega
      change laneImplCirc.nextState inp sG ⟨k + 1, hi⟩ = laneGoldCirc.nextState inp sG ⟨k + 1, hi⟩
      rw [fin_swap 33 (laneImplCirc.nextState inp sG), fin_swap 33 (laneGoldCirc.nextState inp sG),
        hG.2.2.2.2.2 k hk, hI.2.2.2.2.2 k hk]
      cases sG 0 <;> cases inp 3 <;> cases inp 36 <;> rfl

private theorem router_step_miter :
    StepMiterHolds routerGoldCirc routerImplCirc rfl rfl (RegCorr.id 33).Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  rw [(RegCorr.id_rel sG sI).mp hR, show inpI = inp from rfl]
  have hG := routerGold_eval inp sG; have hI := routerImpl_eval inp sG
  refine ⟨?_, ?_, trivial⟩
  · funext ⟨jv, hj⟩; match jv with
    | 0 => change routerImplCirc.outFn inp sG 0 = routerGoldCirc.outFn inp sG 0
           rw [hG.1, hI.1]; cases sG 0 <;> cases inp 34 <;> rfl
    | 1 => change routerImplCirc.outFn inp sG 1 = routerGoldCirc.outFn inp sG 1
           rw [hG.2.1, hI.2.1]; cases sG 0 <;> cases inp 1 <;> rfl
    | k + 2 =>
      have hk : k < 32 := by change k + 2 < 34 at hj; omega
      change routerImplCirc.outFn inp sG ⟨k + 2, hj⟩ = routerGoldCirc.outFn inp sG ⟨k + 2, hj⟩
      rw [fin_swap 34 (routerImplCirc.outFn inp sG), fin_swap 34 (routerGoldCirc.outFn inp sG),
        hG.2.2.1 k hk, hI.2.2.1 k hk]; cases sG 0 <;> rfl
  · rw [RegCorr.id_rel]; funext ⟨iv, hi⟩; match iv with
    | 0 => change routerImplCirc.nextState inp sG 0 = routerGoldCirc.nextState inp sG 0
           rw [hG.2.2.2.1, hI.2.2.2.1]; cases sG 0 <;> cases inp 1 <;> cases inp 34 <;> rfl
    | k + 1 =>
      have hk : k < 32 := by change k + 1 < 33 at hi; omega
      change routerImplCirc.nextState inp sG ⟨k + 1, hi⟩ =
        routerGoldCirc.nextState inp sG ⟨k + 1, hi⟩
      rw [fin_swap 33 (routerImplCirc.nextState inp sG),
        fin_swap 33 (routerGoldCirc.nextState inp sG), hG.2.2.2.2 k hk, hI.2.2.2.2 k hk]
      cases sG 0 <;> cases inp 1 <;> cases inp 34 <;> rfl

private theorem fin_cast_id {n : Nat} (h : n = n) (x : Fin n) : Fin.cast h x = x :=
  Fin.ext rfl

private theorem arr_app_right {α : Type} (a b : Array α) (i : Nat) (h1 : a.size ≤ i)
    (h2 : i < (a ++ b).size) (j : Nat) (hj : j = i - a.size) (hjLt : j < b.size) :
    (a ++ b)[i]'h2 = b[j]'hjLt := by
  subst hj; exact Array.getElem_append_right h1

private theorem fin_span_bit {n : Nat} {i : Fin n} {off : Nat}
    (h : off ≤ i.val ∧ i.val < off + 1) : i = ⟨off, by omega⟩ := Fin.ext (by dsimp; omega)

private theorem router_respects_of (c : SeqCircuit) (hIn : c.nIn = 35) (hOut : c.nOut = 34)
    (hReg : c.nReg = 33) (f0 f1 : Bool → Bool → Bool) (f2 : Bool → Bool → Bool → Bool)
    (dep : Fin 3 → Fin 4 → Bool)
    (hd0 : dep 0 ⟨3, by decide⟩ = true) (hd1 : dep 1 ⟨1, by decide⟩ = true)
    (hd2 : dep 2 ⟨2, by decide⟩ = true)
    (hEv : ∀ (inp : Bits 35) (st : Bits 33),
      c.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st) (Fin.cast hOut.symm 0) =
        f0 (st 0) (inp 34) ∧
      c.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st) (Fin.cast hOut.symm 1) =
        f1 (st 0) (inp 1) ∧
      ∀ (k : Nat) (hk : k < 32),
        c.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)
          (Fin.cast hOut.symm ⟨2 + k, by omega⟩) =
          f2 (st 0) (st ⟨1 + k, by omega⟩) (inp ⟨2 + k, by omega⟩)) :
    RespectsFieldOutDeps (iface := ⟨35, 34⟩) c hIn hOut routerInL routerOutL dep := by
  intro g inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  let st' : Bits 33 := Bits.cast hReg st
  have hSt : Bits.cast hReg.symm st' = st := funext fun x => congrArg st (Fin.ext rfl)
  have h1 := hEv inp1 st'; have h2 := hEv inp2 st'; rw [hSt] at h1 h2
  rcases fin3_cases g with rfl | rfl | rfl
  · rw [fin_span_bit (by simpa [routerOutL] using hjCont : 0 ≤ j.val ∧ j.val < 1)]
    have h34 : inp1 34 = inp2 34 := AgreeOnField.bit (hAgree ⟨3, by decide⟩ hd0) (by decide)
    exact (h1.1.trans (by rw [h34])).trans h2.1.symm
  · rw [fin_span_bit (by simpa [routerOutL] using hjCont : 1 ≤ j.val ∧ j.val < 2)]
    have h01 : inp1 1 = inp2 1 := AgreeOnField.bit (hAgree ⟨1, by decide⟩ hd1) (by decide)
    exact (h1.2.1.trans (by rw [h01])).trans h2.2.1.symm
  · change 2 ≤ j.val ∧ j.val < 34 at hjCont
    have hk : j.val - 2 < 32 := by omega
    rw [show j = ⟨2 + (j.val - 2), by change 2 + (j.val - 2) < 34; omega⟩ from
      Fin.ext (by dsimp; omega)]
    have hb : inp1 ⟨2 + (j.val - 2), by change 2 + (j.val - 2) < 35; omega⟩ =
        inp2 ⟨2 + (j.val - 2), by change 2 + (j.val - 2) < 35; omega⟩ := by
      have hiEq : (⟨2 + (j.val - 2), by change 2 + (j.val - 2) < 35; omega⟩ : Fin 35) =
          ⟨j.val, by change j.val < 35; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hiEq]
      exact AgreeOnField.get (hAgree ⟨2, by decide⟩ hd2) ⟨j.val, by change j.val < 35; omega⟩
        (by simp [routerInL] <;> omega) (by simp [routerInL] <;> omega)
    exact (h1.2.2 _ hk).trans (by rw [hb]; exact (h2.2.2 _ hk).symm)

private theorem lane_respects_of (c : SeqCircuit) (hIn : c.nIn = 37) (hOut : c.nOut = 34)
    (hReg : c.nReg = 33) (dep : Fin 3 → Fin 6 → Bool)
    (hd0 : dep 0 ⟨5, by decide⟩ = true) (hd2 : dep 2 ⟨2, by decide⟩ = true)
    (f0 : Bool → Bool → Bool) (f1 : Bool → Bool → Bool) (fMid fTop : Bool → Bool → Bool)
    (hEv : ∀ (inp : Bits 37) (st : Bits 33),
      c.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st) (Fin.cast hOut.symm 0) =
        f0 (st 0) (inp 36) ∧
      c.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st) (Fin.cast hOut.symm 1) =
        f1 (st 0) (inp 1) ∧
      c.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st) (Fin.cast hOut.symm 33) =
        fTop (st 32) (inp 2) ∧
      ∀ (k : Nat) (hk : k < 31),
        c.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)
          (Fin.cast hOut.symm ⟨2 + k, by omega⟩) = fMid (st ⟨1 + k, by omega⟩) true)
    (h1Agree : ∀ (inp1 inp2 : Bits 37) (st : Bits 33),
      (∀ f, dep 1 f = true → AgreeOnField (laneInL.fields[f.val]'f.isLt) inp1 inp2) →
      f1 (st 0) (inp1 1) = f1 (st 0) (inp2 1)) :
    RespectsFieldOutDeps (iface := ⟨37, 34⟩) c hIn hOut laneInL laneOutL dep := by
  intro g inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  let st' : Bits 33 := Bits.cast hReg st
  have hSt : Bits.cast hReg.symm st' = st := funext fun x => congrArg st (Fin.ext rfl)
  have h1 := hEv inp1 st'; have h2e := hEv inp2 st'; rw [hSt] at h1 h2e
  rcases fin3_cases g with rfl | rfl | rfl
  · have h36 : inp1 36 = inp2 36 := AgreeOnField.bit (hAgree ⟨5, by decide⟩ hd0) (by decide)
    rw [fin_span_bit (by simpa [laneOutL] using hjCont : 0 ≤ j.val ∧ j.val < 1)]
    exact (h1.1.trans (by rw [h36])).trans h2e.1.symm
  · rw [fin_span_bit (by simpa [laneOutL] using hjCont : 1 ≤ j.val ∧ j.val < 2)]
    exact h1.2.1.trans ((h1Agree inp1 inp2 st' hAgree).trans h2e.2.1.symm)
  · have h2 : inp1 2 = inp2 2 := AgreeOnField.bit (hAgree ⟨2, by decide⟩ hd2) (by decide)
    change 2 ≤ j.val ∧ j.val < 34 at hjCont; dsimp only
    by_cases hlt : j.val - 2 < 31
    · rw [show j = ⟨2 + (j.val - 2), by change 2 + (j.val - 2) < 34; omega⟩ from
        Fin.ext (by dsimp; omega), h1.2.2.2 _ hlt, h2e.2.2.2 _ hlt]
    · rw [show j = 33 from Fin.ext (by dsimp; omega), h1.2.2.1, h2e.2.2.1, h2]

private theorem laneImpl_respects :
    RespectsFieldOutDeps (iface := ⟨37, 34⟩) laneImplCirc rfl rfl laneInL laneOutL
      ((FieldDep.ofEdges hierInFieldsConst hierOutFieldsConst implFieldEdges).subDep 0) :=
  lane_respects_of laneImplCirc rfl rfl rfl _ (by decide) (by decide)
    (fun s i => !(s && !i)) (fun s _ => s) (fun s _ => !(!s))
    (fun s i => !(!((s || i) && !(s && i))))
    (fun inp st => let h := laneImpl_eval inp st; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (fun _ _ _ _ => rfl)

private theorem laneGold_respects :
    RespectsFieldOutDeps (iface := ⟨37, 34⟩) laneGoldCirc rfl rfl laneInL laneOutL
      ((FieldDep.ofEdges hierInFieldsConst hierOutFieldsConst goldFieldEdges).subDep 0) :=
  lane_respects_of laneGoldCirc rfl rfl rfl _ (by decide) (by decide)
    (fun s i => !s || i) (fun s i => if i then true else s) (fun s _ => s) (fun s i => s ^^ i)
    (fun inp st => let h := laneGold_eval inp st; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (fun inp1 inp2 st hA => by
      have hb : inp1 1 = inp2 1 := AgreeOnField.bit (hA ⟨1, by decide⟩ (by decide)) (by decide)
      rw [hb])

private theorem lane_subDep_1_eq_0 (gold : Bool) :
    (FieldDep.ofEdges hierInFieldsConst hierOutFieldsConst
      (if gold then goldFieldEdges else implFieldEdges)).subDep 1 =
    (FieldDep.ofEdges hierInFieldsConst hierOutFieldsConst
      (if gold then goldFieldEdges else implFieldEdges)).subDep 0 := by
  funext g f
  cases gold <;> rcases fin3_cases g with rfl | rfl | rfl <;>
    (rcases f with ⟨_ | _ | _ | _ | _ | _ | n, hk⟩ <;>
      first | (decide +revert) | exact False.elim (by change n + 6 < 6 at hk; omega))

private theorem routerImpl_respects :
    RespectsFieldOutDeps (iface := ⟨35, 34⟩) routerImplCirc rfl rfl routerInL routerOutL
      ((FieldDep.ofEdges hierInFieldsConst hierOutFieldsConst implFieldEdges).subDep 2) :=
  router_respects_of routerImplCirc rfl rfl rfl (fun s i => !(s && !i)) (fun s i => !(!s && !i))
    (fun s q d => if !s then d else q) _ (by decide) (by decide) (by decide)
    fun inp st => let h := routerImpl_eval inp st; ⟨h.1, h.2.1, h.2.2.1⟩

private theorem routerGold_respects :
    RespectsFieldOutDeps (iface := ⟨35, 34⟩) routerGoldCirc rfl rfl routerInL routerOutL
      ((FieldDep.ofEdges hierInFieldsConst hierOutFieldsConst goldFieldEdges).subDep 2) :=
  router_respects_of routerGoldCirc rfl rfl rfl (fun s i => !s || i) (fun s i => s || i)
    (fun s q d => if s then q else d) _ (by decide) (by decide) (by decide)
    fun inp st => let h := routerGold_eval inp st; ⟨h.1, h.2.1, h.2.2.1⟩

private theorem topGlue_eval_net (inp : Bits 35) (gSt : Bits 0)
    (subOut : (s : Fin 3) → Bits (hierIfaces s).nOut) (idx p : Nat) (hIdx : idx < 143)
    (hp : p < 137) (hSig : topGlueElab.poSigs[idx]'(by rw [topGlue_nOut]; exact hIdx) = .net p) :
    evalNetlistOut topGlueElab
      (Bits.cast topGlue_in_eq.symm (packState (fun s => (hierIfaces s).nOut) 35 inp subOut)) gSt
      ⟨idx, by rw [topGlue_out_eq]; exact hIdx⟩ =
      packState (fun s => (hierIfaces s).nOut) 35 inp subOut ⟨p, hp⟩ := by
  have hsrc := (checkElabWf_parts topGlue_wf).2.2.2.2.1
  let pk := Bits.cast topGlue_in_eq.symm (packState (fun s => (hierIfaces s).nOut) 35 inp subOut)
  dsimp only [evalNetlistOut]
  change NetSig.eval (evalDrivers (initEnv topGlueElab pk gSt) topGlueElab.drivers)
    (topGlueElab.poSigs[idx]'_) = _
  rw [hSig]
  have hPiEq : topGlueElab.piIds = Array.ofFn (n := 137) (fun i => i.val) := by
    simp only [topGlueElab]
  have hPi := eval_pi_ofFn hsrc topGlue_nIn hPiEq pk gSt p (by rw [topGlue_nIn]; exact hp)
  dsimp only [NetSig.eval]; rw [hPi]; dsimp only [pk]; rw [Bits.cast_apply]
  exact congrArg (packState (fun s => (hierIfaces s).nOut) 35 inp subOut) (Fin.ext rfl)

private theorem topGlue_eval_const (inp : Bits 35) (gSt : Bits 0)
    (subOut : (s : Fin 3) → Bits (hierIfaces s).nOut) (idx : Nat) (hIdx : idx < 143) (b : Bool)
    (hSig : topGlueElab.poSigs[idx]'(by rw [topGlue_nOut]; exact hIdx) = .const b) :
    evalNetlistOut topGlueElab
      (Bits.cast topGlue_in_eq.symm (packState (fun s => (hierIfaces s).nOut) 35 inp subOut)) gSt
      ⟨idx, by rw [topGlue_out_eq]; exact hIdx⟩ = b := by
  dsimp only [evalNetlistOut]; change NetSig.eval _ (topGlueElab.poSigs[idx]'_) = b; rw [hSig]; rfl

private theorem topGlue_poSigs_s0 (i : Nat) (hi : i < 37) :
    topGlueElab.poSigs[34 + i]'(by rw [topGlue_nOut]; omega) =
      if i = 0 then .net 0 else if i = 1 then .const false else if i = 2 then .const false
      else if i = 3 then .net 1 else if i = 36 then .net 69 else .net (i - 2) := by
  simp only [topGlueElab]; rcases i with _ | _ | _ | _ | k <;> try exact rfl
  by_cases hk32 : k = 32; · subst hk32; rfl
  rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega),
    arr_app_right _ _ (34 + (k + 4)) (by simp) (by simp <;> omega) (k + 4) (by simp)
      (by simp <;> omega), Array.getElem_append_left (by simp; omega),
    arr_app_right _ _ (k + 4) (by simp) (by simp <;> omega) k (by simp) (by simp <;> omega),
    Array.getElem_ofFn]
  simp [show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega,
    show k + 4 ≠ 36 by omega, show k + 4 - 2 = 2 + k by omega]

private theorem topGlue_poSigs_s1 (i : Nat) (hi : i < 37) :
    topGlueElab.poSigs[71 + i]'(by rw [topGlue_nOut]; omega) =
      if i = 0 then .net 0 else if i = 1 then .const false else if i = 2 then .const true
      else if i = 3 then .net 36 else if i = 36 then .net 103 else .net (33 + i) := by
  simp only [topGlueElab]; rcases i with _ | _ | _ | _ | k <;> try exact rfl
  by_cases hk32 : k = 32; · subst hk32; rfl
  rw [Array.getElem_append_left (by simp; omega),
    arr_app_right _ _ (71 + (k + 4)) (by simp) (by simp <;> omega) (k + 4) (by simp)
      (by simp <;> omega), Array.getElem_append_left (by simp; omega),
    arr_app_right _ _ (k + 4) (by simp) (by simp <;> omega) k (by simp) (by simp <;> omega),
    Array.getElem_ofFn]
  simp [show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega,
    show k + 4 ≠ 36 by omega, show 33 + (k + 4) = 37 + k by omega]

private theorem topGlue_poSigs_s2 (i : Nat) (hi : i < 35) :
    topGlueElab.poSigs[108 + i]'(by rw [topGlue_nOut]; omega) =
      if i = 0 then .net 0 else if i = 1 then .net 70
      else if i = 34 then .net 34 else .net (69 + i) := by
  simp only [topGlueElab]; rcases i with _ | _ | k <;> try exact rfl
  by_cases hk32 : k = 32; · subst hk32; rfl
  rw [arr_app_right _ _ (108 + (k + 2)) (by simp) (by simp <;> omega) (k + 2) (by simp)
      (by simp <;> omega), Array.getElem_append_left (by simp; omega),
    arr_app_right _ _ (k + 2) (by simp) (by simp <;> omega) k (by simp) (by simp <;> omega),
    Array.getElem_ofFn]
  simp [show k + 2 ≠ 34 by omega, show 69 + (k + 2) = 71 + k by omega]

private theorem topGlue_pack_top (inp : Bits 35)
    (subOut : (s : Fin 3) → Bits (hierIfaces s).nOut) (p : Nat) (hp : p < 35) :
    packState (fun s => (hierIfaces s).nOut) 35 inp subOut ⟨p, by omega⟩ = inp ⟨p, hp⟩ :=
  congrFun (unpackGlue_packState (fun s => (hierIfaces s).nOut) 35 inp subOut) ⟨p, hp⟩

private theorem topGlue_pack_sub (inp : Bits 35)
    (subOut : (s : Fin 3) → Bits (hierIfaces s).nOut) (s : Fin 3) (j : Nat)
    (hj : j < (hierIfaces s).nOut) :
    packState (fun s => (hierIfaces s).nOut) 35 inp subOut
      ⟨35 + prefixSum (fun s => (hierIfaces s).nOut) s.val + j, by
        have := prefixSum_slot_lt (fun s => (hierIfaces s).nOut) s hj; omega⟩ =
      subOut s ⟨j, hj⟩ :=
  congrFun (unpackSub_packState (fun s => (hierIfaces s).nOut) 35 inp subOut s) ⟨j, hj⟩

private abbrev slotConstPinsFn : (s : Fin 3) → List (Fin (hierIfaces s).nIn × Bool)
  | 0 => [(⟨1, by decide⟩, false), (⟨2, by decide⟩, false)]
  | 1 => [(⟨1, by decide⟩, false), (⟨2, by decide⟩, true)]
  | 2 => []

private theorem topGlue_subIn_constPins (s : Fin 3) (inp : Bits 35) (gSt : Bits 0)
    (subOut : (s : Fin 3) → Bits (hierIfaces s).nOut) :
    (if hs : s.val < 2 then
       ConstPinsAssume [(⟨1, by decide⟩, false)] (Bits.cast (congrArg BlackboxIface.nIn (by
         rcases fin3_cases s with rfl | rfl | rfl <;> simp at hs <;> rfl :
           hierIfaces s = ⟨37, 34⟩)) (topGlueCirc.subInFn inp gSt subOut s))
     else ConstPinsAssume [] (topGlueCirc.subInFn inp gSt subOut s)) ∧
    ConstPinsAssume (slotConstPinsFn s) (topGlueCirc.subInFn inp gSt subOut s) := by
  rcases fin3_cases s with rfl | rfl | rfl
  · have h1 := topGlue_eval_const inp gSt subOut 35 (by decide) false
      (topGlue_poSigs_s0 1 (by decide))
    have h2 := topGlue_eval_const inp gSt subOut 36 (by decide) false
      (topGlue_poSigs_s0 2 (by decide))
    refine ⟨by simpa [ConstPinsAssume, Bits.cast_apply, topGlueCirc, prefixSum] using h1,
      fun p hp => by
        simp only [slotConstPinsFn, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simpa [topGlueCirc, prefixSum] using ‹_›⟩
  · have h1 := topGlue_eval_const inp gSt subOut 72 (by decide) false
      (topGlue_poSigs_s1 1 (by decide))
    have h2 := topGlue_eval_const inp gSt subOut 73 (by decide) true
      (topGlue_poSigs_s1 2 (by decide))
    refine ⟨by simpa [ConstPinsAssume, Bits.cast_apply, topGlueCirc, prefixSum] using h1,
      fun p hp => by
        simp only [slotConstPinsFn, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simpa [topGlueCirc, prefixSum] using ‹_›⟩
  · exact ⟨by simp [ConstPinsAssume], by simp [slotConstPinsFn, ConstPinsAssume]⟩

private theorem topGlue_eval_net_eq (inp : Bits 35) (gSt : Bits 0)
    (out1 out2 : (s : Fin 3) → Bits (hierIfaces s).nOut) (idx p : Nat) (hIdx : idx < 143)
    (hp : p < 137) (hSig : topGlueElab.poSigs[idx]'(by rw [topGlue_nOut]; exact hIdx) = .net p)
    (heq : packState (fun s => (hierIfaces s).nOut) 35 inp out1 ⟨p, hp⟩ =
      packState (fun s => (hierIfaces s).nOut) 35 inp out2 ⟨p, hp⟩) :
    evalNetlistOut topGlueElab
      (Bits.cast topGlue_in_eq.symm (packState (fun s => (hierIfaces s).nOut) 35 inp out1)) gSt
      ⟨idx, by rw [topGlue_out_eq]; exact hIdx⟩ =
    evalNetlistOut topGlueElab
      (Bits.cast topGlue_in_eq.symm (packState (fun s => (hierIfaces s).nOut) 35 inp out2)) gSt
      ⟨idx, by rw [topGlue_out_eq]; exact hIdx⟩ := by
  rw [topGlue_eval_net inp gSt out1 idx p hIdx hp hSig,
    topGlue_eval_net inp gSt out2 idx p hIdx hp hSig, heq]

private theorem topGlue_respects (edges : Array FieldEdge)
    (hEdges : edges = goldFieldEdges ∨ edges = implFieldEdges) :
    RespectsFieldGlueDeps topGlueCirc hierInLayouts hierOutLayouts
      (FieldDep.ofEdges hierInFieldsConst hierOutFieldsConst edges).glueDep := by
  intro s' f' inp gSt out1 out2 hAgree i hiCont
  have h137 : 35 + prefixSum (fun s => (hierIfaces s).nOut) 3 = 137 := rfl
  let evalG (out : (s : Fin 3) → Bits (hierIfaces s).nOut) (idx : Nat) (hIdx : idx < 143) :=
    evalNetlistOut topGlueElab
      (Bits.cast topGlue_in_eq.symm (packState (fun s => (hierIfaces s).nOut) 35 inp out)) gSt
      ⟨idx, by rw [topGlue_out_eq]; exact hIdx⟩
  have hTopEq : ∀ idx p (hIdx : idx < 143) (hp : p < 35),
      (topGlueElab.poSigs[idx]'(by rw [topGlue_nOut]; exact hIdx) = .net p) →
      evalG out1 idx hIdx = evalG out2 idx hIdx := fun idx p hIdx hp hSig =>
    topGlue_eval_net_eq inp gSt out1 out2 idx p hIdx (Nat.lt_trans hp (by decide)) hSig
      (by rw [topGlue_pack_top inp out1 p hp, topGlue_pack_top inp out2 p hp])
  have hSubEq : ∀ idx (s0 : Fin 3) j (hIdx : idx < 143) (hj : j < (hierIfaces s0).nOut)
      p (hp : p < 137), p = 35 + prefixSum (fun s => (hierIfaces s).nOut) s0.val + j →
      (topGlueElab.poSigs[idx]'(by rw [topGlue_nOut]; exact hIdx) = .net p) →
      out1 s0 ⟨j, hj⟩ = out2 s0 ⟨j, hj⟩ → evalG out1 idx hIdx = evalG out2 idx hIdx :=
    fun idx s0 j hIdx hj p hp hOff hSig heq =>
      topGlue_eval_net_eq inp gSt out1 out2 idx p hIdx hp hSig (by
        have hP1 := topGlue_pack_sub inp out1 s0 j hj
        have hP2 := topGlue_pack_sub inp out2 s0 j hj
        have hIdxFin : (⟨p, by rw [h137]; exact hp⟩ :
            Fin (35 + prefixSum (fun s => (hierIfaces s).nOut) 3)) =
            ⟨35 + prefixSum (fun s => (hierIfaces s).nOut) s0.val + j,
              by have := prefixSum_slot_lt (fun s => (hierIfaces s).nOut) s0 hj; omega⟩ :=
          Fin.ext hOff
        change packState (fun s => (hierIfaces s).nOut) 35 inp out1 ⟨p, by rw [h137]; exact hp⟩ =
          packState (fun s => (hierIfaces s).nOut) 35 inp out2 ⟨p, by rw [h137]; exact hp⟩
        rw [hIdxFin, hP1, hP2, heq])
  have hConstEq : ∀ idx (hIdx : idx < 143) b,
      (topGlueElab.poSigs[idx]'(by rw [topGlue_nOut]; exact hIdx) = .const b) →
      evalG out1 idx hIdx = evalG out2 idx hIdx := fun idx hIdx b hSig => by
    dsimp only [evalG]
    rw [topGlue_eval_const inp gSt out1 idx hIdx b hSig,
      topGlue_eval_const inp gSt out2 idx hIdx b hSig]
  have hDep : ∀ (a : Fin 3) (fa : Fin (hierOutFieldsConst a)) (b : Fin 3)
      (fb : Fin (hierInFieldsConst b)), ((a, fa.val, b, fb.val) ∈
        [(0, 1, 1, 3), (0, 2, 1, 4), (1, 0, 0, 5), (1, 1, 2, 1), (1, 2, 2, 2), (2, 0, 1, 5)]) →
      (FieldDep.ofEdges hierInFieldsConst hierOutFieldsConst edges).glueDep b fb a fa = true := by
    intro a fa b fb hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, hfa, rfl, hfb⟩ | ⟨rfl, hfa, rfl, hfb⟩ | ⟨rfl, hfa, rfl, hfb⟩ |
      ⟨rfl, hfa, rfl, hfb⟩ | ⟨rfl, hfa, rfl, hfb⟩ | ⟨rfl, hfa, rfl, hfb⟩ <;>
    · rw [show fa = ⟨_, by decide⟩ from Fin.ext hfa, show fb = ⟨_, by decide⟩ from Fin.ext hfb]
      rcases hEdges with rfl | rfl <;> decide
  rcases fin3_cases s' with rfl | rfl | rfl <;>
    dsimp only [topGlueCirc, prefixSum, hierInLayouts, hierOutLayouts, hierIfaces] at * <;>
    rw [FieldSpan.contains_iff] at hiCont
  · rcases f' with ⟨_ | _ | _ | _ | _ | _ | k, hf'⟩ <;>
        try (exfalso; change k + 6 < 6 at hf'; omega)
    · rw [fin_span_bit hiCont]
      exact hTopEq 34 0 (by decide) (by decide) (topGlue_poSigs_s0 0 (by decide))
    · rw [fin_span_bit hiCont]
      exact hConstEq 35 (by decide) false (topGlue_poSigs_s0 1 (by decide))
    · rw [fin_span_bit hiCont]
      exact hConstEq 36 (by decide) false (topGlue_poSigs_s0 2 (by decide))
    · rw [fin_span_bit hiCont]
      exact hTopEq 37 1 (by decide) (by decide) (topGlue_poSigs_s0 3 (by decide))
    · change 4 ≤ i.val ∧ i.val < 36 at hiCont
      have hSig : topGlueElab.poSigs[34 + i.val]'(by rw [topGlue_nOut]; omega) =
          .net (i.val - 2) := by
        simpa [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega,
          show i.val ≠ 3 by omega, show i.val ≠ 36 by omega] using
          topGlue_poSigs_s0 i.val (by change i.val < 37; omega)
      exact hTopEq (34 + i.val) (i.val - 2) (by change 34 + i.val < 143; omega)
        (by change i.val - 2 < 35; omega) hSig
    · rw [fin_span_bit hiCont]
      exact hSubEq 70 1 0 (by decide) (by decide) 69 (by decide) (by simp [prefixSum])
        (topGlue_poSigs_s0 36 (by decide))
        (AgreeOnField.bit (hAgree 1 ⟨0, by decide⟩ (hDep 1 ⟨0, by decide⟩ 0 ⟨5, by decide⟩
          (by simp))) (by decide : 0 < 34))
  · rcases f' with ⟨_ | _ | _ | _ | _ | _ | k, hf'⟩ <;>
        try (exfalso; change k + 6 < 6 at hf'; omega)
    · rw [fin_span_bit hiCont]
      exact hTopEq 71 0 (by decide) (by decide) (topGlue_poSigs_s1 0 (by decide))
    · rw [fin_span_bit hiCont]
      exact hConstEq 72 (by decide) false (topGlue_poSigs_s1 1 (by decide))
    · rw [fin_span_bit hiCont]
      exact hConstEq 73 (by decide) true (topGlue_poSigs_s1 2 (by decide))
    · rw [fin_span_bit hiCont]
      exact hSubEq 74 0 1 (by decide) (by decide) 36 (by decide) (by simp [prefixSum])
        (topGlue_poSigs_s1 3 (by decide))
        (AgreeOnField.bit (hAgree 0 ⟨1, by decide⟩ (hDep 0 ⟨1, by decide⟩ 1 ⟨3, by decide⟩
          (by simp))) (by decide : 1 < 34))
    · change 4 ≤ i.val ∧ i.val < 36 at hiCont
      have hSig : topGlueElab.poSigs[34 + 37 + i.val]'(by rw [topGlue_nOut]; omega) =
          .net (33 + i.val) := by
        simpa [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega,
          show i.val ≠ 3 by omega, show i.val ≠ 36 by omega] using
          topGlue_poSigs_s1 i.val (by change i.val < 37; omega)
      have hSub := AgreeOnField.get
        (hAgree 0 ⟨2, by decide⟩ (hDep 0 ⟨2, by decide⟩ 1 ⟨4, by decide⟩ (by simp)))
        ⟨i.val - 2, by change i.val - 2 < 34; omega⟩
        (by change 2 ≤ i.val - 2; omega) (by change i.val - 2 < 2 + 32; omega)
      exact hSubEq (34 + 37 + i.val) 0 (i.val - 2) (by omega) (by change i.val - 2 < 34; omega)
        (33 + i.val) (by omega) (by simp [prefixSum]; omega) hSig hSub
    · rw [fin_span_bit hiCont]
      exact hSubEq 107 2 0 (by decide) (by decide) 103 (by decide) (by simp [prefixSum])
        (topGlue_poSigs_s1 36 (by decide))
        (AgreeOnField.bit (hAgree 2 ⟨0, by decide⟩ (hDep 2 ⟨0, by decide⟩ 1 ⟨5, by decide⟩
          (by simp))) (by decide : 0 < 34))
  · rcases f' with ⟨_ | _ | _ | _ | k, hf'⟩ <;> try (exfalso; change k + 4 < 4 at hf'; omega)
    · rw [fin_span_bit hiCont]
      exact hTopEq 108 0 (by decide) (by decide) (topGlue_poSigs_s2 0 (by decide))
    · rw [fin_span_bit hiCont]
      exact hSubEq 109 1 1 (by decide) (by decide) 70 (by decide) (by simp [prefixSum])
        (topGlue_poSigs_s2 1 (by decide))
        (AgreeOnField.bit (hAgree 1 ⟨1, by decide⟩ (hDep 1 ⟨1, by decide⟩ 2 ⟨1, by decide⟩
          (by simp))) (by decide : 1 < 34))
    · change 2 ≤ i.val ∧ i.val < 34 at hiCont
      have hSig : topGlueElab.poSigs[34 + (37 + 37) + i.val]'(by rw [topGlue_nOut]; omega) =
          .net (69 + i.val) := by
        simpa [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 34 by omega] using
          topGlue_poSigs_s2 i.val (by change i.val < 35; omega)
      have hSub := AgreeOnField.get
        (hAgree 1 ⟨2, by decide⟩ (hDep 1 ⟨2, by decide⟩ 2 ⟨2, by decide⟩ (by simp)))
        ⟨i.val, by change i.val < 34; omega⟩
        (by change 2 ≤ i.val; omega) (by change i.val < 2 + 32; omega)
      exact hSubEq (34 + (37 + 37) + i.val) 1 i.val (by omega) (by change i.val < 34; omega)
        (69 + i.val) (by omega) (by simp [prefixSum]) hSig hSub
    · rw [fin_span_bit hiCont]
      exact hTopEq 142 34 (by decide) (by decide) (topGlue_poSigs_s2 34 (by decide))

private def hierSubs (gold : Bool) : Fin 3 → SeqCircuit
  | ⟨0, _⟩ => if gold then laneGoldCirc else laneImplCirc
  | ⟨1, _⟩ => if gold then laneGoldCirc else laneImplCirc
  | ⟨2, _⟩ => if gold then routerGoldCirc else routerImplCirc

private def mkTestHierSpec (gold : Bool) : FieldHierSpec 3 hierIfaces :=
  FieldHierSpec.ofEdges hierInLayouts hierOutLayouts topGlueCirc (hierSubs gold)
    (fun s => by rcases fin3_cases s with rfl | rfl | rfl <;> cases gold <;> rfl)
    (fun s => by rcases fin3_cases s with rfl | rfl | rfl <;> cases gold <;> rfl)
    (if gold then goldFieldEdges else implFieldEdges) hierFieldRanks
    (fun s => by
      rcases fin3_cases s with rfl | rfl | rfl
      · cases gold <;> first | exact laneImpl_respects | exact laneGold_respects
      · dsimp only [hierSubs, hierInLayouts, hierOutLayouts]; rw [lane_subDep_1_eq_0 gold]
        cases gold <;> first | exact laneImpl_respects | exact laneGold_respects
      · cases gold <;> first | exact routerImpl_respects | exact routerGold_respects)
    (topGlue_respects _ (by cases gold <;> first | exact Or.inr rfl | exact Or.inl rfl))

private def goldSpec : FieldHierSpec 3 hierIfaces := mkTestHierSpec true
private def implSpec : FieldHierSpec 3 hierIfaces := mkTestHierSpec false
private theorem spec_sub_nReg (gold : Bool) (s : Fin 3) :
    ((mkTestHierSpec gold).subs s).nReg = 33 := by
  rcases fin3_cases s with rfl | rfl | rfl <;> cases gold <;> rfl
theorem goldSpec_fieldAcyclic_rfl : checkFieldAcyclic goldSpec.edges goldSpec.ranks = true := rfl
theorem implSpec_fieldAcyclic_rfl : checkFieldAcyclic implSpec.edges implSpec.ranks = true := rfl
theorem goldSpec_portAcyclic :
    PortAcyclic (liftSubDep goldSpec.inLayouts goldSpec.outLayouts goldSpec.fieldDep.subDep)
      (liftGlueDep goldSpec.inLayouts goldSpec.outLayouts goldSpec.fieldDep.glueDep)
      (liftRank goldSpec.inLayouts goldSpec.outLayouts
        (FieldRank.ofArray (fun s => (goldSpec.inLayouts s).fields.size)
          (fun s => (goldSpec.outLayouts s).fields.size) goldSpec.ranks)) :=
  lowerHier_fieldAcyclic_sound goldSpec goldSpec_fieldAcyclic_rfl

private theorem glue_step_miter_id (g : GlueCircuit 3 hierIfaces) (hReg0 : g.nReg = 0)
    (extraAssume : (s : Fin 3) → Bits (hierIfaces s).nIn → Prop)
    (hExtra : ∀ s inp gSt subOut, extraAssume s (g.subInFn inp gSt subOut s)) :
    GlueStepMiterHolds g g rfl rfl (fun _ _ => True) (fun _ _ => True) extraAssume := by
  intro inp gSt gStI subOut inpI _ _ _ _
  have hInEq : inpI = inp := funext fun _ => congrArg inp (Fin.ext rfl)
  have hgSt : gStI = gSt := funext fun i => Fin.elim0 (Fin.cast hReg0 i)
  rw [hInEq, hgSt]
  exact ⟨by simp only [Bits.cast_rfl], trivial, trivial, fun s => ⟨rfl, hExtra s inp gSt subOut⟩⟩

private abbrev TestHierTraceEquiv : Prop :=
  TraceEquiv (composeCircuit (goldSpec.toHierSystem goldSpec_fieldAcyclic_rfl))
    (composeCircuit (implSpec.toHierSystem implSpec_fieldAcyclic_rfl)) rfl rfl
    (fun stG stI =>
      ProdStateRel (goldSpec.toHierSystem goldSpec_fieldAcyclic_rfl)
        (implSpec.toHierSystem implSpec_fieldAcyclic_rfl) (fun _ _ => True)
        (fun s stGs stIs => (RegCorr.id 33).Rel
          (Bits.cast (spec_sub_nReg true s) stGs)
          (Bits.cast (spec_sub_nReg false s) stIs)) stG stI ∧
      ProdStateRel (goldSpec.toHierSystem goldSpec_fieldAcyclic_rfl)
        (implSpec.toHierSystem implSpec_fieldAcyclic_rfl) (fun _ _ => True)
        (fun _ _ _ => True) stG stI)

/-- End-to-end hierarchical equivalence via `lowerHier_reuse_traceEquiv`
(`compose_reuse_identical_of_fieldAcyclic`), verifying `lane_node` ONCE for slots `0` and `1`
and `hs_router` for slot `2`, with `test_en = 1'b0` discharged automatically by the glue. -/
theorem hier_reuse_traceEquiv : TestHierTraceEquiv := by
  let corePins : List (Fin 37 × Bool) := [(⟨1, by decide⟩, false)]
  have hRe := lowerHier_reuse_traceEquiv (nRep := 2) (nOther := 1) goldSpec implSpec
    goldSpec_fieldAcyclic_rfl implSpec_fieldAcyclic_rfl rfl rfl ⟨37, 34⟩ laneGoldCirc laneImplCirc
    rfl rfl rfl rfl
    (fun s hs => by rcases fin3_cases s with rfl | rfl | rfl <;> simp at hs <;> rfl)
    (fun s hs => by rcases fin3_cases s with rfl | rfl | rfl <;> simp at hs <;> rfl)
    (fun s hs => by rcases fin3_cases s with rfl | rfl | rfl <;> simp at hs <;> rfl)
    (RegCorr.id 33).Rel (fun _ _ => True) corePins (fun _ => True) lane_step_miter
    (fun _ _ hC _ => by simpa [ConstPinsAssume, corePins, Bits.cast_apply] using hC)
    (fun _ _ _ _ => trivial) (fun _ _ => True) (fun _ _ => True)
    (fun s stGs stIs => (RegCorr.id 33).Rel
      (Bits.cast (spec_sub_nReg true s) stGs) (Bits.cast (spec_sub_nReg false s) stIs))
    (fun _ _ _ => True) (fun _ => []) (fun _ _ => True)
    (fun s hs => by rcases fin3_cases s with rfl | rfl | rfl <;>
        first | exact False.elim (hs (by decide)) | exact router_step_miter)
    (fun s _ _ _ _ _ => by rcases fin3_cases s with rfl | rfl | rfl <;>
        dsimp [goldSpec, mkTestHierSpec, hierSubs] <;> trivial)
    (fun s _ _ _ _ _ => by rcases fin3_cases s with rfl | rfl | rfl <;>
        dsimp [implSpec, mkTestHierSpec, hierSubs] <;> trivial)
    (fun s inp gSt subOut => (topGlue_subIn_constPins s inp gSt subOut).1)
    (glue_step_miter_id topGlueCirc rfl _ (fun _ _ _ _ => by split <;> trivial))
  intro sG0 sI0 hInitG hInitI hRel tr trI hAG hAI t
  refine hRe sG0 sI0 hInitG hInitI
    ⟨?_, ⟨trivial, fun s => by by_cases hs : s.val < 2 <;> simp [hs]⟩⟩ tr hAG hAI t
  rcases hRel.1 with ⟨hRg, hRs⟩; refine ⟨hRg, fun s => ?_⟩
  have hS := hRs s; dsimp only at hS ⊢
  by_cases hs : s.val < 2
  · simp only [hs, ↓reduceDIte]; rw [RegCorr.id_rel] at hS ⊢
    funext i; have hi := congrFun hS i; dsimp only [Bits.cast] at hi ⊢
    exact (congrArg _ (Fin.ext rfl)).trans (hi.trans (congrArg _ (Fin.ext rfl)))
  · simp only [hs, ↓reduceDIte]; exact hS

/-- Second end-to-end hierarchical equivalence via `lowerHier_traceEquiv`
(`compose_equiv_of_fieldAcyclic`), discharging full per-slot constant-tied pins
`(test_en = 1'b0, cfg_id = 1'b0/1'b1)`. -/
theorem hier_compose_traceEquiv : TestHierTraceEquiv := by
  refine lowerHier_traceEquiv goldSpec implSpec goldSpec_fieldAcyclic_rfl implSpec_fieldAcyclic_rfl
    rfl rfl (fun _ _ => True) (fun _ _ => True)
    (fun s stGs stIs => (RegCorr.id 33).Rel
      (Bits.cast (spec_sub_nReg true s) stGs) (Bits.cast (spec_sub_nReg false s) stIs))
    (fun _ _ _ => True) slotConstPinsFn (fun _ _ => True)
    (fun s inp gSt subOut => (topGlue_subIn_constPins s inp gSt subOut).2)
    (glue_step_miter_id topGlueCirc rfl _ (fun _ _ _ _ => trivial))
    (fun s => by rcases fin3_cases s with rfl | rfl | rfl <;>
        first | exact lane_step_miter | exact router_step_miter)
    (fun s inp' stG hC _ => by
      rcases fin3_cases s with rfl | rfl | rfl <;> try trivial
      · simp [slotConstPinsFn, ConstPinsAssume] at hC; exact hC.1
      · simp [slotConstPinsFn, ConstPinsAssume] at hC; exact hC.1)
    (fun s _ _ _ _ => by rcases fin3_cases s with rfl | rfl | rfl <;>
        dsimp [implSpec, mkTestHierSpec, hierSubs] <;> trivial)

/-! ## 4. Non-Vacuous Multi-Cycle Execution & Axiom Audit -/

private def mkFrame (v : Bool) (w : UInt32) (rdy : Bool) : Bits 35 := fun i =>
  if i.val == 0 then false else if i.val == 1 then v
  else if i.val == 34 then rdy else ((w >>> (33 - i.val).toUInt32) &&& 1) == 1
private def simInputs : List (Bits 35) :=
  [ mkFrame true  0xA5A5_1234 true, mkFrame true  0x8000_0001 false
  , mkFrame false 0xDEAD_BEEF true, mkFrame true  0x0000_00FF true ]
private def evalSlotAig (aig : Aig) (oL nL : Array UInt32) (nIn _nReg : Nat)
    (inp st : Array Bool) : Array Bool × Array Bool :=
  let init := Array.ofFn (n := aig.A + 1) fun i => if i.val == 0 then false
    else if i.val - 1 < nIn then inp.getD (i.val - 1) false else st.getD (i.val - 1 - nIn) false
  let vals := aig.nodes.foldl Aig.stepVal init
  (oL.map (Aig.evalLitIn vals), nL.map (Aig.evalLitIn vals))
private def stepAigHier (h : LoweredHier) (inps : List (Bits 35)) : List (List Bool) :=
  if hk : h.k = 3 then
    let s0 : Fin h.k := ⟨0, by omega⟩; let s1 : Fin h.k := ⟨1, by omega⟩
    let s2 : Fin h.k := ⟨2, by omega⟩
    let evalG (inp : Bits 35) (o0 o1 o2 : Array Bool) : Array Bool :=
      let gIn := Array.ofFn (n := h.glueElab.piIds.size) fun i => let p := i.val
        if hp : p < 35 then inp ⟨p, hp⟩ else if p < 69 then o0.getD (p - 35) false
        else if p < 103 then o1.getD (p - 69) false else o2.getD (p - 103) false
      (evalSlotAig h.glueAig h.glueOutLits h.glueNextLits h.glueElab.piIds.size 0 gIn #[]).1
    let evalS (s : Fin h.k) (gOut : Array Bool) (off nIn : Nat) (st : Array Bool) :=
      evalSlotAig (h.subAigs s) (h.subOutLits s) (h.subNextLits s) nIn (h.subElabs s).flops.size
        (Array.ofFn (n := nIn) fun i => gOut.getD (off + i.val) false) st
    let rec go (st0 st1 st2 : Array Bool) : List (Bits 35) → List (List Bool)
      | [] => []
      | inp :: rest => let z := Array.replicate 34 false
        let (o0a, _) := evalS s0 (evalG inp z z z) 34 37 st0
        let (o1a, _) := evalS s1 (evalG inp o0a z z) 71 37 st1
        let (o2, n2) := evalS s2 (evalG inp o0a o1a z) 108 35 st2
        let (o1, n1) := evalS s1 (evalG inp o0a o1a o2) 71 37 st1
        let (o0, n0) := evalS s0 (evalG inp o0a o1 o2) 34 37 st0
        (List.range 34).map ((evalG inp o0 o1 o2).getD · false) :: go n0 n1 n2 rest
    let z33 := Array.replicate 33 false; go z33 z33 z33 inps
  else []

#guard
  let trG := stepAigHier goldHier simInputs; let trI := stepAigHier implHier simInputs
  let w2B (w : UInt32) : List Bool :=
    (List.range 32).map fun k => ((w >>> (31 - k).toUInt32) &&& 1) == 1
  (trG == trI) && (trG[0]? == some (true :: false :: List.replicate 31 false ++ [true])) &&
  (trG[2]? == some (true :: true :: w2B 0xA5A5_1235)) &&
  (trG[3]? == some (true :: true :: w2B 0x8000_0000))

end

#assert_std3 gold_fieldAcyclic_rfl
#assert_std3 impl_fieldAcyclic_rfl
#assert_std3 goldSpec_fieldAcyclic_rfl
#assert_std3 goldSpec_portAcyclic
#assert_std3 gold_portAcyclic
#assert_std3 hier_reuse_traceEquiv
#assert_std3 hier_compose_traceEquiv
#assert_std3 lowerHier_fieldAcyclic_sound
#assert_std3 lowerHier_traceEquiv
#assert_std3 lowerHier_reuse_traceEquiv

end LeanQbeTest.T.CecNetlistHierTest
