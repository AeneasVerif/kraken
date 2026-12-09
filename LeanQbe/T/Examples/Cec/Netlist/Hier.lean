/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.Compose
public import LeanQbe.T.Examples.Cec.Seq.FieldCompose
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.Lower

/-!
# Multi-Module Hierarchical Structural Verilog Bridge (`Cec.Netlist.Hier`)

General-purpose multi-module structural Verilog elaboration and hierarchical equivalence
composition bridge connecting `Cec.Netlist` (`Syntax`, `Parser`, `Cells`, `ClockTrace`,
`Lower`) directly to `Cec.Seq.Compose` and `Cec.Seq.FieldCompose`:

- **Multi-Module Parser (`parseDesign`):** iterates `Netlist.Parser` across all
  `module ... endmodule` definitions in a structural Verilog source string, distinguishing
  leaf primitive cells (present in `CellLib`) from hierarchical submodule instances
  (present in the design's module map).
- **Automatic `PortLayout` Extraction (`modulePortLayout`):** maps each module's declared
  scalar and `[msb:lsb]` vector ports directly into validated `FieldCompose.PortLayout`s
  via `PortLayout.ofWidths` with positive-width proofs.
- **Automatic AIG Field-Dependency Extraction & Soundness:** computes per-field
  combinational dependency masks directly from each module's and top-level glue's lowered
  AIG, proving `RespectsFieldOutDeps` and `RespectsFieldGlueDeps` automatically.
- **Hierarchical Lowering (`lowerElabHier`, `lowerHierDesign`) & Composition Theorems:**
  lowers a top-level glue module + child submodule instances into `FieldCompose.FieldHierSpec`
  and `Compose.HierSystem`, extracts constant-tied input pins (`1'b0`/`1'b1`) as leaf
  assumptions automatically discharged by the glue, and proves `lowerHier_fieldAcyclic_sound`,
  `lowerHier_traceEquiv`, and `lowerHier_reuse_traceEquiv` (`0` sorry, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.Hier

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. Multi-Module Structural Verilog Parser & Instance Classification -/

/-- Classified instance inside a structural Verilog module: either a leaf primitive
cell in `CellLib` or a hierarchical submodule instance present in the design. -/
inductive HierInst where
  | leaf (inst : CellInst) (kind : CellKind)
  | submod (inst : CellInst)
  deriving Repr, Inhabited

/-- Parsed structural Verilog module with instances partitioned into leaf primitive cells
(`leafInsts`) and hierarchical submodule instances (`subInsts`). -/
structure NetModule where
  raw : NetlistModule
  leafInsts : List CellInst
  subInsts : List CellInst
  classifiedInsts : List HierInst
  deriving Repr, Inhabited

namespace NetModule

/-- Module name. -/
def name (m : NetModule) : String := m.raw.name

/-- View the module retaining only leaf primitive cell instances. -/
def toLeafModule (m : NetModule) : NetlistModule :=
  { m.raw with insts := m.leafInsts }

end NetModule

namespace Detail

def classifyModuleInsts (modNames : Std.HashSet String) (lib : CellLib)
    (m : NetlistModule) : Except String NetModule := do
  let mut leaves : Array CellInst := #[]
  let mut subs : Array CellInst := #[]
  let mut classified : Array HierInst := #[]
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | some k =>
      leaves := leaves.push inst
      classified := classified.push (.leaf inst k)
    | none =>
      if modNames.contains inst.cellType then
        if inst.cellType == m.name then
          .error s!"direct recursive instantiation of `{m.name}` on `{inst.instName}`"
        else
          subs := subs.push inst
          classified := classified.push (.submod inst)
      else
        .error s!"unknown cell or submodule `{inst.cellType}` in `{m.name}` (`{inst.instName}`)"
  .ok
    { raw := m
    , leafInsts := leaves.toList
    , subInsts := subs.toList
    , classifiedInsts := classified.toList }

end Detail

/-- Parse a multi-module structural Verilog source string against a custom `CellLib`,
classifying every instantiation as either a leaf cell in `lib` or a submodule in the design
in linear `O(N)` time. -/
def parseDesignWithLib (lib : CellLib) (src : String) :
    Except String (Array NetModule) := do
  let design ← Netlist.parseDesign src
  let mut modNames : Std.HashSet String := {}
  for m in design.modules do
    if modNames.contains m.name then .error s!"duplicate module definition `{m.name}`"
    modNames := modNames.insert m.name
  let mut out : Array NetModule := Array.mkEmpty design.modules.length
  for m in design.modules do out := out.push (← Detail.classifyModuleInsts modNames lib m)
  .ok out

/-- Parse a multi-module structural Verilog source string using `genericCellLib`. -/
def parseDesign (src : String) : Except String (Array NetModule) :=
  parseDesignWithLib genericCellLib src

/-- Look up a `NetModule` by name in a parsed design array. -/
def findNetModule? (mods : Array NetModule) (name : String) : Option NetModule :=
  mods.find? (fun m => m.raw.name == name)

/-! ## 2. Automatic `PortLayout` Extraction (`modulePortLayout`) -/

/-- Every declared scalar or `[msb:lsb]` vector net has strictly positive bit width. -/
theorem netDecl_width_pos (d : NetDecl) : 0 < d.width := by
  unfold NetDecl.width; cases d.range with
  | none => decide
  | some r => by_cases h : r.lsb ≤ r.msb <;> simp [BitRange.width, h] <;> omega

/-- Every bit-width list extracted from net declarations consists of positive widths. -/
theorem widths_pos_of_decls (ds : List NetDecl) : ∀ w ∈ ds.map (·.width), 0 < w := by
  intro w hw; rcases List.mem_map.mp hw with ⟨d, _, rfl⟩; exact netDecl_width_pos d

/-- Number of expanded bit indices of a `NetDecl` equals its `width`. -/
theorem netDecl_indices_length (d : NetDecl) : d.indices.length = d.width := by
  unfold NetDecl.indices NetDecl.width; cases d.range with
  | none => rfl
  | some r => by_cases h : r.lsb ≤ r.msb <;> simp [BitRange.indices, BitRange.width, h]

/-- Validated input and output `PortLayout`s extracted from a module's declared scalar and
bus (`[msb:lsb]`) ports. -/
structure ModulePortLayout where
  moduleName : String
  inDecls : List NetDecl
  outDecls : List NetDecl
  inLayout : PortLayout (inDecls.map (·.width)).sum
  outLayout : PortLayout (outDecls.map (·.width)).sum

namespace ModulePortLayout

/-- Bit-level `BlackboxIface` matching `inLayout` and `outLayout`. -/
def iface (pl : ModulePortLayout) : BlackboxIface :=
  ⟨(pl.inDecls.map (·.width)).sum, (pl.outDecls.map (·.width)).sum⟩

/-- Look up the input field index corresponding to declared input port `portName`. -/
def inFieldIndex? (pl : ModulePortLayout) (portName : String) :
    Option (Fin pl.inLayout.fields.size) :=
  (List.finRange pl.inLayout.fields.size).find? fun f =>
    match pl.inDecls[f.val]? with
    | some d => d.name == portName
    | none => false

/-- Look up the output field index corresponding to declared output port `portName`. -/
def outFieldIndex? (pl : ModulePortLayout) (portName : String) :
    Option (Fin pl.outLayout.fields.size) :=
  (List.finRange pl.outLayout.fields.size).find? fun g =>
    match pl.outDecls[g.val]? with
    | some d => d.name == portName
    | none => false

end ModulePortLayout

namespace Detail

def checkNoDupStrings (label modName : String) :
    List String → List String → Except String Unit
  | _, [] => .ok ()
  | seen, p :: rest =>
    if seen.contains p then
      .error s!"duplicate {label} `{p}` in module `{modName}`"
    else
      checkNoDupStrings label modName (p :: seen) rest

def checkDeclsPureAux (modName : String) (ports : List String)
    (seenWire seenPort : List NetDecl) : List NetDecl → Except String Unit
  | [] => .ok ()
  | d :: rest =>
    match d.dir with
    | none =>
      if seenWire.any (fun w => w.name == d.name) then
        .error s!"duplicate wire declaration `{d.name}` in module `{modName}`"
      else
        match seenPort.find? (fun p => p.name == d.name) with
        | some dp =>
          if dp.range != d.range then
            .error s!"conflicting declaration width/range for `{d.name}` in module `{modName}`"
          else
            checkDeclsPureAux modName ports (d :: seenWire) seenPort rest
        | none =>
          checkDeclsPureAux modName ports (d :: seenWire) seenPort rest
    | some _ =>
      if !ports.isEmpty && !ports.contains d.name then
        .error s!"port declaration `{d.name}` is missing from module `{modName}` header"
      else if seenPort.any (fun p => p.name == d.name) then
        .error s!"duplicate or conflicting port declaration `{d.name}` in module `{modName}`"
      else
        match seenWire.find? (fun w => w.name == d.name) with
        | some dw =>
          if dw.range != d.range then
            .error s!"conflicting declaration width/range for `{d.name}` in module `{modName}`"
          else
            checkDeclsPureAux modName ports seenWire (d :: seenPort) rest
        | none =>
          checkDeclsPureAux modName ports seenWire (d :: seenPort) rest

def validateModuleDeclsPure (m : NetlistModule) : Except String Unit := do
  checkNoDupStrings "port" m.name [] m.ports
  checkDeclsPureAux m.name m.ports [] [] m.decls

def collectPortDeclsAux (m : NetlistModule) :
    List String → List NetDecl → List NetDecl →
      Except String (List NetDecl × List NetDecl)
  | [], insRev, outsRev => .ok (insRev.reverse, outsRev.reverse)
  | pName :: rest, insRev, outsRev =>
    match m.findDecl? pName with
    | none => .error s!"port `{pName}` in header has no direction declaration"
    | some d =>
      match d.dir with
      | none => .error s!"port `{pName}` lacks input/output direction"
      | some .inout => .error s!"inout port `{pName}` is not supported in 2-valued lowering"
      | some .input => collectPortDeclsAux m rest (d :: insRev) outsRev
      | some .output => collectPortDeclsAux m rest insRev (d :: outsRev)

end Detail

/-- Extract ordered input and output port declarations from a `NetlistModule` without
`HashMap` (kernel-reducible). -/
def extractPortDecls (m : NetlistModule) : Except String (List NetDecl × List NetDecl) := do
  Detail.validateModuleDeclsPure m
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else
      m.ports
  Detail.collectPortDeclsAux m portNames [] []

/-- Linear `O(P + D)` `HashMap`-backed port declaration extraction for large modules. -/
def extractPortDeclsFast (m : NetlistModule) : Except String (List NetDecl × List NetDecl) := do
  let decls ← validateModuleDecls m
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else
      m.ports
  let mut ins : Array NetDecl := #[]
  let mut outs : Array NetDecl := #[]
  for pName in portNames do
    match decls.get? pName with
    | none => .error s!"port `{pName}` in header has no direction declaration"
    | some d =>
      match d.dir with
      | none => .error s!"port `{pName}` lacks input/output direction"
      | some .inout => .error s!"inout port `{pName}` is not supported in 2-valued lowering"
      | some .input => ins := ins.push d
      | some .output => outs := outs.push d
  .ok (ins.toList, outs.toList)

/-- Automatically turn a module's declared scalar and `[msb:lsb]` bus ports into validated
`FieldCompose.PortLayout`s via `PortLayout.ofWidths`. -/
def modulePortLayout (m : NetlistModule) : Except String ModulePortLayout :=
  match extractPortDecls m with
  | .error e => .error e
  | .ok (ins, outs) =>
    .ok
      { moduleName := m.name
      , inDecls := ins
      , outDecls := outs
      , inLayout := PortLayout.ofWidths (ins.map (·.width)) (widths_pos_of_decls ins)
      , outLayout := PortLayout.ofWidths (outs.map (·.width)) (widths_pos_of_decls outs) }

/-- Linear `O(P + D)` `HashMap`-backed `ModulePortLayout` extraction for large modules. -/
def modulePortLayoutFast (m : NetlistModule) : Except String ModulePortLayout :=
  match extractPortDeclsFast m with
  | .error e => .error e
  | .ok (ins, outs) =>
    .ok
      { moduleName := m.name
      , inDecls := ins
      , outDecls := outs
      , inLayout := PortLayout.ofWidths (ins.map (·.width)) (widths_pos_of_decls ins)
      , outLayout := PortLayout.ofWidths (outs.map (·.width)) (widths_pos_of_decls outs) }

/-- Convenience wrapper extracting `ModulePortLayout` from a classified `NetModule`. -/
def NetModule.portLayout (m : NetModule) : Except String ModulePortLayout :=
  modulePortLayout m.raw

/-! ## 3. AIG Per-Field Dependency Extraction & Soundness -/

/-- Bitwise subset relation on `Nat` bitmasks. -/
def SubsetMask (a b : Nat) : Prop :=
  ∀ f : Nat, a.testBit f = true → b.testBit f = true

theorem subsetMask_refl (a : Nat) : SubsetMask a a := fun _ h => h

theorem subsetMask_lor_left {a b m : Nat} (h : SubsetMask (a ||| b) m) : SubsetMask a m :=
  fun f hf => h f (by simp [Nat.testBit_or, hf])

theorem subsetMask_lor_right {a b m : Nat} (h : SubsetMask (a ||| b) m) : SubsetMask b m :=
  fun f hf => h f (by simp [Nat.testBit_or, hf])

theorem subsetMask_lor_mono_left (a b : Nat) : SubsetMask a (a ||| b) :=
  fun f hf => by simp [Nat.testBit_or, hf]

theorem subsetMask_lor_mono_right (a b : Nat) : SubsetMask b (a ||| b) :=
  fun f hf => by simp [Nat.testBit_or, hf]

theorem subsetMask_trans {a b c : Nat} (h1 : SubsetMask a b) (h2 : SubsetMask b c) :
    SubsetMask a c :=
  fun f hf => h2 f (h1 f hf)

theorem subsetMask_shiftLeft_one {f0 m : Nat} (h : SubsetMask (1 <<< f0) m) :
    m.testBit f0 = true :=
  h f0 (by rw [Nat.testBit_shiftLeft]; simp)

/-- Initial node bitmask array of length `A + 1` assigning `1 <<< fId` to tracked atoms. -/
def initMasks (A : Nat) (atomField : Nat → Option Nat) : Array Nat :=
  Array.ofFn (n := A + 1) fun i =>
    if i.val == 0 then 0
    else match atomField i.val with
      | some fId => 1 <<< fId
      | none => 0

/-- One bottom-up propagation step computing the union of operand field masks for an AND gate. -/
def maskStep (acc : Array Nat) (gate : UInt32 × UInt32) : Array Nat :=
  let m1 := acc.getD (gate.1 >>> 1).toNat 0
  let m2 := acc.getD (gate.2 >>> 1).toNat 0
  acc.push (m1 ||| m2)

/-- Compute a bitmask of tracked input fields reaching every AIG node `0 .. g.A + g.nodes.size`. -/
def computeAigFieldMasks (g : Aig) (atomField : Nat → Option Nat) : Array Nat :=
  g.nodes.foldl maskStep (initMasks g.A atomField)

private theorem foldl_maskStep_size (gs : List (UInt32 × UInt32)) (acc : Array Nat) :
    (gs.foldl maskStep acc).size = acc.size + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, maskStep, Array.size_push]
    omega

private theorem foldl_maskStep_getElem_lt (gs : List (UInt32 × UInt32)) (acc : Array Nat)
    {n : Nat} (hn : n < acc.size) :
    (gs.foldl maskStep acc)[n]'(by rw [foldl_maskStep_size]; omega) = acc[n]'hn := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hn' : n < (maskStep acc g).size := by simp [maskStep]; omega
    rw [ih (maskStep acc g) hn']
    simp [maskStep, Array.getElem_push, hn]

private theorem foldl_maskStep_getD_lt (gs : List (UInt32 × UInt32)) (acc : Array Nat)
    {n : Nat} (hn : n < acc.size) :
    (gs.foldl maskStep acc).getD n 0 = acc.getD n 0 := by
  have h1 : n < (gs.foldl maskStep acc).size := by rw [foldl_maskStep_size]; omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
    Array.getElem?_eq_getElem hn, Option.getD_some]
  exact foldl_maskStep_getElem_lt gs acc hn

private theorem foldl_maskStep_gate (gs : List (UInt32 × UInt32)) (acc : Array Nat)
    (hwf : ∀ i (_hi : i < gs.length),
      (gs[i].1 >>> 1).toNat < acc.size + i ∧ (gs[i].2 >>> 1).toNat < acc.size + i)
    {i : Nat} (hi : i < gs.length) :
    (gs.foldl maskStep acc).getD (acc.size + i) 0 =
      (gs.foldl maskStep acc).getD (gs[i].1 >>> 1).toNat 0 |||
      (gs.foldl maskStep acc).getD (gs[i].2 >>> 1).toNat 0 := by
  induction gs generalizing acc i with
  | nil => simp at hi
  | cons g0 gs ih =>
    simp only [List.foldl_cons]
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hsz : acc.size < (maskStep acc g0).size := by simp [maskStep]
      have h1lt : (g0.1 >>> 1).toNat < (maskStep acc g0).size := by
        simp only [maskStep, Array.size_push]; omega
      have h2lt : (g0.2 >>> 1).toNat < (maskStep acc g0).size := by
        simp only [maskStep, Array.size_push]; omega
      rw [foldl_maskStep_getD_lt gs (maskStep acc g0) hsz,
        foldl_maskStep_getD_lt gs (maskStep acc g0) h1lt,
        foldl_maskStep_getD_lt gs (maskStep acc g0) h2lt]
      have hPush : (maskStep acc g0).getD acc.size 0 =
          acc.getD (g0.1 >>> 1).toNat 0 ||| acc.getD (g0.2 >>> 1).toNat 0 := by
        simp [maskStep, Array.getD_eq_getD_getElem?]
      have hL : (maskStep acc g0).getD (g0.1 >>> 1).toNat 0 =
          acc.getD (g0.1 >>> 1).toNat 0 := by
        conv => lhs; unfold maskStep
        have hlt : (g0.1 >>> 1).toNat < (acc.push (acc.getD (g0.1 >>> 1).toNat 0 |||
            acc.getD (g0.2 >>> 1).toNat 0)).size := by
          rw [Array.size_push]; omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
          Array.getElem_push_lt h0.1, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem h0.1, Option.getD_some]
      have hR : (maskStep acc g0).getD (g0.2 >>> 1).toNat 0 =
          acc.getD (g0.2 >>> 1).toNat 0 := by
        conv => lhs; unfold maskStep
        have hlt : (g0.2 >>> 1).toNat < (acc.push (acc.getD (g0.1 >>> 1).toNat 0 |||
            acc.getD (g0.2 >>> 1).toNat 0)).size := by
          rw [Array.size_push]; omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
          Array.getElem_push_lt h0.2, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem h0.2, Option.getD_some]
      rw [hPush, hL, hR]
    | succ i' =>
      have hi' : i' < gs.length := by simpa using hi
      have hwf' : ∀ k (_hk : k < gs.length),
          (gs[k].1 >>> 1).toNat < (maskStep acc g0).size + k ∧
          (gs[k].2 >>> 1).toNat < (maskStep acc g0).size + k := by
        intro k hk
        have hPrev := hwf (k + 1) (by simp; omega)
        have hMaskSz : (maskStep acc g0).size = acc.size + 1 := by simp [maskStep]
        rw [hMaskSz]
        have hEq : acc.size + 1 + k = acc.size + (k + 1) := by omega
        rw [hEq]
        exact hPrev
      have ihRes := ih (maskStep acc g0) hwf' hi'
      have hIdx : (maskStep acc g0).size + i' = acc.size + (i' + 1) := by
        simp [maskStep]; omega
      rw [hIdx] at ihRes
      simpa using ihRes

theorem computeAigFieldMasks_atom (g : Aig) (atomField : Nat → Option Nat)
    {a : Nat} (ha1 : 1 ≤ a) (ha2 : a ≤ g.A) :
    (computeAigFieldMasks g atomField).getD a 0 =
      match atomField a with
      | some fId => 1 <<< fId
      | none => 0 := by
  unfold computeAigFieldMasks
  rw [← Array.foldl_toList]
  have haInit : a < (initMasks g.A atomField).size := by simp [initMasks]; omega
  rw [foldl_maskStep_getD_lt g.nodes.toList (initMasks g.A atomField) haInit]
  have hne : (a == 0) = false := beq_false_of_ne (by omega : a ≠ 0)
  have hOfFn : a < (Array.ofFn (n := g.A + 1) fun i =>
      if i.val == 0 then 0
      else match atomField i.val with | some fId => 1 <<< fId | none => 0).size := by
    simp; omega
  unfold initMasks
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hOfFn, Option.getD_some,
    Array.getElem_ofFn]
  simp [hne]

theorem computeAigFieldMasks_gate {g : Aig} (hwf : g.Wf) (atomField : Nat → Option Nat)
    {i : Nat} (hi : i < g.nodes.size) :
    (computeAigFieldMasks g atomField).getD (g.A + 1 + i) 0 =
      (computeAigFieldMasks g atomField).getD (g.nodes[i].1 >>> 1).toNat 0 |||
      (computeAigFieldMasks g atomField).getD (g.nodes[i].2 >>> 1).toNat 0 := by
  unfold computeAigFieldMasks
  rw [← Array.foldl_toList]
  have hsz : (initMasks g.A atomField).size = g.A + 1 := by simp [initMasks]
  have hwfL : ∀ k (_hk : k < g.nodes.toList.length),
      (g.nodes.toList[k].1 >>> 1).toNat < (initMasks g.A atomField).size + k ∧
      (g.nodes.toList[k].2 >>> 1).toNat < (initMasks g.A atomField).size + k := by
    intro k hk
    rw [hsz]
    exact hwf k (by simpa using hk)
  have hRes := foldl_maskStep_gate g.nodes.toList (initMasks g.A atomField) hwfL (by simpa using hi)
  rw [hsz] at hRes
  simpa using hRes

private theorem strong_nat_ind (P : Nat → Prop)
    (h : ∀ n, (∀ m < n, P m) → P n) (n : Nat) : P n := by
  have hall : ∀ k m, m ≤ k → P m := fun k => by
    induction k with
    | zero => intro m hm; exact h m (fun _ hlt => by omega)
    | succ k ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  exact hall n n (Nat.le_refl n)

/-- Core AIG Non-Interference Theorem: if `ρ₁` and `ρ₂` agree on all untracked atoms and
all tracked atoms whose field bit is set in `allowedMask`, then any AIG node whose mask is a
subset of `allowedMask` evaluates identically under `ρ₁` and `ρ₂`. -/
theorem evalNode_agree_of_mask {g : Aig} (hwf : g.Wf)
    (atomField : Nat → Option Nat) (allowedMask : Nat)
    (ρ₁ ρ₂ : Nat → Bool)
    (hAtoms : ∀ a : Nat, 1 ≤ a → a ≤ g.A →
      (match atomField a with
       | some fId => allowedMask.testBit fId = true
       | none => True) →
      ρ₁ a = ρ₂ a) :
    ∀ n : Nat,
      SubsetMask ((computeAigFieldMasks g atomField).getD n 0) allowedMask →
      g.evalNode ρ₁ n = g.evalNode ρ₂ n := by
  intro n
  induction n using strong_nat_ind with
  | h n ih =>
    intro hSub
    by_cases hn0 : n = 0
    · subst hn0; rw [Aig.evalNode_zero, Aig.evalNode_zero]
    · by_cases hnA : n ≤ g.A
      · have h1 : 1 ≤ n := by omega
        rw [Aig.evalNode_atom g ρ₁ h1 hnA, Aig.evalNode_atom g ρ₂ h1 hnA]
        apply hAtoms n h1 hnA
        have hm := computeAigFieldMasks_atom g atomField h1 hnA
        rw [hm] at hSub
        cases hAF : atomField n with
        | none => trivial
        | some fId => rw [hAF] at hSub; exact subsetMask_shiftLeft_one hSub
      · by_cases hnBound : n < g.A + 1 + g.nodes.size
        · let i := n - (g.A + 1)
          have hi : i < g.nodes.size := by omega
          have hnEq : n = g.A + 1 + i := by omega
          rw [hnEq, Aig.evalNode_gate hwf ρ₁ hi, Aig.evalNode_gate hwf ρ₂ hi]
          have hmGate := computeAigFieldMasks_gate hwf atomField hi
          rw [← hnEq] at hmGate; rw [hmGate] at hSub
          have hw1 : (g.nodes[i].1 >>> 1).toNat < n := by have := (hwf i hi).1; omega
          have hw2 : (g.nodes[i].2 >>> 1).toNat < n := by have := (hwf i hi).2; omega
          have hN1 := ih (g.nodes[i].1 >>> 1).toNat hw1 (subsetMask_lor_left hSub)
          have hN2 := ih (g.nodes[i].2 >>> 1).toNat hw2 (subsetMask_lor_right hSub)
          dsimp only [Aig.evalLit]; rw [hN1, hN2]
        · have hge : (g.evalNodes ρ₁).size ≤ n := by rw [Aig.evalNodes_size]; omega
          have hge2 : (g.evalNodes ρ₂).size ≤ n := by rw [Aig.evalNodes_size]; omega
          unfold Aig.evalNode
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_none hge, Array.getElem?_eq_none hge2]

/-- Literal-level version of `evalNode_agree_of_mask`. -/
theorem evalLit_agree_of_mask {g : Aig} (hwf : g.Wf)
    (atomField : Nat → Option Nat) (allowedMask : Nat) (ρ₁ ρ₂ : Nat → Bool)
    (hAtoms : ∀ a : Nat, 1 ≤ a → a ≤ g.A →
      (match atomField a with | some fId => allowedMask.testBit fId = true | none => True) →
      ρ₁ a = ρ₂ a)
    (lit : UInt32)
    (hSub : SubsetMask ((computeAigFieldMasks g atomField).getD (lit >>> 1).toNat 0)
      allowedMask) :
    g.evalLit ρ₁ lit = g.evalLit ρ₂ lit := by
  unfold Aig.evalLit
  rw [evalNode_agree_of_mask hwf atomField allowedMask ρ₁ ρ₂ hAtoms (lit >>> 1).toNat hSub]

private theorem foldl_lor_subsetMask (lits : Array UInt32) (nodeMasks : Array Nat)
    (start width acc : Nat) :
    ∀ k : Nat, k < width →
      SubsetMask (nodeMasks.getD ((lits.getD (start + k) 0) >>> 1).toNat 0)
        ((List.range width).foldl (fun a m =>
          a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0) acc) := by
  have hMono : ∀ (xs : List Nat) (a0 : Nat), SubsetMask a0
      (xs.foldl (fun a m =>
        a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0) a0) := by
    intro xs
    induction xs with
    | nil => intro a0; exact subsetMask_refl a0
    | cons x xs ih =>
      intro a0
      simp only [List.foldl_cons]
      exact subsetMask_trans (subsetMask_lor_mono_left _ _) (ih _)
  have hMem : ∀ (xs : List Nat) (a0 : Nat) (k : Nat), k ∈ xs →
      SubsetMask (nodeMasks.getD ((lits.getD (start + k) 0) >>> 1).toNat 0)
        (xs.foldl (fun a m =>
          a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0) a0) := by
    intro xs
    induction xs with
    | nil => intro _ _ hk; cases hk
    | cons x xs ih =>
      intro a0 k hk
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact subsetMask_trans (subsetMask_lor_mono_right _ _) (hMono xs _)
      · exact ih _ k hmem
  intro k hk
  exact hMem (List.range width) acc k (List.mem_range.mpr hk)

/-- Atom-to-field map for a submodule `nl`: primary input atoms `1 .. nIn` map to their
`ownerField` in `inLayout`, while flop `Q` atoms map to `none`. -/
def subAtomField {nIn : Nat} (inLayout : PortLayout nIn) (a : Nat) : Option Nat :=
  if h : 1 ≤ a ∧ a - 1 < nIn then
    some (ownerField inLayout ⟨a - 1, h.2⟩).val
  else
    none

/-- Compute per-output-field dependency masks from a lowered submodule AIG and `outLits`. -/
def computeSubFieldMasks {nIn nOut : Nat} (g : Aig)
    (inLayout : PortLayout nIn) (outLayout : PortLayout nOut)
    (outLits : Array UInt32) : Array Nat :=
  let nodeMasks := computeAigFieldMasks g (subAtomField inLayout)
  Array.ofFn (n := outLayout.fields.size) fun gIdx =>
    let sp := outLayout.fields[gIdx]
    (List.range sp.width).foldl (fun acc m =>
      let lit := outLits.getD (sp.offset + m) 0
      acc ||| nodeMasks.getD (lit >>> 1).toNat 0) 0

/-- Construct a `SeqCircuit` directly from an `ElabNetlist` and its lowered AIG outputs. -/
def mkElabSeqCircuit (nl : ElabNetlist) (g : Aig) (nextLits outLits : Array UInt32) :
    SeqCircuit where
  nIn := nl.piIds.size
  nOut := nl.poSigs.size
  nReg := nl.flops.size
  nextState := fun inp st i => g.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0)
  outFn := fun inp st j => g.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0)
  blackboxes := nl.blackboxes

private theorem computeSubFieldMasks_getD {nIn nOut : Nat} (g : Aig)
    (inLayout : PortLayout nIn) (outLayout : PortLayout nOut)
    (outLits : Array UInt32) (gIdx : Fin outLayout.fields.size) :
    (computeSubFieldMasks g inLayout outLayout outLits).getD gIdx.val 0 =
      (List.range outLayout.fields[gIdx].width).foldl (fun acc m =>
        acc ||| (computeAigFieldMasks g (subAtomField inLayout)).getD
          ((outLits.getD (outLayout.fields[gIdx].offset + m) 0) >>> 1).toNat 0) 0 := by
  unfold computeSubFieldMasks
  have hSz : gIdx.val < (Array.ofFn (n := outLayout.fields.size) fun gIdx =>
      let sp := outLayout.fields[gIdx]
      (List.range sp.width).foldl (fun acc m =>
        let lit := outLits.getD (sp.offset + m) 0
        acc ||| (computeAigFieldMasks g (subAtomField inLayout)).getD
          (lit >>> 1).toNat 0) 0).size := by
    simp [gIdx.isLt]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hSz, Option.getD_some,
    Array.getElem_ofFn]

/-- Automatic soundness of AIG-extracted submodule field dependencies (`RespectsFieldOutDeps`). -/
theorem subFieldMasks_respectsField {nl : ElabNetlist} {g : Aig}
    {nextLits outLits : Array UInt32}
    (hwf : g.Wf)
    {iface : BlackboxIface}
    (hIn : nl.piIds.size = iface.nIn) (hOut : nl.poSigs.size = iface.nOut)
    (inLayout : PortLayout iface.nIn) (outLayout : PortLayout iface.nOut) :
    let c := mkElabSeqCircuit nl g nextLits outLits
    let masks := computeSubFieldMasks g inLayout outLayout outLits
    RespectsFieldOutDeps c hIn hOut inLayout outLayout
      (fun gIdx fIdx => (masks.getD gIdx.val 0).testBit fIdx.val) := by
  intro c masks gIdx inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  let sp := outLayout.fields[gIdx]
  let k := j.val - sp.offset
  have hkLt : k < sp.width := by
    change sp.offset ≤ j.val ∧ j.val < sp.offset + sp.width at hjCont; omega
  have hjEq : sp.offset + k = j.val := by
    change sp.offset ≤ j.val ∧ j.val < sp.offset + sp.width at hjCont; omega
  let nodeMasks := computeAigFieldMasks g (subAtomField inLayout)
  have hSub0 := foldl_lor_subsetMask outLits nodeMasks sp.offset sp.width 0 k hkLt
  rw [hjEq] at hSub0
  have hMaskGet := computeSubFieldMasks_getD g inLayout outLayout outLits gIdx
  have hSub : SubsetMask (nodeMasks.getD ((outLits.getD j.val 0) >>> 1).toNat 0)
      (masks.getD gIdx.val 0) := by
    rw [hMaskGet]; exact hSub0
  dsimp only [c, mkElabSeqCircuit, Bits.cast, Fin.cast]
  refine evalLit_agree_of_mask hwf (subAtomField inLayout) (masks.getD gIdx.val 0)
    (encodeEnv nl (Bits.cast hIn.symm inp1) st)
    (encodeEnv nl (Bits.cast hIn.symm inp2) st) ?_ (outLits.getD j.val 0) hSub
  intro a ha1 haA hMatch
  by_cases haIn : 1 ≤ a ∧ a - 1 < iface.nIn
  · have hIf : subAtomField inLayout a =
        some (ownerField inLayout ⟨a - 1, haIn.2⟩).val := by
      simp [subAtomField, haIn]
    rw [hIf] at hMatch
    let iBit : Fin iface.nIn := ⟨a - 1, haIn.2⟩
    let fIdx := ownerField inLayout iBit
    have hTest : (masks.getD gIdx.val 0).testBit fIdx.val = true := hMatch
    have hAgField := hAgree fIdx hTest
    have hBitEq : inp1 iBit = inp2 iBit := hAgField iBit (ownerField_contains inLayout iBit)
    have haNe0 : (a == 0) = false := beq_false_of_ne (by omega : a ≠ 0)
    have haPi : a - 1 < nl.piIds.size := by rw [hIn]; exact haIn.2
    simp only [encodeEnv, haNe0, Bool.false_eq_true, ↓reduceIte, haPi, ↓reduceDIte,
      Bits.cast_apply]
    have hFinEq : Fin.cast (Eq.symm hIn).symm ⟨a - 1, haPi⟩ = iBit := by ext; rfl
    rw [hFinEq, hBitEq]
  · have hNotPi : ¬ (a - 1 < nl.piIds.size) := by omega
    have haNe0 : (a == 0) = false := beq_false_of_ne (by omega : a ≠ 0)
    simp [encodeEnv, haNe0, hNotPi]

/-- Recursive atom-to-field lookup mirroring `Compose.readPacked`: primary input indices
`< topNIn` map to `none`, while child slot `s` output bit `j` maps to its global output field
ID `prefixSum outFields s.val + (ownerField (outLayouts s) j).val`. -/
def readGlueAtomField {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn : Nat) :
    (m : Nat) → m ≤ k → (idx : Nat) → idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m →
      Option Nat
  | 0, _, _, _ => none
  | m + 1, hm, idx, h =>
    if hlt : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m then
      readGlueAtomField ifaces outLayouts topNIn m (Nat.le_of_lt hm) idx hlt
    else
      have hm' : m < k := hm
      let off := idx - (topNIn + prefixSum (fun s => (ifaces s).nOut) m)
      have hoff : off < (ifaces ⟨m, hm'⟩).nOut := by
        have hps := prefixSum_succ_lt (fun s => (ifaces s).nOut) hm'
        omega
      let g := ownerField (outLayouts ⟨m, hm'⟩) ⟨off, hoff⟩
      some (prefixSum (fun s => (outLayouts s).fields.size) m + g.val)

private theorem readGlueAtomField_sub {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn : Nat)
    (m : Nat) (hm : m ≤ k) (idx : Nat)
    (hB : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m)
    (fId : Nat)
    (hEq : readGlueAtomField ifaces outLayouts topNIn m hm idx hB = some fId) :
    ∃ (s : Fin k) (j : Fin (ifaces s).nOut),
      idx = topNIn + prefixSum (fun t => (ifaces t).nOut) s.val + j.val ∧
      fId = prefixSum (fun t => (outLayouts t).fields.size) s.val +
        (ownerField (outLayouts s) j).val := by
  induction m with
  | zero => simp [readGlueAtomField] at hEq
  | succ m ih =>
    unfold readGlueAtomField at hEq
    split at hEq
    · exact ih (Nat.le_of_lt hm) _ hEq
    · next hge =>
      simp only [Option.some.injEq] at hEq
      have hm' : m < k := hm
      let s : Fin k := ⟨m, hm'⟩
      let off := idx - (topNIn + prefixSum (fun t => (ifaces t).nOut) m)
      have hoff : off < (ifaces s).nOut := by
        have hps := prefixSum_succ_lt (fun t => (ifaces t).nOut) hm'
        rw [hps] at hB
        dsimp only [s]
        omega
      refine ⟨s, ⟨off, hoff⟩, ?_, hEq.symm⟩
      dsimp only [s, off]
      omega

/-- Atom-to-field map for a top-level glue AIG. -/
def glueAtomField {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn : Nat)
    (a : Nat) : Option Nat :=
  if h : 1 ≤ a ∧ a - 1 < topNIn + prefixSum (fun s => (ifaces s).nOut) k then
    readGlueAtomField ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1) h.2
  else
    none

/-- Compute per-slot-input-field dependency masks for a top-level glue AIG. -/
def computeGlueFieldMasks {k : Nat} (ifaces : Fin k → BlackboxIface)
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (topNIn topNOut : Nat) (g : Aig) (outLits : Array UInt32) :
    (s' : Fin k) → Array Nat :=
  let nodeMasks := computeAigFieldMasks g (glueAtomField ifaces outLayouts topNIn)
  fun s' =>
    let slotOff := topNOut + prefixSum (fun t => (ifaces t).nIn) s'.val
    Array.ofFn (n := (inLayouts s').fields.size) fun f' =>
      let sp := (inLayouts s').fields[f']
      (List.range sp.width).foldl (fun acc m =>
        let lit := outLits.getD (slotOff + sp.offset + m) 0
        acc ||| nodeMasks.getD (lit >>> 1).toNat 0) 0

/-- Construct a `GlueCircuit` directly from an elaborated glue netlist and its lowered AIG. -/
def mkElabGlueCircuit {k : Nat} (ifaces : Fin k → BlackboxIface)
    (topNIn topNOut : Nat) (glueElab : ElabNetlist)
    (hIn : glueElab.piIds.size = topNIn + prefixSum (fun s => (ifaces s).nOut) k)
    (g : Aig) (nextLits outLits : Array UInt32) : GlueCircuit k ifaces where
  nIn := topNIn
  nOut := topNOut
  nReg := glueElab.flops.size
  nextState := fun inp gSt subOut i =>
    let packed := Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp subOut)
    g.evalLit (encodeEnv glueElab packed gSt) (nextLits.getD i.val 0)
  outFn := fun inp gSt subOut j =>
    let packed := Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp subOut)
    g.evalLit (encodeEnv glueElab packed gSt) (outLits.getD j.val 0)
  subInFn := fun inp gSt subOut s i =>
    let packed := Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp subOut)
    let idx := topNOut + prefixSum (fun t => (ifaces t).nIn) s.val + i.val
    g.evalLit (encodeEnv glueElab packed gSt) (outLits.getD idx 0)

private theorem packState_top {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : Bits gN)
    (sSt : (s : Fin k) → Bits (f s)) (i : Fin gN) :
    packState f gN gSt sSt ⟨i.val, by omega⟩ = gSt i :=
  congrFun (unpackGlue_packState f gN gSt sSt) i

private theorem packState_sub {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : Bits gN)
    (sSt : (s : Fin k) → Bits (f s)) (s : Fin k) (j : Fin (f s)) :
    packState f gN gSt sSt ⟨gN + prefixSum f s.val + j.val, by
      have := prefixSum_slot_lt f s j.isLt; omega⟩ = sSt s j :=
  congrFun (unpackSub_packState f gN gSt sSt s) j

private theorem computeGlueFieldMasks_getD {k : Nat} (ifaces : Fin k → BlackboxIface)
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (topNIn topNOut : Nat) (g : Aig) (outLits : Array UInt32)
    (s' : Fin k) (f' : Fin (inLayouts s').fields.size) :
    ((computeGlueFieldMasks ifaces inLayouts outLayouts topNIn topNOut g outLits s').getD
        f'.val 0) =
      (List.range (inLayouts s').fields[f'].width).foldl (fun acc m =>
        let slotOff := topNOut + prefixSum (fun t => (ifaces t).nIn) s'.val
        acc ||| (computeAigFieldMasks g (glueAtomField ifaces outLayouts topNIn)).getD
          ((outLits.getD (slotOff + (inLayouts s').fields[f'].offset + m) 0) >>> 1).toNat 0) 0 := by
  unfold computeGlueFieldMasks
  have hSz : f'.val < (Array.ofFn (n := (inLayouts s').fields.size) fun f' =>
      let slotOff := topNOut + prefixSum (fun t => (ifaces t).nIn) s'.val
      let sp := (inLayouts s').fields[f']
      (List.range sp.width).foldl (fun acc m =>
        let lit := outLits.getD (slotOff + sp.offset + m) 0
        acc ||| (computeAigFieldMasks g (glueAtomField ifaces outLayouts topNIn)).getD
          (lit >>> 1).toNat 0) 0).size := by
    simp [f'.isLt]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hSz, Option.getD_some,
    Array.getElem_ofFn]

/-- Soundness of AIG-extracted top-level glue field dependencies (`RespectsFieldGlueDeps`). -/
theorem glueFieldMasks_respectsField {k : Nat} (ifaces : Fin k → BlackboxIface)
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (topNIn topNOut : Nat) (glueElab : ElabNetlist)
    (hIn : glueElab.piIds.size = topNIn + prefixSum (fun s => (ifaces s).nOut) k)
    (g : Aig) (hwf : g.Wf) (nextLits outLits : Array UInt32) :
    let glue := mkElabGlueCircuit ifaces topNIn topNOut glueElab hIn g nextLits outLits
    let outFields : Fin k → Nat := fun s => (outLayouts s).fields.size
    let masks := computeGlueFieldMasks ifaces inLayouts outLayouts topNIn topNOut g outLits
    RespectsFieldGlueDeps glue inLayouts outLayouts
      (fun s' f' s gIdx =>
        (masks s' |>.getD f'.val 0).testBit (prefixSum outFields s.val + gIdx.val)) := by
  intro glue outFields masks s' f' inp gSt out1 out2 hAgree i hiCont
  rw [FieldSpan.contains_iff] at hiCont
  let sp := (inLayouts s').fields[f']
  let off := i.val - sp.offset
  have hoffLt : off < sp.width := by
    change sp.offset ≤ i.val ∧ i.val < sp.offset + sp.width at hiCont; omega
  have hiEq : sp.offset + off = i.val := by
    change sp.offset ≤ i.val ∧ i.val < sp.offset + sp.width at hiCont; omega
  let slotOff := topNOut + prefixSum (fun t => (ifaces t).nIn) s'.val
  let nodeMasks := computeAigFieldMasks g (glueAtomField ifaces outLayouts topNIn)
  have hSub0 := foldl_lor_subsetMask outLits nodeMasks (slotOff + sp.offset) sp.width 0 off hoffLt
  have hIdxEq : slotOff + sp.offset + off = slotOff + i.val := by omega
  rw [hIdxEq] at hSub0
  have hMaskGet := computeGlueFieldMasks_getD ifaces inLayouts outLayouts
    topNIn topNOut g outLits s' f'
  have hSub : SubsetMask (nodeMasks.getD ((outLits.getD (slotOff + i.val) 0) >>> 1).toNat 0)
      ((masks s').getD f'.val 0) := by
    rw [hMaskGet]; exact hSub0
  let p1 := Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp out1)
  let p2 := Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp out2)
  dsimp only [glue, mkElabGlueCircuit]
  refine evalLit_agree_of_mask hwf (glueAtomField ifaces outLayouts topNIn)
    ((masks s').getD f'.val 0) (encodeEnv glueElab p1 gSt) (encodeEnv glueElab p2 gSt)
    ?_ (outLits.getD (slotOff + i.val) 0) hSub
  intro a ha1 haA hMatch
  by_cases haRange : 1 ≤ a ∧ a - 1 < topNIn + prefixSum (fun s => (ifaces s).nOut) k
  · have hIf : glueAtomField ifaces outLayouts topNIn a =
        readGlueAtomField ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1) haRange.2 := by
      simp [glueAtomField, haRange]
    rw [hIf] at hMatch
    have haNe0 : (a == 0) = false := beq_false_of_ne (by omega : a ≠ 0)
    have haPi : a - 1 < glueElab.piIds.size := by rw [hIn]; exact haRange.2
    simp only [encodeEnv, haNe0, Bool.false_eq_true, ↓reduceIte, haPi, ↓reduceDIte,
      p1, p2, Bits.cast_apply]
    by_cases hTop : a - 1 < topNIn
    · have h1 := packState_top (fun s => (ifaces s).nOut) topNIn inp out1 ⟨a - 1, hTop⟩
      have h2 := packState_top (fun s => (ifaces s).nOut) topNIn inp out2 ⟨a - 1, hTop⟩
      have hFinEq : Fin.cast (Eq.symm hIn).symm ⟨a - 1, haPi⟩ = ⟨a - 1, by omega⟩ := by
        ext; rfl
      rw [hFinEq, h1, h2]
    · cases hRead : readGlueAtomField ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1)
          haRange.2 with
      | none =>
        exfalso
        have hGe : topNIn ≤ a - 1 := by omega
        have : ∀ m (hm : m ≤ k) (idx : Nat) (hB : _),
            topNIn ≤ idx → readGlueAtomField ifaces outLayouts topNIn m hm idx hB ≠ none := by
          intro m
          induction m with
          | zero => intro _ _ hB _; simp [prefixSum] at hB; omega
          | succ m ih =>
            intro hm idx hB hGe'
            unfold readGlueAtomField
            split
            · next hlt => exact ih (Nat.le_of_lt hm) idx hlt hGe'
            · simp
        exact this k (Nat.le_refl k) (a - 1) haRange.2 hGe hRead
      | some fId =>
        rw [hRead] at hMatch
        rcases readGlueAtomField_sub ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1)
            haRange.2 fId hRead with ⟨s, j, hIdx, hfId⟩
        let gIdx := ownerField (outLayouts s) j
        have hTest : ((masks s').getD f'.val 0).testBit (prefixSum outFields s.val + gIdx.val) =
            true := by
          rw [← hfId]; exact hMatch
        have hAgField := hAgree s gIdx hTest
        have hBitEq : out1 s j = out2 s j := hAgField j (ownerField_contains (outLayouts s) j)
        have h1 := packState_sub (fun t => (ifaces t).nOut) topNIn inp out1 s j
        have h2 := packState_sub (fun t => (ifaces t).nOut) topNIn inp out2 s j
        have hFinEq : Fin.cast (Eq.symm hIn).symm ⟨a - 1, haPi⟩ =
            ⟨topNIn + prefixSum (fun t => (ifaces t).nOut) s.val + j.val, by
              have := prefixSum_slot_lt (fun t => (ifaces t).nOut) s j.isLt; omega⟩ := by
          ext; exact hIdx
        rw [hFinEq, h1, h2, hBitEq]
  · have hNotPi : ¬ (a - 1 < glueElab.piIds.size) := by omega
    have haNe0 : (a == 0) = false := beq_false_of_ne (by omega : a ≠ 0)
    simp [encodeEnv, haNe0, hNotPi]

/-! ## 4. Kernel-Reducible Hierarchical Lowering, Constant Pins & Soundness Theorems -/

/-- Constant-tied input pin constraints extracted from `glueElab.poSigs` for slot `s`:
every entry `(i, b)` indicates bit `i` of child `s`'s input vector is tied to `1'b0`/`1'b1`. -/
def slotConstPins {k : Nat} (ifaces : Fin k → BlackboxIface)
    (topNOut : Nat) (poSigs : Array NetSig) (s : Fin k) :
    List (Fin (ifaces s).nIn × Bool) :=
  (List.finRange (ifaces s).nIn).filterMap fun i =>
    let idx := topNOut + prefixSum (fun t => (ifaces t).nIn) s.val + i.val
    match poSigs[idx]? with
    | some (.const b) => some (i, b)
    | _ => none

/-- Predicate asserting child input `inp'` satisfies all constant-pin ties `(i, b) ∈ pins`. -/
def ConstPinsAssume {n : Nat} (pins : List (Fin n × Bool)) (inp' : Bits n) : Prop :=
  ∀ p ∈ pins, inp' p.1 = p.2

/-- Decidable check that every required constant pin in `req` appears in `actual`. -/
def checkConstPinsSubset {n : Nat} (req actual : List (Fin n × Bool)) : Bool :=
  req.all fun p => actual.any fun q => (p.1.val == q.1.val) && (p.2 == q.2)

theorem constPinsAssume_of_subset {n : Nat} {req actual : List (Fin n × Bool)}
    (hsub : checkConstPinsSubset req actual = true) {inp' : Bits n}
    (hact : ConstPinsAssume actual inp') : ConstPinsAssume req inp' := by
  intro p hp
  have h1 := List.all_eq_true.mp hsub p hp
  rcases List.any_eq_true.mp h1 with ⟨q, hq, hpq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hpq
  have hFin : p.1 = q.1 := Fin.ext hpq.1
  rw [hFin, hpq.2]
  exact hact q hq

/-- Lowered-glue soundness for constant-tied pins: for any slot `s`, `glue.subInFn`
unconditionally satisfies `ConstPinsAssume (slotConstPins ... s)` for all inputs and states. -/
theorem loweredGlue_satisfies_constPins {k : Nat} (ifaces : Fin k → BlackboxIface)
    (topNIn topNOut : Nat) (glueElab : ElabNetlist)
    (hWf : checkElabWf glueElab = true)
    (hIn : glueElab.piIds.size = topNIn + prefixSum (fun s => (ifaces s).nOut) k)
    (hOut : glueElab.poSigs.size = topNOut + prefixSum (fun s => (ifaces s).nIn) k)
    (g : Aig) (nextLits outLits : Array UInt32)
    (hLow : lowerElabToAig glueElab = .ok (g, nextLits, outLits)) :
    let glue := mkElabGlueCircuit ifaces topNIn topNOut glueElab hIn g nextLits outLits
    ∀ s inp gSt subOut,
      ConstPinsAssume (slotConstPins ifaces topNOut glueElab.poSigs s)
        (glue.subInFn inp gSt subOut s) := by
  intro glue s inp gSt subOut p hp
  unfold slotConstPins at hp
  rcases List.mem_filterMap.mp hp with ⟨i, _, hi⟩
  dsimp only at hi
  let idx := topNOut + prefixSum (fun t => (ifaces t).nIn) s.val + i.val
  have hIdxLt : idx < glueElab.poSigs.size := by
    rw [hOut]
    have hSlot := prefixSum_slot_lt (fun t => (ifaces t).nIn) s i.isLt
    omega
  rw [Array.getElem?_eq_getElem hIdxLt] at hi
  cases hSig : glueElab.poSigs[idx] with
  | net _ => simp [hSig] at hi
  | const b =>
    simp only [hSig, Option.some.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩
    have hs := lowerElabToAig_sound hWf hLow
    let packed := Bits.cast hIn.symm (packState (fun t => (ifaces t).nOut) topNIn inp subOut)
    have hEval := hs.2.2 packed gSt ⟨_, hIdxLt⟩
    dsimp only [glue, mkElabGlueCircuit]
    change g.evalLit (encodeEnv glueElab packed gSt) (outLits.getD idx 0) = b
    rw [hEval]
    dsimp only [evalNetlistOut]
    change glueElab.poSigs[idx].eval
      (evalDrivers (initEnv glueElab packed gSt) glueElab.drivers) = b
    rw [hSig]
    rfl

/-- Linear `O(V + E)` Kahn topological longest-path ranker over `FieldEdge`s.
Rejects cycles or out-of-bounds edges and certifies the resulting ranks with
`checkFieldAcyclic`. -/
def computeFieldRanks (numNodes : Nat) (edges : Array FieldEdge) :
    Except String (Array Nat) := do
  let mut adj : Array (List Nat) := Array.replicate numNodes []
  let mut indeg : Array Nat := Array.replicate numNodes 0
  for e in edges do
    if e.src < numNodes && e.dst < numNodes then
      adj := adj.set! e.src (e.dst :: adj.getD e.src [])
      indeg := indeg.set! e.dst (indeg.getD e.dst 0 + 1)
    else
      .error "out-of-bounds field edge in hierarchical dependency graph"
  let mut queue : Array Nat := Array.mkEmpty numNodes
  for u in [0:numNodes] do
    if indeg.getD u 0 == 0 then
      queue := queue.push u
  let mut ranks : Array Nat := Array.replicate numNodes 0
  let mut qHead : Nat := 0
  for _ in [0 : numNodes + 1] do
    if hq : qHead < queue.size then
      let u := queue[qHead]
      qHead := qHead + 1
      let rU := ranks.getD u 0
      for v in adj.getD u [] do
        if ranks.getD v 0 ≤ rU then
          ranks := ranks.set! v (rU + 1)
        let cur := indeg.getD v 0
        if cur > 0 then
          let deg' := cur - 1
          indeg := indeg.set! v deg'
          if deg' == 0 then
            queue := queue.push v
  if checkFieldAcyclic edges ranks then .ok ranks
  else .error "combinational cycle detected in hierarchical field dependency graph"

/-- Input descriptor for one elaborated child submodule instance slot (kernel-reducible). -/
structure ElabHierSlot where
  modName : String
  instName : String
  portLayout : ModulePortLayout
  elabNet : ElabNetlist
  hWf : checkElabWf elabNet = true
  hIn : elabNet.piIds.size = portLayout.iface.nIn
  hOut : elabNet.poSigs.size = portLayout.iface.nOut

/-- Complete lowered hierarchical design bundling `FieldCompose.FieldHierSpec`,
`Compose.HierSystem`, `constPins`, and all lowering soundness witnesses. -/
structure LoweredHier where
  topName : String
  topPortLayout : ModulePortLayout
  k : Nat
  slotModNames : Fin k → String
  slotInstNames : Fin k → String
  ifaces : Fin k → BlackboxIface
  inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn
  outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut
  glueElab : ElabNetlist
  glueAig : Aig
  glueNextLits : Array UInt32
  glueOutLits : Array UInt32
  glueLowEq : lowerElabToAig glueElab = .ok (glueAig, glueNextLits, glueOutLits)
  glueWf : checkElabWf glueElab = true
  glueInEq :
    glueElab.piIds.size = topPortLayout.iface.nIn + prefixSum (fun s => (ifaces s).nOut) k
  glueOutEq :
    glueElab.poSigs.size = topPortLayout.iface.nOut + prefixSum (fun s => (ifaces s).nIn) k
  subElabs : (s : Fin k) → ElabNetlist
  subAigs : (s : Fin k) → Aig
  subNextLits : (s : Fin k) → Array UInt32
  subOutLits : (s : Fin k) → Array UInt32
  subLowEq : ∀ s, lowerElabToAig (subElabs s) = .ok (subAigs s, subNextLits s, subOutLits s)
  subWf : ∀ s, checkElabWf (subElabs s) = true
  subInEq : ∀ s, (subElabs s).piIds.size = (ifaces s).nIn
  subOutEq : ∀ s, (subElabs s).poSigs.size = (ifaces s).nOut
  constPins : (s : Fin k) → List (Fin (ifaces s).nIn × Bool)
  constPinsEq :
    ∀ s, constPins s = slotConstPins ifaces topPortLayout.iface.nOut glueElab.poSigs s
  spec : FieldHierSpec k ifaces
  specGlueEq :
    spec.glue = mkElabGlueCircuit ifaces topPortLayout.iface.nIn topPortLayout.iface.nOut
      glueElab glueInEq glueAig glueNextLits glueOutLits
  acyclicOk : checkFieldAcyclic spec.edges spec.ranks = true

namespace LoweredHier

/-- Verified `Compose.HierSystem` lifted from `spec` and `acyclicOk`. -/
def sys (h : LoweredHier) : HierSystem h.k h.ifaces :=
  h.spec.toHierSystem h.acyclicOk

/-- Closed flattened `SeqCircuit` produced by `Compose.composeCircuit`. -/
def composed (h : LoweredHier) : SeqCircuit :=
  composeCircuit h.sys

end LoweredHier

namespace Detail

structure LoweredSlotAig where
  slot : ElabHierSlot
  aig : Aig
  nextLits : Array UInt32
  outLits : Array UInt32
  lowEq : lowerElabToAig slot.elabNet = .ok (aig, nextLits, outLits)
  masks : Array Nat
  masksEq : masks = computeSubFieldMasks aig slot.portLayout.inLayout slot.portLayout.outLayout
    outLits

def lowerSlotsRevAux (acc : List LoweredSlotAig) :
    List ElabHierSlot → Except String (List LoweredSlotAig)
  | [] => .ok acc.reverse
  | sl :: rest =>
    match h : lowerElabToAigFast sl.elabNet with
    | .error e => .error e
    | .ok (g, nextLits, outLits) =>
      let masks := computeSubFieldMasks g sl.portLayout.inLayout sl.portLayout.outLayout outLits
      let item : LoweredSlotAig :=
        { slot := sl, aig := g, nextLits := nextLits, outLits := outLits
        , lowEq := (lowerElabToAigFast_eq sl.elabNet).symm.trans h
        , masks := masks, masksEq := rfl }
      lowerSlotsRevAux (item :: acc) rest

def lowerSlotsAux (xs : List ElabHierSlot) : Except String (List LoweredSlotAig) :=
  lowerSlotsRevAux [] xs

private theorem lowerSlotsRevAux_props (xs : List ElabHierSlot) (acc ys : List LoweredSlotAig)
    (h : lowerSlotsRevAux acc xs = .ok ys) :
    ys.length = acc.length + xs.length ∧
    (∀ i (hi : i < acc.length) (hy : i < ys.length),
      ys[i] = acc.reverse[i]'(by simpa using hi)) ∧
    (∀ j (hj : j < xs.length) (hy : acc.length + j < ys.length),
      (ys[acc.length + j]'hy).slot = xs[j]) := by
  induction xs generalizing acc with
  | nil =>
    simp only [lowerSlotsRevAux, Except.ok.injEq] at h
    subst h
    refine ⟨by simp, fun i hi hy => rfl, fun j hj _ => by simp at hj⟩
  | cons sl rest ih =>
    unfold lowerSlotsRevAux at h
    split at h
    · simp at h
    · next g nextLits outLits hlow =>
      let item : LoweredSlotAig :=
        { slot := sl, aig := g, nextLits := nextLits, outLits := outLits
        , lowEq := (lowerElabToAigFast_eq sl.elabNet).symm.trans hlow
        , masks := computeSubFieldMasks g sl.portLayout.inLayout sl.portLayout.outLayout outLits
        , masksEq := rfl }
      have hRec := ih (item :: acc) h
      refine ⟨by simpa [List.length_cons] using by have := hRec.1; simp at this; omega, ?_, ?_⟩
      · intro i hi hy
        have hi' : i < (item :: acc).length := by simp; omega
        have hEq := hRec.2.1 i hi' hy
        rw [hEq]
        simp only [List.reverse_cons]
        exact List.getElem_append_left (by simpa using hi)
      · intro j hj hy
        cases j with
        | zero =>
          have hi' : acc.length < (item :: acc).length := by simp
          have hEq := hRec.2.1 acc.length hi' (by simpa using hy)
          have hRev : (item :: acc).reverse[acc.length]'(by simp) = item := by
            simp only [List.reverse_cons]
            rw [List.getElem_append_right (by simp)]
            simp
          simp only [Nat.add_zero] at hy ⊢
          rw [hEq, hRev]
          rfl
        | succ j' =>
          have hj' : j' < rest.length := by simpa using hj
          have hy' : (item :: acc).length + j' < ys.length := by simp; omega
          have hSlot := hRec.2.2 j' hj' hy'
          have hIdx : (item :: acc).length + j' = acc.length + (j' + 1) := by simp; omega
          simpa only [← hIdx, List.getElem_cons_succ] using hSlot

theorem lowerSlotsAux_length (xs : List ElabHierSlot) (ys : List LoweredSlotAig)
    (h : lowerSlotsAux xs = .ok ys) : ys.length = xs.length := by
  simpa using (lowerSlotsRevAux_props xs [] ys h).1

theorem lowerSlotsAux_slot (xs : List ElabHierSlot) (ys : List LoweredSlotAig)
    (h : lowerSlotsAux xs = .ok ys) (i : Nat) (hi : i < xs.length) (hy : i < ys.length) :
    ys[i].slot = xs[i] := by
  simpa using (lowerSlotsRevAux_props xs [] ys h).2.2 i hi (by simpa using hy)

end Detail

/-- Pure, kernel-reducible hierarchical lowering taking an explicit glue `checkElabWf`
witness so `rfl` avoids re-checking large `List.Nodup` proofs in the kernel. -/
def lowerElabHierWithWf (topName : String) (topPortLayout : ModulePortLayout)
    (glueElab : ElabNetlist) (hWf : checkElabWf glueElab = true)
    (slots : Array ElabHierSlot) (ranks? : Option (Array Nat) := none) :
    Except String LoweredHier :=
  let k := slots.size
  let ifaces : Fin k → BlackboxIface := fun s => (slots[s]).portLayout.iface
  let topNIn := topPortLayout.iface.nIn
  let topNOut := topPortLayout.iface.nOut
  if hIn : glueElab.piIds.size = topNIn + prefixSum (fun s => (ifaces s).nOut) k then
    if hOut : glueElab.poSigs.size = topNOut + prefixSum (fun s => (ifaces s).nIn) k then
      match hGlueLowFast : lowerElabToAigFast glueElab with
      | .error e => .error e
      | .ok (glueAig, glueNextLits, glueOutLits) =>
        have hGlueLow : lowerElabToAig glueElab = .ok (glueAig, glueNextLits, glueOutLits) :=
          (lowerElabToAigFast_eq glueElab).symm.trans hGlueLowFast
        match hSubLow : Detail.lowerSlotsAux slots.toList with
        | .error e => .error e
        | .ok loweredList =>
          let loweredArr := loweredList.toArray
          have hArrSz : loweredArr.size = k := by
            simpa [loweredArr, k] using
              Detail.lowerSlotsAux_length slots.toList loweredList hSubLow
          let inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn :=
            fun s => (slots[s]).portLayout.inLayout
          let outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut :=
            fun s => (slots[s]).portLayout.outLayout
          let glueMasks := computeGlueFieldMasks ifaces inLayouts outLayouts
            topNIn topNOut glueAig glueOutLits
          let outFields : Fin k → Nat := fun s => (outLayouts s).fields.size
          let inFields : Fin k → Nat := fun s => (inLayouts s).fields.size
          let fieldDep : FieldDep k inFields outFields :=
            { subDep := fun s gIdx fIdx =>
                let ls := loweredArr[s.val]'(by omega)
                (ls.masks.getD gIdx.val 0).testBit fIdx.val
            , glueDep := fun s' f' s gIdx =>
                (glueMasks s' |>.getD f'.val 0).testBit (prefixSum outFields s.val + gIdx.val) }
          let edges := collectFieldEdges fieldDep
          let numNodes := prefixSum inFields k + prefixSum outFields k
          let ranksRes : Except String (Array Nat) :=
            match ranks? with
            | some rs =>
              if checkFieldAcyclic edges rs then Except.ok rs
              else Except.error "provided field ranks violate hierarchical acyclicity"
            | none => computeFieldRanks numNodes edges
          match ranksRes with
          | .error e => .error e
          | .ok ranks =>
            if hAcyc : checkFieldAcyclic edges ranks then
              let glue := mkElabGlueCircuit ifaces topNIn topNOut glueElab hIn
                glueAig glueNextLits glueOutLits
              let subs : (s : Fin k) → SeqCircuit := fun s =>
                let ls := loweredArr[s.val]'(by omega)
                mkElabSeqCircuit (slots[s]).elabNet ls.aig ls.nextLits ls.outLits
              have hGlueWfAig : glueAig.Wf := (lowerElabToAig_sound hWf hGlueLow).1
              have hSubGet : ∀ s : Fin k,
                  (loweredArr[s.val]'(by omega)).slot = slots[s] := fun s =>
                Detail.lowerSlotsAux_slot slots.toList loweredList hSubLow s.val s.isLt
                  (by have h1 : s.val < loweredArr.size := by omega
                      simpa [loweredArr] using h1)
              have hSubLowFn : ∀ s : Fin k,
                  lowerElabToAig (slots[s]).elabNet =
                    Except.ok ((loweredArr[s.val]'(by omega)).aig,
                               (loweredArr[s.val]'(by omega)).nextLits,
                               (loweredArr[s.val]'(by omega)).outLits) := by
                intro s
                rw [← hSubGet s]
                exact (loweredArr[s.val]'(by omega)).lowEq
              have hSubMasksEq : ∀ s : Fin k,
                  (loweredArr[s.val]'(by omega)).masks =
                    computeSubFieldMasks (loweredArr[s.val]'(by omega)).aig
                      (inLayouts s) (outLayouts s) (loweredArr[s.val]'(by omega)).outLits := by
                intro s
                have hCongr : ∀ (a b : ElabHierSlot) (_ : a = b) (g : Aig) (ol : Array UInt32),
                    computeSubFieldMasks g a.portLayout.inLayout a.portLayout.outLayout ol =
                    computeSubFieldMasks g b.portLayout.inLayout b.portLayout.outLayout ol := by
                  rintro a _ rfl _ _; rfl
                exact ((loweredArr[s.val]'(by omega)).masksEq).trans
                  (hCongr _ _ (hSubGet s) _ _)
              let spec : FieldHierSpec k ifaces :=
                FieldHierSpec.ofFieldDep inLayouts outLayouts glue subs
                  (fun s => (slots[s]).hIn) (fun s => (slots[s]).hOut)
                  fieldDep ranks
                  (fun s => by
                    have hLsWf : (loweredArr[s.val]'(by omega)).aig.Wf :=
                      (lowerElabToAig_sound (slots[s]).hWf (hSubLowFn s)).1
                    have hResp := subFieldMasks_respectsField
                      (nextLits := (loweredArr[s.val]'(by omega)).nextLits)
                      (outLits := (loweredArr[s.val]'(by omega)).outLits)
                      hLsWf (slots[s]).hIn (slots[s]).hOut (inLayouts s) (outLayouts s)
                    dsimp only [fieldDep, subs]
                    rw [hSubMasksEq s]
                    exact hResp)
                  (glueFieldMasks_respectsField ifaces inLayouts outLayouts
                    topNIn topNOut glueElab hIn glueAig hGlueWfAig glueNextLits glueOutLits)
              let constPins : (s : Fin k) → List (Fin (ifaces s).nIn × Bool) :=
                fun s => slotConstPins ifaces topNOut glueElab.poSigs s
              Except.ok
                { topName := topName, topPortLayout := topPortLayout, k := k
                , slotModNames := fun s => (slots[s]).modName
                , slotInstNames := fun s => (slots[s]).instName
                , ifaces := ifaces, inLayouts := inLayouts, outLayouts := outLayouts
                , glueElab := glueElab, glueAig := glueAig
                , glueNextLits := glueNextLits, glueOutLits := glueOutLits
                , glueLowEq := hGlueLow, glueWf := hWf, glueInEq := hIn, glueOutEq := hOut
                , subElabs := fun s => (slots[s]).elabNet
                , subAigs := fun s => (loweredArr[s.val]'(by omega)).aig
                , subNextLits := fun s => (loweredArr[s.val]'(by omega)).nextLits
                , subOutLits := fun s => (loweredArr[s.val]'(by omega)).outLits
                , subLowEq := hSubLowFn, subWf := fun s => (slots[s]).hWf
                , subInEq := fun s => (slots[s]).hIn, subOutEq := fun s => (slots[s]).hOut
                , constPins := constPins, constPinsEq := fun _ => rfl
                , spec := spec, specGlueEq := rfl, acyclicOk := hAcyc }
            else Except.error "field acyclicity check failed"
    else Except.error s!"glue PO count {glueElab.poSigs.size} mismatch"
  else Except.error s!"glue PI count {glueElab.piIds.size} mismatch"

/-- Pure hierarchical lowering checking `checkElabWfFast glueElab` in linear `O(N)` time
and lifting to `lowerElabHierWithWf`. -/
def lowerElabHier (topName : String) (topPortLayout : ModulePortLayout)
    (glueElab : ElabNetlist) (slots : Array ElabHierSlot)
    (ranks? : Option (Array Nat) := none) : Except String LoweredHier :=
  if hWf : checkElabWfFast glueElab then
    lowerElabHierWithWf topName topPortLayout glueElab
      (checkElabWfFast_implies_checkElabWf glueElab hWf) slots ranks?
  else Except.error s!"glue netlist `{topName}` failed structural well-formedness check"

/-- Soundness theorem for field-level acyclicity on any `FieldHierSpec`: if `checkFieldAcyclic`
succeeds on the extracted field-level port graph, then bit-level `Compose.PortAcyclic` holds. -/
theorem lowerHier_fieldAcyclic_sound {k : Nat} {ifaces : Fin k → BlackboxIface}
    (spec : FieldHierSpec k ifaces)
    (hAcyc : checkFieldAcyclic spec.edges spec.ranks = true) :
    PortAcyclic
      (liftSubDep spec.inLayouts spec.outLayouts spec.fieldDep.subDep)
      (liftGlueDep spec.inLayouts spec.outLayouts spec.fieldDep.glueDep)
      (liftRank spec.inLayouts spec.outLayouts
        (FieldRank.ofArray (fun s => (spec.inLayouts s).fields.size)
          (fun s => (spec.outLayouts s).fields.size) spec.ranks)) :=
  fieldCheck_lifts_portAcyclic spec.inLayouts spec.outLayouts spec.fieldDep
    spec.edges spec.ranks spec.subDepCovered spec.glueDepCovered hAcyc

private theorem constPinsAssume_glue_congr {k : Nat} {ifaces : Fin k → BlackboxIface}
    {s : Fin k} {g1 g2 : GlueCircuit k ifaces} (heq : g1 = g2)
    {pins : List (Fin (ifaces s).nIn × Bool)}
    (h2 : ∀ inp gSt subOut, ConstPinsAssume pins (g2.subInFn inp gSt subOut s))
    (inp : Bits g1.nIn) (gSt : Bits g1.nReg) (subOut : (t : Fin k) → Bits (ifaces t).nOut) :
    ConstPinsAssume pins (g1.subInFn inp gSt subOut s) := by
  subst heq
  exact h2 inp gSt subOut

/-- Soundness theorem for constant-pin assumptions on any `LoweredHier`: the lowered glue
module automatically satisfies every `ConstPinsAssume (h.constPins s)` constraint. -/
theorem lowerHier_constPins_sound (h : LoweredHier) :
    ∀ s inp gSt subOut,
      ConstPinsAssume (h.constPins s) (h.spec.glue.subInFn inp gSt subOut s) := by
  intro s inp gSt subOut
  have hConst := loweredGlue_satisfies_constPins h.ifaces h.topPortLayout.iface.nIn
    h.topPortLayout.iface.nOut h.glueElab h.glueWf h.glueInEq h.glueOutEq
    h.glueAig h.glueNextLits h.glueOutLits h.glueLowEq s
  rw [h.constPinsEq s]
  exact constPinsAssume_glue_congr h.specGlueEq hConst inp gSt subOut

/-- Hierarchical equivalence composition theorem for lowered multi-module designs:
if every corresponding child slot satisfies `StepMiterHolds` and the top-level glue satisfies
`GlueStepMiterHolds`, with constant-tied pin assumptions automatically discharged by the glue,
then the composed hierarchical circuits are cycle-for-cycle `TraceEquiv`. -/
theorem lowerHier_traceEquiv {k : Nat} {ifaces : Fin k → BlackboxIface}
    (specG specI : FieldHierSpec k ifaces)
    (hAcyclicG : checkFieldAcyclic specG.edges specG.ranks = true)
    (hAcyclicI : checkFieldAcyclic specI.edges specI.ranks = true)
    (hIn : specI.glue.nIn = specG.glue.nIn) (hOut : specI.glue.nOut = specG.glue.nOut)
    (R_glue Inv_glue : Bits specG.glue.nReg → Bits specI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → Bits (specG.subs s).nReg → Bits (specI.subs s).nReg → Prop)
    (constPins : (s : Fin k) → List (Fin (ifaces s).nIn × Bool))
    (extraAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlueConst : ∀ s inp gSt subOut,
      ConstPinsAssume (constPins s) (specI.glue.subInFn inp gSt subOut s))
    (hGlue : GlueStepMiterHolds specG.glue specI.glue hIn hOut R_glue Inv_glue extraAssume)
    (hSubs : ∀ s : Fin k,
      StepMiterHolds (specG.subs s) (specI.subs s)
        ((specI.subInOk s).trans (specG.subInOk s).symm)
        ((specI.subOutOk s).trans (specG.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomG : ∀ s inp' stG,
      ConstPinsAssume (constPins s) inp' → extraAssume s inp' →
      (specG.subs s).assume (Bits.cast (specG.subInOk s).symm inp') stG)
    (hDomI : ∀ s inp' stI,
      ConstPinsAssume (constPins s) inp' → extraAssume s inp' →
      (specI.subs s).assume (Bits.cast (specI.subInOk s).symm inp') stI) :
    TraceEquiv
      (composeCircuit (specG.toHierSystem hAcyclicG))
      (composeCircuit (specI.toHierSystem hAcyclicI)) hIn hOut
      (fun stG stI =>
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI)
          R_glue subR stG stI ∧
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI)
          Inv_glue subInv stG stI) := by
  let subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop :=
    fun s inp' => ConstPinsAssume (constPins s) inp' ∧ extraAssume s inp'
  refine compose_equiv_of_fieldAcyclic specG specI hAcyclicG hAcyclicI
    hIn hOut R_glue Inv_glue subR subInv subInAssume ?_ hSubs
    (fun s inp' stG h => hDomG s inp' stG h.1 h.2)
    (fun s inp' stI h => hDomI s inp' stI h.1 h.2)
  intro inp gStG gStI subOut
  dsimp only
  intro hAG hAI hRG hIG
  have hg := hGlue inp gStG gStI subOut hAG hAI hRG hIG
  exact ⟨hg.1, hg.2.1, hg.2.2.1, fun s =>
    ⟨(hg.2.2.2 s).1, hGlueConst s (Bits.cast hIn.symm inp) gStI subOut, (hg.2.2.2 s).2⟩⟩

/-- Instance-reuse specialization of `lowerHier_traceEquiv` wrapping
`FieldCompose.compose_reuse_identical_of_fieldAcyclic`: prove `StepMiterHolds` for a replicated
child module pair `(coreG, coreI)` ONCE and instantiate it across `nRep` identical slots
alongside `nOther` other slots, with constant-tied pin assumptions automatically discharged. -/
theorem lowerHier_reuse_traceEquiv {nRep nOther : Nat}
    {ifaces : Fin (nRep + nOther) → BlackboxIface}
    (specG specI : FieldHierSpec (nRep + nOther) ifaces)
    (hAcyclicG : checkFieldAcyclic specG.edges specG.ranks = true)
    (hAcyclicI : checkFieldAcyclic specI.edges specI.ranks = true)
    (hIn : specI.glue.nIn = specG.glue.nIn) (hOut : specI.glue.nOut = specG.glue.nOut)
    (coreIface : BlackboxIface)
    (coreG coreI : SeqCircuit)
    (hCoreInG : coreG.nIn = coreIface.nIn) (hCoreOutG : coreG.nOut = coreIface.nOut)
    (hCoreInI : coreI.nIn = coreIface.nIn) (hCoreOutI : coreI.nOut = coreIface.nOut)
    (hRepIface : ∀ s : Fin (nRep + nOther), s.val < nRep → ifaces s = coreIface)
    (hRepSubG : ∀ s : Fin (nRep + nOther), s.val < nRep → specG.subs s = coreG)
    (hRepSubI : ∀ s : Fin (nRep + nOther), s.val < nRep → specI.subs s = coreI)
    (coreR coreInv : Bits coreG.nReg → Bits coreI.nReg → Prop)
    (coreConstPins : List (Fin coreIface.nIn × Bool))
    (coreExtraAssume : Bits coreIface.nIn → Prop)
    (hCoreStep :
      StepMiterHolds coreG coreI
        (hCoreInI.trans hCoreInG.symm) (hCoreOutI.trans hCoreOutG.symm)
        coreR coreInv)
    (hCoreDomG : ∀ inp' stG,
      ConstPinsAssume coreConstPins inp' → coreExtraAssume inp' →
      coreG.assume (Bits.cast hCoreInG.symm inp') stG)
    (hCoreDomI : ∀ inp' stI,
      ConstPinsAssume coreConstPins inp' → coreExtraAssume inp' →
      coreI.assume (Bits.cast hCoreInI.symm inp') stI)
    (R_glue Inv_glue : Bits specG.glue.nReg → Bits specI.glue.nReg → Prop)
    (otherR otherInv :
      (s : Fin (nRep + nOther)) → Bits (specG.subs s).nReg → Bits (specI.subs s).nReg → Prop)
    (otherConstPins : (s : Fin (nRep + nOther)) → List (Fin (ifaces s).nIn × Bool))
    (otherExtraAssume : (s : Fin (nRep + nOther)) → Bits (ifaces s).nIn → Prop)
    (hOtherSteps : ∀ s : Fin (nRep + nOther), ¬ s.val < nRep →
      StepMiterHolds (specG.subs s) (specI.subs s)
        ((specI.subInOk s).trans (specG.subInOk s).symm)
        ((specI.subOutOk s).trans (specG.subOutOk s).symm)
        (otherR s) (otherInv s))
    (hOtherDomG : ∀ s, ¬ s.val < nRep → ∀ inp' stG,
      ConstPinsAssume (otherConstPins s) inp' → otherExtraAssume s inp' →
      (specG.subs s).assume (Bits.cast (specG.subInOk s).symm inp') stG)
    (hOtherDomI : ∀ s, ¬ s.val < nRep → ∀ inp' stI,
      ConstPinsAssume (otherConstPins s) inp' → otherExtraAssume s inp' →
      (specI.subs s).assume (Bits.cast (specI.subInOk s).symm inp') stI)
    (hGlueConst : ∀ (s : Fin (nRep + nOther)) inp gSt subOut,
      if h : s.val < nRep then
        ConstPinsAssume coreConstPins
          (Bits.cast (congrArg BlackboxIface.nIn (hRepIface s h))
            (specI.glue.subInFn inp gSt subOut s))
      else
        ConstPinsAssume (otherConstPins s) (specI.glue.subInFn inp gSt subOut s))
    (hGlue : GlueStepMiterHolds specG.glue specI.glue hIn hOut R_glue Inv_glue
      (fun s inp' =>
        if h : s.val < nRep then
          coreExtraAssume (Bits.cast (congrArg BlackboxIface.nIn (hRepIface s h)) inp')
        else otherExtraAssume s inp')) :
    TraceEquiv
      (composeCircuit (specG.toHierSystem hAcyclicG))
      (composeCircuit (specI.toHierSystem hAcyclicI)) hIn hOut
      (fun stG stI =>
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI) R_glue
          (fun s stGs stIs =>
            if h : s.val < nRep then
              coreR (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                    (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
            else otherR s stGs stIs) stG stI ∧
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI) Inv_glue
          (fun s stGs stIs =>
            if h : s.val < nRep then
              coreInv (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                      (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
            else otherInv s stGs stIs) stG stI) := by
  let coreAssume : Bits coreIface.nIn → Prop :=
    fun inp' => ConstPinsAssume coreConstPins inp' ∧ coreExtraAssume inp'
  let otherAssume : (s : Fin (nRep + nOther)) → Bits (ifaces s).nIn → Prop :=
    fun s inp' => ConstPinsAssume (otherConstPins s) inp' ∧ otherExtraAssume s inp'
  refine compose_reuse_identical_of_fieldAcyclic specG specI hAcyclicG hAcyclicI
    hIn hOut coreIface coreG coreI hCoreInG hCoreOutG hCoreInI hCoreOutI
    hRepIface hRepSubG hRepSubI coreR coreInv coreAssume
    hCoreStep (fun inp' stG h => hCoreDomG inp' stG h.1 h.2)
    (fun inp' stI h => hCoreDomI inp' stI h.1 h.2)
    R_glue Inv_glue otherR otherInv otherAssume
    hOtherSteps (fun s hn inp' stG h => hOtherDomG s hn inp' stG h.1 h.2)
    (fun s hn inp' stI h => hOtherDomI s hn inp' stI h.1 h.2) ?_
  intro inp gStG gStI subOut
  dsimp only
  intro hAG hAI hRG hIG
  have hg := hGlue inp gStG gStI subOut hAG hAI hRG hIG
  refine ⟨hg.1, hg.2.1, hg.2.2.1, fun s => ?_⟩
  have hs := hg.2.2.2 s
  refine ⟨hs.1, ?_⟩
  have hc := hGlueConst s (Bits.cast hIn.symm inp) gStI subOut
  by_cases h : s.val < nRep
  · simp only [h, ↓reduceDIte, coreAssume]
    simp only [h, ↓reduceDIte] at hc hs
    exact ⟨hc, hs.2⟩
  · simp only [h, ↓reduceDIte, otherAssume]
    simp only [h, ↓reduceDIte] at hc hs
    exact ⟨hc, hs.2⟩

/-! ## 5. Full Multi-Module Structural Verilog Hierarchical Lowering (`lowerHierDesign`) -/

namespace Detail

/-- Validate submodule port connections against `declaredPorts`: rejects duplicate port names
and unknown/misspelled port names on `instName`. -/
def buildValidatedConnMap (instName modName : String) (declaredPorts : List NetDecl)
    (conns : List PortConn) : Except String (Std.HashMap String (Option Expr)) := do
  let mut validSet : Std.HashSet String := {}
  for d in declaredPorts do
    validSet := validSet.insert d.name
  let mut m : Std.HashMap String (Option Expr) := {}
  for c in conns do
    if m.contains c.port then
      .error s!"duplicate port connection `.{c.port}` on instance `{instName}`"
    if !validSet.contains c.port then
      .error s!"unknown port `.{c.port}` on submodule `{modName}` (`{instName}`)"
    m := m.insert c.port c.expr
  .ok m

structure CachedChildElab where
  portLayout : ModulePortLayout
  elabNet : ElabNetlist
  hWf : checkElabWf elabNet = true
  hIn : elabNet.piIds.size = portLayout.iface.nIn
  hOut : elabNet.poSigs.size = portLayout.iface.nOut

def buildElabSlotsCached (design : Array NetModule) (lib : CellLib)
    (subInsts : List CellInst) :
    Except String (Array ElabHierSlot × List ModulePortLayout) := do
  let mut modMap : Std.HashMap String NetModule := {}
  for m in design do
    modMap := modMap.insert m.name m
  let mut cache : Std.HashMap String CachedChildElab := {}
  let mut slots : Array ElabHierSlot := Array.mkEmpty subInsts.length
  let mut pls : Array ModulePortLayout := Array.mkEmpty subInsts.length
  for inst in subInsts do
    let cached : CachedChildElab ←
      match cache.get? inst.cellType with
      | some c => .ok c
      | none =>
        let some cm := modMap.get? inst.cellType
          | .error s!"unknown submodule `{inst.cellType}` on `{inst.instName}`"
        if !cm.subInsts.isEmpty then
          .error s!"nested hierarchy inside `{cm.name}` is not flattened here"
        let pl ← modulePortLayoutFast cm.raw
        let (nl, _) ← elaborateModule cm.raw lib
        if hWf : checkElabWfFast nl then
          if hIn : nl.piIds.size = pl.iface.nIn then
            if hOut : nl.poSigs.size = pl.iface.nOut then
              let entry : CachedChildElab :=
                { portLayout := pl, elabNet := nl
                , hWf := checkElabWfFast_implies_checkElabWf nl hWf
                , hIn := hIn, hOut := hOut }
              cache := cache.insert inst.cellType entry
              .ok entry
            else .error s!"child `{cm.name}` PO width mismatch"
          else .error s!"child `{cm.name}` PI width mismatch"
        else .error s!"child `{cm.name}` failed structural well-formedness check"
    slots := slots.push
      { modName := inst.cellType, instName := inst.instName
      , portLayout := cached.portLayout, elabNet := cached.elabNet
      , hWf := cached.hWf, hIn := cached.hIn, hOut := cached.hOut }
    pls := pls.push cached.portLayout
  .ok (slots, pls.toList)

end Detail

/-- Elaborate a top-level glue `NetModule` and its child instances `subPls` into an
`ElabNetlist` whose `piIds` append child output nets after top primary inputs and whose
`poSigs` append child input expressions (including constants `1'b0`/`1'b1`) after top
primary outputs, in linear `O(N)` time. -/
def elaborateGlueModule (topMod : NetModule) (subPls : List ModulePortLayout)
    (lib : CellLib) : Except String (ElabNetlist × ClockTraceReport) := do
  if topMod.raw.isBlackbox then
    .error s!"cannot lower blackbox module `{topMod.name}` as top-level glue"
  let decls ← validateModuleDecls topMod.raw
  validateUniqueInstNames topMod.raw
  let leafMod := topMod.toLeafModule
  let drvMap ← buildTraceDriverMap leafMod lib
  let report ← traceModuleClocks leafMod lib
  checkSingleClockDomain report
  let (topPiIds, topPoSigs, st0) ← collectModulePorts topMod.raw decls {}
  let mut topPiSet : Std.HashSet NetId := {}
  for id in topPiIds do topPiSet := topPiSet.insert id
  let mut st := st0
  let mut childOutIds : Array NetId := #[]
  let mut childOutSet : Std.HashSet NetId := {}
  let mut childInSigs : Array NetSig := #[]
  let mut dummyIdx : Nat := 0
  for (inst, pl) in topMod.subInsts.zip subPls do
    let connMap ←
      Detail.buildValidatedConnMap inst.instName pl.moduleName (pl.inDecls ++ pl.outDecls)
        inst.conns
    for d in pl.outDecls do
      match connMap.get? d.name |>.join with
      | none =>
        for _ in List.range d.width do
          let nb : NetBit := { name := s!"__unconn_{inst.instName}_{dummyIdx}", bit := 0 }
          let (did, st') := st.internBit nb; st := st'; dummyIdx := dummyIdx + 1
          if topPiSet.contains did || childOutSet.contains did then
            .error s!"internal dummy net collision on `{inst.instName}`"
          childOutIds := childOutIds.push did
          childOutSet := childOutSet.insert did
      | some e =>
        let sigs ← flattenExpr decls e
        if sigs.length != d.width then
          .error s!"submodule `{inst.instName}` output `.{d.name}` width mismatch"
        for sig in sigs do
          match sig with
          | .const _ => .error s!"`{inst.instName}.{d.name}` cannot drive constant"
          | .net nb =>
            let (oid, st') := st.internBit nb; st := st'
            if topPiSet.contains oid then
              .error s!"`{inst.instName}.{d.name}` cannot drive top input"
            if childOutSet.contains oid then
              .error s!"multiple drivers on `{nb.name}[{nb.bit}]`"
            childOutIds := childOutIds.push oid
            childOutSet := childOutSet.insert oid
    for d in pl.inDecls do
      let some e := connMap.get? d.name |>.join
        | .error s!"submodule `{inst.instName}` missing required input port `.{d.name}`"
      let sigs ← flattenExpr decls e
      if sigs.length != d.width then
        .error s!"submodule `{inst.instName}` input `.{d.name}` width mismatch"
      for sig in sigs do
        let (nsig, st') := st.internSignal sig; st := st'
        childInSigs := childInSigs.push nsig
  let mut drivers : Array CombNetDriver := #[]
  let mut flops : Array ElabFlop := #[]
  for a in leafMod.assigns do
    let lhsSigs ← flattenExpr decls a.lhs; let rhsSigs ← flattenExpr decls a.rhs
    if lhsSigs.length != rhsSigs.length then
      .error s!"assign width mismatch: LHS {lhsSigs.length} vs RHS {rhsSigs.length}"
    for (l, r) in lhsSigs.zip rhsSigs do
      match l with
      | .const _ => .error "cannot assign to constant"
      | .net lnb =>
        let (lid, st1) := st.internBit lnb; let (rsig, st2) := st1.internSignal r; st := st2
        drivers := drivers.push { outId := lid, expr := netSigToCombExpr rsig }
  for inst in leafMod.insts do
    match lib.lookup inst.cellType with
    | none => .error s!"unknown leaf cell `{inst.cellType}` on `{inst.instName}`"
    | some (.comb spec) =>
      let mut pinMap : Std.HashMap String NetSig := {}
      for inPin in spec.inputs do
        let sig ← requirePortSignal decls inst.instName inst.conns inPin
        let (nsig, st') := st.internSignal sig; st := st'; pinMap := pinMap.insert inPin nsig
      for (outPin, cexpr) in spec.outputs do
        match ← findPortSignal? decls inst.conns outPin with
        | none => pure ()
        | some (.const _) =>
          .error s!"output port `.{outPin}` of `{inst.instName}` cannot drive constant"
        | some (.net outNb) =>
          let (oid, st') := st.internBit outNb; st := st'
          drivers := drivers.push { outId := oid, expr := ← substCombExprPins pinMap cexpr }
    | some (.latch spec) =>
      if !spec.transparent then
        .error s!"non-transparent latch `{inst.cellType}` (`{inst.instName}`) not supported"
      let dSig ← requirePortSignal decls inst.instName inst.conns spec.dPin
      let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
      validateTransparentLatchEnable drvMap report inst.cellType inst.instName spec enSig
      let (dNSig, st1) := st.internSignal dSig
      let (_, st1b) := st1.internSignal enSig; st := st1b
      let dExpr := netSigToCombExpr dNSig
      match ← findPortSignal? decls inst.conns spec.qPin with
      | none => pure ()
      | some (.const _) => .error s!"latch `{inst.instName}` `.{spec.qPin}` cannot drive constant"
      | some (.net qNb) =>
        let (qId, st2) := st.internBit qNb; st := st2
        drivers := drivers.push { outId := qId, expr := dExpr }
      match spec.qnPin with
      | none => pure ()
      | some qnP =>
        match ← findPortSignal? decls inst.conns qnP with
        | none => pure ()
        | some (.const _) => .error s!"latch `{inst.instName}` `.{qnP}` cannot drive constant"
        | some (.net qnNb) =>
          let (qnId, st2) := st.internBit qnNb; st := st2
          drivers := drivers.push { outId := qnId, expr := .not dExpr }
    | some (.icg spec) =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin
      let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
      let teSig? ← match spec.tePin with
        | some tp => findPortSignal? decls inst.conns tp
        | none => .ok none
      let clkOrig ← traceClockSignalFast drvMap (drvMap.size + 2) {} clkSig spec.edgePol []
      let (rcNSig, st1) := st.internSignal clkOrig.rootClock
      let (_, st2) := st1.internSignal enSig
      st := match teSig? with | none => st2 | some ts => (st2.internSignal ts).2
      match ← findPortSignal? decls inst.conns spec.gclkPin with
      | none => pure ()
      | some (.const _) =>
        .error s!"ICG `{inst.instName}` output `.{spec.gclkPin}` cannot drive constant"
      | some (.net gNb) =>
        let (gid, st4) := st.internBit gNb
        st := st4
        drivers := drivers.push { outId := gid, expr := netSigToCombExpr rcNSig }
    | some (.dff _) => pure ()
    | some (.blackbox _) => .error s!"blackbox `{inst.cellType}` not supported in glue"
  for tf in report.flops do
    let (qId, st1) := st.internBit tf.qBit; let (dSig, st2) := st1.internSignal tf.dSig
    let (rcSig, st3) := st2.internSignal tf.rootClock; st := st3
    let effDSig : NetSig ←
      match tf.scanNet with
      | none => .ok dSig
      | some (seSig, sePol, siSig) =>
        let (seNSig, st4) := st.internSignal seSig
        let (siNSig, st5) := st4.internSignal siSig; st := st5
        let seActive := sePol.activeBool
        match seNSig with
        | .const b => if b == seActive then .ok siNSig else .ok dSig
        | .net seId =>
          let (muxId, st6) := st.allocFresh; st := st6
          let seExpr : CombNetExpr := if seActive then .net seId else .not (.net seId)
          drivers := drivers.push
            { outId := muxId
            , expr := .ite seExpr (netSigToCombExpr siNSig) (netSigToCombExpr dSig) }
          .ok (.net muxId)
    let mut enConds : Array ElabEnable := #[]
    for ec in tf.effEnables do
      let (eSig, st4) := st.internSignal ec.enSig
      let (teSig?, st5) ← match ec.teSig? with
        | none => .ok (none, st4)
        | some ts => let (ts', st5) := st4.internSignal ts; .ok (some ts', st5)
      st := st5
      enConds := enConds.push { enSig := eSig, enActive := ec.enPol.activeBool, teSig? := teSig? }
    let rstBase : ElabReset ←
      match tf.resetNet with
      | none => .ok { kind := tf.resetKind }
      | some (rSig, rPol, rVal) =>
        let (rnSig, st4) := st.internSignal rSig; st := st4
        .ok { kind := tf.resetKind, sig? := some rnSig
            , active := rPol.activeBool, resetVal := rVal }
    let rst : ElabReset ←
      match tf.presetNet with
      | none => .ok { rstBase with setKind := tf.presetKind }
      | some (pSig, pPol, pVal) =>
        let (pnSig, st4) := st.internSignal pSig; st := st4
        .ok { rstBase with
              setKind := tf.presetKind, setSig? := some pnSig
            , setActive := pPol.activeBool, setVal := pVal }
    match tf.qnBit with
    | none => pure ()
    | some qnNb =>
      let (qnId, st4) := st.internBit qnNb; st := st4
      drivers := drivers.push { outId := qnId, expr := .not (.net qId) }
    flops := flops.push
      { instName := tf.instName, laneIdx := tf.laneIdx, qId := qId, dSig := effDSig
      , enConds := enConds.toList, rst := rst, rootClock := rcSig, clkPol := tf.polarity }
  let allPiIds := topPiIds ++ childOutIds
  let allPoSigs := topPoSigs ++ childInSigs
  let srcs := allPiIds.toList ++ flops.toList.map (·.qId)
  checkAllInternedDriven st srcs drivers.toList
  let sortedDrivers ← topoSortDrivers st.nextId srcs drivers.toList
  let nl : ElabNetlist :=
    { numNets := st.nextId, piIds := allPiIds, poSigs := allPoSigs
    , flops := flops, drivers := sortedDrivers, blackboxes := [] }
  if checkElabWfFast nl && checkAllNetsDrivenFast nl then .ok (nl, report)
  else .error s!"glue netlist `{topMod.name}` failed structural well-formedness check"

/-! ## 6. Linear `O(N)` Multi-Level Hierarchical Flattening & `Aiger19` Lowering -/

namespace Detail

def signalToFlatExpr : Signal → Expr
  | .const b => .const [b]
  | .net nb => .bitSelect nb.name nb.bit

def signalsToFlatExpr : List Signal → Expr
  | [s] => signalToFlatExpr s
  | ss => .concat (ss.map signalToFlatExpr)

def resolveFlatSignal (pfx : String) (bindings : Std.HashMap NetBit Signal) : Signal → Signal
  | .const b => .const b
  | .net nb =>
    match bindings.get? nb with
    | some s => s
    | none =>
      if pfx.isEmpty then .net nb
      else .net { name := s!"{pfx}/{nb.name}", bit := nb.bit }

def resolveFlatExpr (decls : NetDeclTable) (pfx : String)
    (bindings : Std.HashMap NetBit Signal) (e : Expr) : Except String (List Signal) := do
  let sigs ← flattenExpr decls e
  .ok (sigs.map (resolveFlatSignal pfx bindings))

def rewriteInstConns (decls : NetDeclTable) (pfx : String)
    (bindings : Std.HashMap NetBit Signal) (conns : List PortConn) :
    Except String (List PortConn) := do
  let mut out : Array PortConn := Array.mkEmpty conns.length
  for c in conns do
    match c.expr with
    | none => out := out.push { port := c.port, expr := none }
    | some e =>
      let sigs ← resolveFlatExpr decls pfx bindings e
      out := out.push { port := c.port, expr := some (signalsToFlatExpr sigs) }
  .ok out.toList

def checkExprNotLocalInput (modName : String) (decls : NetDeclTable) (e : Expr) :
    Except String Unit := do
  let sigs ← flattenExpr decls e
  for s in sigs do
    match s with
    | .const _ => .error s!"cannot drive constant expression in module `{modName}`"
    | .net nb =>
      if (decls.get? nb.name).bind (·.dir) == some .input then
        .error s!"cannot drive input port `{nb.name}` in module `{modName}`"

def checkLeafOutputsNotLocalInput (modName : String) (decls : NetDeclTable) (lib : CellLib)
    (inst : CellInst) : Except String Unit := do
  let some kind := lib.lookup inst.cellType
    | .error s!"unknown leaf cell `{inst.cellType}` on `{inst.instName}`"
  validateCellInstConns decls inst kind
  let checkPort (p : String) : Except String Unit := do
    match inst.conns.find? (fun c => c.port == p) with
    | some { expr := some e, .. } => checkExprNotLocalInput modName decls e
    | _ => .ok ()
  match kind with
  | .comb spec =>
    for (outPin, _) in spec.outputs do checkPort outPin
  | .icg spec => checkPort spec.gclkPin
  | .dff spec =>
    for lane in spec.lanes do
      checkPort lane.qPin
      match lane.qnPin with | some qnp => checkPort qnp | none => pure ()
  | .latch spec =>
    checkPort spec.qPin
    match spec.qnPin with | some qnp => checkPort qnp | none => pure ()
  | .blackbox spec =>
    for p in spec.ports do
      if p.dir == .output then checkPort p.name

def modulePortListFast (m : NetlistModule) (decls : NetDeclTable) :
    Except String (List NetDecl) := do
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else
      m.ports
  let mut out : Array NetDecl := Array.mkEmpty portNames.length
  for pName in portNames do
    match decls.get? pName with
    | some d =>
      match d.dir with
      | some .input | some .output => out := out.push d
      | some .inout =>
        .error s!"inout port `{pName}` in module `{m.name}` is not supported"
      | none =>
        .error s!"port `{pName}` in module `{m.name}` lacks input/output direction"
    | none => .error s!"port `{pName}` in module `{m.name}` has no declaration"
  .ok out.toList

def blackboxSpecOfPorts (ports : List NetDecl) : BlackboxCellSpec :=
  { ports := ports.filterMap fun d =>
      d.dir.map fun dir => { name := d.name, dir := dir, width := d.width } }

structure FlattenCtx where
  modMap : Std.HashMap String NetModule
  declCache : Std.HashMap String NetDeclTable
  portCache : Std.HashMap String (List NetDecl)
  blackboxMods : Std.HashSet String
  lib : CellLib

structure FlattenAcc where
  decls : Array NetDecl := #[]
  declSet : Std.HashSet String := {}
  instSet : Std.HashSet String := {}
  pfxSet : Std.HashSet String := {}
  topInputSet : Std.HashSet String := {}
  requiredDriven : Array NetBit := #[]
  assigns : Array AssignStmt := #[]
  insts : Array CellInst := #[]
  bbMap : Std.HashMap String CellKind := {}

def flattenModuleFuel (ctx : FlattenCtx) :
    Nat → Std.HashSet String → NetModule → String → Std.HashMap NetBit Signal →
      FlattenAcc → Except String FlattenAcc
  | 0, _, mod, _, _, _ =>
    .error s!"module hierarchy depth limit exceeded while flattening `{mod.name}`"
  | fuel + 1, active, mod, pfx, bindings, acc0 => do
    if active.contains mod.name then
      .error s!"cyclic module instantiation involving `{mod.name}`"
    let active' := active.insert mod.name
    let decls := ctx.declCache.getD mod.name (buildDeclTable mod.raw)
    let mut acc := acc0
    if !pfx.isEmpty then
      for d in mod.raw.decls do
        if (decls.get? d.name).all (·.dir.isNone) then
          let flatName := s!"{pfx}/{d.name}"
          if acc.declSet.contains flatName then
            .error s!"hierarchical net name collision on `{flatName}`"
          acc :=
            { acc with
              declSet := acc.declSet.insert flatName
              decls := acc.decls.push { dir := none, range := d.range, name := flatName } }
    for a in mod.raw.assigns do
      checkExprNotLocalInput mod.name decls a.lhs
      let lhsSigs ← resolveFlatExpr decls pfx bindings a.lhs
      let rhsSigs ← resolveFlatExpr decls pfx bindings a.rhs
      if lhsSigs.length != rhsSigs.length then
        .error s!"assign width mismatch in `{mod.name}`: {lhsSigs.length} vs {rhsSigs.length}"
      for l in lhsSigs do
        match l with
        | .const _ => .error s!"cannot assign to constant in `{mod.name}`"
        | .net lnb =>
          if acc.topInputSet.contains lnb.name then
            .error s!"cannot assign to primary input `{lnb.name}`"
      acc := { acc with
        assigns := acc.assigns.push
          { lhs := signalsToFlatExpr lhsSigs, rhs := signalsToFlatExpr rhsSigs } }
    for inst in mod.leafInsts do
      checkLeafOutputsNotLocalInput mod.name decls ctx.lib inst
      let conns' ← rewriteInstConns decls pfx bindings inst.conns
      let name' := if pfx.isEmpty then inst.instName else s!"{pfx}/{inst.instName}"
      if acc.instSet.contains name' then
        .error s!"hierarchical instance name collision on `{name'}`"
      acc :=
        { acc with
          instSet := acc.instSet.insert name'
          insts := acc.insts.push
            { cellType := inst.cellType, instName := name', conns := conns' } }
    for subInst in mod.subInsts do
      let some cm := ctx.modMap.get? subInst.cellType
        | .error s!"unknown submodule `{subInst.cellType}` on `{subInst.instName}`"
      let childPfx := if pfx.isEmpty then subInst.instName else s!"{pfx}/{subInst.instName}"
      if acc.pfxSet.contains childPfx then
        .error s!"hierarchical instance prefix collision on `{childPfx}`"
      acc := { acc with pfxSet := acc.pfxSet.insert childPfx }
      let subPorts := ctx.portCache.getD cm.name []
      let connMap ← buildValidatedConnMap subInst.instName cm.name subPorts subInst.conns
      if cm.raw.isBlackbox || ctx.blackboxMods.contains cm.name then
        if acc.instSet.contains childPfx then
          .error s!"hierarchical instance name collision on `{childPfx}`"
        let mut bbOutTargets : Std.HashSet NetBit := {}
        for d in subPorts do
          match d.dir with
          | some .input =>
            let some e := connMap.get? d.name |>.join
              | .error s!"blackbox submodule `{subInst.instName}` missing input `.{d.name}`"
            let parentSigs ← resolveFlatExpr decls pfx bindings e
            if parentSigs.length != d.width then
              .error s!"blackbox `{subInst.instName}` input `.{d.name}` width mismatch"
          | some .output =>
            match connMap.get? d.name |>.join with
            | none => pure ()
            | some e =>
              checkExprNotLocalInput mod.name decls e
              let parentSigs ← resolveFlatExpr decls pfx bindings e
              if parentSigs.length != d.width then
                .error s!"blackbox `{subInst.instName}` output `.{d.name}` width mismatch"
              for ps in parentSigs do
                match ps with
                | .const _ =>
                  .error s!"blackbox `{subInst.instName}` output `.{d.name}` cannot drive constant"
                | .net pnb =>
                  if acc.topInputSet.contains pnb.name then
                    .error s!"blackbox `{subInst.instName}` `.{d.name}` cannot drive input"
                  if bbOutTargets.contains pnb then
                    .error s!"blackbox `{subInst.instName}` drives `{pnb.name}[{pnb.bit}]` twice"
                  bbOutTargets := bbOutTargets.insert pnb
          | _ => .error s!"unsupported port direction on `{cm.name}.{d.name}`"
        let conns' ← rewriteInstConns decls pfx bindings subInst.conns
        let bbMap' :=
          if acc.bbMap.contains cm.name then acc.bbMap
          else acc.bbMap.insert cm.name (.blackbox (blackboxSpecOfPorts subPorts))
        acc :=
          { acc with
            instSet := acc.instSet.insert childPfx
            insts := acc.insts.push
              { cellType := subInst.cellType, instName := childPfx, conns := conns' }
            bbMap := bbMap' }
      else
        let mut childBindings : Std.HashMap NetBit Signal := {}
        let mut outTargets : Std.HashSet NetBit := {}
        for d in subPorts do
          match d.dir with
          | some .input =>
            let some e := connMap.get? d.name |>.join
              | .error s!"submodule `{subInst.instName}` missing required input port `.{d.name}`"
            let parentSigs ← resolveFlatExpr decls pfx bindings e
            if parentSigs.length != d.width then
              .error s!"submodule `{subInst.instName}` input `.{d.name}` width mismatch"
            for (b, ps) in d.indices.zip parentSigs do
              childBindings := childBindings.insert { name := d.name, bit := b } ps
          | some .output =>
            match connMap.get? d.name |>.join with
            | some e =>
              checkExprNotLocalInput mod.name decls e
              let parentSigs ← resolveFlatExpr decls pfx bindings e
              if parentSigs.length != d.width then
                .error s!"submodule `{subInst.instName}` output `.{d.name}` width mismatch"
              for (b, ps) in d.indices.zip parentSigs do
                match ps with
                | .const _ =>
                  .error s!"submodule `{subInst.instName}` output `.{d.name}` cannot drive constant"
                | .net pnb =>
                  if acc.topInputSet.contains pnb.name then
                    .error s!"submodule `{subInst.instName}` `.{d.name}` cannot drive input"
                  if outTargets.contains pnb then
                    .error s!"submodule `{subInst.instName}` drives `{pnb.name}[{pnb.bit}]` twice"
                  outTargets := outTargets.insert pnb
                  childBindings := childBindings.insert { name := d.name, bit := b } (.net pnb)
                  acc := { acc with requiredDriven := acc.requiredDriven.push pnb }
            | none =>
              let flatOutName := s!"{childPfx}/{d.name}"
              if acc.declSet.contains flatOutName then
                .error s!"hierarchical net name collision on `{flatOutName}`"
              acc :=
                { acc with
                  declSet := acc.declSet.insert flatOutName
                  decls := acc.decls.push { dir := none, range := d.range, name := flatOutName } }
              for b in d.indices do
                let fnb : NetBit := { name := flatOutName, bit := b }
                childBindings := childBindings.insert { name := d.name, bit := b } (.net fnb)
                acc := { acc with requiredDriven := acc.requiredDriven.push fnb }
          | some .inout =>
            .error s!"inout port `{d.name}` on submodule `{cm.name}` is not supported"
          | none =>
            .error s!"port `{d.name}` on submodule `{cm.name}` lacks input/output direction"
        acc ← flattenModuleFuel ctx fuel active' cm childPfx childBindings acc
    .ok acc

end Detail

/-- Flatten an arbitrarily deep acyclic multi-module structural Verilog design starting from
`topName` into a single flat `NetlistModule` + extended `CellLib` (auto-registering any
black-box submodules) in linear `O(N)` time with zero intermediate port `assign` bloat. -/
def flattenDesign (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (blackboxMods : Std.HashSet String := {}) :
    Except String (NetlistModule × CellLib) := do
  let mut modMap : Std.HashMap String NetModule := {}
  let mut declCache : Std.HashMap String NetDeclTable := {}
  let mut portCache : Std.HashMap String (List NetDecl) := {}
  for m in design do
    let dt ← validateModuleDecls m.raw
    validateUniqueInstNames m.raw
    let pl ← Detail.modulePortListFast m.raw dt
    modMap := modMap.insert m.name m
    declCache := declCache.insert m.name dt
    portCache := portCache.insert m.name pl
  let some topMod := modMap.get? topName
    | .error s!"top module `{topName}` not found in design"
  if topMod.raw.isBlackbox then
    .error s!"cannot flatten blackbox module `{topName}` as top-level circuit"
  let topDt := declCache.getD topMod.name {}
  let mut initDeclSet : Std.HashSet String := {}
  let mut topInputSet : Std.HashSet String := {}
  for d in topMod.raw.decls do
    initDeclSet := initDeclSet.insert d.name
    if (topDt.get? d.name).bind (·.dir) == some .input then
      topInputSet := topInputSet.insert d.name
  let ctx : Detail.FlattenCtx :=
    { modMap := modMap, declCache := declCache
    , portCache := portCache, blackboxMods := blackboxMods, lib := lib }
  let initAcc : Detail.FlattenAcc :=
    { declSet := initDeclSet, topInputSet := topInputSet }
  let acc ← Detail.flattenModuleFuel ctx (design.size + 1) {} topMod "" {} initAcc
  let flatMod : NetlistModule :=
    { name := topMod.raw.name
    , ports := topMod.raw.ports
    , decls := topMod.raw.decls ++ acc.decls.toList
    , assigns := acc.assigns.toList
    , insts := acc.insts.toList
    , isBlackbox := false }
  let flatLib : CellLib :=
    if acc.bbMap.isEmpty then lib
    else
      ⟨fun nm => match lib.lookup nm with | some k => some k | none => acc.bbMap.get? nm⟩
  let drvMap ← buildTraceDriverMap flatMod flatLib
  for nb in acc.requiredDriven do
    if !drvMap.contains nb then
      .error s!"undriven submodule output net `{nb.name}[{nb.bit}]`"
  .ok (flatMod, flatLib)

/-- Lower a parsed multi-module structural Verilog design (`design` from `parseDesign`)
starting from top-level glue module `topName` into a `LoweredHier` (`FieldHierSpec` +
`Compose.HierSystem`), enforcing a single `(rootClock, polarity)` clock domain across top glue
and all child instances and automatically extracting `PortLayout`s, AIG per-field dependencies,
constant-tied pin assumptions, and acyclic field ranks. -/
def lowerHierDesign (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (ranks? : Option (Array Nat) := none) :
    Except String LoweredHier := do
  let some topMod := findNetModule? design topName
    | .error s!"top module `{topName}` not found in design"
  let (flatMod, flatLib) ← flattenDesign design topName lib
  let flatReport ← traceModuleClocks flatMod flatLib
  checkSingleClockDomain flatReport
  let topPl ← modulePortLayoutFast topMod.raw
  let (slots, subPls) ← Detail.buildElabSlotsCached design lib topMod.subInsts
  let (glueElab, _) ← elaborateGlueModule topMod subPls lib
  lowerElabHier topName topPl glueElab slots ranks?

/-- Flatten an arbitrarily deep hierarchical design and lower it to a `LoweredCircuit` in
linear `O(N)` time. -/
def flattenAndLowerDesign (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (blackboxMods : Std.HashSet String := {}) :
    Except String LoweredCircuit := do
  let (flatMod, flatLib) ← flattenDesign design topName lib blackboxMods
  lowerNetlist flatMod flatLib

/-- Flatten an arbitrarily deep hierarchical design and lower it directly to a well-formed
`Aiger19` model in linear `O(N)` time. -/
def flattenAndLowerToAiger19 (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (blackboxMods : Std.HashSet String := {}) :
    Except String Aiger19 := do
  let (flatMod, flatLib) ← flattenDesign design topName lib blackboxMods
  lowerNetlistToAiger19 flatMod flatLib

/-- Soundness of multi-level hierarchical flattening + lowering (`<= std3`):
whenever `flattenAndLowerDesign` succeeds with `lc`, `lc.aig.Wf` holds and `lc.toSeqCircuit`
matches gate-by-gate `evalNetlistNext true` / `evalNetlistOut` bit-for-bit. -/
theorem flattenAndLowerDesign_sound (design : Array NetModule) (topName : String)
    (lib : CellLib) (blackboxMods : Std.HashSet String) (lc : LoweredCircuit)
    (h : flattenAndLowerDesign design topName lib blackboxMods = .ok lc) :
    lc.aig.Wf ∧
    (∀ inp st, lc.toSeqCircuit.nextState inp st = evalNetlistNext true lc.elabNet inp st) ∧
    (∀ inp st, lc.toSeqCircuit.outFn inp st = evalNetlistOut lc.elabNet inp st) := by
  unfold flattenAndLowerDesign at h
  cases hfl : flattenDesign design topName lib blackboxMods with
  | error e => simp [hfl, bind, Except.bind] at h
  | ok pair =>
    simp only [hfl, bind, Except.bind] at h
    exact lower_step_sound pair.1 pair.2 lc h

/-- Soundness of multi-level hierarchical flattening + `Aiger19` lowering (`<= std3`). -/
theorem flattenAndLowerToAiger19_sound (design : Array NetModule) (topName : String)
    (lib : CellLib) (blackboxMods : Std.HashSet String) (g19 : Aiger19)
    (h : flattenAndLowerToAiger19 design topName lib blackboxMods = .ok g19) :
    g19.Wf ∧ g19.cons.size = 0 ∧
    ∃ lc : LoweredCircuit, flattenAndLowerDesign design topName lib blackboxMods = .ok lc ∧
      g19.base.I = lc.elabNet.piIds.size ∧
      g19.base.L = lc.elabNet.flops.size ∧
      g19.base.O = lc.elabNet.poSigs.size ∧
      (∀ (inp : Bits lc.elabNet.piIds.size) (st : Bits lc.elabNet.flops.size)
          (hI : lc.elabNet.piIds.size = g19.base.I) (hL : lc.elabNet.flops.size = g19.base.L),
        (∀ i : Fin lc.elabNet.flops.size,
          g19.base.evalLit (Bits.cast hI inp) (Bits.cast hL st)
            (g19.base.latchNext.getD i.val 0) = evalNetlistNext true lc.elabNet inp st i) ∧
        (∀ j : Fin lc.elabNet.poSigs.size,
          g19.base.evalLit (Bits.cast hI inp) (Bits.cast hL st)
            (g19.base.outs.getD j.val 0) = evalNetlistOut lc.elabNet inp st j)) := by
  unfold flattenAndLowerToAiger19 at h
  cases hfl : flattenDesign design topName lib blackboxMods with
  | error e => simp [hfl, bind, Except.bind] at h
  | ok pair =>
    simp only [hfl, bind, Except.bind] at h
    have hs := lowerNetlistToAiger19_sound pair.1 pair.2 g19 h
    rcases hs with ⟨hwf, hcons, lc, hlc, hI, hL, hO, heval⟩
    refine ⟨hwf, hcons, lc, ?_, hI, hL, hO, heval⟩
    simp [flattenAndLowerDesign, hfl, bind, Except.bind, hlc]

end

public section

/-- Every hierarchical design lowered via `flattenAndLowerDesign` satisfies
`checkSingleClockDomain` across all flattened leaf and submodule flops (`<= std3`). -/
theorem flattenAndLowerDesign_singleClockDomain (design : Array NetModule) (topName : String)
    (lib : CellLib) (blackboxMods : Std.HashSet String) (lc : LoweredCircuit)
    (h : flattenAndLowerDesign design topName lib blackboxMods = .ok lc) :
    checkSingleClockDomain lc.trace = .ok () := by
  unfold flattenAndLowerDesign at h
  cases hfl : flattenDesign design topName lib blackboxMods with
  | error _ => simp [hfl, bind, Except.bind] at h
  | ok pair =>
    simp only [hfl, bind, Except.bind] at h
    exact lowerNetlist_singleClockDomain h

end

end LeanQbe.T.Examples.Cec.Netlist.Hier
