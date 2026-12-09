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
# Multi-Module Hierarchical Structural Verilog Core Bridge (`Cec.Netlist.HierCore`)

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
- **Core Data & Field-Mask Foundations:** core `@[expose]` types, port-layout extraction,
  AIG per-field mask computation, and field-dependency soundness theorems re-exported by
  `Cec.Netlist.Hier`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.Hier

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist


public section

/-! ## 1. Multi-Module Structural Verilog Parser & Instance Classification -/

end

@[expose] public section

/-- Classified instance inside a structural Verilog module: either a leaf primitive
cell in `CellLib` or a hierarchical submodule instance present in the design. -/
inductive HierInst where
  | leaf (inst : CellInst) (kind : CellKind)
  | submod (inst : CellInst)

/-- Parsed structural Verilog module with instances partitioned into leaf primitive cells
(`leafInsts`) and hierarchical submodule instances (`subInsts`). -/
structure NetModule where
  raw : NetlistModule
  leafInsts : List CellInst
  subInsts : List CellInst
  classifiedInsts : List HierInst

end

public section

namespace NetModule

/-- Module name. -/
@[expose] def name (m : NetModule) : String := m.raw.name

/-- View the module retaining only leaf primitive cell instances. -/
@[expose] def toLeafModule (m : NetModule) : NetlistModule :=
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

end

@[expose] public section

/-- Validated input and output `PortLayout`s extracted from a module's declared scalar and
bus (`[msb:lsb]`) ports. -/
structure ModulePortLayout where
  moduleName : String
  inDecls : List NetDecl
  outDecls : List NetDecl
  inLayout : PortLayout (inDecls.map (·.width)).sum
  outLayout : PortLayout (outDecls.map (·.width)).sum

end

public section

namespace ModulePortLayout

/-- Bit-level `BlackboxIface` matching `inLayout` and `outLayout`. -/
@[expose] def iface (pl : ModulePortLayout) : BlackboxIface :=
  ⟨(pl.inDecls.map (·.width)).sum, (pl.outDecls.map (·.width)).sum⟩

/-- Look up the input field index corresponding to declared input port `portName`. -/
@[expose] def inFieldIndex? (pl : ModulePortLayout) (portName : String) :
    Option (Fin pl.inLayout.fields.size) :=
  (List.finRange pl.inLayout.fields.size).find? fun f =>
    match pl.inDecls[f.val]? with
    | some d => d.name == portName
    | none => false

/-- Look up the output field index corresponding to declared output port `portName`. -/
@[expose] def outFieldIndex? (pl : ModulePortLayout) (portName : String) :
    Option (Fin pl.outLayout.fields.size) :=
  (List.finRange pl.outLayout.fields.size).find? fun g =>
    match pl.outDecls[g.val]? with
    | some d => d.name == portName
    | none => false

end ModulePortLayout

namespace Detail

@[expose] def checkNoDupStrings (label modName : String) :
    List String → List String → Except String Unit
  | _, [] => .ok ()
  | seen, p :: rest =>
    if seen.contains p then
      .error s!"duplicate {label} `{p}` in module `{modName}`"
    else
      checkNoDupStrings label modName (p :: seen) rest

@[expose] def checkDeclsPureAux (modName : String) (ports : List String)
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

@[expose] def validateModuleDeclsPure (m : NetlistModule) : Except String Unit := do
  checkNoDupStrings "port" m.name [] m.ports
  checkDeclsPureAux m.name m.ports [] [] m.decls

@[expose] def collectPortDeclsAux (m : NetlistModule) :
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
@[expose] def extractPortDecls (m : NetlistModule) :
    Except String (List NetDecl × List NetDecl) := do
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
@[expose] def modulePortLayout (m : NetlistModule) : Except String ModulePortLayout :=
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
@[expose] def SubsetMask (a b : Nat) : Prop :=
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
@[expose] def initMasks (A : Nat) (atomField : Nat → Option Nat) : Array Nat :=
  Array.ofFn (n := A + 1) fun i =>
    if i.val == 0 then 0
    else match atomField i.val with
      | some fId => 1 <<< fId
      | none => 0

/-- One bottom-up propagation step computing the union of operand field masks for an AND gate. -/
@[expose] def maskStep (acc : Array Nat) (gate : UInt32 × UInt32) : Array Nat :=
  let m1 := acc.getD (gate.1 >>> 1).toNat 0
  let m2 := acc.getD (gate.2 >>> 1).toNat 0
  acc.push (m1 ||| m2)

/-- Compute a bitmask of tracked input fields reaching every AIG node `0 .. g.A + g.nodes.size`. -/
@[expose] def computeAigFieldMasks (g : Aig) (atomField : Nat → Option Nat) : Array Nat :=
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
  rw [Array.getD_eq_getD_getElem?]
  change (Array.ofFn (n := g.A + 1) fun i =>
      if i.val == 0 then 0
      else match atomField i.val with | some fId => 1 <<< fId | none => 0)[a]?.getD 0 = _
  rw [Array.getElem?_eq_getElem hOfFn, Option.getD_some, Array.getElem_ofFn]
  cases atomField a <;> simp only [hne, Bool.false_eq_true, ↓reduceIte]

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
@[expose] def subAtomField {nIn : Nat} (inLayout : PortLayout nIn) (a : Nat) : Option Nat :=
  if h : 1 ≤ a ∧ a - 1 < nIn then
    some (ownerField inLayout ⟨a - 1, h.2⟩).val
  else
    none

/-- Compute per-output-field dependency masks from a lowered submodule AIG and `outLits`. -/
@[expose] def computeSubFieldMasks {nIn nOut : Nat} (g : Aig)
    (inLayout : PortLayout nIn) (outLayout : PortLayout nOut)
    (outLits : Array UInt32) : Array Nat :=
  let nodeMasks := computeAigFieldMasks g (subAtomField inLayout)
  Array.ofFn (n := outLayout.fields.size) fun gIdx =>
    let sp := outLayout.fields[gIdx]
    (List.range sp.width).foldl (fun acc m =>
      let lit := outLits.getD (sp.offset + m) 0
      acc ||| nodeMasks.getD (lit >>> 1).toNat 0) 0

/-- Construct a `SeqCircuit` directly from an `ElabNetlist` and its lowered AIG outputs. -/
@[expose] def mkElabSeqCircuit (nl : ElabNetlist) (g : Aig) (nextLits outLits : Array UInt32) :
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
@[expose] def readGlueAtomField {k : Nat} (ifaces : Fin k → BlackboxIface)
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
  | zero => cases hEq
  | succ m ih =>
    by_cases hlt : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m
    · change (if hlt' : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m then
          readGlueAtomField ifaces outLayouts topNIn m (Nat.le_of_lt hm) idx hlt'
        else
          have hm' : m < k := hm
          let off := idx - (topNIn + prefixSum (fun s => (ifaces s).nOut) m)
          have hoff : off < (ifaces ⟨m, hm'⟩).nOut := by
            have hps := prefixSum_succ_lt (fun s => (ifaces s).nOut) hm'
            omega
          let g := ownerField (outLayouts ⟨m, hm'⟩) ⟨off, hoff⟩
          some (prefixSum (fun s => (outLayouts s).fields.size) m + g.val)) = some fId at hEq
      simp only [hlt, ↓reduceDIte] at hEq
      exact ih (Nat.le_of_lt hm) _ hEq
    · have hm' : m < k := hm
      let s : Fin k := ⟨m, hm'⟩
      let off := idx - (topNIn + prefixSum (fun t => (ifaces t).nOut) m)
      have hoff : off < (ifaces s).nOut := by
        have hps := prefixSum_succ_lt (fun t => (ifaces t).nOut) hm'
        rw [hps] at hB
        dsimp only [s]
        omega
      change (if hlt' : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m then
          readGlueAtomField ifaces outLayouts topNIn m (Nat.le_of_lt hm) idx hlt'
        else
          some (prefixSum (fun t => (outLayouts t).fields.size) m +
            (ownerField (outLayouts s) ⟨off, hoff⟩).val)) = some fId at hEq
      simp only [hlt, ↓reduceDIte, Option.some.injEq] at hEq
      refine ⟨s, ⟨off, hoff⟩, ?_, hEq.symm⟩
      dsimp only [s, off]
      omega

/-- Atom-to-field map for a top-level glue AIG. -/
@[expose] def glueAtomField {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn : Nat)
    (a : Nat) : Option Nat :=
  if h : 1 ≤ a ∧ a - 1 < topNIn + prefixSum (fun s => (ifaces s).nOut) k then
    readGlueAtomField ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1) h.2
  else
    none

/-- Compute per-slot-input-field dependency masks for a top-level glue AIG. -/
@[expose] def computeGlueFieldMasks {k : Nat} (ifaces : Fin k → BlackboxIface)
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
@[expose] def mkElabGlueCircuit {k : Nat} (ifaces : Fin k → BlackboxIface)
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
      change (if h : 1 ≤ a ∧ a - 1 < topNIn + prefixSum (fun s => (ifaces s).nOut) k then
        readGlueAtomField ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1) h.2 else none) = _
      exact dite_eq_left_of_eq_true (eq_true haRange)
    rw [hIf] at hMatch
    have haNe0 : (a == 0) = false := beq_false_of_ne (by omega : a ≠ 0)
    have haPi : a - 1 < glueElab.piIds.size := by rw [hIn]; exact haRange.2
    change (if (a == 0) = true then false
      else if h1 : a - 1 < glueElab.piIds.size then
        (Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp out1)) ⟨a - 1, h1⟩
      else if h2 : a - 1 - glueElab.piIds.size < glueElab.flops.size then
        gSt ⟨a - 1 - glueElab.piIds.size, h2⟩
      else false) =
      (if (a == 0) = true then false
      else if h1 : a - 1 < glueElab.piIds.size then
        (Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp out2)) ⟨a - 1, h1⟩
      else if h2 : a - 1 - glueElab.piIds.size < glueElab.flops.size then
        gSt ⟨a - 1 - glueElab.piIds.size, h2⟩
      else false)
    simp only [haNe0, Bool.false_eq_true, ↓reduceIte, haPi, ↓reduceDIte, Bits.cast_apply]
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
            by_cases hlt : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m
            · change (if hlt' : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m then
                  readGlueAtomField ifaces outLayouts topNIn m (Nat.le_of_lt hm) idx hlt'
                else _) ≠ none
              simp only [hlt, ↓reduceDIte]
              exact ih (Nat.le_of_lt hm) idx hlt hGe'
            · change (if hlt' : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m then _
                else some _) ≠ none
              simp only [hlt, ↓reduceDIte]
              intro hN; cases hN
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
    change (if (a == 0) = true then false
      else if h1 : a - 1 < glueElab.piIds.size then p1 ⟨a - 1, h1⟩
      else if h2 : a - 1 - glueElab.piIds.size < glueElab.flops.size then
        gSt ⟨a - 1 - glueElab.piIds.size, h2⟩
      else false) =
      (if (a == 0) = true then false
      else if h1 : a - 1 < glueElab.piIds.size then p2 ⟨a - 1, h1⟩
      else if h2 : a - 1 - glueElab.piIds.size < glueElab.flops.size then
        gSt ⟨a - 1 - glueElab.piIds.size, h2⟩
      else false)
    simp only [haNe0, Bool.false_eq_true, ↓reduceIte, hNotPi, ↓reduceDIte]

/-! ## 4. Kernel-Reducible Hierarchical Lowering, Constant Pins & Soundness Theorems -/

/-- Constant-tied input pin constraints extracted from `glueElab.poSigs` for slot `s`:
every entry `(i, b)` indicates bit `i` of child `s`'s input vector is tied to `1'b0`/`1'b1`. -/
@[expose] def slotConstPins {k : Nat} (ifaces : Fin k → BlackboxIface)
    (topNOut : Nat) (poSigs : Array NetSig) (s : Fin k) :
    List (Fin (ifaces s).nIn × Bool) :=
  (List.finRange (ifaces s).nIn).filterMap fun i =>
    let idx := topNOut + prefixSum (fun t => (ifaces t).nIn) s.val + i.val
    match poSigs[idx]? with
    | some (.const b) => some (i, b)
    | _ => none

/-- Predicate asserting child input `inp'` satisfies all constant-pin ties `(i, b) ∈ pins`. -/
@[expose] def ConstPinsAssume {n : Nat} (pins : List (Fin n × Bool)) (inp' : Bits n) : Prop :=
  ∀ p ∈ pins, inp' p.1 = p.2

/-- Decidable check that every required constant pin in `req` appears in `actual`. -/
@[expose] def checkConstPinsSubset {n : Nat} (req actual : List (Fin n × Bool)) : Bool :=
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


deriving instance Repr, Inhabited for HierInst, NetModule

end

end LeanQbe.T.Examples.Cec.Netlist.Hier
