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
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.Examples.Cec.Netlist.Hier

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

/-! ## 1. Multi-Module Structural Verilog Parser & Instance Classification -/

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

private def classifyModuleInsts (modNames : Std.HashMap String Unit) (lib : CellLib)
    (m : NetlistModule) : Except String NetModule := do
  let (leaves, subs, classified) ← Netlist.Detail.foldListE m.insts (#[], #[], #[]) fun acc inst =>
    let (leaves, subs, classified) := acc
    match lib.lookup inst.cellType with
    | some k => .ok (leaves.push inst, subs, classified.push (.leaf inst k))
    | none =>
      if (Netlist.Detail.hmStrGet? modNames inst.cellType).isSome then
        if inst.cellType == m.name then
          .error s!"direct recursive instantiation of `{m.name}` on `{inst.instName}`"
        else .ok (leaves, subs.push inst, classified.push (.submod inst))
      else
        .error s!"unknown cell or submodule `{inst.cellType}` in `{m.name}` (`{inst.instName}`)"
  .ok
    { raw := m, leafInsts := leaves.toList
    , subInsts := subs.toList, classifiedInsts := classified.toList }

end Detail

/-- Parse a multi-module structural Verilog source string against a custom `CellLib`,
classifying every instantiation as either a leaf cell in `lib` or a submodule in the design
in linear `O(N)` time. -/
def parseDesignWithLib (lib : CellLib) (src : String) :
    Except String (Array NetModule) := do
  let design ← Netlist.parseDesign src
  let modNames ← Netlist.Detail.foldListE design.modules ({} : Std.HashMap String Unit)
    fun modNames m =>
      if (Netlist.Detail.hmStrGet? modNames m.name).isSome then
        .error s!"duplicate module definition `{m.name}`"
      else .ok (Netlist.Detail.hmStrIns modNames m.name ())
  Netlist.Detail.foldListE design.modules (Array.mkEmpty design.modules.length) fun out m => do
    .ok (out.push (← Detail.classifyModuleInsts modNames lib m))

/-- Parse a multi-module structural Verilog source string using `genericCellLib`. -/
def parseDesign (src : String) : Except String (Array NetModule) :=
  parseDesignWithLib genericCellLib src

/-- Look up a `NetModule` by name in a parsed design array. -/
def findNetModule? (mods : Array NetModule) (name : String) : Option NetModule :=
  mods.find? (fun m => m.raw.name == name)

/-! ## 2. Automatic `PortLayout` Extraction (`modulePortLayout`) -/

/-- Every declared scalar or `[msb:lsb]` vector net has strictly positive bit width. -/
theorem netDecl_width_pos (d : NetDecl) : 0 < d.width := by
  unfold NetDecl.width
  cases d.range with
  | none => exact Nat.zero_lt_one
  | some r =>
    unfold BitRange.width
    by_cases h : r.lsb ≤ r.msb
    · simp only [h, ↓reduceIte]; exact Nat.succ_pos _
    · simp only [h, ↓reduceIte]; exact Nat.succ_pos _

/-- Every bit-width list extracted from net declarations consists of positive widths. -/
theorem widths_pos_of_decls (ds : List NetDecl) : ∀ w ∈ ds.map (·.width), 0 < w := by
  intro w hw; rcases List.mem_map.mp hw with ⟨d, _, rfl⟩; exact netDecl_width_pos d

/-- Number of expanded bit indices of a `NetDecl` equals its `width`. -/
theorem netDecl_indices_length (d : NetDecl) : d.indices.length = d.width := by
  unfold NetDecl.indices NetDecl.width
  cases d.range with
  | none => rfl
  | some r =>
    unfold BitRange.indices BitRange.width
    by_cases h : r.lsb ≤ r.msb
    · simp only [h, ↓reduceIte, List.length_map, List.length_range]
    · simp only [h, ↓reduceIte, List.length_map, List.length_range]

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

private def findPortFieldIdx? (n : Nat) (decls : List NetDecl) (portName : String) :
    Option (Fin n) :=
  (List.finRange n).find? fun f =>
    match decls[f.val]? with | some d => d.name == portName | none => false

/-- Look up the input field index corresponding to declared input port `portName`. -/
def inFieldIndex? (pl : ModulePortLayout) (portName : String) :
    Option (Fin pl.inLayout.fields.size) :=
  findPortFieldIdx? pl.inLayout.fields.size pl.inDecls portName

/-- Look up the output field index corresponding to declared output port `portName`. -/
def outFieldIndex? (pl : ModulePortLayout) (portName : String) :
    Option (Fin pl.outLayout.fields.size) :=
  findPortFieldIdx? pl.outLayout.fields.size pl.outDecls portName

end ModulePortLayout

namespace Detail

def declErr (a b c : String) : String := a ++ b ++ c

@[expose] def checkNoDupStrings (label modName : String)
    (seen ps : List String) : Except String Unit :=
  match ps.foldl (fun (acc : Except String (List String)) p =>
    match acc with
    | .error e => .error e
    | .ok s =>
      if s.contains p then
        .error (declErr ("duplicate " ++ label ++ " `") p ("` in module `" ++ modName ++ "`"))
      else .ok (p :: s)) (.ok seen) with
  | .error e => .error e
  | .ok _ => .ok ()

@[expose] def checkDeclsPureAux (modName : String) (ports : List String)
    (seenWire seenPort ds : List NetDecl) : Except String Unit :=
  let checkRange (other : List NetDecl) (d : NetDecl) : Bool :=
    match other.find? (fun x => x.name == d.name) with
    | some o => o.range != d.range
    | none => false
  match ds.foldl (fun (acc : Except String (List NetDecl × List NetDecl)) d =>
    match acc with
    | .error e => .error e
    | .ok (sw, sp) =>
      match d.dir with
      | none =>
        if sw.any (fun w => w.name == d.name) then
          .error (declErr "duplicate wire declaration `" d.name modName)
        else match checkRange sp d with
          | true => .error (declErr "conflicting declaration width/range for `" d.name modName)
          | false => .ok (d :: sw, sp)
      | some _ =>
        if !ports.isEmpty && !ports.contains d.name then
          .error (declErr "port declaration `" d.name modName)
        else if sp.any (fun p => p.name == d.name) then
          .error (declErr "duplicate or conflicting port declaration `" d.name modName)
        else match checkRange sw d with
          | true => .error (declErr "conflicting declaration width/range for `" d.name modName)
          | false => .ok (sw, d :: sp)) (.ok (seenWire, seenPort)) with
  | .error e => .error e
  | .ok _ => .ok ()

@[expose] def validateModuleDeclsPure (m : NetlistModule) : Except String Unit := do
  checkNoDupStrings "port" m.name [] m.ports
  checkDeclsPureAux m.name m.ports [] [] m.decls

@[expose] def collectPortDeclsAux (m : NetlistModule)
    (portNames : List String) (insRev outsRev : List NetDecl) :
    Except String (List NetDecl × List NetDecl) :=
  match portNames.foldl (fun (acc : Except String (List NetDecl × List NetDecl)) pName =>
    match acc with
    | .error e => .error e
    | .ok (ir, or_) =>
      match m.findDecl? pName with
      | none => .error (declErr "port `" pName "` in header has no direction declaration")
      | some d =>
        match d.dir with
        | none => .error (declErr "port `" pName "` lacks input/output direction")
        | some .inout =>
          .error (declErr "inout port `" pName "` is not supported in 2-valued lowering")
        | some .input => .ok (d :: ir, or_)
        | some .output => .ok (ir, d :: or_)) (.ok (insRev, outsRev)) with
  | .error e => .error e
  | .ok (ir, or_) => .ok (ir.reverse, or_.reverse)

end Detail

/-- Extract ordered input and output port declarations from a `NetlistModule` without
`HashMap` (kernel-reducible). -/
@[expose] def extractPortDecls (m : NetlistModule) :
    Except String (List NetDecl × List NetDecl) := do
  Detail.validateModuleDeclsPure m
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else m.ports
  Detail.collectPortDeclsAux m portNames [] []

/-- Linear `O(P + D)` `HashMap`-backed port declaration extraction for large modules. -/
def extractPortDeclsFast (m : NetlistModule) : Except String (List NetDecl × List NetDecl) := do
  let decls ← validateModuleDecls m
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else m.ports
  let (ins, outs) ← Netlist.Detail.foldListE portNames (#[], #[]) fun acc pName =>
    match Netlist.Detail.hmStrGet? decls pName with
    | none => .error s!"port `{pName}` in header has no direction declaration"
    | some d =>
      match d.dir with
      | none => .error s!"port `{pName}` lacks input/output direction"
      | some .inout => .error s!"inout port `{pName}` is not supported in 2-valued lowering"
      | some .input => .ok (acc.1.push d, acc.2)
      | some .output => .ok (acc.1, acc.2.push d)
  .ok (ins.toList, outs.toList)

@[expose] def mkModulePortLayout (name : String) (ins outs : List NetDecl) : ModulePortLayout :=
  { moduleName := name, inDecls := ins, outDecls := outs
  , inLayout := PortLayout.ofWidths (ins.map (·.width)) (widths_pos_of_decls ins)
  , outLayout := PortLayout.ofWidths (outs.map (·.width)) (widths_pos_of_decls outs) }

/-- Automatically turn a module's declared scalar and `[msb:lsb]` bus ports into validated
`FieldCompose.PortLayout`s via `PortLayout.ofWidths`. -/
@[expose] def modulePortLayout (m : NetlistModule) : Except String ModulePortLayout :=
  match extractPortDecls m with
  | .error e => .error e
  | .ok (ins, outs) => .ok (mkModulePortLayout m.name ins outs)

/-- Linear `O(P + D)` `HashMap`-backed `ModulePortLayout` extraction for large modules. -/
def modulePortLayoutFast (m : NetlistModule) : Except String ModulePortLayout := do
  let (ins, outs) ← extractPortDeclsFast m
  .ok (mkModulePortLayout m.name ins outs)

/-- Convenience wrapper extracting `ModulePortLayout` from a classified `NetModule`. -/
def NetModule.portLayout (m : NetModule) : Except String ModulePortLayout :=
  modulePortLayout m.raw

/-! ## 3. AIG Per-Field Dependency Extraction & Soundness -/

/-- Bitwise subset relation on `Nat` bitmasks. -/
@[expose] def SubsetMask (a b : Nat) : Prop :=
  ∀ f : Nat, a.testBit f = true → b.testBit f = true

theorem subsetMask_refl (a : Nat) : SubsetMask a a := fun _ h => h

theorem subsetMask_lor_left {a b m : Nat} (h : SubsetMask (a ||| b) m) : SubsetMask a m :=
  fun f hf => h f (by rw [Nat.testBit_or, hf]; rfl)

theorem subsetMask_lor_right {a b m : Nat} (h : SubsetMask (a ||| b) m) : SubsetMask b m :=
  fun f hf => h f (by rw [Nat.testBit_or, hf, Bool.or_true])

theorem subsetMask_lor_mono_left (a b : Nat) : SubsetMask a (a ||| b) :=
  fun f hf => by rw [Nat.testBit_or, hf]; rfl

theorem subsetMask_lor_mono_right (a b : Nat) : SubsetMask b (a ||| b) :=
  fun f hf => by rw [Nat.testBit_or, hf, Bool.or_true]

theorem subsetMask_trans {a b c : Nat} (h1 : SubsetMask a b) (h2 : SubsetMask b c) :
    SubsetMask a c :=
  fun f hf => h2 f (h1 f hf)

theorem subsetMask_shiftLeft_one {f0 m : Nat} (h : SubsetMask (1 <<< f0) m) :
    m.testBit f0 = true :=
  h f0 (by rw [Nat.testBit_shiftLeft, decide_eq_true (Nat.le_refl f0), Nat.sub_self]; rfl)

/-- Initial node bitmask array of length `A + 1` assigning `1 <<< fId` to tracked atoms. -/
@[expose] def initMasks (A : Nat) (atomField : Nat → Option Nat) : Array Nat :=
  Array.ofFn (n := A + 1) fun i =>
    if i.val == 0 then 0
    else match atomField i.val with | some fId => 1 <<< fId | none => 0

/-- One bottom-up propagation step computing the union of operand field masks for an AND gate. -/
@[expose] def maskStep (acc : Array Nat) (gate : UInt32 × UInt32) : Array Nat :=
  let m1 := acc.getD (gate.1 >>> 1).toNat 0
  let m2 := acc.getD (gate.2 >>> 1).toNat 0
  acc.push (m1 ||| m2)

/-- Compute a bitmask of tracked input fields reaching every AIG node `0 .. g.A + g.nodes.size`. -/
@[expose] def computeAigFieldMasks (g : Aig) (atomField : Nat → Option Nat) : Array Nat :=
  g.nodes.foldl maskStep (initMasks g.A atomField)

private theorem array_ofFn_getD {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Fin n) :
    (Array.ofFn f).getD i.val d = f i := by
  have hlt : i.val < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact i.isLt
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    Array.getElem_ofFn]

private theorem array_push_getD_lt {α : Type} (arr : Array α) (v d : α) {n : Nat}
    (hn : n < arr.size) : (arr.push v).getD n d = arr.getD n d := by
  have hlt : n < (arr.push v).size := by rw [Array.size_push]; exact Nat.lt_succ_of_lt hn
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    Array.getElem_push_lt hn, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn,
    Option.getD_some]

private theorem array_push_getD_eq {α : Type} (arr : Array α) (v d : α) :
    (arr.push v).getD arr.size d = v := by
  have hlt : arr.size < (arr.push v).size := by rw [Array.size_push]; exact Nat.lt_succ_self _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    Array.getElem_push_eq]

private theorem foldl_maskStep_getD_lt (gs : List (UInt32 × UInt32)) (acc : Array Nat)
    {n : Nat} (hn : n < acc.size) :
    (gs.foldl maskStep acc).getD n 0 = acc.getD n 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    change (gs.foldl maskStep (maskStep acc g)).getD n 0 = acc.getD n 0
    have hn' : n < (maskStep acc g).size := by
      dsimp only [maskStep]; rw [Array.size_push]; exact Nat.lt_succ_of_lt hn
    rw [ih (maskStep acc g) hn']
    exact array_push_getD_lt acc _ 0 hn

private theorem foldl_maskStep_gate (gs : List (UInt32 × UInt32)) (acc : Array Nat)
    (hwf : ∀ i (_hi : i < gs.length),
      (gs[i].1 >>> 1).toNat < acc.size + i ∧ (gs[i].2 >>> 1).toNat < acc.size + i)
    {i : Nat} (hi : i < gs.length) :
    (gs.foldl maskStep acc).getD (acc.size + i) 0 =
      (gs.foldl maskStep acc).getD (gs[i].1 >>> 1).toNat 0 |||
      (gs.foldl maskStep acc).getD (gs[i].2 >>> 1).toNat 0 := by
  induction gs generalizing acc i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons g0 gs ih =>
    change (gs.foldl maskStep (maskStep acc g0)).getD (acc.size + i) 0 =
      (gs.foldl maskStep (maskStep acc g0)).getD ((g0 :: gs)[i].1 >>> 1).toNat 0 |||
      (gs.foldl maskStep (maskStep acc g0)).getD ((g0 :: gs)[i].2 >>> 1).toNat 0
    have h0 : (g0.1 >>> 1).toNat < acc.size ∧ (g0.2 >>> 1).toNat < acc.size := by
      have h0' := hwf 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at h0'; exact h0'
    have hMaskSz : (maskStep acc g0).size = acc.size + 1 := by
      dsimp only [maskStep]; exact Array.size_push _
    cases i with
    | zero =>
      rw [Nat.add_zero]
      change (gs.foldl maskStep (maskStep acc g0)).getD acc.size 0 =
        (gs.foldl maskStep (maskStep acc g0)).getD (g0.1 >>> 1).toNat 0 |||
        (gs.foldl maskStep (maskStep acc g0)).getD (g0.2 >>> 1).toNat 0
      rw [foldl_maskStep_getD_lt gs _ (hMaskSz ▸ Nat.lt_succ_self _),
        foldl_maskStep_getD_lt gs _ (hMaskSz ▸ Nat.lt_succ_of_lt h0.1),
        foldl_maskStep_getD_lt gs _ (hMaskSz ▸ Nat.lt_succ_of_lt h0.2)]
      dsimp only [maskStep]
      rw [array_push_getD_eq, array_push_getD_lt acc _ 0 h0.1, array_push_getD_lt acc _ 0 h0.2]
    | succ i' =>
      have hwf' : ∀ k (_hk : k < gs.length),
          (gs[k].1 >>> 1).toNat < (maskStep acc g0).size + k ∧
          (gs[k].2 >>> 1).toNat < (maskStep acc g0).size + k := fun k hk => by
        rw [hMaskSz, Nat.add_right_comm]; exact hwf (k + 1) (Nat.succ_lt_succ hk)
      have ihRes := ih (maskStep acc g0) hwf' (Nat.lt_of_succ_lt_succ hi)
      rw [hMaskSz, Nat.add_right_comm] at ihRes
      exact ihRes

theorem computeAigFieldMasks_atom (g : Aig) (atomField : Nat → Option Nat)
    {a : Nat} (ha1 : 1 ≤ a) (ha2 : a ≤ g.A) :
    (computeAigFieldMasks g atomField).getD a 0 =
      match atomField a with | some fId => 1 <<< fId | none => 0 := by
  unfold computeAigFieldMasks; rw [← Array.foldl_toList]
  have haLt : a < g.A + 1 := Nat.lt_succ_of_le ha2
  have haInit : a < (initMasks g.A atomField).size := by
    unfold initMasks; rw [Array.size_ofFn]; exact haLt
  rw [foldl_maskStep_getD_lt g.nodes.toList (initMasks g.A atomField) haInit]
  unfold initMasks; rw [array_ofFn_getD _ 0 ⟨a, haLt⟩]
  change (if (a == 0) = true then 0 else _) = _
  rw [beq_false_of_ne (Nat.ne_of_gt ha1)]; rfl

theorem computeAigFieldMasks_gate {g : Aig} (hwf : g.Wf) (atomField : Nat → Option Nat)
    {i : Nat} (hi : i < g.nodes.size) :
    (computeAigFieldMasks g atomField).getD (g.A + 1 + i) 0 =
      (computeAigFieldMasks g atomField).getD (g.nodes[i].1 >>> 1).toNat 0 |||
      (computeAigFieldMasks g atomField).getD (g.nodes[i].2 >>> 1).toNat 0 := by
  unfold computeAigFieldMasks; rw [← Array.foldl_toList]
  have hsz : (initMasks g.A atomField).size = g.A + 1 := Array.size_ofFn
  have hRes := foldl_maskStep_gate g.nodes.toList (initMasks g.A atomField)
    (fun k hk => by rw [hsz]; exact hwf k hk) hi
  rw [hsz] at hRes; exact hRes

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
  refine Nat.strongRecOn (motive := fun n =>
    SubsetMask ((computeAigFieldMasks g atomField).getD n 0) allowedMask →
      g.evalNode ρ₁ n = g.evalNode ρ₂ n) n ?_
  intro n ih hSub
  by_cases hn0 : n = 0
  · subst hn0; rw [Aig.evalNode_zero, Aig.evalNode_zero]
  · by_cases hnA : n ≤ g.A
    · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [Aig.evalNode_atom g ρ₁ h1 hnA, Aig.evalNode_atom g ρ₂ h1 hnA]
      apply hAtoms n h1 hnA
      rw [computeAigFieldMasks_atom g atomField h1 hnA] at hSub
      cases hAF : atomField n with
      | none => trivial
      | some fId => rw [hAF] at hSub; exact subsetMask_shiftLeft_one hSub
    · by_cases hnBound : n < g.A + 1 + g.nodes.size
      · have hge : g.A + 1 ≤ n := Nat.lt_of_not_le hnA
        let i := n - (g.A + 1)
        have hi : i < g.nodes.size := Nat.sub_lt_left_of_lt_add hge hnBound
        have hnEq : n = g.A + 1 + i := (Nat.add_sub_of_le hge).symm
        rw [hnEq, Aig.evalNode_gate hwf ρ₁ hi, Aig.evalNode_gate hwf ρ₂ hi]
        have hmGate := computeAigFieldMasks_gate hwf atomField hi
        rw [← hnEq] at hmGate; rw [hmGate] at hSub
        unfold Aig.evalLit
        rw [ih _ (hnEq ▸ (hwf i hi).1) (subsetMask_lor_left hSub),
            ih _ (hnEq ▸ (hwf i hi).2) (subsetMask_lor_right hSub)]
      · have hle : g.A + 1 + g.nodes.size ≤ n := Nat.le_of_not_lt hnBound
        unfold Aig.evalNode
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_none (by rw [Aig.evalNodes_size]; exact hle),
          Array.getElem?_eq_none (by rw [Aig.evalNodes_size]; exact hle)]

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
    intro xs; induction xs with
    | nil => exact subsetMask_refl
    | cons _ _ ih => intro _; exact subsetMask_trans (subsetMask_lor_mono_left _ _) (ih _)
  have hMem : ∀ (xs : List Nat) (a0 : Nat) (k : Nat), k ∈ xs →
      SubsetMask (nodeMasks.getD ((lits.getD (start + k) 0) >>> 1).toNat 0)
        (xs.foldl (fun a m =>
          a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0) a0) := by
    intro xs; induction xs with
    | nil => intro _ _ hk; cases hk
    | cons _ xs ih =>
      intro _ k hk
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact subsetMask_trans (subsetMask_lor_mono_right _ _) (hMono xs _)
      · exact ih _ k hmem
  exact fun k hk => hMem (List.range width) acc k (List.mem_range.mpr hk)

private theorem encodeEnv_pi (nl : ElabNetlist) (inp : Bits nl.piIds.size)
    (st : Bits nl.flops.size) {a : Nat} (ha1 : 1 ≤ a) (haPi : a - 1 < nl.piIds.size) :
    encodeEnv nl inp st a = inp ⟨a - 1, haPi⟩ := by
  unfold encodeEnv
  rw [beq_false_of_ne (Nat.ne_of_gt ha1), if_neg_false, dite_eq_left_of_eq_true (eq_true haPi)]
where
  if_neg_false {α : Type} {x y : α} : (if false = true then x else y) = y := rfl

private theorem encodeEnv_nonPi (nl : ElabNetlist) (inp1 inp2 : Bits nl.piIds.size)
    (st : Bits nl.flops.size) {a : Nat} (ha1 : 1 ≤ a) (hNotPi : ¬ a - 1 < nl.piIds.size) :
    encodeEnv nl inp1 st a = encodeEnv nl inp2 st a := by
  unfold encodeEnv
  rw [beq_false_of_ne (Nat.ne_of_gt ha1), if_neg_false, if_neg_false,
    dite_eq_right_of_eq_false (eq_false hNotPi), dite_eq_right_of_eq_false (eq_false hNotPi)]
where
  if_neg_false {α : Type} {x y : α} : (if false = true then x else y) = y := rfl

/-- Atom-to-field map for a submodule `nl`: primary input atoms `1 .. nIn` map to their
`ownerField` in `inLayout`, while flop `Q` atoms map to `none`. -/
@[expose] def subAtomField {nIn : Nat} (inLayout : PortLayout nIn) (a : Nat) : Option Nat :=
  if h : 1 ≤ a ∧ a - 1 < nIn then some (ownerField inLayout ⟨a - 1, h.2⟩).val else none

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
  have hjSpan := (FieldSpan.contains_iff _ _).mp hjCont
  let sp := outLayout.fields[gIdx]
  let nodeMasks := computeAigFieldMasks g (subAtomField inLayout)
  have hSub0 := foldl_lor_subsetMask outLits nodeMasks sp.offset sp.width 0
    (j.val - sp.offset) (Nat.sub_lt_left_of_lt_add hjSpan.1 hjSpan.2)
  rw [Nat.add_sub_of_le hjSpan.1] at hSub0
  have hMaskGet : masks.getD gIdx.val 0 = _ := array_ofFn_getD _ 0 gIdx
  refine evalLit_agree_of_mask hwf (subAtomField inLayout) (masks.getD gIdx.val 0)
    (encodeEnv nl (Bits.cast hIn.symm inp1) st)
    (encodeEnv nl (Bits.cast hIn.symm inp2) st) ?_ (outLits.getD j.val 0) (hMaskGet ▸ hSub0)
  intro a ha1 _ hMatch
  by_cases haIn : 1 ≤ a ∧ a - 1 < iface.nIn
  · have hIf : subAtomField inLayout a = some (ownerField inLayout ⟨a - 1, haIn.2⟩).val :=
      dite_eq_left_of_eq_true (eq_true haIn)
    rw [hIf] at hMatch
    have haPi : a - 1 < nl.piIds.size := hIn.symm ▸ haIn.2
    rw [encodeEnv_pi nl _ st ha1 haPi, encodeEnv_pi nl _ st ha1 haPi]
    exact hAgree (ownerField inLayout ⟨a - 1, haIn.2⟩) hMatch ⟨a - 1, haIn.2⟩
      (ownerField_contains inLayout ⟨a - 1, haIn.2⟩)
  · exact encodeEnv_nonPi nl _ _ st ha1 (fun hlt => haIn ⟨ha1, hIn ▸ hlt⟩)

private def readGlueAtomStep {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn idx : Nat)
    (s : Fin k) (acc : Option Nat) : Option Nat :=
  match acc with
  | some r => some r
  | none =>
    let base := topNIn + prefixSum (fun t => (ifaces t).nOut) s.val
    if _hge : base ≤ idx then
      if hlt : idx - base < (ifaces s).nOut then
        some (prefixSum (fun t => (outLayouts t).fields.size) s.val +
          (ownerField (outLayouts s) ⟨idx - base, hlt⟩).val)
      else none
    else none

/-- Recursive atom-to-field lookup mirroring `Compose.readPacked`: primary input indices
`< topNIn` map to `none`, while child slot `s` output bit `j` maps to its global output field
ID `prefixSum outFields s.val + (ownerField (outLayouts s) j).val`. -/
private def readGlueAtomField {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn : Nat)
    (m : Nat) (hm : m ≤ k) (idx : Nat)
    (_h : idx < topNIn + prefixSum (fun s => (ifaces s).nOut) m) : Option Nat :=
  Nat.foldRev m (fun i hi acc =>
    readGlueAtomStep ifaces outLayouts topNIn idx ⟨i, Nat.lt_of_lt_of_le hi hm⟩ acc) none

private theorem readGlueAtomStep_cases {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn idx : Nat) (s : Fin k) :
    let base := topNIn + prefixSum (fun t => (ifaces t).nOut) s.val
    (∀ (_hge : base ≤ idx) (hlt : idx - base < (ifaces s).nOut),
      readGlueAtomStep ifaces outLayouts topNIn idx s none =
        some (prefixSum (fun t => (outLayouts t).fields.size) s.val +
          (ownerField (outLayouts s) ⟨idx - base, hlt⟩).val)) ∧
    (∀ (_hge : base ≤ idx) (_hlt : ¬ idx - base < (ifaces s).nOut),
      readGlueAtomStep ifaces outLayouts topNIn idx s none = none) ∧
    (∀ (_hge : ¬ base ≤ idx),
      readGlueAtomStep ifaces outLayouts topNIn idx s none = none) :=
  ⟨fun hge hlt =>
      (dite_eq_left_of_eq_true (eq_true hge)).trans (dite_eq_left_of_eq_true (eq_true hlt)),
   fun hge hlt =>
      (dite_eq_left_of_eq_true (eq_true hge)).trans (dite_eq_right_of_eq_false (eq_false hlt)),
   fun hge => dite_eq_right_of_eq_false (eq_false hge)⟩

private theorem readGlueAtomField_step_aux {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn idx : Nat) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : Option Nat),
      let res := Nat.foldRev m (fun i hi a =>
        readGlueAtomStep ifaces outLayouts topNIn idx ⟨i, Nat.lt_of_lt_of_le hi hm⟩ a) acc
      (∀ r, acc = some r → res = some r) ∧
      (∀ fId, acc = none → res = some fId →
        ∃ (s : Fin k) (j : Fin (ifaces s).nOut),
          idx = topNIn + prefixSum (fun t => (ifaces t).nOut) s.val + j.val ∧
          fId = prefixSum (fun t => (outLayouts t).fields.size) s.val +
            (ownerField (outLayouts s) j).val) ∧
      (acc = none → topNIn ≤ idx → idx < topNIn + prefixSum (fun t => (ifaces t).nOut) m →
        res ≠ none) := by
  intro m; induction m with
  | zero =>
    intro hm acc; dsimp only; rw [Nat.foldRev_zero]
    exact ⟨fun _ hr => hr, fun _ hacc hres => (by rw [hacc] at hres; cases hres),
      fun _ hge hlt => absurd hlt (Nat.not_lt_of_ge hge)⟩
  | succ m ih =>
    intro hm acc; dsimp only; rw [Nat.foldRev_succ]
    let s : Fin k := ⟨m, hm⟩
    let base := topNIn + prefixSum (fun t => (ifaces t).nOut) m
    have hRec := ih (Nat.le_of_lt hm) (readGlueAtomStep ifaces outLayouts topNIn idx s acc)
    have hCases := readGlueAtomStep_cases ifaces outLayouts topNIn idx s
    refine ⟨fun r hr => hRec.1 r (by unfold readGlueAtomStep; rw [hr]), ?_, ?_⟩
    · intro fId hacc hres
      rw [hacc] at hRec hres
      by_cases hge : base ≤ idx
      · by_cases hlt : idx - base < (ifaces s).nOut
        · exact ⟨s, ⟨idx - base, hlt⟩, (Nat.add_sub_of_le hge).symm,
            (Option.some.inj ((hRec.1 _ (hCases.1 hge hlt)).symm.trans hres)).symm⟩
        · exact hRec.2.1 fId (hCases.2.1 hge hlt) hres
      · exact hRec.2.1 fId (hCases.2.2 hge) hres
    · intro hacc hTop hB
      rw [hacc] at hRec ⊢
      by_cases hge : base ≤ idx
      · rw [prefixSum_succ_lt (fun t => (ifaces t).nOut) hm, ← Nat.add_assoc] at hB
        rw [hRec.1 _ (hCases.1 hge (Nat.sub_lt_left_of_lt_add hge hB))]
        intro hN; cases hN
      · exact hRec.2.2 (hCases.2.2 hge) hTop (Nat.lt_of_not_le hge)

/-- Atom-to-field map for a top-level glue AIG. -/
private def glueAtomField {k : Nat} (ifaces : Fin k → BlackboxIface)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut) (topNIn : Nat)
    (a : Nat) : Option Nat :=
  if h : 1 ≤ a ∧ a - 1 < topNIn + prefixSum (fun s => (ifaces s).nOut) k then
    readGlueAtomField ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1) h.2
  else none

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
    packState f gN gSt sSt ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ = gSt i :=
  congrFun (unpackGlue_packState f gN gSt sSt) i

private theorem packState_sub {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : Bits gN)
    (sSt : (s : Fin k) → Bits (f s)) (s : Fin k) (j : Fin (f s)) :
    packState f gN gSt sSt ⟨gN + prefixSum f s.val + j.val,
      Nat.add_assoc _ _ _ ▸ Nat.add_lt_add_left (prefixSum_slot_lt f s j.isLt) _⟩ = sSt s j :=
  congrFun (unpackSub_packState f gN gSt sSt s) j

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
  have hiSpan := (FieldSpan.contains_iff _ _).mp hiCont
  let sp := (inLayouts s').fields[f']
  let slotOff := topNOut + prefixSum (fun t => (ifaces t).nIn) s'.val
  let nodeMasks := computeAigFieldMasks g (glueAtomField ifaces outLayouts topNIn)
  have hSub0 := foldl_lor_subsetMask outLits nodeMasks (slotOff + sp.offset) sp.width 0
    (i.val - sp.offset) (Nat.sub_lt_left_of_lt_add hiSpan.1 hiSpan.2)
  rw [Nat.add_assoc, Nat.add_sub_of_le hiSpan.1] at hSub0
  have hMaskGet : (masks s').getD f'.val 0 = _ := array_ofFn_getD _ 0 f'
  let p1 := Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp out1)
  let p2 := Bits.cast hIn.symm (packState (fun s => (ifaces s).nOut) topNIn inp out2)
  refine evalLit_agree_of_mask hwf (glueAtomField ifaces outLayouts topNIn)
    ((masks s').getD f'.val 0) (encodeEnv glueElab p1 gSt) (encodeEnv glueElab p2 gSt)
    ?_ (outLits.getD (slotOff + i.val) 0) (hMaskGet ▸ hSub0)
  intro a ha1 _ hMatch
  by_cases haRange : 1 ≤ a ∧ a - 1 < topNIn + prefixSum (fun s => (ifaces s).nOut) k
  · have hIf : glueAtomField ifaces outLayouts topNIn a =
        readGlueAtomField ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1) haRange.2 :=
      dite_eq_left_of_eq_true (eq_true haRange)
    rw [hIf] at hMatch
    have haPi : a - 1 < glueElab.piIds.size := hIn.symm ▸ haRange.2
    rw [encodeEnv_pi glueElab p1 gSt ha1 haPi, encodeEnv_pi glueElab p2 gSt ha1 haPi]
    change packState (fun s => (ifaces s).nOut) topNIn inp out1 ⟨a - 1, haRange.2⟩ =
      packState (fun s => (ifaces s).nOut) topNIn inp out2 ⟨a - 1, haRange.2⟩
    by_cases hTop : a - 1 < topNIn
    · exact (packState_top (fun s => (ifaces s).nOut) topNIn inp out1 ⟨a - 1, hTop⟩).trans
        (packState_top (fun s => (ifaces s).nOut) topNIn inp out2 ⟨a - 1, hTop⟩).symm
    · have hAux := readGlueAtomField_step_aux ifaces outLayouts topNIn (a - 1) k
        (Nat.le_refl k) none
      cases hRead : readGlueAtomField ifaces outLayouts topNIn k (Nat.le_refl k) (a - 1)
          haRange.2 with
      | none => exact absurd hRead (hAux.2.2 rfl (Nat.le_of_not_lt hTop) haRange.2)
      | some fId =>
        rw [hRead] at hMatch
        rcases hAux.2.1 fId rfl hRead with ⟨s, j, hIdx, hfId⟩
        have hTest : ((masks s').getD f'.val 0).testBit
            (prefixSum outFields s.val + (ownerField (outLayouts s) j).val) = true := by
          dsimp only [outFields]; rw [← hfId]; exact hMatch
        have hBitEq : out1 s j = out2 s j :=
          hAgree s (ownerField (outLayouts s) j) hTest j (ownerField_contains (outLayouts s) j)
        have hFinEq : (⟨a - 1, haRange.2⟩ : Fin _) =
            ⟨topNIn + prefixSum (fun t => (ifaces t).nOut) s.val + j.val,
              Nat.add_assoc _ _ _ ▸
                Nat.add_lt_add_left (prefixSum_slot_lt (fun t => (ifaces t).nOut) s j.isLt) _⟩ :=
          Fin.ext hIdx
        rw [hFinEq, packState_sub (fun t => (ifaces t).nOut) topNIn inp out1 s j,
          packState_sub (fun t => (ifaces t).nOut) topNIn inp out2 s j, hBitEq]
  · exact encodeEnv_nonPi glueElab p1 p2 gSt ha1 (fun hlt => haRange ⟨ha1, hIn ▸ hlt⟩)

/-! ## 4. Kernel-Reducible Hierarchical Lowering, Constant Pins & Soundness Theorems -/

/-- Constant-tied input pin constraints extracted from `glueElab.poSigs` for slot `s`:
every entry `(i, b)` indicates bit `i` of child `s`'s input vector is tied to `1'b0`/`1'b1`. -/
@[expose] def slotConstPins {k : Nat} (ifaces : Fin k → BlackboxIface)
    (topNOut : Nat) (poSigs : Array NetSig) (s : Fin k) :
    List (Fin (ifaces s).nIn × Bool) :=
  (List.finRange (ifaces s).nIn).filterMap fun i =>
    let idx := topNOut + prefixSum (fun t => (ifaces t).nIn) s.val + i.val
    match poSigs[idx]? with | some (.const b) => some (i, b) | _ => none

/-- Predicate asserting child input `inp'` satisfies all constant-pin ties `(i, b) ∈ pins`. -/
@[expose] def ConstPinsAssume {n : Nat} (pins : List (Fin n × Bool)) (inp' : Bits n) : Prop :=
  ∀ p ∈ pins, inp' p.1 = p.2

/-- Decidable check that every required constant pin in `req` appears in `actual`. -/
def checkConstPinsSubset {n : Nat} (req actual : List (Fin n × Bool)) : Bool :=
  req.all fun p => actual.any fun q => (p.1.val == q.1.val) && (p.2 == q.2)

theorem constPinsAssume_of_subset {n : Nat} {req actual : List (Fin n × Bool)}
    (hsub : checkConstPinsSubset req actual = true) {inp' : Bits n}
    (hact : ConstPinsAssume actual inp') : ConstPinsAssume req inp' := by
  intro p hp
  rcases List.any_eq_true.mp (List.all_eq_true.mp hsub p hp) with ⟨q, hq, hpq⟩
  have hAnd := (Bool.and_eq_true _ _).mp hpq
  rw [Fin.ext (beq_iff_eq.mp hAnd.1), beq_iff_eq.mp hAnd.2]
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
  rcases List.mem_filterMap.mp hp with ⟨i, _, hi⟩
  let idx := topNOut + prefixSum (fun t => (ifaces t).nIn) s.val + i.val
  have hIdxLt : idx < glueElab.poSigs.size := by
    rw [hOut]; dsimp only [idx]; rw [Nat.add_assoc]
    exact Nat.add_lt_add_left (prefixSum_slot_lt (fun t => (ifaces t).nIn) s i.isLt) _
  dsimp only at hi; rw [Array.getElem?_eq_getElem hIdxLt] at hi
  cases hSig : glueElab.poSigs[idx] with
  | net _ => rw [hSig] at hi; cases hi
  | const b =>
    rw [hSig] at hi; rcases Option.some.inj hi with rfl
    have hs := lowerElabToAig_sound hWf hLow
    let packed := Bits.cast hIn.symm (packState (fun t => (ifaces t).nOut) topNIn inp subOut)
    change g.evalLit (encodeEnv glueElab packed gSt) (outLits.getD idx 0) = b
    rw [hs.2.2 packed gSt ⟨idx, hIdxLt⟩]
    change glueElab.poSigs[idx].eval
      (evalDrivers (initEnv glueElab packed gSt) glueElab.drivers) = b
    rw [hSig]; rfl

instance : Inhabited HierInst := ⟨.submod default⟩
instance : Inhabited NetModule := ⟨⟨default, [], [], []⟩⟩
instance : Repr HierInst := ⟨fun h _ => match h with
  | .leaf i _ => Std.Format.text ("leaf:" ++ i.instName)
  | .submod i => Std.Format.text ("submod:" ++ i.instName)⟩
instance : Repr NetModule := ⟨fun m _ => Std.Format.text ("NetModule:" ++ m.raw.name)⟩

end

end LeanQbe.T.Examples.Cec.Netlist.Hier
