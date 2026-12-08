/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Codec

/-!
# Pure `[P-Ref]` `PROB.DT` Algebraic Datatype Wire Codec & Well-Foundedness (`Cpc.Wire.DtWire`)

100% pure computable (`0` theorems, `0` `meta import`, `0` C0/Kraken/Spec/Proof imports)
`PROB.DT` section encoder/decoder (`DtCtorWire`, `DtDeclWire`, `encodeDtTable`, `decodeDtTable?`)
and SMT-LIB 2.6 §4.2.3 constructive inhabitation check (`dtDeclsWfB`, closing `S4-04`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Examples.Cpc.SmtLib2

/-! ## 1. `PROB.DT` Wire Descriptor Structures & Codec -/

/-- Wire descriptor for one algebraic datatype constructor in `PROB.DT`. -/
structure DtCtorWire where
  ctorSym : SymId
  selSyms : Array SymId
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Wire descriptor for one algebraic datatype sort in `PROB.DT`. -/
structure DtDeclWire where
  sortId : SortId
  ctors  : Array DtCtorWire
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Encode one `DtCtorWire` into `[ctorSym, nSels, sel_0, ..., sel_{k-1}]`. -/
def encodeDtCtorWords (c : DtCtorWire) : List UInt32 :=
  c.ctorSym :: UInt32.ofNat c.selSyms.size :: c.selSyms.toList

/-- Encode one `DtDeclWire` into `[sortId, nCtors, ctor_0..., ...]`. -/
def encodeDtDeclWords (d : DtDeclWire) : List UInt32 :=
  d.sortId :: UInt32.ofNat d.ctors.size :: (d.ctors.toList.flatMap encodeDtCtorWords)

/-- Encode an array of datatype descriptors into the flat `PROB.DT` `u32` word table. -/
def encodeDtTable (dts : Array DtDeclWire) : Array UInt32 :=
  (dts.toList.flatMap encodeDtDeclWords).toArray

/-- Decode `nSels` selector `SymId`s from `ws` starting at word index `pos`. -/
def decodeSymSlice? (ws : Array UInt32) (pos count : Nat) : Option (Array SymId × Nat) :=
  if pos + count ≤ ws.size then
    some (ws.extract pos (pos + count), pos + count)
  else
    none

/-- Decode `rem` datatype constructors starting at word offset `pos`. -/
def decodeDtCtorsAux (ws : Array UInt32) :
    Nat → Nat → List DtCtorWire → Option (Array DtCtorWire × Nat)
  | 0, pos, acc => some (acc.reverse.toArray, pos)
  | k + 1, pos, acc =>
    if h1 : pos + 1 < ws.size then
      let ctorSym := ws[pos]
      let nSels := ws[pos + 1].toNat
      match decodeSymSlice? ws (pos + 2) nSels with
      | some (sels, pos') => decodeDtCtorsAux ws k pos' (⟨ctorSym, sels⟩ :: acc)
      | none => none
    else
      none

/-- Decode all datatype descriptors from `PROB.DT` `ws` with explicit fuel `fuel`. -/
def decodeDtTableAux (ws : Array UInt32) :
    Nat → Nat → List DtDeclWire → Option (Array DtDeclWire)
  | 0, pos, acc =>
    if pos == ws.size then some acc.reverse.toArray else none
  | fuel + 1, pos, acc =>
    if pos == ws.size then
      some acc.reverse.toArray
    else if h1 : pos + 1 < ws.size then
      let sortId := ws[pos]
      let nCtors := ws[pos + 1].toNat
      match decodeDtCtorsAux ws nCtors (pos + 2) [] with
      | some (ctors, pos') =>
        if pos < pos' then
          decodeDtTableAux ws fuel pos' (⟨sortId, ctors⟩ :: acc)
        else
          none
      | none => none
    else
      none

/-- Decode a flat `PROB.DT` `u32` array into structured `DtDeclWire` descriptors. -/
def decodeDtTable? (ws : Array UInt32) : Option (Array DtDeclWire) :=
  decodeDtTableAux ws ws.size 0 []

/-! ## 2. Computable SMT-LIB 2.6 §4.2.3 Datatype Well-Foundedness (`dtDeclsWfB`) -/

/-- True iff `xs` has no duplicate `Nat` elements. -/
def natListNodupB : List Nat → Bool
  | []      => true
  | x :: xs => !(xs.contains x) && natListNodupB xs

/-- True iff sort `σ` is constructively inhabited given declared datatype IDs `declaredDts` and
currently known-inhabited datatype IDs `inhabDts` (SMT-LIB 2.6 §4.2.3). -/
def sortInhabitedWith (declaredDts inhabDts : List Nat) : SmtSort → Bool
  | .bool | .int | .real | .bv _ | .usort _ | .seq _ | .char | .regLan => true
  | .array _ elem => sortInhabitedWith declaredDts inhabDts elem
  | .dt d         => declaredDts.contains d && inhabDts.contains d

/-- Validate one constructor's symbol & selector records against resolved `(sorts, syms)` tables
and return its argument `SmtSort` list. -/
def validateDtCtorWire? (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (dtSortId : SortId) (dtId : Nat) (cw : DtCtorWire) : Option (List SmtSort) := do
  let (kind, fsig) ← syms[cw.ctorSym.toNat]?
  let dtSort ← sorts[dtSortId.toNat]?
  if kind != .ctorSym || dtSort != .dt dtId || fsig.ret != .dt dtId ||
      fsig.args.length != cw.selSyms.size then
    none
  else
    let rec checkSels : List UInt32 → List SmtSort → Bool
      | [], [] => true
      | selId :: srest, argSort :: arest =>
        match syms[selId.toNat]? with
        | none => false
        | some (selKind, selSig) =>
          selKind == .selSym &&
          selSig.args == [.dt dtId] &&
          selSig.ret == argSort &&
          checkSels srest arest
      | _, _ => false
    if checkSels cw.selSyms.toList fsig.args then some fsig.args else none

/-- Extract `(dtId, List (List SmtSort))` for each datatype declaration in `dts`, failing closed
if any declaration has 0 constructors, resolves to a non-`.dt` sort, or fails constructor/selector
typing. -/
def extractValidatedDtWires? (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) :
    List DtDeclWire → Option (List (Nat × List (List SmtSort)))
  | [] => some []
  | dw :: rest => do
    if dw.ctors.isEmpty then none
    else
      match sorts[dw.sortId.toNat]? with
      | some (.dt dtId) => do
        let ctorArgLists ← dw.ctors.toList.mapM (validateDtCtorWire? sorts syms dw.sortId dtId)
        let tail ← extractValidatedDtWires? sorts syms rest
        some ((dtId, ctorArgLists) :: tail)
      | _ => none

/-- Least fixed point computing constructively inhabited datatype IDs in `fuel` rounds. -/
def computeInhabitedDtIds (declaredDts : List Nat)
    (specs : List (Nat × List (List SmtSort))) : Nat → List Nat → List Nat
  | 0, inhab => inhab
  | fuel + 1, inhab =>
    let newly := specs.filterMap fun (dtId, ctorArgLists) =>
      if inhab.contains dtId then none
      else if ctorArgLists.any (fun args => args.all (sortInhabitedWith declaredDts inhab)) then
        some dtId
      else none
    if newly.isEmpty then inhab
    else computeInhabitedDtIds declaredDts specs fuel (inhab ++ newly)

/-- Computable SMT-LIB 2.6 §4.2.3 datatype declaration well-foundedness check on decoded `Prob.dt`
against resolved `(sorts, syms)` tables:
1. `decodeDtTable? dtRaw = some dts`,
2. Every `.dt d` sort in `sorts` is declared in `dts`,
3. Every `dw ∈ dts` resolves to a distinct `.dt dtId`, has `≥ 1` constructors, distinct
   constructor/selector symbols, and well-typed `.ctorSym`/`.selSym` signatures,
4. Every declared datatype sort is constructively inhabited in `≤ dts.size` bottom-up rounds. -/
def dtDeclsWfWithTablesB (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (dtRaw : Array UInt32) : Bool :=
  match decodeDtTable? dtRaw with
  | none => false
  | some dts =>
    match extractValidatedDtWires? sorts syms dts.toList with
    | none => false
    | some specs =>
      let declaredDts := specs.map Prod.fst
      let allCtorSyms := dts.toList.flatMap fun dw =>
        dw.ctors.toList.map fun cw => cw.ctorSym.toNat
      let allSelSyms := dts.toList.flatMap fun dw =>
        dw.ctors.toList.flatMap fun cw => cw.selSyms.toList.map UInt32.toNat
      let allDtSortsDeclared := sorts.toList.all fun s =>
        match s with
        | .dt d => declaredDts.contains d
        | _ => true
      let inhab := computeInhabitedDtIds declaredDts specs specs.length []
      allDtSortsDeclared &&
      natListNodupB declaredDts &&
      natListNodupB (allCtorSyms ++ allSelSyms) &&
      declaredDts.all inhab.contains

end LeanQbe.T.Examples.Cpc.Wire

end
