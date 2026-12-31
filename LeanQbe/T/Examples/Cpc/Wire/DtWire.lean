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
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Examples.Cpc.SmtLib2

/-! ## 1. `PROB.DT` Wire Descriptor Structures & Codec -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

/-- Wire descriptor for one algebraic datatype constructor in `PROB.DT`. -/
structure DtCtorWire where
  ctorSym : SymId
  selSyms : Array SymId

/-- Wire descriptor for one algebraic datatype sort in `PROB.DT`. -/
structure DtDeclWire where
  sortId : SortId
  ctors  : Array DtCtorWire

end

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
      let ctorSym := ws[pos]'(Nat.lt_of_succ_lt h1)
      let nSels := ws[pos + 1].toNat
      Option.casesOn (decodeSymSlice? ws (pos + 2) nSels) none fun p =>
        decodeDtCtorsAux ws k p.2 (⟨ctorSym, p.1⟩ :: acc)
    else none

/-- Decode all datatype descriptors from `PROB.DT` `ws` with explicit fuel `fuel`. -/
def decodeDtTableAux (ws : Array UInt32) :
    Nat → Nat → List DtDeclWire → Option (Array DtDeclWire)
  | 0, pos, acc => if pos == ws.size then some acc.reverse.toArray else none
  | fuel + 1, pos, acc =>
    if pos == ws.size then some acc.reverse.toArray
    else if h1 : pos + 1 < ws.size then
      let sortId := ws[pos]'(Nat.lt_of_succ_lt h1)
      let nCtors := ws[pos + 1].toNat
      Option.casesOn (decodeDtCtorsAux ws nCtors (pos + 2) []) none fun p =>
        if pos < p.2 then decodeDtTableAux ws fuel p.2 (⟨sortId, p.1⟩ :: acc) else none
    else none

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
    (dtSortId : SortId) (dtId : Nat) (cw : DtCtorWire) : Option (List SmtSort) :=
  syms[cw.ctorSym.toNat]? >>= fun kf =>
  sorts[dtSortId.toNat]? >>= fun dtSort =>
  if kf.1 != .ctorSym || dtSort != .dt dtId || kf.2.ret != .dt dtId ||
      kf.2.args.length != cw.selSyms.size then none
  else
    let rec checkSels : List UInt32 → List SmtSort → Bool
      | [], [] => true
      | selId :: srest, argSort :: arest =>
        Option.casesOn syms[selId.toNat]? false fun ks =>
          ks.1 == .selSym && ks.2.args == [.dt dtId] && ks.2.ret == argSort &&
          checkSels srest arest
      | _, _ => false
    if checkSels cw.selSyms.toList kf.2.args then some kf.2.args else none

/-- Extract `(dtId, List (List SmtSort))` for each datatype declaration in `dts`, failing closed
if any declaration has 0 constructors, resolves to a non-`.dt` sort, or fails constructor/selector
typing. -/
def extractValidatedDtWires? (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) :
    List DtDeclWire → Option (List (Nat × List (List SmtSort)))
  | [] => some []
  | dw :: rest =>
    if dw.ctors.isEmpty then none
    else
      Option.casesOn sorts[dw.sortId.toNat]? none fun s =>
        SmtSort.casesOn (motive := fun _ => Option (List (Nat × List (List SmtSort)))) s
          none none none (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none)
          none none fun dtId =>
            dw.ctors.toList.mapM (validateDtCtorWire? sorts syms dw.sortId dtId) >>= fun cals =>
            extractValidatedDtWires? sorts syms rest >>= fun tail => some ((dtId, cals) :: tail)

/-- Least fixed point computing constructively inhabited datatype IDs in `fuel` rounds. -/
def computeInhabitedDtIds (declaredDts : List Nat)
    (specs : List (Nat × List (List SmtSort))) : Nat → List Nat → List Nat
  | 0, inhab => inhab
  | fuel + 1, inhab =>
    let newly := specs.filterMap fun sp =>
      if inhab.contains sp.1 then none
      else if sp.2.any (fun args => args.all (sortInhabitedWith declaredDts inhab)) then
        some sp.1
      else none
    if newly.isEmpty then inhab
    else computeInhabitedDtIds declaredDts specs fuel (inhab ++ newly)

set_option backward.match.sparseCases true in
/-- Computable SMT-LIB 2.6 §4.2.3 datatype declaration well-foundedness check on decoded `Prob.dt`
against resolved `(sorts, syms)` tables. -/
def dtDeclsWfWithTablesB (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (dtRaw : Array UInt32) : Bool :=
  Option.casesOn (decodeDtTable? dtRaw) false fun dts =>
    Option.casesOn (extractValidatedDtWires? sorts syms dts.toList) false fun specs =>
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
      allDtSortsDeclared && natListNodupB declaredDts &&
      natListNodupB (allCtorSyms ++ allSelSyms) && declaredDts.all inhab.contains

end LeanQbe.T.Examples.Cpc.Wire

end

public section

namespace LeanQbe.T.Examples.Cpc.Wire

/-- Encode one `DtCtorWire` into `[ctorSym, nSels, sel_0, ..., sel_{k-1}]`. -/
@[expose] def encodeDtCtorWords (c : DtCtorWire) : List UInt32 :=
  c.ctorSym :: UInt32.ofNat c.selSyms.size :: c.selSyms.toList

/-- Encode one `DtDeclWire` into `[sortId, nCtors, ctor_0..., ...]`. -/
@[expose] def encodeDtDeclWords (d : DtDeclWire) : List UInt32 :=
  d.sortId :: UInt32.ofNat d.ctors.size :: (d.ctors.toList.flatMap encodeDtCtorWords)

/-- Encode an array of datatype descriptors into the flat `PROB.DT` `u32` word table. -/
@[expose] def encodeDtTable (dts : Array DtDeclWire) : Array UInt32 :=
  (dts.toList.flatMap encodeDtDeclWords).toArray

def DtCtorWire.beq (a b : DtCtorWire) : Bool := a.ctorSym == b.ctorSym && a.selSyms == b.selSyms
instance : BEq DtCtorWire := ⟨DtCtorWire.beq⟩
def DtDeclWire.beq (a b : DtDeclWire) : Bool := a.sortId == b.sortId && a.ctors == b.ctors
instance : BEq DtDeclWire := ⟨DtDeclWire.beq⟩

@[expose] def DtCtorWire.decEq (a b : DtCtorWire) : Decidable (a = b) :=
  DtCtorWire.casesOn a fun a1 a2 => DtCtorWire.casesOn b fun b1 b2 =>
    if h1 : a1 = b1 then
      if h2 : a2 = b2 then isTrue (h1 ▸ h2 ▸ rfl)
      else isFalse fun h => h2 (congrArg DtCtorWire.selSyms h)
    else isFalse fun h => h1 (congrArg DtCtorWire.ctorSym h)
instance : DecidableEq DtCtorWire := DtCtorWire.decEq

@[expose] def DtDeclWire.decEq (a b : DtDeclWire) : Decidable (a = b) :=
  DtDeclWire.casesOn a fun a1 a2 => DtDeclWire.casesOn b fun b1 b2 =>
    if h1 : a1 = b1 then
      if h2 : a2 = b2 then isTrue (h1 ▸ h2 ▸ rfl)
      else isFalse fun h => h2 (congrArg DtDeclWire.ctors h)
    else isFalse fun h => h1 (congrArg DtDeclWire.sortId h)
instance : DecidableEq DtDeclWire := DtDeclWire.decEq

def DtCtorWire.reprPrec (a : DtCtorWire) (_ : Nat) : Std.Format :=
  .text ("DtCtorWire(" ++ toString a.ctorSym ++ ")")

def DtDeclWire.reprPrec (a : DtDeclWire) (_ : Nat) : Std.Format :=
  .text ("DtDeclWire(" ++ toString a.sortId ++ ")")

instance : Inhabited DtCtorWire := ⟨⟨0, #[]⟩⟩
instance : Inhabited DtDeclWire := ⟨⟨0, #[]⟩⟩
instance : Repr DtCtorWire := ⟨DtCtorWire.reprPrec⟩
instance : Repr DtDeclWire := ⟨DtDeclWire.reprPrec⟩

end LeanQbe.T.Examples.Cpc.Wire

end
