/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Syntax
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Representation

set_option autoImplicit false

namespace MiniRust

open Specr

section

@[expose] public section

/-- Pure monad for static well-formedness checking (`Except String`). -/
abbrev WfM := Except String

@[inline] def throwWf {α : Type} (msg : String) : WfM α :=
  .error msg

@[inline] def ensureWfPure (b : Bool) (msg : String) : WfM Unit :=
  if !b then .error msg else .ok ()

section IntervalAlgebra

abbrev Interval := Int × Int
abbrev ScalarEnv := List ((Offset × Size) × List Interval)

@[inline] def rangeDisjoint (o1 : Offset) (s1 : Size) (o2 : Offset) (s2 : Size) : Bool :=
  o1.raw + s1.raw ≤ o2.raw || o2.raw + s2.raw ≤ o1.raw

@[inline] def rangesOverlap (o1 : Offset) (s1 : Size) (o2 : Offset) (s2 : Size) : Bool :=
  !(rangeDisjoint o1 s1 o2 s2)

def insertIv (iv : Interval) : List Interval → List Interval
  | [] => [iv]
  | h :: t => if iv.1 ≤ h.1 then iv :: h :: t else h :: insertIv iv t

def sortIvs : List Interval → List Interval
  | [] => []
  | h :: t => insertIv h (sortIvs t)

def mergeSorted : List Interval → List Interval
  | [] => []
  | [a] => [a]
  | (s1, e1) :: (s2, e2) :: rest =>
    if s1 ≤ s2 && s2 ≤ e1 then
      mergeSorted ((s1, max e1 e2) :: rest)
    else
      (s1, e1) :: mergeSorted ((s2, e2) :: rest)
termination_by l => l.length

def normIvs (ivs : List Interval) : List Interval :=
  mergeSorted (sortIvs (ivs.filter (fun (s, e) => decide (s < e))))

def mergeIvs (a b : List Interval) : List Interval :=
  normIvs (a ++ b)

def interOne (iv : Interval) : List Interval → List Interval
  | [] => []
  | (s, e) :: rest =>
    let lo := max iv.1 s
    let hi := min iv.2 e
    if lo < hi then (lo, hi) :: interOne iv rest else interOne iv rest

def interIvs (a b : List Interval) : List Interval :=
  normIvs (a.flatMap (fun iv => interOne iv b))

def subtractOne (iv sub : Interval) : List Interval :=
  if sub.2 ≤ iv.1 || iv.2 ≤ sub.1 then [iv]
  else
    let left := if iv.1 < sub.1 then [(iv.1, sub.1)] else []
    let right := if sub.2 < iv.2 then [(sub.2, iv.2)] else []
    left ++ right

def subtractIvs (ivs subs : List Interval) : List Interval :=
  normIvs (subs.foldl (fun acc sub => acc.flatMap (fun iv => subtractOne iv sub)) ivs)

@[inline] def ivsSubset (a b : List Interval) : Bool :=
  (subtractIvs a b).isEmpty

@[inline] def ivsDisjoint (a b : List Interval) : Bool :=
  (interIvs a b).isEmpty

end IntervalAlgebra

section UnsignedBounds

@[inline] def intMod (sz : Size) : Int :=
  Int.ofNat (2 ^ (sz.raw * 8))

@[inline] def intHalf (sz : Size) : Int :=
  Int.ofNat (2 ^ (sz.raw * 8 - 1))

def intTypeBounds (ity : IntType) : Interval :=
  match ity.signed with
  | .Unsigned => (0, intMod ity.size)
  | .Signed => (-intHalf ity.size, intHalf ity.size)

@[inline] def toUnsignedVal (ity : IntType) (x : Int) : Int :=
  if x < 0 then x + intMod ity.size else x

def fullUnsignedIvs (sz : Size) : List Interval :=
  if sz.raw == 0 then [] else [(0, intMod sz)]

def splitToUnsigned (m : Int) (iv : Interval) : List Interval :=
  let neg := if iv.1 < min iv.2 0 then [(iv.1 + m, min iv.2 0 + m)] else []
  let pos := if max iv.1 0 < iv.2 then [(max iv.1 0, iv.2)] else []
  neg ++ pos

def toUnsignedIvs (ity : IntType) (ivs : List Interval) : List Interval :=
  if ity.size.raw == 0 then []
  else normIvs ((interIvs ivs [intTypeBounds ity]).flatMap (splitToUnsigned (intMod ity.size)))

end UnsignedBounds

section ComputableHelpers

mutual
  /-- Computable inhabitedness check for MiniRust types (`Ty`). -/
  def Ty.isInhabited : Ty → Bool
    | .Bool | .Int _ | .Union _ _ _ _ => true
    | .Ptr p =>
      match p.safePointee with
      | some pi => pi.inhabited
      | none => true
    | .PatternedPrim inner pat =>
      inner.isInhabited &&
      match inner, pat with
      | .Int int_ty, .PatternedInt niches =>
        !(subtractIvs [intTypeBounds int_ty] niches).isEmpty
      | .Ptr _, .PatternedPtrNonNull => true
      | .PatternedPrim _ _, _ => true
      | _, _ => false
    | .Tuple flds _ unsized => unsized.isNone && tupleFieldsInhabited flds
    | .Array elem cnt => cnt == 0 || elem.isInhabited
    | .Enum ⟨entries⟩ _ _ _ _ => enumVariantsInhabited entries
    | .Slice _ | .TraitObject _ => false
  termination_by ty => (sizeOf ty, 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def tupleFieldsInhabited : List (Offset × Ty) → Bool
    | [] => true
    | (_, t) :: fs => t.isInhabited && tupleFieldsInhabited fs
  termination_by fs => (sizeOf fs, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def enumVariantsInhabited : List (Int × Variant) → Bool
    | [] => false
    | (_, ⟨vty, _⟩) :: vs => vty.isInhabited || enumVariantsInhabited vs
  termination_by vs => (sizeOf vs, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec, Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)
end

@[inline] def shiftUsedBytes (base : Offset) (ubs : List (Offset × Size)) :
    List (Offset × Size) :=
  ubs.map (fun (o, s) => (base + o, s))

mutual
  /-- Computable list of `(offset, size)` byte ranges read by `Ty.decode T ty`. -/
  def Ty.usedBytes (T : Type) [Target T] : Ty → List (Offset × Size)
    | .Bool => [(Size.ZERO, Size.fromBytesConst 1)]
    | .Int ity => if 0 < ity.size.raw then [(Size.ZERO, ity.size)] else []
    | .Ptr ptr_type =>
      let psz := Target.ptrSize T
      if 0 < psz.raw then
        if ptr_type.metaKind == .None then [(Size.ZERO, psz)]
        else [(Size.ZERO, psz), (psz, psz)]
      else []
    | .PatternedPrim inner _ => inner.usedBytes T
    | .Tuple flds _ unsized => if unsized.isNone then tupleFieldsUsedBytes T flds else []
    | .Array elem count =>
      let ebytes := elem.usedBytes T
      if ebytes.isEmpty || count ≤ 0 then []
      else match elem.layout? T with
        | some (.Sized esz _) =>
          (List.range count.toNat).flatMap (fun i => shiftUsedBytes ⟨i * esz.raw⟩ ebytes)
        | _ => []
    | .Union _ chunks _ _ => chunks.filter (fun (_, csz) => 0 < csz.raw)
    | .Enum ⟨entries⟩ _ _ _ _ => enumVariantsUsedBytes T entries
    | .Slice _ | .TraitObject _ => []
  termination_by ty => (sizeOf ty, 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def tupleFieldsUsedBytes (T : Type) [Target T] : List (Offset × Ty) → List (Offset × Size)
    | [] => []
    | (off, fty) :: fs => shiftUsedBytes off (fty.usedBytes T) ++ tupleFieldsUsedBytes T fs
  termination_by fs => (sizeOf fs, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def enumVariantsUsedBytes (T : Type) [Target T] : List (Int × Variant) → List (Offset × Size)
    | [] => []
    | (_, ⟨vty, vtagger⟩) :: vs =>
      (if vty.isInhabited then
        vty.usedBytes T ++
          (vtagger.entries.filter (fun (_, (ity, _)) => 0 < ity.size.raw)).map
            (fun (off, (ity, _)) => (off, ity.size))
       else []) ++ enumVariantsUsedBytes T vs
  termination_by vs => (sizeOf vs, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec, Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)
end

@[inline] def lookupScalar (env : ScalarEnv) (k : Offset × Size) : Option (List Interval) :=
  (env.find? (fun p => p.1 == k)).map Prod.snd

@[inline] def setScalar (env : ScalarEnv) (k : Offset × Size) (ivs : List Interval) : ScalarEnv :=
  (k, ivs) :: env.filter (fun p => p.1 != k)

@[inline] def shiftScalars (base : Offset) (env : ScalarEnv) : ScalarEnv :=
  env.map (fun (k, ivs) => ((base + k.1, k.2), ivs))

def variantValidScalars (baseScalars : ScalarEnv) (vtagger : SpecMap Offset (IntType × Int)) :
    ScalarEnv :=
  let kept := baseScalars.filter fun ((o, s), _) =>
    !(vtagger.entries.any fun (ot, (it, _)) => rangesOverlap o s ot it.size)
  let tags := vtagger.entries.filterMap fun (ot, (it, v)) =>
    if 0 < it.size.raw then some ((ot, it.size), toUnsignedIvs it [(v, v + 1)]) else none
  kept ++ tags

def intersectScalarEnvs (e1 e2 : ScalarEnv) : ScalarEnv :=
  e1.filterMap fun (k, ivs1) =>
    (lookupScalar e2 k).map fun ivs2 => (k, mergeIvs ivs1 ivs2)

def mergeScalarEnvList : List ScalarEnv → ScalarEnv
  | [] => []
  | [e] => e
  | e :: es => intersectScalarEnvs e (mergeScalarEnvList es)

mutual
  /-- Computable map `(offset, size) ↦ sorted unsigned intervals` guaranteed by `ValueValid`. -/
  def Ty.validScalars (T : Type) [Target T] : Ty → ScalarEnv
    | .Bool => [((Size.ZERO, Size.fromBytesConst 1), [(0, 2)])]
    | .Int ity => if 0 < ity.size.raw then [((Size.ZERO, ity.size), [(0, intMod ity.size)])] else []
    | .Ptr ptr_type =>
      let psz := Target.ptrSize T
      if 0 < psz.raw then
        let thinIvs :=
          if ptr_type.safePointee.isSome || ptr_type == .FnPtr then [(1, intMod psz)]
          else [(0, intMod psz)]
        if ptr_type.metaKind == .None then [((Size.ZERO, psz), thinIvs)]
        else [((Size.ZERO, psz), thinIvs), ((psz, psz), [(0, intMod psz)])]
      else []
    | .PatternedPrim inner pat =>
      match inner, pat with
      | .Int ity, .PatternedInt niches =>
        if 0 < ity.size.raw then
          [((Size.ZERO, ity.size), toUnsignedIvs ity (subtractIvs [intTypeBounds ity] niches))]
        else []
      | .Ptr a, .PatternedPtrNonNull =>
        let psz := Target.ptrSize T
        if 0 < psz.raw then
          ((Size.ZERO, psz), [(1, intMod psz)]) ::
            ((Ty.Ptr a).validScalars T).filter (fun (k, _) => k != (Size.ZERO, psz))
        else []
      | inner', _ => inner'.validScalars T
    | .Tuple flds _ unsized => if unsized.isNone then tupleFieldsValidScalars T flds else []
    | .Array elem count =>
      let escalars := elem.validScalars T
      if escalars.isEmpty || count ≤ 0 then []
      else match elem.layout? T with
        | some (.Sized esz _) =>
          (List.range count.toNat).flatMap (fun i => shiftScalars ⟨i * esz.raw⟩ escalars)
        | _ => []
    | .Union _ _ _ _ | .Slice _ | .TraitObject _ => []
    | .Enum ⟨entries⟩ _ _ _ _ => mergeScalarEnvList (enumVariantsValidScalars T entries)
  termination_by ty => (sizeOf ty, 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def tupleFieldsValidScalars (T : Type) [Target T] : List (Offset × Ty) → ScalarEnv
    | [] => []
    | (off, fty) :: fs => shiftScalars off (fty.validScalars T) ++ tupleFieldsValidScalars T fs
  termination_by fs => (sizeOf fs, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def enumVariantsValidScalars (T : Type) [Target T] : List (Int × Variant) → List ScalarEnv
    | [] => []
    | (_, ⟨vty, vtagger⟩) :: vs =>
      if vty.isInhabited then
        variantValidScalars (vty.validScalars T) vtagger :: enumVariantsValidScalars T vs
      else enumVariantsValidScalars T vs
  termination_by vs => (sizeOf vs, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec, Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)
end

end ComputableHelpers

section EnumGaloisCheck

def checkTaggerDisjointAux : List (Offset × (IntType × Int)) → List (Offset × Size) → WfM Unit
  | [], _ => .ok ()
  | (ot, (it, _)) :: rest, used => do
    ensureWfPure (rest.all (fun (o2, (it2, _)) => rangeDisjoint ot it.size o2 it2.size))
      "Type::Enum: tagger entries overlap"
    ensureWfPure (used.all (fun (ou, su) => rangeDisjoint ot it.size ou su))
      "Type::Enum: tagger overlaps variant used bytes"
    checkTaggerDisjointAux rest used

mutual
  def checkDiscrComplete (expected : Int) (env : ScalarEnv) : Discriminator → WfM Unit
    | .Known val =>
      ensureWfPure (val == expected) "Type::Enum: discriminator reaches wrong variant"
    | .Invalid =>
      throwWf "Type::Enum: discriminator reaches Invalid for inhabited variant"
    | .Branch off vty fb ⟨entries⟩ => do
      let some uivs := lookupScalar env (off, vty.size)
        | throwWf "Type::Enum: discriminator branches on unconstrained offset"
      checkDiscrChildrenComplete expected env off vty uivs entries
      let fbUivs := subtractIvs uivs (toUnsignedIvs vty (entries.map Prod.fst))
      if !fbUivs.isEmpty then
        checkDiscrComplete expected (setScalar env (off, vty.size) fbUivs) fb
  termination_by d => (sizeOf d, 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def checkDiscrChildrenComplete (expected : Int) (env : ScalarEnv) (off : Offset) (vty : IntType)
      (uivs : List Interval) : List ((Int × Int) × Discriminator) → WfM Unit
    | [] => .ok ()
    | ((s, e), child) :: rest => do
      let brUivs := interIvs uivs (toUnsignedIvs vty [(s, e)])
      if !brUivs.isEmpty then
        checkDiscrComplete expected (setScalar env (off, vty.size) brUivs) child
      checkDiscrChildrenComplete expected env off vty uivs rest
  termination_by cs => (sizeOf cs, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)
end

mutual
  def checkDiscrTagsLeDefined (variants : SpecMap Int Variant) (env : ScalarEnv) :
      Discriminator → WfM Unit
    | .Known val => do
      let some var := variants.get val
        | throwWf "Type::Enum: discriminator reaches missing variant"
      for (off, (ity, v)) in var.tagger.entries do
        let some uivs := lookupScalar env (off, ity.size)
          | throwWf "Type::Enum: discriminator fails to constrain tagger byte"
        ensureWfPure (ivsSubset uivs (toUnsignedIvs ity [(v, v + 1)]))
          "Type::Enum: discriminator does not uniquely determine tagger"
    | .Invalid => .ok ()
    | .Branch off vty fb ⟨entries⟩ => do
      let uivs := (lookupScalar env (off, vty.size)).getD (fullUnsignedIvs vty.size)
      checkDiscrChildrenTagsLeDefined variants env off vty uivs entries
      let fbUivs := subtractIvs uivs (toUnsignedIvs vty (entries.map Prod.fst))
      if !fbUivs.isEmpty then
        checkDiscrTagsLeDefined variants (setScalar env (off, vty.size) fbUivs) fb
  termination_by d => (sizeOf d, 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def checkDiscrChildrenTagsLeDefined (variants : SpecMap Int Variant) (env : ScalarEnv)
      (off : Offset) (vty : IntType) (uivs : List Interval) :
      List ((Int × Int) × Discriminator) → WfM Unit
    | [] => .ok ()
    | ((s, e), child) :: rest => do
      let brUivs := interIvs uivs (toUnsignedIvs vty [(s, e)])
      if !brUivs.isEmpty then
        checkDiscrTagsLeDefined variants (setScalar env (off, vty.size) brUivs) child
      checkDiscrChildrenTagsLeDefined variants env off vty uivs rest
  termination_by cs => (sizeOf cs, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)
end

/-- Non-recursive per-variant Galois-connection enum WF check (for use inside `Ty.checkWf`,
which already checks all variant child types recursively). -/
def checkEnumVariantsLocalGaloisWf (T : Type) [Target T] (disc : Discriminator) :
    List (Int × Variant) → WfM Unit
  | [] => .ok ()
  | (d, ⟨vty, vtagger⟩) :: rest => do
    checkTaggerDisjointAux vtagger.entries (vty.usedBytes T)
    if vty.isInhabited then
      checkDiscrComplete d (variantValidScalars (vty.validScalars T) vtagger) disc
    checkEnumVariantsLocalGaloisWf T disc rest

end EnumGaloisCheck

end

end

section

@[expose] public section

namespace IntType

def checkWf (self : IntType) : WfM Unit :=
  ensureWfPure (SpecInt.isPowerOfTwo self.size.bytes) "IntType: size is not power of two"

end IntType

namespace TupleHeadLayout

def checkWf (T : Type) [Target T] (self : TupleHeadLayout) : WfM Unit := do
  ensureWfPure (Target.validSize T self.«end») "TupleHeadLayout: end not valid"
  if let some packed := self.packed_align then
    ensureWfPure (self.align ≤ packed) "TupleHeadLayout: align bigger than packed attribute"

end TupleHeadLayout

namespace LayoutStrategy

def checkWf (T : Type) [Target T] (prog : Program) : LayoutStrategy → WfM Unit
  | .Sized size _ => ensureWfPure (Target.validSize T size) "LayoutStrategy: size not valid"
  | .Slice size _ => ensureWfPure (Target.validSize T size) "LayoutStrategy: element size not valid"
  | .TraitObject trait_name =>
    ensureWfPure (prog.traits.containsKey trait_name) "LayoutStrategy: trait name doesn't exist"
  | .Tuple head tail => do
    head.checkWf T
    tail.checkWf T prog
    ensureWfPure (!tail.isSized) "LayoutStrategy: tuple with sized tail"

def checkAligned : LayoutStrategy → WfM Unit
  | .Sized size align =>
    ensureWfPure (size.bytes % align.bytes == 0)
      "check_aligned: size not a multiple of alignment"
  | .Slice size align =>
    ensureWfPure (size.bytes % align.bytes == 0)
      "check_aligned: element size not a multiple of alignment"
  | .TraitObject _ => .ok ()
  | .Tuple _ tail => tail.checkAligned

end LayoutStrategy

namespace UnsafeCellStrategy

def checkCells (cells : SpecList (Offset × Size)) (size : Size) : WfM Unit := do
  let mut last_end := Size.ZERO
  for (start, cell_size) in cells do
    ensureWfPure (start ≥ last_end) "LayoutStrategy: invalid cells"
    last_end := start + cell_size
  ensureWfPure (last_end ≤ size) "LayoutStrategy: invalid cells"

def checkWf : UnsafeCellStrategy → LayoutStrategy → WfM Unit
  | .Sized cells, .Sized size _ => checkCells cells size
  | .Slice element_cells, .Slice size _ => checkCells element_cells size
  | .TraitObject, .TraitObject _ => .ok ()
  | .Tuple head_cells tail_cells, .Tuple head tail => do
    checkCells head_cells head.«end»
    tail_cells.checkWf tail
  | _, _ => ensureWfPure false "UnsafeCellStrategy and LayoutStrategy variants do not match"

end UnsafeCellStrategy

namespace PointeeInfo

def checkWf (T : Type) [Target T] (prog : Program) (self : PointeeInfo) : WfM Unit := do
  self.layout.checkWf T prog
  self.unsafe_cells.checkWf self.layout

end PointeeInfo

namespace PtrType

def checkWf (T : Type) [Target T] (prog : Program) : PtrType → WfM Unit
  | .Ref _ pointee | .Box pointee => pointee.checkWf T prog
  | .Raw (.VTablePointer trait_name) =>
    ensureWfPure (prog.traits.containsKey trait_name) "PtrType::Raw: trait name doesn't exist"
  | .Raw _ | .FnPtr => .ok ()
  | .VTablePtr trait_name =>
    ensureWfPure (prog.traits.containsKey trait_name) "PtrType::VTablePtr: trait name doesn't exist"

end PtrType

namespace Discriminator

mutual
  def checkChildren (size : Size) (variants : SpecMap Int Variant)
      (allEntries : List ((Int × Int) × Discriminator)) (idx : Nat) (value_type : IntType) :
      List ((Int × Int) × Discriminator) → WfM Unit
    | [] => .ok ()
    | ((start, «end»), disc) :: rest => do
      ensureWfPure (value_type.canRepresent start) "Discriminator: invalid branch start bound"
      ensureWfPure (value_type.canRepresent («end» - 1)) "Discriminator: invalid branch end bound"
      ensureWfPure (start < «end») "Discriminator: invalid bound values"
      let mut other_idx : Nat := 0
      for ((other_start, other_end), _) in allEntries do
        ensureWfPure (other_end ≤ start || other_start ≥ «end» || idx == other_idx)
          "Discriminator: branch ranges overlap"
        other_idx := other_idx + 1
      checkWf size variants disc
      checkChildren size variants allEntries (idx + 1) value_type rest

  def checkWf (size : Size) (variants : SpecMap Int Variant) :
      Discriminator → WfM Unit
    | .Known discriminant =>
      ensureWfPure (variants.get discriminant).isSome "Discriminator: invalid discriminant"
    | .Invalid => .ok ()
    | .Branch offset value_type fallback children => do
      value_type.checkWf
      ensureWfPure (offset + value_type.size ≤ size) "Discriminator: branch offset exceeds size"
      checkWf size variants fallback
      checkChildren size variants children.entries 0 value_type children.entries
end

end Discriminator

namespace Ty

def checkTyLayoutWf (T : Type) [Target T] (prog : Program) (self : Ty) : WfM Unit := do
  let some layout := self.layout? T | throwWf "Type: invalid layout"
  layout.checkWf T prog
  layout.checkAligned
  ensureWfPure (layout.metaKind == self.metaKind)
    "Type::meta_kind() must match the Type::layout()'s kind"

mutual
  def attachTupleFieldsWf (T : Type) [Target T] (prog : Program) :
      List (Offset × Ty) → List (Offset × Ty × WfM Unit)
    | [] => []
    | (offset, ty) :: rest =>
      (offset, ty, checkWf T prog ty) :: attachTupleFieldsWf T prog rest

  def checkUnsizedFieldWf (T : Type) [Target T] (prog : Program) : Option Ty → WfM Unit
    | none => .ok ()
    | some uf => do
      checkWf T prog uf
      let some u_lay := uf.layout? T | throwWf "Type::Tuple: invalid unsized field layout"
      ensureWfPure (!u_lay.isSized) "Type::Tuple: sized unsized field type"

  def checkUnionFieldsWf (T : Type) [Target T] (prog : Program) :
      List (Offset × Ty) → Size → WfM Unit
    | [], _ => .ok ()
    | (offset, ty) :: rest, size => do
      checkWf T prog ty
      let some lay := ty.layout? T | throwWf "Type::Union: invalid field layout"
      let .Sized sz _ := lay | throwWf "Type::Union: unsized field type"
      ensureWfPure (size ≥ offset + sz) "Type::Union: field size does not fit union"
      checkUnionFieldsWf T prog rest size

  def checkVariantWf (T : Type) [Target T] (prog : Program) :
      Variant → Size → Align → WfM Unit
    | ⟨vty, vtagger⟩, size, align => do
      checkWf T prog vty
      let some lay := vty.layout? T | throwWf "Type::Enum: invalid variant layout"
      match lay with
      | .Sized var_size var_align =>
        ensureWfPure (var_size == size) "Type::Enum: variant size is not the same as enum size"
        ensureWfPure (var_align ≤ align) "Type::Enum: invalid align requirement"
      | _ => throwWf "Type::Enum: variant type is unsized"
      for (offset, (value_type, value)) in vtagger.entries do
        value_type.checkWf
        ensureWfPure (value_type.canRepresent value) "Type::Enum: invalid tagger value"
        ensureWfPure (offset + value_type.size ≤ size)
          "Type::Enum tagger type size too big for enum"

  def checkEnumVariantsWf (T : Type) [Target T] (prog : Program) :
      List (_root_.Int × Variant) → IntType → Size → Align → WfM Unit
    | [], _, _, _ => .ok ()
    | (discriminant, v) :: rest, discriminant_ty, size, align => do
      ensureWfPure (discriminant_ty.canRepresent discriminant)
        "Type::Enum: invalid value for discriminant"
      checkVariantWf T prog v size align
      checkEnumVariantsWf T prog rest discriminant_ty size align

  def checkWf (T : Type) [Target T] (prog : Program) : Ty → WfM Unit
    | self@(.Int int_type) => do
      int_type.checkWf
      checkTyLayoutWf T prog self
    | self@.Bool =>
      checkTyLayoutWf T prog self
    | self@(.Ptr ptr_type) => do
      ptr_type.checkWf T prog
      checkTyLayoutWf T prog self
    | self@(.PatternedPrim ty pat) => do
      checkWf T prog ty
      match ty, pat with
      | .Int int_ty, .PatternedInt niches =>
        for (start, «end») in niches do
          ensureWfPure (start < «end»)
            "Type::PatternedPrim: Niches must be non-empty intervals!"
          ensureWfPure (int_ty.canRepresent start)
            "Type::PatternedPrim: Niches must be contained in possible values of type!"
          ensureWfPure (int_ty.canRepresent («end» - 1))
            "Type::PatternedPrim: Niches must be contained in possible values of type!"
      | .Ptr (.Raw _), .PatternedPtrNonNull => .ok ()
      | _, _ => throwWf "Type::PatternedPrim: pattern does not match inner type"
      checkTyLayoutWf T prog self
    | self@(.Tuple sized_fields sized_head_layout unsized_field) => do
      let attached := attachTupleFieldsWf T prog sized_fields
      let sorted := SpecList.sortByKey attached fun (offset, ty, _) =>
        let sz := match ty.layout? T with
          | some (.Sized sz _) => sz
          | _ => Size.ZERO
        (offset, sz)
      let mut last_end := Size.ZERO
      for (offset, ty, wfAction) in sorted do
        wfAction
        ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
        let some lay := ty.layout? T | throwWf "Type::Tuple: invalid field layout"
        let .Sized sz _ := lay | throwWf "Type::Tuple: unsized field type in head"
        last_end := offset + sz
      checkUnsizedFieldWf T prog unsized_field
      sized_head_layout.checkWf T
      ensureWfPure (sized_head_layout.«end» ≥ last_end)
        "Type::Tuple: size of fields is bigger than the end of the sized head"
      if sized_head_layout.packed_align.isSome then
        ensureWfPure unsized_field.isSome "Type::Tuple: meaningless packed align for sized tuple"
      checkTyLayoutWf T prog self
    | self@(.Array elem count) => do
      ensureWfPure (count ≥ 0) "Type::Array: negative amount of elements"
      checkWf T prog elem
      match elem.layout? T with
      | some (.Sized _ _) => .ok ()
      | _ => throwWf "Type::Array: unsized element type"
      checkTyLayoutWf T prog self
    | self@(.Slice elem) => do
      checkWf T prog elem
      match elem.layout? T with
      | some (.Sized _ _) => .ok ()
      | _ => throwWf "Type::Slice: unsized element type"
      checkTyLayoutWf T prog self
    | self@(.Union fields chunks size _) => do
      checkUnionFieldsWf T prog fields size
      let mut last_end := Size.ZERO
      for (offset, csize) in chunks do
        ensureWfPure (offset ≥ last_end) "Type::Union: chunks are not stored in ascending order"
        last_end := offset + csize
      ensureWfPure (size ≥ last_end) "Type::Union: chunks do not fit union"
      checkTyLayoutWf T prog self
    | self@(.Enum ⟨variantEntries⟩ discriminant_ty discriminator size align) => do
      discriminant_ty.checkWf
      checkEnumVariantsWf T prog variantEntries discriminant_ty size align
      discriminator.checkWf size ⟨variantEntries⟩
      checkEnumVariantsLocalGaloisWf T discriminator variantEntries
      checkDiscrTagsLeDefined ⟨variantEntries⟩ [] discriminator
      checkTyLayoutWf T prog self
    | self@(.TraitObject trait_name) => do
      ensureWfPure (prog.traits.containsKey trait_name)
        "Type::TraitObject: trait name doesn't exist"
      checkTyLayoutWf T prog self
end

end Ty

namespace Relocation

def checkWf (self : Relocation) (globals : SpecMap GlobalName Global) : WfM Unit := do
  let some global := globals.get self.name
    | throwWf "Relocation: invalid global name"
  let size : Size := ⟨global.bytes.length⟩
  ensureWfPure (self.offset ≤ size) "Relocation: offset out-of-bounds"

end Relocation

namespace Constant

def checkWf (T : Type) [Target T] (self : Constant) (ty : Ty) (prog : Program) :
    WfM Unit := do
  match self, ty with
  | .Int i, .Int int_type =>
    ensureWfPure (int_type.canRepresent i) "Constant::Int: invalid int value"
  | .Bool _, .Bool => .ok ()
  | .GlobalPointer relocation, .Ptr _ =>
    relocation.checkWf prog.globals
  | .FnPointer fn_name, .Ptr ptr_ty =>
    ensureWfPure (match ptr_ty with | .FnPtr => true | _ => false)
      "Constant::FnPointer: non function pointer type"
    ensureWfPure (prog.functions.containsKey fn_name) "Constant::FnPointer: invalid function name"
  | .VTablePointer vtable_name, .Ptr ptr_ty =>
    let some vtable := prog.vtables.get vtable_name
      | throwWf "Constant::VTablePointer: invalid vtable name"
    ensureWfPure (ptr_ty == .VTablePtr vtable.trait_name)
      "Constant::VTablePointer: non or wrong vtable pointer type"
  | .PointerWithoutProvenance addr, .Ptr _ =>
    ensureWfPure (SpecInt.inBounds addr .Unsigned (Target.ptrSize T))
      "Constant::PointerWithoutProvenance: pointer out-of-bounds"
  | _, _ => throwWf "Constant: value does not match type"

end Constant

mutual
  def checkTupleFieldExprsWf (T : Type) [Target T]
      (locals : SpecMap LocalName Ty) (prog : Program) :
      List ValueExpr → List (Offset × Ty) → WfM Unit
    | e :: es, (_, ty) :: fs => do
      let checked ← ValueExpr.checkWf T locals prog e
      ensureWfPure (checked == ty) "ValueExpr::Tuple: invalid tuple field type"
      checkTupleFieldExprsWf T locals prog es fs
    | _, _ => .ok ()

  def checkArrayElemExprsWf (T : Type) [Target T]
      (locals : SpecMap LocalName Ty) (prog : Program) (elem : Ty) :
      List ValueExpr → WfM Unit
    | [] => .ok ()
    | e :: es => do
      let checked ← ValueExpr.checkWf T locals prog e
      ensureWfPure (checked == elem) "ValueExpr::Tuple: invalid array element type"
      checkArrayElemExprsWf T locals prog elem es

  def ValueExpr.checkWf (T : Type) [Target T]
      (locals : SpecMap LocalName Ty) (prog : Program) : ValueExpr → WfM Ty
    | .Constant value ty => do
      ty.checkWf T prog
      value.checkWf T ty prog
      return ty
    | .Tuple exprs t => do
      t.checkWf T prog
      match t with
      | .Tuple sized_fields _ unsized_field =>
        ensureWfPure unsized_field.isNone
          "ValueExpr::Tuple: constructing an unsized tuple value"
        ensureWfPure (SpecList.len exprs == SpecList.len sized_fields)
          "ValueExpr::Tuple: invalid number of tuple fields"
        checkTupleFieldExprsWf T locals prog exprs sized_fields
      | .Array elem count =>
        ensureWfPure (SpecList.len exprs == count)
          "ValueExpr::Tuple: invalid number of array elements"
        checkArrayElemExprsWf T locals prog elem exprs
      | _ => throwWf "ValueExpr::Tuple: expression does not match type"
      return t
    | .Union field expr union_ty => do
      union_ty.checkWf T prog
      let .Union fields _ _ _ := union_ty | throwWf "ValueExpr::Union: invalid type"
      ensureWfPure (field ≥ 0 && field < SpecList.len fields)
        "ValueExpr::Union: invalid field length"
      let some (_, ty) := SpecList.get? fields field
        | throwWf "ValueExpr::Union: invalid field length"
      let checked ← ValueExpr.checkWf T locals prog expr
      ensureWfPure (checked == ty) "ValueExpr::Union: invalid field type"
      return union_ty
    | .Variant discriminant data enum_ty => do
      let .Enum variants _ _ _ _ := enum_ty | throwWf "ValueExpr::Variant: invalid type"
      enum_ty.checkWf T prog
      let some variant := variants.get discriminant
        | throwWf "ValueExpr::Variant: invalid discriminant"
      let checked ← ValueExpr.checkWf T locals prog data
      ensureWfPure (checked == variant.ty) "ValueExpr::Variant: invalid type"
      return enum_ty
    | .GetDiscriminant place => do
      let ty ← PlaceExpr.checkWf T locals prog place
      let .Enum _ discriminant_ty _ _ _ := ty
        | throwWf "ValueExpr::GetDiscriminant: invalid type"
      return .Int discriminant_ty
    | .Load source => do
      let val_ty ← PlaceExpr.checkWf T locals prog source
      let some lay := val_ty.layout? T | throwWf "ValueExpr::Load: invalid value layout"
      ensureWfPure lay.isSized "ValueExpr::Load: unsized value type"
      return val_ty
    | .AddrOf target ptr_ty => do
      ptr_ty.checkWf T prog
      let target_ty ← PlaceExpr.checkWf T locals prog target
      ensureWfPure (target_ty.metaKind == ptr_ty.metaKind)
        "ValueExpr::AddrOf: mismatched metadata kind"
      return .Ptr ptr_ty
    | .UnOp operator operand => do
      let opTy ← ValueExpr.checkWf T locals prog operand
      match operator with
      | .Int int_op =>
        let .Int int_ty := opTy | throwWf "UnOp::Int: invalid operand"
        let ret_ty := match int_op with
          | .CountOnes => { signed := .Unsigned, size := Size.fromBytesConst 4 }
          | _ => int_ty
        return .Int ret_ty
      | .Cast cast_op =>
        match cast_op with
        | .IntToInt int_ty =>
          int_ty.checkWf
          ensureWfPure (match opTy with | .Int _ => true | _ => false)
            "Cast::IntToInt: invalid operand"
          return .Int int_ty
        | .Transmute new_ty =>
          let some opLay := opTy.layout? T | throwWf "Cast::Transmute: invalid source layout"
          ensureWfPure opLay.isSized "Cast::Transmute: unsized source type"
          new_ty.checkWf T prog
          let some newLay := new_ty.layout? T | throwWf "Cast::Transmute: invalid target layout"
          ensureWfPure newLay.isSized "Cast::Transmute: unsized target type"
          return new_ty
      | .GetThinPointer =>
        ensureWfPure (match opTy with | .Ptr _ => true | _ => false)
          "UnOp::GetThinPointer: invalid operand: not a pointer"
        return .Ptr (.Raw .None)
      | .GetMetadata =>
        let .Ptr ptr_ty := opTy
          | throwWf "UnOp::GetMetadata: invalid operand: not a pointer"
        return ptr_ty.metaKind.ty T
      | .ComputeSize ty | .ComputeAlign ty =>
        ty.checkWf T prog
        let meta_ty := ty.metaKind.ty T
        if opTy != meta_ty then
          throwWf "UnOp::ComputeSize|ComputeAlign: invalid operand type: not metadata of type"
        return .Int (IntType.usizeTy T)
      | .VTableMethodLookup method =>
        let .Ptr (.VTablePtr trait_name) := opTy
          | throwWf "UnOp::VTableMethodLookup: invalid operand: not a vtable pointer"
        let some trait_methods := prog.traits.get trait_name
          | throwWf "UnOp::VTableMethodLookup: unknown trait"
        ensureWfPure (trait_methods.contains method)
          "UnOp::VTableMethodLookup: invalid operand: method doesn't exist in trait"
        return .Ptr .FnPtr
    | .BinOp operator left right => do
      let leftTy ← ValueExpr.checkWf T locals prog left
      let rightTy ← ValueExpr.checkWf T locals prog right
      match operator with
      | .Int int_op =>
        let .Int l_int := leftTy | throwWf "BinOp::Int: invalid left type"
        let .Int r_int := rightTy | throwWf "BinOp::Int: invalid right type"
        match int_op with
        | .Shl | .Shr | .ShlUnchecked | .ShrUnchecked => .ok ()
        | _ => ensureWfPure (l_int == r_int) "BinOp:Int: right and left type are not equal"
        return .Int l_int
      | .IntWithOverflow _ =>
        let .Int int_ty := leftTy | throwWf "BinOp::IntWithOverflow: invalid left type"
        ensureWfPure (rightTy == .Int int_ty) "BinOp::IntWithOverflow: invalid right type"
        let some retTy := int_ty.withOverflow? T
          | throwWf "BinOp::IntWithOverflow: invalid integer type"
        return retTy
      | .Rel rel_op =>
        ensureWfPure (match leftTy with | .Int _ | .Bool | .Ptr _ => true | _ => false)
          "BinOp::Rel: invalid left type"
        ensureWfPure (rightTy == leftTy) "BinOp::Rel: invalid right type"
        match rel_op with
        | .Cmp => return .Int IntType.I8
        | _ => return .Bool
      | .PtrOffset _ =>
        let .Ptr left_ptr_ty := leftTy
          | throwWf "BinOp::PtrOffset: invalid left type: not a pointer"
        if left_ptr_ty.metaKind != .None then
          throwWf "BinOp::PtrOffset: invalid left type: unsized pointee"
        ensureWfPure (match rightTy with | .Int _ => true | _ => false)
          "BinOp::PtrOffset: invalid right type"
        return leftTy
      | .PtrOffsetFrom _ _ =>
        let .Ptr left_ptr_ty := leftTy
          | throwWf "BinOp::PtrOffsetFrom: invalid left type: not a pointer"
        if left_ptr_ty.metaKind != .None then
          throwWf "BinOp::PtrOffsetFrom: invalid left type: unsized pointee"
        let .Ptr right_ptr_ty := rightTy
          | throwWf "BinOp::PtrOffsetFrom: invalid right type: not a pointer"
        if right_ptr_ty.metaKind != .None then
          throwWf "BinOp::PtrOffsetFrom: invalid right type: unsized pointee"
        return .Int { signed := .Signed, size := Target.ptrSize T }
      | .ConstructWidePointer ptr_ty =>
        ptr_ty.checkWf T prog
        let .Ptr thin_ptr_ty := leftTy
          | throwWf "BinOp::ConstructWidePointer: invalid left type: not a pointer"
        if thin_ptr_ty.metaKind != .None then
          throwWf "BinOp::ConstructWidePointer: invalid left type: not a thin pointer"
        let meta_ty := ptr_ty.metaKind.ty T
        if rightTy != meta_ty then
          throwWf "BinOp::ConstructWidePointer: invalid right type: not metadata of target"
        return .Ptr ptr_ty

  def PlaceExpr.checkWf (T : Type) [Target T]
      (locals : SpecMap LocalName Ty) (prog : Program) : PlaceExpr → WfM Ty
    | .Local name =>
      match locals.get name with
      | none => throwWf "PlaceExpr::Local: unknown local name"
      | some localTy => return localTy
    | .Deref operand ty => do
      ty.checkWf T prog
      let op_ty ← ValueExpr.checkWf T locals prog operand
      let .Ptr op_ptr_ty := op_ty | throwWf "PlaceExpr::Deref: invalid operand type"
      ensureWfPure (op_ptr_ty.metaKind == ty.metaKind)
        "PlaceExpr::Deref: metadata kind of operand and type don't match"
      return ty
    | .Field root field => do
      let rootTy ← PlaceExpr.checkWf T locals prog root
      match rootTy with
      | .Tuple sized_fields _ unsized_field =>
        if field ≥ 0 && field < SpecList.len sized_fields then
          let some (_, fty) := SpecList.get? sized_fields field
            | throwWf "PlaceExpr::Field: invalid field"
          return fty
        else if field == SpecList.len sized_fields then
          let some unsized_ty := unsized_field | throwWf "PlaceExpr::Field: invalid field"
          return unsized_ty
        else
          throwWf "PlaceExpr::Field: invalid field"
      | .Union fields _ _ _ =>
        ensureWfPure (field ≥ 0 && field < SpecList.len fields) "PlaceExpr::Field: invalid field"
        match SpecList.get? fields field with
        | none => throwWf "PlaceExpr::Field: invalid field"
        | some (_, fty) => return fty
      | _ => throwWf "PlaceExpr::Field: expression does not match type"
    | .Index root index => do
      let rootTy ← PlaceExpr.checkWf T locals prog root
      let indexTy ← ValueExpr.checkWf T locals prog index
      ensureWfPure (match indexTy with | .Int _ => true | _ => false)
        "PlaceExpr::Index: invalid index type"
      match rootTy with
      | .Array elem _ | .Slice elem => return elem
      | _ => throwWf "PlaceExpr::Index: expression type is not indexable"
    | .Downcast root discriminant => do
      let rootTy ← PlaceExpr.checkWf T locals prog root
      match rootTy with
      | .Enum variants _ _ _ _ =>
        let some variant := variants.get discriminant
          | throwWf "PlaceExpr::Downcast: invalid discriminant"
        return variant.ty
      | _ => throwWf "PlaceExpr::Downcast: invalid root type"
end

namespace ArgumentExpr

def checkWf (T : Type) [Target T] (self : ArgumentExpr)
    (locals : SpecMap LocalName Ty) (prog : Program) : WfM Ty :=
  match self with
  | .ByValue value => value.checkWf T locals prog
  | .InPlace place => place.checkWf T locals prog

end ArgumentExpr

def isAtomicBinop : IntBinOp → Bool
  | .Add | .Sub => true
  | _ => false

namespace Function

def checkNextBlock (self : Function) (expected_block_kind : BbKind) (next_block_name : BbName) :
    WfM Unit := do
  let some next_block := self.blocks.get next_block_name
    | throwWf "Terminator: next block does not exist"
  ensureWfPure (next_block.kind == expected_block_kind)
    "Terminator: next block has the wrong block kind"

def checkUnwindBlock (self : Function) (current_block_kind : BbKind)
    (unwind_block_name : BbName) : WfM Unit := do
  let expected_block_kinds : List BbKind ← match current_block_kind with
    | .Regular => .ok [.Cleanup, .Catch]
    | .Cleanup | .Terminate => .ok [.Terminate]
    | .Catch => throwWf "Terminator: unwinding is not allowed in a catch block"
  let some unwind_block := self.blocks.get unwind_block_name
    | throwWf "Terminator: unwind block does not exist"
  ensureWfPure (expected_block_kinds.any (fun kind => kind == unwind_block.kind))
    "Terminator: unwind block has the wrong block kind"

end Function

namespace Statement

def checkWf (T : Type) [Target T] (self : Statement) (func : Function) (prog : Program) :
    WfM Unit := do
  match self with
  | .Assign destination source =>
    let left ← destination.checkWf T func.locals prog
    let right ← source.checkWf T func.locals prog
    ensureWfPure (left == right) "Statement::Assign: destination and source type differ"
    let some lay := right.layout? T | throwWf "Statement::Assign: invalid source layout"
    ensureWfPure lay.isSized "ValueExpr always return sized types"
  | .PlaceMention place =>
    let _ ← place.checkWf T func.locals prog
    .ok ()
  | .SetDiscriminant destination value =>
    let ty ← destination.checkWf T func.locals prog
    let .Enum variants _ _ _ _ := ty | throwWf "Statement::SetDiscriminant: invalid type"
    if (variants.get value).isNone then
      throwWf "Statement::SetDiscriminant: invalid discriminant write"
  | .Validate place _ =>
    let ty ← place.checkWf T func.locals prog
    let some lay := ty.layout? T | throwWf "Statement::Validate: invalid place layout"
    ensureWfPure lay.isSized "Statement::Validate: unsized place"
  | .Deinit place =>
    let ty ← place.checkWf T func.locals prog
    let some lay := ty.layout? T | throwWf "Statement::Deinit: invalid place layout"
    ensureWfPure lay.isSized "Statement::Deinit: unsized place"
  | .StorageLive loc =>
    ensureWfPure (func.locals.containsKey loc) "Statement::StorageLive: invalid local variable"
  | .StorageDead loc =>
    ensureWfPure (func.locals.containsKey loc) "Statement::StorageDead: invalid local variable"
    if loc == func.ret || func.args.any (fun arg_name => loc == arg_name) then
      throwWf "Statement::StorageDead: trying to mark argument or return local as dead"

end Statement

namespace Terminator

def checkWf (T : Type) [Target T] (self : Terminator)
    (block_kind : BbKind) (func : Function) (prog : Program) : WfM Unit := do
  match self with
  | .Goto block_name =>
    func.checkNextBlock block_kind block_name
  | .Switch value cases fallback =>
    let ty ← value.checkWf T func.locals prog
    let .Int switch_ty := ty | throwWf "Terminator::Switch: switch is not Int"
    for (caseVal, next_block) in cases.entries do
      ensureWfPure (switch_ty.canRepresent caseVal)
        "Terminator::Switch: value does not fit in switch type"
      func.checkNextBlock block_kind next_block
    func.checkNextBlock block_kind fallback
  | .Unreachable => .ok ()
  | .Intrinsic intrinsic arguments ret next_block =>
    let ret_ty ← ret.checkWf T func.locals prog
    let some retLay := ret_ty.layout? T | throwWf "Terminator::Intrinsic: invalid return layout"
    ensureWfPure retLay.isSized "Terminator::Intrinsic: unsized return type"
    for arg in arguments do
      let arg_ty ← arg.checkWf T func.locals prog
      let some argLay := arg_ty.layout? T
        | throwWf "Terminator::Intrinsic: invalid argument layout"
      ensureWfPure argLay.isSized "Terminator::Intrinsic: unsized argument type"
    match intrinsic with
    | .AtomicFetchAndOp op =>
      if !(isAtomicBinop op) then
        throwWf "IntrinsicOp::AtomicFetchAndOp: non atomic op"
    | _ => .ok ()
    if let some nb := next_block then
      func.checkNextBlock block_kind nb
  | .Call callee _ arguments ret next_block unwind_block =>
    let ty ← callee.checkWf T func.locals prog
    ensureWfPure (match ty with | .Ptr .FnPtr => true | _ => false)
      "Terminator::Call: invalid type"
    let ret_ty ← ret.checkWf T func.locals prog
    let some retLay := ret_ty.layout? T | throwWf "Terminator::Call: invalid return layout"
    ensureWfPure retLay.isSized "Terminator::Call: unsized return type"
    for arg in arguments do
      let arg_ty ← arg.checkWf T func.locals prog
      let some argLay := arg_ty.layout? T | throwWf "Terminator::Call: invalid argument layout"
      ensureWfPure argLay.isSized "Terminator::Call: unsized argument type"
    if let some nb := next_block then
      func.checkNextBlock block_kind nb
    if let some ub := unwind_block then
      func.checkUnwindBlock block_kind ub
  | .Return =>
    ensureWfPure (block_kind == .Regular)
      "Terminator::Return has to be called in a regular block"
  | .StartUnwind unwind_payload unwind_block =>
    let payload_type ← unwind_payload.checkWf T func.locals prog
    ensureWfPure (payload_type == .Ptr (.Raw .None))
      "Terminator::StartUnwind: the unwind payload should be a raw pointer"
    ensureWfPure (block_kind == .Regular)
      "Terminator::StartUnwind has to be called in a regular block"
    func.checkUnwindBlock block_kind unwind_block
  | .StopUnwind next_block =>
    ensureWfPure (block_kind == .Catch)
      "Terminator::StopUnwind has to be called in a catch block"
    func.checkNextBlock .Regular next_block
  | .ResumeUnwind =>
    ensureWfPure (block_kind == .Cleanup)
      "Terminator::ResumeUnwind: has to be called in cleanup block"

end Terminator

namespace Function

def checkWf (T : Type) [Target T] (self : Function) (prog : Program) : WfM Unit := do
  for ty in self.locals.values do
    ty.checkWf T prog
    let some lay := ty.layout? T | throwWf "Function: invalid local variable layout"
    ensureWfPure lay.isSized "Function: unsized local variable"
  let mut start_live : SpecSet LocalName := SpecSet.empty
  for arg in self.args do
    ensureWfPure (self.locals.containsKey arg) "Function: argument local does not exist"
    match start_live.tryInsert arg with
    | .ok next => start_live := next
    | .error () => throwWf "Function: two arguments refer to the same local"
  ensureWfPure (self.locals.containsKey self.ret) "Function: return local does not exist"
  match start_live.tryInsert self.ret with
  | .ok next => start_live := next
  | .error () => throwWf "Function: return local is also used for an argument"
  for block in self.blocks.values do
    for statement in block.statements do
      statement.checkWf T self prog
    block.terminator.checkWf T block.kind self prog

end Function

namespace Program

def checkWf (T : Type) [Target T] (self : Program) : WfM Unit := do
  for (_, vtable) in self.vtables.entries do
    ensureWfPure (vtable.size.bytes % vtable.align.bytes == 0)
      "Program: size stored in vtable not a multiple of alignment"
    UnsafeCellStrategy.checkCells vtable.cells vtable.size
    let some trait_methods := self.traits.get vtable.trait_name
      | throwWf "Program: vtable for unknown trait"
    let methods := SpecSet.ofList vtable.methods.keys
    ensureWfPure (methods == trait_methods) "Program: vtable has not the right set of methods"
  for function in self.functions.values do
    function.checkWf T self
  let some start := self.functions.get self.start
    | throwWf "Program: start function does not exist"
  ensureWfPure (start.calling_convention == .C)
    "Program: start function has invalid calling convention"
  let some ret_ty := start.locals.get start.ret
    | throwWf "Program: start function return local does not exist"
  let some ret_layout := ret_ty.layout? T
    | throwWf "Program: start function return local has invalid layout"
  ensureWfPure (ret_layout == .Sized Size.ZERO Align.ONE)
    "Program: start function return local has invalid layout"
  ensureWfPure start.args.isEmpty "Program: start function has arguments"
  for (_, global) in self.globals.entries do
    let size : Size := ⟨global.bytes.length⟩
    for (offset, relocation) in global.relocations do
      ensureWfPure (offset + Target.ptrSize T ≤ size) "Program: invalid global pointer value"
      relocation.checkWf self.globals

end Program

/-- Decidable well-formedness predicate on types (`spec/lang/well-formed.md`). -/
def Ty.Wf (T : Type) [Target T] (prog : Program) (ty : Ty) : Prop :=
  (ty.checkWf T prog).isOk = true

instance (T : Type) [Target T] (prog : Program) (ty : Ty) : Decidable (ty.Wf T prog) :=
  inferInstanceAs (Decidable ((ty.checkWf T prog).isOk = true))

/-- Decidable well-formedness predicate on functions (`spec/lang/well-formed.md`). -/
def Function.Wf (T : Type) [Target T] (func : Function) (prog : Program) : Prop :=
  (func.checkWf T prog).isOk = true

instance (T : Type) [Target T] (func : Function) (prog : Program) :
    Decidable (func.Wf T prog) :=
  inferInstanceAs (Decidable ((func.checkWf T prog).isOk = true))

/-- Decidable whole-program well-formedness predicate (`spec/lang/well-formed.md`). -/
def Program.Wf (T : Type) [Target T] (prog : Program) : Prop :=
  (prog.checkWf T).isOk = true

instance (T : Type) [Target T] (prog : Program) : Decidable (prog.Wf T) :=
  inferInstanceAs (Decidable ((prog.checkWf T).isOk = true))

end

end

end MiniRust
