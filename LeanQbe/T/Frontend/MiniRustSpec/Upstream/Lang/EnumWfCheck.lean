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

end MiniRust
