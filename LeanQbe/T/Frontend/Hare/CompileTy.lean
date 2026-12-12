/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Ops
public import LeanQbe.T.IL

/-!
# Type Flattening, Value Encoding, and Tuple Wiring (`Hare.CompileTy`)

Flattens every `HareTy` into a pure scalar `List LeanQbe.T.Ty` containing strictly
`{.bool, i8, i16, i32, i64}` (100% compatible with `FlatInterp`, `FastInterp`, `PrintC`,
SysV x86-64, and AAPCS64 AArch64):
- Zero-sized types (`void`, `done`, `never`, `null`) flatten to `[]`.
- Integers, `bool`, `rune`, `*T`, `nullable *T` flatten to 1 scalar register.
- Slices `[]T` flatten to 3 `i64` registers `(dataAddr, len, cap)` matching LP64.
- Tuples and structs flatten element/field-wise.
- Tagged unions `.tagged ms` flatten structurally (`[] ↦ []`, `[t] ↦ t`,
  `t :: u :: ms ↦ .bool :: (t ++ tagged (u :: ms))`), requiring zero length or Type-ID
  side-conditions for unconditional soundness across all `HareTy`.

Provides `HVar`, `HLabel`, `HFn`, zero-instruction tuple/struct/union wiring,
canonical `encodeVal` / `constArgs`, exact relational `ValRel` / `VarRel`, and
collision-free `freshSym`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.Hare

public section

open LeanQbe.T (Ty Arg Tup TRel Member Sym vals)

/-- Shorthand for `LeanQbe.T.Val` inside the `Hare` namespace (avoiding clash with `Hare.Val`). -/
abbrev QVal : Ty → Type := LeanQbe.T.Val

/-- Shorthand for `LeanQbe.T.i32` (avoiding clash with `HareTy.i32`). -/
abbrev qi32 : Ty := LeanQbe.T.i32

/-- Shorthand for `LeanQbe.T.i64` (avoiding clash with `HareTy.i64`). -/
abbrev qi64 : Ty := LeanQbe.T.i64

/-! ## 1. Scalar Type Flattening (`HareTy → List LeanQbe.T.Ty`) -/

mutual
  /-- Flattened scalar `LeanQbe.T.Ty` register signature for a `HareTy`. -/
  @[expose] def HareTy.toQbeTys : HareTy → List Ty
    | .int it => [it.toQbeTy]
    | .bool => [.bool]
    | .rune => [qi32]
    | .void | .done | .never | .null => []
    | .ptr _ => [qi64]
    | .nullablePtr _ => [qi64]
    | .slice _ => [qi64, qi64, qi64]
    | .err t => t.toQbeTys
    | .alias _ t => t.toQbeTys
    | .tuple ts => HareTy.toQbeTysList ts
    | .struct _ _ fs => HareTy.toQbeTysFields fs
    | .tagged ms => HareTy.toQbeTysTagged ms

  /-- Flattened scalar register signature for a list of Hare types. -/
  @[expose] def HareTy.toQbeTysList : List HareTy → List Ty
    | [] => []
    | t :: ts => t.toQbeTys ++ HareTy.toQbeTysList ts

  /-- Flattened scalar register signature for struct fields. -/
  @[expose] def HareTy.toQbeTysFields : StructFields → List Ty
    | [] => []
    | (_, t) :: fs => t.toQbeTys ++ HareTy.toQbeTysFields fs

  /-- Flattened scalar register signature for a tagged union `.tagged ms`. -/
  @[expose] def HareTy.toQbeTysTagged : List HareTy → List Ty
    | [] => []
    | [t] => t.toQbeTys
    | t :: u :: ms => .bool :: (t.toQbeTys ++ HareTy.toQbeTysTagged (u :: ms))
end

/-! ## 2. Compiled PHOAS Variable, Label, and Function Carriers -/

/-- Compiled PHOAS value carrier: a tuple of typed IR operands (`Arg V`). -/
abbrev HVar (V : Ty → Type) (t : HareTy) : Type :=
  Tup (Arg V) t.toQbeTys

/-- Compiled PHOAS label carrier: defer stack depth at binding site plus IR join label. -/
structure HLabel (L : List Ty → Type) (u : HareTy) : Type where
  depth : Nat
  lbl : L u.toQbeTys

/-- Compiled PHOAS function carrier: target IR symbol name. -/
abbrev HFn : List HareTy → HareTy → Type :=
  fun _ _ => Sym

/-! ## 3. Polymorphic `Tup` Combinators & Zero-Cost Aggregate Wiring -/

/-- Append two right-nested tuples. -/
@[expose] def tupAppend {α : Type} {f : α → Type} :
    {as bs : List α} → Tup f as → Tup f bs → Tup f (as ++ bs)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, tupAppend xs ys)

/-- Split a right-nested tuple along `as ++ bs`. -/
@[expose] def tupSplit {α : Type} {f : α → Type} :
    {as bs : List α} → Tup f (as ++ bs) → Tup f as × Tup f bs
  | [], _, ys => ((), ys)
  | _ :: _, _, (x, rest) =>
      let (xs, ys) := tupSplit rest
      ((x, xs), ys)

/-- Lift bound IR variables `Tup V ts` into operands `Tup (Arg V) ts`. -/
@[expose] def tupVarsToArgs {V : Ty → Type} : {ts : List Ty} → Tup V ts → Tup (Arg V) ts
  | [], () => ()
  | _ :: _, (x, xs) => (.var x, tupVarsToArgs xs)

/-- Lift concrete IR values `Tup Val ts` into immediate operands `Tup (Arg V) ts`. -/
@[expose] def tupValsToImms {V : Ty → Type} : {ts : List Ty} → Tup LeanQbe.T.Val ts → Tup (Arg V) ts
  | [], () => ()
  | _ :: _, (v, vs) => (.imm v, tupValsToImms vs)

/-- Canonical default concrete values for any `List Ty` (used for inactive union slots). -/
@[expose] def defaultVals : (ts : List Ty) → Tup LeanQbe.T.Val ts
  | [] => ()
  | t :: ts => (@default (LeanQbe.T.Val t) (LeanQbe.T.Val.inhabited t), defaultVals ts)

/-- Canonical default immediate operands for any `List Ty`. -/
@[expose] def defaultArgs {V : Ty → Type} (ts : List Ty) : Tup (Arg V) ts :=
  tupValsToImms (defaultVals ts)

/-- Flatten a Hare argument tuple `Tup (HVar V) as` into a single IR operand tuple. -/
@[expose] def joinArgTup {V : Ty → Type} :
    {as : List HareTy} → Tup (HVar V) as → Tup (Arg V) (HareTy.toQbeTysList as)
  | [], () => ()
  | _ :: _, (x, xs) => tupAppend x (joinArgTup xs)

/-- Split a flattened IR operand tuple into per-parameter `Tup (HVar V) as`. -/
@[expose] def splitArgTup {V : Ty → Type} :
    (as : List HareTy) → Tup (Arg V) (HareTy.toQbeTysList as) → Tup (HVar V) as
  | [], () => ()
  | _ :: as, xs =>
      let (hd, tl) := tupSplit xs
      (hd, splitArgTup as tl)

/-- Project element `m` from a flattened tuple operand `HVar V (.tuple ts)`. -/
@[expose] def projTupleArgs {V : Ty → Type} :
    {ts : List HareTy} → {t : HareTy} → Member t ts →
    Tup (Arg V) (HareTy.toQbeTysList ts) → HVar V t
  | _ :: _, _, .here, xs => (tupSplit xs).1
  | _ :: _, _, .there m, xs => projTupleArgs m (tupSplit xs).2

/-- Project field `m` from a flattened struct operand `HVar V (.struct _ _ fs)`. -/
@[expose] def projStructArgs {V : Ty → Type} :
    {fs : StructFields} → {nm : String} → {t : HareTy} → Member (nm, t) fs →
    Tup (Arg V) (HareTy.toQbeTysFields fs) → HVar V t
  | (_, _) :: _, _, _, .here, xs => (tupSplit xs).1
  | (_, _) :: _, _, _, .there m, xs => projStructArgs m (tupSplit xs).2

/-- Inject operand `x : HVar V t` into tagged union `.tagged ts` at witness `m`. -/
@[expose] def injectTaggedArgs {V : Ty → Type} :
    {ts : List HareTy} → {t : HareTy} → Member t ts → HVar V t →
    Tup (Arg V) (HareTy.toQbeTysTagged ts)
  | [_], _, .here, x => x
  | [_], _, .there m, _ => nomatch m
  | _ :: u :: ms, _, .here, x =>
      (.imm true, tupAppend x (defaultArgs (HareTy.toQbeTysTagged (u :: ms))))
  | hd :: _ :: _, _, .there m, x =>
      (.imm false, tupAppend (defaultArgs hd.toQbeTys) (injectTaggedArgs m x))

/-! ## 4. Value Encoding (`encodeVal`, `constArgs`) & Correspondence (`ValRel`) -/

mutual
  /-- Canonical encoding of a Hare value into flattened `LeanQbe.T.Val` scalars. -/
  @[expose] def encodeVal : (t : HareTy) → Val t → Tup LeanQbe.T.Val t.toQbeTys
    | .int _, v => (v, ())
    | .bool, b => (b, ())
    | .rune, r => (r, ())
    | .void, () => ()
    | .done, () => ()
    | .never, v => nomatch v
    | .null, () => ()
    | .ptr _, p => (p.addr, ())
    | .nullablePtr _, p => (nullablePtrAddr p, ())
    | .slice _, s => (s.dataAddr, s.len, s.cap, ())
    | .err t, v => encodeVal t v
    | .alias _ t, v => encodeVal t v
    | .tuple ts, vs => encodeTuple ts vs
    | .struct _ _ fs, vs => encodeStruct fs vs
    | .tagged ms, v => encodeTagged ms v

  /-- Canonical encoding of a Hare tuple value. -/
  @[expose] def encodeTuple : (ts : List HareTy) → ValTuple ts →
      Tup LeanQbe.T.Val (HareTy.toQbeTysList ts)
    | [], () => ()
    | t :: ts, (v, vs) => tupAppend (encodeVal t v) (encodeTuple ts vs)

  /-- Canonical encoding of a Hare struct value. -/
  @[expose] def encodeStruct : (fs : StructFields) → ValStruct fs →
      Tup LeanQbe.T.Val (HareTy.toQbeTysFields fs)
    | [], () => ()
    | (_, t) :: fs, (v, vs) => tupAppend (encodeVal t v) (encodeStruct fs vs)

  /-- Canonical encoding of a Hare tagged-union value. -/
  @[expose] def encodeTagged : (ms : List HareTy) → ValTagged ms →
      Tup LeanQbe.T.Val (HareTy.toQbeTysTagged ms)
    | [], v => nomatch v
    | [t], .inl v => encodeVal t v
    | [_], .inr e => nomatch e
    | t :: u :: ms, .inl v =>
        (true, tupAppend (encodeVal t v) (defaultVals (HareTy.toQbeTysTagged (u :: ms))))
    | t :: u :: ms, .inr r =>
        (false, tupAppend (defaultVals t.toQbeTys) (encodeTagged (u :: ms) r))
end

/-- Canonical encoding of a Hare parameter tuple `Tup Val as` into flattened IR values. -/
def encodeList : (as : List HareTy) → Tup Val as → Tup LeanQbe.T.Val (HareTy.toQbeTysList as)
  | [], () => ()
  | t :: ts, (v, vs) => tupAppend (encodeVal t v) (encodeList ts vs)

/-- Constant Hare value as immediate IR operands `HVar V t`. -/
@[expose] def constArgs {V : Ty → Type} (t : HareTy) (v : Val t) : HVar V t :=
  tupValsToImms (encodeVal t v)

mutual
  /-- Exact value correspondence between Hare `Val t` and flattened `LeanQbe.T.Val` scalars.
  Inactive tagged-union payload slots are unconstrained. -/
  @[expose] def ValRel : (t : HareTy) → Val t → Tup LeanQbe.T.Val t.toQbeTys → Prop
    | .int _, v, (x, ()) => x = v
    | .bool, b, (x, ()) => x = b
    | .rune, r, (x, ()) => x = r
    | .void, (), () => True
    | .done, (), () => True
    | .never, v, () => nomatch v
    | .null, (), () => True
    | .ptr _, p, (a, ()) => a = p.addr
    | .nullablePtr _, p, (a, ()) => a = nullablePtrAddr p
    | .slice _, s, (d, l, c, ()) => d = s.dataAddr ∧ l = s.len ∧ c = s.cap
    | .err t, v, xs => ValRel t v xs
    | .alias _ t, v, xs => ValRel t v xs
    | .tuple ts, vs, xs => ValRelTuple ts vs xs
    | .struct _ _ fs, vs, xs => ValRelStruct fs vs xs
    | .tagged ms, v, xs => ValRelTagged ms v xs

  /-- Value correspondence for tuples. -/
  @[expose] def ValRelTuple : (ts : List HareTy) → ValTuple ts →
      Tup LeanQbe.T.Val (HareTy.toQbeTysList ts) → Prop
    | [], (), () => True
    | t :: ts, (v, vs), xs =>
        let (hd, tl) := tupSplit xs
        ValRel t v hd ∧ ValRelTuple ts vs tl

  /-- Value correspondence for structs. -/
  @[expose] def ValRelStruct : (fs : StructFields) → ValStruct fs →
      Tup LeanQbe.T.Val (HareTy.toQbeTysFields fs) → Prop
    | [], (), () => True
    | (_, t) :: fs, (v, vs), xs =>
        let (hd, tl) := tupSplit xs
        ValRel t v hd ∧ ValRelStruct fs vs tl

  /-- Value correspondence for tagged unions. -/
  @[expose] def ValRelTagged : (ms : List HareTy) → ValTagged ms →
      Tup LeanQbe.T.Val (HareTy.toQbeTysTagged ms) → Prop
    | [], v, () => nomatch v
    | [t], .inl v, xs => ValRel t v xs
    | [_], .inr e, _ => nomatch e
    | t :: _ :: _, .inl v, (tag, rest) =>
        tag = true ∧ ValRel t v (tupSplit rest).1
    | _ :: u :: ms, .inr r, (tag, rest) =>
        tag = false ∧ ValRelTagged (u :: ms) r (tupSplit rest).2
end

/-- Value correspondence for a function argument list `Tup Val as`. -/
@[expose] def ValRelList : (as : List HareTy) → Tup Val as →
    Tup LeanQbe.T.Val (HareTy.toQbeTysList as) → Prop
  | [], (), () => True
  | t :: ts, (v, vs), xs =>
      let (hd, tl) := tupSplit xs
      ValRel t v hd ∧ ValRelList ts vs tl

/-- Variable relation for `Expr.Sim` between Hare `Val` and compiled `HVar QVal`. -/
@[expose] def VarRel (t : HareTy) (v : Val t) (a : HVar QVal t) : Prop :=
  ValRel t v (vals a)

/-! ## 5. Collision-Free Symbol Disambiguation (`freshSym`) -/

/-- Maximum UTF-8 byte size in a list of symbols. -/
@[expose] def maxSymLen : List Sym → Nat
  | [] => 0
  | s :: ss => max s.utf8ByteSize (maxSymLen ss)

/-- Append `n` ASCII `'_'` bytes to `s` without `String.ofList` / `String.chars` iterators. -/
@[expose] def padUnderscores : Sym → Nat → Sym
  | s, 0 => s
  | s, n + 1 => padUnderscores s n ++ "_"

/-- Return `base` unchanged when not in `seen`; otherwise append `'_'` padding exceeding every
existing symbol byte size in `seen` (guaranteeing `freshSym seen base ∉ seen`). -/
@[expose] def freshSym (seen : List Sym) (base : Sym) : Sym :=
  if !seen.contains base then base
  else padUnderscores base (maxSymLen seen + 1)

end

/-! ## 6. Foundational Tuple, Value-Relation, and Symbol Lemmas -/

public section

open LeanQbe.T (Ty Arg Tup TRel Member Sym vals)

theorem tupSplit_tupAppend {α : Type} {f : α → Type} :
    ∀ {as bs : List α} (xs : Tup f as) (ys : Tup f bs),
      tupSplit (tupAppend xs ys) = (xs, ys)
  | [], _, (), _ => rfl
  | _ :: _, _, (x, xs), ys =>
      congrArg (fun p => ((x, p.1), p.2)) (tupSplit_tupAppend xs ys)

theorem tupAppend_tupSplit {α : Type} {f : α → Type} :
    ∀ {as bs : List α} (zs : Tup f (as ++ bs)),
      tupAppend (tupSplit (as := as) (bs := bs) zs).1 (tupSplit (as := as) (bs := bs) zs).2 = zs
  | [], _, _ => rfl
  | _ :: _, _, (x, rest) => congrArg (Prod.mk x) (tupAppend_tupSplit rest)

theorem vals_tupAppend :
    ∀ {as bs : List Ty} (xs : Tup (Arg LeanQbe.T.Val) as) (ys : Tup (Arg LeanQbe.T.Val) bs),
      vals (tupAppend xs ys) = tupAppend (vals xs) (vals ys)
  | [], _, (), _ => rfl
  | _ :: _, _, (x, xs), ys => congrArg (Prod.mk x.val) (vals_tupAppend xs ys)

theorem vals_tupSplit :
    ∀ {as bs : List Ty} (zs : Tup (Arg LeanQbe.T.Val) (as ++ bs)),
      tupSplit (as := as) (bs := bs) (vals zs) =
        (vals (tupSplit (as := as) (bs := bs) zs).1,
         vals (tupSplit (as := as) (bs := bs) zs).2)
  | [], _, _ => rfl
  | _ :: _, _, (x, rest) =>
      congrArg (fun p => ((x.val, p.1), p.2)) (vals_tupSplit rest)

theorem vals_tupVarsToArgs :
    ∀ {ts : List Ty} (xs : Tup LeanQbe.T.Val ts), vals (tupVarsToArgs xs) = xs
  | [], () => rfl
  | _ :: _, (_, xs) => congrArg (Prod.mk _) (vals_tupVarsToArgs xs)

private theorem vals_tupValsToImms :
    ∀ {ts : List Ty} (xs : Tup LeanQbe.T.Val ts), vals (tupValsToImms xs) = xs
  | [], () => rfl
  | _ :: _, (_, xs) => congrArg (Prod.mk _) (vals_tupValsToImms xs)

theorem valRel_projTupleArgs :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      {vs : ValTuple ts} {xs : Tup (Arg QVal) (HareTy.toQbeTysList ts)},
      ValRelTuple ts vs (vals xs) →
      ValRel t (ValTuple.get vs m) (vals (projTupleArgs m xs))
  | hd :: tl, _, .here, (_, _), xs, h => by
      dsimp only [ValRelTuple, HareTy.toQbeTysList] at h
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) xs] at h
      exact h.1
  | hd :: tl, _, .there m, (_, _), xs, h => by
      dsimp only [ValRelTuple, HareTy.toQbeTysList] at h
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) xs] at h
      exact valRel_projTupleArgs m h.2

theorem valRel_projStructArgs :
    ∀ {fs : StructFields} {nm : String} {t : HareTy} (m : Member (nm, t) fs)
      {vs : ValStruct fs} {xs : Tup (Arg QVal) (HareTy.toQbeTysFields fs)},
      ValRelStruct fs vs (vals xs) →
      ValRel t (ValStruct.get vs m) (vals (projStructArgs m xs))
  | (_, hd) :: tl, _, _, .here, (_, _), xs, h => by
      dsimp only [ValRelStruct, HareTy.toQbeTysFields] at h
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) xs] at h
      exact h.1
  | (_, hd) :: tl, _, _, .there m, (_, _), xs, h => by
      dsimp only [ValRelStruct, HareTy.toQbeTysFields] at h
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) xs] at h
      exact valRel_projStructArgs m h.2

theorem valRel_injectTaggedArgs :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      {v : Val t} {x : HVar QVal t},
      ValRel t v (vals x) →
      ValRelTagged ts (ValTagged.inj m v) (vals (injectTaggedArgs m x))
  | [_], _, .here, _, _, h => h
  | [_], _, .there m, _, _, _ => nomatch m
  | hd :: u :: ms, _, .here, _, x, h => by
      change true = true ∧
        ValRel hd _ (tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms))
          (vals (tupAppend x (defaultArgs (HareTy.toQbeTysTagged (u :: ms)))))).1
      rw [vals_tupAppend, tupSplit_tupAppend]
      exact ⟨rfl, h⟩
  | hd :: u :: ms, _, .there m, _, x, h => by
      change false = false ∧
        ValRelTagged (u :: ms) (ValTagged.inj m _)
          (tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms))
            (vals (tupAppend (defaultArgs hd.toQbeTys) (injectTaggedArgs m x)))).2
      rw [vals_tupAppend, tupSplit_tupAppend]
      exact ⟨rfl, valRel_injectTaggedArgs m h⟩

mutual
  private theorem valRel_encodeVal : ∀ (t : HareTy) (v : Val t), ValRel t v (encodeVal t v)
    | .int _, _ => rfl
    | .bool, _ => rfl
    | .rune, _ => rfl
    | .void, () => trivial
    | .done, () => trivial
    | .never, v => nomatch v
    | .null, () => trivial
    | .ptr _, _ => rfl
    | .nullablePtr _, _ => rfl
    | .slice _, _ => ⟨rfl, rfl, rfl⟩
    | .err t, v => valRel_encodeVal t v
    | .alias _ t, v => valRel_encodeVal t v
    | .tuple ts, vs => valRelTuple_encodeTuple ts vs
    | .struct _ _ fs, vs => valRelStruct_encodeStruct fs vs
    | .tagged ms, v => valRelTagged_encodeTagged ms v

  private theorem valRelTuple_encodeTuple :
      ∀ (ts : List HareTy) (vs : ValTuple ts), ValRelTuple ts vs (encodeTuple ts vs)
    | [], () => trivial
    | t :: ts, (v, vs) => by
        dsimp only [encodeTuple, ValRelTuple]
        rw [tupSplit_tupAppend]
        exact ⟨valRel_encodeVal t v, valRelTuple_encodeTuple ts vs⟩

  private theorem valRelStruct_encodeStruct :
      ∀ (fs : StructFields) (vs : ValStruct fs), ValRelStruct fs vs (encodeStruct fs vs)
    | [], () => trivial
    | (_, t) :: fs, (v, vs) => by
        dsimp only [encodeStruct, ValRelStruct]
        rw [tupSplit_tupAppend]
        exact ⟨valRel_encodeVal t v, valRelStruct_encodeStruct fs vs⟩

  private theorem valRelTagged_encodeTagged :
      ∀ (ms : List HareTy) (v : ValTagged ms), ValRelTagged ms v (encodeTagged ms v)
    | [], v => nomatch v
    | [t], .inl v => valRel_encodeVal t v
    | [_], .inr e => nomatch e
    | t :: _ :: _, .inl v => by
        dsimp only [encodeTagged, ValRelTagged]
        rw [tupSplit_tupAppend]
        exact ⟨rfl, valRel_encodeVal t v⟩
    | _ :: u :: ms, .inr r => by
        dsimp only [encodeTagged, ValRelTagged]
        rw [tupSplit_tupAppend]
        exact ⟨rfl, valRelTagged_encodeTagged (u :: ms) r⟩
end

theorem valRelList_encodeList :
    ∀ (as : List HareTy) (args : Tup Val as), ValRelList as args (encodeList as args)
  | [], () => trivial
  | t :: ts, (v, vs) => by
      dsimp only [encodeList, ValRelList]
      rw [tupSplit_tupAppend]
      exact ⟨valRel_encodeVal t v, valRelList_encodeList ts vs⟩

theorem valRel_constArgs (t : HareTy) (v : Val t) :
    ValRel t v (vals (constArgs (V := LeanQbe.T.Val) t v)) := by
  dsimp only [constArgs]
  rw [vals_tupValsToImms]
  exact valRel_encodeVal t v

theorem valRelList_of_trel :
    ∀ {as : List HareTy} {args : Tup Val as} {xs : Tup (HVar QVal) as},
      TRel VarRel args xs → ValRelList as args (vals (joinArgTup xs))
  | [], (), (), .nil => trivial
  | hd :: tl, (_, _), (x, xs), .cons hx hxs => by
      dsimp only [joinArgTup, ValRelList, HareTy.toQbeTysList]
      rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) x (joinArgTup xs),
        tupSplit_tupAppend]
      exact ⟨hx, valRelList_of_trel hxs⟩

theorem trel_splitArgTup_of_valRelList :
    ∀ {as : List HareTy} {args : Tup Val as} {xs : Tup (Arg QVal) (HareTy.toQbeTysList as)},
      ValRelList as args (vals xs) → TRel VarRel args (splitArgTup as xs)
  | [], (), (), _ => .nil
  | hd :: tl, (_, _), xs, h => by
      dsimp only [splitArgTup]
      dsimp only [ValRelList, HareTy.toQbeTysList] at h
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) xs] at h
      exact .cons h.1 (trel_splitArgTup_of_valRelList h.2)

theorem valRelList_tup_ofTup :
    ∀ {ts : List HareTy} {vs : Tup Val ts} {xs : Tup LeanQbe.T.Val (HareTy.toQbeTysList ts)},
      ValRelList ts vs xs → ValRelTuple ts (ValTuple.ofTup vs) xs
  | [], (), (), _ => trivial
  | _ :: _, (_, _), xs, h => by
      dsimp only [ValTuple.ofTup, ValRelTuple]
      exact ⟨h.1, valRelList_tup_ofTup h.2⟩

private theorem len_le_maxSymLen :
    ∀ {seen : List Sym} {s : Sym}, s ∈ seen → s.utf8ByteSize ≤ maxSymLen seen
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ hm => Nat.le_trans (len_le_maxSymLen hm) (Nat.le_max_right _ _)

private theorem utf8ByteSize_padUnderscores (s : Sym) :
    ∀ n : Nat, (padUnderscores s n).utf8ByteSize = s.utf8ByteSize + n
  | 0 => rfl
  | n + 1 => by
      dsimp only [padUnderscores]
      rw [String.utf8ByteSize_append, utf8ByteSize_padUnderscores s n]
      rfl

theorem freshSym_not_mem (seen : List Sym) (base : Sym) : freshSym seen base ∉ seen := by
  unfold freshSym
  split
  · next h =>
      rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      exact h
  · intro hm
    have hle := len_le_maxSymLen hm
    rw [utf8ByteSize_padUnderscores] at hle
    omega

end

end LeanQbe.T.Frontend.Hare
