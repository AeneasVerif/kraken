/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax

/-!
# Quartz Zero-Cast Bit Packing, Well-Formedness & AST Transforms (`Quartz.Transform`)

Implements:
- Zero-cast, structurally recursive `QType.pack` and `QType.unpack` matching
  `mit-plv/quartz` `transform.v` & `sv.v`:
  - `Pair a b`: `fst` in HIGH `a.size` bits, `snd` in LOW `b.size` bits.
  - `Struct _ fs`: first field in HIGH bits, last field in LOW bits.
  - `Either a b`: 1-bit tag in MSB (`0` = `inl`, `1` = `inr`), payload zero-extended
    to `max a.size b.size` in LOW bits.
  - `Array t n`: element `0` in LOW bits, element `n - 1` in HIGH bits (cast-free
    because `QType.size (.array t n) = t.size * n`).
- `QType.hasNoPadding`, `QType.PackedValid`, `QType.unpack_pack`,
  `QType.pack_unpack_of_valid`, and `QType.packedValid_of_hasNoPadding`.
- Decidable `QType.wf : QType → Bool` checking struct field name uniqueness.
- `QResetTree.toResetBits` (LSB-first, aligned with `QType.pack`).
- Semantics-preserving rewrites `QExpr.unapp0l`, `QExpr.unapp0r`, `QExpr.unresizesame`,
  `QFns.simplifyForEmit`, and deeply embedded `QEExpr.pack` with `<= std3` proofs.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Zero-Cast Bit Packing & Unpacking (`QType.pack` / `QType.unpack`) -/

/-- Cast-free array packer helper parameterized by the element packer (keeps `QType.pack`
structurally recursive on `QType`). Element `0` goes in LOW bits, `n - 1` in HIGH bits. -/
def QType.packArrayWith {t : QType} (packElem : t.interp → BitVec t.size) :
    (n : Nat) → QVec t.interp n → BitVec (t.size * n)
  | _, .nil => 0#0
  | _, .cons hd tl => QType.packArrayWith packElem _ tl ++ packElem hd

mutual
  /-- Cast-free bit packing matching upstream `transform.v` & `sv.v` bit-for-bit. -/
  def QType.pack : (t : QType) → t.interp → BitVec t.size
    | .bits _, v => v
    | .pair a b, v => a.pack v.1 ++ b.pack v.2
    | .either a b, v =>
        Sum.casesOn v
          (fun x => 0#1 ++ (a.pack x).setWidth (max a.size b.size))
          (fun x => 1#1 ++ (b.pack x).setWidth (max a.size b.size))
    | .struct _ fs, v => QType.packStruct fs v
    | .array t n, v => QType.packArrayWith t.pack n v
  termination_by structural t => t

  /-- Cast-free struct packing: head field in HIGH bits, tail fields in LOW bits. -/
  def QType.packStruct : (fs : QStruct) →
      QType.interpStruct fs → BitVec (QType.sizeStruct fs)
    | [], _ => 0#0
    | (_, t) :: rest, v => t.pack v.1 ++ QType.packStruct rest v.2
  termination_by structural fs => fs
end

/-- Cast-free array packing: element `0` in LOW bits, element `n - 1` in HIGH bits. -/
def QType.packArray (t : QType) (n : Nat) (v : QVec t.interp n) : BitVec (t.size * n) :=
  QType.packArrayWith t.pack n v

/-- Cast-free array unpacker helper parameterized by the element unpacker. -/
def QType.unpackArrayWith {t : QType} (unpackElem : BitVec t.size → t.interp) :
    (n : Nat) → BitVec (t.size * n) → QVec t.interp n
  | 0, _ => .nil
  | n + 1, bv =>
      .cons (unpackElem (bv.extractLsb' 0 t.size))
        (QType.unpackArrayWith unpackElem n (bv.extractLsb' t.size (t.size * n)))

mutual
  /-- Cast-free inverse of `QType.pack`. -/
  def QType.unpack : (t : QType) → BitVec t.size → t.interp
    | .bits _, bv => bv
    | .pair a b, bv =>
        (a.unpack (bv.extractLsb' b.size a.size), b.unpack (bv.extractLsb' 0 b.size))
    | .either a b, bv =>
        if bv.getLsbD (max a.size b.size) then
          Sum.inr (b.unpack (bv.extractLsb' 0 b.size))
        else
          Sum.inl (a.unpack (bv.extractLsb' 0 a.size))
    | .struct _ fs, bv => QType.unpackStruct fs bv
    | .array t n, bv => QType.unpackArrayWith t.unpack n bv
  termination_by structural t => t

  /-- Inverse of `QType.packStruct`. -/
  def QType.unpackStruct : (fs : QStruct) → BitVec (QType.sizeStruct fs) → QType.interpStruct fs
    | [], _ => ()
    | (_, t) :: rest, bv =>
        (t.unpack (bv.extractLsb' (QType.sizeStruct rest) t.size),
         QType.unpackStruct rest (bv.extractLsb' 0 (QType.sizeStruct rest)))
  termination_by structural fs => fs
end

mutual
  /-- Computable check that `t` contains no asymmetric `either` padding bits.
  When `true`, every raw `BitVec t.size` is canonical (`PackedValid`). -/
  def QType.hasNoPadding : QType → Bool
    | .bits _ => true
    | .pair a b => a.hasNoPadding && b.hasNoPadding
    | .either a b => (a.size == b.size) && a.hasNoPadding && b.hasNoPadding
    | .struct _ fs => QType.hasNoPaddingStruct fs
    | .array t _ => t.hasNoPadding
  termination_by structural t => t

  /-- Struct-field helper for `QType.hasNoPadding`. -/
  def QType.hasNoPaddingStruct : QStruct → Bool
    | [] => true
    | (_, t) :: rest => t.hasNoPadding && QType.hasNoPaddingStruct rest
  termination_by structural fs => fs
end

/-- A raw bitvector `bv : BitVec t.size` is canonical iff `pack (unpack bv) = bv`. -/
def QType.PackedValid (t : QType) (bv : BitVec t.size) : Prop :=
  t.pack (t.unpack bv) = bv

/-! ## 2. Decidable Type Well-Formedness (`QType.wf`) -/

/-- Decidable check that struct field names have no duplicates. -/
def QStruct.fieldNamesDistinct : QStruct → Bool
  | [] => true
  | (n, _) :: rest => !(rest.any (fun p => p.1 == n)) && QStruct.fieldNamesDistinct rest

mutual
  /-- Decidable well-formedness check on `QType` (all nested structs have distinct field names). -/
  def QType.wf : QType → Bool
    | .bits _ => true
    | .pair a b => a.wf && b.wf
    | .either a b => a.wf && b.wf
    | .struct _ fs => QStruct.fieldNamesDistinct fs && QType.wfStruct fs
    | .array t _ => t.wf
  termination_by structural t => t

  /-- Struct-field helper for `QType.wf`. -/
  def QType.wfStruct : QStruct → Bool
    | [] => true
    | (_, t) :: rest => t.wf && QType.wfStruct rest
  termination_by structural fs => fs
end

/-! ## 3. Bit-Level Reset Flattening (`QResetTree.toResetBits`) -/

/-- Convert a `BitVec w` into an LSB-first list of `QResetBit`s of length `w`. -/
def bitsToResetBits {w : Nat} (bv : BitVec w) : List QResetBit :=
  (List.range w).map (fun i => if bv.getLsbD i then .one else .zero)

mutual
  /-- Flatten a `QResetTree t` into an LSB-first list of `t.size` `QResetBit`s aligned with
  `QType.pack` (index `i` corresponds to bit `i` of `t.pack s`). -/
  def QResetTree.toResetBits : {t : QType} → QResetTree t → List QResetBit
    | t, .det val => bitsToResetBits (t.pack val)
    | t, .undef _ => List.replicate t.size .undef
    | _, .pair ra rb => rb.toResetBits ++ ra.toResetBits
    | _, .struct _ rfs => QResetFields.toResetBits rfs
    | _, .array elems => QResetArray.toResetBits elems

  /-- Flatten struct field resets in LSB-first order (tail fields low, head field high). -/
  def QResetFields.toResetBits : {fs : QStruct} → QResetFields fs → List QResetBit
    | _, .nil => []
    | _, .cons hd tl => QResetFields.toResetBits tl ++ hd.toResetBits

  /-- Flatten array element resets in LSB-first order (element `0` low, tail high). -/
  def QResetArray.toResetBits {t : QType} : {n : Nat} → QResetArray t n → List QResetBit
    | _, .nil => []
    | _, .cons hd tl => hd.toResetBits ++ QResetArray.toResetBits tl
end

/-! ## 4. Deeply Embedded Packing (`QEExpr.pack`, `@[expose]` for kernel reduction) -/

/-- Minimum index bitwidth capable of representing every `i < n` (`ceil(log2 n)`). -/
def QType.indexWidth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Cast the bitwidth index of a `QExpr` along a propositional equality `w1 = w2`. -/
def QExpr.castBits {var : QType → Type} {fn : QType → QType → Type} {w1 w2 : Nat}
    (h : w1 = w2) (e : QExpr var fn (.bits w1)) : QExpr var fn (.bits w2) :=
  h ▸ e

/-- Cast the struct field list of a `QExpr` along a propositional equality `fs1 = fs2`. -/
def QExpr.castStruct {var : QType → Type} {fn : QType → QType → Type} {name : String}
    {fs1 fs2 : QStruct} (h : fs1 = fs2)
    (e : QExpr var fn (.struct name fs1)) : QExpr var fn (.struct name fs2) :=
  h ▸ e

/-- Deeply embedded array packer helper parameterized by the element packer. -/
def QEExpr.packArrayWith {var : QType → Type} {fn : QType → QType → Type}
    {t : QType} (packElem : QExpr var fn t → QEExpr var fn (.bits t.size))
    (n : Nat) (e : QExpr var fn (.array t n)) (off : Nat) :
    (k : Nat) → QEExpr var fn (.bits (t.size * k))
  | 0 => .ret (.const 0#0)
  | k' + 1 =>
      let idxW := QType.indexWidth n
      .bind "elem_packed"
        (packElem
          (.get (.array n .hole idxW) e (.const (BitVec.ofNat idxW off, 0#0)))) fun pe =>
      .bind "rest_packed" (QEExpr.packArrayWith packElem n e (off + 1) k') fun pr =>
      .ret (QExpr.castBits (Nat.add_comm t.size (t.size * k'))
        (.binop .app (.var pe) (.var pr)))

mutual
  /-- Deeply embedded `QEExpr` that packs any Quartz expression `e : QExpr var fn t`
  into `BitVec t.size`, matching `QType.pack` bit-for-bit. -/
  def QEExpr.pack {var : QType → Type} {fn : QType → QType → Type} :
      (t : QType) → QExpr var fn t → QEExpr var fn (.bits t.size)
    | .bits _, e => .ret e
    | .pair a b, e =>
        .bind "fst_packed" (QEExpr.pack a (.get (.pairL .hole b) e .tt)) fun pa =>
        .bind "snd_packed" (QEExpr.pack b (.get (.pairR a .hole) e .tt)) fun pb =>
        .ret (QExpr.castBits (Nat.add_comm b.size a.size) (.binop .app (.var pb) (.var pa)))
    | .either l r, e =>
        let s := max l.size r.size
        .case e
          (fun lv =>
            .bind "l_packed" (QEExpr.pack l (.var lv)) fun pl =>
            .ret (QExpr.castBits (Nat.add_comm s 1)
              (.binop .app (.unop (.resize false (m := s)) (.var pl)) (.const 0#1))))
          (fun rv =>
            .bind "r_packed" (QEExpr.pack r (.var rv)) fun pr =>
            .ret (QExpr.castBits (Nat.add_comm s 1)
              (.binop .app (.unop (.resize false (m := s)) (.var pr)) (.const 1#1))))
    | .struct name fs, e => QEExpr.packStruct name [] fs e
    | .array t n, e => QEExpr.packArrayWith (QEExpr.pack t) n e 0 n
  termination_by structural t => t

  /-- Deeply embedded struct packer over suffix fields `r` given already-visited prefix `l`. -/
  def QEExpr.packStruct {var : QType → Type} {fn : QType → QType → Type}
      (name : String) (l : QStruct) :
      (r : QStruct) → QExpr var fn (.struct name (l ++ r)) →
      QEExpr var fn (.bits (QType.sizeStruct r))
    | [], _ => .ret (.const 0#0)
    | (n, t) :: fs', e =>
        .bind "f_packed" (QEExpr.pack t (.get (.struct name l n .hole fs') e .tt)) fun p =>
        .bind "fs_packed"
          (QEExpr.packStruct name (l ++ [(n, t)]) fs'
            (QExpr.castStruct (List.append_assoc l [(n, t)] fs').symm e)) fun pr =>
        .ret (QExpr.castBits (Nat.add_comm (QType.sizeStruct fs') t.size)
          (.binop .app (.var pr) (.var p)))
  termination_by structural r => r
end

end

/-! ## 5. Non-Exposed AST Maps, Rewrites & Packing Helpers -/

public section

/-- Inverse of `QType.packArray`. -/
def QType.unpackArray (t : QType) (n : Nat) (bv : BitVec (t.size * n)) : QVec t.interp n :=
  QType.unpackArrayWith t.unpack n bv

/-- Drop the first `l.length` fields from a struct value. -/
def QType.structDrop :
    (l : QStruct) → {r : QStruct} → QType.interpStruct (l ++ r) → QType.interpStruct r
  | [], _, v => v
  | (_, _) :: l', _, v => QType.structDrop l' v.2

/-- Extract a slice of `k` elements starting at index `off` (default-padded if out of bounds). -/
def QVec.sliceFrom {α : Type} (d : α) {n : Nat} (v : QVec α n) (off : Nat) :
    (k : Nat) → QVec α k
  | 0 => .nil
  | k + 1 => .cons (v.getD d off) (v.sliceFrom d (off + 1) k)

namespace QExpr

/-- Shallow structural map on immediate `QExpr` subexpressions. -/
def map {var : QType → Type} {fn : QType → QType → Type}
    (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    {t : QType} (e : QExpr var fn t) : QExpr var fn t :=
  @QExpr.casesOn var fn (fun t _ => QExpr var fn t) t e
    (fun {_} c => .const c)
    (fun {_} x => .var x)
    (fun {_} p r idx => .get p (f r) (f idx))
    (fun {_ _} op e1 => .unop op (f e1))
    (fun {_ _ _} op e1 e2 => .binop op (f e1) (f e2))
    (fun {_} c a b => .ite (f c) (f a) (f b))
    (fun {_ _} fnv arg => .call fnv (f arg))

/-- Bottom-up recursive rewrite pass on `QExpr`. -/
def rmap {var : QType → Type} {fn : QType → QType → Type}
    (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t) :
    {t : QType} → QExpr var fn t → QExpr var fn t
  | _, .const c => f (.const c)
  | _, .var x => f (.var x)
  | _, .get p r idx => f (.get p (rmap f r) (rmap f idx))
  | _, .unop op e1 => f (.unop op (rmap f e1))
  | _, .binop op e1 e2 => f (.binop op (rmap f e1) (rmap f e2))
  | _, .ite c a b => f (.ite (rmap f c) (rmap f a) (rmap f b))
  | _, .call fnv arg => f (.call fnv (rmap f arg))

/-- Shared binary-op kernel for `unapp0l`/`unapp0r` (non-exposed to keep `QBinop` matcher out of
`.olean`). -/
def unapp0Binop (isLeft : Bool) {var : QType → Type} {fn : QType → QType → Type} :
    {t1 t2 t : QType} → QBinop t1 t2 t → QExpr var fn t1 → QExpr var fn t2 → QExpr var fn t
  | _, _, _, .app (n := n) (m := m), e1, e2 =>
      if isLeft then
        Nat.casesOn (motive := fun n => QExpr var fn (.bits n) → QExpr var fn (.bits (n + m))) n
          (fun _ => .unop (.resize false (n := m) (m := 0 + m)) e2)
          (fun _ e1' => .binop .app e1' e2) e1
      else
        Nat.casesOn (motive := fun m => QExpr var fn (.bits m) → QExpr var fn (.bits (n + m))) m
          (fun _ => .unop (.resize false (n := n) (m := n + 0)) e1)
          (fun _ e2' => .binop .app e1 e2') e2
  | _, _, _, op, e1, e2 => .binop op e1 e2

/-- Unary-op kernel for `QExpr.unresizesame` (non-exposed; keeps `QUnop` matcher private). -/
def unresizesameUnop {var : QType → Type} {fn : QType → QType → Type} :
    {t1 t : QType} → QUnop t1 t → QExpr var fn t1 → QExpr var fn t
  | _, _, .resize s (n := n) (m := m), e1 =>
      if h : n = m then h ▸ e1 else .unop (.resize s (n := n) (m := m)) e1
  | _, _, op, e1 => .unop op e1

/-- Eliminate `app` whose low operand has width `0`: `0-bit ++ e2 ↦ unsignedResize e2`. -/
@[expose] def unapp0l {var : QType → Type} {fn : QType → QType → Type}
    {t : QType} (e : QExpr var fn t) : QExpr var fn t :=
  @QExpr.casesOn var fn (fun t _ => QExpr var fn t) t e
    (fun {_} c => .const c) (fun {_} x => .var x) (fun {_} p r i => .get p r i)
    (fun {_ _} op a => .unop op a)
    (fun {_ _ _} op e1 e2 => unapp0Binop true op e1 e2)
    (fun {_} c a b => .ite c a b) (fun {_ _} fnv a => .call fnv a)

/-- Eliminate `app` whose high operand has width `0`: `e1 ++ 0-bit ↦ unsignedResize e1`. -/
@[expose] def unapp0r {var : QType → Type} {fn : QType → QType → Type}
    {t : QType} (e : QExpr var fn t) : QExpr var fn t :=
  @QExpr.casesOn var fn (fun t _ => QExpr var fn t) t e
    (fun {_} c => .const c) (fun {_} x => .var x) (fun {_} p r i => .get p r i)
    (fun {_ _} op a => .unop op a)
    (fun {_ _ _} op e1 e2 => unapp0Binop false op e1 e2)
    (fun {_} c a b => .ite c a b) (fun {_ _} fnv a => .call fnv a)

/-- Eliminate identity `resize` where source and target widths match. -/
@[expose] def unresizesame {var : QType → Type} {fn : QType → QType → Type}
    {t : QType} (e : QExpr var fn t) : QExpr var fn t :=
  @QExpr.casesOn var fn (fun t _ => QExpr var fn t) t e
    (fun {_} c => .const c) (fun {_} x => .var x) (fun {_} p r i => .get p r i)
    (fun {_ _} op e1 => unresizesameUnop op e1)
    (fun {_ _ _} op a b => .binop op a b) (fun {_} c a b => .ite c a b)
    (fun {_ _} fnv a => .call fnv a)

end QExpr

namespace QEExpr

/-- Shallow structural map on `QEExpr`. -/
def map {var : QType → Type} {fn : QType → QType → Type}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    {t : QType} (e : QEExpr var fn t) : QEExpr var fn t :=
  @QEExpr.casesOn var fn (fun t _ => QEExpr var fn t) t e
    (fun {_} a => .ret (fe a))
    (fun h {_ _} a body => .letE h (fe a) (fun x => fee (body x)))
    (fun h {_ _} a body => .bind h (fee a) (fun x => fee (body x)))
    (fun {_} c a b => .ite (fe c) (fee a) (fee b))
    (fun {_ _ _} s onL onR => .case (fe s) (fun l => fee (onL l)) (fun r => fee (onR r)))
    (fun {_} p idx s v => .upd p (fe idx) (fe s) (fe v))

/-- Bottom-up recursive rewrite pass on `QEExpr`. -/
def rmap {var : QType → Type} {fn : QType → QType → Type}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t) :
    {t : QType} → QEExpr var fn t → QEExpr var fn t
  | _, .ret e => fee (.ret (QExpr.rmap fe e))
  | _, .letE h a body => fee (.letE h (QExpr.rmap fe a) (fun x => rmap fe fee (body x)))
  | _, .bind h a body => fee (.bind h (rmap fe fee a) (fun x => rmap fe fee (body x)))
  | _, .ite c a b => fee (.ite (QExpr.rmap fe c) (rmap fe fee a) (rmap fe fee b))
  | _, .case s onL onR =>
      fee (.case (QExpr.rmap fe s) (fun l => rmap fe fee (onL l)) (fun r => rmap fe fee (onR r)))
  | _, .upd p idx s v =>
      fee (.upd p (QExpr.rmap fe idx) (QExpr.rmap fe s) (QExpr.rmap fe v))

end QEExpr

namespace QFns

/-- Shallow structural map on `QFns`. -/
def map {var : QType → Type} {fn : QType → QType → Type}
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    (ffns : ∀ {a b : QType}, QFns var fn a b → QFns var fn a b)
    {a b : QType} (fs : QFns var fn a b) : QFns var fn a b :=
  @QFns.casesOn var fn a b (fun _ => QFns var fn a b) fs
    (fun {_ _} fnH argH body cont =>
      .letFn fnH argH (fun x => fee (body x)) (fun f => ffns (cont f)))
    (fun fnH argH body => .retFn fnH argH (fun x => fee (body x)))

/-- Bottom-up recursive rewrite pass on `QFns`. -/
def rmap {var : QType → Type} {fn : QType → QType → Type}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    (ffns : ∀ {a b : QType}, QFns var fn a b → QFns var fn a b)
    {a b : QType} : QFns var fn a b → QFns var fn a b
  | .letFn fnH argH body cont =>
      ffns (.letFn fnH argH (fun x => QEExpr.rmap fe fee (body x))
        (fun f => rmap fe fee ffns (cont f)))
  | .retFn fnH argH body =>
      ffns (.retFn fnH argH (fun x => QEExpr.rmap fe fee (body x)))

/-- Pre-emission simplification pass eliminating zero-width `app`s and no-op `resize`s. -/
def simplifyForEmit {var : QType → Type} {fn : QType → QType → Type} {a b : QType}
    (fs : QFns var fn a b) : QFns var fn a b :=
  QFns.rmap (fun e => QExpr.unresizesame (QExpr.unapp0l (QExpr.unapp0r e)))
    (fun e => e) (fun f => f) fs

end QFns

/-! ## 6. Compact Equational & Eliminator Interface for Downstream Parametricity (`Wf`) -/

theorem QExpr.rmap_const {var fn} (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    {t : QType} (c : t.interp) : QExpr.rmap f (.const c) = f (.const c) := by rfl
theorem QExpr.rmap_var {var fn} (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    {t : QType} (x : var t) : QExpr.rmap f (.var x) = f (.var x) := by rfl
theorem QExpr.rmap_get {var fn} (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    {t : QType} (p : QPath) (r : QExpr var fn (p.plug t)) (i : QExpr var fn p.indices) :
    QExpr.rmap f (.get p r i) = f (.get p (QExpr.rmap f r) (QExpr.rmap f i)) := by rfl
theorem QExpr.rmap_unop {var fn} (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    {t1 t : QType} (op : QUnop t1 t) (e : QExpr var fn t1) :
    QExpr.rmap f (.unop op e) = f (.unop op (QExpr.rmap f e)) := by rfl
theorem QExpr.rmap_binop {var fn} (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    {t1 t2 t : QType} (op : QBinop t1 t2 t) (a : QExpr var fn t1) (b : QExpr var fn t2) :
    QExpr.rmap f (.binop op a b) = f (.binop op (QExpr.rmap f a) (QExpr.rmap f b)) := by rfl
theorem QExpr.rmap_ite {var fn} (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    {t : QType} (c : QExpr var fn .bool) (a b : QExpr var fn t) :
    QExpr.rmap f (.ite c a b) =
      f (.ite (QExpr.rmap f c) (QExpr.rmap f a) (QExpr.rmap f b)) := by rfl
theorem QExpr.rmap_call {var fn} (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    {a t : QType} (fnv : fn a t) (e : QExpr var fn a) :
    QExpr.rmap f (.call fnv e) = f (.call fnv (QExpr.rmap f e)) := by rfl

theorem QEExpr.rmap_ret {var fn}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    {t : QType} (e : QExpr var fn t) :
    QEExpr.rmap fe fee (.ret e) = fee (.ret (QExpr.rmap fe e)) := by rfl
theorem QEExpr.rmap_letE {var fn}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    (h : String) {tx t : QType} (a : QExpr var fn tx) (b : var tx → QEExpr var fn t) :
    QEExpr.rmap fe fee (.letE h a b) =
      fee (.letE h (QExpr.rmap fe a) fun x => QEExpr.rmap fe fee (b x)) := by rfl
theorem QEExpr.rmap_bind {var fn}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    (h : String) {tx t : QType} (a : QEExpr var fn tx) (b : var tx → QEExpr var fn t) :
    QEExpr.rmap fe fee (.bind h a b) =
      fee (.bind h (QEExpr.rmap fe fee a) fun x => QEExpr.rmap fe fee (b x)) := by rfl
theorem QEExpr.rmap_ite {var fn}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    {t : QType} (c : QExpr var fn .bool) (a b : QEExpr var fn t) :
    QEExpr.rmap fe fee (.ite c a b) =
      fee (.ite (QExpr.rmap fe c) (QEExpr.rmap fe fee a) (QEExpr.rmap fe fee b)) := by rfl
theorem QEExpr.rmap_case {var fn}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    {l r t : QType} (s : QExpr var fn (.either l r))
    (onL : var l → QEExpr var fn t) (onR : var r → QEExpr var fn t) :
    QEExpr.rmap fe fee (.case s onL onR) =
      fee (.case (QExpr.rmap fe s) (fun x => QEExpr.rmap fe fee (onL x))
        (fun x => QEExpr.rmap fe fee (onR x))) := by rfl
theorem QEExpr.rmap_upd {var fn}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    {t : QType} (p : QPath) (i : QExpr var fn p.indices)
    (s : QExpr var fn (p.plug t)) (v : QExpr var fn t) :
    QEExpr.rmap fe fee (.upd p i s v) =
      fee (.upd p (QExpr.rmap fe i) (QExpr.rmap fe s) (QExpr.rmap fe v)) := by rfl

theorem QFns.rmap_letFn {var fn}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    (ffns : ∀ {a b : QType}, QFns var fn a b → QFns var fn a b)
    {fa fb a b : QType} (fnH argH : String)
    (body : var fa → QEExpr var fn fb) (cont : fn fa fb → QFns var fn a b) :
    QFns.rmap fe fee ffns (.letFn fnH argH body cont) =
      ffns (.letFn fnH argH (fun x => QEExpr.rmap fe fee (body x))
        (fun f => QFns.rmap fe fee ffns (cont f))) := by rfl
theorem QFns.rmap_retFn {var fn}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t)
    (ffns : ∀ {a b : QType}, QFns var fn a b → QFns var fn a b)
    {a b : QType} (fnH argH : String) (body : var a → QEExpr var fn b) :
    QFns.rmap fe fee ffns (.retFn fnH argH body) =
      ffns (.retFn fnH argH (fun x => QEExpr.rmap fe fee (body x))) := by rfl

theorem QFns.simplifyForEmit_eq {var fn} {a b : QType} (fs : QFns var fn a b) :
    QFns.simplifyForEmit fs =
      QFns.rmap (fun e => QExpr.unresizesame (QExpr.unapp0l (QExpr.unapp0r e)))
        (fun e => e) (fun f => f) fs := by rfl

@[elab_as_elim]
private theorem QBinop.elim_app {P : ∀ {t1 t2 t : QType}, QBinop t1 t2 t → Prop}
    (happ : ∀ {n m : Nat}, P (.app (n := n) (m := m)))
    (hother : ∀ {t1 t2 t : QType} (op : QBinop t1 t2 t),
      (∀ {var fn} (a : QExpr var fn t1) (b : QExpr var fn t2),
        QExpr.unapp0Binop true op a b = .binop op a b ∧
        QExpr.unapp0Binop false op a b = .binop op a b) → P op)
    {t1 t2 t : QType} (op : QBinop t1 t2 t) : P op := by
  cases op with
  | app => exact happ
  | _ => exact hother _ fun _ _ => ⟨rfl, rfl⟩

@[elab_as_elim]
private theorem QUnop.elim_resize {P : ∀ {t1 t : QType}, QUnop t1 t → Prop}
    (hres : ∀ (s : Bool) {n m : Nat}, P (.resize s (n := n) (m := m)))
    (hother : ∀ {t1 t : QType} (op : QUnop t1 t),
      (∀ {var fn} (a : QExpr var fn t1), QExpr.unresizesameUnop op a = .unop op a) → P op)
    {t1 t : QType} (op : QUnop t1 t) : P op := by
  cases op with
  | resize s => exact hres s
  | _ => exact hother _ fun _ => rfl

theorem QExpr.unapp0l_binop_elim {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {P : ∀ {t : QType}, QExpr var1 fn1 t → QExpr var2 fn2 t → Prop}
    {t1 t2 t : QType} (op : QBinop t1 t2 t)
    {a1 : QExpr var1 fn1 t1} {a2 : QExpr var2 fn2 t1}
    {b1 : QExpr var1 fn1 t2} {b2 : QExpr var2 fn2 t2}
    (h0 : ∀ {m : Nat} (h2 : t2 = .bits m) (ht : t = .bits (0 + m)),
      P (ht.symm ▸ QExpr.unop (.resize false (n := m) (m := 0 + m)) (h2 ▸ b1))
        (ht.symm ▸ QExpr.unop (.resize false (n := m) (m := 0 + m)) (h2 ▸ b2)))
    (hother : P (.binop op a1 b1) (.binop op a2 b2)) :
    P (QExpr.unapp0Binop true op a1 b1) (QExpr.unapp0Binop true op a2 b2) := by
  induction op using QBinop.elim_app with
  | @happ n m =>
    cases n with
    | zero => exact h0 rfl rfl
    | succ _ => exact hother
  | hother op heq => rw [(heq a1 b1).1, (heq a2 b2).1]; exact hother

theorem QExpr.unapp0r_binop_elim {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {P : ∀ {t : QType}, QExpr var1 fn1 t → QExpr var2 fn2 t → Prop}
    {t1 t2 t : QType} (op : QBinop t1 t2 t)
    {a1 : QExpr var1 fn1 t1} {a2 : QExpr var2 fn2 t1}
    {b1 : QExpr var1 fn1 t2} {b2 : QExpr var2 fn2 t2}
    (h0 : ∀ {n : Nat} (h1 : t1 = .bits n) (ht : t = .bits (n + 0)),
      P (ht.symm ▸ QExpr.unop (.resize false (n := n) (m := n + 0)) (h1 ▸ a1))
        (ht.symm ▸ QExpr.unop (.resize false (n := n) (m := n + 0)) (h1 ▸ a2)))
    (hother : P (.binop op a1 b1) (.binop op a2 b2)) :
    P (QExpr.unapp0Binop false op a1 b1) (QExpr.unapp0Binop false op a2 b2) := by
  induction op using QBinop.elim_app with
  | @happ n m =>
    cases m with
    | zero => exact h0 rfl rfl
    | succ _ => exact hother
  | hother op heq => rw [(heq a1 b1).2, (heq a2 b2).2]; exact hother

theorem QExpr.unresizesame_unop_elim {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {P : ∀ {t : QType}, QExpr var1 fn1 t → QExpr var2 fn2 t → Prop}
    {t1 t : QType} (op : QUnop t1 t)
    {e1 : QExpr var1 fn1 t1} {e2 : QExpr var2 fn2 t1}
    (hsame : ∀ (h : t1 = t), P (h ▸ e1) (h ▸ e2))
    (hother : P (.unop op e1) (.unop op e2)) :
    P (QExpr.unresizesameUnop op e1) (QExpr.unresizesameUnop op e2) := by
  induction op using QUnop.elim_resize with
  | hres s =>
    dsimp only [QExpr.unresizesameUnop]
    split
    · next h => subst h; exact hsame rfl
    · exact hother
  | hother op heq => rw [heq e1, heq e2]; exact hother

/-! ## 7. Proofs: Packing Bijection, Reset Bits, Rewrites & `QEExpr.pack` (`<= std3`) -/

/-! ### BitVec Packing Helpers (Direct, Zero `grind`/`omega`) -/

public theorem bv_extract_append_lo {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2) :
    (hi ++ lo).extractLsb' 0 w2 = lo :=
  BitVec.eq_of_getLsbD_eq fun i hi' => by
    simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]

public theorem bv_extract_append_hi {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2) :
    (hi ++ lo).extractLsb' w2 w1 = hi :=
  BitVec.eq_of_getLsbD_eq fun i hi' => by
    simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
      BitVec.getLsbD_append, Nat.not_lt_of_ge (Nat.le_add_right w2 i), ↓reduceIte,
      Nat.add_sub_cancel_left]

public theorem bv_append_extract_hi_lo {w1 w2 : Nat} (bv : BitVec (w1 + w2)) :
    bv.extractLsb' w2 w1 ++ bv.extractLsb' 0 w2 = bv :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [BitVec.getLsbD_append]
    by_cases h : i < w2
    · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        Nat.zero_add]
    · have hge := Nat.le_of_not_lt h
      have hsub : i - w2 < w1 := Nat.sub_lt_left_of_lt_add hge (Nat.add_comm w1 w2 ▸ hi)
      simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and,
        Nat.add_sub_of_le hge]

public theorem bv_getLsbD_append_zero1 {s : Nat} (p : BitVec s) :
    (0#1 ++ p).getLsbD s = false := by
  simp only [BitVec.getLsbD_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]; rfl

public theorem bv_getLsbD_append_one1 {s : Nat} (p : BitVec s) :
    (1#1 ++ p).getLsbD s = true := by
  simp only [BitVec.getLsbD_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]; rfl

public theorem bv_extract_append_setWidth {w s : Nat} (h : w ≤ s)
    (tag : BitVec 1) (v : BitVec w) :
    (tag ++ v.setWidth s).extractLsb' 0 w = v :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    have his : i < s := Nat.lt_of_lt_of_le hi h
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, his, ↓reduceIte, BitVec.getLsbD_setWidth]

public theorem bv_tag_append_extract {s : Nat} (bv : BitVec (1 + s)) :
    (if bv.getLsbD s then 1#1 else 0#1) ++ bv.extractLsb' 0 s = bv :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [BitVec.getLsbD_append]
    by_cases h : i < s
    · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        Nat.zero_add]
    · have hi' : i < s + 1 := Nat.add_comm 1 s ▸ hi
      have heq : i = s := Nat.le_antisymm (Nat.le_of_lt_succ hi') (Nat.le_of_not_lt h)
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
      cases bv.getLsbD i <;> rfl

/-! ### `QType.unpack_pack` and `QType.pack_unpack_of_valid` -/

private theorem unpackArrayWith_packArrayWith {t : QType}
    (packElem : t.interp → BitVec t.size)
    (unpackElem : BitVec t.size → t.interp)
    (hinv : ∀ v, unpackElem (packElem v) = v) :
    ∀ (n : Nat) (v : QVec t.interp n),
      QType.unpackArrayWith unpackElem n (QType.packArrayWith packElem n v) = v := by
  intro n v
  induction v with
  | nil => rfl
  | cons hd tl ih =>
      change QVec.cons
        (unpackElem ((QType.packArrayWith packElem _ tl ++ packElem hd).extractLsb' 0 t.size))
        (QType.unpackArrayWith unpackElem _
          ((QType.packArrayWith packElem _ tl ++ packElem hd).extractLsb'
            t.size (t.size * _))) = _
      rw [bv_extract_append_lo, bv_extract_append_hi, hinv hd, ih]

mutual
  private theorem unpack_pack_aux : (t : QType) → (v : t.interp) → t.unpack (t.pack v) = v
    | .bits _, _ => rfl
    | .pair a b, v => by
        dsimp only [QType.pack, QType.unpack, QType.size]
        rw [bv_extract_append_hi, bv_extract_append_lo,
          unpack_pack_aux a v.1, unpack_pack_aux b v.2]
    | .either a b, v => by
        cases v with
        | inl x =>
            dsimp only [QType.pack, QType.unpack, QType.size]
            simp only [bv_getLsbD_append_zero1, Bool.false_eq_true, ↓reduceIte]
            rw [bv_extract_append_setWidth (Nat.le_max_left a.size b.size), unpack_pack_aux a x]
        | inr x =>
            dsimp only [QType.pack, QType.unpack, QType.size]
            simp only [bv_getLsbD_append_one1, ↓reduceIte]
            rw [bv_extract_append_setWidth (Nat.le_max_right a.size b.size), unpack_pack_aux b x]
    | .struct _ fs, v => unpackStruct_packStruct_aux fs v
    | .array t n, v => unpackArrayWith_packArrayWith t.pack t.unpack (unpack_pack_aux t) n v
  termination_by structural t => t

  private theorem unpackStruct_packStruct_aux :
      (fs : QStruct) → (v : QType.interpStruct fs) →
      QType.unpackStruct fs (QType.packStruct fs v) = v
    | [], () => rfl
    | (_, t) :: rest, (v, vs) => by
        dsimp only [QType.packStruct, QType.unpackStruct, QType.sizeStruct]
        rw [bv_extract_append_hi, bv_extract_append_lo,
          unpack_pack_aux t v, unpackStruct_packStruct_aux rest vs]
  termination_by structural fs => fs
end

theorem QType.unpack_pack (t : QType) (v : t.interp) : t.unpack (t.pack v) = v :=
  unpack_pack_aux t v

theorem QType.unpackStruct_packStruct (fs : QStruct) (v : QType.interpStruct fs) :
    QType.unpackStruct fs (QType.packStruct fs v) = v :=
  unpackStruct_packStruct_aux fs v

theorem QType.unpackArray_packArray (t : QType) (n : Nat) (v : QVec t.interp n) :
    QType.unpackArray t n (QType.packArray t n v) = v :=
  unpackArrayWith_packArrayWith t.pack t.unpack (QType.unpack_pack t) n v

theorem QType.pack_unpack_of_valid {t : QType} {bv : BitVec t.size} (h : t.PackedValid bv) :
    t.pack (t.unpack bv) = bv :=
  h

theorem QType.packedValid_pack (t : QType) (v : t.interp) :
    t.PackedValid (t.pack v) :=
  congrArg t.pack (QType.unpack_pack t v)

theorem QType.pack_inj {t : QType} {v1 v2 : t.interp} (h : t.pack v1 = t.pack v2) : v1 = v2 := by
  have h' := congrArg t.unpack h
  rw [QType.unpack_pack, QType.unpack_pack] at h'
  exact h'

private theorem bv0_eq (bv : BitVec 0) : 0#0 = bv :=
  BitVec.eq_of_getLsbD_eq fun _ hi => nomatch hi

private theorem packArrayWith_unpackArrayWith {t : QType}
    (packElem : t.interp → BitVec t.size)
    (unpackElem : BitVec t.size → t.interp)
    (hinv : ∀ bv, packElem (unpackElem bv) = bv) :
    ∀ (n : Nat) (bv : BitVec (t.size * n)),
      QType.packArrayWith packElem n (QType.unpackArrayWith unpackElem n bv) = bv := by
  intro n
  induction n with
  | zero => exact bv0_eq
  | succ n ih =>
      intro bv
      change QType.packArrayWith packElem n
          (QType.unpackArrayWith unpackElem n (bv.extractLsb' t.size (t.size * n))) ++
        packElem (unpackElem (bv.extractLsb' 0 t.size)) = bv
      rw [ih, hinv, bv_append_extract_hi_lo]

private theorem bv_either_repack_true {wa wb : Nat} (hsz : wa = wb)
    (bv : BitVec (1 + max wa wb)) (hbit : bv.getLsbD (max wa wb) = true) :
    1#1 ++ (bv.extractLsb' 0 wb).setWidth (max wa wb) = bv := by
  subst hsz
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases hlt : i < max wa wa
  · have hwa : i < wa := Nat.max_self wa ▸ hlt
    simp only [hlt, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
      BitVec.getLsbD_extractLsb', hwa, Nat.zero_add]
  · have hi' : i < max wa wa + 1 := Nat.add_comm 1 _ ▸ hi
    have heq : i = max wa wa := Nat.le_antisymm (Nat.le_of_lt_succ hi') (Nat.le_of_not_lt hlt)
    subst heq
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hbit]; rfl

private theorem bv_either_repack_false {wa wb : Nat} (hsz : wa = wb)
    (bv : BitVec (1 + max wa wb)) (hbit : bv.getLsbD (max wa wb) = false) :
    0#1 ++ (bv.extractLsb' 0 wa).setWidth (max wa wb) = bv := by
  subst hsz
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases hlt : i < max wa wa
  · have hwa : i < wa := Nat.max_self wa ▸ hlt
    simp only [hlt, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
      BitVec.getLsbD_extractLsb', hwa, Nat.zero_add]
  · have hi' : i < max wa wa + 1 := Nat.add_comm 1 _ ▸ hi
    have heq : i = max wa wa := Nat.le_antisymm (Nat.le_of_lt_succ hi') (Nat.le_of_not_lt hlt)
    subst heq
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hbit]; rfl

mutual
  private theorem packedValid_of_hasNoPadding_aux :
      {t : QType} → t.hasNoPadding = true → (bv : BitVec t.size) → t.PackedValid bv
    | .bits _, _, _ => rfl
    | .pair a b, h, bv => by
        dsimp only [QType.hasNoPadding] at h
        rw [Bool.and_eq_true] at h
        unfold QType.PackedValid
        dsimp only [QType.unpack, QType.pack]
        rw [packedValid_of_hasNoPadding_aux h.1, packedValid_of_hasNoPadding_aux h.2]
        exact bv_append_extract_hi_lo bv
    | .either a b, h, bv => by
        dsimp only [QType.hasNoPadding] at h
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨hsz, ha⟩, hb⟩
        unfold QType.PackedValid; dsimp only [QType.unpack, QType.size] at bv ⊢
        split
        · next hbit =>
            dsimp only [QType.pack]
            rw [packedValid_of_hasNoPadding_aux hb]
            exact bv_either_repack_true hsz bv hbit
        · next hbit =>
            dsimp only [QType.pack]
            rw [packedValid_of_hasNoPadding_aux ha]
            exact bv_either_repack_false hsz bv (Bool.eq_false_iff.mpr hbit)
    | .struct _ fs, h, bv => packedValidStruct_of_hasNoPadding_aux h bv
    | .array t n, h, bv =>
        packArrayWith_unpackArrayWith t.pack t.unpack
          (packedValid_of_hasNoPadding_aux h) n bv
  termination_by structural t => t

  private theorem packedValidStruct_of_hasNoPadding_aux :
      {fs : QStruct} → QType.hasNoPaddingStruct fs = true →
      (bv : BitVec (QType.sizeStruct fs)) →
      QType.packStruct fs (QType.unpackStruct fs bv) = bv
    | [], _, bv => bv0_eq bv
    | (_, t) :: rest, h, bv => by
        dsimp only [QType.hasNoPaddingStruct] at h
        rw [Bool.and_eq_true] at h
        dsimp only [QType.unpackStruct, QType.packStruct]
        rw [packedValid_of_hasNoPadding_aux h.1, packedValidStruct_of_hasNoPadding_aux h.2]
        exact bv_append_extract_hi_lo bv
  termination_by structural fs => fs
end

theorem QType.packedValid_of_hasNoPadding {t : QType} (h : t.hasNoPadding = true)
    (bv : BitVec t.size) : t.PackedValid bv :=
  packedValid_of_hasNoPadding_aux h bv

theorem QType.packedValidStruct_of_hasNoPadding {fs : QStruct}
    (h : QType.hasNoPaddingStruct fs = true) (bv : BitVec (QType.sizeStruct fs)) :
    QType.packStruct fs (QType.unpackStruct fs bv) = bv :=
  packedValidStruct_of_hasNoPadding_aux h bv

/-! ### `QStruct.fieldNamesDistinct` vs `List.Nodup` -/

theorem QStruct.fieldNamesDistinct_iff_nodup (fs : QStruct) :
    QStruct.fieldNamesDistinct fs = true ↔ (fs.map Prod.fst).Nodup := by
  induction fs with
  | nil => exact ⟨fun _ => List.nodup_nil, fun _ => rfl⟩
  | cons hd rest ih =>
      rcases hd with ⟨n, _⟩
      dsimp only [QStruct.fieldNamesDistinct]
      rw [Bool.and_eq_true, Bool.not_eq_true', List.map_cons, List.nodup_cons, ih]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro hnot hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
        have hany : rest.any (fun q => q.1 == p.1) = true :=
          List.any_eq_true.mpr ⟨p, hp, beq_self_eq_true p.1⟩
        exact Bool.false_ne_true (hnot.symm.trans hany)
      · intro hnot
        cases h : rest.any (fun q => q.1 == n) with
        | false => rfl
        | true =>
            rcases List.any_eq_true.mp h with ⟨p, hp, heq⟩
            exact absurd (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp heq⟩) hnot

/-! ### `QResetTree.toResetBits` Length -/

@[simp]
theorem bitsToResetBits_length {w : Nat} (bv : BitVec w) :
    (bitsToResetBits bv).length = w := by
  unfold bitsToResetBits; rw [List.length_map, List.length_range]

mutual
  private theorem toResetBits_length_aux :
      {t : QType} → (r : QResetTree t) → r.toResetBits.length = t.size
    | _, .det _ => bitsToResetBits_length _
    | _, .undef _ => List.length_replicate ..
    | _, .pair ra rb => by
        dsimp only [QResetTree.toResetBits, QType.size]
        rw [List.length_append, toResetBits_length_aux ra, toResetBits_length_aux rb, Nat.add_comm]
    | _, .struct _ rfs => toResetBits_fields_length_aux rfs
    | _, .array elems => toResetBits_array_length_aux elems

  private theorem toResetBits_fields_length_aux :
      {fs : QStruct} → (rfs : QResetFields fs) →
      (QResetFields.toResetBits rfs).length = QType.sizeStruct fs
    | _, .nil => rfl
    | _, .cons hd tl => by
        change (QResetFields.toResetBits tl ++ hd.toResetBits).length = _
        dsimp only [QType.sizeStruct]
        rw [List.length_append, toResetBits_length_aux hd, toResetBits_fields_length_aux tl,
          Nat.add_comm]

  private theorem toResetBits_array_length_aux {t : QType} :
      {n : Nat} → (elems : QResetArray t n) →
      (QResetArray.toResetBits elems).length = t.size * n
    | _, .nil => rfl
    | _, .cons hd tl => by
        change (hd.toResetBits ++ QResetArray.toResetBits tl).length = _
        rw [List.length_append, toResetBits_length_aux hd, toResetBits_array_length_aux tl,
          Nat.mul_succ, Nat.add_comm]
end

theorem QResetTree.toResetBits_length {t : QType} (r : QResetTree t) :
    r.toResetBits.length = t.size := toResetBits_length_aux r

theorem QResetFields.toResetBits_length {fs : QStruct} (rfs : QResetFields fs) :
    (QResetFields.toResetBits rfs).length = QType.sizeStruct fs :=
  toResetBits_fields_length_aux rfs

theorem QResetArray.toResetBits_length {t : QType} {n : Nat} (elems : QResetArray t n) :
    (QResetArray.toResetBits elems).length = t.size * n :=
  toResetBits_array_length_aux elems

/-! ### Rewrite Soundness (`rmap`, `unapp0l`, `unapp0r`, `unresizesame`, `simplifyForEmit`) -/

theorem QExpr.interp_rmap
    (f : ∀ {t : QType}, QExpr QType.interp QType.interpFn t →
          QExpr QType.interp QType.interpFn t)
    (hf : ∀ {t : QType} (e : QExpr QType.interp QType.interpFn t), (f e).interp = e.interp)
    {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QExpr.rmap f e).interp = e.interp := by
  induction e with
  | const c => exact hf (.const c)
  | var x => exact hf (.var x)
  | get p r idx ihr ihi =>
      rw [QExpr.rmap_get, hf]; dsimp only [QExpr.interp]; rw [ihr, ihi]
  | unop op e1 ihe =>
      rw [QExpr.rmap_unop, hf]; dsimp only [QExpr.interp]; rw [ihe]
  | binop op e1 e2 ih1 ih2 =>
      rw [QExpr.rmap_binop, hf]; dsimp only [QExpr.interp]; rw [ih1, ih2]
  | ite c a b ihc iha ihb =>
      rw [QExpr.rmap_ite, hf]; dsimp only [QExpr.interp]; rw [ihc, iha, ihb]
  | call fnv arg iha =>
      rw [QExpr.rmap_call, hf]; dsimp only [QExpr.interp]; rw [iha]

private theorem qeexpr_interp_case_eq {l r t : QType}
    (s : QExpr QType.interp QType.interpFn (.either l r))
    (onL : l.interp → QEExpr QType.interp QType.interpFn t)
    (onR : r.interp → QEExpr QType.interp QType.interpFn t) :
    (QEExpr.case s onL onR).interp =
      match s.interp with | Sum.inl v => (onL v).interp | Sum.inr v => (onR v).interp := by
  delta QEExpr.interp
  dsimp only [QEExpr.brecOn, QEExpr.interp._f]
  cases s.interp <;> rfl

theorem QEExpr.interp_rmap
    (fe : ∀ {t : QType}, QExpr QType.interp QType.interpFn t →
           QExpr QType.interp QType.interpFn t)
    (fee : ∀ {t : QType}, QEExpr QType.interp QType.interpFn t →
            QEExpr QType.interp QType.interpFn t)
    (hfe : ∀ {t : QType} (e : QExpr QType.interp QType.interpFn t), (fe e).interp = e.interp)
    (hfee : ∀ {t : QType} (e : QEExpr QType.interp QType.interpFn t), (fee e).interp = e.interp)
    {t : QType} (e : QEExpr QType.interp QType.interpFn t) :
    (QEExpr.rmap fe fee e).interp = e.interp := by
  induction e with
  | ret e =>
      rw [QEExpr.rmap_ret, hfee]; exact QExpr.interp_rmap fe hfe e
  | letE h a body ihb =>
      rw [QEExpr.rmap_letE, hfee]; dsimp only [QEExpr.interp]
      rw [QExpr.interp_rmap fe hfe a]; exact ihb a.interp
  | bind h a body iha ihb =>
      rw [QEExpr.rmap_bind, hfee]; dsimp only [QEExpr.interp]
      rw [iha]; exact ihb a.interp
  | ite c a b iha ihb =>
      rw [QEExpr.rmap_ite, hfee]; dsimp only [QEExpr.interp]
      rw [QExpr.interp_rmap fe hfe c, iha, ihb]
  | case s onL onR ihL ihR =>
      rw [QEExpr.rmap_case, hfee, qeexpr_interp_case_eq, qeexpr_interp_case_eq,
        QExpr.interp_rmap fe hfe s]
      cases s.interp with
      | inl v => exact ihL v
      | inr v => exact ihR v
  | upd p idx s v =>
      rw [QEExpr.rmap_upd, hfee]; dsimp only [QEExpr.interp]
      rw [QExpr.interp_rmap fe hfe idx, QExpr.interp_rmap fe hfe s, QExpr.interp_rmap fe hfe v]

theorem QFns.interp_rmap
    (fe : ∀ {t : QType}, QExpr QType.interp QType.interpFn t →
           QExpr QType.interp QType.interpFn t)
    (fee : ∀ {t : QType}, QEExpr QType.interp QType.interpFn t →
            QEExpr QType.interp QType.interpFn t)
    (ffns : ∀ {a b : QType}, QFns QType.interp QType.interpFn a b →
             QFns QType.interp QType.interpFn a b)
    (hfe : ∀ {t : QType} (e : QExpr QType.interp QType.interpFn t), (fe e).interp = e.interp)
    (hfee : ∀ {t : QType} (e : QEExpr QType.interp QType.interpFn t), (fee e).interp = e.interp)
    (hffns : ∀ {a b : QType} (fs : QFns QType.interp QType.interpFn a b) (x : a.interp),
              (ffns fs).interp x = fs.interp x)
    {a b : QType} (fs : QFns QType.interp QType.interpFn a b) (x : a.interp) :
    (QFns.rmap fe fee ffns fs).interp x = fs.interp x := by
  induction fs with
  | letFn fnH argH body cont ihc =>
      rw [QFns.rmap_letFn, hffns]; dsimp only [QFns.interp]
      have hfun : (fun v => (QEExpr.rmap fe fee (body v)).interp) = (fun v => (body v).interp) :=
        funext fun v => QEExpr.interp_rmap fe fee hfe hfee (body v)
      rw [hfun]; exact ihc _
  | retFn fnH argH body =>
      rw [QFns.rmap_retFn, hffns]; exact QEExpr.interp_rmap fe fee hfe hfee (body x)

theorem interp_unapp0l {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QExpr.unapp0l e).interp = e.interp := by
  cases e with
  | binop op e1 e2 =>
      induction op using QBinop.elim_app with
      | @happ n m =>
        cases n with
        | zero =>
            change e2.interp.setWidth (0 + m) = (e2.interp ++ e1.interp).cast (Nat.add_comm m 0)
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
              BitVec.getLsbD_cast, BitVec.getLsbD_append, Nat.not_lt_zero, ↓reduceIte,
              Nat.sub_zero]
        | succ _ => rfl
      | hother op heq => dsimp only [QExpr.unapp0l]; rw [(heq e1 e2).1]
  | _ => rfl

theorem interp_unapp0r {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QExpr.unapp0r e).interp = e.interp := by
  cases e with
  | binop op e1 e2 =>
      induction op using QBinop.elim_app with
      | @happ n m =>
        cases m with
        | zero =>
            change e1.interp.setWidth (n + 0) = (e2.interp ++ e1.interp).cast (Nat.add_comm 0 n)
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have hin : i < n := Nat.add_zero n ▸ hi
            simp only [BitVec.getLsbD_setWidth, hi, hin, decide_true, Bool.true_and,
              BitVec.getLsbD_cast, BitVec.getLsbD_append, ↓reduceIte]
        | succ _ => rfl
      | hother op heq => dsimp only [QExpr.unapp0r]; rw [(heq e1 e2).2]
  | _ => rfl

theorem interp_unresizesame {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QExpr.unresizesame e).interp = e.interp := by
  cases e with
  | unop op e1 =>
      induction op using QUnop.elim_resize with
      | hres s =>
        dsimp only [QExpr.unresizesame, QExpr.unresizesameUnop]
        split
        · next h =>
            subst h
            cases s with
            | false => exact (BitVec.setWidth_eq e1.interp).symm
            | true => exact (BitVec.signExtend_eq e1.interp).symm
        · rfl
      | hother op heq => dsimp only [QExpr.unresizesame]; rw [heq e1]
  | _ => rfl

theorem QFns.interp_simplifyForEmit {a b : QType}
    (fs : QFns QType.interp QType.interpFn a b) (x : a.interp) :
    (QFns.simplifyForEmit fs).interp x = fs.interp x :=
  QFns.interp_rmap _ _ _
    (fun e => by rw [interp_unresizesame, interp_unapp0l, interp_unapp0r])
    (fun _ => rfl) (fun _ _ => rfl) fs x

/-! ### `QEExpr.pack` Soundness (`interp_eexpr_pack`) -/

private theorem castBits_interp {w1 w2 : Nat} (h : w1 = w2)
    (e : QExpr QType.interp QType.interpFn (.bits w1)) :
    (QExpr.castBits h e).interp = e.interp.cast h := by subst h; rfl

private theorem castStruct_interp {name : String} {fs1 fs2 : QStruct} (h : fs1 = fs2)
    (e : QExpr QType.interp QType.interpFn (.struct name fs1)) :
    (QExpr.castStruct h e).interp = (h ▸ e.interp : QType.interpStruct fs2) := by subst h; rfl

private theorem structDrop_fst :
    ∀ (l : QStruct) {n : String} {t : QType} {r : QStruct}
      (v : QType.interpStruct (l ++ (n, t) :: r)),
      (QType.structDrop l v).1 = QType.structGetAt l v := by
  intro l
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons hd l' ih => intro _ _ _ v; exact ih v.2

private theorem ndrec_cons_snd {n0 : String} {t0 : QType} {l1 l2 : QStruct}
    (h : (n0, t0) :: l1 = (n0, t0) :: l2) (h' : l1 = l2)
    (v : t0.interp × QType.interpStruct l1) :
    (@Eq.ndrec QStruct ((n0, t0) :: l1) QType.interpStruct v ((n0, t0) :: l2) h).2 =
      @Eq.ndrec QStruct l1 QType.interpStruct v.2 l2 h' := by
  subst h'
  rfl

private theorem structDrop_snd :
    ∀ (l : QStruct) {n : String} {t : QType} {r : QStruct}
      (v : QType.interpStruct (l ++ (n, t) :: r)),
      (QType.structDrop l v).2 =
        QType.structDrop (l ++ [(n, t)])
          ((List.append_assoc l [(n, t)] r).symm ▸ v) := by
  intro l
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons hd l' ih =>
      rcases hd with ⟨n0, t0⟩
      intro n t r v
      dsimp only [QType.structDrop]
      simp only [List.cons_append]
      dsimp only [QType.structDrop]
      have h := ndrec_cons_snd (n0 := n0) (t0 := t0)
        (List.append_assoc ((n0, t0) :: l') [(n, t)] r).symm
        (List.append_assoc l' [(n, t)] r).symm v
      rw [h]
      exact ih v.2

private theorem getD_sliceFrom {α : Type} (d : α) {n : Nat} (v : QVec α n) :
    ∀ (k off j : Nat), j < k → (v.sliceFrom d off k).getD d j = v.getD d (off + j) := by
  intro k
  induction k with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
      intro off j h
      cases j with
      | zero => dsimp only [QVec.sliceFrom, QVec.getD]; rw [Nat.add_zero]
      | succ j =>
          dsimp only [QVec.sliceFrom]
          rw [QVec.getD_cons_succ, ih (off + 1) j (Nat.lt_of_succ_lt_succ h)]
          rw [Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]

private theorem sliceFrom_zero_eq {α : Type} (d : α) {n : Nat} (v : QVec α n) :
    v.sliceFrom d 0 n = v := by
  apply QVec.ext_getD d
  intro i hi
  rw [getD_sliceFrom d v n 0 i hi, Nat.zero_add]

private theorem lt_two_pow_indexWidth {n off : Nat} (h : off < n) :
    off < 2 ^ QType.indexWidth n := by
  unfold QType.indexWidth
  by_cases hle : n ≤ 1
  · simp only [hle, ↓reduceIte]; exact Nat.lt_of_lt_of_le h hle
  · simp only [hle, ↓reduceIte]
    have hne : n - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.lt_of_not_le hle)
    have hlog : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) :=
      (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    exact Nat.lt_of_le_of_lt (Nat.le_sub_one_of_lt h) hlog

private theorem cast_comm_app {n m : Nat} (a : BitVec n) (b : BitVec m) :
    ((b ++ a).cast (Nat.add_comm m n)).cast (Nat.add_comm n m) = b ++ a := by
  rw [BitVec.cast_cast]; rfl

private theorem interp_eexpr_packArrayWith {t : QType}
    (packElem : QExpr QType.interp QType.interpFn t →
      QEExpr QType.interp QType.interpFn (.bits t.size))
    (hpack : ∀ e, (packElem e).interp = t.pack e.interp)
    (n : Nat) (e : QExpr QType.interp QType.interpFn (.array t n)) :
    ∀ (off k : Nat), off + k ≤ n →
      (QEExpr.packArrayWith packElem n e off k).interp =
        QType.packArrayWith t.pack k (e.interp.sliceFrom t.default off k) := by
  intro off k
  induction k generalizing off with
  | zero => intro _; rfl
  | succ k' ih =>
      intro hle
      have hoff : off < n :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k')) hle
      have hmod : off % 2 ^ QType.indexWidth n = off :=
        Nat.mod_eq_of_lt (lt_two_pow_indexWidth hoff)
      have hle' : off + 1 + k' ≤ n := by
        rw [Nat.add_assoc, Nat.add_comm 1 k', ← Nat.add_assoc]; exact hle
      dsimp only [QEExpr.packArrayWith, QEExpr.interp]
      rw [castBits_interp]
      dsimp only [QExpr.interp, QBinop.interp]
      rw [hpack, ih (off + 1) hle']
      dsimp only [QExpr.interp, QPath.get, QVec.sliceFrom, QType.packArrayWith]
      rw [BitVec.toNat_ofNat, hmod]
      exact cast_comm_app _ _

mutual
  private theorem interp_eexpr_pack_aux :
      (t : QType) → (e : QExpr QType.interp QType.interpFn t) →
      (QEExpr.pack t e).interp = t.pack e.interp
    | .bits _, _ => rfl
    | .pair a b, e => by
        dsimp only [QEExpr.pack, QEExpr.interp, QType.size]
        rw [castBits_interp]
        dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.pack]
        rw [interp_eexpr_pack_aux a, interp_eexpr_pack_aux b]
        exact cast_comm_app _ _
    | .either l r, e => by
        dsimp only [QEExpr.pack, QType.size]
        rw [qeexpr_interp_case_eq]
        cases e.interp <;>
          (dsimp only [QEExpr.interp]
           rw [castBits_interp]
           dsimp only [QExpr.interp, QUnop.interp, QBinop.interp, QType.pack]
           rw [interp_eexpr_pack_aux]
           exact cast_comm_app _ _)
    | .struct name fs, e => interp_eexpr_packStruct_aux name [] fs e
    | .array t n, e => by
        dsimp only [QEExpr.pack, QType.pack, QType.size]
        rw [← sliceFrom_zero_eq t.default e.interp]
        exact interp_eexpr_packArrayWith (QEExpr.pack t) (interp_eexpr_pack_aux t) n e 0 n
          (by rw [Nat.zero_add]; exact Nat.le_refl n)
  termination_by structural t => t

  private theorem interp_eexpr_packStruct_aux (name : String) (l : QStruct) :
      (r : QStruct) → (e : QExpr QType.interp QType.interpFn (.struct name (l ++ r))) →
      (QEExpr.packStruct name l r e).interp =
        QType.packStruct r (QType.structDrop l e.interp)
    | [], _ => rfl
    | (n, t) :: fs', e => by
        dsimp only [QEExpr.packStruct, QEExpr.interp, QType.sizeStruct]
        rw [castBits_interp]
        dsimp only [QExpr.interp, QBinop.interp]
        rw [interp_eexpr_pack_aux t, interp_eexpr_packStruct_aux name (l ++ [(n, t)]) fs',
          castStruct_interp]
        dsimp only [QExpr.interp, QPath.get, QType.packStruct]
        rw [cast_comm_app, structDrop_fst l e.interp, structDrop_snd l e.interp]
        rfl
  termination_by structural r => r
end

theorem interp_eexpr_pack (t : QType) (e : QExpr QType.interp QType.interpFn t) :
    (QEExpr.pack t e).interp = t.pack e.interp :=
  interp_eexpr_pack_aux t e

theorem interp_eexpr_packStruct (name : String) (l r : QStruct)
    (e : QExpr QType.interp QType.interpFn (.struct name (l ++ r))) :
    (QEExpr.packStruct name l r e).interp =
      QType.packStruct r (QType.structDrop l e.interp) :=
  interp_eexpr_packStruct_aux name l r e

end

end LeanQbe.T.Examples.Quartz
