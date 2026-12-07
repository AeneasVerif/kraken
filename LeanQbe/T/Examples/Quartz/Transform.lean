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

namespace LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Zero-Cast Bit Packing & Unpacking (`QType.pack` / `QType.unpack`) -/

/-- Cast-free array packer helper parameterized by the element packer (keeps `QType.pack`
structurally recursive on `QType`). Element `0` goes in LOW bits, `n - 1` in HIGH bits. -/
def QType.packArrayWith {t : QType} (packElem : t.interp → BitVec t.size) :
    (n : Nat) → QVec t.interp n → BitVec (t.size * n)
  | 0, .nil => 0#0
  | n + 1, .cons hd tl => QType.packArrayWith packElem n tl ++ packElem hd

mutual
  /-- Cast-free bit packing matching upstream `transform.v` & `sv.v` bit-for-bit. -/
  def QType.pack : (t : QType) → t.interp → BitVec t.size
    | .bits _, v => v
    | .pair a b, (x, y) => a.pack x ++ b.pack y
    | .either a b, Sum.inl v => 0#1 ++ (a.pack v).setWidth (max a.size b.size)
    | .either a b, Sum.inr v => 1#1 ++ (b.pack v).setWidth (max a.size b.size)
    | .struct _ fs, v => QType.packStruct fs v
    | .array t n, v => QType.packArrayWith t.pack n v

  /-- Cast-free struct packing: head field in HIGH bits, tail fields in LOW bits. -/
  def QType.packStruct : (fs : QStruct) →
      QType.interpStruct fs → BitVec (QType.sizeStruct fs)
    | [], _ => 0#0
    | (_, t) :: rest, (v, vs) => t.pack v ++ QType.packStruct rest vs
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

  /-- Inverse of `QType.packStruct`. -/
  def QType.unpackStruct : (fs : QStruct) → BitVec (QType.sizeStruct fs) → QType.interpStruct fs
    | [], _ => ()
    | (_, t) :: rest, bv =>
        (t.unpack (bv.extractLsb' (QType.sizeStruct rest) t.size),
         QType.unpackStruct rest (bv.extractLsb' 0 (QType.sizeStruct rest)))
end

/-- Inverse of `QType.packArray`. -/
def QType.unpackArray (t : QType) (n : Nat) (bv : BitVec (t.size * n)) : QVec t.interp n :=
  QType.unpackArrayWith t.unpack n bv

mutual
  /-- Computable check that `t` contains no asymmetric `either` padding bits.
  When `true`, every raw `BitVec t.size` is canonical (`PackedValid`). -/
  def QType.hasNoPadding : QType → Bool
    | .bits _ => true
    | .pair a b => a.hasNoPadding && b.hasNoPadding
    | .either a b => (a.size == b.size) && a.hasNoPadding && b.hasNoPadding
    | .struct _ fs => QType.hasNoPaddingStruct fs
    | .array t _ => t.hasNoPadding

  /-- Struct-field helper for `QType.hasNoPadding`. -/
  def QType.hasNoPaddingStruct : QStruct → Bool
    | [] => true
    | (_, t) :: rest => t.hasNoPadding && QType.hasNoPaddingStruct rest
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

  /-- Struct-field helper for `QType.wf`. -/
  def QType.wfStruct : QStruct → Bool
    | [] => true
    | (_, t) :: rest => t.wf && QType.wfStruct rest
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
    | [], .nil => []
    | (_, _) :: _, .cons hd tl => QResetFields.toResetBits tl ++ hd.toResetBits

  /-- Flatten array element resets in LSB-first order (element `0` low, tail high). -/
  def QResetArray.toResetBits {t : QType} : {n : Nat} → QResetArray t n → List QResetBit
    | 0, .nil => []
    | _ + 1, .cons hd tl => hd.toResetBits ++ QResetArray.toResetBits tl
end

/-! ## 4. AST Maps & Semantics-Preserving Rewrites -/

namespace QExpr

/-- Shallow structural map on immediate `QExpr` subexpressions. -/
def map {var : QType → Type} {fn : QType → QType → Type}
    (f : ∀ {t : QType}, QExpr var fn t → QExpr var fn t) :
    {t : QType} → QExpr var fn t → QExpr var fn t
  | _, .const c => .const c
  | _, .var x => .var x
  | _, .get p r idx => .get p (f r) (f idx)
  | _, .unop op e1 => .unop op (f e1)
  | _, .binop op e1 e2 => .binop op (f e1) (f e2)
  | _, .ite c a b => .ite (f c) (f a) (f b)
  | _, .call fnv arg => .call fnv (f arg)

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

/-- Eliminate `app` whose low operand has width `0`: `0-bit ++ e2 ↦ unsignedResize e2`. -/
def unapp0l {var : QType → Type} {fn : QType → QType → Type} :
    {t : QType} → QExpr var fn t → QExpr var fn t
  | _, .binop op e1 e2 =>
      match op, e1, e2 with
      | .app (n := 0) (m := m), _, e2 => .unop (.resize false (n := m) (m := 0 + m)) e2
      | op', e1, e2 => .binop op' e1 e2
  | _, e => e

/-- Eliminate `app` whose high operand has width `0`: `e1 ++ 0-bit ↦ unsignedResize e1`. -/
def unapp0r {var : QType → Type} {fn : QType → QType → Type} :
    {t : QType} → QExpr var fn t → QExpr var fn t
  | _, .binop op e1 e2 =>
      match op, e1, e2 with
      | .app (n := n) (m := 0), e1, _ => .unop (.resize false (n := n) (m := n + 0)) e1
      | op', e1, e2 => .binop op' e1 e2
  | _, e => e

/-- Eliminate identity `resize` where source and target widths match. -/
def unresizesame {var : QType → Type} {fn : QType → QType → Type} :
    {t : QType} → QExpr var fn t → QExpr var fn t
  | _, .unop op e1 =>
      match op, e1 with
      | .resize s (n := n) (m := m), e1 =>
          if h : n = m then h ▸ e1 else .unop (.resize s (n := n) (m := m)) e1
      | op', e1 => .unop op' e1
  | _, e => e

end QExpr

namespace QEExpr

/-- Shallow structural map on `QEExpr`. -/
def map {var : QType → Type} {fn : QType → QType → Type}
    (fe : ∀ {t : QType}, QExpr var fn t → QExpr var fn t)
    (fee : ∀ {t : QType}, QEExpr var fn t → QEExpr var fn t) :
    {t : QType} → QEExpr var fn t → QEExpr var fn t
  | _, .ret e => .ret (fe e)
  | _, .letE h a body => .letE h (fe a) (fun x => fee (body x))
  | _, .bind h a body => .bind h (fee a) (fun x => fee (body x))
  | _, .ite c a b => .ite (fe c) (fee a) (fee b)
  | _, .case s onL onR => .case (fe s) (fun l => fee (onL l)) (fun r => fee (onR r))
  | _, .upd p idx s v => .upd p (fe idx) (fe s) (fe v)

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
    {a b : QType} : QFns var fn a b → QFns var fn a b
  | .letFn fnH argH body cont =>
      .letFn fnH argH (fun x => fee (body x)) (fun f => ffns (cont f))
  | .retFn fnH argH body =>
      .retFn fnH argH (fun x => fee (body x))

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

/-! ## 5. Deeply Embedded Packing (`QEExpr.pack`) -/

/-- Minimum index bitwidth capable of representing every `i < n` (`ceil(log2 n)`). -/
def QType.indexWidth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Drop the first `l.length` fields from a struct value. -/
def QType.structDrop :
    (l : QStruct) → {r : QStruct} → QType.interpStruct (l ++ r) → QType.interpStruct r
  | [], _, v => v
  | (_, _) :: l', _, (_, rest) => QType.structDrop l' rest

/-- Extract a slice of `k` elements starting at index `off` (default-padded if out of bounds). -/
def QVec.sliceFrom {α : Type} (d : α) {n : Nat} (v : QVec α n) (off : Nat) :
    (k : Nat) → QVec α k
  | 0 => .nil
  | k + 1 => .cons (v.getD d off) (v.sliceFrom d (off + 1) k)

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
end

end

/-! ## 6. Proofs: Packing Bijection, Reset Bits, Rewrites & `QEExpr.pack` (`<= std3`) -/

public section

/-! ### BitVec Packing Helpers -/

private theorem bv_extract_append_lo {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2) :
    (hi ++ lo).extractLsb' 0 w2 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp [BitVec.getLsbD_append, hiLt]

private theorem bv_extract_append_hi {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2) :
    (hi ++ lo).extractLsb' w2 w1 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  have hnot : ¬ (w2 + i < w2) := by omega
  simp [BitVec.getLsbD_append, hiLt, hnot]

private theorem bv_append_extract_hi_lo {w1 w2 : Nat} (bv : BitVec (w1 + w2)) :
    bv.extractLsb' w2 w1 ++ bv.extractLsb' 0 w2 = bv := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h : i < w2
  · simp [h]
  · have hlt : i - w2 < w1 := by omega
    have hadd : w2 + (i - w2) = i := by omega
    simp [h, hlt, hadd]

private theorem bv_getLsbD_append_zero1 {s : Nat} (p : BitVec s) :
    (0#1 ++ p).getLsbD s = false := by
  simp only [BitVec.getLsbD_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
  rfl

private theorem bv_getLsbD_append_one1 {s : Nat} (p : BitVec s) :
    (1#1 ++ p).getLsbD s = true := by
  simp only [BitVec.getLsbD_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
  rfl

private theorem bv_extract_append_setWidth {w s : Nat} (h : w ≤ s)
    (tag : BitVec 1) (v : BitVec w) :
    (tag ++ v.setWidth s).extractLsb' 0 w = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  have h1 : i < s := Nat.lt_of_lt_of_le hiLt h
  simp [BitVec.getLsbD_append, hiLt, h1]

private theorem bv_tag_append_extract {s : Nat} (bv : BitVec (1 + s)) :
    (if bv.getLsbD s then 1#1 else 0#1) ++ bv.extractLsb' 0 s = bv := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h : i < s
  · simp [h]
  · have heq : i = s := by omega
    subst heq
    cases hb : bv.getLsbD i <;> simp

/-! ### `QType.unpack_pack` and `QType.pack_unpack_of_valid` -/

private theorem unpackArrayWith_packArrayWith {t : QType}
    (packElem : t.interp → BitVec t.size)
    (unpackElem : BitVec t.size → t.interp)
    (hinv : ∀ v, unpackElem (packElem v) = v) :
    ∀ (n : Nat) (v : QVec t.interp n),
      QType.unpackArrayWith unpackElem n (QType.packArrayWith packElem n v) = v
  | 0, .nil => rfl
  | n + 1, .cons hd tl => by
      simp only [QType.packArrayWith, QType.unpackArrayWith, bv_extract_append_hi,
        bv_extract_append_lo, hinv hd,
        unpackArrayWith_packArrayWith packElem unpackElem hinv n tl]

mutual
  theorem QType.unpack_pack : (t : QType) → (v : t.interp) → t.unpack (t.pack v) = v
    | .bits _, _ => rfl
    | .pair a b, (x, y) => by
        simp only [QType.pack, QType.unpack, QType.size]
        rw [bv_extract_append_hi, bv_extract_append_lo,
            QType.unpack_pack a x, QType.unpack_pack b y]
    | .either a b, Sum.inl v => by
        simp only [QType.pack, QType.unpack, QType.size,
          bv_getLsbD_append_zero1, Bool.false_eq_true, ↓reduceIte]
        rw [bv_extract_append_setWidth (Nat.le_max_left a.size b.size), QType.unpack_pack a v]
    | .either a b, Sum.inr v => by
        simp only [QType.pack, QType.unpack, QType.size,
          bv_getLsbD_append_one1, ↓reduceIte]
        rw [bv_extract_append_setWidth (Nat.le_max_right a.size b.size), QType.unpack_pack b v]
    | .struct _ fs, v => QType.unpackStruct_packStruct fs v
    | .array t n, v => unpackArrayWith_packArrayWith t.pack t.unpack (QType.unpack_pack t) n v

  theorem QType.unpackStruct_packStruct :
      (fs : QStruct) → (v : QType.interpStruct fs) →
      QType.unpackStruct fs (QType.packStruct fs v) = v
    | [], () => rfl
    | (_, t) :: rest, (v, vs) => by
        simp only [QType.packStruct, QType.unpackStruct, QType.sizeStruct]
        rw [bv_extract_append_hi, bv_extract_append_lo,
            QType.unpack_pack t v, QType.unpackStruct_packStruct rest vs]
end

theorem QType.unpackArray_packArray (t : QType) (n : Nat) (v : QVec t.interp n) :
    QType.unpackArray t n (QType.packArray t n v) = v :=
  unpackArrayWith_packArrayWith t.pack t.unpack (QType.unpack_pack t) n v

theorem QType.pack_unpack_of_valid {t : QType} {bv : BitVec t.size} (h : t.PackedValid bv) :
    t.pack (t.unpack bv) = bv :=
  h

theorem QType.packedValid_pack (t : QType) (v : t.interp) :
    t.PackedValid (t.pack v) := by
  unfold QType.PackedValid
  rw [QType.unpack_pack]

theorem QType.pack_inj {t : QType} {v1 v2 : t.interp} (h : t.pack v1 = t.pack v2) : v1 = v2 := by
  have h1 := QType.unpack_pack t v1
  have h2 := QType.unpack_pack t v2
  rw [h] at h1
  exact h1.symm.trans h2

private theorem packArrayWith_unpackArrayWith {t : QType}
    (packElem : t.interp → BitVec t.size)
    (unpackElem : BitVec t.size → t.interp)
    (hinv : ∀ bv, packElem (unpackElem bv) = bv) :
    ∀ (n : Nat) (bv : BitVec (t.size * n)),
      QType.packArrayWith packElem n (QType.unpackArrayWith unpackElem n bv) = bv
  | 0, bv => by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [Nat.mul_zero] at hi
      omega
  | n + 1, bv => by
      simp only [QType.unpackArrayWith, QType.packArrayWith]
      rw [packArrayWith_unpackArrayWith packElem unpackElem hinv n, hinv]
      exact bv_append_extract_hi_lo bv

mutual
  theorem QType.packedValid_of_hasNoPadding :
      {t : QType} → t.hasNoPadding = true → (bv : BitVec t.size) → t.PackedValid bv
    | .bits _, _, _ => rfl
    | .pair a b, h, bv => by
        simp only [QType.hasNoPadding, Bool.and_eq_true] at h
        unfold QType.PackedValid
        simp only [QType.unpack, QType.pack]
        rw [QType.packedValid_of_hasNoPadding h.1, QType.packedValid_of_hasNoPadding h.2]
        exact bv_append_extract_hi_lo bv
    | .either a b, h, bv => by
        simp only [QType.hasNoPadding, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨hsz, ha⟩, hb⟩
        unfold QType.PackedValid
        change (a.either b).pack ((a.either b).unpack bv) = (bv : BitVec (1 + max a.size b.size))
        let bv' : BitVec (1 + max a.size b.size) := bv
        have h1 := bv_tag_append_extract bv'
        change (a.either b).pack
          (if bv'.getLsbD (max a.size b.size) then Sum.inr (b.unpack (bv'.extractLsb' 0 b.size))
           else Sum.inl (a.unpack (bv'.extractLsb' 0 a.size))) = bv'
        cases htag : bv'.getLsbD (max a.size b.size)
        · simp only [Bool.false_eq_true, ↓reduceIte, QType.pack]
          rw [QType.packedValid_of_hasNoPadding ha]
          rw [htag] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          have heq : (bv'.extractLsb' 0 a.size).setWidth (max a.size b.size) =
              bv'.extractLsb' 0 (max a.size b.size) := by
            apply BitVec.eq_of_getLsbD_eq
            intro i hiLt
            have hi : i < a.size := by omega
            simp [hiLt, hi]
          rw [heq]
          exact h1
        · simp only [↓reduceIte, QType.pack]
          rw [QType.packedValid_of_hasNoPadding hb]
          rw [htag] at h1
          simp only [↓reduceIte] at h1
          have heq : (bv'.extractLsb' 0 b.size).setWidth (max a.size b.size) =
              bv'.extractLsb' 0 (max a.size b.size) := by
            apply BitVec.eq_of_getLsbD_eq
            intro i hiLt
            have hi : i < b.size := by omega
            simp [hiLt, hi]
          rw [heq]
          exact h1
    | .struct _ fs, h, bv => QType.packedValidStruct_of_hasNoPadding h bv
    | .array t n, h, bv =>
        packArrayWith_unpackArrayWith t.pack t.unpack
          (QType.packedValid_of_hasNoPadding h) n bv

  theorem QType.packedValidStruct_of_hasNoPadding :
      {fs : QStruct} → QType.hasNoPaddingStruct fs = true →
      (bv : BitVec (QType.sizeStruct fs)) →
      QType.packStruct fs (QType.unpackStruct fs bv) = bv
    | [], _, bv => by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [QType.sizeStruct] at hi
        omega
    | (_, t) :: rest, h, bv => by
        simp only [QType.hasNoPaddingStruct, Bool.and_eq_true] at h
        simp only [QType.unpackStruct, QType.packStruct]
        rw [QType.packedValid_of_hasNoPadding h.1,
            QType.packedValidStruct_of_hasNoPadding h.2]
        exact bv_append_extract_hi_lo bv
end

/-! ### `QStruct.fieldNamesDistinct` vs `List.Nodup` -/

theorem QStruct.fieldNamesDistinct_iff_nodup :
    ∀ (fs : QStruct), QStruct.fieldNamesDistinct fs = true ↔ (fs.map Prod.fst).Nodup
  | [] => by simp [QStruct.fieldNamesDistinct]
  | (n, t) :: rest => by
      simp only [QStruct.fieldNamesDistinct, Bool.and_eq_true, Bool.not_eq_true',
        List.map_cons, List.nodup_cons, QStruct.fieldNamesDistinct_iff_nodup rest]
      constructor
      · rintro ⟨hnot, hnodup⟩
        refine ⟨?_, hnodup⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨p, hp, rfl⟩
        have hany : rest.any (fun q => q.1 == p.1) = true :=
          List.any_eq_true.mpr ⟨p, hp, beq_self_eq_true p.1⟩
        rw [hany] at hnot
        exact Bool.noConfusion hnot
      · rintro ⟨hnotmem, hnodup⟩
        refine ⟨?_, hnodup⟩
        cases hany : rest.any (fun q => q.1 == n)
        · rfl
        · rcases List.any_eq_true.mp hany with ⟨p, hp, hpeq⟩
          have heq : p.1 = n := beq_iff_eq.mp hpeq
          exact False.elim (hnotmem (List.mem_map.mpr ⟨p, hp, heq⟩))

/-! ### `QResetTree.toResetBits` Length -/

@[simp]
theorem bitsToResetBits_length {w : Nat} (bv : BitVec w) :
    (bitsToResetBits bv).length = w := by
  simp [bitsToResetBits]

mutual
  theorem QResetTree.toResetBits_length :
      {t : QType} → (r : QResetTree t) → r.toResetBits.length = t.size
    | _, .det val => by simp [QResetTree.toResetBits]
    | _, .undef t => by simp [QResetTree.toResetBits]
    | _, .pair ra rb => by
        simp only [QResetTree.toResetBits, List.length_append, QType.size,
          ra.toResetBits_length, rb.toResetBits_length]
        omega
    | _, .struct _ rfs => QResetFields.toResetBits_length rfs
    | _, .array elems => QResetArray.toResetBits_length elems

  theorem QResetFields.toResetBits_length :
      {fs : QStruct} → (rfs : QResetFields fs) →
      (QResetFields.toResetBits rfs).length = QType.sizeStruct fs
    | [], .nil => rfl
    | (_, _) :: _, .cons hd tl => by
        simp only [QResetFields.toResetBits, List.length_append, QType.sizeStruct,
          hd.toResetBits_length, QResetFields.toResetBits_length tl]
        omega

  theorem QResetArray.toResetBits_length {t : QType} :
      {n : Nat} → (elems : QResetArray t n) →
      (QResetArray.toResetBits elems).length = t.size * n
    | 0, .nil => rfl
    | _ + 1, .cons hd tl => by
        simp only [QResetArray.toResetBits, List.length_append,
          hd.toResetBits_length, QResetArray.toResetBits_length tl, Nat.mul_succ]
        omega
end

/-! ### Rewrite Soundness (`rmap`, `unapp0l`, `unapp0r`, `unresizesame`, `simplifyForEmit`) -/

theorem QExpr.interp_rmap
    (f : ∀ {t : QType}, QExpr QType.interp QType.interpFn t →
          QExpr QType.interp QType.interpFn t)
    (hf : ∀ {t : QType} (e : QExpr QType.interp QType.interpFn t), (f e).interp = e.interp) :
    ∀ {t : QType} (e : QExpr QType.interp QType.interpFn t),
      (QExpr.rmap f e).interp = e.interp
  | _, .const c => hf (.const c)
  | _, .var x => hf (.var x)
  | _, .get p r idx => by
      simp only [QExpr.rmap, hf, QExpr.interp, QExpr.interp_rmap f hf r,
        QExpr.interp_rmap f hf idx]
  | _, .unop op e1 => by
      simp only [QExpr.rmap, hf, QExpr.interp, QExpr.interp_rmap f hf e1]
  | _, .binop op e1 e2 => by
      simp only [QExpr.rmap, hf, QExpr.interp, QExpr.interp_rmap f hf e1,
        QExpr.interp_rmap f hf e2]
  | _, .ite c a b => by
      simp only [QExpr.rmap, hf, QExpr.interp, QExpr.interp_rmap f hf c,
        QExpr.interp_rmap f hf a, QExpr.interp_rmap f hf b]
  | _, .call fnv arg => by
      simp only [QExpr.rmap, hf, QExpr.interp, QExpr.interp_rmap f hf arg]

theorem QEExpr.interp_rmap
    (fe : ∀ {t : QType}, QExpr QType.interp QType.interpFn t →
           QExpr QType.interp QType.interpFn t)
    (fee : ∀ {t : QType}, QEExpr QType.interp QType.interpFn t →
            QEExpr QType.interp QType.interpFn t)
    (hfe : ∀ {t : QType} (e : QExpr QType.interp QType.interpFn t), (fe e).interp = e.interp)
    (hfee : ∀ {t : QType} (e : QEExpr QType.interp QType.interpFn t), (fee e).interp = e.interp) :
    ∀ {t : QType} (e : QEExpr QType.interp QType.interpFn t),
      (QEExpr.rmap fe fee e).interp = e.interp
  | _, .ret e => by
      simp only [QEExpr.rmap, hfee, QEExpr.interp, QExpr.interp_rmap fe hfe e]
  | _, .letE h a body => by
      simp only [QEExpr.rmap, hfee, QEExpr.interp, QExpr.interp_rmap fe hfe a]
      exact QEExpr.interp_rmap fe fee hfe hfee (body a.interp)
  | _, .bind h a body => by
      simp only [QEExpr.rmap, hfee, QEExpr.interp, QEExpr.interp_rmap fe fee hfe hfee a]
      exact QEExpr.interp_rmap fe fee hfe hfee (body a.interp)
  | _, .ite c a b => by
      simp only [QEExpr.rmap, hfee, QEExpr.interp, QExpr.interp_rmap fe hfe c,
        QEExpr.interp_rmap fe fee hfe hfee a, QEExpr.interp_rmap fe fee hfe hfee b]
  | _, .case s onL onR => by
      simp only [QEExpr.rmap, hfee, QEExpr.interp, QExpr.interp_rmap fe hfe s]
      cases s.interp with
      | inl v => exact QEExpr.interp_rmap fe fee hfe hfee (onL v)
      | inr v => exact QEExpr.interp_rmap fe fee hfe hfee (onR v)
  | _, .upd p idx s v => by
      simp only [QEExpr.rmap, hfee, QEExpr.interp, QExpr.interp_rmap fe hfe idx,
        QExpr.interp_rmap fe hfe s, QExpr.interp_rmap fe hfe v]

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
    {a b : QType} :
    ∀ (fs : QFns QType.interp QType.interpFn a b) (x : a.interp),
      (QFns.rmap fe fee ffns fs).interp x = fs.interp x
  | .letFn fnH argH body cont, x => by
      simp only [QFns.rmap, hffns, QFns.interp]
      have hfun : (fun v => (QEExpr.rmap fe fee (body v)).interp) = (fun v => (body v).interp) :=
        funext fun v => QEExpr.interp_rmap fe fee hfe hfee (body v)
      rw [hfun]
      exact QFns.interp_rmap fe fee ffns hfe hfee hffns (cont (fun v => (body v).interp)) x
  | .retFn fnH argH body, x => by
      simp only [QFns.rmap, hffns, QFns.interp]
      exact QEExpr.interp_rmap fe fee hfe hfee (body x)

theorem interp_unapp0l {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QExpr.unapp0l e).interp = e.interp := by
  cases e with
  | binop op e1 e2 =>
      cases op with
      | app =>
          rename_i n m
          cases n with
          | zero =>
              simp only [QExpr.unapp0l, QExpr.interp, QUnop.interp, QBinop.interp]
              apply BitVec.eq_of_getLsbD_eq
              intro i hiLt
              have hi : i < m := by omega
              simp [hi]
          | succ _ => rfl
      | _ => rfl
  | _ => rfl

theorem interp_unapp0r {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QExpr.unapp0r e).interp = e.interp := by
  cases e with
  | binop op e1 e2 =>
      cases op with
      | app =>
          rename_i n m
          cases m with
          | zero =>
              simp only [QExpr.unapp0r, QExpr.interp, QUnop.interp, QBinop.interp]
              apply BitVec.eq_of_getLsbD_eq
              intro i hiLt
              have hi : i < n := by omega
              simp [hi]
          | succ _ => rfl
      | _ => rfl
  | _ => rfl

theorem interp_unresizesame {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QExpr.unresizesame e).interp = e.interp := by
  cases e with
  | unop op e1 =>
      cases op with
      | resize signed =>
          rename_i n m
          simp only [QExpr.unresizesame]
          split
          · rename_i h
            subst h
            cases signed <;> simp [QExpr.interp, QUnop.interp]
          · rfl
      | _ => rfl
  | _ => rfl

theorem QFns.interp_simplifyForEmit {a b : QType}
    (fs : QFns QType.interp QType.interpFn a b) (x : a.interp) :
    (QFns.simplifyForEmit fs).interp x = fs.interp x := by
  apply QFns.interp_rmap
  · intro _ e
    rw [interp_unresizesame, interp_unapp0l, interp_unapp0r]
  · intro _ _; rfl
  · intro _ _ _ _; rfl

/-! ### `QEExpr.pack` Soundness (`interp_eexpr_pack`) -/

private theorem castBits_interp {w1 w2 : Nat} (h : w1 = w2)
    (e : QExpr QType.interp QType.interpFn (.bits w1)) :
    (QExpr.castBits h e).interp = e.interp.cast h := by
  subst h
  rfl

private theorem castStruct_interp {name : String} {fs1 fs2 : QStruct} (h : fs1 = fs2)
    (e : QExpr QType.interp QType.interpFn (.struct name fs1)) :
    (QExpr.castStruct h e).interp = (h ▸ e.interp : QType.interpStruct fs2) := by
  subst h
  rfl

private theorem structDrop_fst :
    ∀ (l : QStruct) {n : String} {t : QType} {r : QStruct}
      (v : QType.interpStruct (l ++ (n, t) :: r)),
      (QType.structDrop l v).1 = QType.structGetAt l v
  | [], _, _, _, (_, _) => rfl
  | (_, _) :: l', _, _, _, (_, rest) => structDrop_fst l' rest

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
          ((List.append_assoc l [(n, t)] r).symm ▸ v)
  | [], _, _, _, (_, _) => rfl
  | (n0, t0) :: l', n, t, r, (v0, rest) => by
      simp only [QType.structDrop, List.cons_append]
      have h := ndrec_cons_snd (n0 := n0) (t0 := t0)
        (List.append_assoc ((n0, t0) :: l') [(n, t)] r).symm
        (List.append_assoc l' [(n, t)] r).symm (v0, rest)
      rw [h]
      exact structDrop_snd l' rest

private theorem getD_sliceFrom {α : Type} (d : α) {n : Nat} (v : QVec α n) :
    ∀ (k off j : Nat), j < k → (v.sliceFrom d off k).getD d j = v.getD d (off + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, off, 0, _ => by simp [QVec.sliceFrom]
  | k + 1, off, j + 1, h => by
      simp only [QVec.sliceFrom, QVec.getD_cons_succ]
      rw [getD_sliceFrom d v k (off + 1) j (Nat.lt_of_succ_lt_succ h)]
      congr 1
      omega

private theorem sliceFrom_zero_eq {α : Type} (d : α) {n : Nat} (v : QVec α n) :
    v.sliceFrom d 0 n = v := by
  apply QVec.ext_getD d
  intro i hi
  rw [getD_sliceFrom d v n 0 i hi, Nat.zero_add]

private theorem lt_two_pow_indexWidth {n off : Nat} (h : off < n) :
    off < 2 ^ QType.indexWidth n := by
  unfold QType.indexWidth
  split
  · omega
  · have hne : n - 1 ≠ 0 := by omega
    have hlog : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) :=
      (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    omega

private theorem cast_comm_app {n m : Nat} (a : BitVec n) (b : BitVec m) :
    ((b ++ a).cast (Nat.add_comm m n)).cast (Nat.add_comm n m) = b ++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

private theorem interp_eexpr_packArrayWith {t : QType}
    (packElem : QExpr QType.interp QType.interpFn t →
      QEExpr QType.interp QType.interpFn (.bits t.size))
    (hpack : ∀ e, (packElem e).interp = t.pack e.interp)
    (n : Nat) (e : QExpr QType.interp QType.interpFn (.array t n)) :
    ∀ (off k : Nat), off + k ≤ n →
      (QEExpr.packArrayWith packElem n e off k).interp =
        QType.packArrayWith t.pack k (e.interp.sliceFrom t.default off k)
  | _, 0, _ => rfl
  | off, k' + 1, hle => by
      have hoff : off < n := by omega
      have hmod : off % 2 ^ QType.indexWidth n = off :=
        Nat.mod_eq_of_lt (lt_two_pow_indexWidth hoff)
      simp only [QEExpr.packArrayWith, QEExpr.interp]
      rw [castBits_interp]
      simp only [QExpr.interp, QBinop.interp, hpack,
        interp_eexpr_packArrayWith packElem hpack n e (off + 1) k' (by omega),
        QPath.get, BitVec.toNat_ofNat, hmod, QVec.sliceFrom, QType.packArrayWith]
      exact cast_comm_app _ _

mutual
  theorem interp_eexpr_pack :
      (t : QType) → (e : QExpr QType.interp QType.interpFn t) →
      (QEExpr.pack t e).interp = t.pack e.interp
    | .bits _, _ => rfl
    | .pair a b, e => by
        simp only [QEExpr.pack, QEExpr.interp, QType.size]
        rw [castBits_interp]
        simp only [QExpr.interp, QBinop.interp, interp_eexpr_pack a, interp_eexpr_pack b,
          QType.pack]
        exact cast_comm_app _ _
    | .either l r, e => by
        simp only [QEExpr.pack, QEExpr.interp, QType.size]
        cases h : e.interp with
        | inl v =>
            dsimp only
            rw [castBits_interp]
            simp only [QExpr.interp, QUnop.interp, QBinop.interp,
              interp_eexpr_pack l, QType.pack]
            exact cast_comm_app _ _
        | inr v =>
            dsimp only
            rw [castBits_interp]
            simp only [QExpr.interp, QUnop.interp, QBinop.interp,
              interp_eexpr_pack r, QType.pack]
            exact cast_comm_app _ _
    | .struct name fs, e => interp_eexpr_packStruct name [] fs e
    | .array t n, e => by
        have h := interp_eexpr_packArrayWith (QEExpr.pack t) (interp_eexpr_pack t) n e 0 n
          (by omega)
        rw [sliceFrom_zero_eq] at h
        exact h

  theorem interp_eexpr_packStruct (name : String) (l : QStruct) :
      (r : QStruct) → (e : QExpr QType.interp QType.interpFn (.struct name (l ++ r))) →
      (QEExpr.packStruct name l r e).interp =
        QType.packStruct r (QType.structDrop l e.interp)
    | [], _ => rfl
    | (n, t) :: fs', e => by
        simp only [QEExpr.packStruct, QEExpr.interp, QType.sizeStruct]
        rw [castBits_interp]
        simp only [QExpr.interp, QBinop.interp, interp_eexpr_pack t,
          interp_eexpr_packStruct name (l ++ [(n, t)]) fs', castStruct_interp,
          QPath.get, QType.packStruct]
        rw [cast_comm_app, structDrop_fst l e.interp, structDrop_snd l e.interp]
        rfl
end

end

end LeanQbe.T.Examples.Quartz
