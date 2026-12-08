module

public import Trusted.MirSemantics
public import LeanQbe.T.Ty
public import LeanQbe.T.Ops
public import LeanQbe.T.Wf
meta import LeanQbe.T.Native.Std3Guard

/-!
# Type Lowering, Value Relations & Typed PHOAS Environments (`AnnealQbe.ValRel`)

Computable type classification (`ATy`), flat scalar lowering (`ATy.flatTys`) using strictly
`.bool` and `.bits n` (`n ≤ 64`, 100% compatible with `FlatInterp`, `FastInterp`, and `PrintC`),
typed PHOAS local environments (`AVal`, `AEnv`), and Profile v1 value/slot refinement relations
(`ValRelV1`, `SlotRelV1`, `EnvRelV1`).
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-- Alias for Anneal MIR runtime values. -/
public abbrev MVal := Trusted.MirSemantics.Val

/-- Alias for LeanQbe typed IR values. -/
public abbrev QVal := LeanQbe.T.Val

/-! ## 1. Computable width & equality helpers -/

/-- Computable byte size for integer widths up to 64 bits (`i128` fails closed in AN-1). -/
@[expose] public def wBytes : IntWidth → Option Nat
  | .i8 => some 1
  | .i16 => some 2
  | .i32 => some 4
  | .i64 | .isize => some 8
  | .i128 => none

/-- Computable bit width for integer widths up to 64 bits. -/
@[expose] public def wBits : IntWidth → Option Nat
  | .i8 => some 8
  | .i16 => some 16
  | .i32 => some 32
  | .i64 | .isize => some 64
  | .i128 => none

public theorem wBytes_eq_byteSize {w : IntWidth} {b : Nat} (h : wBytes w = some b) :
    w.byteSize = b ∧ (b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) := by
  cases w <;> simp [wBytes, IntWidth.byteSize] at h ⊢ <;> omega

public theorem wBits_eq_bitWidth {w : IntWidth} {n : Nat} (h : wBits w = some n) :
    w.bitWidth = n ∧ (n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) := by
  cases w <;> simp [wBits, IntWidth.bitWidth, IntWidth.byteSize] at h ⊢ <;> omega

/-- Computable structural equality on `IntWidth`. -/
@[expose] public def intWidthEq : IntWidth → IntWidth → Bool
  | .i8, .i8 | .i16, .i16 | .i32, .i32 | .i64, .i64 | .i128, .i128 | .isize, .isize => true
  | _, _ => false

public theorem intWidthEq_eq_beq (a b : IntWidth) : intWidthEq a b = IntWidth.beq a b := by
  cases a <;> cases b <;> rfl

public theorem intWidthEq_iff {a b : IntWidth} : intWidthEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intWidthEq]

/-- Computable structural equality on `Mutability`. -/
@[expose] public def mutEq : Mutability → Mutability → Bool
  | .shared, .shared | .mut, .mut => true
  | _, _ => false

public theorem mutEq_eq_beq (a b : Mutability) : mutEq a b = Mutability.beq a b := by
  cases a <;> cases b <;> rfl

public theorem mutEq_iff {a b : Mutability} : mutEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [mutEq]

/-- Computable equality on `List Nat`. -/
@[expose] public def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && natListEq xs ys
  | _, _ => false

public theorem natListEq_iff : ∀ {a b : List Nat}, natListEq a b = true ↔ a = b
  | [], [] => by simp [natListEq]
  | _ :: _, [] | [], _ :: _ => by simp [natListEq]
  | x :: xs, y :: ys => by simp [natListEq, natListEq_iff]

/-- Computable equality on `EnumTagRepr`. -/
@[expose] public def enumTagReprEq : EnumTagRepr → EnumTagRepr → Bool
  | .zeroSized, .zeroSized => true
  | .scalar w1 s1, .scalar w2 s2 => intWidthEq w1 w2 && (s1 == s2)
  | _, _ => false

public theorem enumTagReprEq_iff {a b : EnumTagRepr} : enumTagReprEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [enumTagReprEq, intWidthEq_iff]

/-- Computable equality on `EnumTy`. -/
@[expose] public def enumTyEq (a b : EnumTy) : Bool :=
  (a.id == b.id) && intWidthEq a.discrWidth b.discrWidth &&
    (a.discrSigned == b.discrSigned) && enumTagReprEq a.tagRepr b.tagRepr &&
    natListEq a.discriminants b.discriminants

public theorem enumTyEq_iff {a b : EnumTy} : enumTyEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [enumTyEq, Bool.and_eq_true, beq_iff_eq, intWidthEq_iff, enumTagReprEq_iff,
    natListEq_iff, EnumTy.mk.injEq, and_assoc]

/-- Computable check that `x` does not occur in `ys`. -/
@[expose] public def natNotIn (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => (x != y) && natNotIn x ys

/-- Computable check that elements of a `List Nat` are pairwise distinct. -/
@[expose] public def natListNodup : List Nat → Bool
  | [] => true
  | x :: xs => natNotIn x xs && natListNodup xs

/-- Computable check for `isUnicodeScalar`. -/
@[expose] public def isUnicodeScalarC (n : Nat) : Bool :=
  decide (n ≤ 0x10ffff) && !(decide (0xd800 ≤ n) && decide (n ≤ 0xdfff))

public theorem isUnicodeScalarC_eq (n : Nat) : isUnicodeScalarC n = isUnicodeScalar n := by
  unfold isUnicodeScalarC isUnicodeScalar
  have hble : ∀ a b : Nat, decide (a ≤ b) = Nat.ble a b := fun a b => by
    by_cases h : a ≤ b
    · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
      simp [h, hb]
    · have hb : Nat.ble a b = false := by
        cases h0 : Nat.ble a b
        · rfl
        · exact absurd (Nat.ble_eq.mp h0) h
      simp [h, hb]
  rw [hble, hble, hble]

/-- Computable ordering tag bit pattern matching `orderingTagBits`. -/
@[expose] public def orderingTagBitsC : OrderingVal → Nat
  | .less => 255
  | .equal => 0
  | .greater => 1

public theorem orderingTagBitsC_eq (o : OrderingVal) : orderingTagBitsC o = orderingTagBits o := by
  cases o <;> rfl

/-! ## 2. Admitted Anneal Type Descriptor (`ATy`) -/

/-- Computable admitted type descriptor covering Profile v1 scalars/enums/overflow pairs and
Profile v2 integer slices (`&[T]` / `&mut [T]`). Every lowered `LeanQbe.T.Ty` is `.bool` or
`.bits n` with `n ∈ {8, 16, 32, 64}`. -/
public inductive ATy where
  | unit
  | bool
  | int (w : IntWidth) (signed : Bool) (n : Nat)
  | char
  | ordering
  | enumZst (ety : EnumTy) (discrN : Nat) (d0 : Nat)
  | enumScalar (ety : EnumTy) (discrN : Nat)
  | ovPair (w : IntWidth) (signed : Bool) (n : Nat)
  | sliceRef (m : Mutability) (elemW : IntWidth) (elemSigned : Bool) (elemBytes : Nat)

namespace ATy

/-- Computable structural equality on `ATy`. -/
@[expose] public def beq : ATy → ATy → Bool
  | .unit, .unit => true
  | .bool, .bool => true
  | .int w1 s1 n1, .int w2 s2 n2 => intWidthEq w1 w2 && (s1 == s2) && (n1 == n2)
  | .char, .char => true
  | .ordering, .ordering => true
  | .enumZst e1 dn1 d1, .enumZst e2 dn2 d2 => enumTyEq e1 e2 && (dn1 == dn2) && (d1 == d2)
  | .enumScalar e1 dn1, .enumScalar e2 dn2 => enumTyEq e1 e2 && (dn1 == dn2)
  | .ovPair w1 s1 n1, .ovPair w2 s2 n2 => intWidthEq w1 w2 && (s1 == s2) && (n1 == n2)
  | .sliceRef m1 w1 s1 eb1, .sliceRef m2 w2 s2 eb2 =>
      mutEq m1 m2 && intWidthEq w1 w2 && (s1 == s2) && (eb1 == eb2)
  | _, _ => false

public theorem beq_iff {a b : ATy} : a.beq b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp only [ATy.beq, Bool.and_eq_true, beq_iff_eq, intWidthEq_iff, mutEq_iff,
      enumTyEq_iff, and_assoc, reduceCtorEq, ATy.int.injEq, ATy.enumZst.injEq,
      ATy.enumScalar.injEq, ATy.ovPair.injEq, ATy.sliceRef.injEq, Bool.false_eq_true]

/-- Reconstruct the upstream `MirTy` corresponding to `a`. -/
@[expose] public def toMirTy : ATy → MirTy
  | .unit => .unit
  | .bool => .bool
  | .int w s _ => .int w s
  | .char => .char
  | .ordering => .ordering
  | .enumZst ety _ _ => .enum ety
  | .enumScalar ety _ => .enum ety
  | .ovPair w s _ => .tuple [.int w s, .bool]
  | .sliceRef m w s _ => .ref m (.slice (.int w s))

/-- Flat scalar `LeanQbe.T.Ty` list for an `ATy`. -/
@[expose, reducible] public def flatTys : ATy → List Ty
  | .unit => []
  | .bool => [.bool]
  | .int _ _ n => [.bits n]
  | .char => [i32]
  | .ordering => [i8]
  | .enumZst _ _ _ => []
  | .enumScalar _ dn => [.bits dn]
  | .ovPair _ _ n => [.bits n, .bool]
  | .sliceRef _ _ _ _ => [i64, i64]

/-- Whether `a` belongs to the Profile v1 fragment (no slice references). -/
@[expose] public def isV1 : ATy → Bool
  | .sliceRef _ _ _ _ => false
  | _ => true

/-- Computable enum admission check (for widths `<= 64`). -/
@[expose] public def checkEnumC (ety : EnumTy) : Option (Nat × Bool) :=
  match wBits ety.discrWidth with
  | none => none
  | some dn =>
    let okLen := !ety.discriminants.isEmpty && decide (ety.discriminants.length < 2 ^ 32)
    let okFit := ety.discriminants.all (fun d => decide (d < 2 ^ dn))
    let okNodup := natListNodup ety.discriminants
    if !(okLen && okFit && okNodup) then none
    else
      match ety.tagRepr with
      | .zeroSized => if ety.discriminants.length == 1 then some (dn, true) else none
      | .scalar tagW _ =>
        match wBits tagW with
        | none => none
        | some _ => some (dn, false)

/-- Computable classifier from upstream `MirTy` to `ATy`. -/
@[expose] public def ofMirTy : MirTy → Option ATy
  | .unit => some .unit
  | .bool => some .bool
  | .int w s => (wBits w).map (ATy.int w s)
  | .char => some .char
  | .ordering => some .ordering
  | .enum ety =>
    match checkEnumC ety with
    | some (dn, true) =>
      match ety.discriminants with
      | [d0] => some (.enumZst ety dn d0)
      | _ => none
    | some (dn, false) => some (.enumScalar ety dn)
    | none => none
  | .tuple [.int w s, .bool] => (wBits w).map (ATy.ovPair w s)
  | .ref m (.slice (.int w s)) => (wBytes w).map (ATy.sliceRef m w s)
  | _ => none

/-- Semantic well-formedness invariant carried by every `ATy` accepted by `ofMirTy`. -/
@[expose] public def wf : ATy → Prop
  | .unit => True
  | .bool => True
  | .int w _ n => w.bitWidth = n ∧ (n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
  | .char => True
  | .ordering => True
  | .enumZst ety dn d0 =>
      ety.discrWidth.bitWidth = dn ∧ (dn = 8 ∨ dn = 16 ∨ dn = 32 ∨ dn = 64) ∧
      ety.tagRepr = .zeroSized ∧ ety.discriminants = [d0] ∧ d0 < 2 ^ dn
  | .enumScalar ety dn =>
      ety.discrWidth.bitWidth = dn ∧ (dn = 8 ∨ dn = 16 ∨ dn = 32 ∨ dn = 64) ∧
      (∃ tagW tagS, ety.tagRepr = .scalar tagW tagS) ∧
      ety.discriminants.all (fun d => decide (d < 2 ^ dn)) = true
  | .ovPair w _ n => w.bitWidth = n ∧ (n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
  | .sliceRef _ w _ eb => w.byteSize = eb ∧ (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)

private theorem checkEnumC_sound {ety : EnumTy} {dn : Nat} {isZst : Bool}
    (h : checkEnumC ety = some (dn, isZst)) :
    ety.discrWidth.bitWidth = dn ∧ (dn = 8 ∨ dn = 16 ∨ dn = 32 ∨ dn = 64) ∧
    ety.discriminants.all (fun d => decide (d < 2 ^ dn)) = true ∧
    (if isZst then ety.tagRepr = .zeroSized ∧ ety.discriminants.length = 1
     else ∃ tagW tagS, ety.tagRepr = .scalar tagW tagS) := by
  unfold checkEnumC at h
  cases hw : wBits ety.discrWidth with
  | none => rw [hw] at h; cases h
  | some n =>
    rw [hw] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hok
      have hok' : (((!ety.discriminants.isEmpty && decide (ety.discriminants.length < 2 ^ 32)) &&
          ety.discriminants.all (fun d => decide (d < 2 ^ n))) &&
          natListNodup ety.discriminants) = true := by
        cases h0 : (((!ety.discriminants.isEmpty && decide (ety.discriminants.length < 2 ^ 32)) &&
            ety.discriminants.all (fun d => decide (d < 2 ^ n))) &&
            natListNodup ety.discriminants)
        · exfalso; exact hok (by simp [h0])
        · rfl
      simp only [Bool.and_eq_true] at hok'
      cases htr : ety.tagRepr with
      | zeroSized =>
        rw [htr] at h
        dsimp only at h
        split at h
        · rename_i hlen
          cases h
          have hwb := wBits_eq_bitWidth hw
          exact ⟨hwb.1, hwb.2, hok'.1.2, rfl, beq_iff_eq.mp hlen⟩
        · cases h
      | scalar tagW tagS =>
        rw [htr] at h
        dsimp only at h
        cases htw : wBits tagW with
        | none => rw [htw] at h; cases h
        | some _ =>
          rw [htw] at h
          cases h
          have hwb := wBits_eq_bitWidth hw
          exact ⟨hwb.1, hwb.2, hok'.1.2, tagW, tagS, rfl⟩

public theorem ofMirTy_sound {ty : MirTy} {a : ATy} (h : ofMirTy ty = some a) :
    a.toMirTy = ty ∧ a.wf := by
  cases ty with
  | unit => simp [ofMirTy] at h; subst h; exact ⟨rfl, trivial⟩
  | bool => simp [ofMirTy] at h; subst h; exact ⟨rfl, trivial⟩
  | int w s =>
    simp only [ofMirTy, Option.map_eq_some_iff] at h
    rcases h with ⟨n, hn, rfl⟩
    exact ⟨rfl, wBits_eq_bitWidth hn⟩
  | char => simp [ofMirTy] at h; subst h; exact ⟨rfl, trivial⟩
  | ordering => simp [ofMirTy] at h; subst h; exact ⟨rfl, trivial⟩
  | enum ety =>
    dsimp only [ofMirTy] at h
    cases hc : checkEnumC ety with
    | none => rw [hc] at h; cases h
    | some p =>
      rcases p with ⟨dn, isZst⟩
      rw [hc] at h
      have hcs := checkEnumC_sound hc
      cases isZst with
      | true =>
        dsimp only at h hcs
        cases hds : ety.discriminants with
        | nil => rw [hds] at h; cases h
        | cons d0 rest =>
          cases rest with
          | nil =>
            rw [hds] at h
            cases h
            have hfit := hcs.2.2.1
            simp only [hds, List.all_cons, List.all_nil, Bool.and_true,
              decide_eq_true_eq] at hfit
            exact ⟨rfl, hcs.1, hcs.2.1, hcs.2.2.2.1, hds, hfit⟩
          | cons _ _ => rw [hds] at h; cases h
      | false =>
        dsimp only at h hcs
        cases h
        exact ⟨rfl, hcs.1, hcs.2.1, hcs.2.2.2, hcs.2.2.1⟩
  | tuple fs =>
    cases fs with
    | nil => cases h
    | cons t1 rest =>
      cases t1 <;> try cases h
      case int w s =>
        cases rest with
        | nil => cases h
        | cons t2 rest2 =>
          cases t2 <;> try cases h
          case bool =>
            cases rest2 with
            | nil =>
              simp only [ofMirTy, Option.map_eq_some_iff] at h
              rcases h with ⟨n, hn, rfl⟩
              exact ⟨rfl, wBits_eq_bitWidth hn⟩
            | cons _ _ => cases h
  | ref m pt =>
    cases pt <;> try cases h
    case slice elem =>
      cases elem <;> try cases h
      case int w s =>
        simp only [ofMirTy, Option.map_eq_some_iff] at h
        rcases h with ⟨eb, heb, rfl⟩
        exact ⟨rfl, wBytes_eq_byteSize heb⟩
  | _ => cases h

end ATy

/-- Flat `LeanQbe.T.Ty` signature for a list of `ATy`s. -/
@[expose, reducible] public def flatTysList : List ATy → List Ty
  | [] => []
  | a :: as => a.flatTys ++ flatTysList as

/-! ## 3. Tuple append/split utilities -/

/-- Concatenate two right-nested tuples. -/
@[expose] public def tupAppend {α : Type} {f : α → Type} :
    {xs ys : List α} → Tup f xs → Tup f ys → Tup f (xs ++ ys)
  | [], _, (), bs => bs
  | _ :: _, _, (a, as), bs => (a, tupAppend as bs)

/-- Split a right-nested tuple along `xs ++ ys`. -/
@[expose] public def tupSplit {α : Type} {f : α → Type} :
    (xs : List α) → {ys : List α} → Tup f (xs ++ ys) → Tup f xs × Tup f ys
  | [], _, bs => ((), bs)
  | _ :: xs, _, (a, rest) =>
    let (as, bs) := tupSplit xs rest
    ((a, as), bs)

public theorem tupSplit_tupAppend {α : Type} {f : α → Type} :
    ∀ {xs ys : List α} (a : Tup f xs) (b : Tup f ys),
      tupSplit xs (tupAppend a b) = (a, b)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, xs), b => by
    simp only [tupAppend, tupSplit, tupSplit_tupAppend xs b]

public theorem tupAppend_vals :
    ∀ {xs ys : List Ty} (a : Tup (Arg QVal) xs) (b : Tup (Arg QVal) ys),
      vals (tupAppend a b) = tupAppend (vals a) (vals b)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, as), b => by
    simp only [tupAppend, vals, tupAppend_vals as b]

public theorem tupAppend_trel {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop} :
    ∀ {xs ys : List α} {a₁ : Tup f xs} {a₂ : Tup g xs} {b₁ : Tup f ys} {b₂ : Tup g ys},
      TRel R a₁ a₂ → TRel R b₁ b₂ → TRel R (tupAppend a₁ b₁) (tupAppend a₂ b₂)
  | [], _, (), (), _, _, .nil, hb => hb
  | _ :: _, _, (_, _), (_, _), _, _, .cons ha has, hb =>
      .cons ha (tupAppend_trel has hb)

public theorem tupSplit_zip {α : Type} {f g : α → Type} :
    ∀ (xs : List α) {ys : List α} (t₁ : Tup f (xs ++ ys)) (t₂ : Tup g (xs ++ ys)),
      Tup.zip (tupSplit xs t₁).1 (tupSplit xs t₂).1 ++
        Tup.zip (tupSplit xs t₁).2 (tupSplit xs t₂).2 = Tup.zip t₁ t₂
  | [], _, _, _ => rfl
  | _ :: xs, _, (_, r₁), (_, r₂) => by
    simp only [tupSplit, Tup.zip, List.cons_append]
    exact congrArg _ (tupSplit_zip xs r₁ r₂)

/-! ## 4. Typed PHOAS local values (`AVal`) and environments (`AEnv`) -/

/-- PHOAS representation of a single MIR value of admitted type `a`. -/
public inductive AVal (V : Ty → Type) : ATy → Type
  | unit : AVal V .unit
  | bool (v : Arg V .bool) : AVal V .bool
  | int {w s n} (v : Arg V (.bits n)) : AVal V (.int w s n)
  | char (v : Arg V i32) : AVal V .char
  | ordering (v : Arg V i8) : AVal V .ordering
  | enumZst {ety dn d0} : AVal V (.enumZst ety dn d0)
  | enumScalar {ety dn} (v : Arg V (.bits dn)) : AVal V (.enumScalar ety dn)
  | ovPair {w s n} (v : Arg V (.bits n)) (ov : Arg V .bool) : AVal V (.ovPair w s n)
  | sliceRef {m w s eb} (ptr : Arg V i64) (len : Arg V i64) : AVal V (.sliceRef m w s eb)

namespace AVal

/-- Arbitrary default immediate value for uninitialized/dead local slots. -/
@[expose] public def default {V : Ty → Type} : (a : ATy) → AVal V a
  | .unit => .unit
  | .bool => .bool (.imm false)
  | .int _ _ n => .int (.imm (0#n))
  | .char => .char (.imm 0#32)
  | .ordering => .ordering (.imm 0#8)
  | .enumZst _ _ _ => .enumZst
  | .enumScalar _ dn => .enumScalar (.imm (0#dn))
  | .ovPair _ _ n => .ovPair (.imm (0#n)) (.imm false)
  | .sliceRef _ _ _ _ => .sliceRef (.imm 0#64) (.imm 0#64)

/-- Pack an `AVal V a` into a flat `Tup (Arg V) a.flatTys`. -/
@[expose] public def toTup {V : Ty → Type} : {a : ATy} → AVal V a → Tup (Arg V) a.flatTys
  | .unit, .unit => ()
  | .bool, .bool v => (v, ())
  | .int _ _ _, .int v => (v, ())
  | .char, .char v => (v, ())
  | .ordering, .ordering v => (v, ())
  | .enumZst _ _ _, .enumZst => ()
  | .enumScalar _ _, .enumScalar v => (v, ())
  | .ovPair _ _ _, .ovPair v ov => (v, ov, ())
  | .sliceRef _ _ _ _, .sliceRef ptr len => (ptr, len, ())

/-- Unpack a flat `Tup V a.flatTys` (bound at block/function entry) into an `AVal V a`. -/
@[expose] public def ofTup {V : Ty → Type} : (a : ATy) → Tup V a.flatTys → AVal V a
  | .unit, () => .unit
  | .bool, (v, ()) => .bool (.var v)
  | .int _ _ _, (v, ()) => .int (.var v)
  | .char, (v, ()) => .char (.var v)
  | .ordering, (v, ()) => .ordering (.var v)
  | .enumZst _ _ _, () => .enumZst
  | .enumScalar _ _, (v, ()) => .enumScalar (.var v)
  | .ovPair _ _ _, (v, ov, ()) => .ovPair (.var v) (.var ov)
  | .sliceRef _ _ _ _, (ptr, len, ()) => .sliceRef (.var ptr) (.var len)

/-- Evaluate an `AVal QVal a` to a concrete `Tup QVal a.flatTys`. -/
@[expose] public def eval {a : ATy} (av : AVal QVal a) : Tup QVal a.flatTys :=
  vals av.toTup

/-- PHOAS well-formedness relation on two `AVal`s under variable context `G`. -/
public inductive rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    {a : ATy} → AVal V₁ a → AVal V₂ a → Prop
  | unit : rel G .unit .unit
  | bool {v₁ v₂} : ArgRel G .bool v₁ v₂ → rel G (.bool v₁) (.bool v₂)
  | int {w s n} {v₁ v₂ : Arg _ (.bits n)} :
      ArgRel G (.bits n) v₁ v₂ → rel G (.int (w := w) (s := s) v₁) (.int v₂)
  | char {v₁ v₂} : ArgRel G i32 v₁ v₂ → rel G (.char v₁) (.char v₂)
  | ordering {v₁ v₂} : ArgRel G i8 v₁ v₂ → rel G (.ordering v₁) (.ordering v₂)
  | enumZst {ety dn d0} : rel G (.enumZst (ety := ety) (dn := dn) (d0 := d0)) .enumZst
  | enumScalar {ety dn} {v₁ v₂ : Arg _ (.bits dn)} :
      ArgRel G (.bits dn) v₁ v₂ → rel G (.enumScalar (ety := ety) v₁) (.enumScalar v₂)
  | ovPair {w s n} {v₁ v₂ : Arg _ (.bits n)} {o₁ o₂} :
      ArgRel G (.bits n) v₁ v₂ → ArgRel G .bool o₁ o₂ →
      rel G (.ovPair (w := w) (s := s) v₁ o₁) (.ovPair v₂ o₂)
  | sliceRef {m w s eb} {p₁ p₂ l₁ l₂} :
      ArgRel G i64 p₁ p₂ → ArgRel G i64 l₁ l₂ →
      rel G (.sliceRef (m := m) (w := w) (s := s) (eb := eb) p₁ l₁) (.sliceRef p₂ l₂)

private theorem argRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁ a₂ := by
  cases h with
  | var hm => exact .var (hsub _ hm)
  | imm c => exact .imm c

public theorem rel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {a : ATy} {av₁ : AVal V₁ a} {av₂ : AVal V₂ a}
    (h : rel G av₁ av₂) : rel G' av₁ av₂ := by
  cases h with
  | unit => exact .unit
  | bool h1 => exact .bool (argRel_mono hsub h1)
  | int h1 => exact .int (argRel_mono hsub h1)
  | char h1 => exact .char (argRel_mono hsub h1)
  | ordering h1 => exact .ordering (argRel_mono hsub h1)
  | enumZst => exact .enumZst
  | enumScalar h1 => exact .enumScalar (argRel_mono hsub h1)
  | ovPair h1 h2 => exact .ovPair (argRel_mono hsub h1) (argRel_mono hsub h2)
  | sliceRef h1 h2 => exact .sliceRef (argRel_mono hsub h1) (argRel_mono hsub h2)

public theorem rel_default {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    ∀ (a : ATy), rel G (default (V := V₁) a) (default (V := V₂) a)
  | .unit => .unit
  | .bool => .bool (.imm _)
  | .int _ _ _ => .int (.imm _)
  | .char => .char (.imm _)
  | .ordering => .ordering (.imm _)
  | .enumZst _ _ _ => .enumZst
  | .enumScalar _ _ => .enumScalar (.imm _)
  | .ovPair _ _ _ => .ovPair (.imm _) (.imm _)
  | .sliceRef _ _ _ _ => .sliceRef (.imm _) (.imm _)

public theorem rel_toTup {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {a : ATy} {av₁ : AVal V₁ a} {av₂ : AVal V₂ a}
    (h : rel G av₁ av₂) : TRel (ArgRel G) av₁.toTup av₂.toTup := by
  cases h with
  | unit => exact .nil
  | bool h1 => exact .cons h1 .nil
  | int h1 => exact .cons h1 .nil
  | char h1 => exact .cons h1 .nil
  | ordering h1 => exact .cons h1 .nil
  | enumZst => exact .nil
  | enumScalar h1 => exact .cons h1 .nil
  | ovPair h1 h2 => exact .cons h1 (.cons h2 .nil)
  | sliceRef h1 h2 => exact .cons h1 (.cons h2 .nil)

public theorem rel_ofTup {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (a : ATy) (t₁ : Tup V₁ a.flatTys) (t₂ : Tup V₂ a.flatTys),
      (∀ x, x ∈ Tup.zip t₁ t₂ → x ∈ G) →
      rel G (ofTup a t₁) (ofTup a t₂)
  | .unit, (), (), _ => .unit
  | .bool, (v₁, ()), (v₂, ()), h =>
      .bool (ArgRel.var (h ⟨.bool, v₁, v₂⟩ (List.mem_cons_self ..)))
  | .int _ _ n, (v₁, ()), (v₂, ()), h =>
      .int (ArgRel.var (h ⟨.bits n, v₁, v₂⟩ (List.mem_cons_self ..)))
  | .char, (v₁, ()), (v₂, ()), h =>
      .char (ArgRel.var (h ⟨i32, v₁, v₂⟩ (List.mem_cons_self ..)))
  | .ordering, (v₁, ()), (v₂, ()), h =>
      .ordering (ArgRel.var (h ⟨i8, v₁, v₂⟩ (List.mem_cons_self ..)))
  | .enumZst _ _ _, (), (), _ => .enumZst
  | .enumScalar _ dn, (v₁, ()), (v₂, ()), h =>
      .enumScalar (ArgRel.var (h ⟨.bits dn, v₁, v₂⟩ (List.mem_cons_self ..)))
  | .ovPair _ _ n, (v₁, o₁, ()), (v₂, o₂, ()), h =>
      .ovPair (ArgRel.var (h ⟨.bits n, v₁, v₂⟩ (List.mem_cons_self ..)))
        (ArgRel.var (h ⟨.bool, o₁, o₂⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  | .sliceRef _ _ _ _, (p₁, l₁, ()), (p₂, l₂, ()), h =>
      .sliceRef (ArgRel.var (h ⟨i64, p₁, p₂⟩ (List.mem_cons_self ..)))
        (ArgRel.var (h ⟨i64, l₁, l₂⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

public theorem eval_ofTup : ∀ (a : ATy) (t : Tup QVal a.flatTys),
    (ofTup a t).eval = t
  | .unit, () => rfl
  | .bool, (_, ()) => rfl
  | .int _ _ _, (_, ()) => rfl
  | .char, (_, ()) => rfl
  | .ordering, (_, ()) => rfl
  | .enumZst _ _ _, () => rfl
  | .enumScalar _ _, (_, ()) => rfl
  | .ovPair _ _ _, (_, _, ()) => rfl
  | .sliceRef _ _ _ _, (_, _, ()) => rfl

end AVal

/-- Typed PHOAS local environment holding one `AVal V a` per local in `locals`. -/
public abbrev AEnv (V : Ty → Type) (locals : List ATy) : Type :=
  Tup (AVal V) locals

namespace AEnv

/-- Look up local `idx` in `env` returning its existential `(a, AVal V a)`. -/
@[expose] public def get? {V : Ty → Type} :
    {locals : List ATy} → AEnv V locals → Nat → Option ((a : ATy) × AVal V a)
  | [], (), _ => none
  | a :: _, (v, _), 0 => some ⟨a, v⟩
  | _ :: _, (_, rest), n + 1 => get? rest n

/-- Update local `idx` in `env` when its `ATy` matches `a`. -/
@[expose] public def set? {V : Ty → Type} :
    {locals : List ATy} → AEnv V locals → Nat → (a : ATy) → AVal V a → Option (AEnv V locals)
  | [], (), _, _, _ => none
  | a' :: _, (_, rest), 0, a, v =>
    if h : a'.beq a = true then
      some ((ATy.beq_iff.mp h).symm ▸ v, rest)
    else none
  | _ :: _, (x, rest), n + 1, a, v =>
    (set? rest n a v).map (fun rest' => (x, rest'))

/-- Pack `AEnv V locals` into a flat `Tup (Arg V) (flatTysList locals)`. -/
@[expose] public def pack {V : Ty → Type} :
    {locals : List ATy} → AEnv V locals → Tup (Arg V) (flatTysList locals)
  | [], () => ()
  | _ :: _, (v, rest) => tupAppend v.toTup (pack rest)

/-- Unpack a flat `Tup V (flatTysList locals)` into an `AEnv V locals`. -/
@[expose] public def unpack {V : Ty → Type} :
    (locals : List ATy) → Tup V (flatTysList locals) → AEnv V locals
  | [], () => ()
  | a :: as, t =>
    let (hd, tl) := tupSplit a.flatTys t
    (AVal.ofTup a hd, unpack as tl)

/-- Default all-immediate environment for `locals`. -/
@[expose] public def defaultEnv {V : Ty → Type} : (locals : List ATy) → AEnv V locals
  | [] => ()
  | a :: as => (AVal.default a, defaultEnv as)

/-- Pointwise PHOAS well-formedness on two `AEnv`s. -/
public abbrev rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) {locals : List ATy}
    (e₁ : AEnv V₁ locals) (e₂ : AEnv V₂ locals) : Prop :=
  TRel (fun _ => AVal.rel G) e₁ e₂

public theorem rel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') :
    ∀ {locals : List ATy} {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals},
      rel G e₁ e₂ → rel G' e₁ e₂
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => .cons (AVal.rel_mono hsub h) (rel_mono hsub hs)

public theorem rel_defaultEnv {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    ∀ (locals : List ATy), rel G (defaultEnv (V := V₁) locals) (defaultEnv (V := V₂) locals)
  | [] => .nil
  | a :: as => .cons (AVal.rel_default G a) (rel_defaultEnv G as)

public theorem rel_pack {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {locals : List ATy} {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals},
      rel G e₁ e₂ → TRel (ArgRel G) (pack e₁) (pack e₂)
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => tupAppend_trel (AVal.rel_toTup h) (rel_pack hs)

public theorem rel_unpack {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (locals : List ATy) (t₁ : Tup V₁ (flatTysList locals)) (t₂ : Tup V₂ (flatTysList locals)),
      (∀ x, x ∈ Tup.zip t₁ t₂ → x ∈ G) →
      rel G (unpack locals t₁) (unpack locals t₂)
  | [], (), (), _ => .nil
  | a :: as, t₁, t₂, h => by
    dsimp only [unpack]
    have hzip := tupSplit_zip a.flatTys t₁ t₂
    refine .cons (AVal.rel_ofTup a _ _ (fun x hx => h x (hzip ▸ List.mem_append_left _ hx))) ?_
    exact rel_unpack as _ _ (fun x hx => h x (hzip ▸ List.mem_append_right _ hx))

public theorem rel_get? {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (locals : List ATy) {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals} (idx : Nat),
      rel G e₁ e₂ →
      match get? e₁ idx, get? e₂ idx with
      | some ⟨a₁, v₁⟩, some ⟨a₂, v₂⟩ => ∃ h : a₁ = a₂, AVal.rel G (h ▸ v₁) v₂
      | none, none => True
      | _, _ => False
  | [], (), (), _, .nil => trivial
  | _ :: _, (_, _), (_, _), 0, .cons h _ => ⟨rfl, h⟩
  | _ :: as, (_, _), (_, _), n + 1, .cons _ hs => rel_get? as n hs

public theorem rel_set? {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (locals : List ATy) {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals}
      (idx : Nat) {a : ATy} {v₁ : AVal V₁ a} {v₂ : AVal V₂ a},
      rel G e₁ e₂ → AVal.rel G v₁ v₂ →
      match set? e₁ idx a v₁, set? e₂ idx a v₂ with
      | some e₁', some e₂' => rel G e₁' e₂'
      | none, none => True
      | _, _ => False
  | [], (), (), _, _, _, _, .nil, _ => trivial
  | a' :: _, (_, _), (_, _), 0, a, v₁, v₂, .cons _ hs, hv => by
    dsimp only [set?]
    by_cases h : a'.beq a = true
    · simp only [h]
      have heq : a' = a := ATy.beq_iff.mp h
      subst heq
      exact .cons hv hs
    · simp only [h]
      trivial
  | _ :: as, (_, r₁), (_, r₂), n + 1, a, v₁, v₂, .cons hx hs, hv => by
    dsimp only [set?]
    have ih := rel_set? as n hs hv
    cases h1 : set? r₁ n a v₁ <;> cases h2 : set? r₂ n a v₂ <;> simp [h1, h2] at ih ⊢
    exact .cons hx ih

end AEnv

/-! ## 5. Profile v1 Value & Slot Refinement Relations -/

/-- Value relation between Anneal Profile v1 `MVal` and flat `QVal` tuple. -/
@[expose] public def ValRelV1 :
    (a : ATy) → MVal → Tup QVal a.flatTys → Prop
  | .unit, v, () => v = .unit
  | .bool, v, (b, ()) => v = .bool b
  | .int w s n, v, (x, ()) =>
      ∃ sv : ScalarVal, v = .scalar sv ∧ sv.width = w ∧ sv.signed = s ∧ sv.wf = true ∧
        x = BitVec.ofNat n sv.bits.toNat
  | .char, v, (x, ()) =>
      ∃ c : Char, v = .char c ∧ x = BitVec.ofNat 32 c.toNat
  | .ordering, v, (x, ()) =>
      ∃ o : OrderingVal, v = .ordering o ∧ x = BitVec.ofNat 8 (orderingTagBits o)
  | .enumZst ety _ _, v, () => v = .enumVal ety 0
  | .enumScalar ety dn, v, (x, ()) =>
      ∃ (idx d : Nat), v = .enumVal ety idx ∧
        Trusted.MirSemantics.getElem? ety.discriminants idx = some d ∧
        x = BitVec.ofNat dn d
  | .ovPair w s n, v, (x, ov, ()) =>
      ∃ sv : ScalarVal, v = .tuple [.scalar sv, .bool ov] ∧
        sv.width = w ∧ sv.signed = s ∧ sv.wf = true ∧
        x = BitVec.ofNat n sv.bits.toNat
  | .sliceRef _ _ _ _, _, _ => False

/-- Value relation directly on an `AVal QVal a`. -/
public abbrev AValRelV1 (a : ATy) (v : MVal) (av : AVal QVal a) : Prop :=
  ValRelV1 a v av.eval

/-- Slot relation: dead or uninitialized immediate slots accept arbitrary SSA bits; initialized
immediate slots must satisfy `AValRelV1`; indirect slots are excluded in Profile v1. -/
@[expose] public def SlotRelV1 (a : ATy) (slot : LocalSlot) (av : AVal QVal a) : Prop :=
  match slot with
  | .dead => True
  | .immediate none => True
  | .immediate (some v) => AValRelV1 a v av
  | .indirect _ | .partialTuple _ | .movedEnumDiscr _ => False

/-- Environment relation matching Anneal `List LocalSlot` against `AEnv QVal locals`. -/
@[expose] public def EnvRelV1 :
    (locals : List ATy) → List LocalSlot → AEnv QVal locals → Prop
  | [], [], () => True
  | a :: as, sl :: sls, (av, rest) => SlotRelV1 a sl av ∧ EnvRelV1 as sls rest
  | _, _, _ => False

/-- Argument-list value relation matching `List MVal` against flat `Tup QVal`. -/
@[expose] public def ValsRelV1 :
    (as : List ATy) → List MVal → Tup QVal (flatTysList as) → Prop
  | [], [], () => True
  | a :: as, v :: vs, xs =>
      let (hd, tl) := tupSplit a.flatTys xs
      ValRelV1 a v hd ∧ ValsRelV1 as vs tl
  | _, _, _ => False

public theorem envRelV1_unpack_pack :
    ∀ (locals : List ATy) (slots : List LocalSlot) (env : AEnv QVal locals),
      EnvRelV1 locals slots env →
      EnvRelV1 locals slots (AEnv.unpack locals (vals (AEnv.pack env)))
  | [], [], (), _ => trivial
  | [], _ :: _, (), h => False.elim h
  | _ :: _, [], (_, _), h => False.elim h
  | a :: as, sl :: sls, (av, rest), ⟨hsl, hrest⟩ => by
    dsimp only [AEnv.pack, AEnv.unpack]
    rw [tupAppend_vals, tupSplit_tupAppend]
    refine ⟨?_, envRelV1_unpack_pack as sls rest hrest⟩
    cases sl with
    | dead => trivial
    | immediate o =>
      cases o with
      | none => trivial
      | some v =>
        dsimp only [SlotRelV1, AValRelV1] at hsl ⊢
        rw [AVal.eval_ofTup]
        exact hsl
    | indirect _ => exact hsl
    | partialTuple _ => exact hsl
    | movedEnumDiscr _ => exact hsl

public theorem envRelV1_get? :
    ∀ (locals : List ATy) (slots : List LocalSlot) (env : AEnv QVal locals)
      (idx : Nat) {a : ATy} {av : AVal QVal a},
      EnvRelV1 locals slots env →
      AEnv.get? env idx = some ⟨a, av⟩ →
      ∃ sl, Trusted.MirSemantics.getElem? slots idx = some sl ∧ SlotRelV1 a sl av
  | [], [], (), _, _, _, _, h => by cases h
  | [], _ :: _, (), _, _, _, h, _ => False.elim h
  | _ :: _, [], (_, _), _, _, _, h, _ => False.elim h
  | a' :: _, sl :: _, (av', _), 0, a, av, ⟨hsl, _⟩, h => by
    dsimp only [AEnv.get?] at h
    cases h
    exact ⟨sl, rfl, hsl⟩
  | _ :: as, _ :: sls, (_, rest), n + 1, _, _, ⟨_, hrest⟩, h =>
    envRelV1_get? as sls rest n hrest h

public theorem envRelV1_set? :
    ∀ (locals : List ATy) (slots : List LocalSlot) (env : AEnv QVal locals)
      (idx : Nat) {a : ATy} {av : AVal QVal a} {sl : LocalSlot}
      {slots' : List LocalSlot} {env' : AEnv QVal locals},
      EnvRelV1 locals slots env →
      Trusted.MirSemantics.setElem? slots idx sl = some slots' →
      AEnv.set? env idx a av = some env' →
      SlotRelV1 a sl av →
      EnvRelV1 locals slots' env'
  | [], [], (), _, _, _, _, _, _, _, hset, _, _ => by cases hset
  | [], _ :: _, (), _, _, _, _, _, _, h, _, _, _ => False.elim h
  | _ :: _, [], (_, _), _, _, _, _, _, _, h, _, _, _ => False.elim h
  | a' :: as, _ :: sls, (_, rest), 0, a, av, sl, slots', env', ⟨_, hrest⟩, hset, ha, hsl => by
    simp only [Trusted.MirSemantics.setElem?, Option.some.injEq] at hset
    subst hset
    dsimp only [AEnv.set?] at ha
    by_cases heq : a'.beq a = true
    · rw [dite_eq_left heq] at ha
      have h : a' = a := ATy.beq_iff.mp heq
      subst h
      cases ha
      exact ⟨hsl, hrest⟩
    · rw [dite_eq_right heq] at ha
      cases ha
  | a' :: as, s0 :: sls, (av0, rest), n + 1, a, av, sl, slots', env',
      ⟨hs0, hrest⟩, hset, ha, hsl => by
    simp only [Trusted.MirSemantics.setElem?] at hset
    cases hsub : Trusted.MirSemantics.setElem? sls n sl with
    | none => rw [hsub] at hset; cases hset
    | some sls' =>
      rw [hsub] at hset
      cases hset
      simp only [AEnv.set?, Option.map_eq_some_iff] at ha
      rcases ha with ⟨rest', hrest', rfl⟩
      exact ⟨hs0, envRelV1_set? as sls rest n hrest hsub hrest' hsl⟩

public theorem envRelV1_deinit_slot :
    ∀ (locals : List ATy) (slots slots' : List LocalSlot) (env : AEnv QVal locals)
      (idx : Nat) {sl : LocalSlot},
      EnvRelV1 locals slots env →
      Trusted.MirSemantics.setElem? slots idx sl = some slots' →
      (∀ a av, AEnv.get? env idx = some ⟨a, av⟩ → SlotRelV1 a sl av) →
      EnvRelV1 locals slots' env
  | [], [], _, (), _, _, _, hset, _ => by cases hset
  | [], _ :: _, _, (), _, _, h, _, _ => False.elim h
  | _ :: _, [], _, (_, _), _, _, h, _, _ => False.elim h
  | a' :: _, _ :: sls, slots', (av', rest), 0, sl, ⟨_, hrest⟩, hset, hok => by
    simp only [Trusted.MirSemantics.setElem?, Option.some.injEq] at hset
    subst hset
    exact ⟨hok a' av' rfl, hrest⟩
  | _ :: as, s0 :: sls, slots', (av0, rest), n + 1, sl, ⟨hs0, hrest⟩, hset, hok => by
    simp only [Trusted.MirSemantics.setElem?] at hset
    cases hsub : Trusted.MirSemantics.setElem? sls n sl with
    | none => rw [hsub] at hset; cases hset
    | some sls' =>
      rw [hsub] at hset
      cases hset
      exact ⟨hs0, envRelV1_deinit_slot as sls sls' rest n hrest hsub hok⟩

public theorem slotRelV1_liveUninit (a : ATy) (ha : a.wf) (av : AVal QVal a) :
    SlotRelV1 a (liveUninitSlot a.toMirTy) av := by
  cases a with
  | unit => cases av; rfl
  | bool | int _ _ _ | char | ordering | ovPair _ _ _ | sliceRef _ _ _ _ => trivial
  | enumZst ety dn d0 =>
    cases av
    dsimp only [ATy.toMirTy, liveUninitSlot]
    split
    · rfl
    · trivial
  | enumScalar ety dn =>
    rcases ha with ⟨_, _, ⟨tagW, tagS, htr⟩, _⟩
    simp only [ATy.toMirTy, liveUninitSlot, isZstEnumTy, htr, Bool.false_eq_true, ↓reduceIte]
    trivial

#assert_std3 ATy.ofMirTy_sound
#assert_std3 envRelV1_unpack_pack
#assert_std3 slotRelV1_liveUninit

end AnnealQbe
