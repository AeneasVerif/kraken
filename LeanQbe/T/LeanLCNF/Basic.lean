module

public import LeanQbe.T.IL

/-!
# Impure `LCNF` mirror and real `Lean.Compiler.LCNF.Decl .impure` extraction

`LcModule` is a `Type 0` mirror of Lean 4's final, impure LCNF (`Code .impure`,
`LetValue .impure`, `ImpureType`), read **directly** from the compiler's `impureExt`
(`getLocalImpureDecl?`), not from the legacy `Lean.IR.Decl`.

* `LcTy` mirrors `ImpureType` (`object`/`tobject`/`tagged`/`erased`/`void`/`uintN`/`usize`).
* `LcVal` mirrors `LetValue .impure` (`lit`, `erased`, `fvar` (= `ap`), `ctor`, `oproj`, `uproj`,
  `sproj`, `fap`, `pap`, `reset`, `reuse`, `box`, `unbox`, `isShared`).
* `LcCode` mirrors `Code .impure` (`let`, `jp`, `jmp`, `cases`, `return`, `unreach`, `oset`,
  `uset`, `sset`, `setTag`, `inc`, `dec`, `del`); `inc`/`dec[persistent]` are dropped exactly as
  `EmitC` drops them.
* `lcnf_of_lean! m [roots]` discovers the transitive `fap`/`pap` callees of `roots`, synthesizes
  `_boxed` wrappers of imported decls from their persisted impure signatures, records the imported
  callees as `LcExtern`s, and captures pretty-printed `.mono` and `.impure` snapshots (`LcSnap`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.LeanLCNF

@[expose] public section

/-! ## Core AST -/

/-- Mirror of `Lean.Compiler.LCNF.ImpureType`. -/
inductive LcTy where
  | object | tobject | tagged | erased | void
  | uint8 | uint16 | uint32 | uint64 | usize | float
  deriving Inhabited

/-- Unboxed scalar types. -/
def LcTy.isScalar (t : LcTy) : Bool :=
  LcTy.casesOn t false false false false false true true true true true true

/-- Bit width of the machine representation (`64` for every object word). -/
def LcTy.width (t : LcTy) : Nat :=
  LcTy.casesOn t 64 64 64 64 64 8 16 32 64 64 64

/-- The `LeanQbe.T` type carrying a value of this impure type. -/
def LcTy.toTTy (t : LcTy) : Ty := .bits t.width

/-- Mirror of `Lean.Compiler.LCNF.Arg .impure`. -/
inductive LcArg where
  | erased
  | var (id : Nat)
  deriving Inhabited

/-- Mirror of `LitValue` (`scalar` covers `uint8`..`usize`; the width is the binder's type). -/
inductive LcLit where
  | nat (n : Nat)
  | str (s : String)
  | scalar (n : Nat)
  deriving Inhabited

/-- Mirror of `CtorInfo`. -/
structure LcCtor where
  name : String
  cidx : Nat
  size : Nat
  usize : Nat
  ssize : Nat
  deriving Inhabited

/-- A constructor without any field is a tagged scalar. -/
def LcCtor.isScalar (c : LcCtor) : Bool := c.size == 0 && c.usize == 0 && c.ssize == 0

/-- Mirror of `LetValue .impure`. -/
inductive LcVal where
  | lit (l : LcLit)
  | erased
  | ap (f : Nat) (args : List LcArg)
  | ctor (c : LcCtor) (args : List LcArg)
  | oproj (i x : Nat)
  | uproj (i x : Nat)
  | sproj (n off x : Nat)
  | fap (f : String) (args : List LcArg)
  | pap (f : String) (args : List LcArg)
  | reset (n x : Nat)
  | reuse (x : Nat) (c : LcCtor) (upd : Bool) (args : List LcArg)
  | box (ty : LcTy) (x : Nat)
  | unbox (x : Nat)
  | isShared (x : Nat)
  deriving Inhabited

/-- Function / join-point parameter. -/
structure LcParam where
  id : Nat
  ty : LcTy
  borrow : Bool := false
  deriving Inhabited

/-- A `cases` alternative pattern (`ctorAlt info` or `default`). -/
inductive LcPat where
  | ctor (cidx : Nat) (name : String)
  | dflt
  deriving Inhabited

set_option genSizeOf true in
set_option genSizeOfSpec true in
/-- Mirror of `Code .impure`. -/
inductive LcCode where
  | let_ (x : Nat) (ty : LcTy) (v : LcVal) (k : LcCode)
  | jp (j : Nat) (ps : List LcParam) (body : LcCode) (k : LcCode)
  | jmp (j : Nat) (args : List LcArg)
  | cases (x : Nat) (alts : List (LcPat × LcCode))
  | ret (x : LcArg)
  | unreach
  | oset (x i : Nat) (y : LcArg) (k : LcCode)
  | uset (x i y : Nat) (k : LcCode)
  | sset (x n off y : Nat) (ty : LcTy) (k : LcCode)
  | setTag (x cidx : Nat) (k : LcCode)
  | inc (x n : Nat) (check : Bool) (k : LcCode)
  | dec (x n : Nat) (check : Bool) (k : LcCode)
  | del (x : Nat) (k : LcCode)
  deriving Inhabited

/-- Structural `BEq` on `LcTy` via `ctorIdx`. -/
def LcTy.beq (a b : LcTy) : Bool := a.ctorIdx == b.ctorIdx

instance : BEq LcTy := ⟨LcTy.beq⟩

/-- Structural `BEq` on `LcArg`. -/
def LcArg.beq (a b : LcArg) : Bool :=
  LcArg.casesOn a
    (LcArg.casesOn b true (fun _ => false))
    (fun i => LcArg.casesOn b false (fun j => i == j))

instance : BEq LcArg := ⟨LcArg.beq⟩

/-- Structural `BEq` on `LcParam`. -/
def LcParam.beq (a b : LcParam) : Bool :=
  a.id == b.id && a.ty == b.ty && a.borrow == b.borrow

instance : BEq LcParam := ⟨LcParam.beq⟩

end

public section

deriving instance Repr for LcTy, LcArg, LcLit, LcCtor, LcParam

private def LcTy.ofIdx (n : Nat) : Option LcTy :=
  ([.object, .tobject, .tagged, .erased, .void,
    .uint8, .uint16, .uint32, .uint64, .usize, .float] : List LcTy)[n]?

private theorem LcTy.ofIdx_ctorIdx (t : LcTy) : LcTy.ofIdx t.ctorIdx = some t := by
  cases t <;> rfl

instance : LawfulBEq LcTy where
  rfl {a} := Nat.beq_refl a.ctorIdx
  eq_of_beq {a b} h := by
    have hi : a.ctorIdx = b.ctorIdx := Nat.eq_of_beq_eq_true h
    have h1 := LcTy.ofIdx_ctorIdx a
    have h2 := LcTy.ofIdx_ctorIdx b
    rw [hi] at h1
    exact Option.some.inj (h1.symm.trans h2)

instance : DecidableEq LcTy := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

instance : LawfulBEq LcArg where
  rfl {a} := by cases a <;> (change LcArg.beq _ _ = true; dsimp only [LcArg.beq]; try simp)
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h |
      (change LcArg.beq _ _ = true at h; dsimp only [LcArg.beq] at h
       simp only [beq_iff_eq] at h; rw [h])

instance : DecidableEq LcArg := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

instance : LawfulBEq LcParam where
  rfl {a} := by cases a; change LcParam.beq _ _ = true; dsimp only [LcParam.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change LcParam.beq _ _ = true at h; dsimp only [LcParam.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]

instance : DecidableEq LcParam := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

def LcLit.beq (a b : LcLit) : Bool :=
  LcLit.casesOn a
    (fun m => LcLit.casesOn b (fun n => m == n) (fun _ => false) (fun _ => false))
    (fun s => LcLit.casesOn b (fun _ => false) (fun t => s == t) (fun _ => false))
    (fun m => LcLit.casesOn b (fun _ => false) (fun _ => false) (fun n => m == n))

instance : BEq LcLit := ⟨LcLit.beq⟩

instance : LawfulBEq LcLit where
  rfl {a} := by cases a <;> (change LcLit.beq _ _ = true; dsimp only [LcLit.beq]; simp)
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | cases h |
      (change LcLit.beq _ _ = true at h; dsimp only [LcLit.beq] at h
       simp only [beq_iff_eq] at h; rw [h])

instance : DecidableEq LcLit := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

def LcCtor.beq (a b : LcCtor) : Bool :=
  a.name == b.name && a.cidx == b.cidx && a.size == b.size &&
    a.usize == b.usize && a.ssize == b.ssize

instance : BEq LcCtor := ⟨LcCtor.beq⟩

instance : LawfulBEq LcCtor where
  rfl {a} := by cases a; change LcCtor.beq _ _ = true; dsimp only [LcCtor.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change LcCtor.beq _ _ = true at h; dsimp only [LcCtor.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2]

instance : DecidableEq LcCtor := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

private abbrev LcValKey :=
  (Nat × Nat × Nat × Nat) × (String × Bool × LcTy) × (LcLit × LcCtor × List LcArg)

private def mkVK (tag : Nat) (n0 n1 n2 : Nat := 0) (s : String := "")
    (b : Bool := false) (ty : LcTy := .object) (l : LcLit := .nat 0)
    (c : LcCtor := default) (args : List LcArg := []) : LcValKey :=
  ((tag, n0, n1, n2), (s, b, ty), (l, c, args))

private def LcVal.toKey (v : LcVal) : LcValKey :=
  LcVal.casesOn v
    (fun l => mkVK 0 (l := l))
    (mkVK 1)
    (fun f args => mkVK 2 f (args := args))
    (fun c args => mkVK 3 (c := c) (args := args))
    (fun i x => mkVK 4 i x)
    (fun i x => mkVK 5 i x)
    (fun n off x => mkVK 6 n off x)
    (fun f args => mkVK 7 (s := f) (args := args))
    (fun f args => mkVK 8 (s := f) (args := args))
    (fun n x => mkVK 9 n x)
    (fun x c upd args => mkVK 10 x (b := upd) (c := c) (args := args))
    (fun ty x => mkVK 11 x (ty := ty))
    (fun x => mkVK 12 x)
    (fun x => mkVK 13 x)

private def LcVal.ofKey : LcValKey → Option LcVal
  | ((tag, n0, n1, n2), (s, b, ty), (l, c, args)) =>
    ([.lit l, .erased, .ap n0 args, .ctor c args, .oproj n0 n1, .uproj n0 n1,
      .sproj n0 n1 n2, .fap s args, .pap s args, .reset n0 n1,
      .reuse n0 c b args, .box ty n0, .unbox n0, .isShared n0] : List LcVal)[tag]?

private theorem LcVal.ofKey_toKey (v : LcVal) : LcVal.ofKey v.toKey = some v := by
  cases v <;> rfl

/-- `O(N)` structural equality on `LcVal` (eliminating `match_on_same_ctor` bloat). -/
def LcVal.beq (a b : LcVal) : Bool :=
  a.toKey == b.toKey

instance : BEq LcVal := ⟨LcVal.beq⟩

instance : LawfulBEq LcVal where
  rfl {a} := beq_self_eq_true a.toKey
  eq_of_beq {a b} h := by
    have hk : a.toKey = b.toKey := LawfulBEq.eq_of_beq h
    have h1 := LcVal.ofKey_toKey a
    have h2 := LcVal.ofKey_toKey b
    rw [hk] at h1
    exact Option.some.inj (h1.symm.trans h2)

instance : DecidableEq LcVal := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

def LcPat.beq (a b : LcPat) : Bool :=
  LcPat.casesOn a
    (fun c₁ n₁ => LcPat.casesOn b (fun c₂ n₂ => c₁ == c₂ && n₁ == n₂) false)
    (LcPat.casesOn b (fun _ _ => false) true)

instance : BEq LcPat := ⟨LcPat.beq⟩

instance : LawfulBEq LcPat where
  rfl {a} := by cases a <;> (change LcPat.beq _ _ = true; dsimp only [LcPat.beq]; try simp)
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h |
      (change LcPat.beq _ _ = true at h; dsimp only [LcPat.beq] at h
       simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2])

instance : DecidableEq LcPat := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

private abbrev LcCodeHead :=
  (Nat × Nat × Nat × Nat × Nat) × (LcTy × LcVal × LcArg × Bool) × (List LcParam × List LcArg)

private def mkCH (tag : Nat) (n0 n1 n2 n3 : Nat := 0) (ty : LcTy := .object)
    (v : LcVal := .erased) (a : LcArg := .erased) (b : Bool := false)
    (ps : List LcParam := []) (args : List LcArg := []) : LcCodeHead :=
  ((tag, n0, n1, n2, n3), (ty, v, a, b), (ps, args))

private def LcCode.head (c : LcCode) : LcCodeHead :=
  LcCode.casesOn c
    (fun x ty v _ => mkCH 0 x (ty := ty) (v := v))
    (fun j ps _ _ => mkCH 1 j (ps := ps))
    (fun j args => mkCH 2 j (args := args))
    (fun x _ => mkCH 3 x)
    (fun x => mkCH 4 (a := x))
    (mkCH 5)
    (fun x i y _ => mkCH 6 x i (a := y))
    (fun x i y _ => mkCH 7 x i y)
    (fun x n off y ty _ => mkCH 8 x n off y (ty := ty))
    (fun x cidx _ => mkCH 9 x cidx)
    (fun x n ch _ => mkCH 10 x n (b := ch))
    (fun x n ch _ => mkCH 11 x n (b := ch))
    (fun x _ => mkCH 12 x)

private def LcCode.child1 (c : LcCode) : Option LcCode :=
  LcCode.casesOn c
    (fun _ _ _ k => some k) (fun _ _ b _ => some b) (fun _ _ => none) (fun _ _ => none)
    (fun _ => none) none (fun _ _ _ k => some k) (fun _ _ _ k => some k)
    (fun _ _ _ _ _ k => some k) (fun _ _ k => some k) (fun _ _ _ k => some k)
    (fun _ _ _ k => some k) (fun _ k => some k)

private def LcCode.child2 (c : LcCode) : Option LcCode :=
  LcCode.casesOn c
    (fun _ _ _ _ => none) (fun _ _ _ k => some k) (fun _ _ => none) (fun _ _ => none)
    (fun _ => none) none (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ => none)

private def LcCode.altsOf (c : LcCode) : List (LcPat × LcCode) :=
  LcCode.casesOn c
    (fun _ _ _ _ => []) (fun _ _ _ _ => []) (fun _ _ => []) (fun _ alts => alts)
    (fun _ => []) [] (fun _ _ _ _ => []) (fun _ _ _ _ => []) (fun _ _ _ _ _ _ => [])
    (fun _ _ _ => []) (fun _ _ _ _ => []) (fun _ _ _ _ => []) (fun _ _ => [])

private def LcCode.ofParts :
    LcCodeHead → Option LcCode → Option LcCode → List (LcPat × LcCode) → Option LcCode
  | ((tag, n0, n1, n2, n3), (ty, v, a, b), (ps, args)), k1, k2, alts =>
    match tag, k1, k2 with
    | 0, some k, _ => some (.let_ n0 ty v k)
    | 1, some bd, some k => some (.jp n0 ps bd k)
    | 2, _, _ => some (.jmp n0 args)
    | 3, _, _ => some (.cases n0 alts)
    | 4, _, _ => some (.ret a)
    | 5, _, _ => some .unreach
    | 6, some k, _ => some (.oset n0 n1 a k)
    | 7, some k, _ => some (.uset n0 n1 n2 k)
    | 8, some k, _ => some (.sset n0 n1 n2 n3 ty k)
    | 9, some k, _ => some (.setTag n0 n1 k)
    | 10, some k, _ => some (.inc n0 n1 b k)
    | 11, some k, _ => some (.dec n0 n1 b k)
    | 12, some k, _ => some (.del n0 k)
    | _, _, _ => none

private theorem LcCode.ofParts_parts (c : LcCode) :
    LcCode.ofParts c.head c.child1 c.child2 c.altsOf = some c := by
  cases c <;> rfl

private theorem LcCode.head_tag_eq {c₁ c₂ : LcCode} (hh : c₁.head = c₂.head) :
    c₁.head.1.1 = c₂.head.1.1 := congrArg (fun h => h.1.1) hh

private theorem LcCode.child1_eq_none_of_tag {c : LcCode}
    (ht : c.head.1.1 = 2 ∨ c.head.1.1 = 3 ∨ c.head.1.1 = 4 ∨ c.head.1.1 = 5) :
    c.child1 = none := by
  cases c <;> simp_all [LcCode.head, mkCH, LcCode.child1]

private theorem LcCode.child2_eq_none_of_tag {c : LcCode} (ht : c.head.1.1 ≠ 1) :
    c.child2 = none := by
  cases c <;> first | rfl | exact absurd rfl ht

private theorem LcCode.altsOf_eq_nil_of_tag {c : LcCode} (ht : c.head.1.1 ≠ 3) :
    c.altsOf = [] := by
  cases c <;> first | rfl | exact absurd rfl ht

mutual
private def LcCode.beqAux : LcCode → LcCode → Bool
  | c₁@(.let_ _ _ _ k₁), c₂ | c₁@(.oset _ _ _ k₁), c₂ | c₁@(.uset _ _ _ k₁), c₂
  | c₁@(.sset _ _ _ _ _ k₁), c₂ | c₁@(.setTag _ _ k₁), c₂ | c₁@(.inc _ _ _ k₁), c₂
  | c₁@(.dec _ _ _ k₁), c₂ | c₁@(.del _ k₁), c₂ =>
    c₁.head == c₂.head && Option.casesOn c₂.child1 false (LcCode.beqAux k₁)
  | c₁@(.jp _ _ b₁ k₁), c₂ =>
    c₁.head == c₂.head &&
    Option.casesOn c₂.child1 false (LcCode.beqAux b₁) &&
    Option.casesOn c₂.child2 false (LcCode.beqAux k₁)
  | c₁@(.cases _ alts₁), c₂ =>
    c₁.head == c₂.head && LcCode.altsBeqAux alts₁ c₂.altsOf
  | c₁@(.jmp _ _), c₂ | c₁@(.ret _), c₂ | c₁@.unreach, c₂ =>
    c₁.head == c₂.head

private def LcCode.altsBeqAux : List (LcPat × LcCode) → List (LcPat × LcCode) → Bool
  | [], [] => true
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ =>
    p₁ == p₂ && LcCode.beqAux b₁ b₂ && LcCode.altsBeqAux r₁ r₂
  | _, _ => false
end

/-- Total structural boolean equality on `LcCode`. -/
def LcCode.beq (c₁ c₂ : LcCode) : Bool := LcCode.beqAux c₁ c₂

/-- Total structural boolean equality on `cases` alternatives. -/
def LcCode.altsBeq (a₁ a₂ : List (LcPat × LcCode)) : Bool := LcCode.altsBeqAux a₁ a₂

instance : BEq LcCode := ⟨LcCode.beq⟩

private theorem LcCode.eq_of_parts {c₁ c₂ : LcCode} (hh : c₁.head = c₂.head)
    (h1 : c₁.child1 = c₂.child1) (h2 : c₁.child2 = c₂.child2) (ha : c₁.altsOf = c₂.altsOf) :
    c₁ = c₂ := by
  have p1 := LcCode.ofParts_parts c₁
  have p2 := LcCode.ofParts_parts c₂
  rw [hh, h1, h2, ha] at p1
  exact Option.some.inj (p1.symm.trans p2)

mutual
private theorem LcCode.beq_refl : ∀ (c : LcCode), LcCode.beqAux c c = true
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => by
    dsimp only [LcCode.beqAux, LcCode.child1]
    rw [beq_self_eq_true, Bool.true_and]; exact LcCode.beq_refl k
  | .jp _ _ b k => by
    dsimp only [LcCode.beqAux, LcCode.child1, LcCode.child2]
    rw [beq_self_eq_true, Bool.true_and, LcCode.beq_refl b, LcCode.beq_refl k]; rfl
  | .cases _ alts => by
    dsimp only [LcCode.beqAux, LcCode.altsOf]
    rw [beq_self_eq_true, Bool.true_and]; exact LcCode.altsBeq_refl alts
  | .jmp _ _ | .ret _ | .unreach => by
    dsimp only [LcCode.beqAux]; exact beq_self_eq_true _

private theorem LcCode.altsBeq_refl :
    ∀ (alts : List (LcPat × LcCode)), LcCode.altsBeqAux alts alts = true
  | [] => rfl
  | (_, b) :: rest => by
    dsimp only [LcCode.altsBeqAux]
    rw [beq_self_eq_true, Bool.true_and, LcCode.beq_refl b, Bool.true_and]
    exact LcCode.altsBeq_refl rest
end

private theorem LcCode.eq_of_k1 {c₁ c₂ k₁ : LcCode} (hh : c₁.head = c₂.head)
    (hc1 : c₁.child1 = some k₁) (hc2 : c₁.child2 = none) (ha : c₁.altsOf = [])
    (hn1 : c₁.head.1.1 ≠ 1) (hn3 : c₁.head.1.1 ≠ 3)
    (hk : Option.casesOn c₂.child1 false (LcCode.beqAux k₁) = true)
    (ih : ∀ {k₂}, LcCode.beqAux k₁ k₂ = true → k₁ = k₂) : c₁ = c₂ := by
  have ht := LcCode.head_tag_eq hh
  cases h2 : c₂.child1 with
  | none => rw [h2] at hk; cases hk
  | some k₂ =>
    rw [h2] at hk
    exact LcCode.eq_of_parts hh (hc1.trans ((congrArg some (ih hk)).trans h2.symm))
      (hc2.trans (LcCode.child2_eq_none_of_tag (ht ▸ hn1)).symm)
      (ha.trans (LcCode.altsOf_eq_nil_of_tag (ht ▸ hn3)).symm)

mutual
private theorem LcCode.eq_of_beq : ∀ {c₁ c₂ : LcCode}, LcCode.beqAux c₁ c₂ = true → c₁ = c₂
  | .let_ _ _ _ k₁, c₂, h | .oset _ _ _ k₁, c₂, h | .uset _ _ _ k₁, c₂, h
  | .sset _ _ _ _ _ k₁, c₂, h | .setTag _ _ k₁, c₂, h | .inc _ _ _ k₁, c₂, h
  | .dec _ _ _ k₁, c₂, h | .del _ k₁, c₂, h => by
    dsimp only [LcCode.beqAux] at h; rw [Bool.and_eq_true] at h
    exact LcCode.eq_of_k1 (LawfulBEq.eq_of_beq h.1) rfl rfl rfl
      (fun he => by cases he) (fun he => by cases he) h.2 LcCode.eq_of_beq
  | .jp _ _ b₁ k₁, c₂, h => by
    dsimp only [LcCode.beqAux] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have hh : (LcCode.jp _ _ b₁ k₁).head = c₂.head := LawfulBEq.eq_of_beq h.1.1
    have ht := LcCode.head_tag_eq hh
    cases hb : c₂.child1 with
    | none => rw [hb] at h; cases h.1.2
    | some b₂ =>
      cases hk2 : c₂.child2 with
      | none => rw [hk2] at h; cases h.2
      | some k₂ =>
        rw [hb, hk2] at h
        exact LcCode.eq_of_parts hh ((congrArg some (LcCode.eq_of_beq h.1.2)).trans hb.symm)
          ((congrArg some (LcCode.eq_of_beq h.2)).trans hk2.symm)
          (LcCode.altsOf_eq_nil_of_tag (ht ▸ fun he => by cases he)).symm
  | .cases _ a₁, c₂, h => by
    dsimp only [LcCode.beqAux] at h; rw [Bool.and_eq_true] at h
    have hh : (LcCode.cases _ a₁).head = c₂.head := LawfulBEq.eq_of_beq h.1
    have ht := LcCode.head_tag_eq hh
    exact LcCode.eq_of_parts hh
      (LcCode.child1_eq_none_of_tag (Or.inr (Or.inl ht.symm))).symm
      (LcCode.child2_eq_none_of_tag (ht ▸ fun he => by cases he)).symm
      (LcCode.eq_of_altsBeq h.2)
  | .jmp _ _, c₂, h => by
    dsimp only [LcCode.beqAux] at h
    have hh := LawfulBEq.eq_of_beq h; have ht := LcCode.head_tag_eq hh
    exact LcCode.eq_of_parts hh (LcCode.child1_eq_none_of_tag (Or.inl ht.symm)).symm
      (LcCode.child2_eq_none_of_tag (ht ▸ fun he => by cases he)).symm
      (LcCode.altsOf_eq_nil_of_tag (ht ▸ fun he => by cases he)).symm
  | .ret _, c₂, h => by
    dsimp only [LcCode.beqAux] at h
    have hh := LawfulBEq.eq_of_beq h; have ht := LcCode.head_tag_eq hh
    exact LcCode.eq_of_parts hh
      (LcCode.child1_eq_none_of_tag (Or.inr (Or.inr (Or.inl ht.symm)))).symm
      (LcCode.child2_eq_none_of_tag (ht ▸ fun he => by cases he)).symm
      (LcCode.altsOf_eq_nil_of_tag (ht ▸ fun he => by cases he)).symm
  | .unreach, c₂, h => by
    dsimp only [LcCode.beqAux] at h
    have hh := LawfulBEq.eq_of_beq h; have ht := LcCode.head_tag_eq hh
    exact LcCode.eq_of_parts hh
      (LcCode.child1_eq_none_of_tag (Or.inr (Or.inr (Or.inr ht.symm)))).symm
      (LcCode.child2_eq_none_of_tag (ht ▸ fun he => by cases he)).symm
      (LcCode.altsOf_eq_nil_of_tag (ht ▸ fun he => by cases he)).symm

private theorem LcCode.eq_of_altsBeq :
    ∀ {a₁ a₂ : List (LcPat × LcCode)}, LcCode.altsBeqAux a₁ a₂ = true → a₁ = a₂
  | [], [], _ => rfl
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂, h => by
    dsimp only [LcCode.altsBeqAux] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, LcCode.eq_of_beq h.1.2, LcCode.eq_of_altsBeq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h
end

instance : LawfulBEq LcCode where
  rfl := LcCode.beq_refl _
  eq_of_beq := LcCode.eq_of_beq

instance : DecidableEq LcCode := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

end

@[expose] public section

/-- An impure LCNF declaration with code. -/
structure LcDecl where
  name : String
  params : List LcParam
  retTy : LcTy
  body : LcCode
  deriving Inhabited

/-- An imported callee (only its persisted impure signature is available). -/
structure LcExtern where
  name : String
  params : List LcTy
  retTy : LcTy
  deriving Inhabited

/-- Stage-by-stage pretty-printed snapshots of one extracted declaration. -/
structure LcSnap where
  name : String
  mono : String
  impure : String
  deriving Inhabited

/-- A transitively closed impure LCNF program. -/
structure LcModule where
  name : String
  roots : List String
  decls : List LcDecl
  externs : List LcExtern
  snaps : List LcSnap
  deriving Inhabited

end

public section

deriving instance Repr for LcExtern

def LcDecl.beq (a b : LcDecl) : Bool :=
  a.name == b.name && a.params == b.params && a.retTy == b.retTy && a.body == b.body
instance : BEq LcDecl := ⟨LcDecl.beq⟩
instance : LawfulBEq LcDecl where
  rfl {a} := by cases a; change LcDecl.beq _ _ = true; dsimp only [LcDecl.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change LcDecl.beq _ _ = true at h; dsimp only [LcDecl.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
instance : DecidableEq LcDecl := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

def LcExtern.beq (a b : LcExtern) : Bool :=
  a.name == b.name && a.params == b.params && a.retTy == b.retTy
instance : BEq LcExtern := ⟨LcExtern.beq⟩
instance : LawfulBEq LcExtern where
  rfl {a} := by cases a; change LcExtern.beq _ _ = true; dsimp only [LcExtern.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change LcExtern.beq _ _ = true at h; dsimp only [LcExtern.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, h.2]
instance : DecidableEq LcExtern := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

def LcSnap.beq (a b : LcSnap) : Bool :=
  a.name == b.name && a.mono == b.mono && a.impure == b.impure
instance : BEq LcSnap := ⟨LcSnap.beq⟩
instance : LawfulBEq LcSnap where
  rfl {a} := by cases a; change LcSnap.beq _ _ = true; dsimp only [LcSnap.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change LcSnap.beq _ _ = true at h; dsimp only [LcSnap.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, h.2]
instance : DecidableEq LcSnap := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

def LcModule.beq (a b : LcModule) : Bool :=
  a.name == b.name && a.roots == b.roots && a.decls == b.decls &&
    a.externs == b.externs && a.snaps == b.snaps
instance : BEq LcModule := ⟨LcModule.beq⟩
instance : LawfulBEq LcModule where
  rfl {a} := by cases a; change LcModule.beq _ _ = true; dsimp only [LcModule.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change LcModule.beq _ _ = true at h; dsimp only [LcModule.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
instance : DecidableEq LcModule := fun a b =>
  if h : (a == b) = true then .isTrue (eq_of_beq h) else .isFalse (mt beq_iff_eq.mpr h)

end

@[expose] public section

/-! ## Traversals -/

mutual
/-- `(fap targets, pap targets, max ap arity)` of a code tree. -/
def LcCode.refs (c : LcCode) : List String × List String × Nat :=
  LcCode.casesOn c
    (fun _ _ v k =>
      let r := k.refs
      LcVal.casesOn v
        (fun _ => r) r (fun _ as => (r.1, r.2.1, Nat.max r.2.2 as.length))
        (fun _ _ => r) (fun _ _ => r) (fun _ _ => r) (fun _ _ _ => r)
        (fun g _ => (g :: r.1, r.2.1, r.2.2))
        (fun g _ => (r.1, g :: r.2.1, r.2.2))
        (fun _ _ => r) (fun _ _ _ _ => r) (fun _ _ => r) (fun _ => r) (fun _ => r))
    (fun _ _ b k =>
      let r1 := b.refs
      let r2 := k.refs
      (r1.1 ++ r2.1, r1.2.1 ++ r2.2.1, Nat.max r1.2.2 r2.2.2))
    (fun _ _ => ([], [], 0))
    (fun _ alts => LcCode.altsRefs alts)
    (fun _ => ([], [], 0))
    ([], [], 0)
    (fun _ _ _ k => k.refs)
    (fun _ _ _ k => k.refs)
    (fun _ _ _ _ _ k => k.refs)
    (fun _ _ k => k.refs)
    (fun _ _ _ k => k.refs)
    (fun _ _ _ k => k.refs)
    (fun _ k => k.refs)

/-- `LcCode.refs` over `cases` alternatives. -/
def LcCode.altsRefs : List (LcPat × LcCode) → List String × List String × Nat
  | [] => ([], [], 0)
  | (_, b) :: rest =>
    let r1 := b.refs
    let r2 := LcCode.altsRefs rest
    (r1.1 ++ r2.1, r1.2.1 ++ r2.2.1, Nat.max r1.2.2 r2.2.2)
end

/-- Deduplicate preserving first occurrences. -/
def dedupStr (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- All `pap` targets of a module (closure-table order). -/
def LcModule.papTargets (m : LcModule) : List String :=
  dedupStr (m.decls.flatMap fun d => d.body.refs.2.1)

/-- Maximum `ap` arity of a module. -/
def LcModule.maxAp (m : LcModule) : Nat :=
  m.decls.foldl (fun a d => Nat.max a d.body.refs.2.2) 0

/-- Hex/decimal digit character (`0`–`15`, kernel-reducible). -/
def digitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d)
  else if d < 16 then Char.ofNat (87 + d)
  else '0'

/-- Kernel-reducible base-`b` digit list (`Nat.toDigits` is not `@[expose]`d in `module` mode). -/
def natDigits (base : Nat) (n : Nat) : List Char :=
  let rec go (fuel n : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let acc' := digitChar (n % base) :: acc
      if n < base then acc' else go f (n / base) acc'
  go 64 n []

/-- Mangle one character: ASCII alphanumerics and `_` are kept, other ASCII characters become `_`,
and a non-ASCII character `c` becomes `u<hex c>_` (so `σ₀`/`σ₁`/`Σ₀`/`Σ₁` stay distinct). -/
def mangleChar (c : Char) : String :=
  if c.isAlphanum || c == '_' then c.toString
  else if c.toNat < 128 then "_"
  else "u" ++ String.ofList (natDigits 16 c.toNat) ++ "_"

/-- Mangle a Lean name into a C/assembly symbol (`l_` prefix, no `.L` substrings). -/
def mangleLc (s : String) : String :=
  s.toList.foldl (fun acc c => acc ++ mangleChar c) "l_"

end

end LeanQbe.T.LeanLCNF
