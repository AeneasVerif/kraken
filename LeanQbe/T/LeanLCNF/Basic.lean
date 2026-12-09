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

namespace LeanQbe.T.LeanLCNF

@[expose] public section

/-! ## Core AST -/

/-- Mirror of `Lean.Compiler.LCNF.ImpureType`. -/
inductive LcTy where
  | object | tobject | tagged | erased | void
  | uint8 | uint16 | uint32 | uint64 | usize | float
  deriving BEq, DecidableEq, Inhabited

/-- Unboxed scalar types. -/
def LcTy.isScalar : LcTy → Bool
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize | .float => true
  | _ => false

/-- Bit width of the machine representation (`64` for every object word). -/
def LcTy.width : LcTy → Nat
  | .uint8 => 8
  | .uint16 => 16
  | .uint32 => 32
  | _ => 64

/-- The `LeanQbe.T` type carrying a value of this impure type. -/
def LcTy.toTTy (t : LcTy) : Ty := .bits t.width

/-- Mirror of `Lean.Compiler.LCNF.Arg .impure`. -/
inductive LcArg where
  | erased
  | var (id : Nat)
  deriving BEq, DecidableEq, Inhabited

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
  deriving DecidableEq, Inhabited

/-- A `cases` alternative pattern (`ctorAlt info` or `default`). -/
inductive LcPat where
  | ctor (cidx : Nat) (name : String)
  | dflt
  deriving Inhabited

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

end

public section

deriving instance Repr for LcTy, LcArg, LcLit, LcCtor, LcParam
deriving instance BEq, DecidableEq for LcLit, LcCtor, LcVal, LcPat
deriving instance BEq for LcParam

mutual
/-- Total structural boolean equality on `LcCode`. -/
def LcCode.beq : LcCode → LcCode → Bool
  | .let_ x₁ t₁ v₁ k₁, .let_ x₂ t₂ v₂ k₂ =>
    x₁ == x₂ && t₁ == t₂ && v₁ == v₂ && LcCode.beq k₁ k₂
  | .jp j₁ ps₁ b₁ k₁, .jp j₂ ps₂ b₂ k₂ =>
    j₁ == j₂ && ps₁ == ps₂ && LcCode.beq b₁ b₂ && LcCode.beq k₁ k₂
  | .jmp j₁ as₁, .jmp j₂ as₂ => j₁ == j₂ && as₁ == as₂
  | .cases x₁ alts₁, .cases x₂ alts₂ => x₁ == x₂ && LcCode.altsBeq alts₁ alts₂
  | .ret a₁, .ret a₂ => a₁ == a₂
  | .unreach, .unreach => true
  | .oset x₁ i₁ y₁ k₁, .oset x₂ i₂ y₂ k₂ =>
    x₁ == x₂ && i₁ == i₂ && y₁ == y₂ && LcCode.beq k₁ k₂
  | .uset x₁ i₁ y₁ k₁, .uset x₂ i₂ y₂ k₂ =>
    x₁ == x₂ && i₁ == i₂ && y₁ == y₂ && LcCode.beq k₁ k₂
  | .sset x₁ n₁ o₁ y₁ t₁ k₁, .sset x₂ n₂ o₂ y₂ t₂ k₂ =>
    x₁ == x₂ && n₁ == n₂ && o₁ == o₂ && y₁ == y₂ && t₁ == t₂ && LcCode.beq k₁ k₂
  | .setTag x₁ c₁ k₁, .setTag x₂ c₂ k₂ =>
    x₁ == x₂ && c₁ == c₂ && LcCode.beq k₁ k₂
  | .inc x₁ n₁ c₁ k₁, .inc x₂ n₂ c₂ k₂ =>
    x₁ == x₂ && n₁ == n₂ && c₁ == c₂ && LcCode.beq k₁ k₂
  | .dec x₁ n₁ c₁ k₁, .dec x₂ n₂ c₂ k₂ =>
    x₁ == x₂ && n₁ == n₂ && c₁ == c₂ && LcCode.beq k₁ k₂
  | .del x₁ k₁, .del x₂ k₂ => x₁ == x₂ && LcCode.beq k₁ k₂
  | _, _ => false

/-- Total structural boolean equality on `cases` alternatives. -/
def LcCode.altsBeq : List (LcPat × LcCode) → List (LcPat × LcCode) → Bool
  | [], [] => true
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ =>
    p₁ == p₂ && LcCode.beq b₁ b₂ && LcCode.altsBeq r₁ r₂
  | _, _ => false
end

instance : BEq LcCode := ⟨LcCode.beq⟩

instance : LawfulBEq LcTy where
  rfl {a} := by cases a <;> rfl
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h

instance : LawfulBEq LcArg where
  rfl {a} := by
    cases a <;> (change instBEqLcArg.beq _ _ = true; dsimp only [instBEqLcArg.beq]; try simp)
  eq_of_beq {a b} h := by
    change instBEqLcArg.beq a b = true at h
    cases a <;> cases b <;> first | rfl | cases h | (dsimp only [instBEqLcArg.beq] at h; simp_all)

instance : LawfulBEq LcLit where
  rfl {a} := by
    cases a <;> (change instBEqLcLit.beq _ _ = true; dsimp only [instBEqLcLit.beq]; try simp)
  eq_of_beq {a b} h := by
    change instBEqLcLit.beq a b = true at h
    cases a <;> cases b <;> first | rfl | cases h | (dsimp only [instBEqLcLit.beq] at h; simp_all)

instance : LawfulBEq LcCtor where
  rfl {a} := by cases a; change instBEqLcCtor.beq _ _ = true; dsimp only [instBEqLcCtor.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change instBEqLcCtor.beq _ _ = true at h
    dsimp only [instBEqLcCtor.beq] at h; simp_all

instance : LawfulBEq LcVal where
  rfl {a} := by
    cases a <;>
      (change instBEqLcVal.beq _ _ = true; dsimp only [instBEqLcVal.beq, LcVal.ctorIdx]; try simp)
  eq_of_beq {a b} h := by
    change instBEqLcVal.beq a b = true at h
    cases a <;> cases b <;> first | rfl | cases h |
      (dsimp only [instBEqLcVal.beq, LcVal.ctorIdx] at h; simp_all)

instance : LawfulBEq LcParam where
  rfl {a} := by cases a; change instBEqLcParam.beq _ _ = true; dsimp only [instBEqLcParam.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change instBEqLcParam.beq _ _ = true at h
    dsimp only [instBEqLcParam.beq] at h; simp_all

instance : LawfulBEq LcPat where
  rfl {a} := by
    cases a <;> (change instBEqLcPat.beq _ _ = true; dsimp only [instBEqLcPat.beq]; try simp)
  eq_of_beq {a b} h := by
    change instBEqLcPat.beq a b = true at h
    cases a <;> cases b <;> first | rfl | cases h | (dsimp only [instBEqLcPat.beq] at h; simp_all)

mutual
private theorem LcCode.beq_refl : ∀ (c : LcCode), LcCode.beq c c = true
  | .let_ _ _ _ k => by
    dsimp only [LcCode.beq]
    simp only [beq_self_eq_true, Bool.true_and, LcCode.beq_refl k]
  | .jp _ _ b k => by
    dsimp only [LcCode.beq]
    simp only [beq_self_eq_true, Bool.true_and, LcCode.beq_refl b, LcCode.beq_refl k]
  | .jmp _ _ => by dsimp only [LcCode.beq]; simp only [beq_self_eq_true, Bool.true_and]
  | .cases _ alts => by
    dsimp only [LcCode.beq]; simp only [beq_self_eq_true, Bool.true_and, LcCode.altsBeq_refl alts]
  | .ret _ => by dsimp only [LcCode.beq]; simp only [beq_self_eq_true]
  | .unreach => rfl
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => by
    dsimp only [LcCode.beq]
    simp only [beq_self_eq_true, Bool.true_and, LcCode.beq_refl k]

private theorem LcCode.altsBeq_refl :
    ∀ (alts : List (LcPat × LcCode)), LcCode.altsBeq alts alts = true
  | [] => rfl
  | (_, b) :: rest => by
    dsimp only [LcCode.altsBeq]
    simp only [beq_self_eq_true, Bool.true_and, LcCode.beq_refl b, LcCode.altsBeq_refl rest]
end

mutual
private theorem LcCode.eq_of_beq : ∀ {c₁ c₂ : LcCode}, LcCode.beq c₁ c₂ = true → c₁ = c₂
  | .let_ _ _ _ k₁, c₂, h => by
    cases c₂ with
    | let_ _ _ _ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, h.1.2, LcCode.eq_of_beq h.2]
    | _ => cases h
  | .jp _ _ b₁ k₁, c₂, h => by
    cases c₂ with
    | jp _ _ b₂ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, LcCode.eq_of_beq h.1.2, LcCode.eq_of_beq h.2]
    | _ => cases h
  | .jmp _ _, c₂, h => by
    cases c₂ with
    | jmp _ _ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
    | _ => cases h
  | .cases _ a₁, c₂, h => by
    cases c₂ with
    | cases _ a₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, LcCode.eq_of_altsBeq h.2]
    | _ => cases h
  | .ret _, c₂, h => by
    cases c₂ with
    | ret _ =>
      dsimp only [LcCode.beq] at h
      simp only [beq_iff_eq] at h; rw [h]
    | _ => cases h
  | .unreach, c₂, h => by cases c₂ with | unreach => rfl | _ => cases h
  | .oset _ _ _ k₁, c₂, h => by
    cases c₂ with
    | oset _ _ _ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, h.1.2, LcCode.eq_of_beq h.2]
    | _ => cases h
  | .uset _ _ _ k₁, c₂, h => by
    cases c₂ with
    | uset _ _ _ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, h.1.2, LcCode.eq_of_beq h.2]
    | _ => cases h
  | .sset _ _ _ _ _ k₁, c₂, h => by
    cases c₂ with
    | sset _ _ _ _ _ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, LcCode.eq_of_beq h.2]
    | _ => cases h
  | .setTag _ _ k₁, c₂, h => by
    cases c₂ with
    | setTag _ _ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, LcCode.eq_of_beq h.2]
    | _ => cases h
  | .inc _ _ _ k₁, c₂, h => by
    cases c₂ with
    | inc _ _ _ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, h.1.2, LcCode.eq_of_beq h.2]
    | _ => cases h
  | .dec _ _ _ k₁, c₂, h => by
    cases c₂ with
    | dec _ _ _ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, h.1.2, LcCode.eq_of_beq h.2]
    | _ => cases h
  | .del _ k₁, c₂, h => by
    cases c₂ with
    | del _ k₂ =>
      dsimp only [LcCode.beq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, LcCode.eq_of_beq h.2]
    | _ => cases h

private theorem LcCode.eq_of_altsBeq :
    ∀ {a₁ a₂ : List (LcPat × LcCode)}, LcCode.altsBeq a₁ a₂ = true → a₁ = a₂
  | [], [], _ => rfl
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂, h => by
    dsimp only [LcCode.altsBeq] at h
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
deriving instance BEq, DecidableEq for LcDecl, LcExtern, LcSnap, LcModule

instance : LawfulBEq LcDecl where
  rfl {a} := by cases a; change instBEqLcDecl.beq _ _ = true; dsimp only [instBEqLcDecl.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change instBEqLcDecl.beq _ _ = true at h
    dsimp only [instBEqLcDecl.beq] at h; simp_all

instance : LawfulBEq LcExtern where
  rfl {a} := by
    cases a; change instBEqLcExtern.beq _ _ = true; dsimp only [instBEqLcExtern.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change instBEqLcExtern.beq _ _ = true at h
    dsimp only [instBEqLcExtern.beq] at h; simp_all

instance : LawfulBEq LcSnap where
  rfl {a} := by cases a; change instBEqLcSnap.beq _ _ = true; dsimp only [instBEqLcSnap.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change instBEqLcSnap.beq _ _ = true at h
    dsimp only [instBEqLcSnap.beq] at h; simp_all

instance : LawfulBEq LcModule where
  rfl {a} := by
    cases a; change instBEqLcModule.beq _ _ = true; dsimp only [instBEqLcModule.beq]; simp
  eq_of_beq {a b} h := by
    cases a; cases b; change instBEqLcModule.beq _ _ = true at h
    dsimp only [instBEqLcModule.beq] at h; simp_all

end

@[expose] public section

/-! ## Traversals -/

mutual
/-- `(fap targets, pap targets, max ap arity)` of a code tree. -/
def LcCode.refs : LcCode → List String × List String × Nat
  | .let_ _ _ v k =>
    let (f, p, a) := k.refs
    match v with
    | .fap g _ => (g :: f, p, a)
    | .pap g _ => (f, g :: p, a)
    | .ap _ as => (f, p, Nat.max a as.length)
    | _ => (f, p, a)
  | .jp _ _ b k =>
    let (f1, p1, a1) := b.refs
    let (f2, p2, a2) := k.refs
    (f1 ++ f2, p1 ++ p2, Nat.max a1 a2)
  | .cases _ alts => LcCode.altsRefs alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => k.refs
  | .jmp _ _ | .ret _ | .unreach => ([], [], 0)

/-- `LcCode.refs` over `cases` alternatives. -/
def LcCode.altsRefs : List (LcPat × LcCode) → List String × List String × Nat
  | [] => ([], [], 0)
  | (_, b) :: rest =>
    let (f1, p1, a1) := b.refs
    let (f2, p2, a2) := LcCode.altsRefs rest
    (f1 ++ f2, p1 ++ p2, Nat.max a1 a2)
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
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | 15 => 'f'
  | _ => '0'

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
