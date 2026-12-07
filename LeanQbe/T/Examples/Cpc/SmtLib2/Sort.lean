/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# SMT-LIB 2.6 Sorts & Signatures (`SmtLib2/Sort.lean`)

Pure L0 specification of SMT-LIB 2.6 sorts, function signatures, and problem
signatures for the CPC proof checker (Ruling 2 & Ruling 5 of
`final_cpc_phased_plan_fable.md`), with **zero** LeanQbe compiler imports.

Key design invariants:
- Single `SmtSort.bool` sort denoting Lean `Prop` (no `.prop`/`.bool` split, no
  `EqSort`, no `holds`).
- No `Nat` sort and no `.list` sort (variadic operators are typed directly by
  operator signature).
- Sort kind codes `0..9` match the `CPC1` wire format (`Wire/Format.lean`)
  one-to-one:
  `0 BOOL`, `1 INT`, `2 REAL`, `3 BV`, `4 ARRAY`, `5 USORT`, `6 SEQ`, `7 CHAR`,
  `8 REGLAN`, `9 DT`.
- `SmtSort.string` is an abbreviation for `SmtSort.seq .char`, matching SMT-LIB 2.6.
- All definitions in this module are computable and choice-free.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.SmtLib2

/-- SMT-LIB 2.6 first-order sort grammar (with cvc5 CPC sorts). -/
public inductive SmtSort where
  /-- Propositional / Boolean sort (`Bool`), denoting `Prop`. -/
  | bool
  /-- Mathematical integers (`Int`). -/
  | int
  /-- Mathematical reals (`Real`), interpreted over an abstract `RealField`. -/
  | real
  /-- Fixed-size bit-vectors (`(_ BitVec width)`). Wire format enforces `width ≥ 1`. -/
  | bv (width : Nat)
  /-- Extensional functional arrays (`(Array index elem)`). -/
  | array (index elem : SmtSort)
  /-- Uninterpreted sort identified by signature ordinal (`0, 1, ...`). -/
  | usort (id : Nat)
  /-- Finite sequences (`(Seq elem)`). `String` is `SmtSort.seq .char`. -/
  | seq (elem : SmtSort)
  /-- SMT-LIB 2.6 character code point (`0x00000 .. 0x2FFFF`, including surrogates). -/
  | char
  /-- Regular languages over `SmtChar` (`RegLan`). -/
  | regLan
  /-- Abstract algebraic datatype sort identified by signature ordinal (Phase 3). -/
  | dt (id : Nat)
  deriving DecidableEq, Repr, Hashable

public instance : Inhabited SmtSort := ⟨.bool⟩

namespace SmtSort

/-- SMT-LIB 2.6 `String` sort is `(Seq Char)`. -/
public abbrev string : SmtSort := .seq .char

/-- Maximum exclusive bit-vector width accepted by the `CPC1` wire format (`2^28`). -/
@[expose] public def maxWireBvWidth : Nat := 2 ^ 28

/-- Canonical `CPC1` wire-format sort kind code (`0..9`, Ruling 2). -/
@[expose] public def kindCode : SmtSort → Nat
  | .bool      => 0
  | .int       => 1
  | .real      => 2
  | .bv _      => 3
  | .array _ _ => 4
  | .usort _   => 5
  | .seq _     => 6
  | .char      => 7
  | .regLan    => 8
  | .dt _      => 9

/-- Semantic well-formedness of an SMT-LIB 2.6 sort (all bit-vector widths strictly positive). -/
@[expose] public def wf : SmtSort → Prop
  | .bool      => True
  | .int       => True
  | .real      => True
  | .bv w      => 0 < w
  | .array i e => i.wf ∧ e.wf
  | .usort _   => True
  | .seq e     => e.wf
  | .char      => True
  | .regLan    => True
  | .dt _      => True

/-- Computable Boolean decision procedure for `SmtSort.wf`. -/
@[expose] public def wfB : SmtSort → Bool
  | .bool      => true
  | .int       => true
  | .real      => true
  | .bv w      => decide (0 < w)
  | .array i e => i.wfB && e.wfB
  | .usort _   => true
  | .seq e     => e.wfB
  | .char      => true
  | .regLan    => true
  | .dt _      => true

public theorem wfB_iff_wf : ∀ s : SmtSort, s.wfB = true ↔ s.wf
  | .bool      => by simp [wfB, wf]
  | .int       => by simp [wfB, wf]
  | .real      => by simp [wfB, wf]
  | .bv w      => by simp [wfB, wf]
  | .array i e => by simp [wfB, wf, wfB_iff_wf i, wfB_iff_wf e]
  | .usort _   => by simp [wfB, wf]
  | .seq e     => by simp [wfB, wf, wfB_iff_wf e]
  | .char      => by simp [wfB, wf]
  | .regLan    => by simp [wfB, wf]
  | .dt _      => by simp [wfB, wf]

public instance instDecidableWf (s : SmtSort) : Decidable s.wf :=
  decidable_of_iff (s.wfB = true) (wfB_iff_wf s)

/-- `CPC1` wire-format well-formedness (`1 ≤ w < 2^28` for every nested bit-vector sort). -/
@[expose] public def wireWfB : SmtSort → Bool
  | .bool      => true
  | .int       => true
  | .real      => true
  | .bv w      => decide (0 < w ∧ w < maxWireBvWidth)
  | .array i e => i.wireWfB && e.wireWfB
  | .usort _   => true
  | .seq e     => e.wireWfB
  | .char      => true
  | .regLan    => true
  | .dt _      => true

public theorem wf_of_wireWfB : ∀ {s : SmtSort}, s.wireWfB = true → s.wf
  | .bool,      _ => trivial
  | .int,       _ => trivial
  | .real,      _ => trivial
  | .bv _,      h => by simp [wireWfB] at h; exact h.1
  | .array i e, h => by
      simp [wireWfB] at h
      exact ⟨wf_of_wireWfB (s := i) h.1, wf_of_wireWfB (s := e) h.2⟩
  | .usort _,   _ => trivial
  | .seq e,     h => by
      simp [wireWfB] at h
      exact wf_of_wireWfB (s := e) h
  | .char,      _ => trivial
  | .regLan,    _ => trivial
  | .dt _,      _ => trivial

/-- Structural nesting depth of a sort (`0` for atomic sorts). -/
@[expose] public def depth : SmtSort → Nat
  | .bool      => 0
  | .int       => 0
  | .real      => 0
  | .bv _      => 0
  | .array i e => 1 + max i.depth e.depth
  | .usort _   => 0
  | .seq e     => 1 + e.depth
  | .char      => 0
  | .regLan    => 0
  | .dt _      => 0

/-- Number of sort constructors in a sort expression. -/
@[expose] public def size : SmtSort → Nat
  | .bool      => 1
  | .int       => 1
  | .real      => 1
  | .bv _      => 1
  | .array i e => i.size + e.size + 1
  | .usort _   => 1
  | .seq e     => e.size + 1
  | .char      => 1
  | .regLan    => 1
  | .dt _      => 1

public theorem size_pos : ∀ s : SmtSort, 0 < s.size
  | .bool      => Nat.succ_pos 0
  | .int       => Nat.succ_pos 0
  | .real      => Nat.succ_pos 0
  | .bv _      => Nat.succ_pos 0
  | .array _ _ => Nat.succ_pos _
  | .usort _   => Nat.succ_pos 0
  | .seq _     => Nat.succ_pos _
  | .char      => Nat.succ_pos 0
  | .regLan    => Nat.succ_pos 0
  | .dt _      => Nat.succ_pos 0

@[expose] public def isChar : SmtSort → Bool
  | .bool      => false
  | .int       => false
  | .real      => false
  | .bv _      => false
  | .array _ _ => false
  | .usort _   => false
  | .seq _     => false
  | .char      => true
  | .regLan    => false
  | .dt _      => false

/-- Canonical SMT-LIB 2.6 surface syntax for a sort. -/
@[expose] public def toString : SmtSort → String
  | .bool      => "Bool"
  | .int       => "Int"
  | .real      => "Real"
  | .bv w      => s!"(_ BitVec {w})"
  | .array i e => s!"(Array {i.toString} {e.toString})"
  | .usort id  => s!"U{id}"
  | .seq e     => if e.isChar then "String" else s!"(Seq {e.toString})"
  | .char      => "Char"
  | .regLan    => "RegLan"
  | .dt id     => s!"DT{id}"

public instance : ToString SmtSort := ⟨SmtSort.toString⟩

/-- Unambiguous canonical tag for every sort constructor (without `String` shorthand). -/
@[expose] public def tag : SmtSort → String
  | .bool      => "Bool"
  | .int       => "Int"
  | .real      => "Real"
  | .bv w      => s!"BV({w})"
  | .array i e => s!"Array({i.tag},{e.tag})"
  | .usort id  => s!"U({id})"
  | .seq e     => s!"Seq({e.tag})"
  | .char      => "Char"
  | .regLan    => "RegLan"
  | .dt id     => s!"DT({id})"

@[expose] public def isBool : SmtSort → Bool
  | .bool => true
  | .int | .real | .bv _ | .array _ _ | .usort _ | .seq _ | .char | .regLan | .dt _ => false

@[expose] public def isInt : SmtSort → Bool
  | .int => true
  | .bool | .real | .bv _ | .array _ _ | .usort _ | .seq _ | .char | .regLan | .dt _ => false

@[expose] public def isReal : SmtSort → Bool
  | .real => true
  | .bool | .int | .bv _ | .array _ _ | .usort _ | .seq _ | .char | .regLan | .dt _ => false

@[expose] public def isNumeric : SmtSort → Bool
  | .int | .real => true
  | .bool | .bv _ | .array _ _ | .usort _ | .seq _ | .char | .regLan | .dt _ => false

@[expose] public def isBv : SmtSort → Bool
  | .bv _ => true
  | .bool | .int | .real | .array _ _ | .usort _ | .seq _ | .char | .regLan | .dt _ => false

@[expose] public def isArray : SmtSort → Bool
  | .array _ _ => true
  | .bool | .int | .real | .bv _ | .usort _ | .seq _ | .char | .regLan | .dt _ => false

@[expose] public def isUsort : SmtSort → Bool
  | .usort _ => true
  | .bool | .int | .real | .bv _ | .array _ _ | .seq _ | .char | .regLan | .dt _ => false

@[expose] public def isSeq : SmtSort → Bool
  | .seq _ => true
  | .bool | .int | .real | .bv _ | .array _ _ | .usort _ | .char | .regLan | .dt _ => false

@[expose] public def isString : SmtSort → Bool
  | .seq e => e.isChar
  | .bool | .int | .real | .bv _ | .array _ _ | .usort _ | .char | .regLan | .dt _ => false

@[expose] public def isRegLan : SmtSort → Bool
  | .regLan => true
  | .bool | .int | .real | .bv _ | .array _ _ | .usort _ | .seq _ | .char | .dt _ => false

@[expose] public def isDt : SmtSort → Bool
  | .dt _ => true
  | .bool | .int | .real | .bv _ | .array _ _ | .usort _ | .seq _ | .char | .regLan => false

@[expose] public def bvWidth? : SmtSort → Option Nat
  | .bv w => some w
  | .bool | .int | .real | .array _ _ | .usort _ | .seq _ | .char | .regLan | .dt _ => none

@[expose] public def arrayParts? : SmtSort → Option (SmtSort × SmtSort)
  | .array i e => some (i, e)
  | .bool | .int | .real | .bv _ | .usort _ | .seq _ | .char | .regLan | .dt _ => none

@[expose] public def seqElem? : SmtSort → Option SmtSort
  | .seq e => some e
  | .bool | .int | .real | .bv _ | .array _ _ | .usort _ | .char | .regLan | .dt _ => none

end SmtSort

/-- Signature of a declared first-order function or constant symbol (`FUN`). -/
public structure FunSig where
  /-- Argument sorts in positional order (`[]` for a constant). -/
  args : List SmtSort
  /-- Result sort. -/
  ret : SmtSort
  deriving DecidableEq, Repr, Hashable

public instance : Inhabited FunSig := ⟨{ args := [], ret := .bool }⟩

namespace FunSig

/-- Arity (number of arguments) of the symbol. -/
@[expose] public def arity (f : FunSig) : Nat := f.args.length

/-- Nullary constant signature of sort `s`. -/
@[expose] public def const (s : SmtSort) : FunSig := { args := [], ret := s }

/-- Unary function signature `a → r`. -/
@[expose] public def unary (a r : SmtSort) : FunSig := { args := [a], ret := r }

/-- Binary function signature `a → b → r`. -/
@[expose] public def binary (a b r : SmtSort) : FunSig := { args := [a, b], ret := r }

/-- Well-formedness of a function signature (all argument and return sorts are well-formed). -/
@[expose] public def wf (f : FunSig) : Prop :=
  (∀ s ∈ f.args, s.wf) ∧ f.ret.wf

/-- Computable Boolean check for `FunSig.wf`. -/
@[expose] public def wfB (f : FunSig) : Bool :=
  f.args.all SmtSort.wfB && f.ret.wfB

public theorem wfB_iff_wf (f : FunSig) : f.wfB = true ↔ f.wf := by
  simp [wfB, wf, List.all_eq_true, SmtSort.wfB_iff_wf]

end FunSig

/-- Problem signature: declared uninterpreted sorts, datatype sorts, and `FUN` symbols. -/
public structure Sig where
  /-- Number of declared uninterpreted sort ordinals (`0 .. usorts - 1`). -/
  usorts : Nat := 0
  /-- Number of declared datatype sort ordinals (`0 .. dts - 1`; `0` before Phase 3). -/
  dts : Nat := 0
  /-- Declared first-order function/constant signatures indexed by symbol id. -/
  funs : List FunSig := []
  deriving DecidableEq, Repr, Hashable

public instance : Inhabited Sig := ⟨{}⟩

namespace Sig

/-- The empty signature (no uninterpreted sorts, datatypes, or function symbols). -/
@[expose] public def empty : Sig := {}

/-- Number of declared function symbols. -/
@[expose] public def funCount (sig : Sig) : Nat := sig.funs.length

/-- Look up the signature of symbol `id`, if in bounds. -/
@[expose] public def funSig? (sig : Sig) (id : Nat) : Option FunSig := sig.funs[id]?

/-- True when every uninterpreted/datatype ordinal referenced in `s` is declared in `sig`. -/
@[expose] public def sortInScope (sig : Sig) : SmtSort → Prop
  | .bool      => True
  | .int       => True
  | .real      => True
  | .bv _      => True
  | .array i e => sig.sortInScope i ∧ sig.sortInScope e
  | .usort id  => id < sig.usorts
  | .seq e     => sig.sortInScope e
  | .char      => True
  | .regLan    => True
  | .dt id     => id < sig.dts

/-- Computable Boolean check for `Sig.sortInScope`. -/
@[expose] public def sortInScopeB (sig : Sig) : SmtSort → Bool
  | .bool      => true
  | .int       => true
  | .real      => true
  | .bv _      => true
  | .array i e => sig.sortInScopeB i && sig.sortInScopeB e
  | .usort id  => decide (id < sig.usorts)
  | .seq e     => sig.sortInScopeB e
  | .char      => true
  | .regLan    => true
  | .dt id     => decide (id < sig.dts)

public theorem sortInScopeB_iff (sig : Sig) :
    ∀ s : SmtSort, sig.sortInScopeB s = true ↔ sig.sortInScope s
  | .bool      => by simp [sortInScopeB, sortInScope]
  | .int       => by simp [sortInScopeB, sortInScope]
  | .real      => by simp [sortInScopeB, sortInScope]
  | .bv _      => by simp [sortInScopeB, sortInScope]
  | .array i e => by
      simp [sortInScopeB, sortInScope, sortInScopeB_iff sig i, sortInScopeB_iff sig e]
  | .usort _   => by simp [sortInScopeB, sortInScope]
  | .seq e     => by simp [sortInScopeB, sortInScope, sortInScopeB_iff sig e]
  | .char      => by simp [sortInScopeB, sortInScope]
  | .regLan    => by simp [sortInScopeB, sortInScope]
  | .dt _      => by simp [sortInScopeB, sortInScope]

/-- A signature is well-formed when every declared function uses well-formed, in-scope sorts. -/
@[expose] public def wf (sig : Sig) : Prop :=
  ∀ f ∈ sig.funs, f.wf ∧ (∀ s ∈ f.args, sig.sortInScope s) ∧ sig.sortInScope f.ret

/-- Computable Boolean check for `Sig.wf`. -/
@[expose] public def wfB (sig : Sig) : Bool :=
  sig.funs.all fun f => f.wfB && f.args.all sig.sortInScopeB && sig.sortInScopeB f.ret

public theorem wfB_iff_wf (sig : Sig) : sig.wfB = true ↔ sig.wf := by
  simp [wfB, wf, List.all_eq_true, FunSig.wfB_iff_wf, sortInScopeB_iff, and_assoc]

end Sig

end LeanQbe.T.Examples.Cpc.SmtLib2
