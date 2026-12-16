/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.RArray
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
import Init.Omega
meta import Lean.Elab.Term

/-!
# Kernel-Fast `CPC1` Core Definitions (`Cpc.Wire.KModelCore`)

Core `@[expose]` definitions for `Cpc.Wire.KModel` (`BinTrie`, `dacFoldK`, `KModel`,
`fitsK`, `romSliceK`, and `evalNodesK`), separated from theorems cleanly:
1. `BinTrie`: persistent radix-2 map with `BinTrie.rec`-based `getK` (zero `brecOn` overhead) and
   `Nat.rec`/`Bool.rec`-based `setK`.
2. `dacFoldK` & `dacFoldRightK`: divide-and-conquer `Nat.land`/`Nat.shiftRight` bit-stream walkers
   that slice multi-megabyte `Nat` literals in `O(N log N)` GMP limb work instead of `O(N^2)`
   sequential shifting, proved equal to sequential `seqFoldK` / `seqFoldRightK`.
3. `KModel`, `ValK`, `fitsK`, `romSliceK`, and `evalNodesK` using `Nat.rec`, `Bool.rec`,
   `Nat.shiftRight`, `Nat.land`, `Nat.beq`, and `BinTrie` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2

universe u

@[expose] public section

export LeanQbe.T.Native (SizedBytes)

/-! ## 1. Kernel-Fast Bit, Branch, and Persistent `BinTrie` Primitives -/

/-- Kernel-fast conditional (`Bool.casesOn` = `Bool.rec onFalse onTrue c`), both computable at
runtime and definitionally `Bool.rec` in the Lean kernel. -/
def condK {α : Sort u} (c : Bool) (onTrue onFalse : α) : α :=
  Bool.casesOn (motive := fun _ => α) c onFalse onTrue

/-- Kernel-fast `Bool` conjunction via `Bool.rec`. -/
def andK (a b : Bool) : Bool :=
  condK a b false

/-- Kernel-fast `Bool` negation via `Bool.rec`. -/
def notK (a : Bool) : Bool :=
  condK a false true

/-- Kernel-fast `a ≤ b` on `Nat` (`a - b == 0`). -/
@[reducible] def natLeK (a b : Nat) : Bool :=
  Nat.beq (Nat.sub a b) 0

/-- Kernel-fast `a < b` on `Nat` (`(a + 1) - b == 0`). -/
@[reducible] def natLtK (a b : Nat) : Bool :=
  Nat.beq (Nat.sub (Nat.add a 1) b) 0

abbrev w8 (s : Nat) : Nat := Nat.land s 255
abbrev w16 (s : Nat) : Nat := Nat.land s 65535
abbrev w32 (s : Nat) : Nat := Nat.land s 4294967295
def mask128K : Nat := 340282366920938463463374607431768211455
def mask512K : Nat :=
  let m256 := Nat.mul mask128K (Nat.add mask128K 2); Nat.mul m256 (Nat.add m256 2)
abbrev align8K (n : Nat) : Nat := Nat.mul 8 (Nat.shiftRight (Nat.add n 7) 3)

-- Zero-`Const` `Bool.rec` elaborators used on the `evalNodesK` hot path (zero quotation bloat):
private meta def stripStxInfo : Lean.Syntax → Lean.Syntax
  | .node _ k as => .node .none k (as.map stripStxInfo)
  | .atom _ v => .atom .none v
  | .ident _ r v p => .ident .none r v p
  | .missing => .missing

private meta def fmtTermStx (s : Lean.Syntax) : Lean.Elab.TermElabM String := do
  if let some raw := s.reprint then return "(" ++ raw.trimAscii.toString ++ ")"
  return "(" ++ (← Lean.PrettyPrinter.ppTerm ⟨s⟩).pretty ++ ")"

private meta def mkBoolRec (ty f t c : Lean.Expr) : Lean.Elab.TermElabM Lean.Expr := do
  let mot := Lean.mkLambda `_ .default (Lean.mkConst ``Bool) ty
  Lean.Meta.mkAppOptM ``Bool.rec #[some mot, some f, some t, some c]

private meta def mkMuxBExpr (ty x : Lean.Expr) :
    Nat → Array Lean.Syntax → Lean.Elab.TermElabM Lean.Expr
  | 0, bs => Lean.Elab.Term.elabTerm bs[0]! (some ty)
  | k + 1, bs => do
    let half := bs.size / 2
    let bit := Lean.mkNatLit (1 <<< k)
    let cond := Lean.mkApp2 (Lean.mkConst ``Nat.beq)
      (Lean.mkApp2 (Lean.mkConst ``Nat.land) x bit) (Lean.mkNatLit 0)
    let t ← mkMuxBExpr ty x k (bs.extract 0 half)
    let f ← mkMuxBExpr ty x k (bs.extract half bs.size)
    mkBoolRec ty f t cond

local syntax (name := kmIfB) "ifB " term " then " term " else " term : term
local syntax (name := kmAndB) "andB " term:max ppSpace term:max : term
local syntax (name := kmMux8B) "mux8B " term:max (ppSpace colGt term:max)+ : term
local syntax (name := kmMux16B) "mux16B " term:max (ppSpace colGt term:max)+ : term

@[local term_elab kmIfB] private meta def elabKmIfB : Lean.Elab.Term.TermElab := fun s e? => do
  let ty ← match e? with | some t => pure t | none => Lean.Meta.mkFreshTypeMVar
  let c ← Lean.Elab.Term.elabTerm s[1] (some (Lean.mkConst ``Bool))
  let t ← Lean.Elab.Term.elabTerm s[3] (some ty)
  let f ← Lean.Elab.Term.elabTerm s[5] (some ty)
  mkBoolRec ty f t c

@[local term_elab kmAndB] private meta def elabKmAndB : Lean.Elab.Term.TermElab := fun s _ => do
  let bTy := Lean.mkConst ``Bool
  let a ← Lean.Elab.Term.elabTerm s[1] (some bTy)
  let b ← Lean.Elab.Term.elabTerm s[2] (some bTy)
  mkBoolRec bTy (Lean.mkConst ``Bool.false) b a

@[local term_elab kmMux8B] private meta def elabKmMux8B : Lean.Elab.Term.TermElab := fun s e? => do
  let bs := s[2].getArgs
  if bs.size != 8 then throwError "mux8B expects 8 arms"
  let ty ← match e? with | some t => pure t | none => Lean.Meta.mkFreshTypeMVar
  mkMuxBExpr ty (← Lean.Elab.Term.elabTerm s[1] (some (Lean.mkConst ``Nat))) 3 bs

@[local term_elab kmMux16B]
private meta def elabKmMux16B : Lean.Elab.Term.TermElab := fun s e? => do
  let bs := s[2].getArgs
  if bs.size != 16 then throwError "mux16B expects 16 arms"
  let ty ← match e? with | some t => pure t | none => Lean.Meta.mkFreshTypeMVar
  mkMuxBExpr ty (← Lean.Elab.Term.elabTerm s[1] (some (Lean.mkConst ``Nat))) 4 bs

def mux4K {α : Sort u} (x : Nat) (b0 b1 b2 b3 : α) : α :=
  condK (Nat.beq (Nat.land x 2) 0)
    (condK (Nat.beq (Nat.land x 1) 0) b0 b1) (condK (Nat.beq (Nat.land x 1) 0) b2 b3)

def mux8K {α : Sort u} (x : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : α) : α :=
  condK (Nat.beq (Nat.land x 4) 0) (mux4K x b0 b1 b2 b3) (mux4K x b4 b5 b6 b7)

def mux16K {α : Sort u} (x : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : α) : α :=
  condK (Nat.beq (Nat.land x 8) 0)
    (mux8K x b0 b1 b2 b3 b4 b5 b6 b7) (mux8K x b8 b9 b10 b11 b12 b13 b14 b15)

/-- Persistent radix-2 map indexed by `Nat` via LSB-first bit decomposition. -/
inductive BinTrie (α : Type u) where
  | empty : BinTrie α
  | node : α → BinTrie α → BinTrie α → BinTrie α

/-- Look up index `i` in `BinTrie` using `BinTrie.rec` directly (zero `brecOn` overhead!). -/
noncomputable def BinTrie.getK {α : Type u} (dflt : α) (t : BinTrie α) (i : Nat) : α :=
  BinTrie.rec (motive := fun _ => Nat → α) (fun _ => dflt)
    (fun w _ _ ihL ihR j =>
      Bool.rec (Bool.rec (ihR (Nat.shiftRight j 1)) (ihL (Nat.shiftRight j 1))
        (Nat.beq (Nat.land j 1) 0)) w (Nat.beq j 0)) t i

/-- Depth-bounded insertion into `BinTrie` (`Nat.rec` + `BinTrie.casesOn` + `Bool.rec`). -/
noncomputable def BinTrie.setAuxK {α : Type u} (dflt v : α)
    (d : Nat) : Nat → BinTrie α → BinTrie α :=
  Nat.rec (motive := fun _ => Nat → BinTrie α → BinTrie α) (fun _ t => t)
    (fun _ ih i t =>
      BinTrie.casesOn (motive := fun _ => BinTrie α) t
        (Bool.rec (Bool.rec (.node dflt .empty (ih (Nat.shiftRight i 1) .empty))
          (.node dflt (ih (Nat.shiftRight i 1) .empty) .empty) (Nat.beq (Nat.land i 1) 0))
          (.node v .empty .empty) (Nat.beq i 0))
        (fun w l r =>
          Bool.rec (Bool.rec (.node w l (ih (Nat.shiftRight i 1) r))
            (.node w (ih (Nat.shiftRight i 1) l) r) (Nat.beq (Nat.land i 1) 0))
            (.node v l r) (Nat.beq i 0))) d

/-- Insert `v` at any `u32` index `i < 2^32` in `BinTrie`. -/
noncomputable def BinTrie.setK {α : Type u} (dflt v : α) (i : Nat) (t : BinTrie α) : BinTrie α :=
  BinTrie.setAuxK dflt v 33 i t

/-! ## 2. `O(N log N)` Divide-and-Conquer Bit-Stream Walkers (`dacFoldK`, `dacFoldRightK`) -/

/-- Sequential left-to-right reference fold over `n` `elemBits`-bit chunks starting at `idx`. -/
def seqFoldK {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits baseMask : Nat)
    (n : Nat) : Nat → Nat → σ → σ :=
  Nat.rec (motive := fun _ => Nat → Nat → σ → σ)
    (fun _ _ st => st)
    (fun _ ih idx s st =>
      ih (Nat.add idx 1) (Nat.shiftRight s elemBits) (step idx (Nat.land s baseMask) st))
    n

/-- Divide-and-conquer worker folding `rem ≤ 2^(d)` chunks of `elemBits` bits left-to-right.
At level `k + 1`, `halfCnt = 2^k`, `halfBits = elemBits * 2^k`, `halfMask = 2^halfBits - 1`. -/
def dacRunK {σ : Type u} (step : Nat → Nat → σ → σ) (baseMask : Nat) (d : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → σ → σ :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → σ → σ)
    (fun rem idx s _cnt _bits _mask st =>
      condK (Nat.beq rem 0) st (step idx (Nat.land s baseMask) st))
    (fun _ ih rem idx s halfCnt halfBits halfMask st =>
      condK (Nat.beq rem 0) st
        (let nextCnt  := Nat.shiftRight halfCnt 1
         let nextBits := Nat.shiftRight halfBits 1
         let nextMask := Nat.shiftRight halfMask nextBits
         condK (natLeK rem halfCnt)
           (ih rem idx (Nat.land s halfMask) nextCnt nextBits nextMask st)
           (let loS := Nat.land s halfMask
            let hiS := Nat.shiftRight s halfBits
            let st1 := ih halfCnt idx loS nextCnt nextBits nextMask st
            ih (Nat.sub rem halfCnt) (Nat.add idx halfCnt) hiS nextCnt nextBits nextMask st1)))
    d

/-- Top-level level-finder for `dacFoldK` (`m' = m * (m + 2) = 2^(2B) - 1`). -/
def dacTopAuxK {σ : Type u} (step : Nat → Nat → σ → σ) (baseMask : Nat) (remLvl : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → σ → σ :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → σ → σ)
    (fun curD n s cnt bits mask st =>
      dacRunK step baseMask curD n 0 s cnt bits mask st)
    (fun _ ih curD n s cnt bits mask st =>
      let cap := Nat.add cnt cnt
      condK (natLeK n cap)
        (dacRunK step baseMask curD n 0 s cnt bits mask st)
        (ih (Nat.add curD 1) n s cap (Nat.add bits bits)
          (Nat.mul mask (Nat.add mask 2)) st))
    remLvl

/-- Fold `n` (`< 2^33`) `elemBits`-bit chunks of `s` left-to-right in `O(n log n)` limb work. -/
def dacFoldK {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits baseMask : Nat)
    (n s : Nat) (st : σ) : σ :=
  condK (Nat.beq n 0) st
    (dacTopAuxK step baseMask 32 1 n s 1 elemBits baseMask st)

/-- Sequential right-to-left reference fold over `n` `elemBits`-bit chunks starting at `idx`. -/
def seqFoldRightK {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits baseMask : Nat)
    (n : Nat) : Nat → Nat → σ → σ :=
  Nat.rec (motive := fun _ => Nat → Nat → σ → σ)
    (fun _ _ st => st)
    (fun _ ih idx s st =>
      step idx (Nat.land s baseMask) (ih (Nat.add idx 1) (Nat.shiftRight s elemBits) st))
    n

/-- Divide-and-conquer worker folding `rem ≤ 2^d` chunks right-to-left (upper half first!). -/
def dacRunRightK {σ : Type u} (step : Nat → Nat → σ → σ) (baseMask : Nat) (d : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → σ → σ :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → σ → σ)
    (fun rem idx s _cnt _bits _mask st =>
      condK (Nat.beq rem 0) st (step idx (Nat.land s baseMask) st))
    (fun _ ih rem idx s halfCnt halfBits halfMask st =>
      condK (Nat.beq rem 0) st
        (let nextCnt  := Nat.shiftRight halfCnt 1
         let nextBits := Nat.shiftRight halfBits 1
         let nextMask := Nat.shiftRight halfMask nextBits
         condK (natLeK rem halfCnt)
           (ih rem idx (Nat.land s halfMask) nextCnt nextBits nextMask st)
           (let loS := Nat.land s halfMask
            let hiS := Nat.shiftRight s halfBits
            let stHi := ih (Nat.sub rem halfCnt) (Nat.add idx halfCnt)
              hiS nextCnt nextBits nextMask st
            ih halfCnt idx loS nextCnt nextBits nextMask stHi)))
    d

/-- Top-level level-finder for `dacFoldRightK`. -/
def dacTopRightAuxK {σ : Type u} (step : Nat → Nat → σ → σ) (baseMask : Nat) (remLvl : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → σ → σ :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → σ → σ)
    (fun curD n s cnt bits mask st =>
      dacRunRightK step baseMask curD n 0 s cnt bits mask st)
    (fun _ ih curD n s cnt bits mask st =>
      let cap := Nat.add cnt cnt
      condK (natLeK n cap)
        (dacRunRightK step baseMask curD n 0 s cnt bits mask st)
        (ih (Nat.add curD 1) n s cap (Nat.add bits bits)
          (Nat.mul mask (Nat.add mask 2)) st))
    remLvl

/-- Fold `n` (`< 2^33`) `elemBits`-bit chunks of `s` right-to-left in `O(n log n)` limb work. -/
def dacFoldRightK {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits baseMask : Nat)
    (n s : Nat) (st : σ) : σ :=
  condK (Nat.beq n 0) st
    (dacTopRightAuxK step baseMask 32 1 n s 1 elemBits baseMask st)

/-! ## 3. `PROB` Header Readers, Section Byte Offsets, and `romSliceK` -/

/-- Extract the 64-byte (`512`-bit) `PROB` header in `O(1)` (`8` GMP limbs) without shifting the
entire `prob` literal. -/
abbrev probHdrBitsK (prob : Nat) : Nat :=
  Nat.land prob mask512K

/-- Read header word `k` (`0 ≤ k < 16`) from a 512-bit header slice. -/
abbrev hdrWordK (hdr : Nat) (k : Nat) : Nat :=
  w32 (Nat.shiftRight hdr (Nat.mul 32 k))

abbrev probBytesK (prob : Nat) : Nat := hdrWordK (probHdrBitsK prob) 10

/-- Section byte offsets computed from a 512-bit `PROB` header slice (matches `ProbHeader.layout`
identically). -/
def symOffBytesOfHdrK (hdr : Nat) : Nat :=
  align8K (Nat.add 64 (Nat.mul (hdrWordK hdr 2) 16))

def nodeOffBytesOfHdrK (hdr : Nat) : Nat :=
  align8K (Nat.add (symOffBytesOfHdrK hdr) (Nat.mul (hdrWordK hdr 3) 16))

def poolOffBytesOfHdrK (hdr : Nat) : Nat :=
  align8K (Nat.add (nodeOffBytesOfHdrK hdr) (Nat.mul (hdrWordK hdr 4) 16))

def litOffBytesOfHdrK (hdr : Nat) : Nat :=
  align8K (Nat.add (poolOffBytesOfHdrK hdr) (Nat.mul (hdrWordK hdr 5) 4))

def assertOffBytesOfHdrK (hdr : Nat) : Nat :=
  align8K (Nat.add (litOffBytesOfHdrK hdr) (Nat.mul (hdrWordK hdr 6) 8))

def lemmaOffBytesOfHdrK (hdr : Nat) : Nat :=
  align8K (Nat.add (assertOffBytesOfHdrK hdr) (Nat.mul (hdrWordK hdr 7) 4))

def dtOffBytesOfHdrK (hdr : Nat) : Nat :=
  align8K (Nat.add (lemmaOffBytesOfHdrK hdr) (Nat.mul (hdrWordK hdr 8) 4))

def totalOffBytesOfHdrK (hdr : Nat) : Nat :=
  align8K (Nat.add (dtOffBytesOfHdrK hdr) (Nat.mul (hdrWordK hdr 9) 4))

/-- Kernel-fast `ROM` tail extraction from `in0.n`: shifting `in0 = PROB ‖ ROM` right by
`8 * probBytes` bits drops `PROB` and leaves `encodeBytes rom` (`= romPin.n`, preserving the
length sentinel bit!). -/
def romSliceK (in0n : Nat) : Nat :=
  Nat.shiftRight in0n (Nat.mul 8 (probBytesK in0n))

/-! ## 4. `KModel`, `ValK`, `toModel` / `ofModel`, and Computable `fitsK` -/

/-- Structural `Bool` equality on `SmtSort` (`Nat.beq` on widths/ordinals). -/
def smtSortBeq : SmtSort → SmtSort → Bool
  | .bool, .bool => true
  | .int, .int => true
  | .real, .real => true
  | .bv w1, .bv w2 => Nat.beq w1 w2
  | .array i1 e1, .array i2 e2 => andK (smtSortBeq i1 i2) (smtSortBeq e1 e2)
  | .usort u1, .usort u2 => Nat.beq u1 u2
  | .seq e1, .seq e2 => smtSortBeq e1 e2
  | .char, .char => true
  | .regLan, .regLan => true
  | .dt d1, .dt d2 => Nat.beq d1 d2
  | _, _ => false

/-- Curried first-order `FUN` symbol interpretation entry inside `KModel`. -/
structure KSymEntry (R : Type) (U D : Nat → Type) where
  dom    : List SmtSort
  ret    : SmtSort
  interp : FunVal R U D dom ret

/-- Kernel-fast `CPC1` model (`Type 1`): packages the theory carriers/division-by-zero functions
together with `O(log k)` `Lean.RArray` lookup tables for `PROB.SORT` and `PROB.SYM`. -/
structure KModel : Type 1 where
  R         : Type
  realField : RealField R
  U         : Nat → Type
  uNonempty : ∀ id, Nonempty (U id)
  D         : Nat → Type
  dNonempty : ∀ id, Nonempty (D id)
  divZ      : Int → Int
  modZ      : Int → Int
  divR      : R → R
  sorts     : Lean.RArray SmtSort
  syms      : Lean.RArray (KSymEntry R U D)

/-- Sort-indexed semantic domain `ValK M prob s` for `SortId` `s` in `M` (resolves sorts via
`M.sorts.get s` in `O(log n_sorts)` kernel steps, independent of `prob` size). -/
abbrev ValK (M : KModel) (_prob : Nat) (s : Nat) : Type :=
  Value M.R M.U M.D (M.sorts.get s)

/-- Underlying `TheoryModel` of `M : KModel`. -/
abbrev KModel.toTheoryModel (M : KModel) : TheoryModel :=
  { R := M.R, realField := M.realField, U := M.U, uNonempty := M.uNonempty,
    D := M.D, dNonempty := M.dNonempty, divZ := M.divZ, modZ := M.modZ, divR := M.divR }

/-- Structural (`Nat.rec`) worker building a balanced `Lean.RArray α` on `[lo, hi)`. -/
def rarrayBuildK {α : Type u} (arr : Array α) (dflt : α) : Nat → Nat → Nat → Lean.RArray α
  | 0, lo, _ => .leaf ((arr[lo]?).getD dflt)
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then .leaf ((arr[lo]?).getD dflt)
    else
      let mid := (lo + hi) / 2
      .branch mid (rarrayBuildK arr dflt fuel lo mid) (rarrayBuildK arr dflt fuel mid hi)

/-- Build a balanced `Lean.RArray α` from `arr` (falling back to `.leaf dflt` when empty). -/
def rarrayOfArrayD {α : Type u} (arr : Array α) (dflt : α) : Lean.RArray α :=
  if arr.size == 0 then .leaf dflt else rarrayBuildK arr dflt arr.size 0 arr.size

/-- Embed any `SmtLib2.Model p.sig` for `p : Prob` into a `KModel`. -/
def KModel.ofModel (p : Prob) (M₀ : Model p.sig) : KModel :=
  let dummySym : KSymEntry M₀.R M₀.U M₀.D := ⟨[], .bool, True⟩
  let symList : List (KSymEntry M₀.R M₀.U M₀.D) :=
    (List.range p.sig.funs.length).map fun i =>
      if h : i < p.sig.funs.length then
        ⟨(p.sig.funs.get ⟨i, h⟩).args, (p.sig.funs.get ⟨i, h⟩).ret, M₀.sym ⟨i, h⟩⟩
      else dummySym
  { R := M₀.R, realField := M₀.realField, U := M₀.U, uNonempty := M₀.uNonempty,
    D := M₀.D, dNonempty := M₀.dNonempty, divZ := M₀.divZ, modZ := M₀.modZ, divR := M₀.divR,
    sorts := rarrayOfArrayD p.resolvedSorts .bool, syms := rarrayOfArrayD symList.toArray dummySym }

/-- Canonical `Rat`-backed default `KModel` for a known sort/symbol table. -/
noncomputable def KModel.ratDefault (sorts : Array SmtSort) (funs : Array FunSig) : KModel :=
  let dummySym : KSymEntry Rat (fun _ => PUnit) (fun _ => PUnit) := ⟨[], .bool, True⟩
  let symArr := funs.map fun fs =>
    let v := @Value.defaultOf Rat instRealFieldRat (fun _ => PUnit) (fun _ => PUnit)
      (fun _ => PUnit.unit) (fun _ => PUnit.unit) fs.ret
    (⟨fs.args, fs.ret, FunVal.const fs.args v⟩ : KSymEntry Rat (fun _ => PUnit) (fun _ => PUnit))
  { R := Rat, realField := instRealFieldRat,
    U := fun _ => PUnit, uNonempty := fun _ => ⟨PUnit.unit⟩,
    D := fun _ => PUnit, dNonempty := fun _ => ⟨PUnit.unit⟩,
    divZ := fun _ => 0, modZ := fun _ => 0, divR := fun _ => 0,
    sorts := rarrayOfArrayD sorts .bool, syms := rarrayOfArrayD symArr dummySym }

/-- Validate one 128-bit `PROB.SORT[idx]` record against `M.sorts.get idx`. -/
def checkSortRecFitK (M : KModel) (idx rec128 : Nat) (ok : Bool) : Bool :=
  condK ok
    (let self := w32 rec128
     let kind := w32 (Nat.shiftRight rec128 32)
     let a    := w32 (Nat.shiftRight rec128 64)
     let b    := w32 (Nat.shiftRight rec128 96)
     let target := M.sorts.get idx
     andK (Nat.beq self idx)
       (condK (Nat.beq (Nat.shiftRight kind 3) 0)
         (mux8K kind
           -- 0: bool
           (andK (andK (Nat.beq a 0) (Nat.beq b 0)) (smtSortBeq target .bool))
           -- 1: int
           (andK (andK (Nat.beq a 0) (Nat.beq b 0)) (smtSortBeq target .int))
           -- 2: real
           (andK (andK (Nat.beq a 0) (Nat.beq b 0)) (smtSortBeq target .real))
           -- 3: bv(a)
           (andK (andK (natLeK 1 a) (natLtK a 268435456))
             (andK (Nat.beq b 0) (smtSortBeq target (.bv a))))
           -- 4: array(a, b)
           (andK (andK (natLtK a idx) (natLtK b idx))
             (smtSortBeq target (.array (M.sorts.get a) (M.sorts.get b))))
           -- 5: usort(a)
           (andK (Nat.beq b 0) (smtSortBeq target (.usort a)))
           -- 6: seq(a)
           (andK (andK (natLtK a idx) (Nat.beq b 0))
             (smtSortBeq target (.seq (M.sorts.get a))))
           -- 7: char
           (andK (andK (Nat.beq a 0) (Nat.beq b 0)) (smtSortBeq target .char)))
         false))
    false

/-- Check that `arity` `u32` `SortId`s in `poolStream` at word offset `off` match `dom`. -/
def checkSymArgSortsFitK (M : KModel) (nSorts poolStream : Nat)
    (arity : Nat) : Nat → List SmtSort → Bool :=
  Nat.rec (motive := fun _ => Nat → List SmtSort → Bool)
    (fun _ dom => match dom with | [] => true | _ :: _ => false)
    (fun _ ih off dom =>
      match dom with
      | [] => false
      | s :: ss =>
        let sid := w32 (Nat.shiftRight poolStream (Nat.mul 32 off))
        andK (natLtK sid nSorts)
          (andK (smtSortBeq s (M.sorts.get sid)) (ih (Nat.add off 1) ss)))
    arity

/-- Validate one 128-bit `PROB.SYM[idx]` record against `M.syms.get idx` (`kind == .funSym`). -/
def checkSymRecFitK (M : KModel) (nSorts nPool poolStream : Nat)
    (idx rec128 : Nat) (ok : Bool) : Bool :=
  condK ok
    (let self       := w32 rec128
     let w1         := w32 (Nat.shiftRight rec128 32)
     let kind       := w8 w1
     let arity      := Nat.shiftRight w1 8
     let retSort    := w32 (Nat.shiftRight rec128 64)
     let argPoolOff := w32 (Nat.shiftRight rec128 96)
     let fe         := M.syms.get idx
     andK (Nat.beq self idx)
       (andK (Nat.beq kind 0)
         (andK (natLtK arity 16777216)
           (andK (natLtK retSort nSorts)
             (andK (smtSortBeq fe.ret (M.sorts.get retSort))
               (andK (natLeK (Nat.add argPoolOff arity) nPool)
                 (checkSymArgSortsFitK M nSorts poolStream arity argPoolOff fe.dom)))))))
    false

/-- Computable Ruling 2 `Wire.fitsK`: checks that `prob` has a valid `PROB` header (with
`nDt == 0`) and that `M.sorts` and `M.syms` agree with `PROB.SORT` and `PROB.SYM`. -/
def fitsK (M : KModel) (prob : Nat) : Bool :=
  let hdr := probHdrBitsK prob
  let hdrOk :=
    andK (Nat.beq (w32 hdr) 0x31435043)
      (andK (Nat.beq (hdrWordK hdr 1) 1)
        (andK (Nat.beq (hdrWordK hdr 9) 0)
          (andK (Nat.beq (hdrWordK hdr 10) (totalOffBytesOfHdrK hdr))
            (andK (Nat.beq (hdrWordK hdr 12) 0)
              (andK (Nat.beq (hdrWordK hdr 13) 0)
                (andK (Nat.beq (hdrWordK hdr 14) 0)
                  (Nat.beq (hdrWordK hdr 15) 0)))))))
  condK hdrOk
    (let nSorts := hdrWordK hdr 2
     let nSyms  := hdrWordK hdr 3
     let nPool  := hdrWordK hdr 5
     let sortStream := Nat.shiftRight prob 512
     let sortsOk := dacFoldK (checkSortRecFitK M) 128 mask128K nSorts sortStream true
     condK sortsOk
       (condK (Nat.beq nSyms 0) true
         (let symOffB := symOffBytesOfHdrK hdr
          let symStream := Nat.shiftRight prob (Nat.mul 8 symOffB)
          let poolStream :=
            condK (Nat.beq nPool 0) 0
              (Nat.shiftRight prob (Nat.mul 8 (poolOffBytesOfHdrK hdr)))
          dacFoldK (checkSymRecFitK M nSorts nPool poolStream) 128 mask128K nSyms symStream true))
       false)
    false

/-- Convert `M : KModel` to an `SmtLib2.Model p.sig` (Ruling 2 `M.toModel hd hfit`). -/
noncomputable def KModel.toModel (M : KModel) {b : SizedBytes} {p : Prob} {rom : List UInt8}
    (_hd : splitIn0 b.toList = some (p, rom)) (_hfit : fitsK M b.n = true) : Model p.sig where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun i =>
    let fe := M.syms.get i.1
    let fs := p.sig.funs.get i
    if h : fe.dom = fs.args ∧ fe.ret = fs.ret then
      h.2 ▸ h.1 ▸ fe.interp
    else
      FunVal.const fs.args
        (Classical.choice (@Value.nonempty M.R M.realField M.U M.D M.uNonempty M.dNonempty fs.ret))
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

/-! ## 5. Pre-Indexed `POOL`/`LIT` Tries, 16×16 Bit-Tree Operator Dispatch, & `evalNodesK` -/

/-- Build a `BinTrie Nat` of `n` `u32` words from `s` in `O(n log n)` kernel steps. -/
noncomputable def buildU32TrieK (n s : Nat) : BinTrie Nat :=
  dacFoldK (fun idx word tbl => BinTrie.setK 0 word idx tbl) 32 4294967295 n s .empty

/-- Build a `BinTrie Nat` of `n` `u64` limbs from `s` in `O(n log n)` kernel steps. -/
noncomputable def buildU64TrieK (n s : Nat) : BinTrie Nat :=
  dacFoldK (fun idx limb tbl => BinTrie.setK 0 limb idx tbl) 64 18446744073709551615 n s .empty

/-- Reconstruct a `Nat` from `cnt` little-endian `u64` limbs in `litTrie` starting at `off`. -/
noncomputable def limbsToNatK (litTrie : BinTrie Nat) (cnt : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun _ => 0)
    (fun _ ih off =>
      Nat.add (litTrie.getK 0 off)
        (Nat.mul (ih (Nat.add off 1)) 18446744073709551616))
    cnt

/-- True iff `cnt == 0` or the top limb `litTrie[off + cnt - 1]` is non-zero. -/
noncomputable def nonZeroTopLimbK (litTrie : BinTrie Nat) (off cnt : Nat) : Bool :=
  condK (Nat.beq cnt 0) true
    (notK (Nat.beq (litTrie.getK 0 (Nat.add off (Nat.sub cnt 1))) 0))

/-- Extract `cnt` `UInt64` limbs from `litTrie` starting at `off` (used for `realLit`/`strLit`). -/
noncomputable def extractLimbsK (litTrie : BinTrie Nat) (cnt : Nat) : Nat → List UInt64 :=
  Nat.rec (motive := fun _ => Nat → List UInt64)
    (fun _ => [])
    (fun _ ih off => UInt64.ofNat (litTrie.getK 0 off) :: ih (Nat.add off 1))
    cnt

/-- Extract a `Prop` from `(σ, Value R U D σ)` by `SmtSort.casesOn` (`rfl` on `.bool`!). -/
def valAsProp {R : Type} {U D : Nat → Type} : (σ : SmtSort) → Value R U D σ → Prop
  | .bool, P => P
  | _, _ => False

/-- Zero-`brecOn` structural sort equality certificate via `SmtSort.rec` + `Nat.beq`. -/
noncomputable def smtSortEq? (s1 s2 : SmtSort) : Option (PLift (s1 = s2)) :=
  SmtSort.rec (motive := fun a => ∀ b : SmtSort, Option (PLift (a = b)))
    (fun b => SmtSort.casesOn (motive := fun b => Option (PLift (.bool = b))) b (some (.up rfl))
      none none (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) none none
      (fun _ => none))
    (fun b => SmtSort.casesOn (motive := fun b => Option (PLift (.int = b))) b none
      (some (.up rfl)) none (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none)
      none none (fun _ => none))
    (fun b => SmtSort.casesOn (motive := fun b => Option (PLift (.real = b))) b none none
      (some (.up rfl)) (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) none none
      (fun _ => none))
    (fun w1 b => SmtSort.casesOn (motive := fun b => Option (PLift (.bv w1 = b))) b none none none
      (fun w2 => match h : Nat.beq w1 w2 with
        | true => some (.up (congrArg SmtSort.bv (Nat.eq_of_beq_eq_true h))) | false => none)
      (fun _ _ => none) (fun _ => none) (fun _ => none) none none (fun _ => none))
    (fun i1 e1 ihI ihE b => SmtSort.casesOn (motive := fun b => Option (PLift (.array i1 e1 = b))) b
      none none none (fun _ => none)
      (fun i2 e2 => match ihI i2, ihE e2 with
        | some (.up hi), some (.up he) => some (.up (hi ▸ he ▸ rfl)) | _, _ => none)
      (fun _ => none) (fun _ => none) none none (fun _ => none))
    (fun u1 b => SmtSort.casesOn (motive := fun b => Option (PLift (.usort u1 = b))) b
      none none none (fun _ => none) (fun _ _ => none)
      (fun u2 => match h : Nat.beq u1 u2 with
        | true => some (.up (congrArg SmtSort.usort (Nat.eq_of_beq_eq_true h))) | false => none)
      (fun _ => none) none none (fun _ => none))
    (fun e1 ihE b => SmtSort.casesOn (motive := fun b => Option (PLift (.seq e1 = b))) b
      none none none (fun _ => none) (fun _ _ => none) (fun _ => none)
      (fun e2 => match ihE e2 with
        | some (.up he) => some (.up (congrArg SmtSort.seq he)) | none => none)
      none none (fun _ => none))
    (fun b => SmtSort.casesOn (motive := fun b => Option (PLift (.char = b))) b none none none
      (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) (some (.up rfl)) none
      (fun _ => none))
    (fun b => SmtSort.casesOn (motive := fun b => Option (PLift (.regLan = b))) b none none none
      (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) none (some (.up rfl))
      (fun _ => none))
    (fun d1 b => SmtSort.casesOn (motive := fun b => Option (PLift (.dt d1 = b))) b none none none
      (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) none none
      (fun d2 => match h : Nat.beq d1 d2 with
        | true => some (.up (congrArg SmtSort.dt (Nat.eq_of_beq_eq_true h))) | false => none))
    s1 s2

/-- Cast `DynVal` to `Value R U D σ` via zero-`brecOn` `smtSortEq?`. -/
noncomputable def castDynToSort? {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (dv : DynVal R U D) : Option (Value R U D σ) :=
  Sigma.casesOn (motive := fun _ => Option (Value R U D σ)) dv
    (fun σ' v =>
      Option.rec none (fun p => PLift.casesOn p (fun h => some (h ▸ v))) (smtSortEq? σ' σ))

/-- Cast a list of `DynVal`s to uniform sort `σ` via `List.rec` (zero `List.brecOn`!). -/
noncomputable def castDynListFast? {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (dvs : List (DynVal R U D)) : Option (List (Value R U D σ)) :=
  List.rec (motive := fun _ => Option (List (Value R U D σ)))
    (some [])
    (fun dv _ ih =>
      Option.rec none (fun x => Option.rec none (fun xs => some (x :: xs)) ih)
        (castDynToSort? σ dv))
    dvs

/-- Cast a list of `DynVal`s to `ArgsVal` via `List.rec` (zero `List.brecOn`!). -/
noncomputable def castDynArgsFast? {R : Type} {U D : Nat → Type}
    (dom : List SmtSort) (dvs : List (DynVal R U D)) : Option (ArgsVal R U D dom) :=
  List.rec
    (motive := fun d => List (DynVal R U D) → Option (ArgsVal R U D d))
    (fun xs => List.casesOn (motive := fun _ => Option (ArgsVal R U D [])) xs
      (some .nil) (fun _ _ => none))
    (fun σ σs ih xs =>
      List.casesOn (motive := fun _ => Option (ArgsVal R U D (σ :: σs))) xs
        none
        (fun dv rest =>
          Option.rec none
            (fun x => Option.rec none (fun tail => some (.cons x tail)) (ih rest))
            (castDynToSort? σ dv)))
    dom dvs

/-- Left fold via raw `List.rec` (avoids `List.foldl`'s `List.brecOn` overhead in the kernel). -/
noncomputable def foldlK {α : Type} (op : α → α → α) (xs : List α) (acc : α) : α :=
  List.rec (motive := fun _ => α → α) (fun a => a) (fun x _ ih a => ih (op a x)) xs acc

/-- Kernel-reducible (`List.rec`) left-associative non-empty fold matching `Wire.foldLeft1`. -/
noncomputable def foldLeft1K {α : Type} (op : α → α → α) (unit : α) (xs : List α) : α :=
  List.casesOn (motive := fun _ => α) xs unit (fun x rest => foldlK op rest x)

/-- Evaluate `opCode` (`0x00..0x1F`: Core `Bool`, `=`, `distinct`, `ite`) via raw `Bool.rec`. -/
noncomputable def evalBlock0K (tm₀ : TheoryModel) (lo : Nat)
    (vals₀ : List (DynVal tm₀.R tm₀.U tm₀.D)) : Option (DynVal tm₀.R tm₀.U tm₀.D) :=
  ((mux16B lo
    (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => some ⟨.bool, True⟩)
    (fun _ _ => some ⟨.bool, False⟩)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ v => match castDynListFast? .bool v with
      | some [P] => some ⟨.bool, Ops.Core.smtNot P⟩ | _ => none)
    (fun _ v => match castDynListFast? .bool v with
      | some ps => some ⟨.bool, foldLeft1K Ops.Core.smtAnd True ps⟩ | none => none)
    (fun _ v => match castDynListFast? .bool v with
      | some ps => some ⟨.bool, foldLeft1K Ops.Core.smtOr False ps⟩ | none => none)
    (fun _ v => match castDynListFast? .bool v with
      | some ps => some ⟨.bool, foldLeft1K Ops.Core.smtXor False ps⟩ | none => none)
    (fun _ v => match castDynListFast? .bool v with
      | some [P, Q] => some ⟨.bool, Ops.Core.smtImp P Q⟩ | _ => none)
    (fun _ v => match v with
      | ⟨σ, _⟩ :: _ =>
        match castDynListFast? σ v with
        | some [a, b] => some ⟨.bool, a = b⟩
        | some xs     => some ⟨.bool, Ops.Core.smtEqChain xs⟩
        | none        => none
      | [] => none)
    (fun _ v => match v with
      | ⟨σ, _⟩ :: _ =>
        match castDynListFast? σ v with
        | some xs => some ⟨.bool, Ops.Core.smtDistinct xs⟩ | none => none
      | [] => none)
    (fun _ v => match v with
      | [dvC, ⟨σ, t⟩, dvE] =>
        match castDynToSort? .bool dvC, castDynToSort? σ dvE with
        | some c, some e => some ⟨σ, Ops.Core.smtIte c t e⟩ | _, _ => none
      | _ => none)) :
      ∀ (tm : TheoryModel), List (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D))
    tm₀ vals₀

/-- Evaluate `opCode` (`0x20..0x2F`: `Int` arithmetic & comparisons) via closed `mux16K`. -/
noncomputable def evalBlock2K (tm₀ : TheoryModel) (lo : Nat)
    (vals₀ : List (DynVal tm₀.R tm₀.U tm₀.D)) : Option (DynVal tm₀.R tm₀.U tm₀.D) :=
  (mux16K (α := ∀ (tm : TheoryModel),
      List (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D)) lo
    (fun _ v => match castDynListFast? .int v with
      | some [a] => some ⟨.int, Ops.Ints.intNeg a⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a] => some ⟨.int, Ops.Ints.intAbs a⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some ns => some ⟨.int, foldLeft1K Ops.Ints.intAdd 0 ns⟩ | none => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a, b] => some ⟨.int, Ops.Ints.intSub a b⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some ns => some ⟨.int, foldLeft1K Ops.Ints.intMul 1 ns⟩ | none => none)
    (fun tm v =>
      let m0 : Model Sig.empty :=
        { R := tm.R, realField := tm.realField, U := tm.U, uNonempty := tm.uNonempty,
          D := tm.D, dNonempty := tm.dNonempty, sym := fun i => Fin.elim0 i,
          divZ := tm.divZ, modZ := tm.modZ, divR := tm.divR }
      match castDynListFast? .int v with
      | some [a, b] => some ⟨.int, Ops.Ints.intDiv m0 a b⟩ | _ => none)
    (fun tm v =>
      let m0 : Model Sig.empty :=
        { R := tm.R, realField := tm.realField, U := tm.U, uNonempty := tm.uNonempty,
          D := tm.D, dNonempty := tm.dNonempty, sym := fun i => Fin.elim0 i,
          divZ := tm.divZ, modZ := tm.modZ, divR := tm.divR }
      match castDynListFast? .int v with
      | some [a, b] => some ⟨.int, Ops.Ints.intMod m0 a b⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a, b] => some ⟨.int, Ops.Ints.intDivTotal a b⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a, b] => some ⟨.int, Ops.Ints.intModTotal a b⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a, b] => some ⟨.bool, Ops.Ints.intLe a b⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a, b] => some ⟨.bool, Ops.Ints.intLt a b⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a, b] => some ⟨.bool, Ops.Ints.intGe a b⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a, b] => some ⟨.bool, Ops.Ints.intGt a b⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a] => some ⟨.int, Ops.Ints.intPow2 a⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a] => some ⟨.int, Ops.Ints.intLog2 a⟩ | _ => none)
    (fun _ v => match castDynListFast? .int v with
      | some [a] => some ⟨.bool, Ops.Ints.intIsPow2 a⟩ | _ => none))
    tm₀ vals₀

/-- Evaluate `opCode` (`0x30..0x3F`: `Real` & `Reals_Ints` ops) via `mux16K`. -/
noncomputable def evalBlock3K (tm : TheoryModel) (lo : Nat)
    (vals : List (DynVal tm.R tm.U tm.D)) : Option (DynVal tm.R tm.U tm.D) :=
  letI : RealField tm.R := tm.realField
  let m0 : Model Sig.empty :=
    { R := tm.R, realField := tm.realField, U := tm.U, uNonempty := tm.uNonempty,
      D := tm.D, dNonempty := tm.dNonempty, sym := fun i => Fin.elim0 i,
      divZ := tm.divZ, modZ := tm.modZ, divR := tm.divR }
  let unReal (f : tm.R → tm.R) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynListFast? .real vals with | some [x] => some ⟨.real, f x⟩ | _ => none
  let binReal (f : tm.R → tm.R → tm.R) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynListFast? .real vals with | some [x, y] => some ⟨.real, f x y⟩ | _ => none
  let cmpReal (f : tm.R → tm.R → Prop) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynListFast? .real vals with | some [x, y] => some ⟨.bool, f x y⟩ | _ => none
  mux16K lo
    (match castDynListFast? .int vals with
     | some [a] => some ⟨.real, Ops.Reals.toReal (R := tm.R) a⟩ | _ => none)
    (match castDynListFast? .real vals with
     | some [x] => some ⟨.int, Ops.Reals.toInt x⟩ | _ => none)
    (match castDynListFast? .real vals with
     | some [x] => some ⟨.bool, Ops.Reals.isInt x⟩ | _ => none)
    (unReal Ops.Reals.realNeg)
    (unReal Ops.Reals.realAbs)
    (match castDynListFast? .real vals with
     | some xs => some ⟨.real, foldLeft1K Ops.Reals.realAdd 0 xs⟩ | none => none)
    (binReal Ops.Reals.realSub)
    (match castDynListFast? .real vals with
     | some xs => some ⟨.real, foldLeft1K Ops.Reals.realMul 1 xs⟩ | none => none)
    (binReal (Ops.Reals.realDiv m0))
    (binReal Ops.Reals.realDivTotal)
    (cmpReal Ops.Reals.realLe)
    (cmpReal Ops.Reals.realLt)
    (cmpReal Ops.Reals.realGe)
    (cmpReal Ops.Reals.realGt)
    none
    none

/-- Evaluate `opCode` (`0x40..0x4F`: `BitVec` bitwise & arithmetic ops) via `mux16K`. -/
noncomputable def evalBlock4K (tm : TheoryModel) (lo : Nat)
    (vals : List (DynVal tm.R tm.U tm.D)) : Option (DynVal tm.R tm.U tm.D) :=
  let binBv (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) : Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.bv w, x⟩, dv2] =>
      match castDynToSort? (.bv w) dv2 with | some y => some ⟨.bv w, f x y⟩ | none => none
    | _ => none
  let naryBv (u : ∀ w : Nat, BitVec w) (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :
      Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | ⟨.bv w, _⟩ :: _ =>
      match castDynListFast? (.bv w) vals with
      | some xs => some ⟨.bv w, foldLeft1K f (u w) xs⟩ | none => none
    | _ => none
  mux16K lo
    (match vals with | [⟨.bv w, x⟩] => some ⟨.bv w, Ops.Bv.bvnot x⟩ | _ => none)
    (match vals with | [⟨.bv w, x⟩] => some ⟨.bv w, Ops.Bv.bvneg x⟩ | _ => none)
    (match vals with | [⟨.bv _, x⟩] => some ⟨.bool, Ops.Bv.bvnego x⟩ | _ => none)
    (naryBv BitVec.allOnes Ops.Bv.bvand)
    (naryBv (fun w => 0#w) Ops.Bv.bvor)
    (naryBv (fun w => 0#w) Ops.Bv.bvxor)
    (binBv Ops.Bv.bvnand)
    (binBv Ops.Bv.bvnor)
    (binBv Ops.Bv.bvxnor)
    (naryBv (fun w => 0#w) Ops.Bv.bvadd)
    (binBv Ops.Bv.bvsub)
    (naryBv (fun w => BitVec.ofNat w 1) Ops.Bv.bvmul)
    (binBv Ops.Bv.bvudiv)
    (binBv Ops.Bv.bvurem)
    (binBv Ops.Bv.bvsdiv)
    (binBv Ops.Bv.bvsrem)

/-- Evaluate `opCode` (`0x50..0x5F`: `BitVec` shifts, structural/indexed ops, unsigned cmps). -/
noncomputable def evalBlock5K (tm : TheoryModel) (natTrie : BinTrie (Option Nat)) (lo : Nat)
    (children : List Nat) (vals : List (DynVal tm.R tm.U tm.D)) :
    Option (DynVal tm.R tm.U tm.D) :=
  let binBv (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) : Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.bv w, x⟩, dv2] =>
      match castDynToSort? (.bv w) dv2 with | some y => some ⟨.bv w, f x y⟩ | none => none
    | _ => none
  let cmpBv (f : ∀ {w : Nat}, BitVec w → BitVec w → Prop) : Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.bv w, x⟩, dv2] =>
      match castDynToSort? (.bv w) dv2 with | some y => some ⟨.bool, f x y⟩ | none => none
    | _ => none
  let indBv (outW : Nat → Nat → Nat) (f : ∀ (k : Nat) {w : Nat}, BitVec w → BitVec (outW w k)) :
      Option (DynVal tm.R tm.U tm.D) :=
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] =>
      match natTrie.getK none cK with
      | some k => some ⟨.bv (outW w k), f k x⟩ | none => none
    | _, _ => none
  mux16K lo
    (binBv Ops.Bv.bvsmod) (binBv Ops.Bv.bvshl) (binBv Ops.Bv.bvlshr) (binBv Ops.Bv.bvashr)
    (match vals with
     | [⟨.bv w, x⟩, dv2] =>
       match castDynToSort? (.bv w) dv2 with
       | some y => some ⟨.bv 1, Ops.Bv.bvcomp x y⟩ | none => none
     | _ => none)
    (match evalBvConcat? vals with | some ⟨w, x⟩ => some ⟨.bv w, x⟩ | none => none)
    (match children, vals with
     | [cHi, cLo, _], [_, _, ⟨.bv _, x⟩] =>
       match natTrie.getK none cHi, natTrie.getK none cLo with
       | some hi, some lo => some ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩ | _, _ => none
     | _, _ => none)
    (indBv (fun w k => w + k) Ops.Bv.bvzeroExtend)
    (indBv (fun w k => w + k) Ops.Bv.bvsignExtend)
    (indBv (fun w k => w * k) Ops.Bv.bvrepeat)
    (indBv (fun w _ => w) Ops.Bv.bvrotateLeft)
    (indBv (fun w _ => w) Ops.Bv.bvrotateRight)
    (cmpBv Ops.Bv.bvult) (cmpBv Ops.Bv.bvule) (cmpBv Ops.Bv.bvugt) (cmpBv Ops.Bv.bvuge)

/-- Evaluate `opCode` (`0x60..0x6F`: `BitVec` signed cmps, overflow predicates, & conversions). -/
noncomputable def evalBlock6K (tm : TheoryModel) (natTrie : BinTrie (Option Nat)) (lo : Nat)
    (children : List Nat) (vals : List (DynVal tm.R tm.U tm.D)) :
    Option (DynVal tm.R tm.U tm.D) :=
  let cmpBv (f : ∀ {w : Nat}, BitVec w → BitVec w → Prop) : Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.bv w, x⟩, dv2] =>
      match castDynToSort? (.bv w) dv2 with | some y => some ⟨.bool, f x y⟩ | none => none
    | _ => none
  mux16K lo
    (cmpBv Ops.Bv.bvslt) (cmpBv Ops.Bv.bvsle) (cmpBv Ops.Bv.bvsgt) (cmpBv Ops.Bv.bvsge)
    (cmpBv Ops.Bv.bvuaddo) (cmpBv Ops.Bv.bvsaddo) (cmpBv Ops.Bv.bvumulo) (cmpBv Ops.Bv.bvsmulo)
    (cmpBv Ops.Bv.bvusubo) (cmpBv Ops.Bv.bvssubo) (cmpBv Ops.Bv.bvsdivo)
    (match children, vals with
     | [cW, _], [_, ⟨.int, n⟩] =>
       match natTrie.getK none cW with
       | some w => some ⟨.bv w, Ops.Bv.intToBv w n⟩ | none => none
     | _, _ => none)
    (match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.ubvToInt x⟩ | _ => none)
    (match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.sbvToInt x⟩ | _ => none)
    (match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.bvsize x⟩ | _ => none)
    none

/-- Evaluate `opCode` (`0x80..0x9F, 0xB0..0xBF`: Arrays, Choice/Skolem, & Sequences). -/
noncomputable def evalBlock89BK (tm : TheoryModel) (hi lo : Nat) (declSort : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) : Option (DynVal tm.R tm.U tm.D) :=
  let m0 : Model Sig.empty :=
    { R := tm.R, realField := tm.realField, U := tm.U, uNonempty := tm.uNonempty,
      D := tm.D, dNonempty := tm.dNonempty, sym := fun i => Fin.elim0 i,
      divZ := tm.divZ, modZ := tm.modZ, divR := tm.divR }
  condK (Nat.beq hi 8)
    (mux4K lo
      -- 0x80 arraySelect
      (condK (Nat.beq (Nat.shiftRight lo 2) 0)
        (match vals with
         | [⟨.array idx elem, arr⟩, dvIdx] =>
           match castDynToSort? idx dvIdx with
           | some i => some ⟨elem, Ops.Arrays.select arr i⟩
           | none => none
         | _ => none)
        none)
      -- 0x81 arrayStore
      (condK (Nat.beq (Nat.shiftRight lo 2) 0)
        (match vals with
         | [⟨.array idx elem, arr⟩, dvIdx, dvElem] =>
           match castDynToSort? idx dvIdx, castDynToSort? elem dvElem with
           | some i, some e => some ⟨.array idx elem, Ops.Arrays.store arr i e⟩
           | _, _ => none
         | _ => none)
        none)
      -- 0x82 arrayConst
      (condK (Nat.beq (Nat.shiftRight lo 2) 0)
        (match declSort, vals with
         | .array idx elem, [dvElem] =>
           match castDynToSort? elem dvElem with
           | some e =>
             some ⟨.array idx elem, Ops.Arrays.constArray (α := Value tm.R tm.U tm.D idx) e⟩
           | none => none
         | _, _ => none)
        none)
      none)
    (condK (Nat.beq hi 9)
      (condK (Nat.beq lo 0)
        (match vals with | [⟨σ, x⟩] => some ⟨σ, Ops.Core.smtPurify x⟩ | _ => none)
        (condK (Nat.beq lo 1)
          (match castDynListFast? .int vals with | some [a] => some ⟨.int, tm.divZ a⟩ | _ => none)
          (condK (Nat.beq lo 2)
            (match castDynListFast? .int vals with | some [a] => some ⟨.int, tm.modZ a⟩ | _ => none)
            (condK (Nat.beq lo 3)
              (match castDynListFast? .real vals with
               | some [x] => some ⟨.real, tm.divR x⟩ | _ => none)
              (condK (Nat.beq lo 4)
                (match vals with
                 | [⟨.array idx elem, a⟩, dvB] =>
                   match castDynToSort? (.array idx elem) dvB with
                   | some b => some ⟨idx, Ops.Arrays.deqDiff (m0.valNonempty idx) a b⟩
                   | none => none
                 | _ => none)
                none)))))
      -- hi == 11 (0xB)
      (condK (Nat.beq (Nat.shiftRight lo 2) 0)
        (mux4K lo
          -- 0xB0 seqEmpty
          (match declSort with
           | .seq elem => some ⟨.seq elem, ([] : List (Value tm.R tm.U tm.D elem))⟩
           | _ => none)
          -- 0xB1 seqUnit
          (match vals with | [⟨elem, x⟩] => some ⟨.seq elem, [x]⟩ | _ => none)
          -- 0xB2 seqConcat
          (match vals with
           | ⟨.seq elem, _⟩ :: _ =>
             match castDynListFast? (.seq elem) vals with
             | some xss => some ⟨.seq elem, xss.flatten⟩
             | none => none
           | _ => none)
          -- 0xB3 seqLen
          (match vals with | [⟨.seq _, xs⟩] => some ⟨.int, (xs.length : Int)⟩ | _ => none))
        none))

/-- 16×16 bit-tree pure operator evaluator (`9` raw `Bool.rec` tests, zero loose bvars). -/
noncomputable def evalPureOpK (tm₀ : TheoryModel) (natTrie₀ : BinTrie (Option Nat))
    (opCode : Nat) (declSort₀ : SmtSort) (children₀ : List Nat)
    (vals₀ : List (DynVal tm₀.R tm₀.U tm₀.D)) : Option (DynVal tm₀.R tm₀.U tm₀.D) :=
  ifB (Nat.beq (Nat.shiftRight opCode 8) 0) then
    (((mux16B (Nat.shiftRight opCode 4)
      (fun tm _ lo _ _ vals => evalBlock0K tm lo vals)
      (fun _ _ _ _ _ _ => none)
      (fun tm _ lo _ _ vals => evalBlock2K tm lo vals)
      (fun tm _ lo _ _ vals => evalBlock3K tm lo vals)
      (fun tm _ lo _ _ vals => evalBlock4K tm lo vals)
      (fun tm natTrie lo _ children vals => evalBlock5K tm natTrie lo children vals)
      (fun tm natTrie lo _ children vals => evalBlock6K tm natTrie lo children vals)
      (fun _ _ _ _ _ _ => none)
      (fun tm _ lo declSort _ vals => evalBlock89BK tm 8 lo declSort vals)
      (fun tm _ lo declSort _ vals => evalBlock89BK tm 9 lo declSort vals)
      (fun _ _ _ _ _ _ => none)
      (fun tm _ lo declSort _ vals => evalBlock89BK tm 11 lo declSort vals)
      (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
      (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)) :
        ∀ (tm : TheoryModel), BinTrie (Option Nat) → Nat → SmtSort → List Nat →
          List (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D))
      tm₀ natTrie₀ (Nat.land opCode 15) declSort₀ children₀ vals₀)
  else none

/-- Thunk-free 3-level unrolled `BinTrie` page setters (`i < 8`, zero `Nat.rec` closures!). -/
noncomputable def setTrie1K {α : Type u} (v : α) (t : BinTrie α) : BinTrie α :=
  BinTrie.rec (motive := fun _ => BinTrie α)
    (.node v .empty .empty) (fun _ l r _ _ => .node v l r) t

noncomputable def setTrie2K {α : Type u} (dflt v : α) (i : Nat) (t : BinTrie α) : BinTrie α :=
  Bool.rec
    (let ev := Nat.beq (Nat.land i 1) 0
     BinTrie.rec (motive := fun _ => BinTrie α)
       (Bool.rec (.node dflt .empty (.node v .empty .empty))
                 (.node dflt (.node v .empty .empty) .empty) ev)
       (fun w l r _ _ =>
         Bool.rec (.node w l (setTrie1K v r)) (.node w (setTrie1K v l) r) ev) t)
    (setTrie1K v t) (Nat.beq i 0)

noncomputable def setTrie4K {α : Type u} (dflt v : α) (i : Nat) (t : BinTrie α) : BinTrie α :=
  Bool.rec
    (BinTrie.rec (motive := fun _ => BinTrie α)
       (Bool.rec (.node dflt .empty (setTrie2K dflt v (Nat.shiftRight i 1) .empty))
                 (.node dflt (setTrie2K dflt v (Nat.shiftRight i 1) .empty) .empty)
                 (Nat.beq (Nat.land i 1) 0))
       (fun w l r _ _ =>
         Bool.rec (.node w l (setTrie2K dflt v (Nat.shiftRight i 1) r))
                   (.node w (setTrie2K dflt v (Nat.shiftRight i 1) l) r)
                   (Nat.beq (Nat.land i 1) 0)) t)
    (setTrie1K v t) (Nat.beq i 0)

noncomputable def setTrie8K {α : Type u} (dflt v : α) (i : Nat) (t : BinTrie α) : BinTrie α :=
  Bool.rec
    (BinTrie.rec (motive := fun _ => BinTrie α)
       (Bool.rec (.node dflt .empty (setTrie4K dflt v (Nat.shiftRight i 1) .empty))
                 (.node dflt (setTrie4K dflt v (Nat.shiftRight i 1) .empty) .empty)
                 (Nat.beq (Nat.land i 1) 0))
       (fun w l r _ _ =>
         Bool.rec (.node w l (setTrie4K dflt v (Nat.shiftRight i 1) r))
                   (.node w (setTrie4K dflt v (Nat.shiftRight i 1) l) r)
                   (Nat.beq (Nat.land i 1) 0)) t)
    (setTrie1K v t) (Nat.beq i 0)

/-- Look up index `c` in 8-paged `BinTrie (BinTrie α)` state `.node cur pages .empty`. -/
noncomputable def pagedLookup8K {α : Type u} (dflt : α) (curHi : Nat)
    (st : BinTrie (BinTrie α)) (c : Nat) : α :=
  let hi := Nat.shiftRight c 3
  let lo := Nat.land c 7
  BinTrie.rec (motive := fun _ => α) dflt
    (fun cur pages _ _ _ =>
      let page : BinTrie α :=
        Bool.rec (motive := fun _ => BinTrie α) (pages.getK .empty hi) cur (Nat.beq hi curHi)
      page.getK dflt lo) st

/-- Append sequential index `idx` into 8-paged `BinTrie (BinTrie α)` state (committing a clean,
thunk-free 8-node `BinTrie` page into `pages` once every 8 nodes). -/
noncomputable def pagedPush8K {α : Type u} (dflt v : α) (idx : Nat)
    (st : BinTrie (BinTrie α)) : BinTrie (BinTrie α) :=
  let lo := Nat.land idx 7
  BinTrie.rec (motive := fun _ => BinTrie (BinTrie α))
    (.node (setTrie8K dflt v lo .empty) .empty .empty)
    (fun cur pages _ _ _ =>
      Bool.rec
        (.node (setTrie8K dflt v lo cur) pages .empty)
        (Bool.rec
          (.node (.node v .empty .empty)
            (BinTrie.setAuxK .empty cur 30 (Nat.sub (Nat.shiftRight idx 3) 1) pages) .empty)
          (.node (setTrie1K v cur) pages .empty)
          (Nat.beq idx 0))
        (Nat.beq lo 0)) st

/-- Lazy projection of slot `k < 8` across all pages in `pages : BinTrie (BinTrie α)`. -/
noncomputable def projPageSlotK {α : Type u} (dflt : α) (k : Nat)
    (pages : BinTrie (BinTrie α)) : BinTrie α :=
  BinTrie.rec (motive := fun _ => BinTrie α) .empty
    (fun page _ _ ihL ihR => .node (page.getK dflt k) ihL ihR) pages

/-- `O(1)` (`1` `.node`) exact LSB-first interleaving of even (`2m`) and odd (`2m + 1`) tries. -/
noncomputable def interleaveTrieK {α : Type u} (dflt : α) (tEven tOdd : BinTrie α) : BinTrie α :=
  .node (tEven.getK dflt 0) tEven tOdd

/-- Finalize an 8-paged `BinTrie (BinTrie α)` state into a standard LSB-first `BinTrie α`. -/
noncomputable def unpageState8K {α : Type u} (dflt : α) (nNodes : Nat)
    (st : BinTrie (BinTrie α)) : BinTrie α :=
  let pages : BinTrie (BinTrie α) :=
    BinTrie.rec (motive := fun _ => BinTrie (BinTrie α)) .empty
      (fun cur pgs _ _ _ =>
        BinTrie.setAuxK .empty cur 30 (Nat.shiftRight (Nat.sub nNodes 1) 3) pgs) st
  let P (k : Nat) := projPageSlotK dflt k pages
  let E0 := interleaveTrieK dflt (P 0) (P 4)
  let E2 := interleaveTrieK dflt (P 2) (P 6)
  let O1 := interleaveTrieK dflt (P 1) (P 5)
  let O3 := interleaveTrieK dflt (P 3) (P 7)
  interleaveTrieK dflt (interleaveTrieK dflt E0 E2) (interleaveTrieK dflt O1 O3)

/-- Collect `cnt` child `TermId`s (`< selfId`) from `poolTrie` starting at `off`, together with
their evaluated `DynVal`s from `st`. -/
noncomputable def collectPoolChildrenK (M : KModel) {prob : Nat}
    (poolTrie : BinTrie Nat)
    (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M prob s))))
    (curHi selfId cnt : Nat) : Nat → Option (List Nat × List (DynVal M.R M.U M.D)) :=
  Nat.rec (motive := fun _ => Nat → Option (List Nat × List (DynVal M.R M.U M.D)))
    (fun _ => some ([], []))
    (fun _ ih off =>
      let c := poolTrie.getK 0 off
      ifB (natLtK c selfId) then
        (Option.rec none
          (fun entry =>
            Option.rec none
              (fun rest => some (c :: rest.1, ⟨M.sorts.get entry.1, entry.2⟩ :: rest.2))
              (ih (Nat.add off 1)))
          (pagedLookup8K none curHi st c))
      else none)
    cnt

/-- Pack an `Option (DynVal M.R M.U M.D)` at `SortId` `sid` into
`Option (Σ s : Nat, ValK M prob s)`. -/
noncomputable def packNodeResultK (M : KModel) {prob : Nat} (sid : Nat)
    (dv? : Option (DynVal M.R M.U M.D)) : Option (Σ s : Nat, ValK M prob s) :=
  Option.rec none
    (fun dv => Option.rec none (fun v => some ⟨sid, v⟩) (castDynToSort? (M.sorts.get sid) dv))
    dv?

/-- Extract `some nVal` when `rec128` is a canonical `intPos` literal node, else `none`. -/
noncomputable def evalNatLitValK (M : KModel) (nSorts nLit : Nat)
    (litTrie : BinTrie Nat) (rec128 : Nat) : Option Nat :=
  let a0     := w32 rec128
  let a1     := w32 (Nat.shiftRight rec128 32)
  let w2     := w32 (Nat.shiftRight rec128 64)
  let opCode := w16 w2
  let arCode := Nat.shiftRight w2 16
  let sid    := w32 (Nat.shiftRight rec128 96)
  condK (andK (natLtK sid nSorts)
      (andK (Nat.beq arCode 4) (andK (Nat.beq opCode 4) (natLeK (Nat.add a0 a1) nLit))))
    (condK (andK (smtSortBeq (M.sorts.get sid) .int) (nonZeroTopLimbK litTrie a0 a1))
      (some (limbsToNatK litTrie a1 a0)) none) none

/-- Lazy pre-indexed `intPos` numeral literal trie (`0` work unless an indexed-BV node queries). -/
noncomputable def buildNatLitTrieK (M : KModel) (nSorts nNodes nLit : Nat)
    (litTrie : BinTrie Nat) (nodeStream : Nat) : BinTrie (Option Nat) :=
  dacFoldK (fun idx rec128 nt =>
      BinTrie.setK none (evalNatLitValK M nSorts nLit litTrie rec128) idx nt)
    128 mask128K nNodes nodeStream .empty

local syntax (name := kmEvalNodeBody) "evalNodeBody! " (ppSpace colGt term:max)+ : term

@[local term_elab kmEvalNodeBody]
private meta def elabKmEvalNodeBody : Lean.Elab.Term.TermElab := fun stx exp? => do
  let as ← stx[1].getArgs.mapM fmtTermStx
  if as.size != 12 then throwError "evalNodeBody! expects 12 arguments"
  let src := s!"(let a0 := Nat.land {as[10]!} 4294967295
    let a1 := Nat.land (Nat.shiftRight {as[10]!} 32) 4294967295
    let w2 := Nat.land (Nat.shiftRight {as[10]!} 64) 4294967295
    let opCode := Nat.land w2 65535
    let arCode := Nat.shiftRight w2 16
    let sid := Nat.land (Nat.shiftRight {as[10]!} 96) 4294967295
    ifB (andB (natLtK sid {as[2]!}) (Nat.beq (Nat.shiftRight arCode 3) 0)) then
      (((mux8B arCode
        (fun M _ _ _ _ _ _ natTrie _ a0 a1 opCode sid _ =>
          ifB (andB (Nat.beq a0 0) (Nat.beq a1 0)) then
            packNodeResultK M sid
              (evalPureOpK M.toTheoryModel natTrie opCode (M.sorts.get sid) [] [])
          else none)
        (fun M _ _ _ _ _ _ natTrie idx a0 a1 opCode sid st =>
          ifB (andB (natLtK a0 idx) (Nat.beq a1 0)) then
            Option.rec none
              (fun e0 => packNodeResultK M sid
                (evalPureOpK M.toTheoryModel natTrie opCode (M.sorts.get sid)
                  [a0] [⟨M.sorts.get e0.1, e0.2⟩]))
              (pagedLookup8K none (Nat.shiftRight (Nat.sub idx 1) 3) st a0)
          else none)
        (fun M _ _ _ _ _ _ natTrie idx a0 a1 opCode sid st =>
          ifB (andB (natLtK a0 idx) (natLtK a1 idx)) then
            let curHi := Nat.shiftRight (Nat.sub idx 1) 3
            Option.rec none
              (fun e0 => Option.rec none
                (fun e1 => packNodeResultK M sid
                  (evalPureOpK M.toTheoryModel natTrie opCode (M.sorts.get sid)
                    [a0, a1] [⟨M.sorts.get e0.1, e0.2⟩, ⟨M.sorts.get e1.1, e1.2⟩]))
                (pagedLookup8K none curHi st a1))
              (pagedLookup8K none curHi st a0)
          else none)
        (fun M _ _ nPool _ poolTrie _ natTrie idx a0 a1 opCode sid st =>
          ifB (natLeK (Nat.add a0 a1) nPool) then
            Option.rec none
              (fun ch => packNodeResultK M sid
                (evalPureOpK M.toTheoryModel natTrie opCode (M.sorts.get sid) ch.1 ch.2))
              (collectPoolChildrenK M poolTrie st (Nat.shiftRight (Nat.sub idx 1) 3) idx a1 a0)
          else none)
        (fun M _ _ _ nLit _ litTrie _ _ a0 a1 opCode sid _ =>
          ifB (natLeK (Nat.add a0 a1) nLit) then
            (ifB (Nat.beq opCode 4) then
              packNodeResultK M sid (some ⟨.int, (limbsToNatK litTrie a1 a0 : Int)⟩)
             else ifB (Nat.beq opCode 5) then
              packNodeResultK M sid (some ⟨.int, -(limbsToNatK litTrie a1 a0 : Int)⟩)
             else ifB (Nat.beq opCode 6) then
              let dv? : Option (DynVal M.R M.U M.D) :=
                SmtSort.casesOn (motive := fun _ => Option (DynVal M.R M.U M.D)) (M.sorts.get sid)
                  none none none (fun w => some ⟨.bv w, BitVec.ofNat w (limbsToNatK litTrie a1 a0)⟩)
                  (fun _ _ => none) (fun _ => none) (fun _ => none) none none (fun _ => none)
              packNodeResultK M sid dv?
             else ifB (Nat.beq opCode 0x3E) then
              let dv? : Option (DynVal M.R M.U M.D) :=
                match limbsToRat? (extractLimbsK litTrie a1 a0) with
                | some q => letI : RealField M.R := M.realField;
                            some ⟨.real, RealField.ofRat (R := M.R) q⟩
                | none => none
              packNodeResultK M sid dv?
             else ifB (Nat.beq opCode 7) then
              let dv? : Option (DynVal M.R M.U M.D) :=
                match limbsToSmtString? (extractLimbsK litTrie a1 a0) with
                | some cs => some ⟨.seq .char, cs⟩ | none => none
              packNodeResultK M sid dv?
             else none)
          else none)
        (fun M _ nSyms _ _ _ _ _ _ a0 a1 opCode sid _ =>
          ifB (andB (Nat.beq opCode 0) (andB (Nat.beq a1 0) (natLtK a0 nSyms))) then
            let fe := M.syms.get a0
            match castDynArgsFast? fe.dom [] with
            | some argsVal => packNodeResultK M sid (some ⟨fe.ret, FunVal.apply fe.interp argsVal⟩)
            | none => none
          else none)
        (fun M _ nSyms nPool _ poolTrie _ _ idx a0 a1 opCode sid st =>
          ifB (andB (Nat.beq opCode 1)
              (andB (natLeK 2 a1) (natLeK (Nat.add a0 a1) nPool))) then
            let symId := poolTrie.getK 0 a0
            ifB (natLtK symId nSyms) then
              let fe := M.syms.get symId
              Option.rec none
                (fun ch => match castDynArgsFast? fe.dom ch.2 with
                  | some argsVal =>
                    packNodeResultK M sid (some ⟨fe.ret, FunVal.apply fe.interp argsVal⟩)
                  | none => none)
                (collectPoolChildrenK M poolTrie st (Nat.shiftRight (Nat.sub idx 1) 3)
                  idx (Nat.sub a1 1) (Nat.add a0 1))
            else none
          else none)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => none)) :
          ∀ (M : KModel) (p : Nat), Nat → Nat → Nat →
            BinTrie Nat → BinTrie Nat → BinTrie (Option Nat) → Nat → Nat → Nat → Nat → Nat →
            BinTrie (BinTrie (Option (Σ s : Nat, ValK M p s))) →
            Option (Σ s : Nat, ValK M p s))
        {as[0]!} {as[1]!} {as[3]!} {as[4]!} {as[5]!} {as[6]!} {as[7]!} {as[8]!}
        {as[9]!} a0 a1 opCode sid {as[11]!})
    else none)"
  match Lean.Parser.runParserCategory (← Lean.getEnv) `term src "<kmodel>" with
  | .ok pStx => Lean.Elab.Term.elabTerm (stripStxInfo pStx) exp?
  | .error e => throwError "KModelCore parse error: {e}"

set_option linter.unusedVariables false in
/-- Evaluate one 128-bit `NodeRec` at global index `idx₀` (expands `evalNodeBody!`). -/
noncomputable def evalNodeValK (M₀ : KModel) {prob : Nat}
    (nSorts nSyms₀ nPool₀ nLit₀ : Nat)
    (poolTrie₀ litTrie₀ : BinTrie Nat) (natTrie₀ : BinTrie (Option Nat))
    (idx₀ rec128 : Nat)
    (st₀ : BinTrie (BinTrie (Option (Σ s : Nat, ValK M₀ prob s)))) :
    Option (Σ s : Nat, ValK M₀ prob s) :=
  evalNodeBody! M₀ prob nSorts nSyms₀ nPool₀ nLit₀ poolTrie₀ litTrie₀ natTrie₀ idx₀ rec128 st₀

/-- Paged node-evaluation step specification helper (definitionally equal to `evalNodesK`). -/
noncomputable def evalNodeStepK (M : KModel) {prob : Nat}
    (nSorts nSyms nPool nLit : Nat) (poolTrie litTrie : BinTrie Nat)
    (natTrie : BinTrie (Option Nat)) (idx rec128 : Nat)
    (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M prob s)))) :
    BinTrie (BinTrie (Option (Σ s : Nat, ValK M prob s))) :=
  pagedPush8K none (evalNodeValK M nSorts nSyms nPool nLit poolTrie litTrie natTrie idx rec128 st)
    idx st

set_option linter.unusedVariables false in
/-- Ruling 2 `Wire.evalNodesK`: bottom-up kernel-fast DAG evaluation of all `PROB.NODE` entries
in `O(n_nodes · log n_nodes)` kernel steps (`Bool.rec`-inlined inner loop, `< 6 GiB` at 100k). -/
noncomputable def evalNodesK (M₀ : KModel) (prob₀ : Nat) :
    BinTrie (Option (Σ s : Nat, ValK M₀ prob₀ s)) :=
  let hdr := probHdrBitsK prob₀
  let nSorts := hdrWordK hdr 2; let nSyms₀ := hdrWordK hdr 3; let nNodes := hdrWordK hdr 4
  let nPool₀ := hdrWordK hdr 5; let nLit₀ := hdrWordK hdr 6
  ifB (Nat.beq nNodes 0) then .empty
  else
    let poolTrie₀ := ifB (Nat.beq nPool₀ 0) then .empty
      else buildU32TrieK nPool₀ (Nat.shiftRight prob₀ (Nat.mul 8 (poolOffBytesOfHdrK hdr)))
    let litTrie₀ := ifB (Nat.beq nLit₀ 0) then .empty
      else buildU64TrieK nLit₀ (Nat.shiftRight prob₀ (Nat.mul 8 (litOffBytesOfHdrK hdr)))
    let nodeStream := Nat.shiftRight prob₀ (Nat.mul 8 (nodeOffBytesOfHdrK hdr))
    let natTrie₀ := buildNatLitTrieK M₀ nSorts nNodes nLit₀ litTrie₀ nodeStream
    unpageState8K none nNodes
      (dacFoldK (fun idx₀ rec128 (st₀ : BinTrie (BinTrie (Option (Σ s : Nat, ValK M₀ prob₀ s)))) =>
        let v := evalNodeBody! M₀ prob₀ nSorts nSyms₀ nPool₀ nLit₀ poolTrie₀ litTrie₀ natTrie₀
          idx₀ rec128 st₀
        pagedPush8K none v idx₀ st₀) 128 mask128K nNodes nodeStream .empty)

end
