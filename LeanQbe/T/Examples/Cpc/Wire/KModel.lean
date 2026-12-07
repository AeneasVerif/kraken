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

/-!
# Kernel-Fast `CPC1` Model, `BinTrie`, `fitsK`, `romSliceK`, & `evalNodesK` (`Cpc.Wire.KModel`)

Implements Ruling 2's linear/quasilinear (`O(n_nodes · log n_nodes)`) kernel-fast DAG evaluation
layer for `CPC1` problems (`in0 = PROB ‖ ROM` encoded as `SizedBytes`):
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

-- Zero-`Const` `Bool.rec` macros used on the `evalNodesK` hot path to avoid inserting intermediate
-- `condK`/`andK`/`mux4K`/`mux8K`/`mux16K` wrapper applications into the kernel `m_whnf_cache`:
local macro "ifB" c:term "then" t:term "else" f:term : term =>
  `(Bool.rec (motive := fun _ => _) $f $t $c)

local macro "andB" a:term:max b:term:max : term =>
  `(Bool.rec (motive := fun _ => Bool) false $b $a)

local macro "mux4B" x:term:max b0:term:max b1:term:max b2:term:max b3:term:max : term =>
  `(ifB (Nat.beq (Nat.land $x 2) 0)
      then (ifB (Nat.beq (Nat.land $x 1) 0) then $b0 else $b1)
      else (ifB (Nat.beq (Nat.land $x 1) 0) then $b2 else $b3))

local macro "mux8B" x:term:max b0:term:max b1:term:max b2:term:max b3:term:max
    b4:term:max b5:term:max b6:term:max b7:term:max : term =>
  `(ifB (Nat.beq (Nat.land $x 4) 0)
      then (mux4B $x $b0 $b1 $b2 $b3)
      else (mux4B $x $b4 $b5 $b6 $b7))

local macro "mux16B" x:term:max
    b0:term:max b1:term:max b2:term:max b3:term:max
    b4:term:max b5:term:max b6:term:max b7:term:max
    b8:term:max b9:term:max b10:term:max b11:term:max
    b12:term:max b13:term:max b14:term:max b15:term:max : term =>
  `(ifB (Nat.beq (Nat.land $x 8) 0)
      then (mux8B $x $b0 $b1 $b2 $b3 $b4 $b5 $b6 $b7)
      else (mux8B $x $b8 $b9 $b10 $b11 $b12 $b13 $b14 $b15))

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
def KModel.ratDefault (sorts : Array SmtSort) (funs : Array FunSig) : KModel :=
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

-- Shared zero-`Const` `Bool.rec` node-evaluation body expanded inside `evalNodesK` (so zero
-- per-node `evalNodeStepK`/`evalNodeValK`/`condK`/`mux8K` wrapper closures enter `m_whnf_cache`).
local macro "evalNodeBody!" M₀:term:max prob₀:term:max nSorts:term:max nSyms₀:term:max
    nPool₀:term:max nLit₀:term:max poolTrie₀:term:max litTrie₀:term:max natTrie₀:term:max
    idx₀:term:max rec128:term:max st₀:term:max : term =>
  `(let a0     := Nat.land $rec128 4294967295
    let a1     := Nat.land (Nat.shiftRight $rec128 32) 4294967295
    let w2     := Nat.land (Nat.shiftRight $rec128 64) 4294967295
    let opCode := Nat.land w2 65535
    let arCode := Nat.shiftRight w2 16
    let sid    := Nat.land (Nat.shiftRight $rec128 96) 4294967295
    ifB (andB (natLtK sid $nSorts) (Nat.beq (Nat.shiftRight arCode 3) 0)) then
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
                | some q => letI : RealField M.R := M.realField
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
        $M₀ $prob₀ $nSyms₀ $nPool₀ $nLit₀ $poolTrie₀ $litTrie₀ $natTrie₀
        $idx₀ a0 a1 opCode sid $st₀)
    else none)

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

/-! ## 6. `BinTrie`, `dacFoldK`, Bit-Stream, `romSliceK`, & `fitsK` Theorems (`<= std3`) -/

public section

theorem condK_true {α : Sort u} (t f : α) : condK true t f = t := rfl
theorem condK_false {α : Sort u} (t f : α) : condK false t f = f := rfl
theorem andK_eq_and (a b : Bool) : andK a b = (a && b) := by cases a <;> cases b <;> rfl
theorem notK_eq_not (a : Bool) : notK a = !a := by cases a <;> rfl

theorem evalBlock0K_eq_mux16K (tm₀ : TheoryModel) (lo : Nat)
    (vals₀ : List (DynVal tm₀.R tm₀.U tm₀.D)) :
    evalBlock0K tm₀ lo vals₀ =
      (mux16K (α := ∀ (tm : TheoryModel),
          List (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D)) lo
        (fun _ _ => none) (fun _ _ => none)
        (fun _ _ => some ⟨.bool, True⟩) (fun _ _ => some ⟨.bool, False⟩)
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
            | some xs => some ⟨.bool, Ops.Core.smtEqChain xs⟩
            | none => none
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
          | _ => none)) tm₀ vals₀ := rfl

theorem evalPureOpK_eq_mux16K (tm₀ : TheoryModel) (natTrie₀ : BinTrie (Option Nat))
    (opCode : Nat) (declSort₀ : SmtSort) (children₀ : List Nat)
    (vals₀ : List (DynVal tm₀.R tm₀.U tm₀.D)) :
    evalPureOpK tm₀ natTrie₀ opCode declSort₀ children₀ vals₀ =
      condK (Nat.beq (Nat.shiftRight opCode 8) 0)
        ((mux16K (α := ∀ (tm : TheoryModel), BinTrie (Option Nat) → Nat → SmtSort → List Nat →
            List (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D))
          (Nat.shiftRight opCode 4)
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
          (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none))
          tm₀ natTrie₀ (Nat.land opCode 15) declSort₀ children₀ vals₀)
        none := rfl
theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  refine ⟨fun h heq => by subst heq; simp at h, fun hne => ?_⟩
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne

theorem natLeK_eq_true_iff (a b : Nat) : natLeK a b = true ↔ a ≤ b := by
  change Nat.beq (a - b) 0 = true ↔ a ≤ b; rw [nat_beq_true_iff]; omega
theorem natLeK_eq_false_iff (a b : Nat) : natLeK a b = false ↔ b < a := by
  change Nat.beq (a - b) 0 = false ↔ b < a; rw [nat_beq_false_iff]; omega
theorem natLtK_eq_true_iff (a b : Nat) : natLtK a b = true ↔ a < b := by
  change Nat.beq ((a + 1) - b) 0 = true ↔ a < b; rw [nat_beq_true_iff]; omega

theorem align8K_eq_align8 (n : Nat) : align8K n = align8 n := by
  unfold align8K align8; change 8 * ((n + 7) >>> 3) = ((n + 7) / 8) * 8
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.mul_comm _ _

theorem smtSortBeq_eq_true_iff (s1 s2 : SmtSort) :
    smtSortBeq s1 s2 = true ↔ s1 = s2 := by
  induction s1 generalizing s2 with
  | bool | int | real | bv _ | usort _ | char | regLan | dt _ => cases s2 <;> simp [smtSortBeq]
  | array i1 e1 ihI ihE => cases s2 <;> simp [smtSortBeq, andK_eq_and, ihI, ihE]
  | seq e1 ihE => cases s2 <;> simp [smtSortBeq, ihE]

private theorem smtSortEq?_self (s : SmtSort) : smtSortEq? s s = some (PLift.up rfl) := by
  induction s with
  | bool | int | real | char | regLan => rfl
  | bv w | usort w | dt w =>
    dsimp only [smtSortEq?]; split
    · rfl
    · rename_i h; rw [Nat.beq_refl] at h; cases h
  | array i e ihI ihE =>
    dsimp only [smtSortEq?] at ihI ihE ⊢; rw [ihI, ihE]
  | seq e ihE =>
    dsimp only [smtSortEq?] at ihE ⊢; rw [ihE]

theorem castDynToSort?_eq_castDynVal? {R : Type} {U D : Nat → Type}
    (σ : SmtSort) (dv : DynVal R U D) :
    castDynToSort? σ dv = castDynVal? σ dv := by
  rcases dv with ⟨σ', v⟩
  unfold castDynToSort? castDynVal?; dsimp only
  cases h : smtSortEq? σ' σ with
  | some p => rcases p with ⟨hp⟩; subst hp; simp
  | none =>
    have hne : σ' ≠ σ := fun heq => by subst heq; rw [smtSortEq?_self] at h; cases h
    simp [hne]

theorem castDynListFast?_eq_castDynList? {R : Type} {U D : Nat → Type}
    (σ : SmtSort) (dvs : List (DynVal R U D)) :
    castDynListFast? σ dvs = castDynList? σ dvs := by
  induction dvs with
  | nil => rfl
  | cons dv dvs ih =>
    change Option.rec (motive := fun _ => Option (List (Value R U D σ))) none
      (fun x => Option.rec (motive := fun _ => Option (List (Value R U D σ))) none
        (fun xs => some (x :: xs)) (castDynListFast? σ dvs)) (castDynToSort? σ dv) = _
    simp only [castDynList?, castDynToSort?_eq_castDynVal?, bind, Option.bind]
    cases castDynVal? σ dv with
    | none => rfl
    | some x => rw [ih]; cases castDynList? σ dvs <;> rfl

theorem castDynArgsFast?_eq_castDynArgs? {R : Type} {U D : Nat → Type}
    (dom : List SmtSort) (dvs : List (DynVal R U D)) :
    castDynArgsFast? dom dvs = castDynArgs? dom dvs := by
  induction dom generalizing dvs with
  | nil => cases dvs <;> rfl
  | cons σ σs ih =>
    cases dvs with
    | nil => rfl
    | cons dv dvs =>
      change Option.rec (motive := fun _ => Option (ArgsVal R U D (σ :: σs))) none
        (fun x => Option.rec (motive := fun _ => Option (ArgsVal R U D (σ :: σs))) none
          (fun tail => some (.cons x tail)) (castDynArgsFast? σs dvs)) (castDynToSort? σ dv) = _
      simp only [castDynArgs?, castDynToSort?_eq_castDynVal?, bind, Option.bind]
      cases castDynVal? σ dv with
      | none => rfl
      | some x => rw [ih dvs]; cases castDynArgs? σs dvs <;> rfl

/-! ### `BinTrie` Lookup/Insert Specification -/

private theorem land1_eq_mod2 (n : Nat) : Nat.land n 1 = n % 2 := by
  change n &&& (2 ^ 1 - 1) = n % 2
  exact Nat.and_two_pow_sub_one_eq_mod n 1

private theorem shr1_eq_div2 (n : Nat) : Nat.shiftRight n 1 = n / 2 := by
  change n >>> 1 = n / 2
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem BinTrie.getK_empty {α : Type u} (dflt : α) (j : Nat) :
    BinTrie.getK dflt .empty j = dflt := rfl

theorem BinTrie.getK_node_split {α : Type u} (dflt w : α) (l r : BinTrie α) (j : Nat) :
    BinTrie.getK dflt (.node w l r) j =
      if j = 0 then w
      else if j % 2 = 0 then BinTrie.getK dflt l (j / 2)
      else BinTrie.getK dflt r (j / 2) := by
  by_cases hj : j = 0
  · subst hj; rfl
  · have hb0 : Nat.beq j 0 = false := (nat_beq_false_iff j 0).mpr hj
    by_cases hev : j % 2 = 0
    · have hb1 : Nat.beq (Nat.land j 1) 0 = true := by
        rw [nat_beq_true_iff, land1_eq_mod2]; exact hev
      change Bool.rec (motive := fun _ => α)
        (Bool.rec (motive := fun _ => α) (BinTrie.getK dflt r (Nat.shiftRight j 1))
          (BinTrie.getK dflt l (Nat.shiftRight j 1)) (Nat.beq (Nat.land j 1) 0))
        w (Nat.beq j 0) = _
      rw [hb0]; dsimp only; rw [hb1]; dsimp only; rw [shr1_eq_div2]
      simp [hj, hev]
    · have hb1 : Nat.beq (Nat.land j 1) 0 = false := by
        rw [nat_beq_false_iff, land1_eq_mod2]; omega
      change Bool.rec (motive := fun _ => α)
        (Bool.rec (motive := fun _ => α) (BinTrie.getK dflt r (Nat.shiftRight j 1))
          (BinTrie.getK dflt l (Nat.shiftRight j 1)) (Nat.beq (Nat.land j 1) 0))
        w (Nat.beq j 0) = _
      rw [hb0]; dsimp only; rw [hb1]; dsimp only; rw [shr1_eq_div2]
      simp [hj, hev]

private theorem setAuxK_succ_zero {α : Type u} (dflt v : α) (d : Nat) (t : BinTrie α) :
    BinTrie.setAuxK dflt v (d + 1) 0 t =
      match t with | .empty => .node v .empty .empty | .node _ l r => .node v l r := by
  cases t <;> rfl

private theorem setAuxK_succ_even {α : Type u} (dflt v : α) (d i : Nat) (t : BinTrie α)
    (hi : i ≠ 0) (hev : i % 2 = 0) :
    BinTrie.setAuxK dflt v (d + 1) i t =
      match t with
      | .empty => .node dflt (BinTrie.setAuxK dflt v d (i / 2) .empty) .empty
      | .node w l r => .node w (BinTrie.setAuxK dflt v d (i / 2) l) r := by
  have hb0 : Nat.beq i 0 = false := (nat_beq_false_iff i 0).mpr hi
  have hb1 : Nat.beq (Nat.land i 1) 0 = true := by rw [nat_beq_true_iff, land1_eq_mod2]; exact hev
  cases t with
  | empty =>
    change Bool.rec (motive := fun _ => BinTrie α) (Bool.rec (motive := fun _ => BinTrie α)
      (.node dflt .empty (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) .empty))
      (.node dflt (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) .empty) .empty)
      (Nat.beq (Nat.land i 1) 0)) (.node v .empty .empty) (Nat.beq i 0) = _
    rw [hb0]; dsimp only; rw [hb1]; dsimp only; rw [shr1_eq_div2]
  | node w l r =>
    change Bool.rec (motive := fun _ => BinTrie α) (Bool.rec (motive := fun _ => BinTrie α)
      (.node w l (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) r))
      (.node w (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) l) r)
      (Nat.beq (Nat.land i 1) 0)) (.node v l r) (Nat.beq i 0) = _
    rw [hb0]; dsimp only; rw [hb1]; dsimp only; rw [shr1_eq_div2]

private theorem setAuxK_succ_odd {α : Type u} (dflt v : α) (d i : Nat) (t : BinTrie α)
    (hi : i ≠ 0) (hodd : i % 2 = 1) :
    BinTrie.setAuxK dflt v (d + 1) i t =
      match t with
      | .empty => .node dflt .empty (BinTrie.setAuxK dflt v d (i / 2) .empty)
      | .node w l r => .node w l (BinTrie.setAuxK dflt v d (i / 2) r) := by
  have hb0 : Nat.beq i 0 = false := (nat_beq_false_iff i 0).mpr hi
  have hb1 : Nat.beq (Nat.land i 1) 0 = false := by rw [nat_beq_false_iff, land1_eq_mod2]; omega
  cases t with
  | empty =>
    change Bool.rec (motive := fun _ => BinTrie α) (Bool.rec (motive := fun _ => BinTrie α)
      (.node dflt .empty (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) .empty))
      (.node dflt (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) .empty) .empty)
      (Nat.beq (Nat.land i 1) 0)) (.node v .empty .empty) (Nat.beq i 0) = _
    rw [hb0]; dsimp only; rw [hb1]; dsimp only; rw [shr1_eq_div2]
  | node w l r =>
    change Bool.rec (motive := fun _ => BinTrie α) (Bool.rec (motive := fun _ => BinTrie α)
      (.node w l (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) r))
      (.node w (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) l) r)
      (Nat.beq (Nat.land i 1) 0)) (.node v l r) (Nat.beq i 0) = _
    rw [hb0]; dsimp only; rw [hb1]; dsimp only; rw [shr1_eq_div2]

theorem BinTrie.getK_setAuxK {α : Type u} (dflt v : α) :
    ∀ (d i j : Nat) (t : BinTrie α),
      1 ≤ d → i < 2 ^ (d - 1) →
      (BinTrie.setAuxK dflt v d i t).getK dflt j = if j = i then v else t.getK dflt j
  | 0, _, _, _, hd, _ => by omega
  | d + 1, i, j, t, _, hi => by
    by_cases hi0 : i = 0
    · subst hi0; rw [setAuxK_succ_zero]
      cases t <;> rw [BinTrie.getK_node_split] <;>
        (try rw [BinTrie.getK_node_split]) <;>
        (by_cases hj : j = 0 <;> simp [hj, BinTrie.getK_empty])
    · cases d with
      | zero => simp at hi; omega
      | succ m =>
        have hiDiv : i / 2 < 2 ^ ((m + 1) - 1) := by
          rw [Nat.add_sub_cancel]; have hi' : i < 2 ^ (m + 1) := by simpa using hi
          rw [Nat.pow_succ, Nat.mul_comm] at hi'; omega
        by_cases hev : i % 2 = 0
        · rw [setAuxK_succ_even dflt v (m + 1) i t hi0 hev]
          cases t with
          | empty =>
            rw [BinTrie.getK_node_split, BinTrie.getK_empty]
            by_cases hj0 : j = 0
            · simp [hj0, Ne.symm hi0, BinTrie.getK_empty]
            · by_cases hjev : j % 2 = 0
              · rw [BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2) .empty (by omega) hiDiv]
                by_cases hji : j = i
                · subst hji; simp [hi0, hev]
                · simp [hj0, hjev, hji, show j / 2 ≠ i / 2 by omega, BinTrie.getK_empty]
              · simp [hj0, hjev, BinTrie.getK_empty, show j ≠ i by omega]
          | node w l r =>
            rw [BinTrie.getK_node_split, BinTrie.getK_node_split]
            by_cases hj0 : j = 0
            · simp [hj0, Ne.symm hi0]
            · by_cases hjev : j % 2 = 0
              · rw [BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2) l (by omega) hiDiv]
                by_cases hji : j = i
                · subst hji; simp [hi0, hev]
                · simp [hj0, hjev, hji, show j / 2 ≠ i / 2 by omega]
              · simp [hj0, hjev, show j ≠ i by omega]
        · rw [setAuxK_succ_odd dflt v (m + 1) i t hi0 (by omega)]
          cases t with
          | empty =>
            rw [BinTrie.getK_node_split, BinTrie.getK_empty]
            by_cases hj0 : j = 0
            · simp [hj0, Ne.symm hi0, BinTrie.getK_empty]
            · by_cases hjev : j % 2 = 0
              · simp [hj0, hjev, BinTrie.getK_empty, show j ≠ i by omega]
              · rw [BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2) .empty (by omega) hiDiv]
                by_cases hji : j = i
                · subst hji; simp [hi0, hev]
                · simp [hj0, hjev, hji, show j / 2 ≠ i / 2 by omega, BinTrie.getK_empty]
          | node w l r =>
            rw [BinTrie.getK_node_split, BinTrie.getK_node_split]
            by_cases hj0 : j = 0
            · simp [hj0, Ne.symm hi0]
            · by_cases hjev : j % 2 = 0
              · simp [hj0, hjev, show j ≠ i by omega]
              · rw [BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2) r (by omega) hiDiv]
                by_cases hji : j = i
                · subst hji; simp [hi0, hev]
                · simp [hj0, hjev, hji, show j / 2 ≠ i / 2 by omega]

theorem BinTrie.getK_setK {α : Type u} (dflt v : α) {i : Nat} (hi : i < 2 ^ 32)
    (j : Nat) (t : BinTrie α) :
    (BinTrie.setK dflt v i t).getK dflt j = if j = i then v else t.getK dflt j :=
  BinTrie.getK_setAuxK dflt v 33 i j t (by decide) hi

/-! ### 8-Element Paged `BinTrie` Builder Specification -/

private theorem setTrie1K_eq {α : Type u} (dflt v : α) (t : BinTrie α) :
    setTrie1K v t = BinTrie.setAuxK dflt v 1 0 t := by cases t <;> rfl

private theorem setTrie2K_eq {α : Type u} (dflt v : α) {i : Nat} (hi : i < 2) (t : BinTrie α) :
    setTrie2K dflt v i t = BinTrie.setAuxK dflt v 2 i t := by
  match i, hi with
  | 0, _ => cases t <;> rfl
  | 1, _ =>
    cases t with
    | empty => rfl
    | node w l r => erw [setTrie2K, setTrie1K_eq dflt]; rfl

private theorem setTrie4K_eq {α : Type u} (dflt v : α) {i : Nat} (hi : i < 4) (t : BinTrie α) :
    setTrie4K dflt v i t = BinTrie.setAuxK dflt v 3 i t := by
  match i, hi with
  | 0, _ => cases t <;> rfl
  | 1, _ => cases t <;> (unfold setTrie4K; erw [setTrie2K_eq dflt v (i := 0) (by decide)]; rfl)
  | 2, _ | 3, _ =>
    cases t <;> (unfold setTrie4K; erw [setTrie2K_eq dflt v (i := 1) (by decide)]; rfl)

private theorem getK_setTrie8K {α : Type u} (dflt v : α) {i : Nat} (hi : i < 8)
    (j : Nat) (t : BinTrie α) :
    (setTrie8K dflt v i t).getK dflt j = if j = i then v else t.getK dflt j := by
  have heq : setTrie8K dflt v i t = BinTrie.setAuxK dflt v 4 i t := by
    match i, hi with
    | 0, _ => cases t <;> rfl
    | 1, _ => cases t <;> (unfold setTrie8K; erw [setTrie4K_eq dflt v (i := 0) (by decide)]; rfl)
    | 2, _ | 3, _ =>
      cases t <;> (unfold setTrie8K; erw [setTrie4K_eq dflt v (i := 1) (by decide)]; rfl)
    | 4, _ | 5, _ =>
      cases t <;> (unfold setTrie8K; erw [setTrie4K_eq dflt v (i := 2) (by decide)]; rfl)
    | 6, _ | 7, _ =>
      cases t <;> (unfold setTrie8K; erw [setTrie4K_eq dflt v (i := 3) (by decide)]; rfl)
  rw [heq]; exact BinTrie.getK_setAuxK dflt v 4 i j t (by decide) hi

private theorem shr3_eq_div8 (n : Nat) : Nat.shiftRight n 3 = n / 8 := by
  change n >>> 3 = n / 8; rw [Nat.shiftRight_eq_div_pow]

private theorem land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3

private theorem projPageSlotK_getK {α : Type u} (dflt : α) (k : Nat)
    (pages : BinTrie (BinTrie α)) :
    ∀ hi : Nat, (projPageSlotK dflt k pages).getK dflt hi = (pages.getK .empty hi).getK dflt k := by
  induction pages with
  | empty => intro hi; simp [projPageSlotK, BinTrie.getK_empty]
  | node page l r ihL ihR =>
    intro hi; change (BinTrie.node (page.getK dflt k) (projPageSlotK dflt k l)
      (projPageSlotK dflt k r)).getK dflt hi = _
    rw [BinTrie.getK_node_split, BinTrie.getK_node_split]
    by_cases h0 : hi = 0
    · simp [h0]
    · by_cases hev : hi % 2 = 0 <;> simp [h0, hev, ihL, ihR]

private theorem interleaveTrieK_getK {α : Type u} (dflt : α) (tE tO : BinTrie α) (j : Nat) :
    (interleaveTrieK dflt tE tO).getK dflt j =
      if j % 2 = 0 then tE.getK dflt (j / 2) else tO.getK dflt (j / 2) := by
  unfold interleaveTrieK; rw [BinTrie.getK_node_split]
  by_cases hj : j = 0 <;> simp [hj]

/-- Shape invariant of the 8-paged sequential `BinTrie (BinTrie α)` accumulator at step `k`. -/
def Paged8Wf {α : Type u} (k : Nat) (st : BinTrie (BinTrie α)) : Prop :=
  if k = 0 then st = .empty else ∃ cur pages, st = .node cur pages .empty

theorem paged8_zero_wf {α : Type u} : Paged8Wf 0 (.empty : BinTrie (BinTrie α)) := by
  simp [Paged8Wf]

theorem paged8_push_wf {α : Type u} (dflt v : α) {k : Nat} {st : BinTrie (BinTrie α)}
    (hwf : Paged8Wf k st) : Paged8Wf (k + 1) (pagedPush8K dflt v k st) := by
  unfold Paged8Wf at hwf ⊢; simp only [Nat.succ_ne_zero, ↓reduceIte]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte] at hwf; subst hwf; exact ⟨_, _, rfl⟩
  · simp only [hk, ↓reduceIte] at hwf; rcases hwf with ⟨cur, pages, rfl⟩
    dsimp only [pagedPush8K]; rw [(nat_beq_false_iff k 0).mpr hk]
    cases Nat.beq (Nat.land k 7) 0 <;> exact ⟨_, _, rfl⟩

theorem paged8_lookup_push {α : Type u} (dflt v : α) {k : Nat} {st : BinTrie (BinTrie α)}
    (hwf : Paged8Wf k st) (hk : k < 2 ^ 32) {c : Nat} (hc : c < k + 1) :
    pagedLookup8K dflt (Nat.shiftRight k 3) (pagedPush8K dflt v k st) c =
      if c = k then v else pagedLookup8K dflt (Nat.shiftRight (Nat.sub k 1) 3) st c := by
  by_cases hk0 : k = 0
  · subst hk0; obtain rfl : c = 0 := by omega
    have hst : st = .empty := hwf
    subst hst; rfl
  · unfold Paged8Wf at hwf; simp only [hk0, ↓reduceIte] at hwf; rcases hwf with ⟨cur, pages, rfl⟩
    have hsub1 : Nat.sub k 1 = k - 1 := rfl
    dsimp only [pagedPush8K, pagedLookup8K]
    rw [shr3_eq_div8, shr3_eq_div8, hsub1, shr3_eq_div8, land7_eq_mod8, land7_eq_mod8,
        (nat_beq_false_iff k 0).mpr hk0]
    by_cases hmod0 : k % 8 = 0
    · rw [(nat_beq_true_iff _ _).mpr hmod0]; dsimp only
      have hprev : Nat.sub (k / 8) 1 = (k - 1) / 8 := by change k / 8 - 1 = (k - 1) / 8; omega
      have hprevLt : (k - 1) / 8 < 2 ^ (30 - 1) := by omega
      rw [hprev]
      by_cases hck : c = k
      · subst hck; rw [Nat.beq_refl]; dsimp only; rw [hmod0]; simp [BinTrie.getK_node_split]
      · have hcDivLt : c / 8 < k / 8 := by omega
        rw [(nat_beq_false_iff (c / 8) (k / 8)).mpr (by omega)]; dsimp only
        rw [BinTrie.getK_setAuxK .empty cur 30 _ (c / 8) pages (by decide) hprevLt]
        by_cases hcp : c / 8 = (k - 1) / 8
        · simp [hcp, Nat.beq_refl, hck]
        · simp [hcp, (nat_beq_false_iff _ _).mpr hcp, hck]
    · rw [(nat_beq_false_iff _ _).mpr hmod0]; dsimp only
      have hdivEq : (k - 1) / 8 = k / 8 := by omega
      rw [hdivEq]
      by_cases hcd : c / 8 = k / 8
      · rw [hcd, Nat.beq_refl]; dsimp only
        rw [getK_setTrie8K dflt v (by omega) (c % 8) cur]
        by_cases hcm : c % 8 = k % 8
        · have hck : c = k := by omega
          simp [hck]
        · have hck : c ≠ k := by omega
          simp [hcm, hck]
      · rw [(nat_beq_false_iff _ _).mpr hcd]; dsimp only
        have hck : c ≠ k := by omega
        simp [hck]

theorem paged8_unpage_eq_lookup {α : Type u} (dflt : α) {n : Nat} {st : BinTrie (BinTrie α)}
    (hwf : Paged8Wf n st) (hn0 : n ≠ 0) (hn : n ≤ 2 ^ 32) {c : Nat} (hc : c < n) :
    (unpageState8K dflt n st).getK dflt c =
      pagedLookup8K dflt (Nat.shiftRight (Nat.sub n 1) 3) st c := by
  unfold Paged8Wf at hwf; simp only [hn0, ↓reduceIte] at hwf; rcases hwf with ⟨cur, pages, rfl⟩
  unfold unpageState8K; dsimp only [pagedLookup8K]
  rw [interleaveTrieK_getK, interleaveTrieK_getK, interleaveTrieK_getK,
      interleaveTrieK_getK, interleaveTrieK_getK, interleaveTrieK_getK, interleaveTrieK_getK]
  repeat rw [projPageSlotK_getK]
  have hsub : Nat.sub n 1 = n - 1 := rfl
  rw [hsub, shr3_eq_div8, shr3_eq_div8, land7_eq_mod8]
  have hhiEq : ((c / 2) / 2) / 2 = c / 8 := by omega
  have hlastLt : (n - 1) / 8 < 2 ^ (30 - 1) := by omega
  have hgetP (slot : Nat) :
      ((BinTrie.setAuxK .empty cur 30 ((n - 1) / 8) pages).getK .empty (c / 8)).getK dflt slot =
        (Bool.rec (motive := fun _ => BinTrie α) (pages.getK .empty (c / 8)) cur
          (Nat.beq (c / 8) ((n - 1) / 8))).getK dflt slot := by
    rw [BinTrie.getK_setAuxK .empty cur 30 _ (c / 8) pages (by decide) hlastLt]
    by_cases hEq : c / 8 = (n - 1) / 8
    · simp [hEq, Nat.beq_refl]
    · simp [hEq, (nat_beq_false_iff _ _).mpr hEq]
  by_cases b0 : c % 2 = 0 <;> by_cases b1 : (c / 2) % 2 = 0 <;>
    by_cases b2 : ((c / 2) / 2) % 2 = 0 <;>
    simp only [b0, b1, b2, ↓reduceIte, hhiEq, hgetP] <;>
    congr 1 <;> omega

/-! ### `dacFoldK` & `dacFoldRightK` Equivalence to Sequential Folds -/

theorem shiftRight_add_eq (x a b : Nat) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) := by
  change (x >>> a) >>> b = x >>> (a + b)
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

theorem land_pow_sub_one (s B : Nat) :
    Nat.land s (2 ^ B - 1) = s % 2 ^ B :=
  Nat.and_two_pow_sub_one_eq_mod s B

private theorem mask_double_ident (B : Nat) :
    Nat.mul (2 ^ B - 1) (Nat.add (2 ^ B - 1) 2) = 2 ^ (B + B) - 1 := by
  have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  change (2 ^ B - 1) * ((2 ^ B - 1) + 2) = 2 ^ (B + B) - 1
  rw [Nat.pow_add]
  have h1 : (2 ^ B - 1) + 2 = 2 ^ B + 1 := by omega
  rw [h1]
  have h2 : (2 ^ B - 1) * (2 ^ B + 1) = (2 ^ B - 1) * 2 ^ B + (2 ^ B - 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h2, Nat.sub_mul, Nat.one_mul]
  have hsq : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos B)
  omega

private theorem mask512K_eq {n : Nat} (hn : n = 256 + 256) : mask512K = 2 ^ n - 1 := by
  have h128 : mask128K = 2 ^ 128 - 1 := rfl
  have h256 : 128 + 128 = 256 := rfl
  unfold mask512K
  dsimp only
  rw [h128, mask_double_ident 128, h256, mask_double_ident 256, ← hn]

private theorem mask_half_ident (B : Nat) :
    Nat.shiftRight (2 ^ (B + B) - 1) B = 2 ^ B - 1 := by
  change (2 ^ (B + B) - 1) >>> B = 2 ^ B - 1
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_add]
  have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
  have hdecomp : 2 ^ B * 2 ^ B - 1 = (2 ^ B - 1) * 2 ^ B + (2 ^ B - 1) := by
    rw [Nat.sub_mul, Nat.one_mul]
    have hsq : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_right _ hpos
    omega
  rw [hdecomp, Nat.mul_comm (2 ^ B - 1) (2 ^ B), Nat.mul_add_div hpos]
  have hdiv0 : (2 ^ B - 1) / 2 ^ B = 0 := Nat.div_eq_of_lt (by omega)
  omega

theorem seqFoldK_zero {σ : Type u} (step : Nat → Nat → σ → σ) (eb bm idx s : Nat)
    (st : σ) : seqFoldK step eb bm 0 idx s st = st := rfl

theorem seqFoldK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (eb bm n idx s : Nat)
    (st : σ) :
    seqFoldK step eb bm (n + 1) idx s st =
      seqFoldK step eb bm n (idx + 1) (Nat.shiftRight s eb) (step idx (Nat.land s bm) st) := rfl

private theorem dacRunK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (bm k : Nat)
    (rem idx s halfCnt halfBits halfMask : Nat) (st : σ) :
    dacRunK step bm (k + 1) rem idx s halfCnt halfBits halfMask st =
      condK (Nat.beq rem 0) st
        (let nextCnt  := Nat.shiftRight halfCnt 1
         let nextBits := Nat.shiftRight halfBits 1
         let nextMask := Nat.shiftRight halfMask nextBits
         condK (natLeK rem halfCnt)
           (dacRunK step bm k rem idx (Nat.land s halfMask) nextCnt nextBits nextMask st)
           (let loS := Nat.land s halfMask
            let hiS := Nat.shiftRight s halfBits
            let st1 := dacRunK step bm k halfCnt idx loS nextCnt nextBits nextMask st
            dacRunK step bm k (Nat.sub rem halfCnt) (Nat.add idx halfCnt)
              hiS nextCnt nextBits nextMask st1)) := rfl

private theorem dacTopAuxK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (bm remLvl : Nat)
    (curD n s cnt bits mask : Nat) (st : σ) :
    dacTopAuxK step bm (remLvl + 1) curD n s cnt bits mask st =
      condK (natLeK n (cnt + cnt))
        (dacRunK step bm curD n 0 s cnt bits mask st)
        (dacTopAuxK step bm remLvl (curD + 1) n s (cnt + cnt) (bits + bits)
          (Nat.mul mask (Nat.add mask 2)) st) := rfl

theorem seqFoldK_add {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits baseMask : Nat)
    (a b idx s : Nat) (st : σ) :
    seqFoldK step elemBits baseMask (a + b) idx s st =
      seqFoldK step elemBits baseMask b (idx + a) (Nat.shiftRight s (elemBits * a))
        (seqFoldK step elemBits baseMask a idx s st) := by
  induction a generalizing idx s st with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero, Nat.mul_zero, seqFoldK_zero]
    change _ = seqFoldK step elemBits baseMask b idx (s >>> 0) st
    rw [Nat.shiftRight_zero]
  | succ a ih =>
    rw [Nat.succ_add, seqFoldK_succ, seqFoldK_succ,
        ih (idx + 1) (Nat.shiftRight s elemBits) (step idx (Nat.land s baseMask) st)]
    have hidx : idx + 1 + a = idx + (a + 1) := by omega
    have hsh : Nat.shiftRight (Nat.shiftRight s elemBits) (elemBits * a) =
        Nat.shiftRight s (elemBits * (a + 1)) := by
      rw [shiftRight_add_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hidx, hsh]

theorem seqFoldK_mask_congr {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits : Nat)
    (n : Nat) :
    ∀ (idx s B : Nat) (st : σ),
      elemBits * n ≤ B →
      seqFoldK step elemBits (2 ^ elemBits - 1) n idx (s % 2 ^ B) st =
        seqFoldK step elemBits (2 ^ elemBits - 1) n idx s st := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro idx s B st hB
    have heB : elemBits ≤ B := by rw [Nat.mul_succ] at hB; omega
    have hdvd : 2 ^ elemBits ∣ 2 ^ B := Nat.pow_dvd_pow 2 heB
    rw [seqFoldK_succ, seqFoldK_succ,
        land_pow_sub_one, land_pow_sub_one, Nat.mod_mod_of_dvd s hdvd]
    have hsh : Nat.shiftRight (s % 2 ^ B) elemBits =
        (Nat.shiftRight s elemBits) % 2 ^ (B - elemBits) := by
      change (s % 2 ^ B) >>> elemBits = (s >>> elemBits) % 2 ^ (B - elemBits)
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ B = 2 ^ (B - elemBits) * 2 ^ elemBits := by
        rw [← Nat.pow_add, Nat.sub_add_cancel heB]
      rw [hpow, Nat.mod_mul_left_div_self]
    rw [hsh]
    apply ih
    rw [Nat.mul_succ] at hB
    omega

private theorem dacNextSpec (elemBits k cnt bits mask : Nat)
    (hcnt : cnt = 2 ^ k) (hbits : bits = elemBits * cnt) (hmask : mask = 2 ^ bits - 1) :
    1 ≤ k →
      Nat.shiftRight cnt 1 = 2 ^ (k - 1) ∧
      Nat.shiftRight bits 1 = elemBits * Nat.shiftRight cnt 1 ∧
      Nat.shiftRight mask (Nat.shiftRight bits 1) = 2 ^ (Nat.shiftRight bits 1) - 1 := by
  intro hk; cases k with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel]
    have hc' : Nat.shiftRight cnt 1 = 2 ^ m := by
      rw [hcnt, Nat.pow_succ]; change (2 ^ m * 2) >>> 1 = 2 ^ m
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    have hb' : Nat.shiftRight bits 1 = elemBits * 2 ^ m := by
      rw [hbits, hcnt, Nat.pow_succ]; change (elemBits * (2 ^ m * 2)) >>> 1 = elemBits * 2 ^ m
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    have hm' : Nat.shiftRight mask (elemBits * 2 ^ m) = 2 ^ (elemBits * 2 ^ m) - 1 := by
      have h2b : bits = (elemBits * 2 ^ m) + (elemBits * 2 ^ m) := by
        rw [hbits, hcnt, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      rw [hmask, h2b]; exact mask_half_ident (elemBits * 2 ^ m)
    rw [hc', hb', hm']; exact ⟨rfl, rfl, rfl⟩

private theorem dacRunK_eq_seqFoldK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits : Nat) (_hEven : elemBits % 2 = 0) (_hPos : 1 ≤ elemBits) :
    ∀ (d rem idx s cnt bits mask : Nat) (st : σ),
      rem ≤ 2 ^ d →
      (1 ≤ d → cnt = 2 ^ (d - 1) ∧ bits = elemBits * cnt ∧ mask = 2 ^ bits - 1) →
      dacRunK step (2 ^ elemBits - 1) d rem idx s cnt bits mask st =
        seqFoldK step elemBits (2 ^ elemBits - 1) rem idx s st := by
  intro d; induction d with
  | zero =>
    intro rem idx s cnt bits mask st hrem _
    by_cases h0 : rem = 0
    · subst h0; rfl
    · obtain rfl : rem = 1 := by simp at hrem; omega
      rfl
  | succ k ih =>
    intro rem idx s cnt bits mask st hrem hinv
    rcases hinv (Nat.succ_pos k) with ⟨hcnt, hbits, hmask⟩
    rw [Nat.add_sub_cancel] at hcnt; rw [dacRunK_succ]
    by_cases h0 : rem = 0
    · subst h0; rfl
    · rw [(nat_beq_false_iff rem 0).mpr h0, condK_false]; dsimp only
      have nextSpec := dacNextSpec elemBits k cnt bits mask hcnt hbits hmask
      by_cases hle : rem ≤ cnt
      · rw [(natLeK_eq_true_iff rem cnt).mpr hle, condK_true,
            ih rem idx (Nat.land s mask) _ _ _ st (by rwa [← hcnt]) nextSpec,
            hmask, land_pow_sub_one]
        exact seqFoldK_mask_congr _ _ _ _ _ _ _ (by rw [hbits]; exact Nat.mul_le_mul_left _ hle)
      · rw [(natLeK_eq_false_iff rem cnt).mpr (by omega), condK_false]
        have hrem2 : rem - cnt ≤ 2 ^ k := by rw [Nat.pow_succ] at hrem; rw [hcnt]; omega
        rw [ih cnt idx (Nat.land s mask) _ _ _ st (by rw [hcnt]; exact Nat.le_refl _) nextSpec,
            hmask, land_pow_sub_one,
            seqFoldK_mask_congr step elemBits cnt idx s bits st
              (by rw [hbits]; exact Nat.le_refl _),
            ← hmask,
            ih (Nat.sub rem cnt) (Nat.add idx cnt) (Nat.shiftRight s bits) _ _ _ _ hrem2 nextSpec]
        conv => rhs; rw [show rem = cnt + (rem - cnt) by omega, seqFoldK_add]
        rw [hbits]; rfl

private theorem dacTopAuxK_eq_seqFoldK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits : Nat) (hEven : elemBits % 2 = 0) (hPos : 1 ≤ elemBits) :
    ∀ (remLvl curD n s cnt bits mask : Nat) (st : σ),
      1 ≤ curD → cnt = 2 ^ (curD - 1) → bits = elemBits * cnt →
      mask = 2 ^ bits - 1 → n ≤ 2 ^ (curD + remLvl) →
      dacTopAuxK step (2 ^ elemBits - 1) remLvl curD n s cnt bits mask st =
        seqFoldK step elemBits (2 ^ elemBits - 1) n 0 s st := by
  intro remLvl; induction remLvl with
  | zero =>
    intro curD n s cnt bits mask st _ hcnt hbits hmask hn; rw [Nat.add_zero] at hn
    exact dacRunK_eq_seqFoldK step elemBits hEven hPos curD n 0 s cnt bits mask st hn
      (fun _ => ⟨hcnt, hbits, hmask⟩)
  | succ remLvl ih =>
    intro curD n s cnt bits mask st _ hcnt hbits hmask hn; rw [dacTopAuxK_succ]
    have hcap : cnt + cnt = 2 ^ curD := by
      cases curD with
      | zero => omega
      | succ _ => rw [Nat.add_sub_cancel] at hcnt; rw [hcnt, Nat.pow_succ]; omega
    by_cases hle : n ≤ cnt + cnt
    · rw [(natLeK_eq_true_iff _ _).mpr hle, condK_true]
      exact dacRunK_eq_seqFoldK step elemBits hEven hPos curD n 0 s cnt bits mask st
        (by rwa [← hcap]) (fun _ => ⟨hcnt, hbits, hmask⟩)
    · rw [(natLeK_eq_false_iff _ _).mpr (by omega), condK_false]
      exact ih (curD + 1) n s (cnt + cnt) (bits + bits) (Nat.mul mask (Nat.add mask 2)) st
        (by omega) (by rw [Nat.add_sub_cancel, hcap]) (by rw [hbits, Nat.mul_add])
        (by rw [hmask, mask_double_ident bits])
        (by rwa [show curD + 1 + remLvl = curD + (remLvl + 1) by omega])

/-- Every `dacFoldK` call with `n ≤ 2^33` equals `seqFoldK` (`O(N log N)` kernel, sequential). -/
theorem dacFoldK_eq_seqFoldK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits baseMask : Nat) (hEven : elemBits % 2 = 0) (hPos : 1 ≤ elemBits)
    (hMask : baseMask = 2 ^ elemBits - 1) {n : Nat} (hn : n ≤ 2 ^ 33) (s : Nat) (st : σ) :
    dacFoldK step elemBits baseMask n s st =
      seqFoldK step elemBits baseMask n 0 s st := by
  subst hMask; unfold dacFoldK
  by_cases h0 : n = 0
  · subst h0; rfl
  · rw [(nat_beq_false_iff n 0).mpr h0, condK_false]
    exact dacTopAuxK_eq_seqFoldK step elemBits hEven hPos 32 1 n s 1 elemBits
      (2 ^ elemBits - 1) st (by decide) rfl (by simp) (by simp) hn

theorem seqFoldRightK_zero {σ : Type u} (step : Nat → Nat → σ → σ) (eb bm idx s : Nat)
    (st : σ) : seqFoldRightK step eb bm 0 idx s st = st := rfl

theorem seqFoldRightK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (eb bm n idx s : Nat)
    (st : σ) :
    seqFoldRightK step eb bm (n + 1) idx s st =
      step idx (Nat.land s bm)
        (seqFoldRightK step eb bm n (idx + 1) (Nat.shiftRight s eb) st) := rfl

private theorem dacRunRightK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (bm k : Nat)
    (rem idx s halfCnt halfBits halfMask : Nat) (st : σ) :
    dacRunRightK step bm (k + 1) rem idx s halfCnt halfBits halfMask st =
      condK (Nat.beq rem 0) st
        (let nextCnt  := Nat.shiftRight halfCnt 1
         let nextBits := Nat.shiftRight halfBits 1
         let nextMask := Nat.shiftRight halfMask nextBits
         condK (natLeK rem halfCnt)
           (dacRunRightK step bm k rem idx (Nat.land s halfMask) nextCnt nextBits nextMask st)
           (let loS := Nat.land s halfMask
            let hiS := Nat.shiftRight s halfBits
            let stHi := dacRunRightK step bm k (rem - halfCnt) (idx + halfCnt)
              hiS nextCnt nextBits nextMask st
            dacRunRightK step bm k halfCnt idx loS nextCnt nextBits nextMask stHi)) := rfl

private theorem dacTopRightAuxK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (bm remLvl : Nat)
    (curD n s cnt bits mask : Nat) (st : σ) :
    dacTopRightAuxK step bm (remLvl + 1) curD n s cnt bits mask st =
      condK (natLeK n (cnt + cnt))
        (dacRunRightK step bm curD n 0 s cnt bits mask st)
        (dacTopRightAuxK step bm remLvl (curD + 1) n s (cnt + cnt) (bits + bits)
          (Nat.mul mask (Nat.add mask 2)) st) := rfl

theorem seqFoldRightK_add {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits baseMask : Nat)
    (a b idx s : Nat) (st : σ) :
    seqFoldRightK step elemBits baseMask (a + b) idx s st =
      seqFoldRightK step elemBits baseMask a idx s
        (seqFoldRightK step elemBits baseMask b (idx + a)
          (Nat.shiftRight s (elemBits * a)) st) := by
  induction a generalizing idx s st with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero, Nat.mul_zero, seqFoldRightK_zero]
    change _ = seqFoldRightK step elemBits baseMask b idx (s >>> 0) st
    rw [Nat.shiftRight_zero]
  | succ a ih =>
    rw [Nat.succ_add, seqFoldRightK_succ, seqFoldRightK_succ,
        ih (idx + 1) (Nat.shiftRight s elemBits) st]
    have hidx : idx + 1 + a = idx + (a + 1) := by omega
    have hsh : Nat.shiftRight (Nat.shiftRight s elemBits) (elemBits * a) =
        Nat.shiftRight s (elemBits * (a + 1)) := by
      rw [shiftRight_add_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hidx, hsh]

theorem seqFoldRightK_mask_congr {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits : Nat)
    (n : Nat) :
    ∀ (idx s B : Nat) (st : σ),
      elemBits * n ≤ B →
      seqFoldRightK step elemBits (2 ^ elemBits - 1) n idx (s % 2 ^ B) st =
        seqFoldRightK step elemBits (2 ^ elemBits - 1) n idx s st := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro idx s B st hB
    have heB : elemBits ≤ B := by rw [Nat.mul_succ] at hB; omega
    have hdvd : 2 ^ elemBits ∣ 2 ^ B := Nat.pow_dvd_pow 2 heB
    rw [seqFoldRightK_succ, seqFoldRightK_succ,
        land_pow_sub_one, land_pow_sub_one, Nat.mod_mod_of_dvd s hdvd]
    have hsh : Nat.shiftRight (s % 2 ^ B) elemBits =
        (Nat.shiftRight s elemBits) % 2 ^ (B - elemBits) := by
      change (s % 2 ^ B) >>> elemBits = (s >>> elemBits) % 2 ^ (B - elemBits)
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ B = 2 ^ (B - elemBits) * 2 ^ elemBits := by
        rw [← Nat.pow_add, Nat.sub_add_cancel heB]
      rw [hpow, Nat.mod_mul_left_div_self]
    rw [hsh, ih (idx + 1) (Nat.shiftRight s elemBits) (B - elemBits) st
      (by rw [Nat.mul_succ] at hB; omega)]

private theorem dacRunRightK_eq_seqFoldRightK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits : Nat) (_hEven : elemBits % 2 = 0) (_hPos : 1 ≤ elemBits) :
    ∀ (d rem idx s cnt bits mask : Nat) (st : σ),
      rem ≤ 2 ^ d →
      (1 ≤ d → cnt = 2 ^ (d - 1) ∧ bits = elemBits * cnt ∧ mask = 2 ^ bits - 1) →
      dacRunRightK step (2 ^ elemBits - 1) d rem idx s cnt bits mask st =
        seqFoldRightK step elemBits (2 ^ elemBits - 1) rem idx s st := by
  intro d; induction d with
  | zero =>
    intro rem idx s cnt bits mask st hrem _
    by_cases h0 : rem = 0
    · subst h0; rfl
    · obtain rfl : rem = 1 := by simp at hrem; omega
      rfl
  | succ k ih =>
    intro rem idx s cnt bits mask st hrem hinv
    rcases hinv (Nat.succ_pos k) with ⟨hcnt, hbits, hmask⟩
    rw [Nat.add_sub_cancel] at hcnt; rw [dacRunRightK_succ]
    by_cases h0 : rem = 0
    · subst h0; rfl
    · rw [(nat_beq_false_iff rem 0).mpr h0, condK_false]; dsimp only
      have nextSpec := dacNextSpec elemBits k cnt bits mask hcnt hbits hmask
      by_cases hle : rem ≤ cnt
      · rw [(natLeK_eq_true_iff rem cnt).mpr hle, condK_true,
            ih rem idx (Nat.land s mask) _ _ _ st (by rwa [← hcnt]) nextSpec,
            hmask, land_pow_sub_one]
        exact seqFoldRightK_mask_congr _ _ _ _ _ _ _
          (by rw [hbits]; exact Nat.mul_le_mul_left _ hle)
      · rw [(natLeK_eq_false_iff rem cnt).mpr (by omega), condK_false]
        have hrem2 : rem - cnt ≤ 2 ^ k := by rw [Nat.pow_succ] at hrem; rw [hcnt]; omega
        rw [ih (rem - cnt) (idx + cnt) (Nat.shiftRight s bits) _ _ _ st hrem2 nextSpec,
            ih cnt idx (Nat.land s mask) _ _ _ _ (by rw [hcnt]; exact Nat.le_refl _) nextSpec,
            hmask, land_pow_sub_one,
            seqFoldRightK_mask_congr step elemBits cnt idx s bits _
              (by rw [hbits]; exact Nat.le_refl _)]
        conv => rhs; rw [show rem = cnt + (rem - cnt) by omega, seqFoldRightK_add]
        rw [hbits]

private theorem dacTopRightAuxK_eq_seqFoldRightK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits : Nat) (hEven : elemBits % 2 = 0) (hPos : 1 ≤ elemBits) :
    ∀ (remLvl curD n s cnt bits mask : Nat) (st : σ),
      1 ≤ curD → cnt = 2 ^ (curD - 1) → bits = elemBits * cnt →
      mask = 2 ^ bits - 1 → n ≤ 2 ^ (curD + remLvl) →
      dacTopRightAuxK step (2 ^ elemBits - 1) remLvl curD n s cnt bits mask st =
        seqFoldRightK step elemBits (2 ^ elemBits - 1) n 0 s st := by
  intro remLvl; induction remLvl with
  | zero =>
    intro curD n s cnt bits mask st _ hcnt hbits hmask hn; rw [Nat.add_zero] at hn
    exact dacRunRightK_eq_seqFoldRightK step elemBits hEven hPos curD n 0 s cnt bits mask st hn
      (fun _ => ⟨hcnt, hbits, hmask⟩)
  | succ remLvl ih =>
    intro curD n s cnt bits mask st _ hcnt hbits hmask hn; rw [dacTopRightAuxK_succ]
    have hcap : cnt + cnt = 2 ^ curD := by
      cases curD with
      | zero => omega
      | succ _ => rw [Nat.add_sub_cancel] at hcnt; rw [hcnt, Nat.pow_succ]; omega
    by_cases hle : n ≤ cnt + cnt
    · rw [(natLeK_eq_true_iff _ _).mpr hle, condK_true]
      exact dacRunRightK_eq_seqFoldRightK step elemBits hEven hPos curD n 0 s cnt bits mask st
        (by rwa [← hcap]) (fun _ => ⟨hcnt, hbits, hmask⟩)
    · rw [(natLeK_eq_false_iff _ _).mpr (by omega), condK_false]
      exact ih (curD + 1) n s (cnt + cnt) (bits + bits) (Nat.mul mask (Nat.add mask 2)) st
        (by omega) (by rw [Nat.add_sub_cancel, hcap]) (by rw [hbits, Nat.mul_add])
        (by rw [hmask, mask_double_ident bits])
        (by rwa [show curD + 1 + remLvl = curD + (remLvl + 1) by omega])

/-- Every `dacFoldRightK` call with `n ≤ 2^33` equals `seqFoldRightK`. -/
theorem dacFoldRightK_eq_seqFoldRightK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits baseMask : Nat) (hEven : elemBits % 2 = 0) (hPos : 1 ≤ elemBits)
    (hMask : baseMask = 2 ^ elemBits - 1) {n : Nat} (hn : n ≤ 2 ^ 33) (s : Nat) (st : σ) :
    dacFoldRightK step elemBits baseMask n s st =
      seqFoldRightK step elemBits baseMask n 0 s st := by
  subst hMask; unfold dacFoldRightK
  by_cases h0 : n = 0
  · subst h0; rfl
  · rw [(nat_beq_false_iff n 0).mpr h0, condK_false]
    exact dacTopRightAuxK_eq_seqFoldRightK step elemBits hEven hPos 32 1 n s 1 elemBits
      (2 ^ elemBits - 1) st (by decide) rfl (by simp) (by simp) hn

/-! ### Little-Endian Byte-Chunk & Section-Offset Lemmas -/

theorem encodeBytes_append (xs ys : List UInt8) :
    encodeBytes (xs ++ ys) = littleEndian xs + 2 ^ (8 * xs.length) * encodeBytes ys := by
  unfold encodeBytes
  rw [littleEndian_append, List.length_append, Nat.mul_add, Nat.pow_add, Nat.mul_add]
  omega

theorem shiftRight_encodeBytes_append (xs ys : List UInt8) :
    Nat.shiftRight (encodeBytes (xs ++ ys)) (8 * xs.length) = encodeBytes ys := by
  rw [encodeBytes_append]
  change (littleEndian xs + 2 ^ (8 * xs.length) * encodeBytes ys) >>> (8 * xs.length) = _
  rw [Nat.shiftRight_eq_div_pow]
  have hlt := littleEndian_lt xs
  have hpos : 0 < 2 ^ (8 * xs.length) := Nat.two_pow_pos _
  rw [Nat.mul_comm (2 ^ (8 * xs.length)), Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem land_encodeBytes_append (xs ys : List UInt8) :
    Nat.land (encodeBytes (xs ++ ys)) (2 ^ (8 * xs.length) - 1) = littleEndian xs := by
  rw [land_pow_sub_one, encodeBytes_append, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (littleEndian_lt xs)]

theorem encodeChunks_length {α : Type} (k : Nat) (enc : α → List UInt8) (xs : List α)
    (hk : ∀ x ∈ xs, (enc x).length = k) :
    (encodeChunks enc xs).length = xs.length * k := by
  rw [encodeChunks_eq_spec]
  induction xs with
  | nil => simp [encodeChunksSpec]
  | cons x xs ih =>
    simp only [encodeChunksSpec, List.length_append, List.length_cons]
    rw [hk x (List.mem_cons_self ..), ih (fun y hy => hk y (List.mem_cons_of_mem _ hy)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem encodeAlignedChunks_length {α : Type} (k : Nat) (enc : α → List UInt8) (xs : List α)
    (hk : ∀ x ∈ xs, (enc x).length = k) :
    (encodeAlignedChunks k enc xs).length = align8 (xs.length * k) := by
  unfold encodeAlignedChunks zeroPadBytes pad8Count
  rw [List.length_append, encodeChunks_length k enc xs hk, List.length_replicate]
  have hge := align8_ge (xs.length * k)
  omega

private theorem align8_add_of_mod8 {base m : Nat} (hb : base % 8 = 0) :
    align8 (base + m) = base + align8 m := by
  unfold align8
  omega

theorem littleEndian_u32ToBytesLE (w : UInt32) :
    littleEndian (u32ToBytesLE w) = w.toNat := by
  dsimp only [u32ToBytesLE, littleEndian]
  have hw : w.toNat < 4294967296 := w.toBitVec.isLt
  let q1 := w.toNat / 256
  let q2 := q1 / 256
  let q3 := q2 / 256
  have h0 : w.toUInt8.toNat = w.toNat % 256 := rfl
  have h1 : (w >>> 8).toUInt8.toNat = q1 % 256 := by
    change ((w >>> 8).toNat) % 256 = q1 % 256
    simp [q1, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (w >>> 16).toUInt8.toNat = q2 % 256 := by
    change ((w >>> 16).toNat) % 256 = q2 % 256
    simp only [UInt32.toNat_shiftRight]
    change (w.toNat >>> 16) % 256 = q2 % 256
    rw [Nat.shiftRight_eq_div_pow]
    dsimp [q2, q1]; rw [Nat.div_div_eq_div_mul]
  have h3 : (w >>> 24).toUInt8.toNat = q3 % 256 := by
    change ((w >>> 24).toNat) % 256 = q3 % 256
    simp only [UInt32.toNat_shiftRight]
    change (w.toNat >>> 24) % 256 = q3 % 256
    rw [Nat.shiftRight_eq_div_pow]
    dsimp [q3, q2, q1]; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hq3 : q3 < 256 := by
    dsimp [q3, q2, q1]; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; omega
  rw [h0, h1, h2, h3]
  dsimp [q3, q2, q1] at hq3 ⊢
  omega

theorem littleEndian_u64ToBytesLE (x : UInt64) :
    littleEndian (u64ToBytesLE x) = x.toNat := by
  unfold u64ToBytesLE
  rw [littleEndian_append, u32ToBytesLE_length, littleEndian_u32ToBytesLE,
      littleEndian_u32ToBytesLE]
  have hx : x.toNat < 18446744073709551616 := x.toBitVec.isLt
  let q := x.toNat / 4294967296
  have hq : q < 4294967296 := by dsimp [q]; omega
  have hlo : x.toUInt32.toNat = x.toNat % 4294967296 := rfl
  have hhi : (x >>> 32).toUInt32.toNat = q := by
    change ((x >>> 32).toNat) % 4294967296 = q
    rw [UInt64.toNat_shiftRight]
    change (x.toNat >>> 32) % 4294967296 = q
    rw [Nat.shiftRight_eq_div_pow]
    change q % 4294967296 = q
    exact Nat.mod_eq_of_lt hq
  rw [hlo, hhi]
  dsimp [q]
  change x.toNat % 4294967296 + 4294967296 * (x.toNat / 4294967296) = x.toNat
  omega

theorem rawRecord_fields_of_littleEndian (r : RawRecord) :
    let rec128 := littleEndian r.toBytesLE
    w32 rec128 = r.w0.toNat ∧
    w32 (Nat.shiftRight rec128 32) = r.w1.toNat ∧
    w32 (Nat.shiftRight rec128 64) = r.w2.toNat ∧
    w32 (Nat.shiftRight rec128 96) = r.w3.toNat := by
  have split32 (a b : Nat) (ha : a < 2 ^ 32) :
      w32 (a + 2 ^ 32 * b) = a ∧ Nat.shiftRight (a + 2 ^ 32 * b) 32 = b := by
    refine ⟨?_, ?_⟩
    · change (a + 2 ^ 32 * b) &&& (2 ^ 32 - 1) = a
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · change (a + 2 ^ 32 * b) >>> 32 = b
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt ha, Nat.zero_add]
  have hle : littleEndian r.toBytesLE =
      r.w0.toNat + 2 ^ 32 * (r.w1.toNat + 2 ^ 32 * (r.w2.toNat + 2 ^ 32 * r.w3.toNat)) := by
    unfold RawRecord.toBytesLE
    simp only [List.append_assoc, littleEndian_append, u32ToBytesLE_length,
      littleEndian_u32ToBytesLE]
  dsimp only
  rw [hle]
  rcases split32 r.w0.toNat _ r.w0.toBitVec.isLt with ⟨f0, s1⟩
  rcases split32 r.w1.toNat _ r.w1.toBitVec.isLt with ⟨f1, s2⟩
  rcases split32 r.w2.toNat _ r.w2.toBitVec.isLt with ⟨f2, s3⟩
  have hw3 : r.w3.toNat < 2 ^ 32 := r.w3.toBitVec.isLt
  have f3 : w32 r.w3.toNat = r.w3.toNat := by
    change r.w3.toNat &&& (2 ^ 32 - 1) = r.w3.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw3]
  refine ⟨f0, ?_, ?_, ?_⟩
  · rwa [s1]
  · rw [show (64 : Nat) = 32 + 32 from rfl, ← shiftRight_add_eq, s1, s2]; exact f2
  · rw [show (96 : Nat) = 32 + (32 + 32) from rfl, ← shiftRight_add_eq, s1,
        ← shiftRight_add_eq, s2, s3]; exact f3

/-- Extract item `i` (`< xs.length`) of a fixed `k`-byte chunk stream
`encodeBytes (encodeChunks enc xs ++ tail)`. -/
theorem chunk_at_encodeBytes {α : Type} (k : Nat) (enc : α → List UInt8)
    (xs : List α) (tail : List UInt8)
    (hk : ∀ x ∈ xs, (enc x).length = k)
    {i : Nat} (hi : i < xs.length) :
    Nat.land (Nat.shiftRight (encodeBytes (encodeChunks enc xs ++ tail)) ((8 * k) * i))
      (2 ^ (8 * k) - 1) = littleEndian (enc xs[i]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hkx : (enc x).length = k := hk x (List.mem_cons_self ..)
    have hkRest : ∀ y ∈ xs, (enc y).length = k :=
      fun y hy => hk y (List.mem_cons_of_mem _ hy)
    have hhead : encodeChunks enc (x :: xs) ++ tail =
        enc x ++ (encodeChunks enc xs ++ tail) := by
      rw [encodeChunks_eq_spec, encodeChunksSpec, ← encodeChunks_eq_spec, List.append_assoc]
    cases i with
    | zero =>
      rw [Nat.mul_zero, List.getElem_cons_zero, hhead]
      change Nat.land (encodeBytes (enc x ++ (encodeChunks enc xs ++ tail)))
        (2 ^ (8 * k) - 1) = littleEndian (enc x)
      rw [← hkx, land_encodeBytes_append]
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      rw [List.getElem_cons_succ, hhead]
      have hmul : (8 * k) * (i' + 1) = 8 * (enc x).length + (8 * k) * i' := by
        rw [hkx, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hmul, ← shiftRight_add_eq, shiftRight_encodeBytes_append]
      exact ih hkRest hi'

/-- Exact decomposition of `Prob.toBytes ++ tail` into section offsets matching
`ProbHeader.layout`. -/
theorem prob_sections_encodeBytes {p : Prob} (hwf : p.WellFramed) (tail : List UInt8) :
    let lay := p.header.layout
    let in0n := encodeBytes (p.toBytes ++ tail)
    p.toBytes.length = lay.totalBytes ∧
    p.header.probBytes.toNat = lay.totalBytes ∧
    probHdrBitsK in0n = littleEndian (encodeChunks u32ToBytesLE p.header.toWords.toList) ∧
    (∀ k (hk : k < 16), hdrWordK (probHdrBitsK in0n) k = (p.header.toWords[k]).toNat) ∧
    Nat.shiftRight in0n (8 * lay.sortOff) =
      encodeBytes (encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList ++
        encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList ++
        encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
        encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.symOff) =
      encodeBytes (encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList ++
        encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
        encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.nodeOff) =
      encodeBytes (encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
        encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.poolOff) =
      encodeBytes (encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
        encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.litOff) =
      encodeBytes (encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.assertOff) =
      encodeBytes (encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.lemmaOff) =
      encodeBytes (encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
        encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ tail) := by
  unfold Prob.WellFramed Prob.wellFramedB at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hSorts⟩, hSyms⟩, hNodes⟩, hPool⟩, hLit⟩,
    hAsserts⟩, hLemmas⟩, hDt⟩, hProbB⟩, _⟩
  let s0 := encodeChunks u32ToBytesLE p.header.toWords.toList
  let s1 := encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList
  let s2 := encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList
  let s3 := encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList
  let s4 := encodeAlignedChunks 4 u32ToBytesLE p.pool.toList
  let s5 := encodeAlignedChunks 8 u64ToBytesLE p.lits.toList
  let s6 := encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList
  let s7 := encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList
  let s8 := encodeAlignedChunks 4 u32ToBytesLE p.dt.toList
  have hcatAll : p.toBytes ++ tail =
      s0 ++ (s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7 ++ (s8 ++ tail)))))))) := by
    unfold Prob.toBytes; dsimp only [s0, s1, s2, s3, s4, s5, s6, s7, s8]
    simp only [List.append_assoc]
  have hl0 : s0.length = 64 := by
    dsimp [s0]; rw [encodeChunks_length 4 u32ToBytesLE _ (fun _ _ => rfl)]
    rw [show p.header.toWords.toList.length = 16 by simpa using ProbHeader.toWords_size p.header]
  have hl1 : s1.length = align8 (p.header.nSorts.toNat * recordBytes) := by
    dsimp [s1]; rw [encodeAlignedChunks_length recordBytes SortRec.toBytesLE _ (fun _ _ => rfl)]
    simp [hSorts]
  have hl2 : s2.length = align8 (p.header.nSyms.toNat * recordBytes) := by
    dsimp [s2]; rw [encodeAlignedChunks_length recordBytes SymRec.toBytesLE _ (fun _ _ => rfl)]
    simp [hSyms]
  have hl3 : s3.length = align8 (p.header.nNodes.toNat * recordBytes) := by
    dsimp [s3]; rw [encodeAlignedChunks_length recordBytes NodeRec.toBytesLE _ (fun _ _ => rfl)]
    simp [hNodes]
  have hl4 : s4.length = align8 (p.header.nPool.toNat * 4) := by
    dsimp [s4]; rw [encodeAlignedChunks_length 4 u32ToBytesLE _ (fun _ _ => rfl)]; simp [hPool]
  have hl5 : s5.length = align8 (p.header.nLit.toNat * 8) := by
    dsimp [s5]; rw [encodeAlignedChunks_length 8 u64ToBytesLE _ (fun _ _ => rfl)]; simp [hLit]
  have hl6 : s6.length = align8 (p.header.nAsserts.toNat * 4) := by
    dsimp [s6]; rw [encodeAlignedChunks_length 4 u32ToBytesLE _ (fun _ _ => rfl)]; simp [hAsserts]
  have hl7 : s7.length = align8 (p.header.nLemmas.toNat * 4) := by
    dsimp [s7]; rw [encodeAlignedChunks_length 4 u32ToBytesLE _ (fun _ _ => rfl)]; simp [hLemmas]
  have hl8 : s8.length = align8 (p.header.nDt.toNat * 4) := by
    dsimp [s8]; rw [encodeAlignedChunks_length 4 u32ToBytesLE _ (fun _ _ => rfl)]; simp [hDt]
  let lay := p.header.layout
  have ho1 : lay.sortOff = s0.length := by rw [hl0]; rfl
  have ho2 : lay.symOff = (s0 ++ s1).length := by
    rw [List.length_append, ← ho1, hl1]; exact align8_add_of_mod8 rfl
  have ho3 : lay.nodeOff = (s0 ++ s1 ++ s2).length := by
    rw [List.length_append, ← ho2, hl2]; exact align8_add_of_mod8 (align8_mod _)
  have ho4 : lay.poolOff = (s0 ++ s1 ++ s2 ++ s3).length := by
    rw [List.length_append, ← ho3, hl3]; exact align8_add_of_mod8 (align8_mod _)
  have ho5 : lay.litOff = (s0 ++ s1 ++ s2 ++ s3 ++ s4).length := by
    rw [List.length_append, ← ho4, hl4]; exact align8_add_of_mod8 (align8_mod _)
  have ho6 : lay.assertOff = (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length := by
    rw [List.length_append, ← ho5, hl5]; exact align8_add_of_mod8 (align8_mod _)
  have ho7 : lay.lemmaOff = (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length := by
    rw [List.length_append, ← ho6, hl6]; exact align8_add_of_mod8 (align8_mod _)
  have ho8 : lay.dtOff = (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7).length := by
    rw [List.length_append, ← ho7, hl7]; exact align8_add_of_mod8 (align8_mod _)
  have hoT : lay.totalBytes = p.toBytes.length := by
    have htbLen : p.toBytes.length =
        (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8).length := by
      unfold Prob.toBytes; dsimp only [s0, s1, s2, s3, s4, s5, s6, s7, s8]
    rw [htbLen, List.length_append, ← ho8, hl8]; exact align8_add_of_mod8 (align8_mod _)
  let rest0 := s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7 ++ (s8 ++ tail)))))))
  have hhdrBits : probHdrBitsK (encodeBytes (p.toBytes ++ tail)) = littleEndian s0 := by
    have hmask : mask512K = 2 ^ (8 * s0.length) - 1 := mask512K_eq (by rw [hl0])
    unfold probHdrBitsK; rw [hcatAll, hmask]; exact land_encodeBytes_append s0 rest0
  have hhdrWords : ∀ k (hk : k < 16),
      hdrWordK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) k =
        (p.header.toWords[k]'(by rw [ProbHeader.toWords_size]; exact hk)).toNat := by
    intro k hk
    have hlenW : k < p.header.toWords.toList.length := by simpa [ProbHeader.toWords_size] using hk
    have hchunk := chunk_at_encodeBytes 4 u32ToBytesLE p.header.toWords.toList rest0
      (fun _ _ => rfl) hlenW
    rw [littleEndian_u32ToBytesLE] at hchunk; rw [hhdrBits]
    have hhdrEq : hdrWordK (littleEndian s0) k =
        Nat.land (Nat.shiftRight (encodeBytes (s0 ++ rest0)) (32 * k)) (2 ^ 32 - 1) := by
      unfold hdrWordK w32
      have hbits0 : 32 * k + 32 ≤ 8 * s0.length := by rw [hl0]; omega
      have hdvd : 2 ^ 32 ∣ 2 ^ (8 * s0.length - 32 * k) := Nat.pow_dvd_pow 2 (by omega)
      rw [encodeBytes_append s0 rest0]
      change ((littleEndian s0 >>> (32 * k)) &&& (2 ^ 32 - 1)) =
        (((littleEndian s0 + 2 ^ (8 * s0.length) * encodeBytes rest0) >>> (32 * k)) &&&
          (2 ^ 32 - 1))
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      have hpowSplit : 2 ^ (8 * s0.length) = 2 ^ (32 * k) * 2 ^ (8 * s0.length - 32 * k) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpowSplit, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (32 * k)),
          ← Nat.mod_mod_of_dvd
            (littleEndian s0 / 2 ^ (32 * k) + 2 ^ (8 * s0.length - 32 * k) * encodeBytes rest0)
            hdvd,
          Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ hdvd]
    rw [hhdrEq]; exact hchunk
  have hshPre (pre suf : List UInt8) (hc : p.toBytes ++ tail = pre ++ suf) :
      Nat.shiftRight (encodeBytes (p.toBytes ++ tail)) (8 * pre.length) = encodeBytes suf := by
    rw [hc]; exact shiftRight_encodeBytes_append pre suf
  refine ⟨hoT.symm, hProbB, hhdrBits, hhdrWords, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho1]; exact hshPre s0
      (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ tail)
      (by rw [hcatAll]; simp only [List.append_assoc])
  · rw [ho2]; exact hshPre (s0 ++ s1)
      (s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ tail)
      (by rw [hcatAll]; simp only [List.append_assoc])
  · rw [ho3]; exact hshPre (s0 ++ s1 ++ s2)
      (s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ tail)
      (by rw [hcatAll]; simp only [List.append_assoc])
  · rw [ho4]; exact hshPre (s0 ++ s1 ++ s2 ++ s3)
      (s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ tail)
      (by rw [hcatAll]; simp only [List.append_assoc])
  · rw [ho5]; exact hshPre (s0 ++ s1 ++ s2 ++ s3 ++ s4)
      (s5 ++ s6 ++ s7 ++ s8 ++ tail)
      (by rw [hcatAll]; simp only [List.append_assoc])
  · rw [ho6]; exact hshPre (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5)
      (s6 ++ s7 ++ s8 ++ tail)
      (by rw [hcatAll]; simp only [List.append_assoc])
  · rw [ho7]; exact hshPre (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6)
      (s7 ++ s8 ++ tail)
      (by rw [hcatAll]; simp only [List.append_assoc])

/-- `romSliceK b.n` equals `encodeBytes rom` whenever `b.Valid` and
`splitIn0 b.toList = some (p, rom)`. -/
theorem romSliceK_eq_encodeBytes (b : SizedBytes) (hv : b.Valid) {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom)) :
    romSliceK b.n = encodeBytes rom := by
  rcases eq_append_of_splitIn0 hd with ⟨hwf, _, hcat⟩
  have hbn : b.n = encodeBytes (p.toBytes ++ rom) := by
    have h1 := congrArg SizedBytes.n (SizedBytes.ofList_toList hv)
    simpa [SizedBytes.ofList, ← hcat] using h1.symm
  rw [hbn]
  rcases prob_sections_encodeBytes hwf rom with ⟨hplen, hprobB, _, hwords, _⟩
  unfold romSliceK probBytesK
  have hw10 := hwords 10 (by decide)
  change hdrWordK (probHdrBitsK (encodeBytes (p.toBytes ++ rom))) 10 =
    p.header.probBytes.toNat at hw10
  rw [hw10, hprobB, ← hplen]
  exact shiftRight_encodeBytes_append p.toBytes rom

/-- Section byte offset readers on `probHdrBitsK` match `p.header.layout` identically. -/
theorem hdr_offsets_eq_layout {p : Prob} (hwf : p.WellFramed) (tail : List UInt8) :
    let hdr := probHdrBitsK (encodeBytes (p.toBytes ++ tail))
    let lay := p.header.layout
    symOffBytesOfHdrK hdr = lay.symOff ∧
    nodeOffBytesOfHdrK hdr = lay.nodeOff ∧
    poolOffBytesOfHdrK hdr = lay.poolOff ∧
    litOffBytesOfHdrK hdr = lay.litOff ∧
    assertOffBytesOfHdrK hdr = lay.assertOff ∧
    lemmaOffBytesOfHdrK hdr = lay.lemmaOff ∧
    dtOffBytesOfHdrK hdr = lay.dtOff ∧
    totalOffBytesOfHdrK hdr = lay.totalBytes := by
  rcases prob_sections_encodeBytes hwf tail with ⟨_, _, _, hwords, _⟩
  have w (k : Nat) (hk : k < 16) : hdrWordK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) k =
      (p.header.toWords[k]'(by rw [ProbHeader.toWords_size]; exact hk)).toNat := hwords k hk
  dsimp only
  have hSym : symOffBytesOfHdrK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) =
      p.header.layout.symOff := by
    unfold symOffBytesOfHdrK ProbHeader.layout; rw [align8K_eq_align8, w 2 (by decide)]; rfl
  have hNode : nodeOffBytesOfHdrK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) =
      p.header.layout.nodeOff := by
    unfold nodeOffBytesOfHdrK; rw [align8K_eq_align8, hSym, w 3 (by decide)]; rfl
  have hPool : poolOffBytesOfHdrK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) =
      p.header.layout.poolOff := by
    unfold poolOffBytesOfHdrK; rw [align8K_eq_align8, hNode, w 4 (by decide)]; rfl
  have hLit : litOffBytesOfHdrK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) =
      p.header.layout.litOff := by
    unfold litOffBytesOfHdrK; rw [align8K_eq_align8, hPool, w 5 (by decide)]; rfl
  have hAssert : assertOffBytesOfHdrK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) =
      p.header.layout.assertOff := by
    unfold assertOffBytesOfHdrK; rw [align8K_eq_align8, hLit, w 6 (by decide)]; rfl
  have hLemma : lemmaOffBytesOfHdrK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) =
      p.header.layout.lemmaOff := by
    unfold lemmaOffBytesOfHdrK; rw [align8K_eq_align8, hAssert, w 7 (by decide)]; rfl
  have hDt : dtOffBytesOfHdrK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) =
      p.header.layout.dtOff := by
    unfold dtOffBytesOfHdrK; rw [align8K_eq_align8, hLemma, w 8 (by decide)]; rfl
  have hTot : totalOffBytesOfHdrK (probHdrBitsK (encodeBytes (p.toBytes ++ tail))) =
      p.header.layout.totalBytes := by
    unfold totalOffBytesOfHdrK; rw [align8K_eq_align8, hDt, w 9 (by decide)]; rfl
  exact ⟨hSym, hNode, hPool, hLit, hAssert, hLemma, hDt, hTot⟩

/-! ### `rarrayOfArrayD`, `buildU32TrieK`, `buildU64TrieK`, and Fold Helpers -/

private theorem foldlK_eq_foldl {α : Type} (op : α → α → α) :
    ∀ (xs : List α) (acc : α), foldlK op xs acc = xs.foldl op acc
  | [], _ => rfl
  | y :: ys, acc => foldlK_eq_foldl op ys (op acc y)

private theorem foldl_eq_foldLeft1 {α : Type} (op : α → α → α) (unit : α) :
    ∀ (xs : List α) (acc : α), xs.foldl op acc = foldLeft1 op unit (acc :: xs)
  | [], _ => by unfold foldLeft1; rfl
  | y :: ys, acc => by
    rw [List.foldl_cons, foldl_eq_foldLeft1 op unit ys (op acc y)]
    conv => rhs; unfold foldLeft1

theorem foldLeft1K_eq_foldLeft1 {α : Type} (op : α → α → α) (unit : α) :
    ∀ (xs : List α), foldLeft1K op unit xs = foldLeft1 op unit xs
  | [] => by unfold foldLeft1K foldLeft1; rfl
  | x :: xs => (foldlK_eq_foldl op xs x).trans (foldl_eq_foldLeft1 op unit xs x)

private theorem rarrayBuildK_get {α : Type u} (arr : Array α) (dflt : α) :
    ∀ (fuel lo hi i : Nat) (_ : lo ≤ i) (hhi : i < hi) (hsz : hi ≤ arr.size)
      (_ : hi - lo ≤ fuel + 1),
      (rarrayBuildK arr dflt fuel lo hi).get i = arr[i]'(Nat.lt_of_lt_of_le hhi hsz)
  | 0, lo, hi, i, hlo, hhi, hsz, hfuel => by
    obtain rfl : i = lo := by omega
    have hlt : i < arr.size := Nat.lt_of_lt_of_le hhi hsz
    change (arr[i]?.getD dflt) = arr[i]
    rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
  | fuel + 1, lo, hi, i, hlo, hhi, hsz, hfuel => by
    unfold rarrayBuildK
    by_cases h1 : hi ≤ lo + 1
    · simp only [h1, ↓reduceIte]; obtain rfl : i = lo := by omega
      have hlt : i < arr.size := Nat.lt_of_lt_of_le hhi hsz
      change (arr[i]?.getD dflt) = arr[i]
      rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [h1, ↓reduceIte]; let mid := (lo + hi) / 2
      change Bool.rec (motive := fun _ => α)
        ((rarrayBuildK arr dflt fuel lo mid).get i)
        ((rarrayBuildK arr dflt fuel mid hi).get i) (Nat.ble mid i) = _
      by_cases hmid : mid ≤ i
      · rw [Nat.ble_eq.mpr hmid]
        exact rarrayBuildK_get arr dflt fuel mid hi i hmid hhi hsz (by omega)
      · have hble : Nat.ble mid i = false := by
          cases hb : Nat.ble mid i <;> first | rfl | exact absurd (Nat.ble_eq.mp hb) hmid
        rw [hble]
        exact rarrayBuildK_get arr dflt fuel lo mid i hlo (by omega) (by omega) (by omega)

theorem rarrayOfArrayD_get {α : Type u} (arr : Array α) (dflt : α) {i : Nat} (hi : i < arr.size) :
    (rarrayOfArrayD arr dflt).get i = arr[i] := by
  unfold rarrayOfArrayD
  have hne : (arr.size == 0) = false :=
    Bool.eq_false_iff.mpr fun h => by have := beq_iff_eq.mp h; omega
  rw [hne]
  exact rarrayBuildK_get arr dflt arr.size 0 arr.size i (Nat.zero_le _) hi
    (Nat.le_refl _) (by omega)

end

end LeanQbe.T.Examples.Cpc.Wire
