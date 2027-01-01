/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetMaybeFlushFloat

-- Tier 2 specification definitions are `@[expose] public` so external `module` consumers
-- can unfold them directly in proofs without `import all`.
@[expose] public section

/-!
# NondetMaybeFlushFloat.Extras: Vector, Estimate, Fixed-Point, & AFP Extensions

Zero-dependency extensions built on top of `NondetMaybeFlushFloat` covering ISA operations not
modeled in `lean-hardware-float` (and therefore audited against Intel SDM, Arm ASL, and
RISC-V ISA manuals + differential hardware checks rather than machine-proved against an
executable Lean hardware model):
- `mulx` (`FMULX`), `recps` (`FRECPS`), `rsqrts` (`FRSQRTS`), `scaleB` (`FSCALE`/`scalbn`),
  `abd` (`FABD`), `xorsign` (`fsgnjx`), `negAFP`/`absAFP` (`FEAT_AFP` `FPCR.AH = 1`);
- `recipEst` (`RCPSS`/`FRECPE`/`vfrec7`) & `rsqrtEst` (`RSQRTSS`/`FRSQRTE`/`vfrsqrt7`):
  verified tolerances `3/8192` (SSE & Arm f32 RPRES+AH), `1/16384` (AVX-512 `VRCP14`/`VRSQRT14`),
  `1/256` (Arm ordinary), `1/128` (RVV `vfrec7`/`vfrsqrt7`); `err = 0` gives faithful `1/x` / `1/√x`,
  and `err < 0` yields `False` (never vacuous);
- Static integer rounding (`floor`/`ceil`/`tiesAway`/`tiesEven`), `roundToInt`
  (ordinary `FRINT{N,A,M,P,Z,X,I}` / `ROUNDSS` / `VRNDSCALE` with decoded scale `k`;
  note bounded `FRINT32/64{X,Z}` saturate nonfinite/out-of-range to `-2^(N-1)`),
  `ofFixed`, `toFixed`, `toIntMod` (`w = 32` for `FJCVTZS` and RISC-V `fcvtmod.w.d` before XLEN sign-ext);
- Extra 4-bit `CmpPred` constants (`ueq`, `one`, `never`, `always`);
  note AVX-512 `VRANGE` / AVX10.2 `VMINMAX` sign-override modes compose `copysign` after `minMaxNum`;
- Vector reductions: `orderedReduce`, `Tree`/`treeReduce` (fixed-format trees; SVE `FADDV` pads
  inactive lanes with `+0.0`), and `wideAdd`/`unorderedSum` (RVV `vfredusum` wider-intermediate sums;
  callers guard `vl = 0` outside since `vd[0]` is untouched, and `wideAdd` is intentionally unbounded
  above `maxFinite f` to cover arbitrary wider intermediate formats).
-/

namespace NondetFloatCore

/-! ## Extra Bit, Algebra, Rounding, & Comparison Primitives -/

def Bits.xorsign {f : Format} (x y : Bits f) : Bits f :=
  ⟨x.raw ^^^ (y.raw &&& (signMask f).raw)⟩

namespace Val

def scale (k : Rat) : Val → Val
  | .fin s q => .fin s (k * q)
  | v => v

def mulWith (inf0 : Bool → Val) : Val → Val → Val
  | .nan, _ | _, .nan => .nan
  | .inf s, .inf t => .inf (s ^^ t)
  | .inf s, .fin t y | .fin t y, .inf s => if y = 0 then inf0 (s ^^ t) else .inf (s ^^ t)
  | .fin s x, .fin t y => .fin (s ^^ t) (x * y)

abbrev mulx : Val → Val → Val := mulWith fun s => .fin s (if s then -2 else 2)
abbrev mul0 : Val → Val → Val := mulWith fun s => .fin s 0

end Val

namespace IntRnd
def floor : IntRnd := fun q t => t = q.floor
def ceil : IntRnd := fun q t => t = q.ceil
def tiesAway : IntRnd := fun q t => t = if 0 ≤ q then (q + 1 / 2).floor else (q - 1 / 2).ceil
def tiesEven : IntRnd := fun q t =>
  let n := (q + 1 / 2).floor
  t = if (n : Rat) = q + 1 / 2 ∧ n % 2 = 1 then n - 1 else n
end IntRnd

namespace CmpPred
def ueq : CmpPred := ⟨false, true, false, true⟩
def one : CmpPred := ⟨true, false, true, false⟩
def never : CmpPred := ⟨false, false, false, false⟩
def always : CmpPred := ⟨true, true, true, true⟩
end CmpPred

end NondetFloatCore

namespace NondetMaybeFlushFloat

open NondetFloatCore

/-! ## Extended Operations -/

section ExtraOps
variable {f : Format}

def mulx (a b : Bits f) : WP (Bits f) := round2 (fun x y => x.mulx y) a b
def recps (a b : Bits f) : WP (Bits f) :=
  round2 (fun x y => (Val.fin false 2).add (x.mul0 y)) a.neg b
def rsqrts (a b : Bits f) : WP (Bits f) :=
  round2 (fun x y => (Val.fin false (3 / 2)).add ((x.mul0 y).scale (1 / 2))) a.neg b
def scaleB (n : Int) (a : Bits f) : WP (Bits f) :=
  round1 (fun x => x.scale ((2 : Rat) ^ n)) a

def abd (a b : Bits f) : WP (Bits f) :=
  fun Q => sub a b fun t => if t.isNaN then qnan Q else Q t.abs

def xorsign (x y : Bits f) : WP (Bits f) := fun Q => Q (x.xorsign y)
def negAFP (a : Bits f) : WP (Bits f) := fun Q => Q a.neg ∧ (a.isNaN = true → Q a)
def absAFP (a : Bits f) : WP (Bits f) := fun Q => Q a.abs ∧ (a.isNaN = true → Q a)

def recipEst (err : Rat) (a : Bits f) : WP (Bits f) :=
  fun Q => 0 ≤ err ∧ ∀ d : Bool,
    match (Val.fin false 1).div (a.flush d).val with
    | .fin s q => ∀ e : Rat, 0 ≤ e * q → (e - q).abs ≤ err * q.abs →
        realize f (.fin e (some s)) Q
    | v => realize f v Q

def rsqrtEst (err : Rat) (a : Bits f) : WP (Bits f) :=
  fun Q => 0 ≤ err ∧ ∀ d : Bool,
    match (a.flush d).val with
    | .nan | .inf true => qnan Q
    | .inf false => Q (Bits.zero f false)
    | .fin s q =>
        if q = 0 then Q (Bits.inf f s)
        else if s then qnan Q
        else if err = 0 then
          let x := 1 / q
          realize f (.sqrt x) Q ∧ (maxFinite f * maxFinite f < x → Q (Bits.inf f false))
        else
          let lo := max 0 (1 - err)
          let hi := 1 + err
          ∀ e : Rat, 0 ≤ e → lo * lo ≤ e * e * q → e * e * q ≤ hi * hi →
            realize f (.fin e (some false)) Q

def roundToInt (rnd : IntRnd) (k : Nat) (a : Bits f) : WP (Bits f) :=
  fun Q => ∀ d : Bool,
    match (a.flush d).val with
    | .nan => qnan Q
    | .inf s => Q (Bits.inf f s)
    | .fin s q =>
        ∀ t : Int, rnd (q * (2 : Rat) ^ k) t →
          realize f (.fin ((t : Rat) * (2 : Rat) ^ (-(k : Int))) (some s)) Q

abbrev ofFixed (n : Int) (fbits : Nat) : WP (Bits f) :=
  ofRat (f := f) ((n : Rat) * (2 : Rat) ^ (-(fbits : Int)))

def toFixed (rnd : IntRnd) (signed : Bool) (w : Nat) (fbits : Nat) (a : Bits f) :
    WP (BitVec w) :=
  toIntBy (fun q => rnd (q * (2 : Rat) ^ fbits)) signed w a

def toIntMod (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => Q <| match a.toRat? with
    | none => 0#w
    | some q => BitVec.ofInt w (ratTrunc q)

end ExtraOps

/-! ## Vector Reductions (Ordered, Fixed-Format Tree, & Wide-Intermediate Sum) -/

def orderedReduce {α : Type} (op : α → α → WP α) : α → List α → WP α
  | acc, [], Q => Q acc
  | acc, x :: xs, Q => op acc x fun acc' => orderedReduce op acc' xs Q

inductive Tree (α : Type) where
  | leaf (x : α)
  | node (l r : Tree α)

def Tree.leaves {α : Type} : Tree α → List α
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

def Tree.wp {α : Type} (op : α → α → WP α) : Tree α → WP α
  | .leaf x, Q => Q x
  | .node l r, Q => l.wp op fun a => r.wp op fun b => op a b Q

def treeReduce {α : Type} (op : α → α → WP α) (xs : List α) : WP α :=
  fun Q => xs ≠ [] ∧ ∀ t : Tree α, t.leaves.Perm xs → t.wp op Q

def wideAdd (f : Format) (x y : Val) : WP Val :=
  fun Q => match x.add y with
    | .nan | .sqrt _ => Q .nan
    | .inf s => Q (.inf s)
    | .fin q zs => ∀ v, RoundsVal f q zs v → Q v

def unorderedSum {f : Format} (seed : Bits f) (xs : List (Bits f)) : WP (Bits f) :=
  fun Q => ∀ d : Bool,
    (xs = [] → Q seed) ∧
    treeReduce (wideAdd f) ((seed :: xs).map fun a => (a.flush d).val) fun v => realize f v Q

end NondetMaybeFlushFloat

end
