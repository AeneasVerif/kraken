/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Ops
public import Kraken.Mem
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Zero-Compressed 8-Way 64-Bit Word Tree Memory (`NvKit.WTree`)

Arch-free (`0` ISA/Kraken.X64/Kraken.AArch64 imports, `<= std3`) memory representation for
fast, low-RSS kernel-reduced evaluation of flat QBE programs:
- `WTree`: canonical 8-way zero-compressed tree of 64-bit little-endian words (`Nat < 2^64`),
  MSB-indexed so contiguous low-address slabs compress all trailing zero subtrees to `.zero`.
  At depth `d`, covers `8 ^ d` words (`8 ^ (d + 1)` bytes: `d = 4` is `32 KiB`, `d = 5` is
  `256 KiB`, `d = 6` is `2 MiB`).
- `sub64`: modular 64-bit subtraction putting `M64` on the LHS of `Nat.add` so symbolic `whnf`
  never unfolds `2 ^ 64` `Nat.succ` constructors.
- `WSlab`: base/depth/length slab wrapper with aligned 1/2/4/8-byte fast paths, unaligned LE
  fallback, `WSlab.ofBytes`, `WSlab.patchWords` (delta checkpoints), and structural `WSlab.beq`.
- Soundness bridge to `Kraken.Mem 64` (`WSlab.Rel`, `WSlab.load_sound`, `WSlab.store_sound`,
  `WSlab.loadBytes_eq`, `WSlab.ofBytes_rel`, `ValRep`, `TupValRep`).
-/

set_option autoImplicit false

namespace LeanQbe.T.NvKit

open Std.ExtHashMap
open LeanQbe.T

@[expose] public section

/-! ## 1. Modulus Constants, Safe Modular Arithmetic & Scalar Value Representation -/

def M8 : Nat := 256
def M16 : Nat := 65536
def M32 : Nat := 4294967296
def M64 : Nat := 18446744073709551616

theorem M8_eq : M8 = 2 ^ 8 := rfl
theorem M16_eq : M16 = 2 ^ 16 := rfl
theorem M32_eq : M32 = 2 ^ 32 := rfl
theorem M64_eq : M64 = 2 ^ 64 := rfl

private theorem add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem shr_eq (x k : Nat) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
private theorem shl_eq (x k : Nat) : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k
private theorem u8_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  change (BitVec.ofNat 8 n).toNat = n % 256; simp [BitVec.toNat_ofNat]

private theorem land_two_pow_sub_one (x n : Nat) : Nat.land x (2 ^ n - 1) = x % 2 ^ n :=
  Nat.and_two_pow_sub_one_eq_mod x n

private theorem land_7 (x : Nat) : Nat.land x 7 = x % 8 := land_two_pow_sub_one x 3
private theorem land_255 (x : Nat) : Nat.land x 255 = x % 256 := land_two_pow_sub_one x 8
private theorem land_65535 (x : Nat) : Nat.land x 65535 = x % 65536 := land_two_pow_sub_one x 16
private theorem land_u32 (x : Nat) : Nat.land x 4294967295 = x % 4294967296 :=
  land_two_pow_sub_one x 32

/-- Modular 64-bit subtraction `a - b` in `Nat` (valid for `a, b < M64`).
Puts constant `M64` on the LHS of `Nat.add` so Lean's kernel never unfolds `Nat.succ` `2^64` times
on a symbolic `a`. -/
def sub64 (a b : Nat) : Nat :=
  match Nat.ble b a with
  | true => Nat.sub a b
  | false => Nat.sub (Nat.add M64 a) b

theorem sub64_eq_bv (a b : BitVec 64) : sub64 a.toNat b.toNat = (a - b).toNat := by
  dsimp only [sub64]
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub]
  cases hle : Nat.ble b.toNat a.toNat
  · have hlt : a.toNat < b.toNat := by
      have hiff : (Nat.ble b.toNat a.toNat = true) ↔ b.toNat ≤ a.toNat := by
        rw [Nat.ble_eq]
      rw [hle] at hiff
      have hnot : ¬ (b.toNat ≤ a.toNat) := fun h => by cases hiff.mpr h
      omega
    dsimp only [M64]
    change (18446744073709551616 + a.toNat) - b.toNat = _
    omega
  · have hge : b.toNat ≤ a.toNat := Nat.le_of_ble_eq_true hle
    change a.toNat - b.toNat = _
    omega

theorem sub64_lt (a b : Nat) (ha : a < M64) (hb : b < M64) : sub64 a b < M64 := by
  dsimp only [sub64, M64] at *
  cases hle : Nat.ble b a
  · have hiff : (Nat.ble b a = true) ↔ b ≤ a := by rw [Nat.ble_eq]
    rw [hle] at hiff
    have hnot : ¬ (b ≤ a) := fun h => by cases hiff.mpr h
    change (18446744073709551616 + a) - b < _
    omega
  · have hge : b ≤ a := Nat.le_of_ble_eq_true hle
    change a - b < _
    omega

/-- Scalar memory width code for `Ty`:
`0` for `.bool`, `1`/`2`/`4`/`8` for `i8`/`i16`/`i32`/`i64`, `none` otherwise.
Dispatches via `Nat.beq` (never literal `Nat` pattern matching up to `64`). -/
def scalarMemCode : Ty → Option Nat
  | .bool => some 0
  | .bits w =>
    match Nat.beq w 64 with
    | true => some 8
    | false =>
      match Nat.beq w 32 with
      | true => some 4
      | false =>
        match Nat.beq w 16 with
        | true => some 2
        | false =>
          match Nat.beq w 8 with
          | true => some 1
          | false => none
  | _ => none

/-- Byte count corresponding to a `scalarMemCode` (`0 ↦ 1` for `.bool`, else `nb`). -/
def codeBytes (nb : Nat) : Nat :=
  match Nat.beq nb 0 with
  | true => 1
  | false => nb

theorem scalarMemCode_bits_cases {w nb : Nat} (h : scalarMemCode (.bits w) = some nb) :
    (w = 64 ∧ nb = 8) ∨ (w = 32 ∧ nb = 4) ∨ (w = 16 ∧ nb = 2) ∨ (w = 8 ∧ nb = 1) := by
  dsimp only [scalarMemCode] at h
  cases h64 : Nat.beq w 64 <;> rw [h64] at h <;> dsimp only at h
  · cases h32 : Nat.beq w 32 <;> rw [h32] at h <;> dsimp only at h
    · cases h16 : Nat.beq w 16 <;> rw [h16] at h <;> dsimp only at h
      · cases h8 : Nat.beq w 8 <;> rw [h8] at h <;> cases h
        exact Or.inr (Or.inr (Or.inr ⟨Nat.eq_of_beq_eq_true h8, rfl⟩))
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨Nat.eq_of_beq_eq_true h16, rfl⟩))
    · cases h; exact Or.inr (Or.inl ⟨Nat.eq_of_beq_eq_true h32, rfl⟩)
  · cases h; exact Or.inl ⟨Nat.eq_of_beq_eq_true h64, rfl⟩

theorem scalarMemCode_bytes {t : Ty} {nb : Nat} (h : scalarMemCode t = some nb) :
    codeBytes nb = t.bytes := by
  cases t with
  | bool => cases h; rfl
  | bits w =>
    rcases scalarMemCode_bits_cases h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | float _ => cases h
  | pair _ _ => cases h

/-- Untyped `Nat` representation of scalar QBE values (`bool` → `0`/`1`, `bits w` → `x.toNat`). -/
def ValRep : (t : Ty) → Val t → Nat → Prop
  | .bool, b, n => n = b.toNat
  | .bits _, x, n => n = x.toNat
  | .float _, _, _ => False
  | .pair _ _, _, _ => False

/-- Convert a scalar `Val t` to its canonical `Nat` representation (`0` for non-scalars). -/
def valToNat : (t : Ty) → Val t → Nat
  | .bool, b => b.toNat
  | .bits _, x => x.toNat
  | .float _, _ => 0
  | .pair _ _, _ => 0

theorem ValRep.unique {t : Ty} {v₁ v₂ : Val t} {n : Nat}
    (h₁ : ValRep t v₁ n) (h₂ : ValRep t v₂ n) : v₁ = v₂ := by
  cases t with
  | bool => dsimp only [ValRep] at h₁ h₂; cases v₁ <;> cases v₂ <;> simp_all
  | bits _ => exact BitVec.eq_of_toNat_eq (h₁.symm.trans h₂)
  | float _ => exact False.elim h₁
  | pair _ _ => exact False.elim h₁

theorem ValRep.det {t : Ty} {v : Val t} {n₁ n₂ : Nat}
    (h₁ : ValRep t v n₁) (h₂ : ValRep t v n₂) : n₁ = n₂ := by
  cases t with
  | bool => exact h₁.trans h₂.symm
  | bits _ => exact h₁.trans h₂.symm
  | float _ => exact False.elim h₁
  | pair _ _ => exact False.elim h₁

theorem ValRep.of_bool (b : Bool) : ValRep .bool b b.toNat := rfl
theorem ValRep.of_bits {w : Nat} (x : BitVec w) : ValRep (.bits w) x x.toNat := rfl

theorem ValRep.lt_M64 {a : BitVec 64} {n : Nat} (h : ValRep i64 a n) : n < M64 := by
  dsimp only [ValRep] at h; rw [h, M64_eq]; exact a.isLt

/-- Pointwise `ValRep` lifted to right-nested tuples `Tup Val ts` and flat `List Nat`. -/
def TupValRep : {ts : List Ty} → Tup Val ts → List Nat → Prop
  | [], (), ns => ns = []
  | t :: _, (v, vs), n :: ns => ValRep t v n ∧ TupValRep vs ns
  | _ :: _, _, [] => False

/-- Convert a scalar tuple `Tup Val ts` to a `List Nat`. -/
def tupToNats : {ts : List Ty} → Tup Val ts → List Nat
  | [], () => []
  | t :: _, (v, vs) => valToNat t v :: tupToNats vs

theorem TupValRep.unique : {ts : List Ty} → {xs ys : Tup Val ts} → {ns : List Nat} →
    TupValRep xs ns → TupValRep ys ns → xs = ys
  | [], (), (), _, _, _ => rfl
  | _ :: _, (_, _), (_, _), _ :: _, ⟨h1, hr1⟩, ⟨h2, hr2⟩ =>
    Prod.ext (ValRep.unique h1 h2) (TupValRep.unique hr1 hr2)

theorem TupValRep.det : {ts : List Ty} → {xs : Tup Val ts} → {ns₁ ns₂ : List Nat} →
    TupValRep xs ns₁ → TupValRep xs ns₂ → ns₁ = ns₂
  | [], (), _, _, h1, h2 => h1.trans h2.symm
  | _ :: _, (_, _), _ :: _, _ :: _, ⟨h1, hr1⟩, ⟨h2, hr2⟩ => by
    rw [ValRep.det h1 h2, TupValRep.det hr1 hr2]

/-! ## 2. Canonical 8-Way Zero-Compressed Word Tree (`WTree`) -/

/-- Canonical 8-way zero-compressed tree of 64-bit little-endian words (`Nat` in `[0, 2^64)`). -/
inductive WTree where
  | zero
  | leaf (w : Nat)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : WTree)
  deriving Repr

/-- Octal digit at depth `d` (`0` = least significant 3 bits): `(idx / 8 ^ d) % 8`. -/
def WTree.octIdx (d idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight idx (Nat.mul 3 d)) 7

theorem WTree.octIdx_eq (d idx : Nat) : WTree.octIdx d idx = (idx / 8 ^ d) % 8 := by
  dsimp only [WTree.octIdx]
  have hpow : 2 ^ (3 * d) = 8 ^ d := by
    rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
  rw [land_7, shr_eq, mul_eq, hpow]

theorem WTree.octIdx_lt (d idx : Nat) : WTree.octIdx d idx < 8 := by
  rw [WTree.octIdx_eq]; exact Nat.mod_lt _ (by decide)

/-- Canonical leaf constructor collapsing `0` to `.zero`. -/
def WTree.mkLeaf (v : Nat) : WTree :=
  match Nat.beq v 0 with
  | true => .zero
  | false => .leaf v

/-- Canonical node constructor collapsing eight `.zero` children to `.zero`. -/
def WTree.mkNode (c0 c1 c2 c3 c4 c5 c6 c7 : WTree) : WTree :=
  match c0, c1, c2, c3, c4, c5, c6, c7 with
  | .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero => .zero
  | _, _, _, _, _, _, _, _ => .node c0 c1 c2 c3 c4 c5 c6 c7

/-- Select child `r ∈ 0..7` using a 3-comparison binary `Nat.ble`/`Nat.beq` tree. -/
def WTree.pickChild (r : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : WTree) : WTree :=
  match Nat.ble r 3 with
  | true =>
    match Nat.ble r 1 with
    | true => match Nat.beq r 0 with | true => c0 | false => c1
    | false => match Nat.beq r 2 with | true => c2 | false => c3
  | false =>
    match Nat.ble r 5 with
    | true => match Nat.beq r 4 with | true => c4 | false => c5
    | false => match Nat.beq r 6 with | true => c6 | false => c7

/-- Lookup word `idx` at depth `d` (matches `t` first so `get d .zero idx = 0` is `rfl`). -/
def WTree.get (d : Nat) (t : WTree) (idx : Nat) : Nat :=
  match t with
  | .zero => 0
  | .leaf w => w
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    match d with
    | 0 => 0
    | d' + 1 =>
      WTree.get d' (WTree.pickChild (WTree.octIdx d' idx) c0 c1 c2 c3 c4 c5 c6 c7) idx

/-- Update child `r ∈ 0..7` in a node with canonical zero collapse. -/
def WTree.updNode (r : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 c' : WTree) : WTree :=
  match Nat.ble r 3 with
  | true =>
    match Nat.ble r 1 with
    | true =>
      match Nat.beq r 0 with
      | true => WTree.mkNode c' c1 c2 c3 c4 c5 c6 c7
      | false => WTree.mkNode c0 c' c2 c3 c4 c5 c6 c7
    | false =>
      match Nat.beq r 2 with
      | true => WTree.mkNode c0 c1 c' c3 c4 c5 c6 c7
      | false => WTree.mkNode c0 c1 c2 c' c4 c5 c6 c7
  | false =>
    match Nat.ble r 5 with
    | true =>
      match Nat.beq r 4 with
      | true => WTree.mkNode c0 c1 c2 c3 c' c5 c6 c7
      | false => WTree.mkNode c0 c1 c2 c3 c4 c' c6 c7
    | false =>
      match Nat.beq r 6 with
      | true => WTree.mkNode c0 c1 c2 c3 c4 c5 c' c7
      | false => WTree.mkNode c0 c1 c2 c3 c4 c5 c6 c'

/-- Update word `idx` to `v` at depth `d`, preserving zero compression. -/
def WTree.set : Nat → WTree → Nat → Nat → WTree
  | 0, _, _, v => WTree.mkLeaf v
  | d + 1, .zero, idx, v =>
    match Nat.beq v 0 with
    | true => .zero
    | false =>
      let c' := WTree.set d .zero idx v
      WTree.updNode (WTree.octIdx d idx) .zero .zero .zero .zero .zero .zero .zero .zero c'
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, idx, v =>
    let r := WTree.octIdx d idx
    let c' := WTree.set d (WTree.pickChild r c0 c1 c2 c3 c4 c5 c6 c7) idx v
    WTree.updNode r c0 c1 c2 c3 c4 c5 c6 c7 c'
  | _, t, _, _ => t

/-- Structural boolean equality on `WTree`. -/
def WTree.beq : WTree → WTree → Bool
  | .zero, .zero => true
  | .leaf a, .leaf b => Nat.beq a b
  | .node a0 a1 a2 a3 a4 a5 a6 a7, .node b0 b1 b2 b3 b4 b5 b6 b7 =>
    a0.beq b0 && a1.beq b1 && a2.beq b2 && a3.beq b3 &&
    a4.beq b4 && a5.beq b5 && a6.beq b6 && a7.beq b7
  | _, _ => false

theorem WTree.beq_eq : {a b : WTree} → a.beq b = true → a = b
  | .zero, .zero, _ => rfl
  | .leaf a, .leaf b, h => congrArg WTree.leaf (Nat.eq_of_beq_eq_true h)
  | .node a0 a1 a2 a3 a4 a5 a6 a7, .node b0 b1 b2 b3 b4 b5 b6 b7, h => by
    dsimp only [WTree.beq] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    rw [WTree.beq_eq h0, WTree.beq_eq h1, WTree.beq_eq h2, WTree.beq_eq h3,
        WTree.beq_eq h4, WTree.beq_eq h5, WTree.beq_eq h6, WTree.beq_eq h7]
  | .zero, .leaf _, h | .zero, .node _ _ _ _ _ _ _ _, h
  | .leaf _, .zero, h | .leaf _, .node _ _ _ _ _ _ _ _, h
  | .node _ _ _ _ _ _ _ _, .zero, h | .node _ _ _ _ _ _ _ _, .leaf _, h => by cases h

/-- Well-formedness of a depth-`d` `WTree`: every leaf sits at depth `0` with `w < 2^64`. -/
inductive WTree.Wf : Nat → WTree → Prop where
  | zero (d : Nat) : WTree.Wf d .zero
  | leaf {w : Nat} (hw : w < M64) : WTree.Wf 0 (.leaf w)
  | node {d c0 c1 c2 c3 c4 c5 c6 c7} :
      WTree.Wf d c0 → WTree.Wf d c1 → WTree.Wf d c2 → WTree.Wf d c3 →
      WTree.Wf d c4 → WTree.Wf d c5 → WTree.Wf d c6 → WTree.Wf d c7 →
      WTree.Wf (d + 1) (.node c0 c1 c2 c3 c4 c5 c6 c7)

/-- Computable checker for `WTree.Wf` (for validating serialized checkpoint literals). -/
def WTree.wfCheck : Nat → WTree → Bool
  | _, .zero => true
  | 0, .leaf w => Nat.ble (Nat.add w 1) M64
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.wfCheck d && c1.wfCheck d && c2.wfCheck d && c3.wfCheck d &&
    c4.wfCheck d && c5.wfCheck d && c6.wfCheck d && c7.wfCheck d
  | _, _ => false

theorem WTree.wf_of_wfCheck : ∀ {d t}, WTree.wfCheck d t = true → WTree.Wf d t
  | d, .zero, _ => .zero d
  | 0, .leaf w, h => .leaf (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h))
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, h => by
    dsimp only [WTree.wfCheck] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact .node (wf_of_wfCheck h0) (wf_of_wfCheck h1) (wf_of_wfCheck h2) (wf_of_wfCheck h3)
      (wf_of_wfCheck h4) (wf_of_wfCheck h5) (wf_of_wfCheck h6) (wf_of_wfCheck h7)
  | 0, .node _ _ _ _ _ _ _ _, h => by cases h
  | _ + 1, .leaf _, h => by cases h

private theorem WTree.mkLeaf_wf {v : Nat} (hv : v < M64) : WTree.Wf 0 (WTree.mkLeaf v) := by
  dsimp only [WTree.mkLeaf]; cases Nat.beq v 0; exact .leaf hv; exact .zero 0

private theorem WTree.mkNode_wf {d c0 c1 c2 c3 c4 c5 c6 c7}
    (h0 : WTree.Wf d c0) (h1 : WTree.Wf d c1) (h2 : WTree.Wf d c2) (h3 : WTree.Wf d c3)
    (h4 : WTree.Wf d c4) (h5 : WTree.Wf d c5) (h6 : WTree.Wf d c6) (h7 : WTree.Wf d c7) :
    WTree.Wf (d + 1) (WTree.mkNode c0 c1 c2 c3 c4 c5 c6 c7) := by
  dsimp only [WTree.mkNode]; split
  · exact .zero (d + 1)
  · exact .node h0 h1 h2 h3 h4 h5 h6 h7

theorem WTree.get_zero (d idx : Nat) : WTree.get d .zero idx = 0 := by
  cases d <;> rfl

private theorem WTree.get_mkNode (d idx : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : WTree) :
    WTree.get (d + 1) (WTree.mkNode c0 c1 c2 c3 c4 c5 c6 c7) idx =
      WTree.get d (WTree.pickChild (WTree.octIdx d idx) c0 c1 c2 c3 c4 c5 c6 c7) idx := by
  dsimp only [WTree.mkNode]; split
  · dsimp only [WTree.pickChild]
    repeat (split <;> first | simp only [WTree.get_zero] | skip)
  · rfl

private theorem WTree.updNode_wf {d r c0 c1 c2 c3 c4 c5 c6 c7 c'}
    (h0 : WTree.Wf d c0) (h1 : WTree.Wf d c1) (h2 : WTree.Wf d c2) (h3 : WTree.Wf d c3)
    (h4 : WTree.Wf d c4) (h5 : WTree.Wf d c5) (h6 : WTree.Wf d c6) (h7 : WTree.Wf d c7)
    (hc : WTree.Wf d c') :
    WTree.Wf (d + 1) (WTree.updNode r c0 c1 c2 c3 c4 c5 c6 c7 c') := by
  dsimp only [WTree.updNode]
  repeat (split <;> try exact WTree.mkNode_wf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)

private theorem WTree.pickChild_updNode_self (d r idx : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c' : WTree) (hr : r = WTree.octIdx d idx) :
    WTree.get (d + 1) (WTree.updNode r c0 c1 c2 c3 c4 c5 c6 c7 c') idx =
      WTree.get d c' idx := by
  subst hr
  dsimp only [WTree.updNode]
  cases h3 : Nat.ble (WTree.octIdx d idx) 3 <;>
    cases h1 : Nat.ble (WTree.octIdx d idx) 1 <;>
    cases h0 : Nat.beq (WTree.octIdx d idx) 0 <;>
    cases h2 : Nat.beq (WTree.octIdx d idx) 2 <;>
    cases h5 : Nat.ble (WTree.octIdx d idx) 5 <;>
    cases h4 : Nat.beq (WTree.octIdx d idx) 4 <;>
    cases h6 : Nat.beq (WTree.octIdx d idx) 6 <;>
    simp only [WTree.get_mkNode, WTree.pickChild, h3, h1, h0, h2, h5, h4, h6]

private theorem WTree.pickChild_updNode_ne (d ri rj idx : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c' : WTree)
    (hri : ri < 8) (hrj : rj < 8) (hne : ri ≠ rj) (heq : rj = WTree.octIdx d idx) :
    WTree.get (d + 1) (WTree.updNode ri c0 c1 c2 c3 c4 c5 c6 c7 c') idx =
      WTree.get d (WTree.pickChild rj c0 c1 c2 c3 c4 c5 c6 c7) idx := by
  subst heq
  have hi : ri = 0 ∨ ri = 1 ∨ ri = 2 ∨ ri = 3 ∨ ri = 4 ∨ ri = 5 ∨ ri = 6 ∨ ri = 7 := by omega
  have hj : WTree.octIdx d idx = 0 ∨ WTree.octIdx d idx = 1 ∨ WTree.octIdx d idx = 2 ∨
      WTree.octIdx d idx = 3 ∨ WTree.octIdx d idx = 4 ∨ WTree.octIdx d idx = 5 ∨
      WTree.octIdx d idx = 6 ∨ WTree.octIdx d idx = 7 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with h | h | h | h | h | h | h | h <;>
    first
    | exact absurd h.symm hne
    | (simp only [WTree.updNode, WTree.get_mkNode, h, WTree.pickChild])

theorem WTree.get_lt {d t} (hwf : WTree.Wf d t) (idx : Nat) : WTree.get d t idx < M64 := by
  induction hwf with
  | zero _ => rw [WTree.get_zero]; decide
  | leaf hw => exact hw
  | node _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    dsimp only [WTree.get, WTree.pickChild]
    repeat (split <;> first | exact ih0 | exact ih1 | exact ih2 | exact ih3
                            | exact ih4 | exact ih5 | exact ih6 | exact ih7 | skip)

theorem WTree.set_wf : ∀ {d t}, WTree.Wf d t → ∀ (idx v : Nat), v < M64 →
    WTree.Wf d (WTree.set d t idx v)
  | 0, _, _, _, _, hv => WTree.mkLeaf_wf hv
  | d + 1, .zero, _, idx, v, hv => by
    dsimp only [WTree.set]
    cases Nat.beq v 0
    · exact WTree.updNode_wf (.zero d) (.zero d) (.zero d) (.zero d)
        (.zero d) (.zero d) (.zero d) (.zero d) (WTree.set_wf (.zero d) idx v hv)
    · exact .zero (d + 1)
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, hwf, idx, v, hv => by
    cases hwf with
    | node h0 h1 h2 h3 h4 h5 h6 h7 =>
      dsimp only [WTree.set]
      refine WTree.updNode_wf h0 h1 h2 h3 h4 h5 h6 h7 ?_
      dsimp only [WTree.pickChild]
      repeat (split <;> first
        | exact WTree.set_wf h0 idx v hv | exact WTree.set_wf h1 idx v hv
        | exact WTree.set_wf h2 idx v hv | exact WTree.set_wf h3 idx v hv
        | exact WTree.set_wf h4 idx v hv | exact WTree.set_wf h5 idx v hv
        | exact WTree.set_wf h6 idx v hv | exact WTree.set_wf h7 idx v hv | skip)

theorem WTree.get_set_self : ∀ {d t}, WTree.Wf d t → ∀ (idx v : Nat),
    WTree.get d (WTree.set d t idx v) idx = v
  | 0, _, _, _, v => by
    dsimp only [WTree.set, WTree.mkLeaf]
    cases hv0 : Nat.beq v 0
    · rfl
    · exact (Nat.eq_of_beq_eq_true hv0).symm
  | d + 1, .zero, _, idx, v => by
    dsimp only [WTree.set]
    cases hv0 : Nat.beq v 0
    · rw [WTree.pickChild_updNode_self d _ idx _ _ _ _ _ _ _ _ _ rfl]
      exact WTree.get_set_self (.zero d) idx v
    · exact (Nat.eq_of_beq_eq_true hv0).symm
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, hwf, idx, v => by
    cases hwf with
    | node h0 h1 h2 h3 h4 h5 h6 h7 =>
      dsimp only [WTree.set]
      rw [WTree.pickChild_updNode_self d _ idx _ _ _ _ _ _ _ _ _ rfl]
      dsimp only [WTree.pickChild]
      repeat (split <;> first
        | exact WTree.get_set_self h0 idx v | exact WTree.get_set_self h1 idx v
        | exact WTree.get_set_self h2 idx v | exact WTree.get_set_self h3 idx v
        | exact WTree.get_set_self h4 idx v | exact WTree.get_set_self h5 idx v
        | exact WTree.get_set_self h6 idx v | exact WTree.get_set_self h7 idx v | skip)

private theorem mod_pow8_split {d i j : Nat}
    (hne : i % 8 ^ (d + 1) ≠ j % 8 ^ (d + 1))
    (hoct : WTree.octIdx d i = WTree.octIdx d j) :
    i % 8 ^ d ≠ j % 8 ^ d := by
  rw [WTree.octIdx_eq, WTree.octIdx_eq] at hoct
  intro heq
  apply hne
  have hp : 8 ^ (d + 1) = 8 ^ d * 8 := Nat.pow_succ 8 d
  have h1 : i % (8 ^ d * 8) = i % 8 ^ d + 8 ^ d * ((i / 8 ^ d) % 8) := Nat.mod_mul
  have h2 : j % (8 ^ d * 8) = j % 8 ^ d + 8 ^ d * ((j / 8 ^ d) % 8) := Nat.mod_mul
  rw [hp, h1, h2, heq, hoct]

theorem WTree.get_set_ne_mod : ∀ {d t}, WTree.Wf d t → ∀ {i j : Nat},
    i % 8 ^ d ≠ j % 8 ^ d → ∀ (v : Nat),
    WTree.get d (WTree.set d t i v) j = WTree.get d t j
  | 0, _, _, _, _, hne, _ => by simp [Nat.mod_one] at hne
  | d + 1, .zero, _, i, j, hne, v => by
    dsimp only [WTree.set]
    cases Nat.beq v 0
    · by_cases ho : WTree.octIdx d i = WTree.octIdx d j
      · rw [WTree.pickChild_updNode_self d _ j _ _ _ _ _ _ _ _ _ ho,
          WTree.get_set_ne_mod (.zero d) (mod_pow8_split hne ho) v,
          WTree.get_zero, WTree.get_zero]
      · rw [WTree.pickChild_updNode_ne d _ _ j _ _ _ _ _ _ _ _ _
              (WTree.octIdx_lt d i) (WTree.octIdx_lt d j) ho rfl]
        dsimp only [WTree.pickChild]
        repeat (split <;> first | simp only [WTree.get_zero] | skip)
    · rfl
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, hwf, i, j, hne, v => by
    cases hwf with
    | node h0 h1 h2 h3 h4 h5 h6 h7 =>
      dsimp only [WTree.set]
      by_cases ho : WTree.octIdx d i = WTree.octIdx d j
      · rw [WTree.pickChild_updNode_self d _ j _ _ _ _ _ _ _ _ _ ho]
        have hne' := mod_pow8_split hne ho
        dsimp only [WTree.get]
        rw [← ho]
        dsimp only [WTree.pickChild]
        repeat (split <;> first
          | exact WTree.get_set_ne_mod h0 hne' v | exact WTree.get_set_ne_mod h1 hne' v
          | exact WTree.get_set_ne_mod h2 hne' v | exact WTree.get_set_ne_mod h3 hne' v
          | exact WTree.get_set_ne_mod h4 hne' v | exact WTree.get_set_ne_mod h5 hne' v
          | exact WTree.get_set_ne_mod h6 hne' v | exact WTree.get_set_ne_mod h7 hne' v | skip)
      · rw [WTree.pickChild_updNode_ne d _ _ j _ _ _ _ _ _ _ _ _
              (WTree.octIdx_lt d i) (WTree.octIdx_lt d j) ho rfl]
        rfl

theorem WTree.get_set_ne {d t} (hwf : WTree.Wf d t) {i j : Nat}
    (hi : i < 8 ^ d) (hj : j < 8 ^ d) (hne : i ≠ j) (v : Nat) :
    WTree.get d (WTree.set d t i v) j = WTree.get d t j := by
  apply WTree.get_set_ne_mod hwf _ v
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]; exact hne

/-! ## 3. Word-Level Byte Operations & Generic Little-Endian Byte I/O -/

/-- Extract byte `bp` (`0 ≤ bp < 8`) of 64-bit word `w` as a `Nat` in `[0, 256)`. -/
def getWordByteNat (w bp : Nat) : Nat :=
  Nat.land (Nat.shiftRight w (Nat.shiftLeft bp 3)) 255

/-- Replace a `k`-byte slice (`mask = 2^(8*k) - 1`) at byte offset `bp` inside a 64-bit word. -/
def setWordSlice (w bp mask v : Nat) : Nat :=
  let sh := Nat.shiftLeft bp 3
  let cur := Nat.land (Nat.shiftRight w sh) mask
  Nat.add (Nat.sub w (Nat.shiftLeft cur sh)) (Nat.shiftLeft (Nat.land v mask) sh)

theorem getWordByteNat_eq (w bp : Nat) : getWordByteNat w bp = (w / 2 ^ (8 * bp)) % 256 := by
  dsimp only [getWordByteNat]
  rw [land_255, shr_eq, shl_eq, Nat.mul_comm bp (2 ^ 3)]

theorem getWordByteNat_lt (w bp : Nat) : getWordByteNat w bp < 256 := by
  rw [getWordByteNat_eq]; exact Nat.mod_lt _ (by decide)

private theorem setWordSlice_1_lt {w bp : Nat} (hw : w < M64) (hbp : bp < 8) (v : Nat) :
    setWordSlice w bp 255 v < M64 := by
  dsimp only [setWordSlice, M64] at hw ⊢
  rw [shl_eq bp 3, show 2 ^ 3 = 8 by decide, Nat.mul_comm bp 8, land_255, land_255,
    shr_eq, shl_eq, shl_eq, add_eq, sub_eq]
  have : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 ∨ bp = 5 ∨ bp = 6 ∨ bp = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem setWordSlice_1_byte {w bp bp' : Nat} (hbp : bp < 8) (hbp' : bp' < 8) (v : Nat) :
    getWordByteNat (setWordSlice w bp 255 v) bp' =
      if bp' = bp then v % 256 else getWordByteNat w bp' := by
  dsimp only [setWordSlice]
  rw [getWordByteNat_eq, getWordByteNat_eq, shl_eq bp 3, show 2 ^ 3 = 8 by decide,
    Nat.mul_comm bp 8, land_255, land_255, shr_eq, shl_eq, shl_eq, add_eq, sub_eq]
  have h1 : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 ∨ bp = 5 ∨ bp = 6 ∨ bp = 7 := by omega
  have h2 : bp' = 0 ∨ bp' = 1 ∨ bp' = 2 ∨ bp' = 3 ∨ bp' = 4 ∨ bp' = 5 ∨ bp' = 6 ∨ bp' = 7 := by
    omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> omega

/-- Read byte `off` from `WTree` as `Nat` in `[0, 256)`. -/
def WTree.getByteNat (d : Nat) (t : WTree) (off : Nat) : Nat :=
  getWordByteNat (WTree.get d t (Nat.shiftRight off 3)) (Nat.land off 7)

/-- Read byte `off` from `WTree` as `UInt8`. -/
def WTree.getByte (d : Nat) (t : WTree) (off : Nat) : UInt8 :=
  UInt8.ofNat (WTree.getByteNat d t off)

theorem WTree.getByte_toNat (d : Nat) (t : WTree) (off : Nat) :
    (WTree.getByte d t off).toNat = WTree.getByteNat d t off := by
  dsimp only [WTree.getByte, WTree.getByteNat]
  rw [u8_toNat_ofNat, Nat.mod_eq_of_lt (getWordByteNat_lt _ _)]

theorem WTree.getByte_zero (d off : Nat) : WTree.getByte d .zero off = 0 := by
  dsimp only [WTree.getByte, WTree.getByteNat, getWordByteNat]
  rw [WTree.get_zero, land_255, shr_eq, Nat.zero_div]; rfl

/-- Write byte `b` (`Nat`, low 8 bits) at byte offset `off`. -/
def WTree.setByteNat (d : Nat) (t : WTree) (off b : Nat) : WTree :=
  let wIdx := Nat.shiftRight off 3
  let bp := Nat.land off 7
  WTree.set d t wIdx (setWordSlice (WTree.get d t wIdx) bp 255 b)

/-- Write `UInt8` byte `b` at byte offset `off`. -/
def WTree.setByte (d : Nat) (t : WTree) (off : Nat) (b : UInt8) : WTree :=
  WTree.setByteNat d t off b.toNat

theorem WTree.setByteNat_wf {d t} (hwf : WTree.Wf d t) (off b : Nat) :
    WTree.Wf d (WTree.setByteNat d t off b) := by
  dsimp only [WTree.setByteNat]
  have hbp : Nat.land off 7 < 8 := by rw [land_7]; exact Nat.mod_lt _ (by decide)
  exact WTree.set_wf hwf _ _ (setWordSlice_1_lt (WTree.get_lt hwf _) hbp b)

theorem WTree.getByteNat_setByteNat_self {d t} (hwf : WTree.Wf d t) (off b : Nat) :
    WTree.getByteNat d (WTree.setByteNat d t off b) off = b % 256 := by
  dsimp only [WTree.getByteNat, WTree.setByteNat]
  rw [WTree.get_set_self hwf]
  have hbp : Nat.land off 7 < 8 := by rw [land_7]; exact Nat.mod_lt _ (by decide)
  rw [setWordSlice_1_byte hbp hbp b]; simp only [↓reduceIte]

theorem WTree.getByteNat_setByteNat_ne {d t} (hwf : WTree.Wf d t) {i j : Nat}
    (hi : i < 8 ^ (d + 1)) (hj : j < 8 ^ (d + 1)) (hne : i ≠ j) (b : Nat) :
    WTree.getByteNat d (WTree.setByteNat d t i b) j = WTree.getByteNat d t j := by
  dsimp only [WTree.getByteNat, WTree.setByteNat]
  have hp : 8 ^ (d + 1) = 8 ^ d * 8 := Nat.pow_succ 8 d
  have hsi : Nat.shiftRight i 3 = i / 8 := shr_eq i 3
  have hsj : Nat.shiftRight j 3 = j / 8 := shr_eq j 3
  have hbi : Nat.land i 7 = i % 8 := land_7 i
  have hbj : Nat.land j 7 = j % 8 := land_7 j
  by_cases hw : Nat.shiftRight i 3 = Nat.shiftRight j 3
  · rw [← hw, WTree.get_set_self hwf, setWordSlice_1_byte (by omega) (by omega) b]
    have hne' : Nat.land j 7 ≠ Nat.land i 7 := by omega
    simp only [hne', ↓reduceIte]
  · rw [WTree.get_set_ne hwf (by omega) (by omega) hw]

/-- Read `n` consecutive bytes starting at `off` as a `List UInt8`. -/
def WTree.getBytesAux (d : Nat) (t : WTree) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => WTree.getByte d t off :: WTree.getBytesAux d t (Nat.add off 1) n

/-- Write a list of bytes starting at `off`. -/
def WTree.setBytesAux (d : Nat) (t : WTree) (off : Nat) : List UInt8 → WTree
  | [] => t
  | b :: bs => WTree.setBytesAux d (WTree.setByte d t off b) (Nat.add off 1) bs

theorem WTree.getBytesAux_length (d : Nat) (t : WTree) :
    ∀ (n off : Nat), (WTree.getBytesAux d t off n).length = n
  | 0, _ => rfl
  | n + 1, off => by
    dsimp only [WTree.getBytesAux]
    rw [List.length_cons, WTree.getBytesAux_length d t n (off + 1)]

theorem WTree.getBytesAux_eq_map (d : Nat) (t : WTree) :
    ∀ (n off : Nat),
      WTree.getBytesAux d t off n = (List.range n).map (fun i => WTree.getByte d t (off + i))
  | 0, _ => rfl
  | n + 1, off => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    dsimp only [WTree.getBytesAux, Function.comp_def]
    rw [Nat.add_zero, WTree.getBytesAux_eq_map d t n (off + 1)]
    congr 1; apply List.map_congr_left; intro i _
    rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem WTree.getBytesAux_add (d : Nat) (t : WTree) :
    ∀ (a b off : Nat),
      WTree.getBytesAux d t off (a + b) =
        WTree.getBytesAux d t off a ++ WTree.getBytesAux d t (off + a) b
  | 0, b, off => by simp [WTree.getBytesAux]
  | a + 1, b, off => by
    rw [Nat.succ_add]; dsimp only [WTree.getBytesAux]
    rw [WTree.getBytesAux_add d t a b (off + 1), show off + (a + 1) = (off + 1) + a by omega]; rfl

theorem WTree.setBytesAux_wf {d t} (hwf : WTree.Wf d t) (off : Nat) (bs : List UInt8) :
    WTree.Wf d (WTree.setBytesAux d t off bs) := by
  induction bs generalizing t off with
  | nil => exact hwf
  | cons b bs ih => exact ih (WTree.setByteNat_wf hwf off b.toNat) (off + 1)

theorem WTree.getByte_setBytesAux_out {d t} (hwf : WTree.Wf d t) {off idx : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 8 ^ (d + 1)) (hidx : idx < 8 ^ (d + 1))
    (hout : idx < off ∨ off + bs.length ≤ idx) :
    WTree.getByte d (WTree.setBytesAux d t off bs) idx = WTree.getByte d t idx := by
  induction bs generalizing t off with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hout
    dsimp only [WTree.setBytesAux, WTree.setByte]
    rw [add_eq, ih (WTree.setByteNat_wf hwf off b.toNat) (by omega) (by omega)]
    dsimp only [WTree.getByte]
    rw [WTree.getByteNat_setByteNat_ne hwf (by omega) hidx (by omega) b.toNat]

theorem WTree.getByte_setBytesAux_in {d t} (hwf : WTree.Wf d t) {off k : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 8 ^ (d + 1)) (hk : k < bs.length) :
    WTree.getByte d (WTree.setBytesAux d t off bs) (off + k) = bs[k] := by
  induction bs generalizing t off k with
  | nil => simp at hk
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hk
    dsimp only [WTree.setBytesAux, WTree.setByte]
    rw [add_eq]
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      rw [WTree.getByte_setBytesAux_out (WTree.setByteNat_wf hwf off b.toNat)
            (by omega) (by omega) (by omega)]
      dsimp only [WTree.getByte]
      rw [WTree.getByteNat_setByteNat_self hwf off b.toNat,
        Nat.mod_eq_of_lt (show b.toNat < 256 from b.toBitVec.isLt)]
      exact UInt8.ofNat_toNat
    | succ k' =>
      rw [show off + (k' + 1) = (off + 1) + k' by omega]
      exact ih (WTree.setByteNat_wf hwf off b.toNat) (by omega) (by omega)

/-- Generic little-endian `n`-byte read as `Nat` (`Int.ofBytes` equivalent). -/
def WTree.loadBytesNat (d : Nat) (t : WTree) : Nat → Nat → Nat
  | _, 0 => 0
  | off, n + 1 =>
    Nat.add (WTree.getByteNat d t off)
      (Nat.shiftLeft (WTree.loadBytesNat d t (Nat.add off 1) n) 8)

/-- Generic little-endian `n`-byte write from `Nat` (`Int.toBytes` equivalent). -/
def WTree.storeBytesNat (d : Nat) (t : WTree) : Nat → Nat → Nat → WTree
  | _, 0, _ => t
  | off, n + 1, v =>
    WTree.storeBytesNat d (WTree.setByteNat d t off (Nat.land v 255))
      (Nat.add off 1) n (Nat.shiftRight v 8)

theorem WTree.loadBytesNat_eq_ofBytes (d : Nat) (t : WTree) :
    ∀ (n off : Nat),
      (WTree.loadBytesNat d t off n : Int) = Int.ofBytes (WTree.getBytesAux d t off n)
  | 0, _ => rfl
  | n + 1, off => by
    dsimp only [WTree.loadBytesNat, WTree.getBytesAux]
    rw [Int.ofBytes_cons, WTree.getByte_toNat, add_eq, add_eq, shl_eq, show 2 ^ 8 = 256 by decide]
    have ih := WTree.loadBytesNat_eq_ofBytes d t n (off + 1)
    rw [Int.natCast_add, Int.natCast_mul, ih]; omega

theorem WTree.storeBytesNat_eq_setBytesAux (d : Nat) (t : WTree) :
    ∀ (n off v : Nat),
      WTree.storeBytesNat d t off n v = WTree.setBytesAux d t off (Int.toBytes n (v : Int))
  | 0, _, _ => rfl
  | n + 1, off, v => by
    dsimp only [WTree.storeBytesNat, Int.toBytes, WTree.setBytesAux, WTree.setByte]
    rw [add_eq]
    have hlo : (Int.take (v : Int) 8).toNat.toUInt8.toNat = Nat.land v 255 := by
      rw [land_255]; dsimp only [Int.take]
      change (UInt8.ofNat ((v : Int) % (2 : Int) ^ 8).toNat).toNat = v % 256
      rw [u8_toNat_ofNat]
      have hmod : ((v : Int) % (2 : Int) ^ 8) = ((v % 256 : Nat) : Int) := by
        rw [show (2 : Int) ^ 8 = ((256 : Nat) : Int) by decide, ← Int.natCast_emod]
      rw [hmod, Int.toNat_natCast, Nat.mod_mod]
    have hhi : (v : Int) / 256 = ((Nat.shiftRight v 8 : Nat) : Int) := by
      rw [shr_eq, show 2 ^ 8 = 256 by decide, Int.natCast_ediv]; rfl
    rw [hhi, ← WTree.storeBytesNat_eq_setBytesAux d _ n (off + 1) (Nat.shiftRight v 8), hlo]

/-! ## 4. Aligned Fast Paths for 1/2/4/8-Byte Word Loads & Stores -/

/-- Fast aligned/single-word `load` for `nb ∈ {1, 2, 4, 8}` with unaligned LE fallback. -/
def WTree.loadFast (d : Nat) (t : WTree) (off nb : Nat) : Nat :=
  match Nat.beq nb 8 with
  | true =>
    match Nat.beq (Nat.land off 7) 0 with
    | true => WTree.get d t (Nat.shiftRight off 3)
    | false => WTree.loadBytesNat d t off 8
  | false =>
    match Nat.beq nb 4 with
    | true =>
      let bp := Nat.land off 7
      match Nat.ble bp 4 with
      | true =>
        Nat.land (Nat.shiftRight (WTree.get d t (Nat.shiftRight off 3)) (Nat.shiftLeft bp 3))
          4294967295
      | false => WTree.loadBytesNat d t off 4
    | false =>
      match Nat.beq nb 2 with
      | true =>
        let bp := Nat.land off 7
        match Nat.ble bp 6 with
        | true =>
          Nat.land (Nat.shiftRight (WTree.get d t (Nat.shiftRight off 3)) (Nat.shiftLeft bp 3))
            65535
        | false => WTree.loadBytesNat d t off 2
      | false =>
        match Nat.beq nb 1 with
        | true => WTree.getByteNat d t off
        | false => WTree.loadBytesNat d t off nb

/-- Fast aligned/single-word `store` for `nb ∈ {1, 2, 4, 8}` with unaligned LE fallback. -/
def WTree.storeFast (d : Nat) (t : WTree) (off nb v : Nat) : WTree :=
  match Nat.beq nb 8 with
  | true =>
    match Nat.beq (Nat.land off 7) 0 with
    | true => WTree.set d t (Nat.shiftRight off 3) (Nat.mod v M64)
    | false => WTree.storeBytesNat d t off 8 v
  | false =>
    match Nat.beq nb 4 with
    | true =>
      let bp := Nat.land off 7
      match Nat.ble bp 4 with
      | true =>
        let wIdx := Nat.shiftRight off 3
        WTree.set d t wIdx (setWordSlice (WTree.get d t wIdx) bp 4294967295 v)
      | false => WTree.storeBytesNat d t off 4 v
    | false =>
      match Nat.beq nb 2 with
      | true =>
        let bp := Nat.land off 7
        match Nat.ble bp 6 with
        | true =>
          let wIdx := Nat.shiftRight off 3
          WTree.set d t wIdx (setWordSlice (WTree.get d t wIdx) bp 65535 v)
        | false => WTree.storeBytesNat d t off 2 v
      | false =>
        match Nat.beq nb 1 with
        | true => WTree.setByteNat d t off v
        | false => WTree.storeBytesNat d t off nb v

private theorem word_decompose_2 (w bp : Nat) (hbp : bp ≤ 6) :
    (w / 2 ^ (8 * bp)) % 65536 =
      (w / 2 ^ (8 * bp)) % 256 + ((w / 2 ^ (8 * (bp + 1))) % 256) * 256 := by
  have : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 ∨ bp = 5 ∨ bp = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem word_decompose_4 (w bp : Nat) (hbp : bp ≤ 4) :
    (w / 2 ^ (8 * bp)) % 4294967296 =
      (w / 2 ^ (8 * bp)) % 256 +
      ((w / 2 ^ (8 * (bp + 1))) % 256 +
        ((w / 2 ^ (8 * (bp + 2))) % 256 +
          ((w / 2 ^ (8 * (bp + 3))) % 256) * 256) * 256) * 256 := by
  have : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem word_decompose_8 (w : Nat) (hw : w < M64) :
    w =
      w % 256 + ((w / 256) % 256 + ((w / 65536) % 256 + ((w / 16777216) % 256 +
        ((w / 4294967296) % 256 + ((w / 1099511627776) % 256 +
          ((w / 281474976710656) % 256 + ((w / 72057594037927936) % 256) * 256)
          * 256) * 256) * 256) * 256) * 256) * 256 := by
  dsimp only [M64] at hw; omega

private theorem getByteNat_same_word {d : Nat} {t : WTree} {off k : Nat} (hk : off % 8 + k < 8) :
    WTree.getByteNat d t (off + k) =
      (WTree.get d t (Nat.shiftRight off 3) / 2 ^ (8 * (off % 8 + k))) % 256 := by
  dsimp only [WTree.getByteNat]; rw [getWordByteNat_eq]
  have h1 : Nat.shiftRight (off + k) 3 = Nat.shiftRight off 3 := by
    rw [shr_eq, shr_eq]; omega
  have h2 : Nat.land (off + k) 7 = off % 8 + k := by rw [land_7]; omega
  rw [h1, h2]

theorem WTree.loadFast_eq_loadBytesNat {d t} (hwf : WTree.Wf d t) (off nb : Nat) :
    WTree.loadFast d t off nb = WTree.loadBytesNat d t off nb := by
  dsimp only [WTree.loadFast]
  cases h8 : Nat.beq nb 8
  · dsimp only; cases h4 : Nat.beq nb 4
    · dsimp only; cases h2 : Nat.beq nb 2
      · dsimp only; cases h1 : Nat.beq nb 1
        · rfl
        · have hnb := Nat.eq_of_beq_eq_true h1; subst hnb
          simp only [WTree.loadBytesNat, add_eq, shl_eq, Nat.zero_mul, Nat.add_zero]
      · have hnb := Nat.eq_of_beq_eq_true h2; subst hnb
        dsimp only; cases hbp : Nat.ble (Nat.land off 7) 6
        · rfl
        · have hbp_eq : Nat.land off 7 = off % 8 := land_7 off
          have hle : off % 8 ≤ 6 := hbp_eq ▸ Nat.le_of_ble_eq_true hbp
          simp only [WTree.loadBytesNat, add_eq, shl_eq, shr_eq, land_65535, hbp_eq,
            Nat.zero_mul, Nat.add_zero]
          rw [show (off % 8) * 2 ^ 3 = 8 * (off % 8) by omega, show 2 ^ 8 = 256 by decide]
          have g0 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 0) (by omega)
          have g1 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 1) (by omega)
          simp only [Nat.add_zero, shr_eq] at g0 g1
          rw [g0, g1]
          exact word_decompose_2 _ (off % 8) hle
    · have hnb := Nat.eq_of_beq_eq_true h4; subst hnb
      dsimp only; cases hbp : Nat.ble (Nat.land off 7) 4
      · rfl
      · have hbp_eq : Nat.land off 7 = off % 8 := land_7 off
        have hle : off % 8 ≤ 4 := hbp_eq ▸ Nat.le_of_ble_eq_true hbp
        simp only [WTree.loadBytesNat, add_eq, shl_eq, shr_eq, land_u32, hbp_eq,
          Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
        rw [show (off % 8) * 2 ^ 3 = 8 * (off % 8) by omega, show 2 ^ 8 = 256 by decide]
        have g0 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 0) (by omega)
        have g1 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 1) (by omega)
        have g2 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 2) (by omega)
        have g3 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 3) (by omega)
        simp only [Nat.add_zero, shr_eq] at g0 g1 g2 g3
        rw [g0, g1, g2, g3]
        exact word_decompose_4 _ (off % 8) hle
  · have hnb := Nat.eq_of_beq_eq_true h8; subst hnb
    dsimp only; cases h0 : Nat.beq (Nat.land off 7) 0
    · rfl
    · have hbp0 : off % 8 = 0 := land_7 off ▸ Nat.eq_of_beq_eq_true h0
      simp only [WTree.loadBytesNat, add_eq, shl_eq, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
      rw [show 2 ^ 8 = 256 by decide]
      have g0 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 0) (by omega)
      have g1 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 1) (by omega)
      have g2 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 2) (by omega)
      have g3 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 3) (by omega)
      have g4 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 4) (by omega)
      have g5 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 5) (by omega)
      have g6 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 6) (by omega)
      have g7 := getByteNat_same_word (d := d) (t := t) (off := off) (k := 7) (by omega)
      simp only [Nat.add_zero, hbp0] at g0 g1 g2 g3 g4 g5 g6 g7
      rw [g0, g1, g2, g3, g4, g5, g6, g7]
      have h0' : (2 : Nat) ^ (8 * 0) = 1 := rfl
      have h1' : (2 : Nat) ^ (8 * 1) = 256 := rfl
      have h2' : (2 : Nat) ^ (8 * 2) = 65536 := rfl
      have h3' : (2 : Nat) ^ (8 * 3) = 16777216 := rfl
      have h4' : (2 : Nat) ^ (8 * 4) = 4294967296 := rfl
      have h5' : (2 : Nat) ^ (8 * 5) = 1099511627776 := rfl
      have h6' : (2 : Nat) ^ (8 * 6) = 281474976710656 := rfl
      have h7' : (2 : Nat) ^ (8 * 7) = 72057594037927936 := rfl
      simp only [Nat.zero_add, h0', h1', h2', h3', h4', h5', h6', h7', Nat.div_one]
      exact word_decompose_8 _ (WTree.get_lt hwf _)

private theorem setWordSlice_2_lt {w bp : Nat} (hw : w < M64) (hbp : bp ≤ 6) (v : Nat) :
    setWordSlice w bp 65535 v < M64 := by
  dsimp only [setWordSlice, M64] at hw ⊢
  rw [shl_eq bp 3, show 2 ^ 3 = 8 by decide, Nat.mul_comm bp 8, land_65535, land_65535,
    shr_eq, shl_eq, shl_eq, add_eq, sub_eq]
  have : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 ∨ bp = 5 ∨ bp = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem setWordSlice_4_lt {w bp : Nat} (hw : w < M64) (hbp : bp ≤ 4) (v : Nat) :
    setWordSlice w bp 4294967295 v < M64 := by
  dsimp only [setWordSlice, M64] at hw ⊢
  rw [shl_eq bp 3, show 2 ^ 3 = 8 by decide, Nat.mul_comm bp 8, land_u32, land_u32,
    shr_eq, shl_eq, shl_eq, add_eq, sub_eq]
  have : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem setWordSlice_2_byte {w bp bp' : Nat} (hbp : bp ≤ 6) (hbp' : bp' < 8) (v : Nat) :
    getWordByteNat (setWordSlice w bp 65535 v) bp' =
      if bp' = bp then v % 256
      else if bp' = bp + 1 then (v / 256) % 256
      else getWordByteNat w bp' := by
  dsimp only [setWordSlice]
  rw [getWordByteNat_eq, getWordByteNat_eq, shl_eq bp 3, show 2 ^ 3 = 8 by decide,
    Nat.mul_comm bp 8, land_65535, land_65535, shr_eq, shl_eq, shl_eq, add_eq, sub_eq]
  have h1 : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 ∨ bp = 5 ∨ bp = 6 := by omega
  have h2 : bp' = 0 ∨ bp' = 1 ∨ bp' = 2 ∨ bp' = 3 ∨ bp' = 4 ∨ bp' = 5 ∨ bp' = 6 ∨ bp' = 7 := by
    omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> omega

private theorem setWordSlice_4_byte {w bp bp' : Nat} (hbp : bp ≤ 4) (hbp' : bp' < 8) (v : Nat) :
    getWordByteNat (setWordSlice w bp 4294967295 v) bp' =
      if bp' = bp then v % 256
      else if bp' = bp + 1 then (v / 256) % 256
      else if bp' = bp + 2 then (v / 65536) % 256
      else if bp' = bp + 3 then (v / 16777216) % 256
      else getWordByteNat w bp' := by
  dsimp only [setWordSlice]
  rw [getWordByteNat_eq, getWordByteNat_eq, shl_eq bp 3, show 2 ^ 3 = 8 by decide,
    Nat.mul_comm bp 8, land_u32, land_u32, shr_eq, shl_eq, shl_eq, add_eq, sub_eq]
  have h1 : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 := by omega
  have h2 : bp' = 0 ∨ bp' = 1 ∨ bp' = 2 ∨ bp' = 3 ∨ bp' = 4 ∨ bp' = 5 ∨ bp' = 6 ∨ bp' = 7 := by
    omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> omega

private theorem mod_M64_byte (v bp' : Nat) (hbp' : bp' < 8) :
    getWordByteNat (Nat.mod v M64) bp' = (v / 2 ^ (8 * bp')) % 256 := by
  rw [getWordByteNat_eq]; dsimp only [M64]
  change (v % 18446744073709551616) / 2 ^ (8 * bp') % 256 = _
  have : bp' = 0 ∨ bp' = 1 ∨ bp' = 2 ∨ bp' = 3 ∨ bp' = 4 ∨ bp' = 5 ∨ bp' = 6 ∨ bp' = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem WTree.storeFast_wf {d t} (hwf : WTree.Wf d t) (off nb v : Nat) :
    WTree.Wf d (WTree.storeFast d t off nb v) := by
  dsimp only [WTree.storeFast]
  have hfb : ∀ n, WTree.Wf d (WTree.storeBytesNat d t off n v) := fun n => by
    rw [WTree.storeBytesNat_eq_setBytesAux]; exact WTree.setBytesAux_wf hwf off _
  cases Nat.beq nb 8
  · cases Nat.beq nb 4
    · cases Nat.beq nb 2
      · cases Nat.beq nb 1
        · exact hfb nb
        · exact WTree.setByteNat_wf hwf off v
      · cases hbp : Nat.ble (Nat.land off 7) 6
        · exact hfb 2
        · exact WTree.set_wf hwf _ _
            (setWordSlice_2_lt (WTree.get_lt hwf _) (Nat.le_of_ble_eq_true hbp) v)
    · cases hbp : Nat.ble (Nat.land off 7) 4
      · exact hfb 4
      · exact WTree.set_wf hwf _ _
          (setWordSlice_4_lt (WTree.get_lt hwf _) (Nat.le_of_ble_eq_true hbp) v)
  · cases Nat.beq (Nat.land off 7) 0
    · exact hfb 8
    · exact WTree.set_wf hwf _ _ (Nat.mod_lt v (by decide))

private theorem toBytes_getElem?_nat (n v k : Nat) (hk : k < n) :
    (Int.toBytes n (v : Int))[k]? = some (UInt8.ofNat ((v / 2 ^ (8 * k)) % 256)) := by
  induction n generalizing v k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      dsimp only [Int.toBytes, List.getElem?_cons_zero, Int.take]
      have hmod : ((v : Int) % (2 : Int) ^ 8) = ((v % 256 : Nat) : Int) := by
        rw [show (2 : Int) ^ 8 = ((256 : Nat) : Int) by decide, ← Int.natCast_emod]
      rw [hmod, Int.toNat_natCast, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    | succ k' =>
      dsimp only [Int.toBytes, List.getElem?_cons_succ]
      have hhi : (v : Int) / 256 = ((v / 256 : Nat) : Int) := (Int.natCast_ediv v 256).symm
      rw [hhi, ih (v / 256) k' (by omega), Nat.div_div_eq_div_mul]
      congr 3; congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

private theorem toBytes_getElem_nat (n v k : Nat) (hk : k < n) :
    (Int.toBytes n (v : Int))[k]'(by rw [Int.toBytes_length]; exact hk) =
      UInt8.ofNat ((v / 2 ^ (8 * k)) % 256) := by
  have h := toBytes_getElem?_nat n v k hk
  rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)] at h
  exact Option.some.inj h

theorem WTree.getByte_storeFast {d t} (hwf : WTree.Wf d t) {off nb idx : Nat}
    (hbd : off + nb ≤ 8 ^ (d + 1)) (hidx : idx < 8 ^ (d + 1)) (v : Nat) :
    WTree.getByte d (WTree.storeFast d t off nb v) idx =
      WTree.getByte d (WTree.setBytesAux d t off (Int.toBytes nb (v : Int))) idx := by
  have hfb : ∀ n, WTree.storeBytesNat d t off n v =
      WTree.setBytesAux d t off (Int.toBytes n (v : Int)) :=
    fun n => WTree.storeBytesNat_eq_setBytesAux d t n off v
  have hp : 8 ^ (d + 1) = 8 ^ d * 8 := Nat.pow_succ 8 d
  have hsi : Nat.shiftRight off 3 = off / 8 := shr_eq off 3
  have hsj : Nat.shiftRight idx 3 = idx / 8 := shr_eq idx 3
  have hbi : Nat.land off 7 = off % 8 := land_7 off
  have hbj : Nat.land idx 7 = idx % 8 := land_7 idx
  dsimp only [WTree.storeFast]
  cases h8 : Nat.beq nb 8
  · dsimp only; cases h4 : Nat.beq nb 4
    · dsimp only; cases h2 : Nat.beq nb 2
      · dsimp only; cases h1 : Nat.beq nb 1
        · rw [hfb nb]
        · have hnb := Nat.eq_of_beq_eq_true h1; subst hnb
          by_cases heq : idx = off
          · subst heq
            have hin := WTree.getByte_setBytesAux_in hwf (off := idx) (k := 0)
              (bs := Int.toBytes 1 (v : Int)) (by rw [Int.toBytes_length]; omega)
              (by rw [Int.toBytes_length]; decide)
            rw [Nat.add_zero, toBytes_getElem_nat 1 v 0 (by decide)] at hin
            rw [hin]; dsimp only [WTree.getByte]
            rw [WTree.getByteNat_setByteNat_self hwf idx v, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
          · rw [WTree.getByte_setBytesAux_out hwf (by rw [Int.toBytes_length]; omega) hidx
                  (by rw [Int.toBytes_length]; omega)]
            dsimp only [WTree.getByte]
            rw [WTree.getByteNat_setByteNat_ne hwf (by omega) hidx (Ne.symm heq) v]
      · have hnb := Nat.eq_of_beq_eq_true h2; subst hnb
        dsimp only; cases hbp : Nat.ble (Nat.land off 7) 6
        · rw [hfb 2]
        · have hle : off % 8 ≤ 6 := hbi ▸ Nat.le_of_ble_eq_true hbp
          by_cases hw : Nat.shiftRight off 3 = Nat.shiftRight idx 3
          · by_cases hin : off ≤ idx ∧ idx < off + 2
            · have hsub := WTree.getByte_setBytesAux_in hwf (off := off) (k := idx - off)
                (bs := Int.toBytes 2 (v : Int)) (by rw [Int.toBytes_length]; omega)
                (by rw [Int.toBytes_length]; omega)
              rw [show off + (idx - off) = idx by omega,
                toBytes_getElem_nat 2 v (idx - off) (by omega)] at hsub
              rw [hsub]; dsimp only [WTree.getByte, WTree.getByteNat]
              rw [← hw, WTree.get_set_self hwf,
                setWordSlice_2_byte (Nat.le_of_ble_eq_true hbp) (by omega) v]
              have hk : idx - off = 0 ∨ idx - off = 1 := by omega
              rcases hk with h0 | h1
              · simp only [h0, show Nat.land idx 7 = Nat.land off 7 by omega, ↓reduceIte,
                  Nat.mul_zero, Nat.pow_zero, Nat.div_one]
              · rw [h1, show Nat.land idx 7 = Nat.land off 7 + 1 by omega]; simp
            · rw [WTree.getByte_setBytesAux_out hwf (by rw [Int.toBytes_length]; omega) hidx
                    (by rw [Int.toBytes_length]; omega)]
              dsimp only [WTree.getByte, WTree.getByteNat]
              rw [← hw, WTree.get_set_self hwf,
                setWordSlice_2_byte (Nat.le_of_ble_eq_true hbp) (by omega) v]
              simp only [show Nat.land idx 7 ≠ Nat.land off 7 by omega,
                show Nat.land idx 7 ≠ Nat.land off 7 + 1 by omega, ↓reduceIte]
          · rw [WTree.getByte_setBytesAux_out hwf (by rw [Int.toBytes_length]; omega) hidx
                  (by rw [Int.toBytes_length]; omega)]
            dsimp only [WTree.getByte, WTree.getByteNat]
            rw [WTree.get_set_ne hwf (by omega) (by omega) hw]
    · have hnb := Nat.eq_of_beq_eq_true h4; subst hnb
      dsimp only; cases hbp : Nat.ble (Nat.land off 7) 4
      · rw [hfb 4]
      · have hle : off % 8 ≤ 4 := hbi ▸ Nat.le_of_ble_eq_true hbp
        by_cases hw : Nat.shiftRight off 3 = Nat.shiftRight idx 3
        · by_cases hin : off ≤ idx ∧ idx < off + 4
          · have hsub := WTree.getByte_setBytesAux_in hwf (off := off) (k := idx - off)
              (bs := Int.toBytes 4 (v : Int)) (by rw [Int.toBytes_length]; omega)
              (by rw [Int.toBytes_length]; omega)
            rw [show off + (idx - off) = idx by omega,
              toBytes_getElem_nat 4 v (idx - off) (by omega)] at hsub
            rw [hsub]; dsimp only [WTree.getByte, WTree.getByteNat]
            rw [← hw, WTree.get_set_self hwf,
              setWordSlice_4_byte (Nat.le_of_ble_eq_true hbp) (by omega) v]
            have hk : idx - off = 0 ∨ idx - off = 1 ∨ idx - off = 2 ∨ idx - off = 3 := by omega
            rcases hk with h0 | h1 | h2 | h3
            · simp only [h0, show Nat.land idx 7 = Nat.land off 7 by omega, ↓reduceIte,
                Nat.mul_zero, Nat.pow_zero, Nat.div_one]
            · rw [h1, show Nat.land idx 7 = Nat.land off 7 + 1 by omega]; simp
            · rw [h2, show Nat.land idx 7 = Nat.land off 7 + 2 by omega]; simp
            · rw [h3, show Nat.land idx 7 = Nat.land off 7 + 3 by omega]; simp
          · rw [WTree.getByte_setBytesAux_out hwf (by rw [Int.toBytes_length]; omega) hidx
                  (by rw [Int.toBytes_length]; omega)]
            dsimp only [WTree.getByte, WTree.getByteNat]
            rw [← hw, WTree.get_set_self hwf,
              setWordSlice_4_byte (Nat.le_of_ble_eq_true hbp) (by omega) v]
            simp only [show Nat.land idx 7 ≠ Nat.land off 7 by omega,
              show Nat.land idx 7 ≠ Nat.land off 7 + 1 by omega,
              show Nat.land idx 7 ≠ Nat.land off 7 + 2 by omega,
              show Nat.land idx 7 ≠ Nat.land off 7 + 3 by omega, ↓reduceIte]
        · rw [WTree.getByte_setBytesAux_out hwf (by rw [Int.toBytes_length]; omega) hidx
                (by rw [Int.toBytes_length]; omega)]
          dsimp only [WTree.getByte, WTree.getByteNat]
          rw [WTree.get_set_ne hwf (by omega) (by omega) hw]
  · have hnb := Nat.eq_of_beq_eq_true h8; subst hnb
    dsimp only; cases h0 : Nat.beq (Nat.land off 7) 0
    · rw [hfb 8]
    · have hbp0 : off % 8 = 0 := hbi ▸ Nat.eq_of_beq_eq_true h0
      by_cases hw : Nat.shiftRight off 3 = Nat.shiftRight idx 3
      · have hsub := WTree.getByte_setBytesAux_in hwf (off := off) (k := idx - off)
          (bs := Int.toBytes 8 (v : Int)) (by rw [Int.toBytes_length]; omega)
          (by rw [Int.toBytes_length]; omega)
        rw [show off + (idx - off) = idx by omega,
          toBytes_getElem_nat 8 v (idx - off) (by omega)] at hsub
        rw [hsub]; dsimp only [WTree.getByte, WTree.getByteNat]
        rw [← hw, WTree.get_set_self hwf, mod_M64_byte v _ (by omega),
          show Nat.land idx 7 = idx - off by omega]
      · rw [WTree.getByte_setBytesAux_out hwf (by rw [Int.toBytes_length]; omega) hidx
              (by rw [Int.toBytes_length]; omega)]
        dsimp only [WTree.getByte, WTree.getByteNat]
        rw [WTree.get_set_ne hwf (by omega) (by omega) hw]

/-! ## 5. `WSlab` Wrapper, Delta Patching & `Mem 64` Bridge Theorems -/

/-- Bounded little-endian byte slab backed by a depth-`depth` `WTree`. -/
structure WSlab where
  base : Nat
  depth : Nat
  len : Nat
  tree : WTree
  deriving Repr

/-- Structural boolean equality on `WSlab` (used for memoized call-cache hits). -/
def WSlab.beq (a b : WSlab) : Bool :=
  Nat.beq a.base b.base && Nat.beq a.depth b.depth &&
  Nat.beq a.len b.len && WTree.beq a.tree b.tree

theorem WSlab.beq_eq {a b : WSlab} (h : a.beq b = true) : a = b := by
  rcases a with ⟨ba, da, la, ta⟩; rcases b with ⟨bb, db, lb, tb⟩
  dsimp only [WSlab.beq] at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hb, hd⟩, hl⟩, ht⟩
  rw [Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hd, Nat.eq_of_beq_eq_true hl,
    WTree.beq_eq ht]

/-- Construct a zero-padded `WSlab` initialized with `bs` at offset `0`. -/
def WSlab.ofBytes (base : BitVec 64) (depth len : Nat) (bs : List UInt8) : WSlab :=
  { base := base.toNat
  , depth := depth
  , len := len
  , tree := WTree.setBytesAux depth .zero 0 bs }

/-- Delta-update a `WSlab` at a list of `(wordIdx, newWordVal)` pairs. -/
def WSlab.patchWords (s : WSlab) (patches : List (Nat × Nat)) : WSlab :=
  { s with tree := patches.foldl (fun t p => WTree.set s.depth t p.1 p.2) s.tree }

theorem WSlab.patchWords_wf {s : WSlab} (hwf : WTree.Wf s.depth s.tree)
    {patches : List (Nat × Nat)} (hp : ∀ p ∈ patches, p.2 < M64) :
    WTree.Wf s.depth (s.patchWords patches).tree := by
  dsimp only [WSlab.patchWords]
  suffices ∀ (t : WTree), WTree.Wf s.depth t →
      WTree.Wf s.depth (patches.foldl (fun t p => WTree.set s.depth t p.1 p.2) t) from
    this s.tree hwf
  induction patches with
  | nil => intro t ht; exact ht
  | cons p ps ih =>
    intro t ht
    exact ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
      (WTree.set s.depth t p.1 p.2) (WTree.set_wf ht p.1 p.2 (hp p List.mem_cons_self))

/-- Read `n` bytes starting at 64-bit address `a`. -/
def WSlab.loadBytes (s : WSlab) (a : BitVec 64) (n : Nat) : Option (List UInt8) :=
  let off := sub64 a.toNat s.base
  match Nat.ble (Nat.add off n) s.len with
  | true => some (WTree.getBytesAux s.depth s.tree off n)
  | false => none

/-- Fast untyped load by `scalarMemCode` (`0` = `.bool`, `1/2/4/8` = `i8/i16/i32/i64`). -/
def WSlab.load (s : WSlab) (nb addr : Nat) : Option Nat :=
  let off := sub64 addr s.base
  match Nat.beq nb 0 with
  | true =>
    match Nat.ble (Nat.add off 1) s.len with
    | true =>
      let b := WTree.getByteNat s.depth s.tree off
      match Nat.ble b 1 with
      | true => some b
      | false => none
    | false => none
  | false =>
    match Nat.ble (Nat.add off nb) s.len with
    | true => some (WTree.loadFast s.depth s.tree off nb)
    | false => none

/-- Fast untyped store by `scalarMemCode` (`0` = `.bool`, `1/2/4/8` = `i8/i16/i32/i64`). -/
def WSlab.store (s : WSlab) (nb addr val : Nat) : Option WSlab :=
  let off := sub64 addr s.base
  let n := codeBytes nb
  match Nat.ble (Nat.add off n) s.len with
  | true => some { s with tree := WTree.storeFast s.depth s.tree off n val }
  | false => none

/-- Refinement relation between a `WSlab` and a partial `Kraken.Mem 64`. -/
def WSlab.Rel (s : WSlab) (m : Mem 64) : Prop :=
  s.base < M64 ∧ s.len ≤ 8 ^ (s.depth + 1) ∧ s.len ≤ M64 ∧ WTree.Wf s.depth s.tree ∧
    ∀ p : BitVec 64,
      m[p]? =
        if (p - BitVec.ofNat 64 s.base).toNat < s.len then
          some (WTree.getByte s.depth s.tree (p - BitVec.ofNat 64 s.base).toNat)
        else none

private theorem mapM_id_map_some {α β : Type _} (xs : List α) (f : α → β) :
    (xs.map (fun x => some (f x))).mapM id = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.mapM_cons, id_eq, ih]; rfl

private theorem bv64_add_sub_comm (a b c : BitVec 64) : a + b - c = (a - c) + b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have := a.isLt; have := b.isLt; have := c.isLt; omega

private theorem bv64_sub_add_sub (p a base : BitVec 64) : p - base = (a - base) + (p - a) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have := p.isLt; have := a.isLt; have := base.isLt; omega

private theorem bv64_sub_eq_sub_sub (p a base : BitVec 64) : p - a = (p - base) - (a - base) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub]
  have := p.isLt; have := a.isLt; have := base.isLt; omega

private theorem sub_add_ofNat_toNat {a base : BitVec 64} {i : Nat}
    (h : (a - base).toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i - base).toNat = (a - base).toNat + i := by
  rw [bv64_add_sub_comm, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem sub64_eq_bv_of_lt (a : BitVec 64) {base : Nat} (hb : base < M64) :
    sub64 a.toNat base = (a - BitVec.ofNat 64 base).toNat := by
  have h1 : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (M64_eq ▸ hb)]
  calc sub64 a.toNat base
      = sub64 a.toNat (BitVec.ofNat 64 base).toNat := by rw [h1]
    _ = (a - BitVec.ofNat 64 base).toNat := sub64_eq_bv a (BitVec.ofNat 64 base)

theorem WSlab.loadBytes_eq {s : WSlab} {m : Mem 64} (hrel : s.Rel m)
    {a : BitVec 64} {n : Nat} {bs : List UInt8} (hl : s.loadBytes a n = some bs) :
    m.loadBytes a n = some bs := by
  rcases hrel with ⟨hbase, _, hlen, _, hget⟩
  dsimp only [WSlab.loadBytes] at hl
  rw [sub64_eq_bv_of_lt a hbase] at hl
  cases hfit : Nat.ble (Nat.add (a - BitVec.ofNat 64 s.base).toNat n) s.len
  · rw [hfit] at hl; cases hl
  · rw [hfit] at hl; cases hl
    have hle : (a - BitVec.ofNat 64 s.base).toNat + n ≤ s.len := Nat.le_of_ble_eq_true hfit
    rw [mem_loadBytes_def]
    have hmap : (List.range n).map (fun i => m.get? (a + BitVec.ofNat 64 i)) =
        (List.range n).map (fun i =>
          some (WTree.getByte s.depth s.tree ((a - BitVec.ofNat 64 s.base).toNat + i))) := by
      apply List.map_congr_left; intro i hi
      have hi' : i < n := List.mem_range.mp hi
      have hsub := sub_add_ofNat_toNat (a := a) (base := BitVec.ofNat 64 s.base) (i := i)
        (by rw [← M64_eq]; omega)
      rw [Std.ExtHashMap.get?_eq_getElem?, hget, hsub]
      simp only [show (a - BitVec.ofNat 64 s.base).toNat + i < s.len by omega, ↓reduceIte]
    rw [hmap, mapM_id_map_some, WTree.getBytesAux_eq_map]

private theorem loadBytes_of_fit {s : WSlab} {m : Mem 64} (hrel : s.Rel m)
    {a : BitVec 64} {n : Nat} (hfit : (a - BitVec.ofNat 64 s.base).toNat + n ≤ s.len) :
    m.loadBytes a n =
      some (WTree.getBytesAux s.depth s.tree (a - BitVec.ofNat 64 s.base).toNat n) :=
  WSlab.loadBytes_eq hrel (by
    dsimp only [WSlab.loadBytes]
    rw [sub64_eq_bv_of_lt a hrel.1]
    have hble : Nat.ble (Nat.add (a - BitVec.ofNat 64 s.base).toNat n) s.len = true :=
      Nat.ble_eq.mpr hfit
    rw [hble])

/-- Soundness of `WSlab.load` against `LeanQbe.T.loadVal` on `Mem 64`. -/
theorem WSlab.load_sound {s : WSlab} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {nb : Nat} (hcode : scalarMemCode t = some nb)
    {a : BitVec 64} {av rv : Nat} (ha : ValRep i64 a av)
    (hl : s.load nb av = some rv) :
    ∃ v : Val t, LeanQbe.T.loadVal m t a = some v ∧ ValRep t v rv := by
  dsimp only [ValRep] at ha; subst ha
  rcases hrel with ⟨hbase, hlend, hlen, hwf, hget⟩
  have hrel' : s.Rel m := ⟨hbase, hlend, hlen, hwf, hget⟩
  dsimp only [WSlab.load] at hl; rw [sub64_eq_bv_of_lt a hbase] at hl
  cases t with
  | bool =>
    cases hcode; dsimp only at hl
    cases hfit : Nat.ble (Nat.add (a - BitVec.ofNat 64 s.base).toNat 1) s.len
    · rw [hfit] at hl; cases hl
    · rw [hfit] at hl; dsimp only at hl
      cases hb : Nat.ble (WTree.getByteNat s.depth s.tree (a - BitVec.ofNat 64 s.base).toNat) 1
      · rw [hb] at hl; cases hl
      · rw [hb] at hl; cases hl
        have hlb := loadBytes_of_fit hrel' (Nat.le_of_ble_eq_true hfit)
        have hble := Nat.le_of_ble_eq_true hb
        have hbn := WTree.getByte_toNat s.depth s.tree (a - BitVec.ofNat 64 s.base).toNat
        have h01 : WTree.getByteNat s.depth s.tree (a - BitVec.ofNat 64 s.base).toNat = 0 ∨
            WTree.getByteNat s.depth s.tree (a - BitVec.ofNat 64 s.base).toNat = 1 := by omega
        rcases h01 with h0 | h1
        · refine ⟨false, ?_, by dsimp only [ValRep]; rw [h0]; rfl⟩
          dsimp only [LeanQbe.T.loadVal, Ty.bytes, Ty.size]
          rw [mem_loadInt_def, hlb]; dsimp only [Option.map_some, Option.bind_some,
            WTree.getBytesAux, Int.ofBytes, List.foldr]
          rw [hbn, h0]; rfl
        · refine ⟨true, ?_, by dsimp only [ValRep]; rw [h1]; rfl⟩
          dsimp only [LeanQbe.T.loadVal, Ty.bytes, Ty.size]
          rw [mem_loadInt_def, hlb]; dsimp only [Option.map_some, Option.bind_some,
            WTree.getBytesAux, Int.ofBytes, List.foldr]
          rw [hbn, h1]; rfl
  | bits w =>
    have hcases := scalarMemCode_bits_cases hcode
    have hnb_ne0 : Nat.beq nb 0 = false := by
      rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have hwnb : w = 8 * nb := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [hnb_ne0] at hl; dsimp only at hl
    cases hfit : Nat.ble (Nat.add (a - BitVec.ofNat 64 s.base).toNat nb) s.len
    · rw [hfit] at hl; cases hl
    · rw [hfit] at hl; cases hl
      have hle : (a - BitVec.ofNat 64 s.base).toNat + nb ≤ s.len := Nat.le_of_ble_eq_true hfit
      have htb : (Ty.bits w).bytes = nb := by dsimp only [Ty.bytes, Ty.size]; omega
      have hlb := loadBytes_of_fit hrel' (htb ▸ hle)
      have hfast := WTree.loadFast_eq_loadBytesNat hwf (a - BitVec.ofNat 64 s.base).toNat nb
      have hofb :=
        WTree.loadBytesNat_eq_ofBytes s.depth s.tree nb (a - BitVec.ofNat 64 s.base).toNat
      have hlt_ob : Int.ofBytes (WTree.getBytesAux s.depth s.tree
          (a - BitVec.ofNat 64 s.base).toNat nb) < 256 ^ nb := by
        have h := Int.ofBytes_lt (WTree.getBytesAux s.depth s.tree
          (a - BitVec.ofNat 64 s.base).toNat nb)
        rwa [WTree.getBytesAux_length] at h
      have hlt_rv : WTree.loadBytesNat s.depth s.tree (a - BitVec.ofNat 64 s.base).toNat nb <
          2 ^ w := by
        rw [hwnb]
        have h256 : (256 : Int) ^ nb = (2 : Int) ^ (8 * nb) := by
          rw [show (256 : Int) = 2 ^ 8 by decide, ← Int.pow_mul]
        rw [h256, ← hofb] at hlt_ob
        exact Int.ofNat_lt.mp (by exact_mod_cast hlt_ob)
      refine ⟨ofBits (.bits w) (BitVec.ofInt w (Int.ofBytes (WTree.getBytesAux s.depth s.tree
          (a - BitVec.ofNat 64 s.base).toNat nb))), ?_, ?_⟩
      · dsimp only [LeanQbe.T.loadVal]; rw [mem_loadInt_def, hlb, htb]; rfl
      · dsimp only [ValRep, ofBits]
        rw [hfast, ← hofb, BitVec.toNat_ofInt]
        have hcast : ((WTree.loadBytesNat s.depth s.tree
            (a - BitVec.ofNat 64 s.base).toNat nb : Int) % (2 ^ w : Nat)) =
            ((WTree.loadBytesNat s.depth s.tree (a - BitVec.ofNat 64 s.base).toNat nb % 2 ^ w
              : Nat) : Int) := by norm_cast
        rw [hcast, Int.toNat_natCast, Nat.mod_eq_of_lt hlt_rv]
  | float _ => cases hcode
  | pair _ _ => cases hcode

private theorem toBytes_congr_mod : ∀ (k : Nat) (x y : Int),
    x % (2 : Int) ^ (8 * k) = y % (2 : Int) ^ (8 * k) → Int.toBytes k x = Int.toBytes k y
  | 0, _, _, _ => rfl
  | k + 1, x, y, hxy => by
    dsimp only [Int.toBytes, Int.take]
    have hpow : (2 : Int) ^ (8 * (k + 1)) = (2 : Int) ^ (8 * k) * 256 := by
      rw [Nat.mul_add, Nat.mul_one, Int.pow_add]; rfl
    have hmod256 : x % 256 = y % 256 := by
      have hdvd : (256 : Int) ∣ (2 : Int) ^ (8 * (k + 1)) := by
        rw [hpow]; exact Int.dvd_mul_left _ _
      rw [← Int.emod_emod_of_dvd x hdvd, ← Int.emod_emod_of_dvd y hdvd, hxy]
    have hq : ∀ z : Int,
        (z % ((2 : Int) ^ (8 * k) * 256)) / 256 = (z / 256) % (2 : Int) ^ (8 * k) := by
      intro z
      have hp0 : (0 : Int) < (2 : Int) ^ (8 * k) := Int.pow_pos (by decide)
      have hz : z = z % ((2 : Int) ^ (8 * k) * 256) +
          ((2 : Int) ^ (8 * k) * (z / ((2 : Int) ^ (8 * k) * 256))) * 256 := by
        have h := Int.mul_ediv_add_emod z ((2 : Int) ^ (8 * k) * 256)
        have hmul : (2 : Int) ^ (8 * k) * 256 * (z / ((2 : Int) ^ (8 * k) * 256)) =
            ((2 : Int) ^ (8 * k) * (z / ((2 : Int) ^ (8 * k) * 256))) * 256 := by ac_rfl
        omega
      have hd : z / 256 = (z % ((2 : Int) ^ (8 * k) * 256)) / 256 +
          (2 : Int) ^ (8 * k) * (z / ((2 : Int) ^ (8 * k) * 256)) := by
        conv => lhs; rw [hz]
        exact Int.add_mul_ediv_right _ _ (by decide)
      have hnn := Int.emod_nonneg z (by omega : (2 : Int) ^ (8 * k) * 256 ≠ 0)
      have hlt' := Int.emod_lt_of_pos z (by omega : 0 < (2 : Int) ^ (8 * k) * 256)
      have hq_nn : 0 ≤ (z % ((2 : Int) ^ (8 * k) * 256)) / 256 :=
        Int.ediv_nonneg hnn (by decide)
      have hq_lt : (z % ((2 : Int) ^ (8 * k) * 256)) / 256 < (2 : Int) ^ (8 * k) := by
        rw [Int.ediv_lt_iff_lt_mul (by decide)]; exact hlt'
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hq_nn hq_lt]
    have hdiv : (x / 256) % (2 : Int) ^ (8 * k) = (y / 256) % (2 : Int) ^ (8 * k) := by
      rw [← hq x, ← hq y, ← hpow, hxy]
    rw [show (2 : Int) ^ 8 = 256 by decide, hmod256, toBytes_congr_mod k (x / 256) (y / 256) hdiv]

private theorem bv_toInt_emod_eq_toNat {w : Nat} (v : BitVec w) :
    v.toInt % (2 : Int) ^ w = (v.toNat : Int) % (2 : Int) ^ w := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · rw [Int.natCast_pow]; exact Int.sub_emod_right _ _

/-- Soundness of `WSlab.store` against `LeanQbe.T.storeOk` and `LeanQbe.T.storeMem` on `Mem 64`. -/
theorem WSlab.store_sound {s s' : WSlab} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {nb : Nat} (hcode : scalarMemCode t = some nb)
    {a : BitVec 64} {av : Nat} (ha : ValRep i64 a av)
    {v : Val t} {vv : Nat} (hv : ValRep t v vv)
    (hs : s.store nb av vv = some s') :
    LeanQbe.T.storeOk m t a ∧ s'.Rel (LeanQbe.T.storeMem m t a v) := by
  dsimp only [ValRep] at ha; subst ha
  rcases hrel with ⟨hbase, hlend, hlen, hwf, hget⟩
  have hrel' : s.Rel m := ⟨hbase, hlend, hlen, hwf, hget⟩
  have hcb : codeBytes nb = t.bytes := scalarMemCode_bytes hcode
  dsimp only [WSlab.store] at hs; rw [sub64_eq_bv_of_lt a hbase, hcb] at hs
  cases hfit : Nat.ble (Nat.add (a - BitVec.ofNat 64 s.base).toNat t.bytes) s.len
  · rw [hfit] at hs; cases hs
  · rw [hfit] at hs; cases hs
    have hle : (a - BitVec.ofNat 64 s.base).toNat + t.bytes ≤ s.len := Nat.le_of_ble_eq_true hfit
    have hlb := loadBytes_of_fit hrel' hle
    refine ⟨⟨Int.ofBytes _, by rw [mem_loadInt_def, hlb]; rfl⟩, ?_⟩
    have htoBytes_eq : Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt =
        Int.toBytes t.bytes (vv : Int) := by
      cases t with
      | bool => dsimp only [ValRep] at hv; subst hv; cases v <;> decide
      | bits w =>
        dsimp only [ValRep] at hv; subst hv
        have hsz : w = 8 * (Ty.bits w).bytes := by
          rcases scalarMemCode_bits_cases hcode with
            ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        apply toBytes_congr_mod
        dsimp only [toBits]
        have h1 : (v.setWidth (8 * (Ty.bits w).bytes)).toNat = v.toNat := by
          rw [BitVec.toNat_setWidth, ← hsz, Nat.mod_eq_of_lt v.isLt]
        rw [bv_toInt_emod_eq_toNat, h1]
      | float _ => cases hcode
      | pair _ _ => cases hcode
    let bs := Int.toBytes t.bytes (vv : Int)
    have hbsLen : bs.length = t.bytes := Int.toBytes_length _ _
    refine ⟨hbase, hlend, hlen, WTree.storeFast_wf hwf _ _ _, fun p => ?_⟩
    dsimp only [LeanQbe.T.storeMem]
    rw [mem_storeInt_def, htoBytes_eq, mem_storeBytes_def, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union, get?_At bs a p (by rw [hbsLen, ← M64_eq]; omega)]
    by_cases hpa : (p - a).toNat < bs.length
    · rw [List.getElem?_eq_getElem hpa, Option.some_or]
      have hps : (p - BitVec.ofNat 64 s.base).toNat =
          (a - BitVec.ofNat 64 s.base).toNat + (p - a).toNat := by
        rw [bv64_sub_add_sub p a (BitVec.ofNat 64 s.base), BitVec.toNat_add,
          Nat.mod_eq_of_lt (by rw [← M64_eq]; omega)]
      simp only [show (p - BitVec.ofNat 64 s.base).toNat < s.len by omega, ↓reduceIte]
      rw [WTree.getByte_storeFast hwf (by omega) (by omega) vv, hps,
        WTree.getByte_setBytesAux_in hwf (by omega) hpa]
    · rw [List.getElem?_eq_none (by omega), Option.none_or, hget p]
      by_cases hlt : (p - BitVec.ofNat 64 s.base).toNat < s.len
      · simp only [hlt, ↓reduceIte]
        have hout : (p - BitVec.ofNat 64 s.base).toNat < (a - BitVec.ofNat 64 s.base).toNat ∨
            (a - BitVec.ofNat 64 s.base).toNat + bs.length ≤
              (p - BitVec.ofNat 64 s.base).toNat := by
          by_cases h1 : (p - BitVec.ofNat 64 s.base).toNat < (a - BitVec.ofNat 64 s.base).toNat
          · exact Or.inl h1
          · right
            have hle' : a - BitVec.ofNat 64 s.base ≤ p - BitVec.ofNat 64 s.base :=
              BitVec.le_def.mpr (by omega)
            have hto : (p - a).toNat =
                (p - BitVec.ofNat 64 s.base).toNat - (a - BitVec.ofNat 64 s.base).toNat := by
              rw [bv64_sub_eq_sub_sub p a (BitVec.ofNat 64 s.base), BitVec.toNat_sub_of_le hle']
            omega
        rw [WTree.getByte_storeFast hwf (by omega) (by omega) vv,
          WTree.getByte_setBytesAux_out hwf (by omega) (by omega) hout]
      · simp only [hlt, ↓reduceIte]

/-- Convenience helper: a `WSlab.ofBytes` slab relates directly to the padded `Mem 64` footprint
`(bs ++ List.replicate (len - bs.length) 0).At base`. -/
theorem WSlab.ofBytes_rel (base : BitVec 64) (depth len : Nat) (bs : List UInt8)
    (hbs : bs.length ≤ len) (hlend : len ≤ 8 ^ (depth + 1)) (hlen : len ≤ M64) :
    (WSlab.ofBytes base depth len bs).Rel
      ((bs ++ List.replicate (len - bs.length) (0 : UInt8)).At base) := by
  have hbase : base.toNat < M64 := M64_eq ▸ base.isLt
  have htot : (bs ++ List.replicate (len - bs.length) (0 : UInt8)).length = len := by simp [hbs]
  refine ⟨hbase, hlend, hlen, WTree.setBytesAux_wf (.zero depth) 0 bs, fun p => ?_⟩
  have hbv : BitVec.ofNat 64 base.toNat = base := BitVec.eq_of_toNat_eq (by simp)
  dsimp only [WSlab.ofBytes]
  simp only [hbv]
  rw [get?_At _ base p (by rw [htot, ← M64_eq]; exact hlen)]
  generalize (p - base).toNat = idx
  by_cases hlt : idx < len
  · simp only [hlt, ↓reduceIte]
    by_cases hp : idx < bs.length
    · rw [List.getElem?_append_left hp, List.getElem?_eq_getElem hp]
      have hB := WTree.getByte_setBytesAux_in (.zero depth) (off := 0) (k := idx) (bs := bs)
        (by omega) hp
      rw [Nat.zero_add] at hB; rw [hB]
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
      simp only [show idx - bs.length < len - bs.length by omega, ↓reduceIte]
      rw [WTree.getByte_setBytesAux_out (.zero depth) (by omega) (by omega) (Or.inr (by omega)),
        WTree.getByte_zero]
  · simp only [hlt, ↓reduceIte]; exact List.getElem?_eq_none (by omega)

/-- Convenience helper: extract a typed `loadVal` fact from `WSlab.Rel` and `WSlab.load`. -/
theorem WSlab.loadVal_of_load {s : WSlab} {m : Mem 64} (hrel : s.Rel m)
    {w nb : Nat} (hcode : scalarMemCode (.bits w) = some nb)
    {a : BitVec 64} {rv : Nat} (hl : s.load nb a.toNat = some rv) :
    LeanQbe.T.loadVal m (.bits w) a = some (BitVec.ofNat w rv) := by
  obtain ⟨v, hlv, hv⟩ := WSlab.load_sound hrel hcode (ValRep.of_bits a) hl
  dsimp only [ValRep] at hv
  have hbv : BitVec.ofNat w v.toNat = v := BitVec.eq_of_toNat_eq (by simp)
  rw [hlv, hv, hbv]

theorem WTree.getByteNat_lt (d : Nat) (t : WTree) (off : Nat) :
    WTree.getByteNat d t off < 256 :=
  getWordByteNat_lt _ _

attribute [simp, grind hom] WTree.getBytesAux_length
attribute [grind hom] WTree.getByte_toNat
attribute [grind hom_pred] getWordByteNat_lt WTree.getByteNat_lt WTree.octIdx_lt
attribute [simp, grind =] WTree.get_zero WTree.getByte_zero getWordByteNat_eq
attribute [grind =] WTree.get_set_self WTree.get_set_ne WTree.getByte_setBytesAux_in
grind_pattern WTree.get_lt => WTree.Wf d t, WTree.get d t idx

end

end LeanQbe.T.NvKit
