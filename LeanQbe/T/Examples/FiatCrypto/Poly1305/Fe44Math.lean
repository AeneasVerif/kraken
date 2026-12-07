module

public import LeanQbe.T.Examples.FiatCrypto.Dettman.Dettman

/-!
# `Poly1305` `3×44` (`44/43/43`) Field Arithmetic & DAG Slot Bounds (`Fe44Math`)

Pure `Nat`/`Int` mathematical specifications, modular correctness proofs, tight/loose per-limb
bound preservation, and intermediate `< 2^64` / `< 2^128` DAG bit-width bounds for `Poly1305`
(`p = 2^130 - 5`, `3` limbs with ceiling weights `2^⌈130·i/3⌉ = [1, 2^44, 2^87]`):

- **Reference C & Assembly Citations:**
  * `mit-plv/fiat-crypto` `fiat-c/src/poly1305_64.c` (`fiat_poly1305_carry_mul`,
    `fiat_poly1305_carry_square`, `fiat_poly1305_carry`, `fiat_poly1305_add`,
    `fiat_poly1305_sub`, lines 1–384; carry schedule `[0, 1, 2, 0, 1]`;
    tight bounds `[0x100000000000, 0x80000000000, 0x80000000000]`;
    loose bounds `[0x300000000000, 0x180000000000, 0x180000000000]`;
    balance `[0x1ffffffffff6, 0xffffffffffe, 0xffffffffffe]`).
  * `$SCRATCH/fiat_crypto_study/refs/fiat_amd64/`
    `fiat_poly1305_carry_mul__seed0000000114232298_ratio11045.asm`.
- **Fable §2.3 LowerK Compatibility:**
  Every pre-scaling (`b2 * 5`, `b1 * 10`, `b2 * 10`, `b1 * 2`, `x2 * 2`) and carry step (`x19 * 5`,
  `x22..x28`) fits strictly in `< 2^64` (`Slot.w`), and every product/accumulator (`x1..x10`,
  `x13..x15`, `x18`) fits in `< 2^95 < 2^128` (`Slot.d`), requiring only Fable §2.3's baseline
  13-row `LowerK` table.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Poly1305

open LeanQbe.T.Examples.FiatCrypto.Dettman

/-! ## 1. `Fe44` Representation, Official `fiat-c` Bounds, Operations, & DAG Safety -/

@[expose] public section

/-- `Poly1305` field prime `p = 2^130 - 5`. -/
def p_poly1305 : Nat := 2 ^ 130 - 5

/-- Unsaturated `3`-limb (`44/43/43`) field element for `Poly1305`
    (weights `1, 2^44, 2^87`, matching `poly1305_64.c:11`). -/
structure Fe44 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  deriving DecidableEq, Repr

/-- Convert `Fe44` to 3-element `List Nat`. -/
def Fe44.toList (a : Fe44) : List Nat :=
  [a.l0, a.l1, a.l2]

/-- Evaluate `Fe44` at weights `[1, 2^44, 2^87]` (`poly1305_64.c:11`). -/
def eval44 (a : Fe44) : Nat :=
  a.l0 + 2 ^ 44 * a.l1 + 2 ^ 87 * a.l2

/-- Official `fiat_poly1305_tight_field_element` per-limb bound (`poly1305_64.c:33-35`:
    `[0x100000000000, 0x80000000000, 0x80000000000] = [2^44, 2^43, 2^43]`). -/
def Fe44Tight (a : Fe44) : Prop :=
  a.l0 ≤ 0x100000000000 ∧
  a.l1 ≤ 0x80000000000 ∧
  a.l2 ≤ 0x80000000000

/-- Official `fiat_poly1305_loose_field_element` per-limb bound (`poly1305_64.c:29-31`:
    `[0x300000000000, 0x180000000000, 0x180000000000] = [3·2^44, 3·2^43, 3·2^43]`). -/
def Fe44Loose (a : Fe44) : Prop :=
  a.l0 ≤ 0x300000000000 ∧
  a.l1 ≤ 0x180000000000 ∧
  a.l2 ≤ 0x180000000000

/-- Exact post-carry bound achieved by `fe44_mul`, `fe44_sqr`, and `fe44_carry`
    (`l0 < 2^44`, `l1 < 2^43`, `l2 ≤ 2^43`). -/
def Fe44CarryOut (a : Fe44) : Prop :=
  a.l0 < 2 ^ 44 ∧
  a.l1 < 2 ^ 43 ∧
  a.l2 ≤ 2 ^ 43

/-- Shared `[0, 1, 2, 0, 1]` carry-reduction chain on accumulators `(d0, d1, d2)` at weights
    `(1, 2^44, 2^87)` (`poly1305_64.c:224-245`). -/
def fe44CarryReduceCore (d0 d1 d2 : Nat) : Fe44 :=
  let x11 := d0 / 2 ^ 44
  let x12 := d0 % 2 ^ 44
  let x15 := x11 + d1
  let x16 := x15 / 2 ^ 43
  let x17 := x15 % 2 ^ 43
  let x18 := x16 + d2
  let x19 := x18 / 2 ^ 43
  let x20 := x18 % 2 ^ 43
  let x21 := x19 * 5
  let x22 := x12 + x21
  let x23 := x22 / 2 ^ 44
  let x24 := x22 % 2 ^ 44
  let x25 := x23 + x17
  let x26 := x25 / 2 ^ 43
  let x27 := x25 % 2 ^ 43
  let x28 := x26 + x20
  ⟨x24, x27, x28⟩

/-- `fiat_poly1305_carry_mul` (`poly1305_64.c:185-245` &
    `fiat_poly1305_carry_mul__seed0000000114232298_ratio11045.asm`). -/
def fe44_mul (a b : Fe44) : Fe44 :=
  let x1 := a.l2 * (b.l2 * 5)
  let x2 := a.l2 * (b.l1 * 10)
  let x3 := a.l1 * (b.l2 * 10)
  let x4 := a.l2 * b.l0
  let x5 := a.l1 * (b.l1 * 2)
  let x6 := a.l1 * b.l0
  let x7 := a.l0 * b.l2
  let x8 := a.l0 * b.l1
  let x9 := a.l0 * b.l0
  let x10 := x9 + (x3 + x2)
  let x13 := x7 + (x5 + x4)
  let x14 := x8 + (x6 + x1)
  fe44CarryReduceCore x10 x14 x13

/-- `fiat_poly1305_carry_square` (`poly1305_64.c:254-316`), using 6 wide products and 64-bit
    pre-scalings. -/
def fe44_sqr (a : Fe44) : Fe44 :=
  let x1 := a.l2 * 5
  let x2 := x1 * 2
  let x3 := a.l2 * 2
  let x4 := a.l1 * 2
  let x5 := a.l2 * x1
  let x6 := a.l1 * (x2 * 2)
  let x7 := a.l1 * (a.l1 * 2)
  let x8 := a.l0 * x3
  let x9 := a.l0 * x4
  let x10 := a.l0 * a.l0
  let x11 := x10 + x6
  let x14 := x8 + x7
  let x15 := x9 + x5
  fe44CarryReduceCore x11 x15 x14

/-- `fiat_poly1305_carry` (`poly1305_64.c:325-345`), reducing a loose element to tight bounds
    purely in `64`-bit (`Slot.w`) arithmetic. -/
def fe44_carry (a : Fe44) : Fe44 :=
  fe44CarryReduceCore a.l0 a.l1 a.l2

/-- `fiat_poly1305_add` (`poly1305_64.c:354-364`). -/
def fe44_add (a b : Fe44) : Fe44 :=
  ⟨a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2⟩

/-- Official `fiat-c` subtraction balance `2 * p_poly1305` (`poly1305_64.c:13, 377-379`). -/
def fe44Balance : Fe44 :=
  ⟨0x1ffffffffff6, 0xffffffffffe, 0xffffffffffe⟩

/-- `fiat_poly1305_sub` (`poly1305_64.c:373-383`). -/
def fe44_sub (a b : Fe44) : Fe44 :=
  ⟨fe44Balance.l0 + a.l0 - b.l0,
   fe44Balance.l1 + a.l1 - b.l1,
   fe44Balance.l2 + a.l2 - b.l2⟩

/-- Core `[0, 1, 2, 0, 1]` intermediate `Slot.w` (`< 2^64`) & `Slot.d` (`< 2^128`) bounds. -/
def Fe44CoreDagSafe (d0 d1 d2 : Nat) : Prop :=
  let x11 := d0 / 2 ^ 44
  let x12 := d0 % 2 ^ 44
  let x15 := x11 + d1
  let x16 := x15 / 2 ^ 43
  let x17 := x15 % 2 ^ 43
  let x18 := x16 + d2
  let x19 := x18 / 2 ^ 43
  let x20 := x18 % 2 ^ 43
  let x21 := x19 * 5
  let x22 := x12 + x21
  let x23 := x22 / 2 ^ 44
  let x24 := x22 % 2 ^ 44
  let x25 := x23 + x17
  let x26 := x25 / 2 ^ 43
  let x27 := x25 % 2 ^ 43
  let x28 := x26 + x20
  d0 < 2 ^ 128 ∧ d1 < 2 ^ 128 ∧ d2 < 2 ^ 128 ∧ x15 < 2 ^ 128 ∧ x18 < 2 ^ 128 ∧
  x11 < 2 ^ 64 ∧ x12 < 2 ^ 64 ∧ x16 < 2 ^ 64 ∧ x17 < 2 ^ 64 ∧
  x19 < 2 ^ 64 ∧ x20 < 2 ^ 64 ∧ x21 < 2 ^ 64 ∧ x22 < 2 ^ 64 ∧
  x23 < 2 ^ 64 ∧ x24 < 2 ^ 64 ∧ x25 < 2 ^ 64 ∧ x26 < 2 ^ 1 ∧
  x27 < 2 ^ 64 ∧ x28 < 2 ^ 64

/-- Full intermediate `Slot.w` (`< 2^64`) & `Slot.d` (`< 2^128`) safety for `fe44_mul a b`
    (including 64-bit pre-scalings `b2*5`, `b1*10`, `b2*10`, `b1*2 < 2^64`). -/
def Fe44MulDagSafe (a b : Fe44) : Prop :=
  let b2_5 := b.l2 * 5
  let b1_10 := b.l1 * 10
  let b2_10 := b.l2 * 10
  let b1_2 := b.l1 * 2
  let x1 := a.l2 * b2_5
  let x2 := a.l2 * b1_10
  let x3 := a.l1 * b2_10
  let x4 := a.l2 * b.l0
  let x5 := a.l1 * b1_2
  let x6 := a.l1 * b.l0
  let x7 := a.l0 * b.l2
  let x8 := a.l0 * b.l1
  let x9 := a.l0 * b.l0
  let x10 := x9 + (x3 + x2)
  let x13 := x7 + (x5 + x4)
  let x14 := x8 + (x6 + x1)
  a.l0 < 2 ^ 64 ∧ a.l1 < 2 ^ 64 ∧ a.l2 < 2 ^ 64 ∧
  b.l0 < 2 ^ 64 ∧ b.l1 < 2 ^ 64 ∧ b.l2 < 2 ^ 64 ∧
  b2_5 < 2 ^ 64 ∧ b1_10 < 2 ^ 64 ∧ b2_10 < 2 ^ 64 ∧ b1_2 < 2 ^ 64 ∧
  x1 < 2 ^ 128 ∧ x2 < 2 ^ 128 ∧ x3 < 2 ^ 128 ∧ x4 < 2 ^ 128 ∧ x5 < 2 ^ 128 ∧
  x6 < 2 ^ 128 ∧ x7 < 2 ^ 128 ∧ x8 < 2 ^ 128 ∧ x9 < 2 ^ 128 ∧
  (x3 + x2) < 2 ^ 128 ∧ (x5 + x4) < 2 ^ 128 ∧ (x6 + x1) < 2 ^ 128 ∧
  Fe44CoreDagSafe x10 x14 x13

/-- Full intermediate `Slot.w` (`< 2^64`) & `Slot.d` (`< 2^128`) safety for `fe44_sqr a`. -/
def Fe44SqrDagSafe (a : Fe44) : Prop :=
  let x1 := a.l2 * 5
  let x2 := x1 * 2
  let x2_2 := x2 * 2
  let x3 := a.l2 * 2
  let x4 := a.l1 * 2
  let x5 := a.l2 * x1
  let x6 := a.l1 * x2_2
  let x7 := a.l1 * x4
  let x8 := a.l0 * x3
  let x9 := a.l0 * x4
  let x10 := a.l0 * a.l0
  let x11 := x10 + x6
  let x14 := x8 + x7
  let x15 := x9 + x5
  a.l0 < 2 ^ 64 ∧ a.l1 < 2 ^ 64 ∧ a.l2 < 2 ^ 64 ∧
  x1 < 2 ^ 64 ∧ x2 < 2 ^ 64 ∧ x2_2 < 2 ^ 64 ∧ x3 < 2 ^ 64 ∧ x4 < 2 ^ 64 ∧
  x5 < 2 ^ 128 ∧ x6 < 2 ^ 128 ∧ x7 < 2 ^ 128 ∧ x8 < 2 ^ 128 ∧ x9 < 2 ^ 128 ∧ x10 < 2 ^ 128 ∧
  Fe44CoreDagSafe x11 x15 x14

/-- Full `Slot.w`-only (`< 2^64`) DAG safety for `fe44_carry a` (`poly1305_64.c:325-345`). -/
def Fe44CarryDagSafe (a : Fe44) : Prop :=
  let x2 := a.l0 / 2 ^ 44 + a.l1
  let x3 := x2 / 2 ^ 43 + a.l2
  let x4 := a.l0 % 2 ^ 44 + (x3 / 2 ^ 43) * 5
  let x5 := x4 / 2 ^ 44 + x2 % 2 ^ 43
  let x8 := x5 / 2 ^ 43 + x3 % 2 ^ 43
  a.l0 < 2 ^ 64 ∧ a.l1 < 2 ^ 64 ∧ a.l2 < 2 ^ 64 ∧
  x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 ∧ ((x3 / 2 ^ 43) * 5) < 2 ^ 64 ∧
  x4 < 2 ^ 64 ∧ x5 < 2 ^ 64 ∧ x8 < 2 ^ 64

end

/-! ## 2. Ceiling-Weight Bridge, Bound Hierarchy, and Core `[0, 1, 2, 0, 1]` Proofs -/

public section

theorem poly1305_weights :
    weightNat 130 3 0 = 1 ∧
    weightNat 130 3 1 = 2 ^ 44 ∧
    weightNat 130 3 2 = 2 ^ 87 ∧
    weightNat 130 3 3 = 2 ^ 130 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem eval44_eq_posEval (a : Fe44) :
    eval44 a = posEval (weightNat 130 3) 3 a.toList := by
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  unfold eval44 Fe44.toList posEval toAssoc
  simp only [hr3, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    assocEval]
  have hw := poly1305_weights
  rw [hw.1, hw.2.1, hw.2.2.1]
  omega

theorem Fe44CarryOut.toTight {a : Fe44} (h : Fe44CarryOut a) : Fe44Tight a := by
  rcases h with ⟨h0, h1, h2⟩
  unfold Fe44Tight
  exact ⟨by omega, by omega, by omega⟩

theorem Fe44Tight.toLoose {a : Fe44} (h : Fe44Tight a) : Fe44Loose a := by
  rcases h with ⟨h0, h1, h2⟩
  unfold Fe44Loose
  exact ⟨by omega, by omega, by omega⟩

/-- Exact nonnegative quotient identity for the `[0, 1, 2, 0, 1]` Poly1305 carry-reduce chain:
    `d0 + 2^44·d1 + 2^87·d2 = eval44 (fe44CarryReduceCore d0 d1 d2) + (2^130 - 5) · x19`. -/
theorem fe44CarryReduceCore_eval_eq (d0 d1 d2 : Nat) :
    d0 + 2 ^ 44 * d1 + 2 ^ 87 * d2 =
      eval44 (fe44CarryReduceCore d0 d1 d2) +
        p_poly1305 * (((d0 / 2 ^ 44 + d1) / 2 ^ 43 + d2) / 2 ^ 43) := by
  unfold fe44CarryReduceCore eval44 p_poly1305
  dsimp only []
  obtain ⟨x11, hx11⟩ : ∃ v, d0 / 2 ^ 44 = v := ⟨_, rfl⟩
  obtain ⟨x12, hx12⟩ : ∃ v, d0 % 2 ^ 44 = v := ⟨_, rfl⟩
  have h10 : 2 ^ 44 * x11 + x12 = d0 := by rw [← hx11, ← hx12]; exact Nat.div_add_mod _ _
  rw [hx11, hx12]; clear hx11 hx12
  obtain ⟨x15, hx15⟩ : ∃ v, x11 + d1 = v := ⟨_, rfl⟩
  rw [hx15]
  obtain ⟨x16, hx16⟩ : ∃ v, x15 / 2 ^ 43 = v := ⟨_, rfl⟩
  obtain ⟨x17, hx17⟩ : ∃ v, x15 % 2 ^ 43 = v := ⟨_, rfl⟩
  have h15 : 2 ^ 43 * x16 + x17 = x15 := by rw [← hx16, ← hx17]; exact Nat.div_add_mod _ _
  rw [hx16, hx17]; clear hx16 hx17
  obtain ⟨x18, hx18⟩ : ∃ v, x16 + d2 = v := ⟨_, rfl⟩
  rw [hx18]
  obtain ⟨x19, hx19⟩ : ∃ v, x18 / 2 ^ 43 = v := ⟨_, rfl⟩
  obtain ⟨x20, hx20⟩ : ∃ v, x18 % 2 ^ 43 = v := ⟨_, rfl⟩
  have h18 : 2 ^ 43 * x19 + x20 = x18 := by rw [← hx19, ← hx20]; exact Nat.div_add_mod _ _
  rw [hx19, hx20]; clear hx19 hx20
  obtain ⟨x22, hx22⟩ : ∃ v, x12 + x19 * 5 = v := ⟨_, rfl⟩
  rw [hx22]
  obtain ⟨x23, hx23⟩ : ∃ v, x22 / 2 ^ 44 = v := ⟨_, rfl⟩
  obtain ⟨x24, hx24⟩ : ∃ v, x22 % 2 ^ 44 = v := ⟨_, rfl⟩
  have h22 : 2 ^ 44 * x23 + x24 = x22 := by rw [← hx23, ← hx24]; exact Nat.div_add_mod _ _
  rw [hx23, hx24]; clear hx23 hx24
  obtain ⟨x25, hx25⟩ : ∃ v, x23 + x17 = v := ⟨_, rfl⟩
  rw [hx25]
  obtain ⟨x26, hx26⟩ : ∃ v, x25 / 2 ^ 43 = v := ⟨_, rfl⟩
  obtain ⟨x27, hx27⟩ : ∃ v, x25 % 2 ^ 43 = v := ⟨_, rfl⟩
  have h25 : 2 ^ 43 * x26 + x27 = x25 := by rw [← hx26, ← hx27]; exact Nat.div_add_mod _ _
  rw [hx26, hx27]; clear hx26 hx27
  omega

/-- Shared limb-bound & `< 2^64`/`< 2^128` DAG-safety proof for `fe44CarryReduceCore d0 d1 d2`. -/
theorem fe44CarryReduceCore_bounds_and_dag {d0 d1 d2 : Nat}
    (hd0 : d0 ≤ 2 ^ 95) (hd1 : d1 ≤ 2 ^ 95) (hd2 : d2 ≤ 2 ^ 95) :
    Fe44CarryOut (fe44CarryReduceCore d0 d1 d2) ∧ Fe44CoreDagSafe d0 d1 d2 := by
  unfold fe44CarryReduceCore Fe44CoreDagSafe
  dsimp only []
  obtain ⟨x11, hx11_def⟩ : ∃ v, d0 / 2 ^ 44 = v := ⟨_, rfl⟩
  obtain ⟨x12, hx12_def⟩ : ∃ v, d0 % 2 ^ 44 = v := ⟨_, rfl⟩
  have hx11 : x11 ≤ 2 ^ 51 := by omega
  have hx12 : x12 < 2 ^ 44 := by rw [← hx12_def]; exact Nat.mod_lt _ (by decide)
  rw [hx11_def, hx12_def]; clear hx11_def hx12_def
  obtain ⟨x15, hx15_def⟩ : ∃ v, x11 + d1 = v := ⟨_, rfl⟩
  have hx15 : x15 < 2 ^ 96 := by omega
  rw [hx15_def]; clear hx15_def
  obtain ⟨x16, hx16_def⟩ : ∃ v, x15 / 2 ^ 43 = v := ⟨_, rfl⟩
  obtain ⟨x17, hx17_def⟩ : ∃ v, x15 % 2 ^ 43 = v := ⟨_, rfl⟩
  have hx16 : x16 < 2 ^ 53 := by omega
  have hx17 : x17 < 2 ^ 43 := by rw [← hx17_def]; exact Nat.mod_lt _ (by decide)
  rw [hx16_def, hx17_def]; clear hx16_def hx17_def
  obtain ⟨x18, hx18_def⟩ : ∃ v, x16 + d2 = v := ⟨_, rfl⟩
  have hx18 : x18 < 2 ^ 96 := by omega
  rw [hx18_def]; clear hx18_def
  obtain ⟨x19, hx19_def⟩ : ∃ v, x18 / 2 ^ 43 = v := ⟨_, rfl⟩
  obtain ⟨x20, hx20_def⟩ : ∃ v, x18 % 2 ^ 43 = v := ⟨_, rfl⟩
  have hx19 : x19 < 2 ^ 53 := by omega
  have hx20 : x20 < 2 ^ 43 := by rw [← hx20_def]; exact Nat.mod_lt _ (by decide)
  rw [hx19_def, hx20_def]; clear hx19_def hx20_def
  obtain ⟨x21, hx21_def⟩ : ∃ v, x19 * 5 = v := ⟨_, rfl⟩
  have hx21 : x21 < 5 * 2 ^ 53 := by omega
  rw [hx21_def]; clear hx21_def
  obtain ⟨x22, hx22_def⟩ : ∃ v, x12 + x21 = v := ⟨_, rfl⟩
  have hx22 : x22 < 2 ^ 56 := by omega
  rw [hx22_def]; clear hx22_def
  obtain ⟨x23, hx23_def⟩ : ∃ v, x22 / 2 ^ 44 = v := ⟨_, rfl⟩
  obtain ⟨x24, hx24_def⟩ : ∃ v, x22 % 2 ^ 44 = v := ⟨_, rfl⟩
  have hx23 : x23 < 2 ^ 12 := by omega
  have hx24 : x24 < 2 ^ 44 := by rw [← hx24_def]; exact Nat.mod_lt _ (by decide)
  rw [hx23_def, hx24_def]; clear hx23_def hx24_def
  obtain ⟨x25, hx25_def⟩ : ∃ v, x23 + x17 = v := ⟨_, rfl⟩
  have hx25 : x25 < 2 ^ 44 := by omega
  rw [hx25_def]; clear hx25_def
  obtain ⟨x26, hx26_def⟩ : ∃ v, x25 / 2 ^ 43 = v := ⟨_, rfl⟩
  obtain ⟨x27, hx27_def⟩ : ∃ v, x25 % 2 ^ 43 = v := ⟨_, rfl⟩
  have hx26 : x26 ≤ 1 := by omega
  have hx27 : x27 < 2 ^ 43 := by rw [← hx27_def]; exact Nat.mod_lt _ (by decide)
  rw [hx26_def, hx27_def]; clear hx26_def hx27_def
  obtain ⟨x28, hx28_def⟩ : ∃ v, x26 + x20 = v := ⟨_, rfl⟩
  have hx28 : x28 ≤ 2 ^ 43 := by omega
  rw [hx28_def]; clear hx28_def
  dsimp only [Fe44CarryOut]
  refine ⟨⟨hx24, hx27, hx28⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 3. `fe44_mul`: Modular Correctness & Tight/Loose + DAG Slot Bounds -/

private theorem poly1305_prescale_identity (a b : Fe44) :
    eval44 a * eval44 b =
      (a.l0 * b.l0 + (a.l1 * (b.l2 * 10) + a.l2 * (b.l1 * 10))) +
      2 ^ 44 * (a.l0 * b.l1 + (a.l1 * b.l0 + a.l2 * (b.l2 * 5))) +
      2 ^ 87 * (a.l0 * b.l2 + (a.l1 * (b.l1 * 2) + a.l2 * b.l0)) +
      p_poly1305 * (2 * (a.l1 * b.l2 + a.l2 * b.l1) + 2 ^ 44 * (a.l2 * b.l2)) := by
  unfold eval44 p_poly1305
  have h1 : a.l2 * (b.l2 * 5) = 5 * (a.l2 * b.l2) := by ac_rfl
  have h2 : a.l2 * (b.l1 * 10) = 10 * (a.l2 * b.l1) := by ac_rfl
  have h3 : a.l1 * (b.l2 * 10) = 10 * (a.l1 * b.l2) := by ac_rfl
  have h4 : a.l1 * (b.l1 * 2) = 2 * (a.l1 * b.l1) := by ac_rfl
  have hexp : (a.l0 + 2 ^ 44 * a.l1 + 2 ^ 87 * a.l2) *
      (b.l0 + 2 ^ 44 * b.l1 + 2 ^ 87 * b.l2) =
      a.l0 * b.l0 +
      2 ^ 44 * (a.l0 * b.l1 + a.l1 * b.l0) +
      2 ^ 87 * (a.l0 * b.l2 + 2 * (a.l1 * b.l1) + a.l2 * b.l0) +
      2 ^ 131 * (a.l1 * b.l2 + a.l2 * b.l1) +
      2 ^ 174 * (a.l2 * b.l2) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : 2 ^ 44 * a.l1 * b.l0 = 2 ^ 44 * (a.l1 * b.l0) := by ac_rfl
    have e2 : a.l0 * (2 ^ 44 * b.l1) = 2 ^ 44 * (a.l0 * b.l1) := by ac_rfl
    have e3 : 2 ^ 44 * a.l1 * (2 ^ 44 * b.l1) = 2 ^ 87 * (2 * (a.l1 * b.l1)) := by
      have hp : (2 : Nat) ^ 44 * 2 ^ 44 = 2 ^ 87 * 2 := rfl
      calc 2 ^ 44 * a.l1 * (2 ^ 44 * b.l1)
          = (2 ^ 44 * 2 ^ 44) * (a.l1 * b.l1) := by ac_rfl
        _ = 2 ^ 87 * (2 * (a.l1 * b.l1)) := by rw [hp, Nat.mul_assoc]
    have e4 : 2 ^ 87 * a.l2 * b.l0 = 2 ^ 87 * (a.l2 * b.l0) := by ac_rfl
    have e5 : a.l0 * (2 ^ 87 * b.l2) = 2 ^ 87 * (a.l0 * b.l2) := by ac_rfl
    have e6 : 2 ^ 44 * a.l1 * (2 ^ 87 * b.l2) = 2 ^ 131 * (a.l1 * b.l2) := by
      have hp : (2 : Nat) ^ 44 * 2 ^ 87 = 2 ^ 131 := rfl
      calc 2 ^ 44 * a.l1 * (2 ^ 87 * b.l2)
          = (2 ^ 44 * 2 ^ 87) * (a.l1 * b.l2) := by ac_rfl
        _ = 2 ^ 131 * (a.l1 * b.l2) := by rw [hp]
    have e7 : 2 ^ 87 * a.l2 * (2 ^ 44 * b.l1) = 2 ^ 131 * (a.l2 * b.l1) := by
      have hp : (2 : Nat) ^ 87 * 2 ^ 44 = 2 ^ 131 := rfl
      calc 2 ^ 87 * a.l2 * (2 ^ 44 * b.l1)
          = (2 ^ 87 * 2 ^ 44) * (a.l2 * b.l1) := by ac_rfl
        _ = 2 ^ 131 * (a.l2 * b.l1) := by rw [hp]
    have e8 : 2 ^ 87 * a.l2 * (2 ^ 87 * b.l2) = 2 ^ 174 * (a.l2 * b.l2) := by
      have hp : (2 : Nat) ^ 87 * 2 ^ 87 = 2 ^ 174 := rfl
      calc 2 ^ 87 * a.l2 * (2 ^ 87 * b.l2)
          = (2 ^ 87 * 2 ^ 87) * (a.l2 * b.l2) := by ac_rfl
        _ = 2 ^ 174 * (a.l2 * b.l2) := by rw [hp]
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    omega
  rw [hexp, h1, h2, h3, h4]
  generalize a.l0 * b.l0 = p00
  generalize a.l0 * b.l1 = p01
  generalize a.l1 * b.l0 = p10
  generalize a.l0 * b.l2 = p02
  generalize a.l1 * b.l1 = p11
  generalize a.l2 * b.l0 = p20
  generalize a.l1 * b.l2 = p12
  generalize a.l2 * b.l1 = p21
  generalize a.l2 * b.l2 = p22
  omega

/-- **`fe44_mul` modular correctness (`Nat`):** holds unconditionally for all `a b : Fe44`. -/
theorem fe44_mul_eval_mod (a b : Fe44) :
    eval44 (fe44_mul a b) % p_poly1305 = (eval44 a * eval44 b) % p_poly1305 := by
  rw [poly1305_prescale_identity a b]
  unfold fe44_mul
  dsimp only []
  rw [fe44CarryReduceCore_eval_eq, Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left]

/-- **`fe44_mul` modular correctness (`Int`):** direct bridge for `E.eval : E → Int`. -/
theorem fe44_mul_eval_mod_int (a b : Fe44) :
    ((eval44 (fe44_mul a b) : Nat) : Int) % (p_poly1305 : Int) =
      (((eval44 a : Nat) : Int) * ((eval44 b : Nat) : Int)) % (p_poly1305 : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]
  exact congrArg Int.ofNat (fe44_mul_eval_mod a b)

/-- **`fe44_mul` loose-to-tight bound preservation & full `< 2^64`/`< 2^128` DAG safety.** -/
theorem fe44_mul_bounds_and_dag (a b : Fe44) (ha : Fe44Loose a) (hb : Fe44Loose b) :
    Fe44CarryOut (fe44_mul a b) ∧ Fe44Tight (fe44_mul a b) ∧ Fe44MulDagSafe a b := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  have hb2_5 : b.l2 * 5 ≤ 15 * 2 ^ 43 := by omega
  have hb1_10 : b.l1 * 10 ≤ 30 * 2 ^ 43 := by omega
  have hb2_10 : b.l2 * 10 ≤ 30 * 2 ^ 43 := by omega
  have hb1_2 : b.l1 * 2 ≤ 6 * 2 ^ 43 := by omega
  have hx1 := Nat.mul_le_mul ha2 hb2_5
  have hx2 := Nat.mul_le_mul ha2 hb1_10
  have hx3 := Nat.mul_le_mul ha1 hb2_10
  have hx4 := Nat.mul_le_mul ha2 hb0
  have hx5 := Nat.mul_le_mul ha1 hb1_2
  have hx6 := Nat.mul_le_mul ha1 hb0
  have hx7 := Nat.mul_le_mul ha0 hb2
  have hx8 := Nat.mul_le_mul ha0 hb1
  have hx9 := Nat.mul_le_mul ha0 hb0
  have ⟨hcout, hcore⟩ := fe44CarryReduceCore_bounds_and_dag
    (d0 := a.l0 * b.l0 + (a.l1 * (b.l2 * 10) + a.l2 * (b.l1 * 10)))
    (d1 := a.l0 * b.l1 + (a.l1 * b.l0 + a.l2 * (b.l2 * 5)))
    (d2 := a.l0 * b.l2 + (a.l1 * (b.l1 * 2) + a.l2 * b.l0))
    (by omega) (by omega) (by omega)
  refine ⟨hcout, hcout.toTight, ?_⟩
  unfold Fe44MulDagSafe
  dsimp only []
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, hcore⟩

theorem fe44_mul_bounds_of_loose (a b : Fe44) (ha : Fe44Loose a) (hb : Fe44Loose b) :
    Fe44CarryOut (fe44_mul a b) ∧ Fe44Tight (fe44_mul a b) := by
  have h := fe44_mul_bounds_and_dag a b ha hb
  exact ⟨h.1, h.2.1⟩

theorem fe44_mul_bounds_of_tight (a b : Fe44) (ha : Fe44Tight a) (hb : Fe44Tight b) :
    Fe44Tight (fe44_mul a b) :=
  (fe44_mul_bounds_of_loose a b ha.toLoose hb.toLoose).2

/-! ## 4. `fe44_sqr`: Pointwise Equivalence to `fe44_mul a a`, Modular Spec, & Bounds -/

/-- `fe44_sqr a` (6 wide products) produces the **exact same 3 limbs** as `fe44_mul a a`. -/
theorem fe44_sqr_eq_mul (a : Fe44) : fe44_sqr a = fe44_mul a a := by
  unfold fe44_sqr fe44_mul
  dsimp only []
  have hd0 : a.l0 * a.l0 + a.l1 * ((a.l2 * 5 * 2) * 2) =
      a.l0 * a.l0 + (a.l1 * (a.l2 * 10) + a.l2 * (a.l1 * 10)) := by
    have h1 : a.l1 * ((a.l2 * 5 * 2) * 2) = 20 * (a.l1 * a.l2) := by ac_rfl
    have h2 : a.l1 * (a.l2 * 10) = 10 * (a.l1 * a.l2) := by ac_rfl
    have h3 : a.l2 * (a.l1 * 10) = 10 * (a.l1 * a.l2) := by ac_rfl
    omega
  have hd1 : a.l0 * (a.l1 * 2) + a.l2 * (a.l2 * 5) =
      a.l0 * a.l1 + (a.l1 * a.l0 + a.l2 * (a.l2 * 5)) := by
    have h1 : a.l0 * (a.l1 * 2) = 2 * (a.l0 * a.l1) := by ac_rfl
    have h2 : a.l1 * a.l0 = a.l0 * a.l1 := Nat.mul_comm _ _
    omega
  have hd2 : a.l0 * (a.l2 * 2) + a.l1 * (a.l1 * 2) =
      a.l0 * a.l2 + (a.l1 * (a.l1 * 2) + a.l2 * a.l0) := by
    have h1 : a.l0 * (a.l2 * 2) = 2 * (a.l0 * a.l2) := by ac_rfl
    have h2 : a.l2 * a.l0 = a.l0 * a.l2 := Nat.mul_comm _ _
    omega
  rw [hd0, hd1, hd2]

theorem fe44_sqr_eval_mod (a : Fe44) :
    eval44 (fe44_sqr a) % p_poly1305 = (eval44 a * eval44 a) % p_poly1305 := by
  rw [fe44_sqr_eq_mul, fe44_mul_eval_mod]

theorem fe44_sqr_eval_mod_int (a : Fe44) :
    ((eval44 (fe44_sqr a) : Nat) : Int) % (p_poly1305 : Int) =
      (((eval44 a : Nat) : Int) * ((eval44 a : Nat) : Int)) % (p_poly1305 : Int) := by
  rw [fe44_sqr_eq_mul, fe44_mul_eval_mod_int]

theorem fe44_sqr_bounds_and_dag (a : Fe44) (ha : Fe44Loose a) :
    Fe44CarryOut (fe44_sqr a) ∧ Fe44Tight (fe44_sqr a) ∧ Fe44SqrDagSafe a := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  have hx1 : a.l2 * 5 ≤ 15 * 2 ^ 43 := by omega
  have hx2_2 : (a.l2 * 5 * 2) * 2 ≤ 60 * 2 ^ 43 := by omega
  have hx3 : a.l2 * 2 ≤ 6 * 2 ^ 43 := by omega
  have hx4 : a.l1 * 2 ≤ 6 * 2 ^ 43 := by omega
  have hp5 := Nat.mul_le_mul ha2 hx1
  have hp6 := Nat.mul_le_mul ha1 hx2_2
  have hp7 := Nat.mul_le_mul ha1 hx4
  have hp8 := Nat.mul_le_mul ha0 hx3
  have hp9 := Nat.mul_le_mul ha0 hx4
  have hp10 := Nat.mul_le_mul ha0 ha0
  have ⟨hcout, hcore⟩ := fe44CarryReduceCore_bounds_and_dag
    (d0 := a.l0 * a.l0 + a.l1 * ((a.l2 * 5 * 2) * 2))
    (d1 := a.l0 * (a.l1 * 2) + a.l2 * (a.l2 * 5))
    (d2 := a.l0 * (a.l2 * 2) + a.l1 * (a.l1 * 2))
    (by omega) (by omega) (by omega)
  refine ⟨hcout, hcout.toTight, ?_⟩
  unfold Fe44SqrDagSafe
  dsimp only []
  exact ⟨by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, hcore⟩

theorem fe44_sqr_bounds_of_loose (a : Fe44) (ha : Fe44Loose a) :
    Fe44CarryOut (fe44_sqr a) ∧ Fe44Tight (fe44_sqr a) := by
  have h := fe44_sqr_bounds_and_dag a ha
  exact ⟨h.1, h.2.1⟩

/-! ## 5. `fe44_carry`, `fe44_add`, and `fe44_sub`: Specs & Limb/DAG Bounds -/

theorem fe44_carry_eval_mod (a : Fe44) :
    eval44 (fe44_carry a) % p_poly1305 = eval44 a % p_poly1305 := by
  unfold fe44_carry eval44
  conv => rhs; rw [fe44CarryReduceCore_eval_eq a.l0 a.l1 a.l2]
  unfold eval44
  rw [Nat.add_mul_mod_self_left]

theorem fe44_carry_eval_mod_int (a : Fe44) :
    ((eval44 (fe44_carry a) : Nat) : Int) % (p_poly1305 : Int) =
      ((eval44 a : Nat) : Int) % (p_poly1305 : Int) := by
  rw [← Int.natCast_emod, ← Int.natCast_emod]
  exact congrArg Int.ofNat (fe44_carry_eval_mod a)

theorem fe44_carry_bounds_and_dag (a : Fe44) (ha : Fe44Loose a) :
    Fe44CarryOut (fe44_carry a) ∧ Fe44Tight (fe44_carry a) ∧ Fe44CarryDagSafe a := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  have ⟨hcout, _⟩ := fe44CarryReduceCore_bounds_and_dag
    (d0 := a.l0) (d1 := a.l1) (d2 := a.l2)
    (by omega) (by omega) (by omega)
  refine ⟨hcout, hcout.toTight, ?_⟩
  unfold Fe44CarryDagSafe
  dsimp only []
  exact ⟨by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem fe44_carry_bounds_of_loose (a : Fe44) (ha : Fe44Loose a) :
    Fe44CarryOut (fe44_carry a) ∧ Fe44Tight (fe44_carry a) := by
  have h := fe44_carry_bounds_and_dag a ha
  exact ⟨h.1, h.2.1⟩

theorem fe44_add_eval (a b : Fe44) :
    eval44 (fe44_add a b) = eval44 a + eval44 b := by
  unfold eval44 fe44_add
  dsimp only []
  omega

theorem fe44_add_eval_mod (a b : Fe44) :
    eval44 (fe44_add a b) % p_poly1305 = (eval44 a + eval44 b) % p_poly1305 := by
  rw [fe44_add_eval]

theorem fe44_add_bounds_of_tight (a b : Fe44) (ha : Fe44Tight a) (hb : Fe44Tight b) :
    Fe44Loose (fe44_add a b) ∧
      (fe44_add a b).l0 < 2 ^ 64 ∧ (fe44_add a b).l1 < 2 ^ 64 ∧ (fe44_add a b).l2 < 2 ^ 64 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  unfold Fe44Loose fe44_add
  dsimp only []
  exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

theorem eval44_balance : eval44 fe44Balance = 2 * p_poly1305 := by
  decide

/-- Underflow-freedom witness matching Fable §2.3 `E.sub` condition `lo(bal + a) ≥ hi(b)`. -/
theorem fe44_sub_no_underflow (b : Fe44) (hb : Fe44Tight b) :
    b.l0 ≤ fe44Balance.l0 ∧ b.l1 ≤ fe44Balance.l1 ∧ b.l2 ≤ fe44Balance.l2 := by
  rcases hb with ⟨hb0, hb1, hb2⟩
  unfold fe44Balance
  dsimp only []
  exact ⟨by omega, by omega, by omega⟩

theorem fe44_sub_eval_eq (a b : Fe44) (hb : Fe44Tight b) :
    eval44 (fe44_sub a b) + eval44 b = 2 * p_poly1305 + eval44 a := by
  have hnu := fe44_sub_no_underflow b hb
  have hbal := eval44_balance
  unfold eval44 fe44_sub fe44Balance at *
  dsimp only [] at *
  omega

theorem fe44_sub_eval_mod_nat (a b : Fe44) (hb : Fe44Tight b) :
    eval44 (fe44_sub a b) % p_poly1305 =
      (2 * p_poly1305 + eval44 a - eval44 b) % p_poly1305 := by
  have heq := fe44_sub_eval_eq a b hb
  have hsub : eval44 (fe44_sub a b) = 2 * p_poly1305 + eval44 a - eval44 b := by omega
  rw [hsub]

theorem fe44_sub_eval_mod_int (a b : Fe44) (hb : Fe44Tight b) :
    ((eval44 (fe44_sub a b) : Nat) : Int) % (p_poly1305 : Int) =
      (((eval44 a : Nat) : Int) - ((eval44 b : Nat) : Int)) % (p_poly1305 : Int) := by
  have heq := fe44_sub_eval_eq a b hb
  have hint : ((eval44 (fe44_sub a b) : Nat) : Int) =
      (((eval44 a : Nat) : Int) - ((eval44 b : Nat) : Int)) +
        (p_poly1305 : Int) * 2 := by omega
  rw [hint, Int.add_mul_emod_self_left]

theorem fe44_sub_bounds_of_tight (a b : Fe44) (ha : Fe44Tight a) (hb : Fe44Tight b) :
    Fe44Loose (fe44_sub a b) ∧
      fe44Balance.l0 + a.l0 < 2 ^ 64 ∧
      fe44Balance.l1 + a.l1 < 2 ^ 64 ∧
      fe44Balance.l2 + a.l2 < 2 ^ 64 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  unfold Fe44Loose fe44_sub fe44Balance
  dsimp only []
  exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

end

end LeanQbe.T.Examples.FiatCrypto.Poly1305
