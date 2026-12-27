/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFifoUtil
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 0 Phase 5 Epilogue: Conditional Negation, Sign Packing, Output, & Halt
  (`Ed25519_3Bio.Core0Tail`)

Zero-Kraken-TCB `CoreIoExec` verification of Core 0's Phase 5 epilogue (`ed25519_3core_c0.S`):
1. `c0_cneg_exec` (`0x06e2..0x070e`): pops `f_sign` from `FIFO0`, constant-time conditional
   negation modulo `p25519` of a frozen 8-limb field element `d < p25519`.
2. `c0_pack_out_halt_exec` (`0x0722..0x0738`): packs `x[0] & 1` into bit 31 of frozen `y[7]`,
   reads cycle timer `x31`, pushes the 8-word compressed Ed25519 point to `FIFO2`, pushes
   elapsed cycles (`.fifoPushAny 3`) to `FIFO3`, and halts cleanly (`CoreEndState 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord
   bv32_sub_borrow_eq)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## 1. Pure Specs & Exact IO Traces for Core 0 Phase 5 -/

/-- Exact pure model of `.Lc0_cneg` loop (`~a - bor`, conditional select via `mask`). -/
def cnegLoop (mask : BitVec 32) : List (BitVec 32) → BitVec 32 → List (BitVec 32)
  | [], _ => []
  | a :: rest, bor =>
    let na := a ^^^ 0xffffffff#32
    let bor' : BitVec 32 := if na.ult bor then 1#32 else 0#32
    let d := na - bor
    let out := a ^^^ ((d ^^^ a) &&& mask)
    out :: cnegLoop mask rest bor'

/-- Exact 8-word output of Core 0's conditional negation (`0x06e2..0x070e`) on frozen `ds`. -/
def c0CnegWords (fSign : BitVec 32) (ds : List (BitVec 32)) : List (BitVec 32) :=
  let mask := fSign.sshiftRight 31
  let ws := cnegLoop mask ds 18#32
  let last := ((ws.getD 7 0#32) <<< 1).ushiftRight 1
  ws.take 7 ++ [last]

/-- Exact 8-word compressed Ed25519 point packed by Core 0 (`0x0722..0x072c`). -/
def c0PackWords (xFrz yFrz : List (BitVec 32)) : List (BitVec 32) :=
  yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| ((xFrz.getD 0 0#32) <<< 31)]

/-- Pure PC offsets of one `.Lc0_cneg` iteration (`0x06ea..0x0706`). -/
noncomputable def c0CnegIterOffs : List Nat :=
  [0x06ea, 0x06ec, 0x06f0, 0x06f4, 0x06f8, 0x06fa, 0x06fc, 0x06fe, 0x0700, 0x0702, 0x0704, 0x0706]

/-- Exact IO trace of Core 0's `c0_cneg` block (`0x06e2..0x070e`). -/
noncomputable def c0CnegTrace (fSign : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  (BitVec.ofNat 32 0x06e2, .fifoPop ⟨0, by decide⟩ fSign) ::
  pureOffsTrace 0 (
    [0x06e4, 0x06e6, 0x06e8] ++
    c0CnegIterOffs ++ c0CnegIterOffs ++ c0CnegIterOffs ++ c0CnegIterOffs ++
    c0CnegIterOffs ++ c0CnegIterOffs ++ c0CnegIterOffs ++ c0CnegIterOffs ++
    [0x0708, 0x070a, 0x070c])

/-- Exact IO trace of Core 0 sign-pack, timer read, FIFO2/FIFO3 output & halt (`0x0722..0x0736`). -/
noncomputable def c0PackOutHaltTrace (outWs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x0722, 0x0724, 0x0726, 0x0728, 0x072a] ++
  [(BitVec.ofNat 32 0x072c, .readClk),
   (BitVec.ofNat 32 0x072e, .pure),
   (BitVec.ofNat 32 0x0730, .pure),
   (BitVec.ofNat 32 0x0732, .pure)] ++
  fifoPush2xTrace 0x0596 ⟨2, by decide⟩ outWs ++
  [(BitVec.ofNat 32 0x0734, .fifoPushAny ⟨3, by decide⟩),
   (BitVec.ofNat 32 0x0736, .halt)]

theorem c0CnegTrace_pcs_indep (f₁ f₂ : BitVec 32) :
    (c0CnegTrace f₁).map Prod.fst = (c0CnegTrace f₂).map Prod.fst := rfl

theorem c0PackOutHaltTrace_pcs_indep (o₁ o₂ : List (BitVec 32))
    (h1 : o₁.length = 8) (h2 : o₂.length = 8) :
    (c0PackOutHaltTrace o₁).map Prod.fst = (c0PackOutHaltTrace o₂).map Prod.fst := by
  match o₁, h1, o₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

end

/-! ## 2. Arithmetic Correctness of `c0CnegWords` & `c0PackWords` -/

private theorem bv32_ushiftRight_toNat' (x : BitVec 32) (n : Nat) :
    (x.ushiftRight n).toNat = x.toNat / 2 ^ n := by
  change (x >>> n).toNat = x.toNat / 2 ^ n
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem sshiftRight31_cases (x : BitVec 32) :
    (x.toNat < 2 ^ 31 ∧ x.sshiftRight 31 = 0#32) ∨
    (2 ^ 31 ≤ x.toNat ∧ x.sshiftRight 31 = 0xffffffff#32) := by
  have hx := x.isLt
  have htoInt : (x.sshiftRight 31).toInt = x.toInt / 2 ^ 31 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  by_cases h : x.toNat < 2 ^ 31
  · left
    refine ⟨h, BitVec.eq_of_toInt_eq ?_⟩
    rw [htoInt, BitVec.toInt]
    have h2 : 2 * x.toNat < 2 ^ 32 := by omega
    simp only [h2, ↓reduceIte]
    have : (x.toNat : Int) / 2 ^ 31 = 0 := by omega
    rw [this]
    decide
  · right
    refine ⟨by omega, BitVec.eq_of_toInt_eq ?_⟩
    rw [htoInt, BitVec.toInt]
    have h2 : ¬ (2 * x.toNat < 2 ^ 32) := by omega
    simp only [h2, ↓reduceIte]
    have : ((x.toNat : Int) - ((2 ^ 32 : Nat) : Int)) / 2 ^ 31 = -1 := by omega
    rw [this]
    decide

private theorem bv32_sel_zero (a d : BitVec 32) : a ^^^ ((d ^^^ a) &&& 0#32) = a := by
  simp

private theorem bv32_sel_allOnes (a d : BitVec 32) : a ^^^ ((d ^^^ a) &&& 0xffffffff#32) = d := by
  have h1 : (d ^^^ a) &&& 0xffffffff#32 = d ^^^ a := by
    rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
  rw [h1]
  grind

private theorem bv32_not_eq_sub (a : BitVec 32) :
    (a ^^^ 0xffffffff#32).toNat = 2 ^ 32 - 1 - a.toNat := by
  rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes,
    BitVec.toNat_not]

private theorem bv32_clear_top_bit (x : BitVec 32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  rw [bv32_ushiftRight_toNat', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  have hx := x.isLt
  have h1 : x.toNat = 2 ^ 31 * (x.toNat / 2 ^ 31) + x.toNat % 2 ^ 31 := (Nat.div_add_mod _ _).symm
  have h2 : x.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have h3 : x.toNat * 2 = (x.toNat / 2 ^ 31) * 2 ^ 32 + 2 * (x.toNat % 2 ^ 31) := by omega
  rw [h3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide)]

private theorem cnegLoop_zero : ∀ (ds : List (BitVec 32)) (bor : BitVec 32),
    cnegLoop 0#32 ds bor = ds
  | [], _ => rfl
  | a :: rest, bor => by simp only [cnegLoop, bv32_sel_zero, cnegLoop_zero]

private theorem cnegLoop_allOnes_arith :
    ∀ (ds : List (BitVec 32)) (bor : BitVec 32),
      bor.toNat ≤ 18 →
      let ws := cnegLoop 0xffffffff#32 ds bor
      ws.length = ds.length ∧
      (ds ≠ [] →
        limbs32Val ws + limbs32Val ds + bor.toNat + 1 =
          2 ^ (32 * ds.length) ∨
        limbs32Val ws + limbs32Val ds + bor.toNat + 1 =
          2 ^ (32 * ds.length) + 2 ^ (32 * ds.length)) := by
  intro ds
  induction ds with
  | nil =>
    intro bor _
    exact ⟨rfl, fun h => absurd rfl h⟩
  | cons a rest ih =>
    intro bor hbor
    dsimp only [cnegLoop]
    rw [bv32_sel_allOnes]
    have hna : (a ^^^ 0xffffffff#32).toNat = 2 ^ 32 - 1 - a.toNat := bv32_not_eq_sub a
    have hsub := bv32_sub_borrow_eq (a ^^^ 0xffffffff#32) bor
    have hbor' : (if (a ^^^ 0xffffffff#32).ult bor then (1#32 : BitVec 32) else 0#32).toNat =
        if (a ^^^ 0xffffffff#32).ult bor then 1 else 0 := by split <;> rfl
    have hrec :=
      ih (if (a ^^^ 0xffffffff#32).ult bor then 1#32 else 0#32) (by rw [hbor']; split <;> omega)
    dsimp only at hrec
    refine ⟨by simp [hrec.1], fun _ => ?_⟩
    cases rest with
    | nil =>
      dsimp only [cnegLoop, limbs32Val, List.length_cons, List.length_nil]
      have ha := a.isLt
      split at hsub
      · right
        omega
      · left
        omega
    | cons b rest' =>
      have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
      have htail := hrec.2 hne
      simp only [limbs32Val, List.length_cons]
      have hpow : 2 ^ (32 * (rest'.length + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (rest'.length + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      have ha := a.isLt
      simp only [List.length_cons, limbs32Val] at htail
      rcases htail with ht | ht <;>
        (by_cases hult : (a ^^^ 0xffffffff#32).ult bor = true
         · simp only [hult, ↓reduceIte] at hsub hbor' ht ⊢
           rw [hbor'] at ht
           try (left; omega)
           try (right; omega)
         · simp only [hult, Bool.false_eq_true, ↓reduceIte] at hsub hbor' ht ⊢
           rw [hbor'] at ht
           try (left; omega)
           try (right; omega))

@[expose] public section

theorem c0CnegWords_spec (fSign : BitVec 32) (ds : List (BitVec 32))
    (hlen : ds.length = 8) (hlt : limbs32Val ds < p25519) :
    let out := c0CnegWords fSign ds
    out.length = 8 ∧
    limbs32Val out % p25519 =
      (if fSign.toNat < 2 ^ 31 then limbs32Val ds else (p25519 - limbs32Val ds) % p25519) := by
  dsimp only [c0CnegWords]
  rcases sshiftRight31_cases fSign with ⟨hpos, hmask⟩ | ⟨hneg, hmask⟩
  · rw [hmask, cnegLoop_zero]
    simp only [hpos, ↓reduceIte]
    match ds, hlen with
    | [d0, d1, d2, d3, d4, d5, d6, d7], _ =>
      have hd7lt : d7.toNat < 2 ^ 31 := by
        dsimp only [limbs32Val, p25519] at hlt
        omega
      have hcl : ((d7 <<< 1).ushiftRight 1) = d7 := by
        apply BitVec.eq_of_toNat_eq
        rw [bv32_clear_top_bit, Nat.mod_eq_of_lt hd7lt]
      simp only [List.take, List.getD_cons_zero, List.getD_cons_succ, hcl, List.cons_append,
        List.nil_append]
      exact ⟨rfl, Nat.mod_eq_of_lt hlt⟩
  · rw [hmask]
    simp only [show ¬ (fSign.toNat < 2 ^ 31) by omega, ↓reduceIte]
    have hAr := cnegLoop_allOnes_arith ds 18#32 (by decide)
    dsimp only at hAr
    have hne : ds ≠ [] := by
      intro h
      rw [h] at hlen
      simp at hlen
    have hwsLen : (cnegLoop 0xffffffff#32 ds 18#32).length = 8 := by rw [hAr.1, hlen]
    have hsum := hAr.2 hne
    rw [hlen, show (18#32 : BitVec 32).toNat = 18 from rfl] at hsum
    have hexact : limbs32Val (cnegLoop 0xffffffff#32 ds 18#32) + limbs32Val ds + 19 = 2 ^ 256 := by
      rcases hsum with h1 | h2
      · exact h1
      · exfalso
        have hlt1 : limbs32Val (cnegLoop 0xffffffff#32 ds 18#32) < 2 ^ 256 := by
          have := X25519_1Bio.limbs32Val_lt_pow (cnegLoop 0xffffffff#32 ds 18#32)
          rw [hwsLen] at this
          exact this
        dsimp only [p25519] at hlt
        omega
    match hwl : cnegLoop 0xffffffff#32 ds 18#32, hwsLen with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
      rw [hwl] at hexact
      simp only [List.take, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
        List.nil_append]
      refine ⟨rfl, ?_⟩
      have hSplit : ∀ w : BitVec 32,
          limbs32Val [w0, w1, w2, w3, w4, w5, w6, w] =
            limbs32Val [w0, w1, w2, w3, w4, w5, w6] + 2 ^ 224 * w.toNat := fun w => by
        have h := X25519_1Bio.limbs32Val_append [w0, w1, w2, w3, w4, w5, w6] [w]
        simpa [limbs32Val] using h
      have hlo : limbs32Val [w0, w1, w2, w3, w4, w5, w6] < 2 ^ 224 :=
        X25519_1Bio.limbs32Val_lt_pow [w0, w1, w2, w3, w4, w5, w6]
      rw [hSplit w7] at hexact
      have hw7ge : 2 ^ 31 ≤ w7.toNat := by
        have hlt2 : limbs32Val ds < 2 ^ 255 - 19 := hlt
        omega
      have hw7cl : ((w7 <<< 1).ushiftRight 1).toNat = w7.toNat - 2 ^ 31 := by
        rw [bv32_clear_top_bit]
        have := w7.isLt
        omega
      have hval : limbs32Val [w0, w1, w2, w3, w4, w5, w6, (w7 <<< 1).ushiftRight 1] =
          p25519 - limbs32Val ds := by
        rw [hSplit _, hw7cl]
        have hp : p25519 = 2 ^ 255 - 19 := rfl
        have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
        have h256 : 2 ^ 256 = 2 * 2 ^ 255 := by decide
        rw [hp, Nat.mul_sub, h255]
        omega
      rw [hval]

theorem c0PackWords_spec (xFrz yFrz : List (BitVec 32))
    (hxLen : xFrz.length = 8) (hyLen : yFrz.length = 8) (hyLt : limbs32Val yFrz < 2 ^ 255) :
    let out := c0PackWords xFrz yFrz
    out.length = 8 ∧
    limbs32Val out = limbs32Val yFrz + 2 ^ 255 * (limbs32Val xFrz % 2) := by
  match xFrz, hxLen, yFrz, hyLen with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _, [y0, y1, y2, y3, y4, y5, y6, y7], _ =>
    simp only [c0PackWords, List.take, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append]
    refine ⟨rfl, ?_⟩
    have hy7lt : y7.toNat < 2 ^ 31 := by
      dsimp only [limbs32Val] at hyLt
      omega
    have hsh : (x0 <<< 31).toNat = 2 ^ 31 * (x0.toNat % 2) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hdiv : x0.toNat = 2 * (x0.toNat / 2) + x0.toNat % 2 := (Nat.div_add_mod _ 2).symm
      have hmod : x0.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
      have h1 : x0.toNat * 2 ^ 31 = (x0.toNat / 2) * 2 ^ 32 + 2 ^ 31 * (x0.toNat % 2) := by omega
      rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hpack : (y7 ||| (x0 <<< 31)).toNat = y7.toNat + 2 ^ 31 * (x0.toNat % 2) := by
      rw [BitVec.toNat_or, hsh]
      rcases (by omega : x0.toNat % 2 = 0 ∨ x0.toNat % 2 = 1) with h0 | h1
      · rw [h0]
        simp
      · rw [h1, Nat.mul_one]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hi : i < 31
        · have hne : 31 ≠ i := by omega
          simp only [decide_eq_false hne, Bool.or_false]
          have hdiv : (y7.toNat + 2 ^ 31) / 2 ^ i = y7.toNat / 2 ^ i + 2 ^ (31 - i) := by
            have : 2 ^ 31 = 2 ^ i * 2 ^ (31 - i) := by
              rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            rw [this, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
          have hpow2 : 2 ^ (31 - i) = 2 * 2 ^ (31 - i - 1) := by
            rw [← Nat.pow_succ']
            exact congrArg (2 ^ ·) (by omega)
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hpow2, Nat.one_and_eq_mod_two,
            Nat.add_mul_mod_self_left]
        · by_cases heq : i = 31
          · subst heq
            simp only [decide_true, Bool.or_true, Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.one_and_eq_mod_two]
            rw [Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hy7lt]
            decide
          · have hne : 31 ≠ i := by omega
            have hlt2 : y7.toNat + 2 ^ 31 < 2 ^ i := by
              have h1' : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            simp only [decide_eq_false hne, Bool.or_false,
              Nat.testBit_lt_two_pow (by omega : y7.toNat < 2 ^ i), Nat.testBit_lt_two_pow hlt2]
    have hxmod : limbs32Val [x0, x1, x2, x3, x4, x5, x6, x7] % 2 = x0.toNat % 2 := by
      dsimp only [limbs32Val]
      rw [show (2 ^ 32 : Nat) = 2 * 2 ^ 31 from rfl, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hSplitY : ∀ w : BitVec 32,
        limbs32Val [y0, y1, y2, y3, y4, y5, y6, w] =
          limbs32Val [y0, y1, y2, y3, y4, y5, y6] + 2 ^ 224 * w.toNat := fun w => by
      have h := X25519_1Bio.limbs32Val_append [y0, y1, y2, y3, y4, y5, y6] [w]
      simpa [limbs32Val] using h
    rw [hxmod, hSplitY _, hSplitY y7, hpack, Nat.mul_add, ← Nat.mul_assoc,
      show 2 ^ 224 * 2 ^ 31 = 2 ^ 255 by decide, Nat.add_assoc]

end

/-! ## 3. Machine-Code `CoreIoExec` Proofs for `c0_cneg` & `c0_pack_out_halt` -/

private noncomputable def c0CnegIterOps : List (Nat × MiniOp × Nat) :=
  [(0x06ea, .lw .x14 .x10 0, 2), (0x06ec, .imm .xori .x13 .x14 (-1), 4),
   (0x06f0, .bin .sltu .x7 .x13 .x5, 4), (0x06f4, .bin .sub .x13 .x13 .x5, 4),
   (0x06f8, .bin .add .x5 .x0 .x7, 2), (0x06fa, .bin .xor .x13 .x13 .x14, 2),
   (0x06fc, .bin .and .x13 .x13 .x8, 2), (0x06fe, .bin .xor .x14 .x14 .x13, 2),
   (0x0700, .sw .x14 .x10 0, 2), (0x0702, .imm .addi .x10 .x10 4, 2),
   (0x0704, .imm .addi .x15 .x15 (-1), 2)]

private theorem dec_c0CnegIter : decodeSLBlock 0 0x06ea 11 = some c0CnegIterOps := by decide +kernel
private theorem chk_c0CnegBr : checkBranchAt 0 0x0706 1 .x15 .x0 (-28) 2 = true := by decide +kernel

private theorem bv32_add_k_toNat'' {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem c0CnegLoop_exec :
    ∀ (n : Nat) (_hn : 0 < n) (_hnLt : n ≤ 8) (ds : List (BitVec 32))
      (st : BioCoreState) (im : Imem) (pPtr mask bor : BitVec 32),
      isCoreStackRange 0 pPtr n → readWords im pPtr n = ds →
      coreImemLoaded 0 im → st.trapped = false → st.pendingWb = none →
      st.pc = BitVec.ofNat 32 0x06ea →
      st.regs.X5 = bor → st.regs.X8 = mask → st.regs.X10 = pPtr →
      st.regs.X15 = BitVec.ofNat 32 n →
      let ws := cnegLoop mask ds bor
      CoreIoExec (activeCoreId 0) (pureOffsTrace 0 (List.replicate n c0CnegIterOffs).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m => m = writeWords im pPtr ws ∧ coreImemLoaded 0 m ∧
          s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = BitVec.ofNat 32 0x0708 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X14 = ws.getD (n - 1) 0#32) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro _ hnLt ds st im pPtr mask bor hp hds hload hnt hnp hpc hx5 hx8 hx10 hx15
    have hdsLen : ds.length = k + 1 := by rw [← hds, readWords_length]
    match ds, hdsLen with
    | d0 :: ds', hdsLen' =>
      rcases hp with ⟨hpLo, hpAl, hpLt⟩
      dsimp only [readWords] at hds
      have hd0 : im.readWord (pPtr.extractLsb' 2 10) = d0 := (List.cons.inj hds).1
      have hrest : readWords im (pPtr + 4#32) k = ds' := (List.cons.inj hds).2
      have hStk0 : isCoreStackAddr 0 (pPtr + (0 : Int64).toBitVec.setWidth 32) := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨hpLo, by omega, hpAl⟩
      have hLoc0 : isLocalWordAddr (pPtr + (0 : Int64).toBitVec.setWidth 32) :=
        ⟨hStk0.2.1, hStk0.2.2⟩
      rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, tr, pwb⟩
      dsimp only at hnt hnp hpc hx5 hx8 hx10 hx15
      subst tr
      subst pwb
      subst hpc
      subst r5
      subst r8
      subst r10
      subst hx15
      let st0 : BioCoreState :=
        ⟨BitVec.ofNat 32 0x06ea,
         ⟨r1, r2, r3, r4, bor, r6, r7, mask, r9, pPtr, r11, r12, r13, r14, BitVec.ofNat 32 (k + 1)⟩,
         r26, r27, false, none⟩
      have hBlk := coreIoExec_of_slBlock 0 0x06ea 11 c0CnegIterOps st0 im [] dec_c0CnegIter
        hload rfl rfl rfl (by
          dsimp only [st0, c0CnegIterOps, SLBlockPre, MiniPre, execMini, evalBinOp3, evalImmOp3,
            X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
          exact ⟨hLoc0, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            hStk0, trivial, trivial, trivial⟩)
      dsimp only [st0, c0CnegIterOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hd0,
        show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, BitVec.zero_add] at hBlk
      have hTr : pureOffsTrace 0 (List.replicate (k + 1) c0CnegIterOffs).flatten =
          [(BitVec.ofNat 32 0x06ea, .pure), (BitVec.ofNat 32 0x06ec, .pure),
           (BitVec.ofNat 32 0x06f0, .pure), (BitVec.ofNat 32 0x06f4, .pure),
           (BitVec.ofNat 32 0x06f8, .pure), (BitVec.ofNat 32 0x06fa, .pure),
           (BitVec.ofNat 32 0x06fc, .pure), (BitVec.ofNat 32 0x06fe, .pure),
           (BitVec.ofNat 32 0x0700, .pure), (BitVec.ofNat 32 0x0702, .pure),
           (BitVec.ofNat 32 0x0704, .pure)] ++
          ([(BitVec.ofNat 32 0x0706, .pure)] ++
            pureOffsTrace 0 (List.replicate k c0CnegIterOffs).flatten) := by
        simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace,
          c0CnegIterOffs, List.map_cons, List.cons_append, List.nil_append, Nat.zero_add]
      rw [hTr]
      refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      have hdec1 : BitVec.ofNat 32 (k + 1) + 0xffffffff#32 = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
        rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32),
          show k + 1 + (2 ^ 32 - 1) = 2 ^ 32 + k by omega, Nat.add_mod_left]
      rw [hdec1] at hs1
      have hBr := coreIoExec_branch 0 0x0706 1 .x15 .x0 (-28) 2 (BitVec.ofNat 32 0x06ea)
        (BitVec.ofNat 32 0x0708) s1 m1 chk_c0CnegBr (by decide) (by decide) hld1 hnt1 hnp1
        (by rw [hs1]; dsimp only; decide)
      refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
      rw [hs1] at hs2
      subst m2
      dsimp only [cnegLoop]
      cases k with
      | zero =>
        cases ds' with
        | nil =>
          dsimp only [List.replicate, List.flatten, pureOffsTrace, List.map, cnegLoop,
            List.getD_cons_zero]
          have hs2Pc : s2.pc = BitVec.ofNat 32 0x0708 := by
            rw [hs2]
            simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
            rfl
          exact CoreIoExec.nil fun s m ⟨hs, hm⟩ => by
            subst hs
            subst hm
            rw [hs2, hm1]
            exact ⟨rfl, by rw [← hm1]; exact hld2, rfl, rfl, by rw [← hs2]; exact hs2Pc, rfl, rfl⟩
        | cons _ _ => simp at hdsLen'
      | succ k' =>
        have hNe0 : (BitVec.ofNat 32 (k' + 1) != 0#32) = true := by
          simp only [bne_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hs2Pc : s2.pc = BitVec.ofNat 32 0x06ea := by
          rw [hs2]
          simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get, hNe0]
          rfl
        have hm1Ag : imemAgreeOutside im m1 (pPtr.toNat / 4) (pPtr.toNat / 4 + 1) := by
          rw [hm1]
          have hidx : (pPtr.extractLsb' 2 10).toNat = pPtr.toNat / 4 := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
            omega
          exact imemAgreeOutside_writeWord (by omega) (by omega) _
        have hp4 := bv32_add_k_toNat'' (a := pPtr) (k := 4) (by omega)
        have hds1 : readWords m1 (pPtr + 4#32) (k' + 1) = ds' := by
          rw [X25519_1Bio.readWords_eq_of_agreeOutside hm1Ag (by omega) (by omega)
            (.inr (by omega)), hrest]
        have hRec := ih (by omega) (by omega) ds' s2 m1 (pPtr + 4#32) mask _
          ⟨by omega, by omega, by omega⟩ hds1 hld2 hnt2 hnp2 hs2Pc (by rw [hs2]) (by rw [hs2])
          (by rw [hs2]) (by rw [hs2])
        refine hRec.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx2E, hx14E⟩ =>
          ?_
        have hx2' : s2.regs.X2 = r2 := by rw [hs2]
        refine ⟨by rw [hmE, hm1]; rfl, hldE, hntE, hnpE, hpcE, hx2E.trans hx2', ?_⟩
        simpa only [Nat.add_sub_cancel, List.getD_cons_succ] using hx14E

@[expose] public section

/-- Full `CoreIoExec` specification for Core 0's Phase 5 conditional negation (`0x06e2..0x070e`). -/
theorem c0_cneg_exec (st : BioCoreState) (im : Imem) (fSign : BitVec 32) (ds : List (BitVec 32))
    (hsp : st.regs.X2 = 0x0f90#32) (ha0 : st.regs.X10 = 0x0fb0#32)
    (hds : readWords im 0x0fb0#32 8 = ds)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 0x06e2) :
    CoreIoExec (activeCoreId 0) (c0CnegTrace fSign)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0fb0#32 8 = c0CnegWords fSign ds ∧
        imemAgreeOutside im m (0x0fb0 / 4) (0x0fd0 / 4) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 0x070e ∧ s.regs.X2 = 0x0f90#32) := by
  have hTr : c0CnegTrace fSign =
      [(BitVec.ofNat 32 0x06e2, .fifoPop ⟨0, by decide⟩ fSign),
       (BitVec.ofNat 32 0x06e4, .pure), (BitVec.ofNat 32 0x06e6, .pure),
       (BitVec.ofNat 32 0x06e8, .pure)] ++
      (pureOffsTrace 0 (List.replicate 8 c0CnegIterOffs).flatten ++
        [(BitVec.ofNat 32 0x0708, .pure), (BitVec.ofNat 32 0x070a, .pure),
         (BitVec.ofNat 32 0x070c, .pure)]) := by
    simp only [c0CnegTrace, pureOffsTrace, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
        Nat.zero_add]
  rw [hTr]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hsp ha0 hnt hnp hpc
  subst tr
  subst pwb
  subst hpc
  subst hsp
  subst ha0
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 0x06e2,
     ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, 0x0fb0#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPre := coreIoExec_of_slBlock 0 0x06e2 4
    [(0x06e2, .fifoPop .x8 ⟨0, by decide⟩, 2),
     (0x06e4, .imm .srai .x8 .x8 (Int64.ofNat 31), 2),
     (0x06e6, .imm .addi .x5 .x0 18, 2),
     (0x06e8, .imm .addi .x15 .x0 8, 2)]
    st0 im [fSign] (by decide +kernel) hload rfl rfl rfl
    (by dsimp only [st0, SLBlockPre, MiniPre, execMini]; exact ⟨by simp, trivial, trivial, trivial,
      trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, List.headD,
      List.tail] at hPre
  refine hPre.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hLoop := c0CnegLoop_exec 8 (by decide) (by decide) ds s1 im 0x0fb0#32
    (fSign.sshiftRight 31) 18#32 ⟨by decide, by decide, by decide⟩ hds hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; decide) (by rw [hs1]; dsimp only; decide)
    (by rw [hs1]; rfl) (by rw [hs1]) (by rw [hs1]; dsimp only; decide)
  refine hLoop.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2_2, hx14_2⟩ => ?_
  have hx2_val : s2.regs.X2 = 0x0f90#32 := by rw [hx2_2, hs1]
  rcases s2 with ⟨pc2, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, tr2, pwb2⟩
  dsimp only at hnt2 hnp2 hpc2 hx2_val hx14_2
  subst tr2
  subst pwb2
  subst hpc2
  subst hx2_val
  subst hx14_2
  let st2 : BioCoreState :=
    ⟨BitVec.ofNat 32 0x0708,
     ⟨q1, 0x0f90#32, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13,
      (cnegLoop (fSign.sshiftRight 31) ds 18#32).getD 7 0#32, q15⟩,
     q26, q27, false, none⟩
  have hEpi := coreIoExec_of_slBlock 0 0x0708 3
    [(0x0708, .imm .slli .x14 .x14 (Int64.ofNat 1), 2),
     (0x070a, .imm .srli .x14 .x14 (Int64.ofNat 1), 2),
     (0x070c, .sw .x14 .x2 60, 2)]
    st2 m2 [] (by decide +kernel) hld2 rfl rfl rfl (by
      dsimp only [st2, SLBlockPre, MiniPre, execMini, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, ⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [st2, evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEpi
  refine hEpi.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  have hdsLen : ds.length = 8 := by rw [← hds, readWords_length]
  have hwsLen : (cnegLoop (fSign.sshiftRight 31) ds 18#32).length = 8 := by
    have : ∀ (m : BitVec 32) (xs : List (BitVec 32)) (b : BitVec 32),
        (cnegLoop m xs b).length = xs.length := fun m xs => by
      induction xs with
      | nil =>
        intro _
        rfl
      | cons _ _ ih =>
        intro _
        simp [cnegLoop, ih]
    rw [this, hdsLen]
  have hm2Ag : imemAgreeOutside im m2 (0x0fb0 / 4) (0x0fd0 / 4) := by
    rw [hm2]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hwsLen]; decide)
      (by rw [hwsLen]; decide)
  have hm3Ag : imemAgreeOutside im m3 (0x0fb0 / 4) (0x0fd0 / 4) := by
    rw [hm3, show 0x0f90#32 + (60 : Int64).toBitVec.setWidth 32 = 0x0fcc#32 by decide]
    exact imemAgreeOutside_trans hm2Ag (imemAgreeOutside_writeWord (by decide) (by decide) _)
  refine ⟨?_, hm3Ag, hld3, hnt3, hnp3, by rw [hs3]; dsimp only; decide, by rw [hs3]⟩
  have hRd2 : readWords m2 0x0fb0#32 8 = cnegLoop (fSign.sshiftRight 31) ds 18#32 := by
    rw [hm2]
    have h := readWords_writeWords_same im 0x0fb0#32 (cnegLoop (fSign.sshiftRight 31) ds 18#32)
      (by decide) (by rw [hwsLen]; decide)
    rwa [hwsLen] at h
  rw [hm3, show (Int64.ofNat 1).toBitVec.toNat = 1 from rfl,
    show 0x0f90#32 + (60 : Int64).toBitVec.setWidth 32 = 0x0fcc#32 by decide]
  dsimp only [c0CnegWords]
  match hwl : cnegLoop (fSign.sshiftRight 31) ds 18#32, hwsLen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    rw [hwl] at hRd2
    simp only [List.take, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
      List.nil_append, readWords] at hRd2 ⊢
    have hNe : ∀ (a : BitVec 10), a ≠ ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) →
        (m2.writeWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10)
          ((w7 <<< 1).ushiftRight 1)).readWord a = m2.readWord a := fun a hne =>
      WordMem.readWord_writeWord_ne m2 (hne := hne.symm) _
    have hEq :
      ((0x0fb0#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32).extractLsb' 2 10 =
        ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) := by decide
    rw [hNe _ (by decide), hNe _ (by decide), hNe _ (by decide), hNe _ (by decide),
      hNe _ (by decide), hNe _ (by decide), hNe _ (by decide), hEq,
      WordMem.readWord_writeWord_same]
    injection hRd2 with hw0 hr'
    injection hr' with hw1 hr'
    injection hr' with hw2 hr'
    injection hr' with hw3 hr'
    injection hr' with hw4 hr'
    injection hr' with hw5 hr'
    injection hr' with hw6 _
    rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6]

/-- Full `CoreIoExec` specification for Core 0's sign-bit pack, timer, FIFO2/FIFO3 output,
and clean halt (`0x0722..0x0736`). -/
theorem c0_pack_out_halt_exec (st : BioCoreState) (im : Imem) (xFrz yFrz : List (BitVec 32))
    (hsp : st.regs.X2 = 0x0f90#32) (ha0 : st.regs.X10 = 0x0fb0#32)
    (hx : readWords im 0x0f90#32 8 = xFrz) (hy : readWords im 0x0fb0#32 8 = yFrz)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 0x0722) :
    CoreIoExec (activeCoreId 0) (c0PackOutHaltTrace (c0PackWords xFrz yFrz))
      (fun s m => s = st ∧ m = im)
      (fun s m => CoreEndState 0 s m ∧ coreImemLoaded 0 m ∧ s.pc = BitVec.ofNat 32 0x0736) := by
  have hxLen : xFrz.length = 8 := by rw [← hx, readWords_length]
  have hyLen : yFrz.length = 8 := by rw [← hy, readWords_length]
  have hTr : c0PackOutHaltTrace (c0PackWords xFrz yFrz) =
      [(BitVec.ofNat 32 0x0722, .pure), (BitVec.ofNat 32 0x0724, .pure),
       (BitVec.ofNat 32 0x0726, .pure), (BitVec.ofNat 32 0x0728, .pure),
       (BitVec.ofNat 32 0x072a, .pure)] ++
      ([(BitVec.ofNat 32 0x072c, .readClk)] ++
      ([(BitVec.ofNat 32 0x072e, .pure), (BitVec.ofNat 32 0x0730, .pure)] ++
      ([(BitVec.ofNat 32 0x0732, .pure)] ++
      (fifoPush2xTrace 0x0596 ⟨2, by decide⟩ (c0PackWords xFrz yFrz) ++
      ([(BitVec.ofNat 32 0x0734, .fifoPushAny ⟨3, by decide⟩)] ++
        [(BitVec.ofNat 32 0x0736, .halt)]))))) := by
    simp only [c0PackOutHaltTrace, pureOffsTrace, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, Nat.zero_add]
  rw [hTr]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hsp ha0 hnt hnp hpc
  subst tr
  subst pwb
  subst hpc
  subst hsp
  subst ha0
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 0x0722,
     ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, 0x0fb0#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPack := coreIoExec_of_slBlock 0 0x0722 5
    [(0x0722, .lw .x13 .x2 0, 2), (0x0724, .imm .slli .x13 .x13 (Int64.ofNat 31), 2),
     (0x0726, .lw .x14 .x2 60, 2), (0x0728, .bin .or .x14 .x14 .x13, 2),
     (0x072a, .sw .x14 .x2 60, 2)]
    st0 im [] (by decide +kernel) hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini, evalBinOp3, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, trivial, ⟨by decide, by decide⟩, trivial,
        ⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPack
  refine hPack.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  have hClk := coreIoExec_clkRd 0 0x072c .x13 2 s1 m1 (by decide +kernel) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; decide)
  refine hClk.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  rcases hs2 with ⟨v, hs2⟩
  rw [hs1] at hs2
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hs2
  subst m2
  have hSub := coreIoExec_of_slBlock 0 0x072e 2
    [(0x072e, .lw .x14 .x2 108, 2), (0x0730, .bin .sub .x13 .x13 .x14, 2)]
    s2 m1 [] (by decide +kernel) hld2 hnt2 hnp2 (by rw [hs2]) (by
      rw [hs2]
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide⟩, trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalBinOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hSub
  refine hSub.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  rw [hs2] at hs3
  subst m3
  have hJal := coreIoExec_jal 0 0x0732 .x1 (-412) 2 (BitVec.ofNat 32 0x0734)
    (BitVec.ofNat 32 0x0596) s3 m1 (by decide +kernel) (by decide) (by decide) hld3 hnt3 hnp3
    (by rw [hs3]; dsimp only; decide)
  refine hJal.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  rw [hs3] at hs4
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hs4
  subst m4
  have hRdPack : readWords m1 0x0fb0#32 8 = c0PackWords xFrz yFrz := by
    have hx0 : im.readWord ((0x0f90#32 : BitVec 32).extractLsb' 2 10) = xFrz.getD 0 0#32 := by
      have h1 := congrArg (fun l => l.getD 0 0#32) hx
      simpa only [readWords, List.getD_cons_zero] using h1
    have hy7 : im.readWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) = yFrz.getD 7 0#32 := by
      have h1 := readWords_getElem im 0x0fb0#32 8 7 (by decide) (by decide)
      rw [List.getD_eq_getElem?_getD, ← hy,
        List.getElem?_eq_getElem (by rw [readWords_length]; decide), Option.getD_some, h1]
      rfl
    have hm1Eq : m1 = im.writeWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10)
        (yFrz.getD 7 0#32 ||| ((xFrz.getD 0 0#32) <<< 31)) := by
      rw [hm1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hx0,
        show (Int64.ofNat 31).toBitVec.toNat = 31 from rfl,
        show 0x0f90#32 + (60 : Int64).toBitVec.setWidth 32 = 0x0fcc#32 by decide, hy7]
    rw [hm1Eq]
    match yFrz, hyLen with
    | [y0, y1, y2, y3, y4, y5, y6, y7], _ =>
      simp only [readWords, c0PackWords, List.take, List.getD_cons_zero, List.getD_cons_succ,
        List.cons_append, List.nil_append] at hy ⊢
      have hNe : ∀ (a : BitVec 10), a ≠ ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) →
          (im.writeWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10)
            (y7 ||| ((xFrz.getD 0 0#32) <<< 31))).readWord a = im.readWord a := fun a hne =>
        WordMem.readWord_writeWord_ne im (hne := hne.symm) _
      have hEq :
        ((0x0fb0#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 +
          4#32).extractLsb' 2 10 =
          ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) := by decide
      rw [hNe _ (by decide), hNe _ (by decide), hNe _ (by decide), hNe _ (by decide),
        hNe _ (by decide), hNe _ (by decide), hNe _ (by decide), hEq,
        WordMem.readWord_writeWord_same]
      injection hy with hy0 hy'
      injection hy' with hy1 hy'
      injection hy' with hy2 hy'
      injection hy' with hy3 hy'
      injection hy' with hy4 hy'
      injection hy' with hy5 hy'
      injection hy' with hy6 _
      rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6]
  have hPush := c0_push_x18_exec s4 m1 0x0fb0#32 (BitVec.ofNat 32 0x0734) (c0PackWords xFrz yFrz)
    ⟨by decide, by decide⟩ hRdPack (by decide) hld4 hnt4 hnp4 (by rw [hs4]) (by rw [hs4])
      (by rw [hs4])
  refine hPush.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, _, _⟩ => ?_
  subst m5
  have hF3 := coreIoExec_fifoPushAny 0 0x0734 ⟨3, by decide⟩ .x13 2 s5 m1 (by decide +kernel)
    hld5 hnt5 hnp5 hpc5
  refine hF3.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hHalt := coreIoExec_halt 0 0x0736 s6 m1 (by decide +kernel) hld6 hnt6 hnp6
    (by rw [hs6])
  refine hHalt.conseq (fun _ _ h => h) fun s7 m7 ⟨hs7, hm7, hld7⟩ => ?_
  exact ⟨by rw [hs7]; rfl, hld7, by rw [hs7, hs6]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
