/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.LazyFold

/-!
# Lazy P-256 Field Addition & Subtraction (`P256.XyzzEcdsa1Bio.FieldBasic`)

Exact alias-safe `XyzzRun` contracts and mod-`p256` algebraic correctness for:
1. `fe_add` (`0x03f8`, `137` steps): `out ≡ a + b (mod p256)`, `out < 2^256`.
2. `fe_sub` (`0x0438`, `160` steps): `out + b ≡ a (mod p256)`, `out < 2^256`.

Also exports the shared algebraic fold lemmas (`lazyFoldAdd_mod_p256`, `lazyFoldSub_mod_p256`)
and list-slicing helpers reused by `FieldSub2u`, `FieldMod`, and `FeMul`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Shared List-Slicing & Algebraic Fold Lemmas -/

theorem list_eq_8 {α : Type} {xs : List α} (h : xs.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, xs = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  rcases xs with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ | simp at h

theorem xyzz_drop_cut {α : Type} (xs : List α) (a b : Nat) :
    xs.drop a = (xs.drop a).take b ++ xs.drop (a + b) := by
  calc xs.drop a
      = (xs.drop a).take b ++ (xs.drop a).drop b := (List.take_append_drop b (xs.drop a)).symm
    _ = (xs.drop a).take b ++ xs.drop (a + b) := by rw [List.drop_drop, Nat.add_comm]

theorem xyzz_drop_split1 {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.drop i = [xs[i]'hi] ++ xs.drop (i + 1) := by
  apply List.ext_getElem
  · simp
  · intro k hk _; cases k with | zero => simp | succ j => simp

private theorem xyzzWordsVal_eq_lo7_hi (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] =
      xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6] + 2 ^ 224 * w7.toNat := by
  simpa [xyzzWordsVal] using xyzzWordsVal_append [w0, w1, w2, w3, w4, w5, w6] [w7]

theorem lazyFoldAdd_mod_p256 {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32} {c8 A B : Nat}
    (hc8 : c8 ≤ 1)
    (hsum : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + c8 * 2 ^ 256 = A + B) :
    let c8v := BitVec.ofNat 32 c8
    let a5 := (if w7 + c8v < c8v then 1#32 else 0#32) + c8v
    xyzzWordsVal (lazyFoldAddWords w0 w1 w2 w3 w4 w5 w6 w7 a5) % p256 = (A + B) % p256 := by
  dsimp only
  let c8v := BitVec.ofNat 32 c8
  let ov : BitVec 32 := if w7 + c8v < c8v then 1#32 else 0#32
  let a5 := ov + c8v
  have hc8v : c8v.toNat = c8 := by
    simp only [c8v, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hltIff : (w7 + c8v < c8v) ↔ w7.toNat + c8 ≥ 2 ^ 32 := by
    have hw7 := w7.isLt; simp only [BitVec.lt_def, BitVec.toNat_add, hc8v]; omega
  have hov : ov.toNat = if w7.toNat + c8 ≥ 2 ^ 32 then 1 else 0 := by
    by_cases h : w7.toNat + c8 ≥ 2 ^ 32
    · have h1 : w7 + c8v < c8v := hltIff.mpr h
      simp [ov, h, h1]
    · have h1 : ¬ (w7 + c8v < c8v) := fun hc => h (hltIff.mp hc)
      simp [ov, h, h1]
  have hovLe : ov.toNat ≤ 1 := by rw [hov]; split <;> omega
  have ha5 : a5.toNat = ov.toNat + c8 := by
    simp only [a5, BitVec.toNat_add, hc8v]; exact Nat.mod_eq_of_lt (by omega)
  have hval := lazyFoldAddWords_val w0 w1 w2 w3 w4 w5 w6 w7 a5 (by omega)
  have hlo7Lt : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6] < 2 ^ 224 := by
    simpa using xyzzWordsVal_lt [w0, w1, w2, w3, w4, w5, w6]
  have hwDecomp := xyzzWordsVal_eq_lo7_hi w0 w1 w2 w3 w4 w5 w6 w7
  have hpD := p256_add_delta; have hpDLt := p256Delta_lt_pow224
  have hpDPos : 2 ^ 223 < p256Delta := by decide
  have hw7Lt := w7.isLt
  rw [hval]
  by_cases hwrap : w7.toNat + c8 ≥ 2 ^ 32
  · have hc81 : c8 = 1 := by omega
    have hw7max : w7.toNat = 2 ^ 32 - 1 := by omega
    have ha52 : a5.toNat = 2 := by rw [ha5, hov]; simp [hwrap]; omega
    have hge : 2 ^ 256 ≤ xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + 2 * p256Delta := by omega
    have hlt2 : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + 2 * p256Delta < 2 * 2 ^ 256 := by
      omega
    rw [ha52, show (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + 2 * p256Delta) % 2 ^ 256 =
      xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + 2 * p256Delta - 2 ^ 256 by omega]
    rw [← show (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + 2 * p256Delta - 2 ^ 256) +
      2 * p256 = A + B by omega, Nat.add_mul_mod_self_right]
  · have ha5c : a5.toNat = c8 := by rw [ha5, hov]; simp [hwrap]
    have hlt1 : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + c8 * p256Delta < 2 ^ 256 := by
      rcases (by omega : c8 = 0 ∨ c8 = 1) with rfl | rfl <;> omega
    rw [ha5c, Nat.mod_eq_of_lt hlt1, ← show (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] +
      c8 * p256Delta) + c8 * p256 = A + B by
        rcases (by omega : c8 = 0 ∨ c8 = 1) with rfl | rfl <;> omega, Nat.add_mul_mod_self_right]

theorem lazyFoldSub_mod_p256 {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32} {b8 A S : Nat}
    (hb8 : b8 ≤ 3)
    (hsub : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + S = A + b8 * 2 ^ 256) :
    let b8v := BitVec.ofNat 32 b8
    let a5 := b8v + (if w7 < b8v then 1#32 else 0#32)
    (xyzzWordsVal (lazyFoldSubWords w0 w1 w2 w3 w4 w5 w6 w7 a5) + S) % p256 = A % p256 := by
  dsimp only
  let b8v := BitVec.ofNat 32 b8
  let ov : BitVec 32 := if w7 < b8v then 1#32 else 0#32
  let a5 := b8v + ov
  have hb8v : b8v.toNat = b8 := by
    simp only [b8v, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hltIff : (w7 < b8v) ↔ w7.toNat < b8 := by simp only [BitVec.lt_def, hb8v]
  have hov : ov.toNat = if w7.toNat < b8 then 1 else 0 := by
    by_cases h : w7.toNat < b8
    · have h1 : w7 < b8v := hltIff.mpr h; simp [ov, h, h1]
    · have h1 : ¬ (w7 < b8v) := fun hc => h (hltIff.mp hc); simp [ov, h, h1]
  have hovLe : ov.toNat ≤ 1 := by rw [hov]; split <;> omega
  have ha5 : a5.toNat = b8 + ov.toNat := by
    simp only [a5, BitVec.toNat_add, hb8v]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨q, hq⟩ := lazyFoldSubWords_val w0 w1 w2 w3 w4 w5 w6 w7 a5 (by omega)
  have houtLt : xyzzWordsVal (lazyFoldSubWords w0 w1 w2 w3 w4 w5 w6 w7 a5) < 2 ^ 256 := by
    simpa [lazyFoldSubWords] using xyzzWordsVal_lt (lazyFoldSubWords w0 w1 w2 w3 w4 w5 w6 w7 a5)
  have hlo7Lt : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6] < 2 ^ 224 := by
    simpa using xyzzWordsVal_lt [w0, w1, w2, w3, w4, w5, w6]
  have hwDecomp := xyzzWordsVal_eq_lo7_hi w0 w1 w2 w3 w4 w5 w6 w7
  have hpD := p256_add_delta; have hpDHi := p256Delta_lt_pow224
  have hpDLo : 3 * 2 ^ 224 < 4 * p256Delta := by decide
  have hqEq : q = (ov.toNat : Int) := by
    by_cases hlt : w7.toNat < b8
    · have hov1 : ov.toNat = 1 := by rw [hov]; simp [hlt]
      have ha5v : a5.toNat = b8 + 1 := by omega
      have hge1 : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] < a5.toNat * p256Delta := by
        rw [ha5v]; rcases (by omega : b8 = 1 ∨ b8 = 2 ∨ b8 = 3) with rfl | rfl | rfl <;> omega
      have hlt2 : a5.toNat * p256Delta < 2 ^ 256 := by
        rw [ha5v]; rcases (by omega : b8 = 1 ∨ b8 = 2 ∨ b8 = 3) with rfl | rfl | rfl <;> omega
      have h1 : (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] : Int) <
          (a5.toNat : Int) * (p256Delta : Int) := by exact_mod_cast hge1
      have h2 : (a5.toNat : Int) * (p256Delta : Int) < (2 ^ 256 : Int) := by exact_mod_cast hlt2
      omega
    · have hov0 : ov.toNat = 0 := by rw [hov]; simp [hlt]
      have ha5v : a5.toNat = b8 := by omega
      have hle : a5.toNat * p256Delta ≤ xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] := by
        rw [ha5v]
        have h1 := Nat.mul_le_mul_left b8 (Nat.le_of_lt hpDHi)
        have h2 := Nat.mul_le_mul_right (2 ^ 224) (by omega : b8 ≤ w7.toNat)
        omega
      have hlt1 : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] < 2 ^ 256 := by
        simpa using xyzzWordsVal_lt [w0, w1, w2, w3, w4, w5, w6, w7]
      have hleI : (a5.toNat : Int) * (p256Delta : Int) ≤
          (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] : Int) := by exact_mod_cast hle
      omega
  have hnat : xyzzWordsVal (lazyFoldSubWords w0 w1 w2 w3 w4 w5 w6 w7 a5) + S =
      A + a5.toNat * p256 := by
    have hI : (xyzzWordsVal (lazyFoldSubWords w0 w1 w2 w3 w4 w5 w6 w7 a5) : Int) + (S : Int) =
        (A : Int) + (a5.toNat : Int) * (p256 : Int) := by
      have hsubI : (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] : Int) + (S : Int) =
          (A : Int) + (b8 : Int) * (2 ^ 256 : Int) := by exact_mod_cast hsub
      have hpDI : (p256 : Int) + (p256Delta : Int) = (2 ^ 256 : Int) := by exact_mod_cast hpD
      rw [hqEq] at hq
      have ha5I : (a5.toNat : Int) = (b8 : Int) + (ov.toNat : Int) := by omega
      grind
    exact_mod_cast hI
  rw [hnat, Nat.add_mul_mod_self_right]

/-! ## 2. `fe_add` (`0x03f8`, `137` steps) -/

noncomputable def feAddInitSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x8 .x0 0#32), (2, .addi .x9 .x0 8#32) ]

noncomputable def feAddBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x11 0#32), (2, .lw .x14 .x12 0#32)
  , (4, .add .x14 .x14 .x8), (4, .sltu .x15 .x14 .x8)
  , (4, .add .x13 .x13 .x14), (4, .sltu .x8 .x13 .x14)
  , (2, .fifoPush 0 .x13), (2, .add .x8 .x8 .x15)
  , (2, .addi .x11 .x11 4#32), (2, .addi .x12 .x12 4#32)
  , (2, .addi .x9 .x9 0xffffffff#32) ]

noncomputable def feAddTailSteps : List (Nat × XyzzFastOp) :=
  [ (4, .add .x14 .x13 .x8), (4, .sltu .x15 .x14 .x8), (2, .add .x15 .x15 .x8)
  , (2, .fifoPop .x8 0), (2, .fifoPop .x9 0), (2, .fifoPop .x3 0), (2, .fifoPop .x4 0)
  , (2, .fifoPop .x26 0), (2, .fifoPop .x27 0), (2, .fifoPop .x11 0), (2, .fifoPop .x12 0) ]

private theorem feAddInit_chk : checkXyzzBlock 0x03f8 feAddInitSteps = true := by decide +kernel
private theorem feAddBody_chk : checkXyzzBlock 0x03fc feAddBodySteps = true := by decide +kernel
private theorem feAdd_bne_chk :
    checkXyzzStep 0x041a 2 (.bne .x9 .x0 0xffffffe2#32) = true := by decide +kernel
private theorem feAddTail_chk : checkXyzzBlock 0x041c feAddTailSteps = true := by decide +kernel
private theorem feAdd_j_chk :
    checkXyzzStep 0x0436 2 (.jal .x0 0xfffffd3e#32) = true := by decide +kernel

/-- Exact PC trace of `fe_add` (`0x03f8`, `137` steps). -/
noncomputable def feAddPcs : List (BitVec 32) :=
  blockPcs 0x03f8 feAddInitSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x03fc feAddBodySteps ++ [0x041a#32]) ++
  blockPcs 0x041c feAddTailSteps ++ [0x0436#32] ++ lazyFoldAddPcs

/-- Exact per-iteration CT observation list of `fe_add`. -/
noncomputable def feAddIterObs (a b : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ { pc := 0x03fc#32
      memClass := classifyXyzzMemAccess (some (false, a + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , { pc := 0x03fe#32
      memClass := classifyXyzzMemAccess (some (false, b + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , ns 0x0400#32, ns 0x0404#32, ns 0x0408#32, ns 0x040c#32
  , ns 0x0410#32, ns 0x0412#32, ns 0x0414#32, ns 0x0416#32
  , ns 0x0418#32, ns 0x041a#32 ]

/-- Exact classified CT observation trace of `fe_add` (`0x03f8`). -/
noncomputable def feAddObs (dst a b : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x03f8#32, ns 0x03fa#32] ++
  (List.range 8).flatMap (feAddIterObs a b) ++
  [ ns 0x041c#32, ns 0x0420#32, ns 0x0424#32, ns 0x0426#32, ns 0x0428#32, ns 0x042a#32
  , ns 0x042c#32, ns 0x042e#32, ns 0x0430#32, ns 0x0432#32, ns 0x0434#32, ns 0x0436#32 ] ++
  lazyFoldAddObs dst

private noncomputable def feAddLoopAux : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
    List (BitVec 32) × BitVec 32
  | a :: as, b :: bs, cin =>
    let b1 := b + cin
    let c1 : BitVec 32 := if b1 < cin then 1#32 else 0#32
    let s := a + b1
    let c2 : BitVec 32 := if s < b1 then 1#32 else 0#32
    let res := feAddLoopAux as bs (c2 + c1)
    (s :: res.1, res.2)
  | _, _, cin => ([], cin)

private theorem feAddLoopAux_spec :
    ∀ (as bs : List (BitVec 32)) (cin : BitVec 32),
      as.length = bs.length → cin.toNat ≤ 1 →
      let r := feAddLoopAux as bs cin
      r.1.length = as.length ∧ r.2.toNat ≤ 1 ∧
      xyzzWordsVal r.1 + r.2.toNat * 2 ^ (32 * as.length) =
        xyzzWordsVal as + xyzzWordsVal bs + cin.toNat
  | [], [], cin, _, hcin => by simp [feAddLoopAux, xyzzWordsVal, hcin]
  | a :: as, b :: bs, cin, hlen, hcin => by
    simp only [feAddLoopAux, List.length_cons] at hlen ⊢
    let b1 := b + cin
    let c1 : BitVec 32 := if b1 < cin then 1#32 else 0#32
    let s := a + b1
    let c2 : BitVec 32 := if s < b1 then 1#32 else 0#32
    have h1 := bv32_add_carry cin b; rw [BitVec.add_comm cin b] at h1
    have h2 := bv32_add_carry b1 a; rw [BitVec.add_comm b1 a] at h2
    have hc1 : c1.toNat = if b1 < cin then 1 else 0 := by dsimp [c1]; split <;> rfl
    have hc2 : c2.toNat = if s < b1 then 1 else 0 := by dsimp [c2]; split <;> rfl
    have h1' : b1.toNat + c1.toNat * 2 ^ 32 = cin.toNat + b.toNat := by rw [hc1]; exact h1
    have h2' : s.toNat + c2.toNat * 2 ^ 32 = b1.toNat + a.toNat := by rw [hc2]; exact h2
    have hsum1 : s.toNat + (c2.toNat + c1.toNat) * 2 ^ 32 = a.toNat + b.toNat + cin.toNat := by
      rw [Nat.add_mul, ← Nat.add_assoc, h2', Nat.add_comm b1.toNat a.toNat, Nat.add_assoc, h1',
        Nat.add_comm cin.toNat b.toNat, Nat.add_assoc]
    have hcOutLe : c2.toNat + c1.toNat ≤ 1 := by
      have ha := a.isLt; have hb := b.isLt; omega
    have hcOutEq : (c2 + c1).toNat = c2.toNat + c1.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have ih := feAddLoopAux_spec as bs (c2 + c1) (Nat.succ.inj hlen) (by omega)
    dsimp only at ih ⊢
    refine ⟨congrArg Nat.succ ih.1, ih.2.1, ?_⟩
    simp only [xyzzWordsVal]
    rw [show 2 ^ (32 * (as.length + 1)) = 2 ^ 32 * 2 ^ (32 * as.length) by
      rw [show 32 * (as.length + 1) = 32 + 32 * as.length by omega, Nat.pow_add]]
    have ihEq := ih.2.2; rw [hcOutEq] at ihEq
    have h1z : (xyzzWordsVal (feAddLoopAux as bs (c2 + c1)).1 : Int) +
        ((feAddLoopAux as bs (c2 + c1)).2.toNat : Int) * (2 ^ (32 * as.length) : Int) =
        (xyzzWordsVal as : Int) + (xyzzWordsVal bs : Int) + ((c2.toNat : Int) +
          (c1.toNat : Int)) := by
      have h' : (xyzzWordsVal (feAddLoopAux as bs (c2 + c1)).1 : Int) +
          ((feAddLoopAux as bs (c2 + c1)).2.toNat : Int) * (2 ^ (32 * as.length) : Int) =
          (xyzzWordsVal as : Int) + (xyzzWordsVal bs : Int) + ((c2.toNat +
            c1.toNat : Nat) : Int) := by
        exact_mod_cast ihEq
      rwa [Int.natCast_add] at h'
    have h2z : (s.toNat : Int) + ((c2.toNat : Int) + (c1.toNat : Int)) * (2 ^ 32 : Int) =
        (a.toNat : Int) + (b.toNat : Int) + (cin.toNat : Int) := by exact_mod_cast hsum1
    exact_mod_cast (show (s.toNat : Int) + (2 ^ 32 : Int) * (xyzzWordsVal (feAddLoopAux as bs (c2 +
      c1)).1 : Int) +
      ((feAddLoopAux as bs (c2 + c1)).2.toNat : Int) * ((2 ^ 32 : Int) * (2 ^ (32 *
        as.length) : Int)) =
      (a.toNat : Int) + (2 ^ 32 : Int) * (xyzzWordsVal as : Int) +
      ((b.toNat : Int) + (2 ^ 32 : Int) * (xyzzWordsVal bs : Int)) + (cin.toNat : Int) by grind)

private theorem feAdd_loop_step {fs : XyzzFastState} {a b cin : BitVec 32}
    {acc : List (BitVec 32)} {i : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x03fc#32)
    (hx8 : fs.getR .x8 = cin) (hx9 : fs.getR .x9 = BitVec.ofNat 32 (8 - i))
    (hx11 : fs.getR .x11 = a + BitVec.ofNat 32 (4 * i))
    (hx12 : fs.getR .x12 = b + BitVec.ofNat 32 (4 * i))
    (hf0 : fs.f0.entries = acc) (haccLen : acc.length = i) (hi : i < 8)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 12) :
    let aw := fs.mem (BitVec.ofNat 10 (a.toNat / 4 + i))
    let bw := fs.mem (BitVec.ofNat 10 (b.toNat / 4 + i))
    let b1 := bw + cin
    let c1 : BitVec 32 := if b1 < cin then 1#32 else 0#32
    let s := aw + b1
    let c2 : BitVec 32 := if s < b1 then 1#32 else 0#32
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x03fc feAddBodySteps ++ [0x041a#32]) (feAddIterObs a b i) fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x041c#32 else 0x03fc#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x8 = c2 + c1 ∧
      fs'.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x11 = a + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x12 = b + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x13 = s ∧
      fs'.f0.entries = acc ++ [s] ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  let c11 := clks.take 11; let cb := clks[11]'(by omega)
  have hsp : clks = c11 ++ [cb] := by
    have h := (List.take_append_drop 11 clks).symm
    rwa [xyzz_drop_split1 clks 11 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have haEx := bv32_aligned_extract haAl (off := 4 * i) (by omega) (by omega)
  have hbEx := bv32_aligned_extract hbAl (off := 4 * i) (by omega) (by omega)
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx8 hx9 hx11 hx12
  dsimp only at hpc hf0
  subst pc0 r8 r9 r11 r12 f0e
  have hwr : ({ entries := acc, lastRead := f0l } : BioFifo).writable = true :=
    decide_eq_true (by simp only [bioFifoDepth]; omega)
  let fs0 : XyzzFastState :=
    ⟨0x03fc#32, ⟨r1, r2, r3, r4, r5, r6, r7, cin, BitVec.ofNat 32 (8 - i), r10,
      a + BitVec.ofNat 32 (4 * i), b + BitVec.ofNat 32 (4 * i), r13, r14, r15⟩,
      r26, r27, m0, ⟨acc, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x03fc feAddBodySteps c11 fs0 rfl
    (by simp [c11, feAddBodySteps, hclks]) rfl feAddBody_chk (by
      simp only [fs0, blockReady0, blockReady, feAddBodySteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero]
      exact ⟨⟨haEx.1, haEx.2.1⟩, ⟨hbEx.1, hbEx.2.1⟩, trivial, trivial, trivial, trivial,
        hwr, trivial, trivial, trivial, trivial, trivial⟩)
  have hpc11 : (execXyzzBlock0 feAddBodySteps fs0).pc = 0x041a#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feAddBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set]
    decide
  have hbne := xyzzRun_step1 0x041a 2 (.bne .x9 .x0 0xffffffe2#32) cb
    (execXyzzBlock0 feAddBodySteps fs0) hpc11 feAdd_bne_chk (fun _ _ _ h => by cases h) trivial
  have hstep := hblk.trans hbne
  rw [← hsp] at hstep
  have hsub : 8 - i = (8 - (i + 1)) + 1 := by omega
  have hbnePc : (if (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true
      then (0x041a#32 + 0xffffffe2#32) &&& ~~~1#32 else (0x041a#32 + 2#32) &&& ~~~1#32) =
      if i + 1 = 8 then 0x041c#32 else 0x03fc#32 := by
    rw [show (0x041a#32 + 0xffffffe2#32) &&& ~~~1#32 = 0x03fc#32 by decide,
      show (0x041a#32 + 2#32) &&& ~~~1#32 = 0x041c#32 by decide]
    by_cases hlast : i + 1 = 8
    · simp [hlast]
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [hlast]
  have hobs : blockObs0 0x03fc feAddBodySteps fs0 ++
      [fastOpObs 0x041a#32 (.bne .x9 .x0 0xffffffe2#32) (execXyzzBlock0 feAddBodySteps fs0)] =
      feAddIterObs a b i := by
    simp only [fs0, feAddIterObs, blockObs0, blockObs, feAddBodySteps, List.length_cons,
      List.length_nil, List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      BitVec.add_zero, List.cons_append, List.nil_append]
  rw [hobs] at hstep
  have hpres :
      let fs1 := execXyzzOp cb (.bne .x9 .x0 0xffffffe2#32) 2 (execXyzzBlock0 feAddBodySteps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧
      fs1.getR .x8 =
        (if m0 (BitVec.ofNat 10 (a.toNat / 4 + i)) + (m0 (BitVec.ofNat 10 (b.toNat / 4 + i)) +
          cin) <
            m0 (BitVec.ofNat 10 (b.toNat / 4 + i)) + cin then 1#32 else 0#32) +
        (if m0 (BitVec.ofNat 10 (b.toNat / 4 + i)) + cin < cin then 1#32 else 0#32) ∧
      fs1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs1.getR .x11 = a + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x12 = b + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x13 = m0 (BitVec.ofNat 10 (a.toNat / 4 + i)) +
        (m0 (BitVec.ofNat 10 (b.toNat / 4 + i)) + cin) ∧
      fs1.f0.entries = acc ++ [m0 (BitVec.ofNat 10 (a.toNat / 4 + i)) +
        (m0 (BitVec.ofNat 10 (b.toNat / 4 + i)) + cin)] ∧
      F123Eq fs1 fs0 ∧ fs1.mem = m0 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feAddBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.push, hwr, ↓reduceIte,
      BitVec.add_zero, haEx.2.2, hbEx.2.2, h4i, hsub, bv32_sub1_ofNat, bv32_add4_ofNat, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial⟩, trivial⟩
  refine ⟨_, hstep, ?_, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
    hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.1,
    hpres.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2⟩
  dsimp only [execXyzzOp]; rw [hpc11]
  simp only [fs0, execXyzzBlock0, execXyzzBlock, feAddBodySteps, List.length_cons,
    List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
    getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, hsub, bv32_sub1_ofNat, hbnePc]

private theorem feAdd_tail_step {fs : XyzzFastState}
    {w0 w1 w2 w3 w4 w5 w6 w7 c8 : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x041c#32) (hx8 : fs.getR .x8 = c8) (hx13 : fs.getR .x13 = w7)
    (hf0 : fs.f0.entries = [w0, w1, w2, w3, w4, w5, w6, w7]) (hclks : clks.length = 12) :
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x041c feAddTailSteps ++ [0x0436#32])
        ([0x041c#32, 0x0420#32, 0x0424#32, 0x0426#32, 0x0428#32, 0x042a#32,
          0x042c#32, 0x042e#32, 0x0430#32, 0x0432#32, 0x0434#32, 0x0436#32].map fun p =>
          { pc := p, memClass := .none, status := some .stepped })
        fs clks fs' ∧
      fs'.pc = 0x0174#32 ∧ fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x8 = w0 ∧ fs'.getR .x9 = w1 ∧ fs'.getR .x3 = w2 ∧ fs'.getR .x4 = w3 ∧
      fs'.getR .x26 = w4 ∧ fs'.getR .x27 = w5 ∧ fs'.getR .x11 = w6 ∧ fs'.getR .x12 = w7 ∧
      fs'.getR .x15 = (if w7 + c8 < c8 then 1#32 else 0#32) + c8 ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  let c11 := clks.take 11; let cJ := clks[11]'(by omega)
  have hsp : clks = c11 ++ [cJ] := by
    have h := (List.take_append_drop 11 clks).symm
    rwa [xyzz_drop_split1 clks 11 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx8 hx13
  dsimp only at hpc hf0; subst pc0 r8 r13 f0e
  let fs0 : XyzzFastState :=
    ⟨0x041c#32, ⟨r1, r2, r3, r4, r5, r6, r7, c8, r9, r10, r11, r12, w7, r14, r15⟩,
      r26, r27, m0, ⟨[w0, w1, w2, w3, w4, w5, w6, w7], f0l⟩, f1, f2, f3⟩
  have hTail := xyzzRun_block_anyClks 0x041c feAddTailSteps c11 fs0 rfl
    (by simp [c11, feAddTailSteps, hclks]) rfl feAddTail_chk (by
      simp only [fs0, blockReady0, blockReady, feAddTailSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.readable,
        BioFifo.pop, List.isEmpty, Bool.not_false]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  have hTpc : (execXyzzBlock0 feAddTailSteps fs0).pc = 0x0436#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feAddTailSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop]
    decide
  have hJ := xyzzRun_step1 0x0436 2 (.jal .x0 0xfffffd3e#32) cJ
    (execXyzzBlock0 feAddTailSteps fs0) hTpc feAdd_j_chk (fun _ _ _ h => by cases h) trivial
  have hstep := hTail.trans hJ
  rw [← hsp] at hstep
  have hobs : blockObs0 0x041c feAddTailSteps fs0 ++
      [fastOpObs 0x0436#32 (.jal .x0 0xfffffd3e#32) (execXyzzBlock0 feAddTailSteps fs0)] =
      ([0x041c#32, 0x0420#32, 0x0424#32, 0x0426#32, 0x0428#32, 0x042a#32,
        0x042c#32, 0x042e#32, 0x0430#32, 0x0432#32, 0x0434#32, 0x0436#32].map fun p =>
        { pc := p, memClass := .none, status := some .stepped }) := by
    simp only [fs0, blockObs0, blockObs, feAddTailSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
  rw [hobs] at hstep
  have hall :
      let fs1 := execXyzzOp cJ (.jal .x0 0xfffffd3e#32) 2 (execXyzzBlock0 feAddTailSteps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧
      fs1.getR .x8 = w0 ∧ fs1.getR .x9 = w1 ∧ fs1.getR .x3 = w2 ∧ fs1.getR .x4 = w3 ∧
      fs1.getR .x26 = w4 ∧ fs1.getR .x27 = w5 ∧ fs1.getR .x11 = w6 ∧ fs1.getR .x12 = w7 ∧
      fs1.f0.entries = [] ∧ F123Eq fs1 fs0 ∧ fs1.mem = m0 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feAddTailSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  refine ⟨_, hstep, ?_, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1,
    hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.1, ?_,
    hall.2.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · dsimp only [execXyzzOp]; rw [hTpc]; decide
  · simp only [fs0, execXyzzBlock0, execXyzzBlock, feAddTailSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop]
    split <;> simp [*]

private theorem feAddLoopAux_append (as bs : List (BitVec 32)) (a b cin : BitVec 32)
    (hlen : as.length = bs.length) :
    let r := feAddLoopAux as bs cin
    let b1 := b + r.2
    let c1 : BitVec 32 := if b1 < r.2 then 1#32 else 0#32
    let s := a + b1
    let c2 : BitVec 32 := if s < b1 then 1#32 else 0#32
    feAddLoopAux (as ++ [a]) (bs ++ [b]) cin = (r.1 ++ [s], c2 + c1) := by
  induction as generalizing bs cin with
  | nil => cases bs with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, feAddLoopAux]
      let b1 := y + cin
      let c1 : BitVec 32 := if b1 < cin then 1#32 else 0#32
      let s := x + b1
      let c2 : BitVec 32 := if s < b1 then 1#32 else 0#32
      have h := ih ys (c2 + c1) (Nat.succ.inj hlen)
      dsimp only at h ⊢
      rw [h]
      rfl

/-- **Exact `fe_add` (`0x03f8`, `137` steps) Contract:** alias-safe lazy P-256 addition. -/
theorem xyzz_fe_add_spec {fs : XyzzFastState} {dst a b ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x03f8#32)
    (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = a) (hb : fs.getR .x12 = b)
    (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hret : ValidRetPc ra) (hclks : clks.length = 137) :
    let aWs := fsReadWords fs (a.toNat / 4) 8
    let bWs := fsReadWords fs (b.toNat / 4) 8
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feAddPcs (feAddObs dst a b) fs clks fs' ∧
      outWs.length = 8 ∧
      xyzzWordsVal outWs % p256 = (xyzzWordsVal aWs + xyzzWordsVal bWs) % p256 ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs := by
  intro aWs bWs
  let cInit := clks.take 2; let cLp := (clks.drop 2).take 96
  let cTail := (clks.drop 98).take 12; let cFold := clks.drop 110
  have hSplit : clks = cInit ++ cLp ++ cTail ++ cFold := by
    calc clks
        = cInit ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
      _ = cInit ++ cLp ++ clks.drop 98 := by
          rw [xyzz_drop_cut clks 2 96]; simp only [List.append_assoc]; rfl
      _ = _ := by rw [xyzz_drop_cut clks 98 12]; simp only [List.append_assoc]; rfl
  have hInit := xyzzRun_block_anyClks 0x03f8 feAddInitSteps cInit fs hpc
    (by simp [cInit, feAddInitSteps, hclks]) rfl feAddInit_chk
    (by simp [blockReady0, blockReady, feAddInitSteps, fastOpReady])
  let fs1 := execXyzzBlock0 feAddInitSteps fs
  have hfs1 : fs1.pc = 0x03fc#32 ∧ fs1.getR .x8 = 0#32 ∧ fs1.getR .x9 = 8#32 ∧
      fs1.getR .x11 = a + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x12 = b + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x1 = ra ∧ fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x10 = dst ∧
      fs1.f0.entries = [] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst ha hb hra
    dsimp only at hpc hf0; subst pc0
    simp only [fs1, execXyzzBlock0, execXyzzBlock, feAddInitSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, ha, hb, hra, hf0, F123Eq, BitVec.zero_add]
    exact ⟨by decide, trivial, trivial, (BitVec.add_zero a).symm, (BitVec.add_zero b).symm,
      trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  have hLpLen : cLp.length = 8 * 12 := by simp [cLp, hclks]
  have hLpInd : ∀ k ≤ 8,
      let r := feAddLoopAux (aWs.take k) (bWs.take k) 0#32
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x03fc feAddBodySteps ++ [0x041a#32])
          ((List.range k).flatMap (feAddIterObs a b))
          fs1 ((List.range k).flatMap fun i => (cLp.drop (i * 12)).take 12) fsK ∧
        fsK.pc = (if k = 8 then 0x041c#32 else 0x03fc#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = fs.getR .x2 ∧ fsK.getR .x10 = dst ∧
        fsK.getR .x8 = r.2 ∧ fsK.getR .x9 = BitVec.ofNat 32 (8 - k) ∧
        fsK.getR .x11 = a + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x12 = b + BitVec.ofNat 32 (4 * k) ∧
        (0 < k → fsK.getR .x13 = r.1.getD (k - 1) 0#32) ∧
        fsK.f0.entries = r.1 ∧ F123Eq fsK fs ∧ fsK.mem = fs.mem := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fs1, XyzzRun.refl fs1, hfs1.1, hfs1.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.1, hfs1.2.1, hfs1.2.2.1, hfs1.2.2.2.1, hfs1.2.2.2.2.1,
        fun h => absurd h (Nat.not_lt_zero 0), hfs1.2.2.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.2⟩
    | succ m ih =>
      obtain ⟨fsM, hrunM, hMpc, hMr1, hMr2, hMr10, hMr8, hMr9, hMr11, hMr12, _, hMf0, hMf123,
        hMm⟩ :=
        ih (by omega)
      have haLen : (aWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hbLen : (bWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hrLen : (feAddLoopAux (aWs.take m) (bWs.take m) 0#32).1.length = m := by
        have := (feAddLoopAux_spec (aWs.take m) (bWs.take m) 0#32 (by omega) (by decide)).1; omega
      obtain ⟨fsN, hstepN, hNpc, hNr1, hNr2, hNr10, hNr8, hNr9, hNr11, hNr12, hNr13, hNf0,
        hNf123, hNm⟩ :=
        feAdd_loop_step (i := m) (clks := (cLp.drop (m * 12)).take 12)
          (by simpa [show m ≠ 8 by omega] using hMpc) hMr8 hMr9 hMr11 hMr12 hMf0 hrLen (by omega)
          haAl haHi hbAl hbHi (chunk_length hLpLen (by omega))
      have haAt : fsM.mem (BitVec.ofNat 10 (a.toNat / 4 + m)) =
        aWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (a.toNat / 4) 8 m (by omega)).symm
      have hbAt : fsM.mem (BitVec.ofNat 10 (b.toNat / 4 + m)) =
        bWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (b.toNat / 4) 8 m (by omega)).symm
      have happ := feAddLoopAux_append (aWs.take m) (bWs.take m)
        (aWs[m]'(by rw [fsReadWords_length]; omega)) (bWs[m]'(by rw [fsReadWords_length]; omega))
        0#32 (by omega)
      dsimp only at happ
      rw [List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega),
        List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega), happ]
      rw [haAt, hbAt] at hNr8 hNr13 hNf0
      refine ⟨fsN, ?_, hNpc, hNr1.trans hMr1, hNr2.trans hMr2, hNr10.trans hMr10, hNr8, hNr9,
        hNr11, hNr12, fun _ => by rw [hNr13]; simp [List.getD_eq_getElem?_getD, hrLen], hNf0,
        ⟨hNf123.1.trans hMf123.1, hNf123.2.1.trans hMf123.2.1, hNf123.2.2.trans hMf123.2.2⟩,
        hNm.trans hMm⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton]
      exact hrunM.trans hstepN
  obtain ⟨fs8, hLpRun, h8pc, h8r1, h8r2, h8r10, h8r8, _, _, _, h8r13, h8f0, h8f123, h8m⟩ :=
    hLpInd 8 (Nat.le_refl 8)
  rw [flatMap_chunks_eq 8 12 cLp hLpLen] at hLpRun
  rw [List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs (a.toNat / 4) 8)),
    List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs
      (b.toNat / 4) 8))] at h8r8 h8r13 h8f0
  have hAux := feAddLoopAux_spec aWs bWs 0#32 (by simp [aWs, bWs, fsReadWords_length]) (by decide)
  dsimp only at hAux
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hwsEq⟩ := list_eq_8 (by rw [hAux.1, fsReadWords_length])
  have hw7Eq : fs8.getR .x13 = w7 := by
    have h := h8r13 (by decide); rw [hwsEq] at h; simpa [List.getD_eq_getElem?_getD] using h
  rw [hwsEq] at h8f0
  obtain ⟨fsJ, hTailRun, hJpc, hJr1, hJr2, hJr10, hJx8, hJx9, hJx3, hJx4, hJx26, hJx27,
    hJx11, hJx12, hJx15, hJf0, hJf123, hJm⟩ :=
    feAdd_tail_step (clks := cTail) (by simpa using h8pc) h8r8 hw7Eq h8f0 (by simp [cTail, hclks])
  obtain ⟨fs', hFoldRun, hpc', hr1', hr2', hr10', hf', hm'⟩ :=
    xyzz_lazy_fold_add_reg_spec (fs := fsJ) (clks := cFold) hJpc (hJr10.trans h8r10)
      (hJr1.trans h8r1) hdAl hdLo hdHi hret (by simp [cFold, hclks])
  have hfull := ((hInit.trans hLpRun).trans hTailRun).trans hFoldRun
  rw [← hSplit] at hfull
  rw [hJx8, hJx9, hJx3, hJx4, hJx26, hJx27, hJx11, hJx12, hJx15, hJm, h8m] at hm'
  have hc8Eq : BitVec.ofNat 32 (feAddLoopAux aWs bWs 0#32).2.toNat =
      (feAddLoopAux aWs bWs 0#32).2 := by apply BitVec.eq_of_toNat_eq; simp
  have hmod := lazyFoldAdd_mod_p256 (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4)
    (w5 := w5) (w6 := w6) (w7 := w7) (c8 := (feAddLoopAux aWs bWs 0#32).2.toNat)
    (A := xyzzWordsVal aWs) (B := xyzzWordsVal bWs) hAux.2.1 (by
      have h := hAux.2.2; rw [hwsEq, show aWs.length = 8 from fsReadWords_length ..] at h
      simpa using h)
  dsimp only at hmod; rw [hc8Eq] at hmod
  refine ⟨fs', _, ?_, rfl, hmod, hpc', hr1', hr2'.trans (hJr2.trans h8r2), hr10',
    (congrArg BioFifo.entries hf'.1).trans hJf0,
    ⟨hf'.2.1.trans (hJf123.1.trans h8f123.1),
     hf'.2.2.1.trans (hJf123.2.1.trans h8f123.2.1),
     hf'.2.2.2.trans (hJf123.2.2.trans h8f123.2.2)⟩, hm'⟩
  simpa [feAddPcs, feAddObs, blockPcs, blockObs0, blockObs, feAddInitSteps, fastOpObs] using hfull

/-! ## 3. `fe_sub` (`0x0438`, `160` steps) -/

noncomputable def feSubInitSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x8 .x0 0#32), (2, .addi .x9 .x0 8#32) ]

noncomputable def feSubBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x11 0#32), (2, .lw .x14 .x12 0#32)
  , (4, .sltu .x15 .x13 .x8), (2, .sub .x13 .x13 .x8)
  , (4, .sltu .x8 .x13 .x14), (2, .sub .x13 .x13 .x14)
  , (2, .fifoPush 0 .x13), (2, .add .x8 .x8 .x15)
  , (2, .addi .x11 .x11 4#32), (2, .addi .x12 .x12 4#32)
  , (2, .addi .x9 .x9 0xffffffff#32) ]

noncomputable def feSubAdjSteps : List (Nat × XyzzFastOp) :=
  [ (4, .sltu .x15 .x13 .x8), (2, .add .x15 .x15 .x8) ]

private theorem feSubInit_chk : checkXyzzBlock 0x0438 feSubInitSteps = true := by decide +kernel
private theorem feSubBody_chk : checkXyzzBlock 0x043c feSubBodySteps = true := by decide +kernel
private theorem feSub_bne_chk :
    checkXyzzStep 0x0456 2 (.bne .x9 .x0 0xffffffe6#32) = true := by decide +kernel
private theorem feSubAdj_chk : checkXyzzBlock 0x0458 feSubAdjSteps = true := by decide +kernel

/-- Exact PC trace of `fe_sub` (`0x0438`, `160` steps). -/
noncomputable def feSubPcs : List (BitVec 32) :=
  blockPcs 0x0438 feSubInitSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x043c feSubBodySteps ++ [0x0456#32]) ++
  blockPcs 0x0458 feSubAdjSteps ++ lazyFoldSubPcs

/-- Exact per-iteration CT observation list of `fe_sub`. -/
noncomputable def feSubIterObs (a b : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ { pc := 0x043c#32
      memClass := classifyXyzzMemAccess (some (false, a + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , { pc := 0x043e#32
      memClass := classifyXyzzMemAccess (some (false, b + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , ns 0x0440#32, ns 0x0444#32, ns 0x0446#32, ns 0x044a#32
  , ns 0x044c#32, ns 0x044e#32, ns 0x0450#32, ns 0x0452#32
  , ns 0x0454#32, ns 0x0456#32 ]

/-- Exact classified CT observation trace of `fe_sub` (`0x0438`). -/
noncomputable def feSubObs (dst a b : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x0438#32, ns 0x043a#32] ++ (List.range 8).flatMap (feSubIterObs a b) ++
  [ns 0x0458#32, ns 0x045c#32] ++ lazyFoldSubObs dst

noncomputable def feSubLoopAux : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
    List (BitVec 32) × BitVec 32
  | a :: as, b :: bs, bin =>
    let br1 : BitVec 32 := if a < bin then 1#32 else 0#32
    let d1 := a - bin
    let br2 : BitVec 32 := if d1 < b then 1#32 else 0#32
    let d := d1 - b
    let res := feSubLoopAux as bs (br2 + br1)
    (d :: res.1, res.2)
  | _, _, bin => ([], bin)

theorem feSubLoopAux_spec :
    ∀ (as bs : List (BitVec 32)) (bin : BitVec 32),
      as.length = bs.length → bin.toNat ≤ 1 →
      let r := feSubLoopAux as bs bin
      r.1.length = as.length ∧ r.2.toNat ≤ 1 ∧
      xyzzWordsVal r.1 + xyzzWordsVal bs + bin.toNat =
        xyzzWordsVal as + r.2.toNat * 2 ^ (32 * as.length)
  | [], [], bin, _, hbin => by simp [feSubLoopAux, xyzzWordsVal, hbin]
  | a :: as, b :: bs, bin, hlen, hbin => by
    simp only [feSubLoopAux, List.length_cons] at hlen ⊢
    have h1 := bv32_sub_borrow a bin
    have h2 := bv32_sub_borrow (a - bin) b
    let br1 : BitVec 32 := if a < bin then 1#32 else 0#32
    let d1 := a - bin
    let br2 : BitVec 32 := if d1 < b then 1#32 else 0#32
    let d := d1 - b
    have hbr1 : br1.toNat = if a < bin then 1 else 0 := by dsimp [br1]; split <;> rfl
    have hbr2 : br2.toNat = if d1 < b then 1 else 0 := by dsimp [br2]; split <;> rfl
    have hsum1 : d.toNat + b.toNat + bin.toNat = a.toNat + (br2.toNat + br1.toNat) * 2 ^ 32 := by
      dsimp only [d, d1] at hbr1 hbr2 ⊢; omega
    have hbrOutLe : br2.toNat + br1.toNat ≤ 1 := by
      have ha := a.isLt; have hb := b.isLt; omega
    have hbrOutEq : (br2 + br1).toNat = br2.toNat + br1.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have ih := feSubLoopAux_spec as bs (br2 + br1) (Nat.succ.inj hlen) (by omega)
    dsimp only at ih ⊢
    refine ⟨congrArg Nat.succ ih.1, ih.2.1, ?_⟩
    simp only [xyzzWordsVal]
    rw [show 2 ^ (32 * (as.length + 1)) = 2 ^ 32 * 2 ^ (32 * as.length) by
      rw [show 32 * (as.length + 1) = 32 + 32 * as.length by omega, Nat.pow_add]]
    have ihEq := ih.2.2; rw [hbrOutEq] at ihEq
    have h1z : (xyzzWordsVal (feSubLoopAux as bs (br2 + br1)).1 : Int) + (xyzzWordsVal bs : Int) +
        ((br2.toNat : Int) + (br1.toNat : Int)) =
        (xyzzWordsVal as : Int) + ((feSubLoopAux as bs (br2 + br1)).2.toNat : Int) *
          (2 ^ (32 * as.length) : Int) := by
      have h' : (xyzzWordsVal (feSubLoopAux as bs (br2 + br1)).1 : Int) + (xyzzWordsVal bs : Int) +
          ((br2.toNat + br1.toNat : Nat) : Int) =
          (xyzzWordsVal as : Int) + ((feSubLoopAux as bs (br2 + br1)).2.toNat : Int) *
            (2 ^ (32 * as.length) : Int) := by exact_mod_cast ihEq
      rwa [Int.natCast_add] at h'
    have h2z : (d.toNat : Int) + (b.toNat : Int) + (bin.toNat : Int) =
        (a.toNat : Int) + ((br2.toNat : Int) + (br1.toNat : Int)) * (2 ^ 32 : Int) := by
      exact_mod_cast hsum1
    exact_mod_cast (show (d.toNat : Int) + (2 ^ 32 : Int) *
      (xyzzWordsVal (feSubLoopAux as bs (br2 + br1)).1 : Int) +
      ((b.toNat : Int) + (2 ^ 32 : Int) * (xyzzWordsVal bs : Int)) + (bin.toNat : Int) =
      (a.toNat : Int) + (2 ^ 32 : Int) * (xyzzWordsVal as : Int) +
      ((feSubLoopAux as bs (br2 + br1)).2.toNat : Int) *
        ((2 ^ 32 : Int) * (2 ^ (32 * as.length) : Int)) by grind)

theorem feSubLoopAux_append (as bs : List (BitVec 32)) (a b bin : BitVec 32)
    (hlen : as.length = bs.length) :
    let r := feSubLoopAux as bs bin
    let br1 : BitVec 32 := if a < r.2 then 1#32 else 0#32
    let d1 := a - r.2
    let br2 : BitVec 32 := if d1 < b then 1#32 else 0#32
    let d := d1 - b
    feSubLoopAux (as ++ [a]) (bs ++ [b]) bin = (r.1 ++ [d], br2 + br1) := by
  induction as generalizing bs bin with
  | nil => cases bs with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, feSubLoopAux]
      let br1 : BitVec 32 := if x < bin then 1#32 else 0#32
      let d1 := x - bin
      let br2 : BitVec 32 := if d1 < y then 1#32 else 0#32
      have h := ih ys (br2 + br1) (Nat.succ.inj hlen)
      dsimp only at h ⊢
      rw [h]
      rfl

private theorem feSub_loop_step {fs : XyzzFastState} {a b bin : BitVec 32}
    {acc : List (BitVec 32)} {i : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x043c#32)
    (hx8 : fs.getR .x8 = bin) (hx9 : fs.getR .x9 = BitVec.ofNat 32 (8 - i))
    (hx11 : fs.getR .x11 = a + BitVec.ofNat 32 (4 * i))
    (hx12 : fs.getR .x12 = b + BitVec.ofNat 32 (4 * i))
    (hf0 : fs.f0.entries = acc) (haccLen : acc.length = i) (hi : i < 8)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 12) :
    let aw := fs.mem (BitVec.ofNat 10 (a.toNat / 4 + i))
    let bw := fs.mem (BitVec.ofNat 10 (b.toNat / 4 + i))
    let br1 : BitVec 32 := if aw < bin then 1#32 else 0#32
    let d1 := aw - bin
    let br2 : BitVec 32 := if d1 < bw then 1#32 else 0#32
    let d := d1 - bw
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x043c feSubBodySteps ++ [0x0456#32]) (feSubIterObs a b i) fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x0458#32 else 0x043c#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x8 = br2 + br1 ∧
      fs'.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x11 = a + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x12 = b + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x13 = d ∧
      fs'.f0.entries = acc ++ [d] ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  let c11 := clks.take 11; let cb := clks[11]'(by omega)
  have hsp : clks = c11 ++ [cb] := by
    have h := (List.take_append_drop 11 clks).symm
    rw [xyzz_drop_split1 clks 11 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
    exact h
  have haEx := bv32_aligned_extract haAl (off := 4 * i) (by omega) (by omega)
  have hbEx := bv32_aligned_extract hbAl (off := 4 * i) (by omega) (by omega)
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx8 hx9 hx11 hx12
  dsimp only at hpc hf0; subst pc0 r8 r9 r11 r12 f0e
  have hwr : ({ entries := acc, lastRead := f0l } : BioFifo).writable = true :=
    decide_eq_true (by simp only [bioFifoDepth]; omega)
  let fs0 : XyzzFastState :=
    ⟨0x043c#32, ⟨r1, r2, r3, r4, r5, r6, r7, bin, BitVec.ofNat 32 (8 - i), r10,
      a + BitVec.ofNat 32 (4 * i), b + BitVec.ofNat 32 (4 * i), r13, r14, r15⟩,
      r26, r27, m0, ⟨acc, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x043c feSubBodySteps c11 fs0 rfl
    (by simp [c11, feSubBodySteps, hclks]) rfl feSubBody_chk (by
      simp only [fs0, blockReady0, blockReady, feSubBodySteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero]
      exact ⟨⟨haEx.1, haEx.2.1⟩, ⟨hbEx.1, hbEx.2.1⟩, trivial, trivial, trivial, trivial,
        hwr, trivial, trivial, trivial, trivial, trivial⟩)
  have hpc11 : (execXyzzBlock0 feSubBodySteps fs0).pc = 0x0456#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feSubBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set]
    decide
  have hbne := xyzzRun_step1 0x0456 2 (.bne .x9 .x0 0xffffffe6#32) cb
    (execXyzzBlock0 feSubBodySteps fs0) hpc11 feSub_bne_chk (fun _ _ _ h => by cases h) trivial
  have hstep := hblk.trans hbne
  rw [← hsp] at hstep
  have hsub : 8 - i = (8 - (i + 1)) + 1 := by omega
  have hbnePc : (if (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true
      then (0x0456#32 + 0xffffffe6#32) &&& ~~~1#32 else (0x0456#32 + 2#32) &&& ~~~1#32) =
      if i + 1 = 8 then 0x0458#32 else 0x043c#32 := by
    rw [show (0x0456#32 + 0xffffffe6#32) &&& ~~~1#32 = 0x043c#32 by decide,
      show (0x0456#32 + 2#32) &&& ~~~1#32 = 0x0458#32 by decide]
    by_cases hlast : i + 1 = 8
    · simp [hlast]
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [hlast]
  have hobs : blockObs0 0x043c feSubBodySteps fs0 ++
      [fastOpObs 0x0456#32 (.bne .x9 .x0 0xffffffe6#32) (execXyzzBlock0 feSubBodySteps fs0)] =
      feSubIterObs a b i := by
    simp only [fs0, feSubIterObs, blockObs0, blockObs, feSubBodySteps, List.length_cons,
      List.length_nil, List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      BitVec.add_zero, List.cons_append, List.nil_append]
  rw [hobs] at hstep
  have hpres :
      let fs1 := execXyzzOp cb (.bne .x9 .x0 0xffffffe6#32) 2 (execXyzzBlock0 feSubBodySteps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧
      fs1.getR .x8 =
        (if m0 (BitVec.ofNat 10 (a.toNat / 4 + i)) - bin < m0 (BitVec.ofNat 10 (b.toNat / 4 + i))
          then 1#32 else 0#32) +
        (if m0 (BitVec.ofNat 10 (a.toNat / 4 + i)) < bin then 1#32 else 0#32) ∧
      fs1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs1.getR .x11 = a + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x12 = b + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x13 =
        m0 (BitVec.ofNat 10 (a.toNat / 4 + i)) - bin - m0 (BitVec.ofNat 10 (b.toNat / 4 + i)) ∧
      fs1.f0.entries = acc ++ [m0 (BitVec.ofNat 10 (a.toNat / 4 + i)) - bin -
        m0 (BitVec.ofNat 10 (b.toNat / 4 + i))] ∧
      F123Eq fs1 fs0 ∧ fs1.mem = m0 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feSubBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.push, hwr, ↓reduceIte,
      BitVec.add_zero, haEx.2.2, hbEx.2.2, h4i, hsub, bv32_sub1_ofNat, bv32_add4_ofNat, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial⟩, trivial⟩
  refine ⟨_, hstep, ?_, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
    hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.1,
    hpres.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2⟩
  dsimp only [execXyzzOp]; rw [hpc11]
  simp only [fs0, execXyzzBlock0, execXyzzBlock, feSubBodySteps, List.length_cons,
    List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
    getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, hsub, bv32_sub1_ofNat, hbnePc]

/-- **Exact `fe_sub` (`0x0438`, `160` steps) Contract:** alias-safe lazy P-256 subtraction. -/
theorem xyzz_fe_sub_spec {fs : XyzzFastState} {dst a b ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0438#32)
    (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = a) (hb : fs.getR .x12 = b)
    (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hret : ValidRetPc ra) (hclks : clks.length = 160) :
    let aWs := fsReadWords fs (a.toNat / 4) 8
    let bWs := fsReadWords fs (b.toNat / 4) 8
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feSubPcs (feSubObs dst a b) fs clks fs' ∧
      outWs.length = 8 ∧
      (xyzzWordsVal outWs + xyzzWordsVal bWs) % p256 = xyzzWordsVal aWs % p256 ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs := by
  intro aWs bWs
  let cInit := clks.take 2; let cLp := (clks.drop 2).take 96
  let cAdj := (clks.drop 98).take 2; let cFold := clks.drop 100
  have hSplit : clks = cInit ++ cLp ++ cAdj ++ cFold := by
    calc clks
        = cInit ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
      _ = cInit ++ cLp ++ clks.drop 98 := by
          rw [xyzz_drop_cut clks 2 96]; simp only [List.append_assoc]; rfl
      _ = _ := by rw [xyzz_drop_cut clks 98 2]; simp only [List.append_assoc]; rfl
  have hInit := xyzzRun_block_anyClks 0x0438 feSubInitSteps cInit fs hpc
    (by simp [cInit, feSubInitSteps, hclks]) rfl feSubInit_chk
    (by simp [blockReady0, blockReady, feSubInitSteps, fastOpReady])
  let fs1 := execXyzzBlock0 feSubInitSteps fs
  have hfs1 : fs1.pc = 0x043c#32 ∧ fs1.getR .x8 = 0#32 ∧ fs1.getR .x9 = 8#32 ∧
      fs1.getR .x11 = a + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x12 = b + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x1 = ra ∧ fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x10 = dst ∧
      fs1.f0.entries = [] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst ha hb hra
    dsimp only at hpc hf0; subst pc0
    simp only [fs1, execXyzzBlock0, execXyzzBlock, feSubInitSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, ha, hb, hra, hf0, F123Eq, BitVec.zero_add]
    exact ⟨by decide, trivial, trivial, (BitVec.add_zero a).symm, (BitVec.add_zero b).symm,
      trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  have hLpLen : cLp.length = 8 * 12 := by simp [cLp, hclks]
  have hLpInd : ∀ k ≤ 8,
      let r := feSubLoopAux (aWs.take k) (bWs.take k) 0#32
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x043c feSubBodySteps ++ [0x0456#32])
          ((List.range k).flatMap (feSubIterObs a b))
          fs1 ((List.range k).flatMap fun i => (cLp.drop (i * 12)).take 12) fsK ∧
        fsK.pc = (if k = 8 then 0x0458#32 else 0x043c#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = fs.getR .x2 ∧ fsK.getR .x10 = dst ∧
        fsK.getR .x8 = r.2 ∧ fsK.getR .x9 = BitVec.ofNat 32 (8 - k) ∧
        fsK.getR .x11 = a + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x12 = b + BitVec.ofNat 32 (4 * k) ∧
        (0 < k → fsK.getR .x13 = r.1.getD (k - 1) 0#32) ∧
        fsK.f0.entries = r.1 ∧ F123Eq fsK fs ∧ fsK.mem = fs.mem := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fs1, XyzzRun.refl fs1, hfs1.1, hfs1.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.1, hfs1.2.1, hfs1.2.2.1, hfs1.2.2.2.1, hfs1.2.2.2.2.1,
        fun h => absurd h (Nat.not_lt_zero 0), hfs1.2.2.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.2⟩
    | succ m ih =>
      obtain ⟨fsM, hrunM, hMpc, hMr1, hMr2, hMr10, hMr8, hMr9, hMr11, hMr12, _, hMf0, hMf123,
        hMm⟩ :=
        ih (by omega)
      have haLen : (aWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hbLen : (bWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hrLen : (feSubLoopAux (aWs.take m) (bWs.take m) 0#32).1.length = m := by
        have := (feSubLoopAux_spec (aWs.take m) (bWs.take m) 0#32 (by omega) (by decide)).1; omega
      obtain ⟨fsN, hstepN, hNpc, hNr1, hNr2, hNr10, hNr8, hNr9, hNr11, hNr12, hNr13, hNf0,
        hNf123, hNm⟩ :=
        feSub_loop_step (i := m) (clks := (cLp.drop (m * 12)).take 12)
          (by simpa [show m ≠ 8 by omega] using hMpc) hMr8 hMr9 hMr11 hMr12 hMf0 hrLen (by omega)
          haAl haHi hbAl hbHi (chunk_length hLpLen (by omega))
      have haAt : fsM.mem (BitVec.ofNat 10 (a.toNat / 4 + m)) =
        aWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (a.toNat / 4) 8 m (by omega)).symm
      have hbAt : fsM.mem (BitVec.ofNat 10 (b.toNat / 4 + m)) =
        bWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (b.toNat / 4) 8 m (by omega)).symm
      have happ := feSubLoopAux_append (aWs.take m) (bWs.take m)
        (aWs[m]'(by rw [fsReadWords_length]; omega)) (bWs[m]'(by rw [fsReadWords_length]; omega))
        0#32 (by omega)
      dsimp only at happ
      rw [List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega),
        List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega), happ]
      rw [haAt, hbAt] at hNr8 hNr13 hNf0
      refine ⟨fsN, ?_, hNpc, hNr1.trans hMr1, hNr2.trans hMr2, hNr10.trans hMr10, hNr8, hNr9,
        hNr11, hNr12, fun _ => by rw [hNr13]; simp [List.getD_eq_getElem?_getD, hrLen], hNf0,
        ⟨hNf123.1.trans hMf123.1, hNf123.2.1.trans hMf123.2.1, hNf123.2.2.trans hMf123.2.2⟩,
        hNm.trans hMm⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton]
      exact hrunM.trans hstepN
  obtain ⟨fs8, hLpRun, h8pc, h8r1, h8r2, h8r10, h8r8, _, _, _, h8r13, h8f0, h8f123, h8m⟩ :=
    hLpInd 8 (Nat.le_refl 8)
  rw [flatMap_chunks_eq 8 12 cLp hLpLen] at hLpRun
  rw [List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs (a.toNat / 4) 8)),
    List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs
      (b.toNat / 4) 8))] at h8r8 h8r13 h8f0
  have hAux := feSubLoopAux_spec aWs bWs 0#32 (by simp [aWs, bWs, fsReadWords_length]) (by decide)
  dsimp only at hAux
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hwsEq⟩ := list_eq_8 (by rw [hAux.1, fsReadWords_length])
  have hw7Eq : fs8.getR .x13 = w7 := by
    have h := h8r13 (by decide); rw [hwsEq] at h; simpa [List.getD_eq_getElem?_getD] using h
  rw [hwsEq] at h8f0
  have hAdj := xyzzRun_block_anyClks 0x0458 feSubAdjSteps cAdj fs8 (by simpa using h8pc)
    (by simp [cAdj, feSubAdjSteps, hclks]) rfl feSubAdj_chk
    (by simp [blockReady0, blockReady, feSubAdjSteps, fastOpReady])
  let fsA := execXyzzBlock0 feSubAdjSteps fs8
  let b8 := (feSubLoopAux aWs bWs 0#32).2
  have hAst : fsA.pc = 0x045e#32 ∧ fsA.getR .x10 = dst ∧ fsA.getR .x1 = ra ∧
      fsA.getR .x2 = fs.getR .x2 ∧
      fsA.getR .x15 = b8 + (if w7 < b8 then 1#32 else 0#32) ∧
      fsA.f0.entries = [w0, w1, w2, w3, w4, w5, w6, w7] ∧ F123Eq fsA fs ∧ fsA.mem = fs.mem := by
    rcases fs8 with ⟨pc8, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at h8r1 h8r2 h8r10 h8r8 hw7Eq
    dsimp only at h8pc h8f0 h8f123 h8m
    have hpc8' : pc8 = 0x0458#32 := by simpa using h8pc
    simp only [fsA, execXyzzBlock0, execXyzzBlock, feSubAdjSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hpc8', h8f0, h8r1, h8r2, h8r10, h8r8, hw7Eq, h8m,
      F123Eq]
    refine ⟨by decide, trivial, trivial, trivial, ?_, trivial,
      ⟨h8f123.1, h8f123.2.1, h8f123.2.2⟩, trivial⟩
    dsimp only [b8, aWs, bWs]; rw [BitVec.add_comm]; split <;> simp [*]
  obtain ⟨fs', hFoldRun, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩ :=
    xyzz_lazy_fold_sub_fifo_spec (fs := fsA) (clks := cFold) hAst.1 hAst.2.1 hAst.2.2.2.2.1
      hAst.2.2.1 hAst.2.2.2.2.2.1 hdAl hdLo hdHi hret (by simp [cFold, hclks])
  have hfull := ((hInit.trans hLpRun).trans hAdj).trans hFoldRun
  rw [← hSplit] at hfull; rw [hAst.2.2.2.2.2.2.2] at hm'
  have hb8Eq : BitVec.ofNat 32 b8.toNat = b8 := by apply BitVec.eq_of_toNat_eq; simp
  have hmod := lazyFoldSub_mod_p256 (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4)
    (w5 := w5) (w6 := w6) (w7 := w7) (b8 := b8.toNat) (A := xyzzWordsVal aWs) (S :=
      xyzzWordsVal bWs)
    (by have := hAux.2.1; dsimp only [b8]; omega) (by
      have h := hAux.2.2; rw [hwsEq, show aWs.length = 8 from fsReadWords_length ..] at h
      simpa [b8] using h)
  dsimp only at hmod; rw [hb8Eq] at hmod
  refine ⟨fs', _, ?_, rfl, hmod, hpc', hr1', hr2'.trans hAst.2.2.2.1, hr10', hf0',
    ⟨hf123'.1.trans hAst.2.2.2.2.2.2.1.1, hf123'.2.1.trans hAst.2.2.2.2.2.2.1.2.1,
     hf123'.2.2.trans hAst.2.2.2.2.2.2.1.2.2⟩, hm'⟩
  simpa [feSubPcs, feSubObs, blockPcs, blockObs0, blockObs, feSubInitSteps, feSubAdjSteps,
    fastOpObs, execXyzzOp] using hfull

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
