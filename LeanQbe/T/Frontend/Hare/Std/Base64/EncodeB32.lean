/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Base64.EncodeB64

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::base64` & `encoding::base32` Module (`Hare.Std.Base64`)

Implements Hare's RFC 4648 `encoding::base64` (`std` and `url`, padded and raw unpadded) and
`encoding::base32` (`std` and `hex`, padded and raw unpadded) packages in verified Hare Core PHOAS
with branchless constant-time arithmetic, zero `.rodata` lookup tables, parameterized shared core
`.letFn` helpers (`≤ 6` GPR ABI limits), zero `.rodata` LUTs, and zero aborts
(`A := fun _ _ => False`),
compiled via `ClosedModule.toT_ok <= std3`.

Proves exact round-trip and strict RFC 4648 canonicality (rejecting non-canonical trailing pad
bits, invalid lengths `% 4 == 1` / `% 8 ∈ {1, 3, 6}`, and misplaced `'='` padding).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

private theorem b32EncodeBytes_chunk (isHex usePad : Bool) :
    ∀ (k : Nat) (s : List UInt8) (_hk : 5 * k + 4 < s.length),
    (b32EncodeBytes isHex usePad s).take (8 * (k + 1)) =
      (b32EncodeBytes isHex usePad s).take (8 * k) ++
        [b32EncodeChar isHex ((s[5 * k]'(by omega)).toNat / 8),
         b32EncodeChar isHex ((s[5 * k]'(by omega)).toNat % 8 * 4 +
           (s[5 * k + 1]'(by omega)).toNat / 64),
         b32EncodeChar isHex ((s[5 * k + 1]'(by omega)).toNat % 64 / 2),
         b32EncodeChar isHex ((s[5 * k + 1]'(by omega)).toNat % 2 * 16 +
           (s[5 * k + 2]'(by omega)).toNat / 16),
         b32EncodeChar isHex ((s[5 * k + 2]'(by omega)).toNat % 16 * 2 +
           (s[5 * k + 3]'(by omega)).toNat / 128),
         b32EncodeChar isHex ((s[5 * k + 3]'(by omega)).toNat % 128 / 4),
         b32EncodeChar isHex ((s[5 * k + 3]'(by omega)).toNat % 4 * 8 +
           (s[5 * k + 4]'(by omega)).toNat / 32),
         b32EncodeChar isHex ((s[5 * k + 4]'(by omega)).toNat % 32)]
  | 0, _ :: _ :: _ :: _ :: _ :: _, _ => by dsimp only [b32EncodeBytes]; simp [Nat.mul_zero]
  | k + 1, _ :: _ :: _ :: _ :: _ :: rest, hk => by
      have ih := b32EncodeBytes_chunk isHex usePad k rest (by simp at hk; omega)
      dsimp only [b32EncodeBytes]
      simp only [
        show 8 * (k + 1 + 1) = (8 * (k + 1)).succ.succ.succ.succ.succ.succ.succ.succ from rfl,
        show 8 * (k + 1) = (8 * k).succ.succ.succ.succ.succ.succ.succ.succ from rfl,
        List.take_succ_cons, show 5 * (k + 1) = 5 * k + 5 from rfl,
        List.getElem_cons_succ, List.cons_append]
      exact congrArg (fun tl => _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: tl) ih

private theorem b32EncodeBytes_split (isHex usePad : Bool) :
    ∀ (s : List UInt8),
    b32EncodeBytes isHex usePad s =
      (b32EncodeBytes isHex usePad s).take (8 * (s.length / 5)) ++
        b32EncodeBytes isHex usePad (s.drop (5 * (s.length / 5)))
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => by simp
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest => by
      have ih := b32EncodeBytes_split isHex usePad rest
      have hDiv : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length / 5 = rest.length / 5 + 1 := by
        simp; omega
      rw [hDiv,
        show 8 * (rest.length / 5 + 1) =
          (8 * (rest.length / 5)).succ.succ.succ.succ.succ.succ.succ.succ from rfl,
        show 5 * (rest.length / 5 + 1) =
          (5 * (rest.length / 5)).succ.succ.succ.succ.succ from rfl]
      dsimp only [b32EncodeBytes]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.cons_append]
      exact congrArg (fun tl => _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: tl) ih

private theorem b32_8mul_le_len (usePad : Bool) (n : Nat) :
    8 * (n / 5) ≤ b32EncodedLenNat usePad n := by
  dsimp only [b32EncodedLenNat]
  rcases n % 5 with _ | _ | _ | _ | _
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  all_goals exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_add_right _ _)

private theorem b32EncodedLen_bounds (usePad : Bool) (n : Nat) :
    (n % 5 = 0 → b32EncodedLenNat usePad n = 8 * (n / 5)) ∧
    (n % 5 ≠ 0 → usePad = true → b32EncodedLenNat usePad n = 8 * (n / 5) + 8) ∧
    (n % 5 ≠ 0 → usePad = false →
      8 * (n / 5) < b32EncodedLenNat usePad n ∧ b32EncodedLenNat usePad n < 8 * (n / 5) + 8) := by
  dsimp only [b32EncodedLenNat]
  rcases n % 5 with _ | _ | _ | _ | _
  · exact ⟨fun _ => Nat.mul_comm _ _, fun h => absurd rfl h, fun h => absurd rfl h⟩
  all_goals
    refine ⟨(by intro h; cases h), ?_, ?_⟩
    · intro _ hu; rw [hu]; simp [Nat.mul_comm]
    · intro _ hu; rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_comm (n / 5) 8]; omega

private theorem b32EncodeBytes_take_le (isHex usePad : Bool) (s : List UInt8)
    (k : Nat) (hk : k ≤ s.length / 5) :
    ((b32EncodeBytes isHex usePad s).take (8 * k)).length = 8 * k :=
  List.length_take_of_le (b32EncodeBytes_length isHex usePad s ▸
    Nat.le_trans (Nat.mul_le_mul_left 8 hk) (b32_8mul_le_len usePad s.length))

private theorem b32EncodedLen_ovf_iff (usePad : Bool) (n : Nat) :
    (¬(n / 5 < 0x2000000000000000) ∨
      (usePad = true ∧ n / 5 = 0x1fffffffffffffff ∧ n % 5 ≠ 0)) ↔
    2 ^ 64 ≤ b32EncodedLenNat usePad n :=
  radixEncodedLen_ovf_iff b32EncodedLenNat (by decide) b32EncodedLen_bounds (by decide) usePad n

private theorem b32_mod5_cases {n : Nat} (hnz : n % 5 ≠ 0) :
    n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
  have := Nat.mod_lt n (by decide : 0 < 5); omega

private theorem b32EncodedLenNat_eq_tail (usePad : Bool) (n : Nat) :
    (n % 5 = 1 → b32EncodedLenNat usePad n = 8 * (n / 5) + (if usePad then 8 else 2)) ∧
    (n % 5 = 2 → b32EncodedLenNat usePad n = 8 * (n / 5) + (if usePad then 8 else 4)) ∧
    (n % 5 = 3 → b32EncodedLenNat usePad n = 8 * (n / 5) + (if usePad then 8 else 5)) ∧
    (n % 5 = 4 → b32EncodedLenNat usePad n = 8 * (n / 5) + (if usePad then 8 else 7)) := by
  dsimp only [b32EncodedLenNat]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · rw [h]; cases usePad <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact congrArg (· + _) (Nat.mul_comm _ _)

private theorem b32EncodedLenNat_tail_ge (usePad : Bool) (n : Nat) :
    (n % 5 = 1 → 8 * (n / 5) + 2 ≤ b32EncodedLenNat usePad n) ∧
    (n % 5 = 2 → 8 * (n / 5) + 4 ≤ b32EncodedLenNat usePad n) ∧
    (n % 5 = 3 → 8 * (n / 5) + 5 ≤ b32EncodedLenNat usePad n) ∧
    (n % 5 = 4 → 8 * (n / 5) + 7 ≤ b32EncodedLenNat usePad n) := by
  cases usePad
  · have hT := b32EncodedLenNat_eq_tail false n
    exact ⟨fun h => by rw [hT.1 h]; simp only [Bool.false_eq_true, ↓reduceIte]; omega,
      fun h => by rw [hT.2.1 h]; simp only [Bool.false_eq_true, ↓reduceIte]; omega,
      fun h => by rw [hT.2.2.1 h]; simp only [Bool.false_eq_true, ↓reduceIte]; omega,
      fun h => by rw [hT.2.2.2 h]; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  · have hT := b32EncodedLenNat_eq_tail true n
    exact ⟨fun h => by rw [hT.1 h]; simp only [↓reduceIte]; omega,
      fun h => by rw [hT.2.1 h]; simp only [↓reduceIte]; omega,
      fun h => by rw [hT.2.2.1 h]; simp only [↓reduceIte]; omega,
      fun h => by rw [hT.2.2.2 h]; simp only [↓reduceIte]; omega⟩

private theorem b32Enc_d0 (b0 : UInt8) :
    ((b0.toBitVec >>> (3#32).toNat) &&& 31#8).toNat = b0.toNat / 8 := by
  have := b0.toNat_lt
  rw [enc_shrAnd_toNat b0 3#32 31#8 3 5 (by decide) rfl rfl]; omega

private theorem b32Enc_d1 (b0 b1 : UInt8) :
    (((b0.toBitVec &&& 7#8) <<< (2#32).toNat) ||| (b1.toBitVec >>> (6#32).toNat)).toNat =
      b0.toNat % 8 * 4 + b1.toNat / 64 :=
  enc_pack2_toNat b0 b1 7#8 2#32 6#32 3 2 6 (by decide) b1.toNat_lt rfl rfl rfl

private theorem b32Enc_d2 (b1 : UInt8) :
    ((b1.toBitVec >>> (1#32).toNat) &&& 31#8).toNat = b1.toNat % 64 / 2 := by
  rw [enc_shrAnd_toNat b1 1#32 31#8 1 5 (by decide) rfl rfl]; omega

private theorem b32Enc_d3 (b1 b2 : UInt8) :
    (((b1.toBitVec &&& 1#8) <<< (4#32).toNat) ||| (b2.toBitVec >>> (4#32).toNat)).toNat =
      b1.toNat % 2 * 16 + b2.toNat / 16 :=
  enc_pack2_toNat b1 b2 1#8 4#32 4#32 1 4 4 (by decide) b2.toNat_lt rfl rfl rfl

private theorem b32Enc_d4 (b2 b3 : UInt8) :
    (((b2.toBitVec &&& 15#8) <<< (1#32).toNat) ||| (b3.toBitVec >>> (7#32).toNat)).toNat =
      b2.toNat % 16 * 2 + b3.toNat / 128 :=
  enc_pack2_toNat b2 b3 15#8 1#32 7#32 4 1 7 (by decide) b3.toNat_lt rfl rfl rfl

private theorem b32Enc_d5 (b3 : UInt8) :
    ((b3.toBitVec >>> (2#32).toNat) &&& 31#8).toNat = b3.toNat % 128 / 4 := by
  rw [enc_shrAnd_toNat b3 2#32 31#8 2 5 (by decide) rfl rfl]; omega

private theorem b32Enc_d6 (b3 b4 : UInt8) :
    (((b3.toBitVec &&& 3#8) <<< (3#32).toNat) ||| (b4.toBitVec >>> (5#32).toNat)).toNat =
      b3.toNat % 4 * 8 + b4.toNat / 32 :=
  enc_pack2_toNat b3 b4 3#8 3#32 5#32 2 3 5 (by decide) b4.toNat_lt rfl rfl rfl

private theorem b32Enc_d7 (b4 : UInt8) :
    ((b4.toBitVec >>> (0#32).toNat) &&& 31#8).toNat = b4.toNat % 32 := by
  rw [enc_shrAnd_toNat b4 0#32 31#8 0 5 (by decide) rfl rfl]; simp

private theorem b32PadLoop_wp {retTy : HareTy} {dst : SliceVal}
    {pref ys : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (tailC baseDstBV : BitVec 64)
    (htC : tailC.toNat ≤ 8) (hBase : baseDstBV.toNat + tailC.toNat = pref.length)
    (hYs : 8 - tailC.toNat ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hPost : ∀ m', (sliceBytes dst ((pref ++ List.replicate (8 - tailC.toNat) (61 : UInt8)) ++
        ys.drop (8 - tailC.toNat)) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      ((Expr.var tailC).forWhile
        (fun j => Builders.cmp .lt (.var j) (size 8#64))
        (fun cont _ j =>
          ((Expr.var dst).sliceStore (.var baseDstBV +ₕ .var j) (u8 61#8)).seq
            (Expr.jump cont (.var j +ₕ size 1#64)))
        (fun _ => .const ())) m := by
  dsimp only [Expr.forWhile]
  conv => whnf
  intro Inv hInd
  let I : BitVec 64 → _root_.Mem 64 → Prop := fun j m' =>
    tailC.toNat ≤ j.toNat ∧ j.toNat ≤ 8 ∧
    (sliceBytes dst ((pref ++ List.replicate (j.toNat - tailC.toNat) (61 : UInt8)) ++
      ys.drop (j.toNat - tailC.toNat)) ⋆ R) m'
  let μ : BitVec 64 → _root_.Mem 64 → Nat := fun j _ => 8 - j.toNat
  have hBaseI : I tailC m :=
    ⟨Nat.le_refl _, htC, by simpa only [Nat.sub_self, List.replicate_zero, List.append_nil,
      List.drop_zero] using hm⟩
  refine loop_inv_of_measure I μ Inv (fun j m' ⟨hjLo, hjHi, hm'⟩ hRec => ?_) hBaseI
  apply hInd j m'
  refine wp_if (wp_cmpSize .lt j 8#64 m' ?_)
  constructor
  · intro hjLtBV
    have hjLt : j.toNat < 8 := by
      simpa only [show (8#64 : BitVec 64).toNat = 8 by decide] using of_decide_eq_true hjLtBV
    have hLenJ : baseDstBV.toNat + j.toNat =
        (pref ++ List.replicate (j.toNat - tailC.toNat) (61 : UInt8)).length := by
      rw [List.length_append, List.length_replicate]; omega
    have hYsJ : 1 ≤ (ys.drop (j.toNat - tailC.toNat)).length := by rw [List.length_drop]; omega
    refine wp_seq.mpr (wp_sliceStore_var_const baseDstBV j 61#8 hLenJ hYsJ hm' ?_)
    intro m'' hm''
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
      rw [BitVec.toNat_add]
      change (j.toNat + (1#64 : BitVec 64).toNat) % 2 ^ 64 = _
      rw [show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
    have hm''Clean : (sliceBytes dst
        ((pref ++ List.replicate ((j + 1#64).toNat - tailC.toNat) (61 : UInt8)) ++
          ys.drop ((j + 1#64).toNat - tailC.toNat)) ⋆ R) m'' := by
      have hRep : (pref ++ List.replicate (j.toNat - tailC.toNat) (61 : UInt8)) ++ [⟨61#8⟩] =
          pref ++ List.replicate ((j + 1#64).toNat - tailC.toNat) (61 : UInt8) := by
        rw [List.append_assoc, show (⟨61#8⟩ : UInt8) = (61 : UInt8) from rfl,
          list_replicate_append_single, hj1,
          show j.toNat - tailC.toNat + 1 = j.toNat + 1 - tailC.toNat by omega]
      have hDrp : (ys.drop (j.toNat - tailC.toNat)).drop 1 =
          ys.drop ((j + 1#64).toNat - tailC.toNat) := by
        rw [list_drop_add, hj1, show j.toNat - tailC.toNat + 1 = j.toNat + 1 - tailC.toNat by omega]
      rwa [← hRep, ← hDrp]
    dsimp only [Expr.Wp]
    exact hRec (j + 1#64) m'' ⟨by rw [hj1]; omega, by rw [hj1]; omega, hm''Clean⟩
      (by dsimp only [μ]; rw [hj1]; omega)
  · intro hjGeBV
    have hjEq : j.toNat = 8 := by
      have h1 : ¬(j.toNat < (8#64 : BitVec 64).toNat) := decide_eq_false_iff_not.mp hjGeBV
      rw [show (8#64 : BitVec 64).toNat = 8 by decide] at h1; omega
    rw [hjEq] at hm'
    dsimp only [Expr.Wp, unwind, List.length_nil, Nat.sub_zero]
    exact hPost m' hm'

private theorem wp_tailC_b32 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (rBV : Val .size) (m : _root_.Mem 64)
    (hQ : Q (if rBV == 1#64 then 2#64 else if rBV == 2#64 then 4#64
      else if rBV == 3#64 then 5#64 else 7#64) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ Builders.cmp .eq (.var rBV) (size 1#64) thenₕ size 2#64
        elseₕ ifₕ Builders.cmp .eq (.var rBV) (size 2#64) thenₕ size 4#64
        elseₕ ifₕ Builders.cmp .eq (.var rBV) (size 3#64) thenₕ size 5#64 elseₕ size 7#64)
      m :=
  wp_if_cmpEq_size rBV 1#64 2#64 _ m
    (fun _ => wp_if_cmpEq_size rBV 2#64 4#64 _ m
      (fun _ => wp_if_cmpEq_size rBV 3#64 5#64 _ m (fun _ => wp_const (t := .size) 7#64 m)))
    hQ

private theorem b32TailPad_wp {retTy : HareTy} {dst src : SliceVal}
    {sbs dbs inTail : List UInt8} {R : _root_.Mem 64 → Prop} {m4 : _root_.Mem 64}
    (isHex usePad : Bool) (rBV baseDstBV : BitVec 64) (kVal : Nat) (tailPref : List UInt8)
    (hkVal : tailPref.length = kVal) (hkLe8 : kVal ≤ 8)
    (hBD : baseDstBV.toNat = 8 * (sbs.length / 5))
    (hkMatch : (if rBV == 1#64 then (2#64 : BitVec 64)
      else if rBV == 2#64 then 4#64
      else if rBV == 3#64 then 5#64 else 7#64) = BitVec.ofNat 64 kVal)
    (hSplit : b32EncodeBytes isHex usePad sbs =
      (b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5)) ++
        b32EncodeBytes isHex usePad (sbs.drop (5 * (sbs.length / 5))))
    (hDrop : sbs.drop (5 * (sbs.length / 5)) = inTail)
    (hEncTail : b32EncodeBytes isHex usePad inTail =
      tailPref ++ (if usePad then List.replicate (8 - kVal) (61 : UInt8) else []))
    (hNeedEq : b32EncodedLenNat usePad sbs.length =
      8 * (sbs.length / 5) + (if usePad then 8 else kVal))
    (hFit : b32EncodedLenNat usePad sbs.length ≤ dbs.length)
    (hm4 : (sliceBytes dst (((b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5)) ++
        tailPref) ++ dbs.drop (8 * (sbs.length / 5) + kVal)) ⋆ (sliceBytes src sbs ⋆ R)) m4)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hPost : ∀ mFinal, (sliceBytes dst (b32EncodeBytes isHex usePad sbs ++
        dbs.drop (b32EncodedLenNat usePad sbs.length)) ⋆ (sliceBytes src sbs ⋆ R)) mFinal →
      Q () mFinal) :
    Expr.Wp [] Q Qret A
      (ifₕ .var usePad thenₕ
        letₕ tailC := ifₕ Builders.cmp .eq (.var rBV) (size 1#64) thenₕ size 2#64
          elseₕ ifₕ Builders.cmp .eq (.var rBV) (size 2#64) thenₕ size 4#64
          elseₕ ifₕ Builders.cmp .eq (.var rBV) (size 3#64) thenₕ size 5#64 elseₕ size 7#64;
        (Expr.var tailC).forWhile
          (fun j => Builders.cmp .lt (.var j) (size 8#64))
          (fun cont _ j =>
            ((Expr.var dst).sliceStore (.var baseDstBV +ₕ .var j) (u8 61#8)).seq
              (Expr.jump cont (.var j +ₕ size 1#64)))
          (fun _ => .const ())
      elseₕ .const ()) m4 := by
  have hTailOut : b32EncodeBytes isHex usePad sbs =
      (b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5)) ++ tailPref ++
        (if usePad then List.replicate (8 - kVal) (61 : UInt8) else []) := by
    conv => lhs; rw [hSplit, hDrop, hEncTail]
    simp only [List.append_assoc]
  refine wp_if (wp_var (t := .bool) usePad m4 ?_)
  constructor
  · intro hP
    refine wp_let (wp_tailC_b32 rBV m4 ?_)
    rw [hkMatch]
    have htNat : (BitVec.ofNat 64 kVal).toNat = kVal := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hPrefTake :
        ((b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5))).length =
          8 * (sbs.length / 5) :=
      b32EncodeBytes_take_le isHex usePad sbs (sbs.length / 5) (Nat.le_refl _)
    have hBase : baseDstBV.toNat + (BitVec.ofNat 64 kVal).toNat =
        ((b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5)) ++ tailPref).length := by
      rw [htNat, List.length_append, hPrefTake, hkVal, hBD]
    have hYsPad : 8 - (BitVec.ofNat 64 kVal).toNat ≤
        (dbs.drop (8 * (sbs.length / 5) + kVal)).length := by
      rw [htNat, List.length_drop]
      have hFit' := hFit
      rw [hNeedEq] at hFit'; simp only [hP, ↓reduceIte] at hFit'; omega
    refine b32PadLoop_wp (BitVec.ofNat 64 kVal) baseDstBV (by omega) hBase hYsPad hm4 ?_
    intro m5 hm5
    have hEq5 : ((b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5)) ++ tailPref) ++
        List.replicate (8 - (BitVec.ofNat 64 kVal).toNat) (61 : UInt8) =
        b32EncodeBytes isHex usePad sbs := by
      rw [htNat]; conv => rhs; rw [hTailOut]
      simp only [hP, ↓reduceIte]
    have hDrp5 : (dbs.drop (8 * (sbs.length / 5) + kVal)).drop
        (8 - (BitVec.ofNat 64 kVal).toNat) =
        dbs.drop (b32EncodedLenNat usePad sbs.length) := by
      rw [htNat, list_drop_add, hNeedEq]; simp only [hP, ↓reduceIte]; congr 1; omega
    rw [hEq5, hDrp5] at hm5
    exact hPost m5 hm5
  · intro hPf
    refine wp_const (t := .void) () m4 ?_
    have hTailF : b32EncodeBytes isHex usePad sbs =
        (b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5)) ++ tailPref := by
      conv => lhs; rw [hTailOut]
      simp only [hPf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hNeedF : b32EncodedLenNat usePad sbs.length = 8 * (sbs.length / 5) + kVal := by
      rw [hNeedEq]; simp only [hPf, Bool.false_eq_true, ↓reduceIte]
    rw [← hTailF, ← hNeedF] at hm4
    exact hPost m4 hm4

public theorem b32EncodeCore_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u8} {f₂ : F₂ [.u8, .u8] .u8}
    (hf : ⟨([.u8, .u8], .u8), f₁, f₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b32EncodeCore f₁ d₁ s₁ fl₁) (b32EncodeCore f₂ d₂ s₂ fl₂) := by
  unfold b32EncodeCore
  refine radixEncodeCore_wf 5#64 0x2000000000000000#64 0x1fffffffffffffff#64
    b32EncodedLenCore (fun k => (.var k <<ₕ u32 2#32) +ₕ .var k) (fun k => .var k <<ₕ u32 3#32)
    b32EncodeBlkExpr b32EncodeTailExpr
    b32EncodedLenCore_wf
    (fun hk => .binop _ (.binop _ (.var hk) (.const _)) (.var hk))
    (fun hk => .binop _ (.var hk) (.const _))
    (fun hf' _ hs' hsi _ _ => by
      unfold b32EncodeBlkExpr
      refine .let_ (.sliceIndex (.var hs') (.var hsi)) fun _ _ =>
        .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
          fun _ _ =>
        .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
          fun _ _ =>
        .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
          fun _ _ =>
        .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
          fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 3#32 31#8) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 7#8 2#32 6#32) fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 1#32 31#8) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 1#8 4#32 4#32) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 1#32 7#32) fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 2#32 31#8) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 3#32 5#32) fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 0#32 31#8) fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        storeSeqExpr_wf (by hare_mem) (by hare_mem) 0
          (.cons (by hare_mem) (.cons (by hare_mem) (.cons (by hare_mem)
            (.cons (by hare_mem) (.cons (by hare_mem) (.cons (by hare_mem)
              (.cons (by hare_mem) (.cons (by hare_mem) .nil)))))))))
    (fun hf' _ hs' hbs _ _ _ _ => by
      unfold b32EncodeTailExpr
      refine .let_ (.sliceIndex (.var hs') (.var hbs)) fun _ _ =>
        .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
          (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))))
          fun _ _ =>
        .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
          (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))))
          fun _ _ =>
        .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
          (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))))
          fun _ _ =>
        .let_ (.const _) fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 3#32 31#8) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 7#8 2#32 6#32) fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 1#32 31#8) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 1#8 4#32 4#32) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 1#32 7#32) fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 2#32 31#8) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 3#32 0#32) fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 0
          (.cons (by hare_mem) (.cons (by hare_mem) .nil))) fun _ _ =>
        .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
          (storeSeqExpr_wf (by hare_mem) (by hare_mem) 2
            (.cons (by hare_mem) (.cons (by hare_mem) .nil)))) fun _ _ =>
        .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
          (.sliceStore (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))
            (.var (by hare_mem)))) fun _ _ =>
        .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
          (storeSeqExpr_wf (by hare_mem) (by hare_mem) 5
            (.cons (by hare_mem) (.cons (by hare_mem) .nil)))) fun _ _ =>
        .if_ (.var (by hare_mem))
          (.let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
            (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
              (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _) (.const _))))
            fun _ _ =>
            .loop (.var (.head _))
              (fun _ _ _ _ _ _ =>
                .if_ (.binop _ (.var (.head _)) (.const _))
                  (.let_ (.sliceStore (.var (by hare_mem))
                    (.binop _ (.var (by hare_mem)) (.var (.head _))) (.const _))
                    fun _ _ =>
                    .jump (by hare_mem) (.binop _ (.var (by hare_mem)) (.const _)))
                  (.jump (by hare_mem) (.const _))))
          (.const _))
    hf hd hs hfl

private theorem b32EncodeTail_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b32EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    (rBV baseSrcBV baseDstBV : BitVec 64)
    (hrNat : rBV.toNat = sbs.length % 5) (hrNz : sbs.length % 5 ≠ 0)
    (hBS : baseSrcBV.toNat = 5 * (sbs.length / 5))
    (hBD : baseDstBV.toNat = 8 * (sbs.length / 5))
    (hFit : b32EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length ≤ dbs.length)
    (hDLt : dbs.length < 2 ^ 64)
    (hm' : (sliceBytes dst ((b32EncodeBytes ((flags &&& 1#8) != 0#8)
        ((flags &&& 2#8) != 0#8) sbs).take (8 * (sbs.length / 5)) ++
          dbs.drop (8 * (sbs.length / 5))) ⋆
      (sliceBytes src sbs ⋆ R)) m')
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hPost : ∀ mFinal,
      (sliceBytes dst (b32EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
          dbs.drop (b32EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
        (sliceBytes src sbs ⋆ R)) mFinal →
      Q () mFinal) :
    Expr.Wp [] Q Qret A
      (b32EncodeTailExpr (V := Val) fEncChar dst src baseSrcBV baseDstBV rBV
        ((flags &&& 2#8) != 0#8) flags) m' := by
  unfold b32EncodeTailExpr
  let isHex := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  let out := b32EncodeBytes isHex usePad sbs
  change b32EncodedLenNat usePad sbs.length ≤ dbs.length at hFit
  have h50lt : 5 * (sbs.length / 5) < sbs.length := divB_zero_lt hrNz
  have hi0 : baseSrcBV.toNat < sbs.length := hBS ▸ h50lt
  have hPrefLen : (out.take (8 * (sbs.length / 5))).length = 8 * (sbs.length / 5) :=
    b32EncodeBytes_take_le isHex usePad sbs (sbs.length / 5) (Nat.le_refl _)
  have hSplit := b32EncodeBytes_split isHex usePad sbs
  refine wp_let (wp_srcIndex_var baseSrcBV hi0 hm' ?_)
  let b0 := sbs[baseSrcBV.toNat]'hi0
  have hb0Eq : b0 = sbs[5 * (sbs.length / 5)]'h50lt := by dsimp [b0]; congr 1
  have hIdx1 : (2#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseSrcBV.toNat + (1#64 : BitVec 64).toNat < sbs.length := fun h => by
    rw [hBS, show (1#64 : BitVec 64).toNat = 1 from rfl]; exact divB_rem_lt (hrNat ▸ h)
  refine wp_let (wp_guardSrcIndex rBV baseSrcBV 1#64 2#64 hIdx1 hm' ?_)
  intro b1 hb1Zero hb1Idx
  have hIdx2 : (3#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseSrcBV.toNat + (2#64 : BitVec 64).toNat < sbs.length := fun h => by
    rw [hBS, show (2#64 : BitVec 64).toNat = 2 from rfl]; exact divB_rem_lt (hrNat ▸ h)
  refine wp_let (wp_guardSrcIndex rBV baseSrcBV 2#64 3#64 hIdx2 hm' ?_)
  intro b2 hb2Zero hb2Idx
  have hIdx3 : (4#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseSrcBV.toNat + (3#64 : BitVec 64).toNat < sbs.length := fun h => by
    rw [hBS, show (3#64 : BitVec 64).toNat = 3 from rfl]; exact divB_rem_lt (hrNat ▸ h)
  refine wp_let (wp_guardSrcIndex rBV baseSrcBV 3#64 4#64 hIdx3 hm' ?_)
  intro b3 hb3Zero hb3Idx
  refine wp_let (wp_const (t := .u8) 0#8 m' ?_)
  refine wp_let (u8ShrAndExpr_wp b0.toBitVec 3#32 31#8 (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b0.toBitVec 7#8 2#32 b1.toBitVec 6#32
    (by decide) (by decide) m' ?_)
  refine wp_let (u8ShrAndExpr_wp b1.toBitVec 1#32 31#8 (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b1.toBitVec 1#8 4#32 b2.toBitVec 4#32
    (by decide) (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b2.toBitVec 15#8 1#32 b3.toBitVec 7#32
    (by decide) (by decide) m' ?_)
  refine wp_let (u8ShrAndExpr_wp b3.toBitVec 2#32 31#8 (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b3.toBitVec 3#8 3#32 0#8 0#32 (by decide) (by decide) m' ?_)
  have hd6 : (((b3.toBitVec &&& 3#8) <<< (3#32).toNat) |||
      (0#8 >>> (0#32).toNat)).toNat = b3.toNat % 4 * 8 := by
    simpa using b32Enc_d6 b3 0
  refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
  refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
  refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
  refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
  refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
  refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
  refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
  let c0 := b32EncodeChar isHex (b0.toNat / 8)
  let c1 := b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64)
  let c2 := b32EncodeChar isHex (b1.toNat % 64 / 2)
  let c3 := b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16)
  let c4 := b32EncodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128)
  let c5 := b32EncodeChar isHex (b3.toNat % 128 / 4)
  let c6 := b32EncodeChar isHex (b3.toNat % 4 * 8)
  rw [b32Enc_d0 b0, b32Enc_d1 b0 b1, b32Enc_d2 b1, b32Enc_d3 b1 b2,
    b32Enc_d4 b2 b3, b32Enc_d5 b3, hd6]
  have hT := b32EncodedLenNat_tail_ge usePad sbs.length
  have hMin : (sbs.length % 5 = 1 → 8 * (sbs.length / 5) + 2 ≤ dbs.length) ∧
      (sbs.length % 5 = 2 → 8 * (sbs.length / 5) + 4 ≤ dbs.length) ∧
      (sbs.length % 5 = 3 → 8 * (sbs.length / 5) + 5 ≤ dbs.length) ∧
      (sbs.length % 5 = 4 → 8 * (sbs.length / 5) + 7 ≤ dbs.length) :=
    ⟨fun h => Nat.le_trans (hT.1 h) hFit, fun h => Nat.le_trans (hT.2.1 h) hFit,
     fun h => Nat.le_trans (hT.2.2.1 h) hFit, fun h => Nat.le_trans (hT.2.2.2 h) hFit⟩
  have hYs2 : 2 ≤ (dbs.drop (8 * (sbs.length / 5))).length := by
    rw [List.length_drop]
    rcases b32_mod5_cases hrNz with h | h | h | h
    · have := hMin.1 h; omega
    · have := hMin.2.1 h; omega
    · have := hMin.2.2.1 h; omega
    · have := hMin.2.2.2 h; omega
  have hTotLt2 : (out.take (8 * (sbs.length / 5))).length +
      (dbs.drop (8 * (sbs.length / 5))).length < 2 ^ 64 := by
    rw [hPrefLen, List.length_drop]; omega
  refine wp_seq.mpr (storeSeqExpr_wp [c0.toBitVec, c1.toBitVec] 0
    (out.take (8 * (sbs.length / 5))) (dbs.drop (8 * (sbs.length / 5))) baseDstBV m'
    (by rw [hBD, hPrefLen, Nat.add_zero]) hYs2 hTotLt2 hm' ?_)
  intro m1 hm1
  have hm1' : (sliceBytes dst ((out.take (8 * (sbs.length / 5)) ++ [c0, c1]) ++
      dbs.drop (8 * (sbs.length / 5) + 2)) ⋆ (sliceBytes src sbs ⋆ R)) m1 := by
    rw [← list_drop_add]; exact hm1
  have hLen2 : baseDstBV.toNat + 2 = (out.take (8 * (sbs.length / 5)) ++ [c0, c1]).length := by
    rw [List.length_append, hPrefLen, List.length_cons, List.length_cons, List.length_nil]; omega
  have hYs23 : (2#64 : BitVec 64).toNat ≤ rBV.toNat →
      2 ≤ (dbs.drop (8 * (sbs.length / 5) + 2)).length := fun hr2ge => by
    rw [show (2#64 : BitVec 64).toNat = 2 by decide, hrNat] at hr2ge
    rw [List.length_drop]
    rcases (show sbs.length % 5 = 2 ∨ sbs.length % 5 = 3 ∨ sbs.length % 5 = 4 by omega) with
      h | h | h
    · have := hMin.2.1 h; omega
    · have := hMin.2.2.1 h; omega
    · have := hMin.2.2.2 h; omega
  have hTot23 : (out.take (8 * (sbs.length / 5)) ++ [c0, c1]).length +
      (dbs.drop (8 * (sbs.length / 5) + 2)).length < 2 ^ 64 := by
    rw [List.length_append, hPrefLen, List.length_drop]
    simp only [List.length_cons, List.length_nil]; omega
  refine wp_seq.mpr (wp_guardStoreSeq rBV 2#64 baseDstBV 2
    (out.take (8 * (sbs.length / 5)) ++ [c0, c1]) [c2.toBitVec, c3.toBitVec]
    (dbs.drop (8 * (sbs.length / 5) + 2)) (fun _ => hLen2) hYs23 hTot23 hm1' ?_)
  intro add23 m2 hAdd23Lt hAdd23Ge hm2
  have hm2' : (sliceBytes dst ((out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23) ++
      dbs.drop (8 * (sbs.length / 5) + 2 + add23.length)) ⋆ (sliceBytes src sbs ⋆ R)) m2 := by
    rw [list_drop_add] at hm2; simpa only [List.append_assoc] using hm2
  have hLenAdd23 : add23.length ≤ 2 := by
    by_cases h2 : rBV.toNat < (2#64 : BitVec 64).toNat
    · rw [hAdd23Lt h2]; decide
    · rw [hAdd23Ge (by omega)]; exact Nat.le_refl 2
  have hOff4 : (3#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseDstBV.toNat + 4 = (out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23).length :=
    fun h3 => by
      rw [hAdd23Ge (Nat.le_trans (by decide) h3), List.length_append, List.length_append, hPrefLen]
      simp only [List.length_map, List.length_cons, List.length_nil]; omega
  have hYs4 : (3#64 : BitVec 64).toNat ≤ rBV.toNat →
      1 ≤ (dbs.drop (8 * (sbs.length / 5) + 2 + add23.length)).length := fun h3 => by
    rw [hAdd23Ge (Nat.le_trans (by decide) h3), List.length_drop]
    rw [show (3#64 : BitVec 64).toNat = 3 by decide, hrNat] at h3
    simp only [List.length_map, List.length_cons, List.length_nil]
    rcases (show sbs.length % 5 = 3 ∨ sbs.length % 5 = 4 by omega) with h | h
    · have := hMin.2.2.1 h; omega
    · have := hMin.2.2.2 h; omega
  have hTot4 : (out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23).length +
      (dbs.drop (8 * (sbs.length / 5) + 2 + add23.length)).length < 2 ^ 64 := by
    rw [List.length_append, List.length_append, hPrefLen, List.length_drop]
    simp only [List.length_cons, List.length_nil]; omega
  refine wp_seq.mpr (wp_guardSliceStore1 rBV 3#64 baseDstBV 4
    (out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23) c4.toBitVec
    (dbs.drop (8 * (sbs.length / 5) + 2 + add23.length)) hOff4 hYs4 hTot4 hm2' ?_)
  intro add4 m3 hAdd4Lt hAdd4Ge hm3
  have hm3' : (sliceBytes dst ((out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23 ++ add4) ++
      dbs.drop (8 * (sbs.length / 5) + 2 + add23.length + add4.length)) ⋆
      (sliceBytes src sbs ⋆ R)) m3 := by
    rw [list_drop_add] at hm3; simpa only [List.append_assoc] using hm3
  have hLenAdd4 : add4.length ≤ 1 := by
    by_cases h3 : rBV.toNat < (3#64 : BitVec 64).toNat
    · rw [hAdd4Lt h3]; decide
    · rw [hAdd4Ge (by omega)]; exact Nat.le_refl 1
  have hOff5 : (4#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseDstBV.toNat + 5 =
        (out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23 ++ add4).length := fun h4 => by
    rw [hAdd23Ge (Nat.le_trans (by decide) h4), hAdd4Ge (Nat.le_trans (by decide) h4),
      List.length_append, List.length_append, List.length_append, hPrefLen]
    simp only [List.length_map, List.length_cons, List.length_nil]; omega
  have hYs5 : (4#64 : BitVec 64).toNat ≤ rBV.toNat →
      2 ≤ (dbs.drop (8 * (sbs.length / 5) + 2 + add23.length + add4.length)).length := fun h4 => by
    rw [hAdd23Ge (Nat.le_trans (by decide) h4), hAdd4Ge (Nat.le_trans (by decide) h4),
      List.length_drop]
    rw [show (4#64 : BitVec 64).toNat = 4 by decide, hrNat] at h4
    have _ := hMin.2.2.2 (by have := Nat.mod_lt sbs.length (by decide : 0 < 5); omega)
    simp only [List.length_map, List.length_cons, List.length_nil]; omega
  have hTot5 : (out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23 ++ add4).length +
      (dbs.drop (8 * (sbs.length / 5) + 2 + add23.length + add4.length)).length < 2 ^ 64 := by
    rw [List.length_append, List.length_append, List.length_append, hPrefLen, List.length_drop]
    simp only [List.length_cons, List.length_nil]; omega
  refine wp_seq.mpr (wp_guardStoreSeq rBV 4#64 baseDstBV 5
    (out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23 ++ add4) [c5.toBitVec, c6.toBitVec]
    (dbs.drop (8 * (sbs.length / 5) + 2 + add23.length + add4.length)) hOff5 hYs5 hTot5 hm3' ?_)
  intro add56 m4 hAdd56Lt hAdd56Ge hm4
  have hm4' : (sliceBytes dst
      ((out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23 ++ add4 ++ add56) ++
        dbs.drop (8 * (sbs.length / 5) + 2 + add23.length + add4.length + add56.length)) ⋆
      (sliceBytes src sbs ⋆ R)) m4 := by
    rw [list_drop_add] at hm4; simpa only [List.append_assoc] using hm4
  have hDiv5 := Nat.div_add_mod sbs.length 5
  have hbAt : ∀ (k : BitVec 64) (kn rMin : Nat) (hkn : k.toNat = kn)
      (hkr : kn + 1 = rMin) (h : rMin ≤ rBV.toNat),
      sbs[baseSrcBV.toNat + k.toNat]'(by
        rw [hBS, hkn]; exact divB_rem_lt (by rw [hrNat, ← hkr] at h; exact h)) =
        sbs[5 * (sbs.length / 5) + kn]'(divB_rem_lt (by rw [hrNat, ← hkr] at h; exact h)) :=
    fun _ _ _ hkn _ _ => by congr 1; rw [hBS, hkn]
  rcases b32_mod5_cases hrNz with hr | hr | hr | hr
  · have hb1 : b1 = 0 := hb1Zero (by rw [hrNat, hr]; decide)
    have hrEq : rBV = 1#64 := BitVec.eq_of_toNat_eq (by rw [hrNat, hr]; decide)
    rw [hAdd23Lt (by rw [hrNat, hr]; decide), hAdd4Lt (by rw [hrNat, hr]; decide),
      hAdd56Lt (by rw [hrNat, hr]; decide)] at hm4'
    have hDrop : sbs.drop (5 * (sbs.length / 5)) = [b0] := by
      rw [list_drop_end1 (5 * (sbs.length / 5)) sbs (by omega), hb0Eq]
    refine b32TailPad_wp isHex usePad rBV baseDstBV 2 [c0, c1] rfl (by omega) hBD
      (by rw [hrEq]; decide) hSplit hDrop ?_ ((b32EncodedLenNat_eq_tail usePad sbs.length).1 hr)
      hFit (by simpa only [List.length_cons, List.length_nil, Nat.add_zero, Nat.add_assoc,
        List.append_assoc, List.append_nil] using hm4') hPost
    dsimp only [b32EncodeBytes]
    cases usePad <;> simp only [c0, c1, hb1, List.replicate, ↓reduceIte, Bool.false_eq_true,
      List.append_nil, List.cons_append, List.nil_append, show (0 : UInt8).toNat = 0 by rfl,
      Nat.zero_div, Nat.add_zero]
  · have hb1 : b1 = sbs[5 * (sbs.length / 5) + 1]'(divB_rem_lt (by rw [hr]; decide)) :=
      (hb1Idx (by rw [hrNat, hr]; decide)).trans
        (hbAt 1#64 1 2 rfl rfl (by rw [hrNat, hr]; decide))
    have hb2 : b2 = 0 := hb2Zero (by rw [hrNat, hr]; decide)
    have hrEq : rBV = 2#64 := BitVec.eq_of_toNat_eq (by rw [hrNat, hr]; decide)
    rw [hAdd23Ge (by rw [hrNat, hr]; decide), hAdd4Lt (by rw [hrNat, hr]; decide),
      hAdd56Lt (by rw [hrNat, hr]; decide)] at hm4'
    have hDrop : sbs.drop (5 * (sbs.length / 5)) = [b0, b1] := by
      rw [list_drop_end2 (5 * (sbs.length / 5)) sbs (by omega), hb0Eq, hb1]
    refine b32TailPad_wp isHex usePad rBV baseDstBV 4 [c0, c1, c2, c3] rfl (by omega) hBD
      (by rw [hrEq]; decide) hSplit hDrop ?_ ((b32EncodedLenNat_eq_tail usePad sbs.length).2.1 hr)
      hFit (by simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, List.append_assoc,
        List.cons_append, List.nil_append] using hm4') hPost
    dsimp only [b32EncodeBytes]
    cases usePad <;> simp only [c0, c1, c2, c3, hb2, List.replicate, ↓reduceIte, Bool.false_eq_true,
      List.append_nil, List.cons_append, List.nil_append, show (0 : UInt8).toNat = 0 by rfl,
      Nat.zero_div, Nat.add_zero]
  · have hb1 : b1 = sbs[5 * (sbs.length / 5) + 1]'(divB_rem_lt (by rw [hr]; decide)) :=
      (hb1Idx (by rw [hrNat, hr]; decide)).trans
        (hbAt 1#64 1 2 rfl rfl (by rw [hrNat, hr]; decide))
    have hb2 : b2 = sbs[5 * (sbs.length / 5) + 2]'(divB_rem_lt (by rw [hr]; decide)) :=
      (hb2Idx (by rw [hrNat, hr]; decide)).trans
        (hbAt 2#64 2 3 rfl rfl (by rw [hrNat, hr]; decide))
    have hb3 : b3 = 0 := hb3Zero (by rw [hrNat, hr]; decide)
    have hrEq : rBV = 3#64 := BitVec.eq_of_toNat_eq (by rw [hrNat, hr]; decide)
    rw [hAdd23Ge (by rw [hrNat, hr]; decide), hAdd4Ge (by rw [hrNat, hr]; decide),
      hAdd56Lt (by rw [hrNat, hr]; decide)] at hm4'
    have hDrop : sbs.drop (5 * (sbs.length / 5)) = [b0, b1, b2] := by
      rw [list_drop_end3 (5 * (sbs.length / 5)) sbs (by omega), hb0Eq, hb1, hb2]
    refine b32TailPad_wp isHex usePad rBV baseDstBV 5 [c0, c1, c2, c3, c4] rfl (by omega) hBD
      (by rw [hrEq]; decide) hSplit hDrop ?_ ((b32EncodedLenNat_eq_tail usePad sbs.length).2.2.1 hr)
      hFit (by simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, List.append_assoc,
        List.cons_append, List.nil_append] using hm4') hPost
    dsimp only [b32EncodeBytes]
    cases usePad <;> simp only [c0, c1, c2, c3, c4, hb3, List.replicate, ↓reduceIte,
      Bool.false_eq_true, List.append_nil, List.cons_append, List.nil_append,
      show (0 : UInt8).toNat = 0 by rfl, Nat.zero_div, Nat.add_zero]
  · have hb1 : b1 = sbs[5 * (sbs.length / 5) + 1]'(divB_rem_lt (by rw [hr]; decide)) :=
      (hb1Idx (by rw [hrNat, hr]; decide)).trans
        (hbAt 1#64 1 2 rfl rfl (by rw [hrNat, hr]; decide))
    have hb2 : b2 = sbs[5 * (sbs.length / 5) + 2]'(divB_rem_lt (by rw [hr]; decide)) :=
      (hb2Idx (by rw [hrNat, hr]; decide)).trans
        (hbAt 2#64 2 3 rfl rfl (by rw [hrNat, hr]; decide))
    have hb3 : b3 = sbs[5 * (sbs.length / 5) + 3]'(divB_rem_lt (by rw [hr]; decide)) :=
      (hb3Idx (by rw [hrNat, hr]; decide)).trans
        (hbAt 3#64 3 4 rfl rfl (by rw [hrNat, hr]; decide))
    have hrEq : rBV = 4#64 := BitVec.eq_of_toNat_eq (by rw [hrNat, hr]; decide)
    rw [hAdd23Ge (by rw [hrNat, hr]; decide), hAdd4Ge (by rw [hrNat, hr]; decide),
      hAdd56Ge (by rw [hrNat, hr]; decide)] at hm4'
    have hDrop : sbs.drop (5 * (sbs.length / 5)) = [b0, b1, b2, b3] := by
      rw [list_drop_end4 (5 * (sbs.length / 5)) sbs (by omega), hb0Eq, hb1, hb2, hb3]
    refine b32TailPad_wp isHex usePad rBV baseDstBV 7 [c0, c1, c2, c3, c4, c5, c6] rfl (by omega)
      hBD (by rw [hrEq]; decide) hSplit hDrop ?_
      ((b32EncodedLenNat_eq_tail usePad sbs.length).2.2.2 hr) hFit
      (by simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, List.append_assoc,
        List.cons_append, List.nil_append] using hm4') hPost
    dsimp only [b32EncodeBytes]
    cases usePad <;> simp only [c0, c1, c2, c3, c4, c5, c6, List.replicate, ↓reduceIte,
      Bool.false_eq_true, List.append_nil, List.cons_append, List.nil_append]

public theorem b32EncodeCore_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b32EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post HexEncodeRetTy} {Qret : Post retTy} {A : AbortPost}
    (hQ : if dbs.length < b32EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length then
        Q (ValTagged.inj Member.here.there ()) m
      else
        ∀ m', (sliceBytes dst
          (b32EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
            dbs.drop (b32EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
            (sliceBytes src sbs ⋆ R)) m' →
          Q (ValTagged.inj Member.here
            (BitVec.ofNat 64 (b32EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length))) m') :
    Expr.Wp [] Q Qret A (b32EncodeCore (V := Val) fEncChar dst src flags) m := by
  let isHex := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  unfold b32EncodeCore
  refine radixEncodeCore_wp (Qret := Qret) (A := A)
    5 8 5#64 0x2000000000000000#64 0x1fffffffffffffff#64
    b32EncodedLenCore (fun k => (.var k <<ₕ u32 2#32) +ₕ .var k) (fun k => .var k <<ₕ u32 3#32)
    b32EncodeBlkExpr b32EncodeTailExpr
    b32EncodedLenNat b32EncodeBytes flags (by decide) (by decide)
    (fun u {_} h => (b32EncodedLen_bounds u _).1 h) b32_8mul_le_len
    b32EncodedLen_ovf_iff
    (fun isA u s hr0 => by
      have hSp := b32EncodeBytes_split isA u s
      have hDiv := Nat.div_add_mod s.length 5
      rw [hr0, Nat.add_zero] at hDiv
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq hDiv.symm),
        show b32EncodeBytes isA u [] = [] from rfl, List.append_nil] at hSp
      exact hSp.symm)
    b32EncodedLenCore_wp
    (fun k => (k <<< (2#32).toNat) + k) (fun k => k <<< (3#32).toNat)
    bv64_mul5_toNat bv64_mul8_toNat
    (fun k m' Q' R' A' h => wp_shlAdd k 2#32 (by decide) m' h)
    (fun k m' Q' R' A' h => wp_shlConst k 3#32 (by decide) m' h)
    (fun k siBV diBV m' Q' hkLt hsiNat hdiNat hdLt hFit _ hm' hCont => by
      have hi0 : siBV.toNat < sbs.length := by
        simpa [hsiNat] using divB_blk_lt hkLt (k := 0) (by decide)
      have hi1 : siBV.toNat + (1#64 : BitVec 64).toNat < sbs.length :=
        hsiNat ▸ divB_blk_lt hkLt (k := 1) (by decide)
      have hi2 : siBV.toNat + (2#64 : BitVec 64).toNat < sbs.length :=
        hsiNat ▸ divB_blk_lt hkLt (k := 2) (by decide)
      have hi3 : siBV.toNat + (3#64 : BitVec 64).toNat < sbs.length :=
        hsiNat ▸ divB_blk_lt hkLt (k := 3) (by decide)
      have hi4 : siBV.toNat + (4#64 : BitVec 64).toNat < sbs.length :=
        hsiNat ▸ divB_blk_lt hkLt (k := 4) (by decide)
      unfold b32EncodeBlkExpr
      refine wp_let (wp_srcIndex_var siBV hi0 hm' ?_)
      refine wp_let (wp_srcIndex_off siBV 1#64 hi1 hm' ?_)
      refine wp_let (wp_srcIndex_off siBV 2#64 hi2 hm' ?_)
      refine wp_let (wp_srcIndex_off siBV 3#64 hi3 hm' ?_)
      refine wp_let (wp_srcIndex_off siBV 4#64 hi4 hm' ?_)
      let b0 := sbs[siBV.toNat]'hi0
      let b1 := sbs[siBV.toNat + (1#64 : BitVec 64).toNat]'hi1
      let b2 := sbs[siBV.toNat + (2#64 : BitVec 64).toNat]'hi2
      let b3 := sbs[siBV.toNat + (3#64 : BitVec 64).toNat]'hi3
      let b4 := sbs[siBV.toNat + (4#64 : BitVec 64).toNat]'hi4
      refine wp_let (u8ShrAndExpr_wp b0.toBitVec 3#32 31#8 (by decide) m' ?_)
      refine wp_let (u8Pack2Expr_wp b0.toBitVec 7#8 2#32 b1.toBitVec 6#32
        (by decide) (by decide) m' ?_)
      refine wp_let (u8ShrAndExpr_wp b1.toBitVec 1#32 31#8 (by decide) m' ?_)
      refine wp_let (u8Pack2Expr_wp b1.toBitVec 1#8 4#32 b2.toBitVec 4#32
        (by decide) (by decide) m' ?_)
      refine wp_let (u8Pack2Expr_wp b2.toBitVec 15#8 1#32 b3.toBitVec 7#32
        (by decide) (by decide) m' ?_)
      refine wp_let (u8ShrAndExpr_wp b3.toBitVec 2#32 31#8 (by decide) m' ?_)
      refine wp_let (u8Pack2Expr_wp b3.toBitVec 3#8 3#32 b4.toBitVec 5#32
        (by decide) (by decide) m' ?_)
      refine wp_let (u8ShrAndExpr_wp b4.toBitVec 0#32 31#8 (by decide) m' ?_)
      refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b32EncodeChar isHex) flags _ m' hEncSpec ?_)
      let c0 := b32EncodeChar isHex (b0.toNat / 8)
      let c1 := b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64)
      let c2 := b32EncodeChar isHex (b1.toNat % 64 / 2)
      let c3 := b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16)
      let c4 := b32EncodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128)
      let c5 := b32EncodeChar isHex (b3.toNat % 128 / 4)
      let c6 := b32EncodeChar isHex (b3.toNat % 4 * 8 + b4.toNat / 32)
      let c7 := b32EncodeChar isHex (b4.toNat % 32)
      rw [b32Enc_d0 b0, b32Enc_d1 b0 b1, b32Enc_d2 b1, b32Enc_d3 b1 b2,
        b32Enc_d4 b2 b3, b32Enc_d5 b3, b32Enc_d6 b3 b4, b32Enc_d7 b4]
      have hFit8 : 8 * (k.toNat + 1) ≤ dbs.length :=
        Nat.le_trans (Nat.mul_le_mul_left 8 hkLt)
          (Nat.le_trans (b32_8mul_le_len usePad sbs.length) hFit)
      have hb0 : b0 = sbs[5 * k.toNat]'(hsiNat ▸ hi0) := by dsimp [b0]; congr 1
      have hb1 : b1 = sbs[5 * k.toNat + 1]'(divB_blk_lt hkLt (by decide)) := by
        dsimp [b1]; congr 1; rw [hsiNat]
      have hb2 : b2 = sbs[5 * k.toNat + 2]'(divB_blk_lt hkLt (by decide)) := by
        dsimp [b2]; congr 1; rw [hsiNat]
      have hb3 : b3 = sbs[5 * k.toNat + 3]'(divB_blk_lt hkLt (by decide)) := by
        dsimp [b3]; congr 1; rw [hsiNat]
      have hb4 : b4 = sbs[5 * k.toNat + 4]'(divB_blk_lt hkLt (by decide)) := by
        dsimp [b4]; congr 1; rw [hsiNat]
      refine encode_blk_store_finish 8 [c0, c1, c2, c3, c4, c5, c6, c7] diBV rfl hdiNat
        (b32EncodeBytes_take_le isHex usePad sbs k.toNat (Nat.le_of_lt hkLt))
        hFit8 hdLt ?_ hm' hCont
      simpa only [c0, c1, c2, c3, c4, c5, c6, c7, hb0, hb1, hb2, hb3, hb4] using
        b32EncodeBytes_chunk isHex usePad k.toNat sbs (divB_blk_lt hkLt (by decide)))
    (fun rBV bs bd _ Q' hr hne hbs hbd hdlt hfit hm' hPost =>
      b32EncodeTail_wp flags hEncSpec rBV bs bd hr hne hbs hbd hfit hdlt hm' hPost) hm hQ

end LeanQbe.T.Frontend.Hare.Std
