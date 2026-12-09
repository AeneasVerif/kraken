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

local macro "hare_mem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | assumption | apply List.Mem.tail)))

private theorem b32EncodedLenNat_eq_0 (usePad : Bool) {n : Nat} (h : n % 5 = 0) :
    b32EncodedLenNat usePad n = 8 * (n / 5) := by
  dsimp only [b32EncodedLenNat]; rw [h]; cases usePad <;> exact Nat.mul_comm _ _

private theorem b32EncodedLenNat_eq_tail (usePad : Bool) (n : Nat) :
    (n % 5 = 1 → b32EncodedLenNat usePad n = 8 * (n / 5) + (if usePad then 8 else 2)) ∧
    (n % 5 = 2 → b32EncodedLenNat usePad n = 8 * (n / 5) + (if usePad then 8 else 4)) ∧
    (n % 5 = 3 → b32EncodedLenNat usePad n = 8 * (n / 5) + (if usePad then 8 else 5)) ∧
    (n % 5 = 4 → b32EncodedLenNat usePad n = 8 * (n / 5) + (if usePad then 8 else 7)) := by
  dsimp only [b32EncodedLenNat]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · rw [h]; cases usePad <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact congrArg (· + _) (Nat.mul_comm _ _)

private theorem b32EncodedLenNat_ge_mul (usePad : Bool) (n : Nat) :
    8 * (n / 5) ≤ b32EncodedLenNat usePad n := by
  rcases (show n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 by omega) with
    h | h | h | h | h
  · rw [b32EncodedLenNat_eq_0 usePad h]
    exact Nat.le_refl _
  · rw [(b32EncodedLenNat_eq_tail usePad n).1 h]; omega
  · rw [(b32EncodedLenNat_eq_tail usePad n).2.1 h]; omega
  · rw [(b32EncodedLenNat_eq_tail usePad n).2.2.1 h]; omega
  · rw [(b32EncodedLenNat_eq_tail usePad n).2.2.2 h]; omega

private theorem b32EncodedLenNat_tail_ge (usePad : Bool) (n : Nat) :
    (n % 5 = 1 → 8 * (n / 5) + 2 ≤ b32EncodedLenNat usePad n) ∧
    (n % 5 = 2 → 8 * (n / 5) + 4 ≤ b32EncodedLenNat usePad n) ∧
    (n % 5 = 3 → 8 * (n / 5) + 5 ≤ b32EncodedLenNat usePad n) ∧
    (n % 5 = 4 → 8 * (n / 5) + 7 ≤ b32EncodedLenNat usePad n) := by
  rcases Bool.eq_false_or_eq_true usePad with hU | hU
  · rw [hU]
    have hT := b32EncodedLenNat_eq_tail true n
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hT.1 h, show (if true = true then (8 : Nat) else 2) = 8 by decide]; omega
    · rw [hT.2.1 h, show (if true = true then (8 : Nat) else 4) = 8 by decide]; omega
    · rw [hT.2.2.1 h, show (if true = true then (8 : Nat) else 5) = 8 by decide]; omega
    · rw [hT.2.2.2 h, show (if true = true then (8 : Nat) else 7) = 8 by decide]; omega
  · rw [hU]
    have hT := b32EncodedLenNat_eq_tail false n
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hT.1 h, show (if false = true then (8 : Nat) else 2) = 2 by decide]; omega
    · rw [hT.2.1 h, show (if false = true then (8 : Nat) else 4) = 4 by decide]; omega
    · rw [hT.2.2.1 h, show (if false = true then (8 : Nat) else 5) = 5 by decide]; omega
    · rw [hT.2.2.2 h, show (if false = true then (8 : Nat) else 7) = 7 by decide]; omega

private theorem wp_sliceStore_var_const {retTy : HareTy} {dst : SliceVal} {pref ys : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy}
    {A : AbortPost} (base off : BitVec 64) (v : BitVec 8)
    (hBaseK : base.toNat + off.toNat = pref.length) (h1ys : 1 ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hQ : ∀ m', (sliceBytes dst (pref ++ [⟨v⟩] ++ ys.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A ((Expr.var dst).sliceStore (.var base +ₕ .var off) (u8 v)) m := by
  have h := wp_sliceStore_const (retTy := retTy) (Qret := Qret) (A := A)
    base off v hBaseK h1ys hm hQ
  dsimp only [Expr.Wp] at h ⊢
  exact h

private theorem wp_guardSliceIndex {retTy : HareTy} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (rBV baseBV offBV thresh : BitVec 64)
    (hIdx : thresh.toNat ≤ rBV.toNat → baseBV.toNat + offBV.toNat < sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (hQ : ∀ b : UInt8,
      (rBV.toNat < thresh.toNat → b = 0) →
      (∀ h : thresh.toNat ≤ rBV.toNat, b = sbs[baseBV.toNat + offBV.toNat]'(hIdx h)) →
      Q b.toBitVec m) :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .lt (.var rBV) (size thresh) thenₕ u8 0#8
        elseₕ (Expr.var src).sliceIndex (.var baseBV +ₕ size offBV)) m := by
  refine wp_if (wp_cmpSize .lt rBV thresh m ?_)
  constructor
  · intro hLtBV
    have hLt : rBV.toNat < thresh.toNat := of_decide_eq_true hLtBV
    refine wp_const (t := .u8) 0#8 m ?_
    exact hQ 0 (fun _ => rfl) (fun hGe => False.elim (by omega))
  · intro hGeBV
    have hGe : thresh.toNat ≤ rBV.toNat := by
      have h1 : ¬(rBV.toNat < thresh.toNat) := decide_eq_false_iff_not.mp hGeBV
      omega
    refine wp_sliceIndex_off baseBV offBV (hIdx hGe) hm ?_
    exact hQ (sbs[baseBV.toNat + offBV.toNat]'(hIdx hGe))
      (fun hLt => False.elim (by omega)) (fun _ => rfl)

private theorem wp_guardStoreSeq {retTy : HareTy} {dst : SliceVal} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (rBV thresh baseDstBV : BitVec 64) (off : Nat) (pref : List UInt8) (vs : List (BitVec 8))
    (ys : List UInt8)
    (hOff : thresh.toNat ≤ rBV.toNat → baseDstBV.toNat + off = pref.length)
    (hLen : thresh.toNat ≤ rBV.toNat → vs.length ≤ ys.length)
    (hTot : pref.length + ys.length < 2 ^ 64)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hPost : ∀ (added : List UInt8) (m' : _root_.Mem 64),
      (rBV.toNat < thresh.toNat → added = []) →
      (thresh.toNat ≤ rBV.toNat → added = vs.map UInt8.ofBitVec) →
      (sliceBytes dst ((pref ++ added) ++ ys.drop added.length) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .lt (.var rBV) (size thresh) thenₕ (.const ())
        elseₕ storeSeqExpr dst baseDstBV off vs) m := by
  refine wp_if (wp_cmpSize .lt rBV thresh m ?_)
  constructor
  · intro hLtBV
    have hLt : rBV.toNat < thresh.toNat := of_decide_eq_true hLtBV
    refine wp_const (t := .void) () m ?_
    refine hPost [] m (fun _ => rfl) (fun hGe => False.elim (by omega)) ?_
    simpa only [List.append_nil, List.length_nil, List.drop_zero] using hm
  · intro hGeBV
    have hGe : thresh.toNat ≤ rBV.toNat := by
      have h1 : ¬(rBV.toNat < thresh.toNat) := decide_eq_false_iff_not.mp hGeBV
      omega
    refine storeSeqExpr_wp vs off pref ys baseDstBV m (hOff hGe) (hLen hGe) hTot hm ?_
    intro m' hm'
    exact hPost (vs.map UInt8.ofBitVec) m' (fun hLt => False.elim (by omega)) (fun _ => rfl)
      (by simpa only [List.length_map] using hm')

private theorem wp_guardSliceStore1 {retTy : HareTy} {dst : SliceVal} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (rBV thresh baseDstBV : BitVec 64) (off : Nat) (pref : List UInt8) (v : BitVec 8)
    (ys : List UInt8)
    (hOff : thresh.toNat ≤ rBV.toNat → baseDstBV.toNat + off = pref.length)
    (hLen : thresh.toNat ≤ rBV.toNat → 1 ≤ ys.length)
    (hTot : pref.length + ys.length < 2 ^ 64)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hPost : ∀ (added : List UInt8) (m' : _root_.Mem 64),
      (rBV.toNat < thresh.toNat → added = []) →
      (thresh.toNat ≤ rBV.toNat → added = [UInt8.ofBitVec v]) →
      (sliceBytes dst ((pref ++ added) ++ ys.drop added.length) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .lt (.var rBV) (size thresh) thenₕ (.const ())
        elseₕ (Expr.var dst).sliceStore (.var baseDstBV +ₕ size (BitVec.ofNat 64 off))
          (.var (t := .u8) v)) m :=
  wp_guardStoreSeq rBV thresh baseDstBV off pref [v] ys hOff hLen hTot hm hPost

private theorem b32Enc_d0 (b0 : UInt8) :
    ((b0.toBitVec >>> (3#32).toNat) &&& 31#8).toNat = b0.toNat / 8 := by
  rw [show (3#32 : BitVec 32).toNat = 3 by decide,
    show (31#8 : BitVec 8) = BitVec.ofNat 8 31 by decide,
    bv8_shrAnd_toNat b0 3 31 (by decide)]
  have hb := b0.toNat_lt
  rw [show 2 ^ 3 = 8 by decide, show 31 = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem b32Enc_d1 (b0 b1 : UInt8) :
    (((b0.toBitVec &&& 7#8) <<< (2#32).toNat) ||| (b1.toBitVec >>> (6#32).toNat)).toNat =
      b0.toNat % 8 * 4 + b1.toNat / 64 := by
  have hb1 := b1.toNat_lt
  rw [show (2#32 : BitVec 32).toNat = 2 by decide,
    show (6#32 : BitVec 32).toNat = 6 by decide,
    show (7#8 : BitVec 8) = BitVec.ofNat 8 7 by decide,
    bv8_pack2_toNat b0 b1 7 2 6 (by decide)
      (by rw [show 7 = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 6 = 64 by decide, show 2 ^ 2 = 4 by decide]; omega)]
  rw [show 7 = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 2 = 4 by decide, show 2 ^ 6 = 64 by decide, show 2 ^ 3 = 8 by decide]

private theorem b32Enc_d2 (b1 : UInt8) :
    ((b1.toBitVec >>> (1#32).toNat) &&& 31#8).toNat = b1.toNat % 64 / 2 := by
  rw [show (1#32 : BitVec 32).toNat = 1 by decide,
    show (31#8 : BitVec 8) = BitVec.ofNat 8 31 by decide,
    bv8_shrAnd_toNat b1 1 31 (by decide)]
  rw [show 2 ^ 1 = 2 by decide, show 31 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem b32Enc_d3 (b1 b2 : UInt8) :
    (((b1.toBitVec &&& 1#8) <<< (4#32).toNat) ||| (b2.toBitVec >>> (4#32).toNat)).toNat =
      b1.toNat % 2 * 16 + b2.toNat / 16 := by
  have hb2 := b2.toNat_lt
  rw [show (4#32 : BitVec 32).toNat = 4 by decide,
    show (1#8 : BitVec 8) = BitVec.ofNat 8 1 by decide,
    bv8_pack2_toNat b1 b2 1 4 4 (by decide)
      (by rw [show 1 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 4 = 16 by decide]; omega)]
  rw [show 1 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 4 = 16 by decide, show 2 ^ 1 = 2 by decide]

private theorem b32Enc_d4 (b2 b3 : UInt8) :
    (((b2.toBitVec &&& 15#8) <<< (1#32).toNat) ||| (b3.toBitVec >>> (7#32).toNat)).toNat =
      b2.toNat % 16 * 2 + b3.toNat / 128 := by
  have hb3 := b3.toNat_lt
  rw [show (1#32 : BitVec 32).toNat = 1 by decide,
    show (7#32 : BitVec 32).toNat = 7 by decide,
    show (15#8 : BitVec 8) = BitVec.ofNat 8 15 by decide,
    bv8_pack2_toNat b2 b3 15 1 7 (by decide)
      (by rw [show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 7 = 128 by decide, show 2 ^ 1 = 2 by decide]; omega)]
  rw [show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 1 = 2 by decide, show 2 ^ 7 = 128 by decide, show 2 ^ 4 = 16 by decide]

private theorem b32Enc_d5 (b3 : UInt8) :
    ((b3.toBitVec >>> (2#32).toNat) &&& 31#8).toNat = b3.toNat % 128 / 4 := by
  rw [show (2#32 : BitVec 32).toNat = 2 by decide,
    show (31#8 : BitVec 8) = BitVec.ofNat 8 31 by decide,
    bv8_shrAnd_toNat b3 2 31 (by decide)]
  rw [show 2 ^ 2 = 4 by decide, show 31 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem b32Enc_d6 (b3 b4 : UInt8) :
    (((b3.toBitVec &&& 3#8) <<< (3#32).toNat) ||| (b4.toBitVec >>> (5#32).toNat)).toNat =
      b3.toNat % 4 * 8 + b4.toNat / 32 := by
  have hb4 := b4.toNat_lt
  rw [show (3#32 : BitVec 32).toNat = 3 by decide,
    show (5#32 : BitVec 32).toNat = 5 by decide,
    show (3#8 : BitVec 8) = BitVec.ofNat 8 3 by decide,
    bv8_pack2_toNat b3 b4 3 3 5 (by decide)
      (by rw [show 3 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 5 = 32 by decide, show 2 ^ 3 = 8 by decide]; omega)]
  rw [show 3 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 3 = 8 by decide, show 2 ^ 5 = 32 by decide, show 2 ^ 2 = 4 by decide]

private theorem b32Enc_d7 (b4 : UInt8) :
    ((b4.toBitVec >>> (0#32).toNat) &&& 31#8).toNat = b4.toNat % 32 := by
  rw [show (0#32 : BitVec 32).toNat = 0 by decide,
    show (31#8 : BitVec 8) = BitVec.ofNat 8 31 by decide,
    bv8_shrAnd_toNat b4 0 31 (by decide)]
  rw [Nat.pow_zero, Nat.div_one, show 31 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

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
      have h1 := of_decide_eq_true hjLtBV
      simpa only [show (8#64 : BitVec 64).toNat = 8 by decide] using h1
    have hLenJ : baseDstBV.toNat + j.toNat =
        (pref ++ List.replicate (j.toNat - tailC.toNat) (61 : UInt8)).length := by
      rw [List.length_append, List.length_replicate]; omega
    have hYsJ : 1 ≤ (ys.drop (j.toNat - tailC.toNat)).length := by
      rw [List.length_drop]; omega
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
    have hjGe : 8 ≤ j.toNat := by
      have h1 : ¬(j.toNat < (8#64 : BitVec 64).toNat) := decide_eq_false_iff_not.mp hjGeBV
      rw [show (8#64 : BitVec 64).toNat = 8 by decide] at h1
      omega
    have hjEq : j.toNat = 8 := by omega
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
      m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro h1; simp only [h1, ↓reduceIte] at hQ; exact hQ
  · intro hn1; simp only [hn1, Bool.false_eq_true, ↓reduceIte] at hQ
    constructor
    · intro h2; simp only [h2, ↓reduceIte] at hQ; exact hQ
    · intro hn2; simp only [hn2, Bool.false_eq_true, ↓reduceIte] at hQ
      constructor
      · intro h3; simp only [h3, ↓reduceIte] at hQ; exact hQ
      · intro hn3; simp only [hn3, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ

private theorem b32TailPad_wp {retTy : HareTy} {dst src : SliceVal}
    {sbs dbs tailPref : List UInt8} {R : _root_.Mem 64 → Prop} {m4 : _root_.Mem 64}
    (isHex usePad : Bool) (rBV baseDstBV : BitVec 64) (kVal : Nat)
    (hkVal : tailPref.length = kVal) (hkLe8 : kVal ≤ 8)
    (hBD : baseDstBV.toNat = 8 * (sbs.length / 5))
    (hkMatch : (if rBV == 1#64 then (2#64 : BitVec 64)
      else if rBV == 2#64 then 4#64
      else if rBV == 3#64 then 5#64 else 7#64) = BitVec.ofNat 64 kVal)
    (hTailOut : b32EncodeBytes isHex usePad sbs =
      (b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5)) ++ tailPref ++
        (if usePad then List.replicate (8 - kVal) (61 : UInt8) else []))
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
      rw [hNeedEq] at hFit'
      simp only [hP, ↓reduceIte] at hFit'
      omega
    refine b32PadLoop_wp (BitVec.ofNat 64 kVal) baseDstBV (by omega) hBase hYsPad hm4 ?_
    intro m5 hm5
    have hEq5 : ((b32EncodeBytes isHex usePad sbs).take (8 * (sbs.length / 5)) ++ tailPref) ++
        List.replicate (8 - (BitVec.ofNat 64 kVal).toNat) (61 : UInt8) =
        b32EncodeBytes isHex usePad sbs := by
      rw [htNat]
      conv => rhs; rw [hTailOut]
      simp only [hP, ↓reduceIte]
    have hDrp5 : (dbs.drop (8 * (sbs.length / 5) + kVal)).drop
        (8 - (BitVec.ofNat 64 kVal).toNat) =
        dbs.drop (b32EncodedLenNat usePad sbs.length) := by
      rw [htNat, list_drop_add, hNeedEq]
      simp only [hP, ↓reduceIte]
      congr 1; omega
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
  refine .let_ (.sliceLen (.var hs)) fun _ _ =>
    .let_ (.sliceLen (.var (by hare_mem))) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)) fun _ _ =>
    .let_ (.unop _ (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (hAnd_wf (.var (by hare_mem))
      (hAnd_wf (.binop _ (.var (by hare_mem)) (.const _))
        (.binop _ (.var (by hare_mem)) (.const _)))) fun _ _ =>
    .let_ (hOr_wf (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
    .if_ (.var (.head _)) (.cast _ (.const _))
      (.let_ (b32EncodedLenCore_wf (by hare_mem) (by hare_mem)) fun _ _ =>
      .if_ (.binop _ (.var (by hare_mem)) (.var (.head _))) (.cast _ (.const _))
        (.loop (.const _)
          (fun _ _ _ _ _ _ =>
            .if_ (.binop _ (.var (.head _)) (.var (by hare_mem)))
              (.let_ (.binop _ (.binop _ (.var (.head _)) (.const _))
                (.var (.head _))) fun _ _ =>
              .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
              .let_ (.sliceIndex (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
              .let_ (.sliceIndex (.var (by hare_mem))
                (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
              .let_ (.sliceIndex (.var (by hare_mem))
                (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
              .let_ (.sliceIndex (.var (by hare_mem))
                (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
              .let_ (.sliceIndex (.var (by hare_mem))
                (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
              .let_ (u8ShrAndExpr_wf (by hare_mem) 3#32 31#8) fun _ _ =>
              .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 7#8 2#32 6#32) fun _ _ =>
              .let_ (u8ShrAndExpr_wf (by hare_mem) 1#32 31#8) fun _ _ =>
              .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 1#8 4#32 4#32) fun _ _ =>
              .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 1#32 7#32) fun _ _ =>
              .let_ (u8ShrAndExpr_wf (by hare_mem) 2#32 31#8) fun _ _ =>
              .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 3#32 5#32) fun _ _ =>
              .let_ (u8ShrAndExpr_wf (by hare_mem) 0#32 31#8) fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 0
                (.cons (by hare_mem) (.cons (by hare_mem) (.cons (by hare_mem)
                  (.cons (by hare_mem) (.cons (by hare_mem) (.cons (by hare_mem)
                    (.cons (by hare_mem) (.cons (by hare_mem) .nil))))))))) fun _ _ =>
              .jump (by hare_mem) (.binop _ (.var (by hare_mem)) (.const _)))
              (.jump (by hare_mem)
                (.let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _))
                  (.var (by hare_mem))) fun _ _ =>
                .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
                .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
                  (.let_ (.sliceIndex (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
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
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                    fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                    fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                    fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                    fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                    fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                    fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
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
                    (.const _))) fun _ _ =>
                .cast _ (.var (by hare_mem)))))))

private theorem b32EncodeTail_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b32EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    (rBV baseSrcBV baseDstBV : BitVec 64)
    (hrNat : rBV.toNat = sbs.length % 5)
    (hrNz : sbs.length % 5 ≠ 0)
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
      (letₕ b0 := (Expr.var src).sliceIndex (.var baseSrcBV);
      letₕ b1 := ifₕ Builders.cmp .lt (.var rBV) (size 2#64) thenₕ u8 0#8
        elseₕ (Expr.var src).sliceIndex (.var baseSrcBV +ₕ size 1#64);
      letₕ b2 := ifₕ Builders.cmp .lt (.var rBV) (size 3#64) thenₕ u8 0#8
        elseₕ (Expr.var src).sliceIndex (.var baseSrcBV +ₕ size 2#64);
      letₕ b3 := ifₕ Builders.cmp .lt (.var rBV) (size 4#64) thenₕ u8 0#8
        elseₕ (Expr.var src).sliceIndex (.var baseSrcBV +ₕ size 3#64);
      letₕ zero := u8 0#8;
      letₕ d0 := u8ShrAndExpr b0 3#32 31#8;
      letₕ d1 := u8Pack2Expr b0 7#8 2#32 b1 6#32;
      letₕ d2 := u8ShrAndExpr b1 1#32 31#8;
      letₕ d3 := u8Pack2Expr b1 1#8 4#32 b2 4#32;
      letₕ d4 := u8Pack2Expr b2 15#8 1#32 b3 7#32;
      letₕ d5 := u8ShrAndExpr b3 2#32 31#8;
      letₕ d6 := u8Pack2Expr b3 3#8 3#32 zero 0#32;
      letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
      letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
      letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
      letₕ c3 := .call fEncChar (.cons (.var flags) (.cons (.var d3) .nil));
      letₕ c4 := .call fEncChar (.cons (.var flags) (.cons (.var d4) .nil));
      letₕ c5 := .call fEncChar (.cons (.var flags) (.cons (.var d5) .nil));
      letₕ c6 := .call fEncChar (.cons (.var flags) (.cons (.var d6) .nil));
      (storeSeqExpr dst baseDstBV 0 [c0, c1]).seq
      ((ifₕ Builders.cmp .lt (.var rBV) (size 2#64) thenₕ .const ()
        elseₕ storeSeqExpr dst baseDstBV 2 [c2, c3]).seq
      ((ifₕ Builders.cmp .lt (.var rBV) (size 3#64) thenₕ .const ()
        elseₕ (Expr.var dst).sliceStore (.var baseDstBV +ₕ size 4#64) (.var c4)).seq
      ((ifₕ Builders.cmp .lt (.var rBV) (size 4#64) thenₕ .const ()
        elseₕ storeSeqExpr dst baseDstBV 5 [c5, c6]).seq
      (ifₕ .var ((flags &&& 2#8) != 0#8) thenₕ
        letₕ tailC := ifₕ Builders.cmp .eq (.var rBV) (size 1#64) thenₕ size 2#64
          elseₕ ifₕ Builders.cmp .eq (.var rBV) (size 2#64) thenₕ size 4#64
          elseₕ ifₕ Builders.cmp .eq (.var rBV) (size 3#64) thenₕ size 5#64 elseₕ size 7#64;
        (Expr.var tailC).forWhile
          (fun j => Builders.cmp .lt (.var j) (size 8#64))
          (fun cont _ j =>
            ((Expr.var dst).sliceStore (.var baseDstBV +ₕ .var j) (u8 61#8)).seq
              (Expr.jump cont (.var j +ₕ size 1#64)))
          (fun _ => .const ())
      elseₕ .const ()))))) m' := by
  let isHex := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  let out := b32EncodeBytes isHex usePad sbs
  have hDiv5 := Nat.div_add_mod sbs.length 5
  change b32EncodedLenNat usePad sbs.length ≤ dbs.length at hFit
  have hm'Src : (sliceBytes src sbs ⋆
      (sliceBytes dst (out.take (8 * (sbs.length / 5)) ++ dbs.drop (8 * (sbs.length / 5))) ⋆
        R)) m' := by
    rw [sep_swap2]; exact hm'
  have hi0 : baseSrcBV.toNat < sbs.length := by omega
  have hPrefLen : (out.take (8 * (sbs.length / 5))).length = 8 * (sbs.length / 5) :=
    b32EncodeBytes_take_le isHex usePad sbs (sbs.length / 5) (Nat.le_refl _)
  have hSplit := b32EncodeBytes_split isHex usePad sbs
  refine wp_let (wp_sliceIndex_var baseSrcBV hi0 hm'Src ?_)
  let b0 := sbs[baseSrcBV.toNat]'hi0
  have hb0_drop : ∀ (hd : 5 * (sbs.length / 5) < sbs.length),
      b0 = sbs[5 * (sbs.length / 5)]'hd := fun _ => by dsimp [b0]; congr 1
  have hIdx1 : (2#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseSrcBV.toNat + (1#64 : BitVec 64).toNat < sbs.length := by
    rw [show (2#64 : BitVec 64).toNat = 2 by decide,
      show (1#64 : BitVec 64).toNat = 1 by decide, hrNat]; omega
  refine wp_let (wp_guardSliceIndex rBV baseSrcBV 1#64 2#64 hIdx1 hm'Src ?_)
  intro b1 hb1Zero hb1Idx
  have hIdx2 : (3#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseSrcBV.toNat + (2#64 : BitVec 64).toNat < sbs.length := by
    rw [show (3#64 : BitVec 64).toNat = 3 by decide,
      show (2#64 : BitVec 64).toNat = 2 by decide, hrNat]; omega
  refine wp_let (wp_guardSliceIndex rBV baseSrcBV 2#64 3#64 hIdx2 hm'Src ?_)
  intro b2 hb2Zero hb2Idx
  have hIdx3 : (4#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseSrcBV.toNat + (3#64 : BitVec 64).toNat < sbs.length := by
    rw [show (4#64 : BitVec 64).toNat = 4 by decide,
      show (3#64 : BitVec 64).toNat = 3 by decide, hrNat]; omega
  refine wp_let (wp_guardSliceIndex rBV baseSrcBV 3#64 4#64 hIdx3 hm'Src ?_)
  intro b3 hb3Zero hb3Idx
  refine wp_let (wp_const (t := .u8) 0#8 m' ?_)
  refine wp_let (u8ShrAndExpr_wp b0.toBitVec 3#32 31#8 (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b0.toBitVec 7#8 2#32 b1.toBitVec 6#32 (by decide) (by decide)
    m' ?_)
  refine wp_let (u8ShrAndExpr_wp b1.toBitVec 1#32 31#8 (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b1.toBitVec 1#8 4#32 b2.toBitVec 4#32 (by decide) (by decide)
    m' ?_)
  refine wp_let (u8Pack2Expr_wp b2.toBitVec 15#8 1#32 b3.toBitVec 7#32 (by decide) (by decide)
    m' ?_)
  refine wp_let (u8ShrAndExpr_wp b3.toBitVec 2#32 31#8 (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b3.toBitVec 3#8 3#32 0#8 0#32 (by decide) (by decide) m' ?_)
  have hd0 := b32Enc_d0 b0
  have hd1 := b32Enc_d1 b0 b1
  have hd2 := b32Enc_d2 b1
  have hd3 := b32Enc_d3 b1 b2
  have hd4 := b32Enc_d4 b2 b3
  have hd5 := b32Enc_d5 b3
  have hd6 : ((((b3.toBitVec &&& 3#8) <<< (3#32).toNat) |||
      (0#8 >>> (0#32).toNat))).toNat = b3.toNat % 4 * 8 := by
    have hz : (0 : UInt8).toBitVec = 0#8 := rfl
    have he := b32Enc_d6 b3 0
    rw [hz, show (5#32 : BitVec 32).toNat = 5 by decide, UInt8.toNat_zero] at he
    rw [show (0#8 >>> 5 : BitVec 8) = 0#8 by decide, Nat.add_zero] at he
    rw [show (0#8 >>> (0#32).toNat : BitVec 8) = 0#8 by decide]
    exact he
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
  rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6]
  have hMin : (sbs.length % 5 = 1 → 8 * (sbs.length / 5) + 2 ≤ dbs.length) ∧
      (sbs.length % 5 = 2 → 8 * (sbs.length / 5) + 4 ≤ dbs.length) ∧
      (sbs.length % 5 = 3 → 8 * (sbs.length / 5) + 5 ≤ dbs.length) ∧
      (sbs.length % 5 = 4 → 8 * (sbs.length / 5) + 7 ≤ dbs.length) := by
    have hT := b32EncodedLenNat_tail_ge usePad sbs.length
    exact ⟨fun h => Nat.le_trans (hT.1 h) hFit, fun h => Nat.le_trans (hT.2.1 h) hFit,
      fun h => Nat.le_trans (hT.2.2.1 h) hFit, fun h => Nat.le_trans (hT.2.2.2 h) hFit⟩
  have hYs2 : 2 ≤ (dbs.drop (8 * (sbs.length / 5))).length := by
    rw [List.length_drop]
    rcases (show sbs.length % 5 = 1 ∨ sbs.length % 5 = 2 ∨ sbs.length % 5 = 3 ∨
        sbs.length % 5 = 4 by omega) with h | h | h | h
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
    rw [List.length_append, hPrefLen, List.length_cons, List.length_cons, List.length_nil]
    omega
  have hYs23 : (2#64 : BitVec 64).toNat ≤ rBV.toNat →
      2 ≤ (dbs.drop (8 * (sbs.length / 5) + 2)).length := by
    intro hr2ge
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
    rw [list_drop_add] at hm2
    simpa only [List.append_assoc] using hm2
  have hLenAdd23 : add23.length ≤ 2 := by
    rw [show (2#64 : BitVec 64).toNat = 2 by decide] at hAdd23Lt hAdd23Ge
    by_cases h2 : rBV.toNat < 2
    · rw [hAdd23Lt h2]; decide
    · rw [hAdd23Ge (by omega)]
      simp only [List.length_map, List.length_cons, List.length_nil]
      exact Nat.le_refl _
  have hOff4 : (3#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseDstBV.toNat + 4 = (out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23).length := by
    intro h3
    rw [show (3#64 : BitVec 64).toNat = 3 by decide] at h3
    have ha := hAdd23Ge (by rw [show (2#64 : BitVec 64).toNat = 2 by decide]; omega)
    rw [ha, List.length_append, List.length_append, hPrefLen]
    simp only [List.length_map, List.length_cons, List.length_nil]; omega
  have hYs4 : (3#64 : BitVec 64).toNat ≤ rBV.toNat →
      1 ≤ (dbs.drop (8 * (sbs.length / 5) + 2 + add23.length)).length := by
    intro h3
    rw [show (3#64 : BitVec 64).toNat = 3 by decide, hrNat] at h3
    have ha := hAdd23Ge (by rw [show (2#64 : BitVec 64).toNat = 2 by decide, hrNat]; omega)
    rw [ha, List.length_drop]; simp only [List.length_map, List.length_cons, List.length_nil]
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
    rw [list_drop_add] at hm3
    simpa only [List.append_assoc] using hm3
  have hLenAdd4 : add4.length ≤ 1 := by
    rw [show (3#64 : BitVec 64).toNat = 3 by decide] at hAdd4Lt hAdd4Ge
    by_cases h3 : rBV.toNat < 3
    · rw [hAdd4Lt h3]; decide
    · rw [hAdd4Ge (by omega)]
      simp only [List.length_cons, List.length_nil]
      exact Nat.le_refl _
  have hOff5 : (4#64 : BitVec 64).toNat ≤ rBV.toNat →
      baseDstBV.toNat + 5 =
        (out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++ add23 ++ add4).length := by
    intro h4
    rw [show (4#64 : BitVec 64).toNat = 4 by decide] at h4
    have ha23 := hAdd23Ge (by rw [show (2#64 : BitVec 64).toNat = 2 by decide]; omega)
    have ha4 := hAdd4Ge (by rw [show (3#64 : BitVec 64).toNat = 3 by decide]; omega)
    rw [ha23, ha4, List.length_append, List.length_append, List.length_append, hPrefLen]
    simp only [List.length_map, List.length_cons, List.length_nil]; omega
  have hYs5 : (4#64 : BitVec 64).toNat ≤ rBV.toNat →
      2 ≤ (dbs.drop (8 * (sbs.length / 5) + 2 + add23.length + add4.length)).length := by
    intro h4
    rw [show (4#64 : BitVec 64).toNat = 4 by decide, hrNat] at h4
    have ha23 := hAdd23Ge (by rw [show (2#64 : BitVec 64).toNat = 2 by decide, hrNat]; omega)
    have ha4 := hAdd4Ge (by rw [show (3#64 : BitVec 64).toNat = 3 by decide, hrNat]; omega)
    have hrEq4 : sbs.length % 5 = 4 := by omega
    rw [ha23, ha4, List.length_drop]
    simp only [List.length_map, List.length_cons, List.length_nil]
    have _ := hMin.2.2.2 hrEq4
    omega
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
    rw [list_drop_add] at hm4
    simpa only [List.append_assoc] using hm4
  have hb0Eq : b0 = sbs[5 * (sbs.length / 5)]'(by omega) := hb0_drop (by omega)
  rcases (show sbs.length % 5 = 1 ∨ sbs.length % 5 = 2 ∨ sbs.length % 5 = 3 ∨
      sbs.length % 5 = 4 by omega) with hr | hr | hr | hr
  · have hrBV1 : rBV = 1#64 := BitVec.eq_of_toNat_eq (by rw [hrNat, hr]; decide)
    have hb1 : b1 = 0 := hb1Zero (by rw [hrNat, hr]; decide)
    have ha23 : add23 = [] := hAdd23Lt (by rw [hrNat, hr]; decide)
    have ha4 : add4 = [] := hAdd4Lt (by rw [hrNat, hr]; decide)
    have ha56 : add56 = [] := hAdd56Lt (by rw [hrNat, hr]; decide)
    rw [ha23, ha4, ha56] at hm4'
    have hDrop : sbs.drop (5 * (sbs.length / 5)) = [b0] := by
      rw [list_drop_eq_cons (5 * (sbs.length / 5)) sbs (by omega),
        List.drop_eq_nil_of_le (by omega), hb0Eq]
    have hTailOut : out = out.take (8 * (sbs.length / 5)) ++ [c0, c1] ++
        (if usePad then List.replicate (8 - 2) (61 : UInt8) else []) := by
      have hs' := hSplit
      rw [hDrop, show b32EncodeBytes isHex usePad [b0] =
          [c0, c1] ++ (if usePad then List.replicate (8 - 2) (61 : UInt8) else []) by
        dsimp only [b32EncodeBytes]
        cases usePad <;> simp only [c0, c1, hb1, List.replicate, ↓reduceIte, Bool.false_eq_true,
          List.append_nil, List.cons_append, List.nil_append, show (0 : UInt8).toNat = 0 by rfl,
          Nat.zero_div, Nat.add_zero]] at hs'
      simpa only [out, List.append_assoc] using hs'
    have hNeed : b32EncodedLenNat usePad sbs.length =
        8 * (sbs.length / 5) + (if usePad then 8 else 2) :=
      (b32EncodedLenNat_eq_tail usePad sbs.length).1 hr
    exact b32TailPad_wp isHex usePad rBV baseDstBV 2 rfl (by omega) hBD
      (by rw [hrBV1]; rfl) hTailOut hNeed hFit
      (by simpa only [List.length_cons, List.length_nil, Nat.add_zero, Nat.add_assoc,
        List.append_assoc, List.append_nil] using hm4') hPost
  · have hrBV2 : rBV = 2#64 := BitVec.eq_of_toNat_eq (by rw [hrNat, hr]; decide)
    have hb1 : b1 = sbs[5 * (sbs.length / 5) + 1]'(by omega) := by
      rw [hb1Idx (by rw [show (2#64 : BitVec 64).toNat = 2 by decide, hrNat, hr]; omega)]
      congr 1; rw [hBS, show (1#64 : BitVec 64).toNat = 1 by decide]
    have hb2 : b2 = 0 := hb2Zero (by rw [hrNat, hr]; decide)
    have ha23 : add23 = [c2, c3] := by
      simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec] using
        hAdd23Ge (by rw [hrNat, hr]; decide)
    have ha4 : add4 = [] := hAdd4Lt (by rw [hrNat, hr]; decide)
    have ha56 : add56 = [] := hAdd56Lt (by rw [hrNat, hr]; decide)
    rw [ha23, ha4, ha56] at hm4'
    have hDrop : sbs.drop (5 * (sbs.length / 5)) = [b0, b1] := by
      rw [list_drop_eq_cons (5 * (sbs.length / 5)) sbs (by omega),
        list_drop_eq_cons (5 * (sbs.length / 5) + 1) sbs (by omega),
        List.drop_eq_nil_of_le (by omega), hb0Eq, hb1]
    have hTailOut : out = out.take (8 * (sbs.length / 5)) ++ [c0, c1, c2, c3] ++
        (if usePad then List.replicate (8 - 4) (61 : UInt8) else []) := by
      have hs' := hSplit
      rw [hDrop, show b32EncodeBytes isHex usePad [b0, b1] =
          [c0, c1, c2, c3] ++ (if usePad then List.replicate (8 - 4) (61 : UInt8) else []) by
        dsimp only [b32EncodeBytes]
        cases usePad <;> simp only [c0, c1, c2, c3, hb2, List.replicate, ↓reduceIte,
          Bool.false_eq_true, List.append_nil, List.cons_append, List.nil_append,
          show (0 : UInt8).toNat = 0 by rfl, Nat.zero_div, Nat.add_zero]] at hs'
      simpa only [out, List.append_assoc] using hs'
    have hNeed : b32EncodedLenNat usePad sbs.length =
        8 * (sbs.length / 5) + (if usePad then 8 else 4) :=
      (b32EncodedLenNat_eq_tail usePad sbs.length).2.1 hr
    exact b32TailPad_wp isHex usePad rBV baseDstBV 4 rfl (by omega) hBD
      (by rw [hrBV2]; rfl) hTailOut hNeed hFit
      (by simpa only [List.length_cons, List.length_nil, Nat.add_zero, Nat.add_assoc,
        List.append_assoc, List.cons_append, List.nil_append] using hm4') hPost
  · have hrBV3 : rBV = 3#64 := BitVec.eq_of_toNat_eq (by rw [hrNat, hr]; decide)
    have hb1 : b1 = sbs[5 * (sbs.length / 5) + 1]'(by omega) := by
      rw [hb1Idx (by rw [show (2#64 : BitVec 64).toNat = 2 by decide, hrNat, hr]; omega)]
      congr 1; rw [hBS, show (1#64 : BitVec 64).toNat = 1 by decide]
    have hb2 : b2 = sbs[5 * (sbs.length / 5) + 2]'(by omega) := by
      rw [hb2Idx (by rw [show (3#64 : BitVec 64).toNat = 3 by decide, hrNat, hr]; omega)]
      congr 1; rw [hBS, show (2#64 : BitVec 64).toNat = 2 by decide]
    have hb3 : b3 = 0 := hb3Zero (by rw [hrNat, hr]; decide)
    have ha23 : add23 = [c2, c3] := by
      simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec] using
        hAdd23Ge (by rw [hrNat, hr]; decide)
    have ha4 : add4 = [c4] := by
      simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec] using
        hAdd4Ge (by rw [hrNat, hr]; decide)
    have ha56 : add56 = [] := hAdd56Lt (by rw [hrNat, hr]; decide)
    rw [ha23, ha4, ha56] at hm4'
    have hDrop : sbs.drop (5 * (sbs.length / 5)) = [b0, b1, b2] := by
      rw [list_drop_eq_cons (5 * (sbs.length / 5)) sbs (by omega),
        list_drop_eq_cons (5 * (sbs.length / 5) + 1) sbs (by omega),
        list_drop_eq_cons (5 * (sbs.length / 5) + 2) sbs (by omega),
        List.drop_eq_nil_of_le (by omega), hb0Eq, hb1, hb2]
    have hTailOut : out = out.take (8 * (sbs.length / 5)) ++ [c0, c1, c2, c3, c4] ++
        (if usePad then List.replicate (8 - 5) (61 : UInt8) else []) := by
      have hs' := hSplit
      rw [hDrop, show b32EncodeBytes isHex usePad [b0, b1, b2] =
          [c0, c1, c2, c3, c4] ++ (if usePad then List.replicate (8 - 5) (61 : UInt8) else []) by
        dsimp only [b32EncodeBytes]
        cases usePad <;> simp only [c0, c1, c2, c3, c4, hb3, List.replicate, ↓reduceIte,
          Bool.false_eq_true, List.append_nil, List.cons_append, List.nil_append,
          show (0 : UInt8).toNat = 0 by rfl, Nat.zero_div, Nat.add_zero]] at hs'
      simpa only [out, List.append_assoc] using hs'
    have hNeed : b32EncodedLenNat usePad sbs.length =
        8 * (sbs.length / 5) + (if usePad then 8 else 5) :=
      (b32EncodedLenNat_eq_tail usePad sbs.length).2.2.1 hr
    exact b32TailPad_wp isHex usePad rBV baseDstBV 5 rfl (by omega) hBD
      (by rw [hrBV3]; rfl) hTailOut hNeed hFit
      (by simpa only [List.length_cons, List.length_nil, Nat.add_zero, Nat.add_assoc,
        List.append_assoc, List.cons_append, List.nil_append] using hm4') hPost
  · have hrBV4 : rBV = 4#64 := BitVec.eq_of_toNat_eq (by rw [hrNat, hr]; decide)
    have hb1 : b1 = sbs[5 * (sbs.length / 5) + 1]'(by omega) := by
      rw [hb1Idx (by rw [show (2#64 : BitVec 64).toNat = 2 by decide, hrNat, hr]; omega)]
      congr 1; rw [hBS, show (1#64 : BitVec 64).toNat = 1 by decide]
    have hb2 : b2 = sbs[5 * (sbs.length / 5) + 2]'(by omega) := by
      rw [hb2Idx (by rw [show (3#64 : BitVec 64).toNat = 3 by decide, hrNat, hr]; omega)]
      congr 1; rw [hBS, show (2#64 : BitVec 64).toNat = 2 by decide]
    have hb3 : b3 = sbs[5 * (sbs.length / 5) + 3]'(by omega) := by
      rw [hb3Idx (by rw [show (4#64 : BitVec 64).toNat = 4 by decide, hrNat, hr]; omega)]
      congr 1; rw [hBS, show (3#64 : BitVec 64).toNat = 3 by decide]
    have ha23 : add23 = [c2, c3] := by
      simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec] using
        hAdd23Ge (by rw [hrNat, hr]; decide)
    have ha4 : add4 = [c4] := by
      simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec] using
        hAdd4Ge (by rw [hrNat, hr]; decide)
    have ha56 : add56 = [c5, c6] := by
      simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec] using
        hAdd56Ge (by rw [hrNat, hr]; decide)
    rw [ha23, ha4, ha56] at hm4'
    have hDrop : sbs.drop (5 * (sbs.length / 5)) = [b0, b1, b2, b3] := by
      rw [list_drop_eq_cons (5 * (sbs.length / 5)) sbs (by omega),
        list_drop_eq_cons (5 * (sbs.length / 5) + 1) sbs (by omega),
        list_drop_eq_cons (5 * (sbs.length / 5) + 2) sbs (by omega),
        list_drop_eq_cons (5 * (sbs.length / 5) + 3) sbs (by omega),
        List.drop_eq_nil_of_le (by omega), hb0Eq, hb1, hb2, hb3]
    have hTailOut : out = out.take (8 * (sbs.length / 5)) ++ [c0, c1, c2, c3, c4, c5, c6] ++
        (if usePad then List.replicate (8 - 7) (61 : UInt8) else []) := by
      have hs' := hSplit
      rw [hDrop, show b32EncodeBytes isHex usePad [b0, b1, b2, b3] =
          [c0, c1, c2, c3, c4, c5, c6] ++
            (if usePad then List.replicate (8 - 7) (61 : UInt8) else []) by
        dsimp only [b32EncodeBytes]
        cases usePad <;> simp only [c0, c1, c2, c3, c4, c5, c6, List.replicate, ↓reduceIte,
          Bool.false_eq_true, List.append_nil, List.cons_append, List.nil_append]] at hs'
      simpa only [out, List.append_assoc] using hs'
    have hNeed : b32EncodedLenNat usePad sbs.length =
        8 * (sbs.length / 5) + (if usePad then 8 else 7) :=
      (b32EncodedLenNat_eq_tail usePad sbs.length).2.2.2 hr
    exact b32TailPad_wp isHex usePad rBV baseDstBV 7 rfl (by omega) hBD
      (by rw [hrBV4]; rfl) hTailOut hNeed hFit
      (by simpa only [List.length_cons, List.length_nil, Nat.add_zero, Nat.add_assoc,
        List.append_assoc, List.cons_append, List.nil_append] using hm4') hPost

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
  change if dbs.length < b32EncodedLenNat usePad sbs.length then
      Q (ValTagged.inj Member.here.there ()) m
    else
      ∀ m', (sliceBytes dst (b32EncodeBytes isHex usePad sbs ++
          dbs.drop (b32EncodedLenNat usePad sbs.length)) ⋆
          (sliceBytes src sbs ⋆ R)) m' →
        Q (ValTagged.inj Member.here (BitVec.ofNat 64 (b32EncodedLenNat usePad sbs.length))) m'
    at hQ
  have hmSrc : (sliceBytes src sbs ⋆ (sliceBytes dst dbs ⋆ R)) m := by
    rw [sep_swap2]; exact hm
  have hSProps := sliceBytes_props_of_sep hmSrc
  have hDProps := sliceBytes_props_of_sep hm
  have hsLen : src.len.toNat = sbs.length := hSProps.2.1
  have hdLen : dst.len.toNat = dbs.length := hDProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hsLen ▸ src.len.isLt
  have hdLt : dbs.length < 2 ^ 64 := hdLen ▸ dst.len.isLt
  have hne5 : (5#64 : BitVec 64) ≠ 0#64 := by decide
  have hqNat : (src.len / 5#64).toNat = sbs.length / 5 := by
    rw [BitVec.toNat_udiv, show (5#64 : BitVec 64).toNat = 5 by decide, hsLen]
  have hrNat : (src.len % 5#64).toNat = sbs.length % 5 := by
    rw [BitVec.toNat_umod, show (5#64 : BitVec 64).toNat = 5 by decide, hsLen]
  unfold b32EncodeCore
  refine wp_let (wp_sliceLen (t := .u8) src m ?_)
  refine wp_let (wp_sliceLen (t := .u8) dst m ?_)
  refine wp_let (wp_divSize src.len 5#64 hne5 m ?_)
  refine wp_let (wp_remSize src.len 5#64 hne5 m ?_)
  refine wp_let (wp_bitFlag flags 2#8 m ?_)
  refine wp_let (wp_boolNot _ m (wp_cmpSize .lt _ _ m ?_))
  refine wp_let (wp_encOvf_edge usePad _ _ 0x1fffffffffffffff#64 0#64 m ?_)
  refine wp_let (wp_hOr_vars _ _ m ?_)
  refine wp_if (wp_var (t := .bool) _ m ?_)
  let qBV := src.len / 5#64
  let rBV := src.len % 5#64
  let qHiBV := !(decide (qBV.toNat < (0x2000000000000000#64 : BitVec 64).toNat))
  let qEdgeBV := usePad && ((qBV == 0x1fffffffffffffff#64) && (rBV != 0#64))
  have hEqEdge : qEdgeBV = true ↔
      (usePad = true ∧ sbs.length / 5 = 0x1fffffffffffffff ∧ sbs.length % 5 ≠ 0) := by
    simp only [qEdgeBV, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨hp, hq', hr'⟩
      refine ⟨hp, ?_, ?_⟩
      · have := congrArg BitVec.toNat hq'
        rw [hqNat, show (0x1fffffffffffffff#64 : BitVec 64).toNat = 0x1fffffffffffffff by decide]
          at this
        exact this
      · intro h0; apply hr'; apply BitVec.eq_of_toNat_eq
        simpa only [rBV, hrNat, BitVec.toNat_ofNat, show (0 : Nat) % 2 ^ 64 = 0 by decide] using h0
    · rintro ⟨hp, hq', hr'⟩
      refine ⟨hp, BitVec.eq_of_toNat_eq (by rw [hqNat, hq']; decide), fun h0 => ?_⟩
      apply hr'; have := congrArg BitVec.toNat h0
      simpa only [rBV, hrNat, BitVec.toNat_ofNat, show (0 : Nat) % 2 ^ 64 = 0 by decide] using this
  have hOvfIff : (qHiBV || qEdgeBV) = true ↔ 2 ^ 64 ≤ b32EncodedLenNat usePad sbs.length := by
    rw [Bool.or_eq_true, ← b32EncodedLen_ovf_iff usePad sbs.length]
    have hHi : qHiBV = true ↔ ¬(sbs.length / 5 < 0x2000000000000000) := by
      dsimp only [qHiBV, qBV]
      rw [hqNat, show (0x2000000000000000#64 : BitVec 64).toNat = 0x2000000000000000 by decide,
        Bool.not_eq_true', decide_eq_false_iff_not]
    rw [hHi, hEqEdge]
  constructor
  · intro hOvf
    have hGe64 : 2 ^ 64 ≤ b32EncodedLenNat usePad sbs.length := hOvfIff.mp hOvf
    have hShort : dbs.length < b32EncodedLenNat usePad sbs.length := by omega
    refine wp_mkTagged_const (ts := [.size, errTruncated]) Member.here.there () m ?_
    by_cases hc : dbs.length < b32EncodedLenNat usePad sbs.length
    · simp only [hc, ↓reduceIte] at hQ; exact hQ
    · exact absurd hShort hc
  · intro hNoOvf
    have hNeedLt : b32EncodedLenNat usePad sbs.length < 2 ^ 64 := by
      by_cases hGe : 2 ^ 64 ≤ b32EncodedLenNat usePad sbs.length
      · exfalso
        have ht : (qHiBV || qEdgeBV) = true := hOvfIff.mpr hGe
        have hNoOvf' : (qHiBV || qEdgeBV) = false := by
          rw [← hNoOvf]
          dsimp only [qHiBV, qEdgeBV, qBV, rBV, HareCmp.evalBits, BitVec.ult]
        rw [hNoOvf'] at ht
        cases ht
      · omega
    refine wp_let (b32EncodedLenCore_wp usePad src.len m _ _ _ ?_)
    let needBV := BitVec.ofNat 64 (b32EncodedLenNat usePad src.len.toNat)
    have hNeedNat : needBV.toNat = b32EncodedLenNat usePad sbs.length := by
      dsimp [needBV]; rw [hsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNeedLt]
    refine wp_if (wp_var_lt dst.len needBV m ?_)
    constructor
    · intro hShortBV
      have hShort : dbs.length < b32EncodedLenNat usePad sbs.length := by
        have h1 := of_decide_eq_true hShortBV
        simpa only [hdLen, hNeedNat] using h1
      refine wp_mkTagged_const (ts := [.size, errTruncated]) Member.here.there () m ?_
      by_cases hc : dbs.length < b32EncodedLenNat usePad sbs.length
      · simp only [hc, ↓reduceIte] at hQ; exact hQ
      · exact absurd hShort hc
    · intro hFitBV
      have hFit : b32EncodedLenNat usePad sbs.length ≤ dbs.length := by
        have h1 : ¬(dst.len.toNat < needBV.toNat) := decide_eq_false_iff_not.mp hFitBV
        omega
      by_cases hc : dbs.length < b32EncodedLenNat usePad sbs.length
      · exfalso; omega
      simp only [hc, ↓reduceIte] at hQ
      have hDiv5 := Nat.div_add_mod sbs.length 5
      have hqMul8 : 8 * (sbs.length / 5) ≤ b32EncodedLenNat usePad sbs.length :=
        b32EncodedLenNat_ge_mul usePad sbs.length
      dsimp only [Expr.forWhile]
      conv => whnf
      intro Inv hInd
      let out := b32EncodeBytes isHex usePad sbs
      let I : BitVec 64 → _root_.Mem 64 → Prop := fun k m' =>
        k.toNat ≤ sbs.length / 5 ∧
        (sliceBytes dst (out.take (8 * k.toNat) ++ dbs.drop (8 * k.toNat)) ⋆
          (sliceBytes src sbs ⋆ R)) m'
      let μ : BitVec 64 → _root_.Mem 64 → Nat := fun k _ => sbs.length / 5 - k.toNat
      have hBase : I 0#64 m :=
        ⟨Nat.zero_le _, by simpa only [out, BitVec.toNat_zero, Nat.mul_zero, List.take_zero,
          List.nil_append, List.drop_zero] using hm⟩
      refine loop_inv_of_measure I μ Inv (fun k m' ⟨hkLe, hm'⟩ hRec => ?_) hBase
      apply hInd k m'
      refine wp_if (wp_var_lt k qBV m' ?_)
      constructor
      · intro hLtBV
        have hkLt : k.toNat < sbs.length / 5 := by
          simpa only [qBV, hqNat] using of_decide_eq_true hLtBV
        have hm'Src : (sliceBytes src sbs ⋆
            (sliceBytes dst (out.take (8 * k.toNat) ++ dbs.drop (8 * k.toNat)) ⋆ R)) m' := by
          rw [sep_swap2]; exact hm'
        refine wp_let (wp_shlAdd k 2#32 (by decide) m' ?_)
        refine wp_let (wp_shlConst k 3#32 (by decide) m' ?_)
        let siBV := (k <<< (2#32).toNat) + k
        let diBV := k <<< (3#32).toNat
        have hsiNat : siBV.toNat = 5 * k.toNat := bv64_mul5_toNat k (by omega)
        have hdiNat : diBV.toNat = 8 * k.toNat := bv64_mul8_toNat k (by omega)
        have hi0 : siBV.toNat < sbs.length := by omega
        have hi1 : siBV.toNat + (1#64 : BitVec 64).toNat < sbs.length := by
          rw [show (1#64 : BitVec 64).toNat = 1 by decide]; omega
        have hi2 : siBV.toNat + (2#64 : BitVec 64).toNat < sbs.length := by
          rw [show (2#64 : BitVec 64).toNat = 2 by decide]; omega
        have hi3 : siBV.toNat + (3#64 : BitVec 64).toNat < sbs.length := by
          rw [show (3#64 : BitVec 64).toNat = 3 by decide]; omega
        have hi4 : siBV.toNat + (4#64 : BitVec 64).toNat < sbs.length := by
          rw [show (4#64 : BitVec 64).toNat = 4 by decide]; omega
        refine wp_let (wp_sliceIndex_var siBV hi0 hm'Src ?_)
        refine wp_let (wp_sliceIndex_off siBV 1#64 hi1 hm'Src ?_)
        refine wp_let (wp_sliceIndex_off siBV 2#64 hi2 hm'Src ?_)
        refine wp_let (wp_sliceIndex_off siBV 3#64 hi3 hm'Src ?_)
        refine wp_let (wp_sliceIndex_off siBV 4#64 hi4 hm'Src ?_)
        let b0 := sbs[siBV.toNat]'hi0
        let b1 := sbs[siBV.toNat + (1#64 : BitVec 64).toNat]'hi1
        let b2 := sbs[siBV.toNat + (2#64 : BitVec 64).toNat]'hi2
        let b3 := sbs[siBV.toNat + (3#64 : BitVec 64).toNat]'hi3
        let b4 := sbs[siBV.toNat + (4#64 : BitVec 64).toNat]'hi4
        refine wp_let (u8ShrAndExpr_wp b0.toBitVec 3#32 31#8 (by decide) m' ?_)
        refine wp_let (u8Pack2Expr_wp b0.toBitVec 7#8 2#32 b1.toBitVec 6#32 (by decide) (by decide)
          m' ?_)
        refine wp_let (u8ShrAndExpr_wp b1.toBitVec 1#32 31#8 (by decide) m' ?_)
        refine wp_let (u8Pack2Expr_wp b1.toBitVec 1#8 4#32 b2.toBitVec 4#32 (by decide) (by decide)
          m' ?_)
        refine wp_let (u8Pack2Expr_wp b2.toBitVec 15#8 1#32 b3.toBitVec 7#32 (by decide) (by decide)
          m' ?_)
        refine wp_let (u8ShrAndExpr_wp b3.toBitVec 2#32 31#8 (by decide) m' ?_)
        refine wp_let (u8Pack2Expr_wp b3.toBitVec 3#8 3#32 b4.toBitVec 5#32 (by decide) (by decide)
          m' ?_)
        refine wp_let (u8ShrAndExpr_wp b4.toBitVec 0#32 31#8 (by decide) m' ?_)
        have hd0 := b32Enc_d0 b0
        have hd1 := b32Enc_d1 b0 b1
        have hd2 := b32Enc_d2 b1
        have hd3 := b32Enc_d3 b1 b2
        have hd4 := b32Enc_d4 b2 b3
        have hd5 := b32Enc_d5 b3
        have hd6 := b32Enc_d6 b3 b4
        have hd7 := b32Enc_d7 b4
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
        rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
        refine wp_seq.mpr ?_
        have hPrefLen : (out.take (8 * k.toNat)).length = 8 * k.toNat :=
          b32EncodeBytes_take_le isHex usePad sbs k.toNat hkLe
        have hYsLen : 8 ≤ (dbs.drop (8 * k.toNat)).length := by
          rw [List.length_drop]; omega
        have hTotLt :
            (out.take (8 * k.toNat)).length + (dbs.drop (8 * k.toNat)).length < 2 ^ 64 := by
          rw [hPrefLen, List.length_drop]; omega
        refine storeSeqExpr_wp
          [c0.toBitVec, c1.toBitVec, c2.toBitVec, c3.toBitVec,
           c4.toBitVec, c5.toBitVec, c6.toBitVec, c7.toBitVec]
          0 (out.take (8 * k.toNat)) (dbs.drop (8 * k.toNat)) diBV m'
          (by rw [hdiNat, hPrefLen, Nat.add_zero]) hYsLen hTotLt hm' ?_
        intro m'' hm''
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add]
          change (k.toNat + (1#64 : BitVec 64).toNat) % 2 ^ 64 = _
          rw [show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
        have hChunk := b32EncodeBytes_chunk isHex usePad k.toNat sbs (by omega)
        have hbEq0 : b0 = sbs[5 * k.toNat]'(by omega) := by dsimp only [b0]; congr 1
        have hbEq1 : b1 = sbs[5 * k.toNat + 1]'(by omega) := by
          dsimp only [b1]; congr 1; rw [hsiNat, show (1#64 : BitVec 64).toNat = 1 by decide]
        have hbEq2 : b2 = sbs[5 * k.toNat + 2]'(by omega) := by
          dsimp only [b2]; congr 1; rw [hsiNat, show (2#64 : BitVec 64).toNat = 2 by decide]
        have hbEq3 : b3 = sbs[5 * k.toNat + 3]'(by omega) := by
          dsimp only [b3]; congr 1; rw [hsiNat, show (3#64 : BitVec 64).toNat = 3 by decide]
        have hbEq4 : b4 = sbs[5 * k.toNat + 4]'(by omega) := by
          dsimp only [b4]; congr 1; rw [hsiNat, show (4#64 : BitVec 64).toNat = 4 by decide]
        have hm''Clean : (sliceBytes dst (out.take (8 * (k + 1#64).toNat) ++
            dbs.drop (8 * (k + 1#64).toNat)) ⋆ (sliceBytes src sbs ⋆ R)) m'' := by
          have hDrop8 : (dbs.drop (8 * k.toNat)).drop 8 = dbs.drop (8 * (k + 1#64).toNat) := by
            rw [list_drop_add, hk1, Nat.mul_add, Nat.mul_one]
          have hPrefEq : out.take (8 * k.toNat) ++
              [c0.toBitVec, c1.toBitVec, c2.toBitVec, c3.toBitVec,
               c4.toBitVec, c5.toBitVec, c6.toBitVec, c7.toBitVec].map UInt8.ofBitVec =
              out.take (8 * (k + 1#64).toNat) := by
            rw [hk1]
            simpa only [out, c0, c1, c2, c3, c4, c5, c6, c7,
              hbEq0, hbEq1, hbEq2, hbEq3, hbEq4, List.map_cons, List.map_nil,
              UInt8.ofBitVec_toBitVec] using hChunk.symm
          change (sliceBytes dst ((out.take (8 * k.toNat) ++
            [c0.toBitVec, c1.toBitVec, c2.toBitVec, c3.toBitVec,
             c4.toBitVec, c5.toBitVec, c6.toBitVec, c7.toBitVec].map UInt8.ofBitVec) ++
            (dbs.drop (8 * k.toNat)).drop 8) ⋆ (sliceBytes src sbs ⋆ R)) m'' at hm''
          rw [hDrop8, hPrefEq] at hm''
          exact hm''
        dsimp only [Expr.Wp]
        exact hRec (k + 1#64) m'' ⟨by rw [hk1]; omega, hm''Clean⟩
          (by dsimp only [μ]; rw [hk1]; omega)
      · intro hGeBV
        have hkGe : sbs.length / 5 ≤ k.toNat := by
          have h1 : ¬(k.toNat < qBV.toNat) := decide_eq_false_iff_not.mp hGeBV
          rw [hqNat] at h1; omega
        have hkEq : k.toNat = sbs.length / 5 := by omega
        rw [hkEq] at hm'
        dsimp only [Expr.Wp]
        refine wp_shlAdd_cont qBV 2#32 (by decide) ?_
        refine wp_shlConst_cont qBV 3#32 (by decide) ?_
        dsimp only [unwind, List.length_nil, Nat.sub_zero]
        let baseSrcBV := (qBV <<< (2#32).toNat) + qBV
        let baseDstBV := qBV <<< (3#32).toNat
        have hBSNat : baseSrcBV.toNat = 5 * (sbs.length / 5) := by
          rw [bv64_mul5_toNat qBV (by rw [hqNat]; omega), hqNat]
        have hBDNat : baseDstBV.toNat = 8 * (sbs.length / 5) := by
          rw [bv64_mul8_toNat qBV (by rw [hqNat]; omega), hqNat]
        refine wp_seq.mpr ?_
        refine wp_if (wp_cmpSize .eq rBV 0#64 m' ?_)
        constructor
        · intro hr0BV
          have hr0 : sbs.length % 5 = 0 := by
            have := congrArg BitVec.toNat (of_decide_eq_true hr0BV)
            simpa only [rBV, hrNat, BitVec.toNat_ofNat,
              show (0 : Nat) % 2 ^ 64 = 0 by decide] using this
          refine wp_const (t := .void) () m' ?_
          refine wp_mkTagged_var (t := .size) (ts := [.size, errTruncated]) Member.here needBV m' ?_
          have hSplit := b32EncodeBytes_split isHex usePad sbs
          have hDropNil : sbs.drop (5 * (sbs.length / 5)) = [] :=
            List.drop_eq_nil_of_le (by omega)
          have hOutEq : out.take (8 * (sbs.length / 5)) = out := by
            rw [hDropNil, show b32EncodeBytes isHex usePad [] = [] by rfl] at hSplit
            simpa only [out, List.append_nil] using hSplit.symm
          have hNeedEq : b32EncodedLenNat usePad sbs.length = 8 * (sbs.length / 5) :=
            b32EncodedLenNat_eq_0 usePad hr0
          rw [hOutEq, ← hNeedEq] at hm'
          have hNeedV : needBV = BitVec.ofNat 64 (b32EncodedLenNat usePad sbs.length) := by
            dsimp [needBV]; rw [hsLen]
          rw [← hNeedV] at hQ
          exact hQ m' hm'
        · intro hrNzBV
          have hrNz : sbs.length % 5 ≠ 0 := by
            intro h0; apply decide_eq_false_iff_not.mp hrNzBV
            apply BitVec.eq_of_toNat_eq
            simpa only [rBV, hrNat, BitVec.toNat_ofNat,
              show (0 : Nat) % 2 ^ 64 = 0 by decide] using h0
          refine b32EncodeTail_wp flags hEncSpec rBV baseSrcBV baseDstBV hrNat hrNz hBSNat hBDNat
            hFit hdLt hm' ?_
          intro mFinal hmFinal
          refine wp_mkTagged_var (t := .size) (ts := [.size, errTruncated])
            Member.here needBV mFinal ?_
          have hNeedV : needBV = BitVec.ofNat 64 (b32EncodedLenNat usePad sbs.length) := by
            dsimp [needBV]; rw [hsLen]
          rw [← hNeedV] at hQ
          exact hQ mFinal hmFinal

/-! ### Decode Pure Helpers & Cores (`5` GPR arguments: `dst`, `src`, `flags`) -/


end LeanQbe.T.Frontend.Hare.Std
