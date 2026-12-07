/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ProofKit
import Kraken.Separation

/-!
# WP Soundness Proofs for `BigInt` Add / Sub / Mul (`Proofs/BigIntAddMul.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
`bi_add_core`, `bi_add`, `bi_sub`, `bi_mul`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open scoped LeanQbe.T.FC

/-! ## Private Arithmetic, BitVec & Scratch-Join Helpers -/

private theorem bv64_ptr_mul8 (p : BitVec 64) {k : Nat} (hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (8 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ptr_add_mul8 (p : BitVec 64) {k1 k2 : Nat}
    (h1 : k1 < 2 ^ 58) (h2 : k2 < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k1) + BitVec.ofNat 64 k2 * 8#64 =
      p + BitVec.ofNat 64 (8 * (k1 + k2)) := by
  rw [bv64_ptr_mul8 _ h2, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_hdr_and1 {n neg : Nat} (hn : n < biMaxLimbs) (hneg : neg = 0 ∨ neg = 1) :
    (BitVec.ofNat 64 (2 * n + neg) &&& 1#64) = BitVec.ofNat 64 neg := by
  unfold biMaxLimbs at hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : (2 * n + neg) &&& 1 = (2 * n + neg) % 2 := by
    simp [Nat.and_two_pow_sub_one_eq_mod (2 * n + neg) 1]
  rw [h1]; omega

private theorem bv64_inline_both {st : PoolState} {a b : BitVec 64} {za zb : Int}
    (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (hodd : ((a &&& b) &&& 1#64) ≠ 0#64) :
    isInlineInt za ∧ isInlineInt zb := by
  have ha1 : (a &&& 1#64) ≠ 0#64 := by
    intro h; apply hodd
    rw [BitVec.and_assoc, BitVec.and_comm b 1#64, ← BitVec.and_assoc, h, BitVec.zero_and]
  have hb1 : (b &&& 1#64) ≠ 0#64 := by
    intro h; apply hodd
    rw [BitVec.and_assoc, h, BitVec.and_zero]
  exact ⟨(BigInt.Denotes.inline_iff hda).mp ha1, (BigInt.Denotes.inline_iff hdb).mp hb1⟩

private theorem bi_sign_bit_xor {z : Int} (hz : z ≠ 0) {flipB : BitVec 64}
    (hf : flipB = 0#64 ∨ flipB = 1#64) :
    let z' := if flipB = 0#64 then z else -z
    ((if z < 0 then 1#64 else 0#64) ^^^ flipB) = (if z' < 0 then 1#64 else 0#64) := by
  dsimp only
  rcases hf with rfl | rfl
  · simp only [↓reduceIte]; split <;> decide
  · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]
    by_cases h : z < 0
    · have h2 : ¬ (-z < 0) := by omega
      simp only [h, h2, ↓reduceIte]; decide
    · have h2 : -z < 0 := by omega
      simp only [h, h2, ↓reduceIte]; decide

private theorem bi_add_same_sign_eq (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) = (if zb' < 0 then 1#64 else 0#64)) :
    (if (if za < 0 then 1#64 else 0#64) = 0#64 then
        ((za.natAbs + zb'.natAbs : Nat) : Int)
      else -((za.natAbs + zb'.natAbs : Nat) : Int)) = za + zb' := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;>
    simp only [ha, hb, ↓reduceIte] at hs ⊢
  · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]; omega
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · omega

private theorem bi_add_opp_sign_eq_zero (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (heq : za.natAbs = zb'.natAbs) : za + zb' = 0 := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;>
    simp only [ha, hb, ↓reduceIte] at hs
  · exact absurd rfl hs
  · omega
  · omega
  · exact absurd rfl hs

private theorem bi_add_opp_sign_gt_eq (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (hgt : zb'.natAbs < za.natAbs) :
    (if (if za < 0 then 1#64 else 0#64) = 0#64 then
        ((za.natAbs - zb'.natAbs : Nat) : Int)
      else -((za.natAbs - zb'.natAbs : Nat) : Int)) = za + zb' := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;>
    simp only [ha, hb, ↓reduceIte] at hs ⊢
  · exact absurd rfl hs
  · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]; omega
  · omega
  · exact absurd rfl hs

private theorem bi_add_opp_sign_lt_eq (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (hlt : za.natAbs < zb'.natAbs) :
    (if (if zb' < 0 then 1#64 else 0#64) = 0#64 then
        ((zb'.natAbs - za.natAbs : Nat) : Int)
      else -((zb'.natAbs - za.natAbs : Nat) : Int)) = za + zb' := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;>
    simp only [ha, hb, ↓reduceIte] at hs ⊢
  · exact absurd rfl hs
  · omega
  · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]; omega
  · exact absurd rfl hs

private theorem bi_mul_sign_mag {za zb : Int} (ha0 : za ≠ 0) (hb0 : zb ≠ 0) :
    let rneg := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    (rneg = 0#64 ∨ rneg = 1#64) ∧
    rneg = (if za * zb < 0 then 1#64 else 0#64) ∧
    (if rneg = 0#64 then ((za.natAbs * zb.natAbs : Nat) : Int)
     else -((za.natAbs * zb.natAbs : Nat) : Int)) = za * zb := by
  dsimp only
  by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;> simp only [ha, hb, ↓reduceIte]
  · have hm : ¬ (za * zb < 0) := by
      have : 0 < (-za) * (-zb) := Int.mul_pos (by omega) (by omega)
      rw [Int.neg_mul_neg] at this; omega
    have hmul : ((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [Int.natCast_mul]
      have h1 : (za.natAbs : Int) = -za := by omega
      have h2 : (zb.natAbs : Int) = -zb := by omega
      rw [h1, h2, Int.neg_mul_neg]
    have hx : (1#64 ^^^ 1#64) = 0#64 := by decide
    rw [hx]; simp only [hm, ↓reduceIte]
    exact ⟨by simp, by simp, hmul⟩
  · have hm : za * zb < 0 := by
      have : 0 < (-za) * zb := Int.mul_pos (by omega) (by omega)
      rw [Int.neg_mul] at this; omega
    have hmul : -((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [Int.natCast_mul]
      have h1 : (za.natAbs : Int) = -za := by omega
      have h2 : (zb.natAbs : Int) = zb := by omega
      rw [h1, h2, Int.neg_mul, Int.neg_neg]
    have hx : (1#64 ^^^ 0#64) = 1#64 := by decide
    rw [hx]; simp only [hm, ↓reduceIte, show (1#64 = 0#64) = False from by decide]
    exact ⟨by simp, by simp, hmul⟩
  · have hm : za * zb < 0 := by
      have : 0 < za * (-zb) := Int.mul_pos (by omega) (by omega)
      rw [Int.mul_neg] at this; omega
    have hmul : -((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [Int.natCast_mul]
      have h1 : (za.natAbs : Int) = za := by omega
      have h2 : (zb.natAbs : Int) = -zb := by omega
      rw [h1, h2, Int.mul_neg, Int.neg_neg]
    have hx : (0#64 ^^^ 1#64) = 1#64 := by decide
    rw [hx]; simp only [hm, ↓reduceIte, show (1#64 = 0#64) = False from by decide]
    exact ⟨by simp, by simp, hmul⟩
  · have hm : ¬ (za * zb < 0) := by
      have : 0 < za * zb := Int.mul_pos (by omega) (by omega)
      omega
    have hmul : ((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [Int.natCast_mul]
      have h1 : (za.natAbs : Int) = za := by omega
      have h2 : (zb.natAbs : Int) = zb := by omega
      rw [h1, h2]
    have hx : (0#64 ^^^ 0#64) = 0#64 := by decide
    rw [hx]; simp only [hm, ↓reduceIte]
    exact ⟨by simp, by simp, hmul⟩

private theorem bv64_inline_mag {z : Int} (hi : isInlineInt z) :
    let a := encodeInline z
    let ua := (a >>> 1#64) ||| (a &&& biSignBit)
    a >>> 63#64 = (if z < 0 then 1#64 else 0#64) ∧
    (if z < 0 then 0#64 - ua else ua).toNat = z.natAbs := by
  dsimp only
  have hsh := encodeInline_shr63 hi
  have hmag := encodeInline_mag hi
  dsimp only at hmag
  refine ⟨hsh, ?_⟩
  rw [hmag, BitVec.toNat_ofNat]
  unfold isInlineInt at hi
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem biLimbs_eq_two_of_hi_ne {z : Int} {lo hi : BitVec 64}
    (hhi : hi ≠ 0#64) (hmag : lo.toNat + 2 ^ 64 * hi.toNat = z.natAbs) :
    ¬ isInlineInt z ∧ biLimbs z = 2 := by
  have hhiPos : 0 < hi.toNat := by
    by_cases h0 : hi.toNat = 0
    · exfalso; exact hhi (BitVec.eq_of_toNat_eq h0)
    · omega
  have hhiLt : hi.toNat < 2 ^ 64 := hi.isLt
  have hloLt : lo.toNat < 2 ^ 64 := lo.isLt
  have hge : 2 ^ 64 ≤ z.natAbs := by omega
  have hlt : z.natAbs < 2 ^ 128 := by
    have h1 : 2 ^ 64 * hi.toNat ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 := by decide
    omega
  constructor
  · unfold isInlineInt; omega
  · unfold biLimbs limbLenNat
    have hnz : z.natAbs ≠ 0 := by omega
    simp only [hnz, ↓reduceIte]
    have hlog1 : 64 ≤ z.natAbs.log2 := (Nat.le_log2 hnz).mpr hge
    have hlog2 : z.natAbs.log2 < 128 := (Nat.log2_lt hnz).mpr hlt
    omega

private theorem bv64_four_or_bit {rneg : BitVec 64} (hr : rneg = 0#64 ∨ rneg = 1#64) :
    (4#64 ||| rneg) = BitVec.ofNat 64 (4 + rneg.toNat) := by
  rcases hr with rfl | rfl <;> decide

private theorem bv64_handle_of_idx {len : Nat} (hlen : len < 2 ^ 58) :
    let h := (BitVec.ofNat 64 len + 1#64) <<< (1 : Nat)
    h = BitVec.ofNat 64 (2 * (len + 1)) ∧
    h ≠ 0#64 ∧
    (h &&& 1#64) = 0#64 ∧
    (h >>> (1 : Nat)).toNat - 1 = len := by
  dsimp only
  have heq : (BitVec.ofNat 64 len + 1#64) <<< (1 : Nat) = BitVec.ofNat 64 (2 * (len + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat (heq.symm.trans h0)
    rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rw [heq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h1 : (2 * (len + 1)) &&& 1 = (2 * (len + 1)) % 2 := by
      simp [Nat.and_two_pow_sub_one_eq_mod (2 * (len + 1)) 1]
    rw [h1]; omega
  · rw [heq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]; omega

private theorem list_getD_eq_getElem {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (d : α) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem wp_pack_join4 {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool : BitVec 64} {st : PoolState} {neg : BitVec 64}
    {aBuf bBuf outBuf rest : List (BitVec 64)} {k1 k2 k3 tn lenBound : Nat}
    {z : Int} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64)
    (haLen : aBuf.length = k1) (hbLen : bBuf.length = k2) (hoLen : outBuf.length = k3)
    (hscrLen : k1 + k2 + k3 + rest.length = st.scratch.length)
    (htnLe : tn ≤ k3) (htnLt : tn < 2 ^ 64)
    (hval : limbsVal (outBuf.take tn) = z.natAbs)
    (hzSign : (if neg = 0#64 then (z.natAbs : Int) else -(z.natAbs : Int)) = z)
    (hmax : biLimbs z < biMaxLimbs)
    (hfree : biLimbs z + 1 ≤ st.freeLimbs)
    (hbound : biLimbs z + 1 ≤ lenBound)
    (hm : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * k1)) bBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2))) outBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) rest ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + lenBound →
      res ≠ 0#64 → BigInt.Denotes st' res z →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
      (Arg.var pool, Arg.var neg,
       Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2))),
       Arg.var (BitVec.ofNat 64 tn), PUnit.unit)
      (fun r => .ret (Arg.var r.1, PUnit.unit))) m := by
  have htnBv : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt]
  have hvEq : limbsVal (outBuf.take (BitVec.ofNat 64 tn).toNat) = z.natAbs := by
    rw [htnBv]; exact hval
  refine wp_call_spec hPack ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, outBuf,
    array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * k1)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) rest ⋆ R,
    hwf, hneg, by rw [htnBv]; omega,
    by rw [hvEq, hzSign]; exact hmax,
    by rw [hvEq, hzSign]; exact hfree,
    by framecalc using hm, ?_⟩
  dsimp only
  intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
  rw [hvEq, hzSign] at hlen' hden'
  let scr' := aBuf ++ bBuf ++ outBuf ++ rest
  have hscr'Len : scr'.length = st.scratch.length := by
    simp only [scr', List.length_append, haLen, hbLen, hoLen]; exact hscrLen
  let st'' : PoolState := { st' with scratch := scr' }
  have hwf'' : st''.Wf := ⟨hwf'.1, hwf'.2.1, by dsimp [st'']; rw [hscr'Len]; exact hwf.2.2⟩
  have hExt'' : st.Extends st'' :=
    ⟨hExt.1, hExt.2.1, hExt.2.2.1, by dsimp [st'']; exact hscr'Len,
     hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
  have hden'' : BigInt.Denotes st'' res z :=
    BigInt.Denotes.mono (st := st') (st' := st'')
      ⟨rfl, rfl, rfl, by dsimp [st'']; rw [hscr'Len, hscrEq],
       Nat.le_refl _, rfl⟩ hden'
  dsimp only [wp]
  refine hQ res st'' m' hwf'' hExt'' (by dsimp [st'']; omega) hne' hden'' ?_
  unfold BiPool.LimbsAt at hm'
  unfold BiPool.At BiPool.LimbsAt
  dsimp only [st'']
  rw [hExt.2.1, hExt.2.2.2.1] at hm'
  rw [hExt.2.1, hscr'Len]
  have hjn := array64_join4 st.scratchPtr aBuf bBuf outBuf rest k1 k2 k3 haLen hbLen hoLen
  rw [← hjn]; framecalc using hm'

private theorem bi_mul_inline_2limb_denotes {st : PoolState} {rneg lo hi : BitVec 64} {z : Int}
    (hwf : st.Wf) (hfree : 3 ≤ st.limbs.length - st.len)
    (hrBit : rneg = 0#64 ∨ rneg = 1#64)
    (hrSgn : rneg = if z < 0 then 1#64 else 0#64)
    (hhiNe : hi ≠ 0#64)
    (hmulEq : lo.toNat + 2 ^ 64 * hi.toNat = z.natAbs) :
    let limbs' := ((st.limbs.set st.len (4#64 ||| rneg)).set (st.len + 1) lo).set (st.len + 2) hi
    let st' : PoolState := { st with len := st.len + 3, limbs := limbs' }
    let res := (BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)
    st'.Wf ∧ st.Extends st' ∧ res ≠ 0#64 ∧ BigInt.Denotes st' res z := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  dsimp only
  let limbs' := ((st.limbs.set st.len (4#64 ||| rneg)).set (st.len + 1) lo).set (st.len + 2) hi
  let st' : PoolState := { st with len := st.len + 3, limbs := limbs' }
  have hlimbs'Len : limbs'.length = st.limbs.length := by simp [limbs']
  have hwf' : st'.Wf := ⟨by dsimp [st']; omega, by dsimp [st']; omega, hwf3⟩
  have hExt : st.Extends st' := by
    refine ⟨rfl, rfl, hlimbs'Len, rfl, by dsimp [st']; omega, ?_⟩
    dsimp only [st', limbs']
    rw [pool_set_extends_take (by omega), pool_set_extends_take (by omega),
      pool_set_extends_take (by omega)]
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (len := st.len) (by omega)
  have ⟨hni, hlim2⟩ := biLimbs_eq_two_of_hi_ne hhiNe hmulEq
  refine ⟨hwf', hExt, hresNe, Or.inr ⟨hni, hresNe, hresEv,
    by dsimp [st']; rw [hresIdx, hlim2]; omega,
    by rw [hlim2]; omega,
    by rw [hlim2]; unfold biMaxLimbs; omega,
    by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩⟩
  · dsimp only [st']
    rw [hresIdx, hlim2, list_getD_eq_getElem limbs' (by omega) 0#64]
    have hg : limbs'[st.len]'(by omega) = 4#64 ||| rneg := by
      simp only [limbs']
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
    rw [hg, bv64_four_or_bit hrBit, hrSgn]
    by_cases h : z < 0
    · simp only [h, ↓reduceIte]; decide
    · simp only [h, ↓reduceIte]; decide
  · dsimp only [st']
    rw [hresIdx, hlim2]
    have hg1 : limbs'[st.len + 1]'(by omega) = lo := by
      simp only [limbs']; rw [List.getElem_set_ne (by omega), List.getElem_set_self]
    have hg2 : limbs'[st.len + 2]'(by omega) = hi := by
      simp only [limbs', List.getElem_set_self]
    have hsl : (limbs'.drop (st.len + 1)).take 2 = [lo, hi] := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, hlimbs'Len]; omega
      · intro i h1 _
        rw [List.getElem_take, List.getElem_drop]
        match i with
        | 0 => simpa using hg1
        | 1 => simpa [Nat.add_assoc] using hg2
        | i + 2 => simp at h1; omega
    rw [hsl, limbsVal, limbsVal, limbsVal, Nat.mul_zero, Nat.add_zero]
    exact hmulEq
  · dsimp only [st']
    rw [hresIdx, hlim2, list_getD_eq_getElem limbs' (by omega) 0#64]
    have hg2 : limbs'[st.len + 2]'(by omega) = hi := by
      simp only [limbs', List.getElem_set_self]
    rw [hg2]; exact hhiNe

private theorem cmpResult64_eq_zero {a b : Nat} (h : cmpResult64 a b = 0#64) : a = b := by
  unfold cmpResult64 at h
  by_cases h1 : a < b
  · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
  · by_cases h2 : a > b
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (by decide)
    · omega

private theorem cmpResult64_sgt_zero {a b : Nat}
    (h : BitVec.slt 0#64 (cmpResult64 a b) = true) : b < a := by
  unfold cmpResult64 at h
  by_cases h1 : a < b
  · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
  · by_cases h2 : a > b
    · omega
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (by decide)

private theorem cmpResult64_sle_zero {a b : Nat}
    (hne : cmpResult64 a b ≠ 0#64) (hle : ¬ BitVec.slt 0#64 (cmpResult64 a b) = true) : a < b := by
  unfold cmpResult64 at hne hle
  by_cases h1 : a < b
  · exact h1
  · by_cases h2 : a > b
    · simp only [h1, h2, ↓reduceIte] at hle; exact absurd (by decide) hle
    · simp only [h1, h2, ↓reduceIte] at hne; exact absurd rfl hne

private theorem bi_add_core_opp_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool : BitVec 64} {st : PoolState} {za zb zb' resZ : Int}
    {aneg bneg : BitVec 64}
    {aBuf bBuf s3 s4 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : max (biLimbs za) (biLimbs zb) + 2 ≤ st.limbs.length - st.len)
    (haLen : aBuf.length = biLimbs za) (hbLen : bBuf.length = biLimbs zb)
    (hs3Len : s3.length = max (biLimbs za) (biLimbs zb) + 1)
    (hs4Len : biLimbs za + biLimbs zb + (max (biLimbs za) (biLimbs zb) + 1) + s4.length =
      st.scratch.length)
    (haVal : limbsVal (aBuf.take (biLimbs za)) = za.natAbs)
    (hbVal : limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs)
    (hzb'Abs : zb'.natAbs = zb.natAbs)
    (hresZEq : resZ = za + zb')
    (hresLimbs : biLimbs resZ ≤ max (biLimbs za) (biLimbs zb) + 1)
    (hresMax : biLimbs resZ < biMaxLimbs)
    (hanegDef : aneg = if za < 0 then 1#64 else 0#64)
    (hbnegDef : bneg = if zb' < 0 then 1#64 else 0#64)
    (hdiff : aneg ≠ bneg)
    (hm3 : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) bBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64
          (8 * (biLimbs za + biLimbs zb + (max (biLimbs za) (biLimbs zb) + 1)))) s4 ⋆ R) m3)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + max (biLimbs za) (biLimbs zb) + 2 →
      res ≠ 0#64 → BigInt.Denotes st' res resZ →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za
    let nb := biLimbs zb
    let pB := st.scratchPtr + BitVec.ofNat 64 (8 * na)
    let pO := st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
      (Arg.var st.scratchPtr, Arg.var (BitVec.ofNat 64 na), Arg.var pB,
       Arg.var (BitVec.ofNat 64 nb), PUnit.unit) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, PUnit.unit)) fun p_5 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
        (Arg.var p_4.fst, Arg.var p_5.fst, PUnit.unit)) fun p_6 =>
      Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 1, PUnit.unit))
        (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, PUnit.unit)) fun p_7 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt (Ty.bits 64) Ty.bool rfl)
          (Arg.var p_4.fst, Arg.var p_7.fst, PUnit.unit)) fun p_8 =>
        Expr.jnz (Arg.var p_8.fst)
          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
            (Arg.var st.scratchPtr, Arg.var (BitVec.ofNat 64 na), Arg.var pB,
             Arg.var (BitVec.ofNat 64 nb), Arg.var pO, PUnit.unit) fun p_9 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
            (Arg.var pool, Arg.var aneg, Arg.var pO, Arg.var p_9.fst, PUnit.unit) fun p =>
          Expr.ret (Arg.var p.fst, PUnit.unit))
          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
            (Arg.var pB, Arg.var (BitVec.ofNat 64 nb), Arg.var st.scratchPtr,
             Arg.var (BitVec.ofNat 64 na), Arg.var pO, PUnit.unit) fun p =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
            (Arg.var pool, Arg.var bneg, Arg.var pO, Arg.var p.fst, PUnit.unit) fun p =>
          Expr.ret (Arg.var p.fst, PUnit.unit)))) m3 := by
  dsimp only
  let na := biLimbs za
  let nb := biLimbs zb
  let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  have hzaNegBit : aneg = 0#64 ∨ aneg = 1#64 := by rw [hanegDef]; split <;> simp
  have hzb'NegBit : bneg = 0#64 ∨ bneg = 1#64 := by rw [hbnegDef]; split <;> simp
  refine wp_call_spec hCmp ?_
  dsimp only [vals, Arg.val]
  refine ⟨aBuf, bBuf,
    BiPool.LimbsAt pool st ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
    by rw [hnaToNat]; omega, by rw [hnbToNat]; omega, by framecalc using hm3, ?_⟩
  rw [hnaToNat, hnbToNat, haVal, hbVal]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have habEq : za.natAbs = zb.natAbs := cmpResult64_eq_zero hc
        have hres0 : resZ = 0 := by
          rw [hresZEq]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_eq_zero za zb' hdiff (by omega)
        let scr' := aBuf ++ bBuf ++ s3 ++ s4
        have hscr'Len : scr'.length = st.scratch.length := by
          simp only [scr', List.length_append, haLen, hbLen, hs3Len]; exact hs4Len
        let st'' : PoolState := { st with scratch := scr' }
        have hwf'' : st''.Wf := ⟨hwf1, hwf2, by dsimp [st'']; omega⟩
        have hExt'' : st.Extends st'' :=
          ⟨rfl, rfl, rfl, by dsimp [st'']; exact hscr'Len, Nat.le_refl _, rfl⟩
        have hden0 : BigInt.Denotes st'' 1#64 resZ := by
          rw [hres0]; exact Or.inl ⟨by unfold isInlineInt; omega, by decide⟩
        refine hQ 1#64 st'' m3 hwf'' hExt'' (by dsimp [st'']; omega) (by decide) hden0 ?_
        unfold BiPool.LimbsAt at hm3
        unfold BiPool.At BiPool.LimbsAt
        dsimp only [st'']; rw [hscr'Len]
        have hjn := array64_join4 st.scratchPtr aBuf bBuf s3 s4 na nb (maxn + 1)
          haLen hbLen hs3Len
        rw [← hjn]; framecalc using hm3
    · ftactic =>
        have hgt : zb.natAbs < za.natAbs := cmpResult64_sgt_zero hc
        refine wp_call_spec hSub ?_
        dsimp only [vals, Arg.val]
        refine ⟨aBuf, bBuf, s3,
          BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
          by rw [hnaToNat]; omega, by rw [hnbToNat]; omega, by rw [hnaToNat]; omega,
          by rw [hnaToNat, hnbToNat, haVal, hbVal]; omega, by framecalc using hm3, ?_⟩
        dsimp only
        intro outBuf m4 houtLen htnLe houtVal hm4
        rw [hnaToNat, hnbToNat] at htnLe houtVal ⊢
        rw [haVal, hbVal] at htnLe houtVal ⊢
        have hdiffEq : (if aneg = 0#64 then ((za.natAbs - zb.natAbs : Nat) : Int)
            else -((za.natAbs - zb.natAbs : Nat) : Int)) = resZ := by
          rw [hanegDef, hresZEq, ← hzb'Abs]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_gt_eq za zb' hdiff (by omega)
        have habsEq : za.natAbs - zb.natAbs = resZ.natAbs := by
          rw [← hdiffEq]; split
          · exact (Int.natAbs_natCast _).symm
          · rw [Int.natAbs_neg]; exact (Int.natAbs_natCast _).symm
        rw [habsEq] at htnLe houtVal hdiffEq ⊢
        refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := maxn + 2)
          hPack hwf hzaNegBit haLen hbLen (by omega) hs4Len (by omega)
          (by unfold biOpLimbLimit at hnaLim hnbLim; omega) houtVal hdiffEq hresMax
          (by unfold PoolState.freeLimbs; omega) (by omega) (by framecalc using hm4)
          (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
            hQ res st' m' hwf' hExt (by omega) hne' hden' hm')
    · ftactic =>
        have hlt : za.natAbs < zb.natAbs := cmpResult64_sle_zero (by assumption) (by simp [hc])
        refine wp_call_spec hSub ?_
        dsimp only [vals, Arg.val]
        refine ⟨bBuf, aBuf, s3,
          BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
          by rw [hnbToNat]; omega, by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
          by rw [hnaToNat, hnbToNat, haVal, hbVal]; omega, by framecalc using hm3, ?_⟩
        dsimp only
        intro outBuf m4 houtLen htnLe houtVal hm4
        rw [hnaToNat, hnbToNat] at htnLe houtVal ⊢
        rw [haVal, hbVal] at htnLe houtVal ⊢
        have hdiffEq : (if bneg = 0#64 then ((zb.natAbs - za.natAbs : Nat) : Int)
            else -((zb.natAbs - za.natAbs : Nat) : Int)) = resZ := by
          rw [hbnegDef, hresZEq, ← hzb'Abs]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_lt_eq za zb' hdiff (by omega)
        have habsEq : zb.natAbs - za.natAbs = resZ.natAbs := by
          rw [← hdiffEq]; split
          · exact (Int.natAbs_natCast _).symm
          · rw [Int.natAbs_neg]; exact (Int.natAbs_natCast _).symm
        rw [habsEq] at htnLe houtVal hdiffEq ⊢
        refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := maxn + 2)
          hPack hwf hzb'NegBit haLen hbLen (by omega) hs4Len (by omega)
          (by unfold biOpLimbLimit at hnaLim hnbLim; omega) houtVal hdiffEq hresMax
          (by unfold PoolState.freeLimbs; omega) (by omega) (by framecalc using hm4)
          (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
            hQ res st' m' hwf' hExt (by omega) hne' hden' hm')

/-! ## 11. `bi_add_core_wp` -/

public section

theorem bi_add_core_wp (Γ : Env)
    (hNeg : Γ.Has "bi_neg" biNegSpec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, biAddCoreSpec xs m Q X → Func.wp Γ bi_add_core.body xs m Q X := by
  rintro ⟨pool, a, b, flipB, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hflip, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let na := biLimbs za
  let nb := biLimbs zb
  let maxn := max na nb
  let resZ := if flipB = 0#64 then za + zb else za - zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : maxn + 2 ≤ st.limbs.length - st.len := hfree
  have hnaLim' : na ≤ biOpLimbLimit := hnaLim
  have hnbLim' : nb ≤ biOpLimbLimit := hnbLim
  have hscr' : na + nb + maxn + 1 ≤ st.scratch.length := hscr
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  dsimp only [Func.wp, bi_add_core, bi_add_core_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp hc
        have hnbLeMax : nb ≤ maxn := Nat.le_max_right _ _
        refine wp_join_group (ts := [i64]) (fun r m' => Q r m')
          (fun _ _ _ h => h) ?_
        intro J hJ
        sym =>
          fsteps
          · ftactic =>
              have hfl1 : flipB = 1#64 := by
                rcases hflip with rfl | rfl
                · exact absurd rfl (by assumption)
                · rfl
              have hresEq : resZ = -zb := by
                simp only [resZ, hfl1, ha0, show (1#64 = 0#64) = False from by decide, ↓reduceIte]
                omega
              refine wp_call_spec hNeg ?_
              dsimp only [vals, Arg.val]
              refine ⟨st, zb, R, hwf, hdb, by unfold PoolState.freeLimbs; change nb + 1 ≤ _; omega,
                hm, ?_⟩
              intro res st' m' hwf' hExt hlen' hne' hden' hm'
              have hden'' : BigInt.Denotes st' res resZ := by rwa [hresEq]
              exact hJ _ _ (hQ res st' m' hwf' hExt (by omega) hne' hden'' hm')
          · ftactic =>
              have hfl0 : flipB = 0#64 := by bv_omega
              have hresEq : resZ = zb := by simp only [resZ, hfl0, ha0, ↓reduceIte]; omega
              have hden'' : BigInt.Denotes st b resZ := by rwa [hresEq]
              exact hQ b st m hwf (PoolState.Extends.refl st) (by omega)
                (BigInt.Denotes.ne_zero hdb) hden'' hm
    · ftactic =>
        have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hc
        have hresEq : resZ = za := by
          rcases hflip with rfl | rfl <;>
            simp only [resZ, hb0, show (1#64 = 0#64) = False from by decide, ↓reduceIte] <;>
            omega
        have hden'' : BigInt.Denotes st a resZ := by rwa [hresEq]
        exact hQ a st m hwf (PoolState.Extends.refl st) (by omega)
          (BigInt.Denotes.ne_zero hda) hden'' hm
    · ftactic =>
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; bv_omega
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; bv_omega
        refine wp_call_spec hLen ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, za, R, hwf, hda, hm, ?_⟩
        refine wp_call_spec hLen ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
        have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim'; omega)]
        have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim'; omega)]
        sym =>
          fsteps_nogrp
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnaLim'; bv_omega
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnbLim'; bv_omega
          · ftactic =>
              refine wp_join_group (ts := [i64])
                (fun mv m' => m' = m ∧ mv.1 = BitVec.ofNat 64 maxn) ?_ ?_
              · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩
                subst hm1; subst hmv
                dsimp only [Blocks.get_here]
                have hmaxToNat : (BitVec.ofNat 64 maxn).toNat = maxn := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                    unfold biOpLimbLimit at hnaLim' hnbLim'; omega)]
                have hneedToNat : (BitVec.ofNat 64 na + BitVec.ofNat 64 nb +
                    BitVec.ofNat 64 maxn + 1#64).toNat = na + nb + maxn + 1 := by
                  simp only [BitVec.toNat_add, hnaToNat, hnbToNat, hmaxToNat,
                    show (1#64).toNat = 1 from rfl]
                  unfold biOpLimbLimit at hnaLim' hnbLim'
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]
                unfold BiPool.At BiPool.LimbsAt at hm
                sym =>
                  fsteps_nogrp
                  ftactic =>
                      let s1 := st.scratch.take na
                      let s2 := (st.scratch.drop na).take nb
                      let s3 := (st.scratch.drop (na + nb)).take (maxn + 1)
                      let s4 := st.scratch.drop (na + nb + (maxn + 1))
                      have hs1Len : s1.length = na :=
                        List.length_take_of_le (by omega)
                      have hs2Len : s2.length = nb := by
                        simp [s2, List.length_take, List.length_drop]; omega
                      have hs3Len : s3.length = maxn + 1 := by
                        simp [s3, List.length_take, List.length_drop]; omega
                      have hs4Len : na + nb + (maxn + 1) + s4.length =
                          st.scratch.length := by
                        simp [s4, List.length_drop]; omega
                      have hsp4 := array64_split4 st.scratchPtr st.scratch na nb
                        (maxn + 1) (by omega)
                      have hpb : st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 =
                          st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
                        bv64_ptr_mul8 st.scratchPtr (by
                          unfold biOpLimbLimit at hnaLim'; omega)
                      have hpo : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
                          BitVec.ofNat 64 (biLimbs zb) * 8 =
                          st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
                        bv64_ptr_add_mul8 st.scratchPtr
                          (by unfold biOpLimbLimit at hnaLim'; omega)
                          (by unfold biOpLimbLimit at hnbLim'; omega)
                      refine wp_call_spec hUnpack ?_
                      dsimp only [vals, Arg.val]
                      refine ⟨st, za, s1,
                        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                        cell64 (pool + 24#64) st.scratchPtr ⋆
                        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                        array64
                          (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1))))
                          s4 ⋆ R,
                        hwf, hda, by omega,
                        by rw [hsp4] at hm; framecalc using hm, ?_⟩
                      intro aBuf m2 haBufLen haBufVal _ hm2
                      refine wp_call_spec hUnpack ?_
                      dsimp only [vals, Arg.val]
                      refine ⟨st, zb, s2,
                        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                        cell64 (pool + 24#64) st.scratchPtr ⋆
                        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                        array64 st.scratchPtr aBuf ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                        array64
                          (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1))))
                          s4 ⋆ R,
                        hwf, hdb, by omega,
                        by rw [hpb]; framecalc using hm2, ?_⟩
                      intro bBuf m3 hbBufLen hbBufVal _ hm3
                      dsimp only
                      clear hm hm2
                      rw [hpb] at hm3
                      let zb' : Int := if flipB = 0#64 then zb else -zb
                      have hzb'Abs : zb'.natAbs = zb.natAbs := by
                        dsimp only [zb']; split <;> simp [Int.natAbs_neg]
                      have hresZEq : resZ = za + zb' := by
                        dsimp only [resZ, zb']; split <;> omega
                      have hresLimbs : biLimbs resZ ≤ maxn + 1 := by
                        rcases hflip with rfl | rfl
                        · simpa [resZ, maxn, na, nb] using biLimbs_add_le za zb
                        · simp only [resZ, show (1#64 = 0#64) = False from by decide,
                            ↓reduceIte]
                          exact biLimbs_sub_le za zb
                      have hresMax : biLimbs resZ < biMaxLimbs := by
                        unfold biOpLimbLimit at hnaLim' hnbLim'
                        unfold biMaxLimbs; omega
                      have hanegEq : (BitVec.ofNat 64 (2 * biLimbs za +
                          if za < 0 then 1 else 0) &&& 1) =
                          if za < 0 then 1#64 else 0#64 := by
                        have h1 := bv64_hdr_and1 (neg := if za < 0 then 1 else 0) hnaMax
                          (by split <;> simp)
                        change (BitVec.ofNat 64 (2 * biLimbs za +
                          if za < 0 then 1 else 0) &&& 1#64) = _
                        rw [h1]; split <;> rfl
                      have hbnegEq : ((BitVec.ofNat 64 (2 * biLimbs zb +
                          if zb < 0 then 1 else 0) &&& 1) ^^^ flipB) =
                          if zb' < 0 then 1#64 else 0#64 := by
                        have h1 := bv64_hdr_and1 (neg := if zb < 0 then 1 else 0) hnbMax
                          (by split <;> simp)
                        change ((BitVec.ofNat 64 (2 * biLimbs zb +
                          if zb < 0 then 1 else 0) &&& 1#64) ^^^ flipB) = _
                        rw [h1]
                        have h2 : BitVec.ofNat 64 (if zb < 0 then 1 else 0) =
                            if zb < 0 then 1#64 else 0#64 := by split <;> rfl
                        rw [h2]; exact bi_sign_bit_xor hbNe0 hflip
                      have hzaNegBit : (if za < 0 then 1#64 else 0#64) = 0#64 ∨
                          (if za < 0 then 1#64 else 0#64) = 1#64 := by
                        split <;> simp
                      have hzb'NegBit : (if zb' < 0 then 1#64 else 0#64) = 0#64 ∨
                          (if zb' < 0 then 1#64 else 0#64) = 1#64 := by
                        split <;> simp
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hsame := hc
                            rw [hanegEq, hbnegEq] at hsame
                            refine wp_call_spec hAdd ?_
                            dsimp only [vals, Arg.val]
                            refine ⟨aBuf, bBuf, s3,
                              BiPool.LimbsAt pool st ⋆
                              array64 (st.scratchPtr +
                                BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
                              by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
                              by rw [hnaToNat, hnbToNat]; omega,
                              by rw [hnaToNat, hnbToNat]
                                 unfold biOpLimbLimit at hnaLim' hnbLim'; omega,
                              ?_, ?_⟩
                            · rw [hpb, hpo]; unfold BiPool.LimbsAt; framecalc using hm3
                            · dsimp only
                              intro outBuf m4 houtLen htnLe houtVal hm4
                              rw [hpb, hpo] at hm4
                              rw [hnaToNat, hnbToNat] at htnLe houtVal ⊢
                              rw [haBufVal, hbBufVal] at htnLe houtVal ⊢
                              have hsumEq :
                                  (if (if za < 0 then 1#64 else 0#64) = 0#64 then
                                    ((za.natAbs + zb.natAbs : Nat) : Int)
                                   else -((za.natAbs + zb.natAbs : Nat) : Int)) =
                                  resZ := by
                                rw [hresZEq, ← hzb'Abs]
                                exact bi_add_same_sign_eq za zb' hsame
                              have habsEq : za.natAbs + zb.natAbs = resZ.natAbs := by
                                rw [← hsumEq]; by_cases h : za < 0
                                · simp only [h, ↓reduceIte,
                                    show (1#64 = 0#64) = False from by decide,
                                    Int.natAbs_neg, Int.natAbs_natCast]
                                · simp only [h, ↓reduceIte, Int.natAbs_natCast]
                              rw [habsEq] at htnLe houtVal hsumEq ⊢
                              rw [hpb, hpo, hanegEq]
                              refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf)
                                (lenBound := maxn + 2) hPack hwf hzaNegBit (by omega)
                                (by omega) (by omega) hs4Len (by omega)
                                (by unfold biOpLimbLimit at hnaLim' hnbLim'; omega)
                                houtVal hsumEq hresMax
                                (by unfold PoolState.freeLimbs; omega) (by omega)
                                (by framecalc using hm4)
                                (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
                                  hQ res st' m' hwf' hExt (by omega) hne' hden' hm')
                        · ftactic =>
                            have hdiff := hc
                            rw [hanegEq, hbnegEq] at hdiff
                            rw [hpb, hpo, hanegEq, hbnegEq]
                            exact bi_add_core_opp_wp hCmp hSub hPack hwf hnaLim' hnbLim'
                              hfree' (by omega) (by omega) hs3Len hs4Len haBufVal hbBufVal
                              hzb'Abs hresZEq hresLimbs hresMax rfl rfl hdiff
                              (by unfold BiPool.LimbsAt; framecalc using hm3) hQ
              · intro J hJ
                sym =>
                  fsteps
                  · ftactic =>
                      have hgt : nb < na := by bv_omega
                      exact ⟨rfl, by congr 1; exact (Nat.max_eq_left (by omega)).symm⟩
                  · ftactic =>
                      have hle : na ≤ nb := by bv_omega
                      exact ⟨rfl, by congr 1; exact (Nat.max_eq_right hle).symm⟩

/-! ## 12. `bi_add_wp` -/

theorem bi_add_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hCore : Γ.Has "bi_add_core" biAddCoreSpec) :
    ∀ xs m Q X, biAddSpec xs m Q X → Func.wp Γ bi_add.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let maxn := max (biLimbs za) (biLimbs zb)
  have hfree' : maxn + 2 ≤ st.freeLimbs := hfree
  dsimp only [Func.wp, bi_add, bi_add_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by bv_omega
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have hsum : (((encodeInline za >>> 1#64) ||| (encodeInline za &&& biSignBit)) +
                ((encodeInline zb >>> 1#64) ||| (encodeInline zb &&& biSignBit))).toInt =
                za + zb := by
              rw [encodeInline_sx hia, encodeInline_sx hib]
              exact bv64_ofInt_add_inline hia hib
            refine wp_call_spec hFrom ?_
            dsimp only [vals, Arg.val]
            refine ⟨st, R, hwf, by omega, hm, ?_⟩
            intro res st' m' hwf' hExt hlen' hne' hden' hm'
            have hden'' : BigInt.Denotes st' res (za + zb) := by
              change BigInt.Denotes st' res
                (((encodeInline za >>> 1#64) ||| (encodeInline za &&& biSignBit)) +
                 ((encodeInline zb >>> 1#64) ||| (encodeInline zb &&& biSignBit))).toInt at hden'
              rwa [hsum] at hden'
            exact hQ res st' m' hwf' hExt (by omega) hne' hden'' hm'
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        refine wp_call_spec hCore ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, za, zb, R, hwf, Or.inl rfl, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, ?_⟩
        dsimp only
        intro res st' m' hwf' hExt hlen' hne' hden' hm'
        exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

/-! ## 13. `bi_sub_wp` -/

theorem bi_sub_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hCore : Γ.Has "bi_add_core" biAddCoreSpec) :
    ∀ xs m Q X, biSubSpec xs m Q X → Func.wp Γ bi_sub.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let maxn := max (biLimbs za) (biLimbs zb)
  have hfree' : maxn + 2 ≤ st.freeLimbs := hfree
  dsimp only [Func.wp, bi_sub, bi_sub_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by bv_omega
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have hdiff : (((encodeInline za >>> 1#64) ||| (encodeInline za &&& biSignBit)) -
                ((encodeInline zb >>> 1#64) ||| (encodeInline zb &&& biSignBit))).toInt =
                za - zb := by
              rw [encodeInline_sx hia, encodeInline_sx hib]
              exact bv64_ofInt_sub_inline hia hib
            refine wp_call_spec hFrom ?_
            dsimp only [vals, Arg.val]
            refine ⟨st, R, hwf, by omega, hm, ?_⟩
            intro res st' m' hwf' hExt hlen' hne' hden' hm'
            have hden'' : BigInt.Denotes st' res (za - zb) := by
              change BigInt.Denotes st' res
                (((encodeInline za >>> 1#64) ||| (encodeInline za &&& biSignBit)) -
                 ((encodeInline zb >>> 1#64) ||| (encodeInline zb &&& biSignBit))).toInt at hden'
              rwa [hdiff] at hden'
            exact hQ res st' m' hwf' hExt (by omega) hne' hden'' hm'
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        refine wp_call_spec hCore ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, za, zb, R, hwf, Or.inr rfl, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, ?_⟩
        dsimp only
        intro res st' m' hwf' hExt hlen' hne' hden' hm'
        exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

/-! ## 14. `bi_mul_wp` -/

theorem bi_mul_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hMul : Γ.Has "bi_bn_mul" bnMulSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, biMulSpec xs m Q X → Func.wp Γ bi_mul.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let na := biLimbs za
  let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : na + nb + 1 ≤ st.limbs.length - st.len := hfree
  have hnaLim' : na ≤ biOpLimbLimit := hnaLim
  have hnbLim' : nb ≤ biOpLimbLimit := hnbLim
  have hscr' : 2 * (na + nb) ≤ st.scratch.length := hscr
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  dsimp only [Func.wp, bi_mul, bi_mul_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp (by assumption)
        have hden0 : BigInt.Denotes st 1#64 (za * zb) := by
          rw [ha0, Int.zero_mul]; exact Or.inl ⟨by unfold isInlineInt; omega, by decide⟩
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide) hden0 hm
    · ftactic =>
        have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp (by assumption)
        have hden0 : BigInt.Denotes st 1#64 (za * zb) := by
          rw [hb0, Int.mul_zero]; exact Or.inl ⟨by unfold isInlineInt; omega, by decide⟩
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide) hden0 hm
    · ftactic =>
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; bv_omega
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; bv_omega
        have ⟨hrBit, hrSgn, hrVal⟩ := bi_mul_sign_mag haNe0 hbNe0
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by bv_omega
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        have hna1 : na = 1 := by
          change biLimbs za = 1; rw [biLimbs_inline hia]; simp only [haNe0, ↓reduceIte]
        have hnb1 : nb = 1 := by
          change biLimbs zb = 1; rw [biLimbs_inline hib]; simp only [hbNe0, ↓reduceIte]
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have ⟨haneg, hamag⟩ := bv64_inline_mag hia
            have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
            refine wp_join_group (ts := [i64])
              (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
            · rintro _ ⟨amag, ⟨⟩⟩ m1 ⟨hm1, hamagEq⟩
              subst m1
              dsimp only [Blocks.get_here]
              refine wp_join_group (ts := [i64])
                (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
              · rintro _ ⟨bmag, ⟨⟩⟩ m2 ⟨hm2, hbmagEq⟩
                subst m2
                dsimp only [Blocks.get_here]
                have hum := umul128_nat amag bmag
                dsimp only at hum
                rw [hamagEq, hbmagEq] at hum
                have hrnegEq : (encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64) =
                    (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
                  rw [haneg, hbneg]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let lo := amag * bmag
                      have hloEq : lo.toNat = za.natAbs * zb.natAbs := by
                        have hloBv :
                            lo.toNat = (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat := by
                          simp only [lo, BitVec.toNat_mul, BitVec.toNat_ofNat, hamagEq, hbmagEq]
                        have hhi0 :
                            (BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64)).toNat = 0 := by
                          rw [Nat.shiftRight_eq_div_pow, ← hamagEq, ← hbmagEq, hc]; rfl
                        omega
                      refine wp_call_spec hMag1 ?_
                      dsimp only [vals, Arg.val, lift2]
                      unfold BiPool.At at hm
                      refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf,
                        by change ((encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64)) =
                            0#64 ∨ ((encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64)) =
                            1#64
                           rw [hrnegEq]; exact hrBit,
                        by unfold PoolState.freeLimbs; omega,
                        by framecalc using hm, ?_⟩
                      dsimp only
                      intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
                      have hzEq : (if ((encodeInline za >>> 63#64) ^^^
                            (encodeInline zb >>> 63#64)) = 0#64 then
                          (lo.toNat : Int) else -(lo.toNat : Int)) = za * zb := by
                        rw [hrnegEq, hloEq]; exact hrVal
                      have hden'' : BigInt.Denotes st' res (za * zb) := by
                        change BigInt.Denotes st' res
                          (if ((encodeInline za >>> 63#64) ^^^
                              (encodeInline zb >>> 63#64)) = 0#64 then
                            (lo.toNat : Int) else -(lo.toNat : Int)) at hden'
                        rwa [hzEq] at hden'
                      refine hQ res st' m' hwf' hExt (by omega) hne' hden'' ?_
                      unfold BiPool.At; rw [hExt.2.1, hscrEq]; framecalc using hm'
                  · ftactic =>
                      have hhiNe : BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64) ≠ 0#64 := hc
                      unfold BiPool.At BiPool.LimbsAt at hm
                      have hlenIdx0 : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 = st.len := by
                        have hlt : (BitVec.ofNat 64 st.len).toNat < 2 ^ 61 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                        rw [bv64_mul8_div8 hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hlenIdx1 : ((BitVec.ofNat 64 st.len + 1#64) * 8#64).toNat / 8 =
                          st.len + 1 := by
                        have hadd : BitVec.ofNat 64 st.len + 1#64 =
                            BitVec.ofNat 64 (st.len + 1) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        have hlt : (BitVec.ofNat 64 (st.len + 1)).toNat < 2 ^ 61 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                        rw [hadd, bv64_mul8_div8 hlt, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega)]
                      have hlenIdx2 : ((BitVec.ofNat 64 st.len + 2#64) * 8#64).toNat / 8 =
                          st.len + 2 := by
                        have hadd : BitVec.ofNat 64 st.len + 2#64 =
                            BitVec.ofNat 64 (st.len + 2) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        have hlt : (BitVec.ofNat 64 (st.len + 2)).toNat < 2 ^ 61 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                        rw [hadd, bv64_mul8_div8 hlt, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m1 pk0 hpk0 _ _ m2 pk1 hpk1 _ _ m3 pk2 hpk2 _ _ m4 hm4
                          let lo := amag * bmag
                          let hi := BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64)
                          let rneg := (encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64)
                          let limbs' := ((st.limbs.set st.len (4#64 ||| rneg)).set
                            (st.len + 1) lo).set (st.len + 2) hi
                          have hpk2Eq : pk2 = limbs' := by
                            subst hpk2; subst hpk1; subst hpk0
                            dsimp only [lift2, Arg.val]
                            simp only [hlenIdx0, hlenIdx1, hlenIdx2, limbs', lo, hi, rneg]
                            rfl
                          subst hpk2Eq
                          have hlimbs'Len : limbs'.length = st.limbs.length := by simp [limbs']
                          let st' : PoolState := { st with len := st.len + 3, limbs := limbs' }
                          have hmulEq : lo.toNat + 2 ^ 64 * hi.toNat = (za * zb).natAbs := by
                            rw [Int.natAbs_mul]
                            have h1 : lo.toNat =
                                (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat := by
                              simp only [lo, BitVec.toNat_mul, BitVec.toNat_ofNat, hamagEq, hbmagEq]
                            have h2 : hi =
                                BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64) := by
                              simp only [hi, hamagEq, hbmagEq, Nat.shiftRight_eq_div_pow]
                            rw [h1, h2]; exact hum
                          have ⟨hwf', hExt, hresNe, hden'⟩ := bi_mul_inline_2limb_denotes
                            (rneg := rneg) hwf (by omega)
                            (by dsimp only [rneg]; rw [hrnegEq]; exact hrBit)
                            (by dsimp only [rneg]; rw [hrnegEq]; exact hrSgn) hhiNe hmulEq
                          have hlenBv : BitVec.ofNat 64 st.len + 3#64 =
                              BitVec.ofNat 64 (st.len + 3) := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                              BitVec.toNat_ofNat, show (3 : Nat) % 2 ^ 64 = 3 from rfl,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                            omega
                          refine hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64)
                            st' m4 hwf' hExt (by dsimp [st']; omega) hresNe hden' ?_
                          unfold BiPool.At BiPool.LimbsAt
                          dsimp only [st']
                          rw [hlimbs'Len, ← hlenBv]; framecalc using hm4
              · intro J hJ
                sym =>
                  fsteps
                  · ftactic =>
                      dsimp only [lift2] at hc ⊢
                      have hneg : zb < 0 := by
                        by_cases h : zb < 0
                        · exact h
                        · change ¬ encodeInline zb >>> 63#64 = 0#64 at hc
                          rw [hbneg] at hc; simp only [h, ↓reduceIte] at hc
                          exact False.elim (hc trivial)
                      exact ⟨rfl, by
                        change (0#64 - ((encodeInline zb >>> 1#64) |||
                          (encodeInline zb &&& biSignBit))).toNat = zb.natAbs
                        simpa only [hneg, ↓reduceIte] using hbmag⟩
                  · ftactic =>
                      dsimp only [lift2] at hc ⊢
                      have hnn : ¬ zb < 0 := fun h => by
                        change encodeInline zb >>> 63#64 = 0#64 at hc
                        rw [hbneg] at hc; simp only [h, ↓reduceIte] at hc
                        exact absurd hc (by decide)
                      exact ⟨rfl, by
                        change ((encodeInline zb >>> 1#64) |||
                          (encodeInline zb &&& biSignBit)).toNat = zb.natAbs
                        simpa only [hnn, ↓reduceIte] using hbmag⟩
            · intro J hJ
              sym =>
                fsteps
                · ftactic =>
                    have hneg : za < 0 := by
                      by_cases h : za < 0
                      · exact h
                      · change ¬ encodeInline za >>> 63#64 = 0#64 at hc
                        rw [haneg] at hc; simp only [h, ↓reduceIte] at hc
                        exact False.elim (hc trivial)
                    exact ⟨rfl, by
                      change (0#64 - ((encodeInline za >>> 1#64) |||
                        (encodeInline za &&& biSignBit))).toNat = za.natAbs
                      simpa only [hneg, ↓reduceIte] using hamag⟩
                · ftactic =>
                    have hnn : ¬ za < 0 := fun h => by
                      change encodeInline za >>> 63#64 = 0#64 at hc
                      rw [haneg] at hc; simp only [h, ↓reduceIte] at hc
                      exact absurd hc (by decide)
                    exact ⟨rfl, by
                      change ((encodeInline za >>> 1#64) |||
                        (encodeInline za &&& biSignBit)).toNat = za.natAbs
                      simpa only [hnn, ↓reduceIte] using hamag⟩
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; bv_omega
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; bv_omega
        have ⟨hrBit, _, hrVal⟩ := bi_mul_sign_mag haNe0 hbNe0
        refine wp_call_spec hLen ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, za, R, hwf, hda, hm, ?_⟩
        refine wp_call_spec hLen ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
        have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim'; omega)]
        have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim'; omega)]
        sym =>
          fsteps_nogrp
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnaLim'; bv_omega
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnbLim'; bv_omega
          · ftactic =>
              unfold BiPool.At BiPool.LimbsAt at hm
              sym =>
                fsteps_nogrp
                ftactic =>
                          let s1 := st.scratch.take na
                          let s2 := (st.scratch.drop na).take nb
                          let s3 := (st.scratch.drop (na + nb)).take (na + nb)
                          let s4 := st.scratch.drop (na + nb + (na + nb))
                          have hs1Len : s1.length = na := List.length_take_of_le (by omega)
                          have hs2Len : s2.length = nb := by
                            simp [s2, List.length_take, List.length_drop]; omega
                          have hs3Len : s3.length = na + nb := by
                            simp [s3, List.length_take, List.length_drop]; omega
                          have hs4Len : na + nb + (na + nb) + s4.length = st.scratch.length := by
                            simp [s4, List.length_drop]; omega
                          have hsp4 := array64_split4 st.scratchPtr st.scratch na nb (na + nb)
                            (by omega)
                          have hpb : st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 =
                              st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
                            bv64_ptr_mul8 st.scratchPtr (by unfold biOpLimbLimit at hnaLim'; omega)
                          have hpo : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
                              BitVec.ofNat 64 (biLimbs zb) * 8 =
                              st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
                            bv64_ptr_add_mul8 st.scratchPtr
                              (by unfold biOpLimbLimit at hnaLim'; omega)
                              (by unfold biOpLimbLimit at hnbLim'; omega)
                          refine wp_call_spec hUnpack ?_
                          dsimp only [vals, Arg.val]
                          refine ⟨st, za, s1,
                            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                            cell64 (pool + 24#64) st.scratchPtr ⋆
                            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64
                              (8 * (na + nb + (na + nb)))) s4 ⋆ R,
                            hwf, hda, by omega,
                            by rw [hsp4] at hm; framecalc using hm, ?_⟩
                          intro aBuf m2 haBufLen haBufVal _ hm2
                          refine wp_call_spec hUnpack ?_
                          dsimp only [vals, Arg.val]
                          refine ⟨st, zb, s2,
                            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                            cell64 (pool + 24#64) st.scratchPtr ⋆
                            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                            array64 st.scratchPtr aBuf ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64
                              (8 * (na + nb + (na + nb)))) s4 ⋆ R,
                            hwf, hdb, by omega,
                            by rw [hpb]; framecalc using hm2, ?_⟩
                          intro bBuf m3 hbBufLen hbBufVal _ hm3
                          dsimp only
                          clear hm hm2
                          rw [hpb] at hm3
                          have hanegEq : (BitVec.ofNat 64 (2 * biLimbs za +
                              if za < 0 then 1 else 0) &&& 1) =
                              if za < 0 then 1#64 else 0#64 := by
                            have h1 := bv64_hdr_and1 (neg := if za < 0 then 1 else 0)
                              hnaMax (by split <;> simp)
                            change (BitVec.ofNat 64 (2 * biLimbs za +
                              if za < 0 then 1 else 0) &&& 1#64) = _
                            rw [h1]; split <;> rfl
                          have hbnegEq : (BitVec.ofNat 64 (2 * biLimbs zb +
                              if zb < 0 then 1 else 0) &&& 1) =
                              if zb < 0 then 1#64 else 0#64 := by
                            have h1 := bv64_hdr_and1 (neg := if zb < 0 then 1 else 0)
                              hnbMax (by split <;> simp)
                            change (BitVec.ofNat 64 (2 * biLimbs zb +
                              if zb < 0 then 1 else 0) &&& 1#64) = _
                            rw [h1]; split <;> rfl
                          refine wp_call_spec hMul ?_
                          dsimp only [vals, Arg.val]
                          refine ⟨aBuf, bBuf, s3,
                            BiPool.LimbsAt pool st ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64
                              (8 * (na + nb + (na + nb)))) s4 ⋆ R,
                            by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
                            by rw [hnaToNat, hnbToNat]; omega,
                            by rw [hnaToNat, hnbToNat]
                               unfold biOpLimbLimit at hnaLim' hnbLim'; omega,
                            by rw [hpb, hpo]; unfold BiPool.LimbsAt; framecalc using hm3, ?_⟩
                          dsimp only [lift2, Arg.val]
                          intro outBuf m4 houtLen htnLe houtVal hm4
                          rw [hpb, hpo] at hm4
                          rw [hnaToNat, hnbToNat] at htnLe houtVal ⊢
                          rw [haBufVal, hbBufVal] at htnLe houtVal ⊢
                          have hprodLimbs : biLimbs (za * zb) ≤ na + nb := biLimbs_mul_le za zb
                          have hprodMax : biLimbs (za * zb) < biMaxLimbs := by
                            unfold biOpLimbLimit at hnaLim' hnbLim'; unfold biMaxLimbs; omega
                          have habsMul : za.natAbs * zb.natAbs = (za * zb).natAbs :=
                            (Int.natAbs_mul za zb).symm
                          rw [habsMul] at htnLe houtVal hrVal ⊢
                          rw [hpb, hpo, hanegEq, hbnegEq]
                          refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf)
                            (lenBound := na + nb + 1) hPack hwf hrBit (by omega) (by omega)
                            (by omega) hs4Len (by omega)
                            (by unfold biOpLimbLimit at hnaLim' hnbLim'; omega)
                            houtVal hrVal hprodMax (by unfold PoolState.freeLimbs; omega)
                            (by omega) (by framecalc using hm4)
                            (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
                              hQ res st' m' hwf' hExt (by omega) hne' hden' hm')

end

end LeanQbe.T.Std.BigNum.Proofs
