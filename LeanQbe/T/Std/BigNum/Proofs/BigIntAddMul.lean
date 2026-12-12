/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind

/-!
# WP Soundness Proofs for `BigInt` Add / Sub / Mul (`Proofs/BigIntAddMul.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
`bi_add_core`, `bi_add`, `bi_sub`, `bi_mul`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Arithmetic, BitVec & Scratch-Join Helpers -/

private theorem bv64_hdr_sign_bit {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) &&& 1) =
      if z < 0 then 1#64 else 0#64 := by
  have h1 := (bv64_hdr_decode (neg := if z < 0 then 1 else 0) hn (by split <;> simp)).1
  change (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) &&& 1#64) = _
  rw [h1]; split <;> rfl

private theorem bi_sign_bit_xor {z : Int} (hz : z ≠ 0) {flipB : BitVec 64}
    (hf : flipB = 0#64 ∨ flipB = 1#64) :
    let z' := if flipB = 0#64 then z else -z
    ((if z < 0 then 1#64 else 0#64) ^^^ flipB) = (if z' < 0 then 1#64 else 0#64) := by
  dsimp only
  rcases hf with rfl | rfl
  · simp only [↓reduceIte]; split <;> decide
  · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]
    by_cases h : z < 0
    · simp only [h, show ¬ -z < 0 by omega, ↓reduceIte]; decide
    · simp only [h, show -z < 0 by omega, ↓reduceIte]; decide

private theorem bi_add_same_sign_eq (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) = (if zb' < 0 then 1#64 else 0#64)) :
    (if (if za < 0 then 1#64 else 0#64) = 0#64 then
        ((za.natAbs + zb'.natAbs : Nat) : Int)
      else -((za.natAbs + zb'.natAbs : Nat) : Int)) = za + zb' := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs ⊢
  · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]; omega
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · omega

private theorem bi_add_opp_sign_eq_zero (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (heq : za.natAbs = zb'.natAbs) : za + zb' = 0 := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs <;>
    first | exact absurd rfl hs | omega

private theorem bi_add_opp_sign_gt_eq (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (hgt : zb'.natAbs < za.natAbs) :
    (if (if za < 0 then 1#64 else 0#64) = 0#64 then
        ((za.natAbs - zb'.natAbs : Nat) : Int)
      else -((za.natAbs - zb'.natAbs : Nat) : Int)) = za + zb' := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs ⊢
  · exact absurd rfl hs
  · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]; omega
  · omega
  · exact absurd rfl hs

private theorem bi_mul_sign_mag {za zb : Int} (ha0 : za ≠ 0) (hb0 : zb ≠ 0) :
    let rneg := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    (rneg = 0#64 ∨ rneg = 1#64) ∧
    rneg = (if za * zb < 0 then 1#64 else 0#64) ∧
    (if rneg = 0#64 then ((za.natAbs * zb.natAbs : Nat) : Int)
     else -((za.natAbs * zb.natAbs : Nat) : Int)) = za * zb := by
  dsimp only
  have hcast : ((za.natAbs * zb.natAbs : Nat) : Int) = (za.natAbs : Int) * (zb.natAbs : Int) :=
    Int.natCast_mul _ _
  by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;> simp only [ha, hb, ↓reduceIte]
  · have hm : ¬ za * zb < 0 := by
      have := Int.mul_pos (a := -za) (b := -zb) (by omega) (by omega)
      rw [Int.neg_mul_neg] at this; omega
    have hmul : ((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [hcast, show (za.natAbs : Int) = -za by omega, show (zb.natAbs : Int) = -zb by omega,
        Int.neg_mul_neg]
    simp only [hm, ↓reduceIte, hmul]
    exact ⟨Or.inl (by decide), by decide, rfl⟩
  · have hm : za * zb < 0 := by
      have := Int.mul_pos (a := -za) (b := zb) (by omega) (by omega)
      rw [Int.neg_mul] at this; omega
    have hmul : -((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [hcast, show (za.natAbs : Int) = -za by omega, show (zb.natAbs : Int) = zb by omega,
        Int.neg_mul, Int.neg_neg]
    rw [show (1#64 ^^^ 0#64) = 1#64 by decide]
    simp only [hm, ↓reduceIte]
    exact ⟨Or.inr trivial, trivial, by simpa [show (1#64 = 0#64) = False by decide] using hmul⟩
  · have hm : za * zb < 0 := by
      have := Int.mul_pos (a := za) (b := -zb) (by omega) (by omega)
      rw [Int.mul_neg] at this; omega
    have hmul : -((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [hcast, show (za.natAbs : Int) = za by omega, show (zb.natAbs : Int) = -zb by omega,
        Int.mul_neg, Int.neg_neg]
    rw [show (0#64 ^^^ 1#64) = 1#64 by decide]
    simp only [hm, ↓reduceIte]
    exact ⟨Or.inr trivial, trivial, by simpa [show (1#64 = 0#64) = False by decide] using hmul⟩
  · have hm : ¬ za * zb < 0 := by
      have := Int.mul_pos (a := za) (b := zb) (by omega) (by omega); omega
    have hmul : ((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [hcast, show (za.natAbs : Int) = za by omega, show (zb.natAbs : Int) = zb by omega]
    simp only [hm, ↓reduceIte, hmul]
    exact ⟨Or.inl rfl, rfl, rfl⟩

private theorem bv64_ofNat_add_nat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem ite_signBit_zero_or_one (z : Int) :
    (if z < 0 then 1#64 else 0#64) = 0#64 ∨ (if z < 0 then 1#64 else 0#64) = 1#64 := by
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem natAbs_eq_of_signed_ite {neg : BitVec 64} {m : Nat} {z : Int}
    (h : (if neg = 0#64 then (m : Int) else -(m : Int)) = z) : m = z.natAbs := by
  rw [← h]; split
  · exact (Int.natAbs_natCast _).symm
  · rw [Int.natAbs_neg]; exact (Int.natAbs_natCast _).symm

private theorem inline_mag_join_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {z : Int}
    (hneg : encodeInline z >>> 63#64 = if z < 0 then 1#64 else 0#64)
    (hmag : (if z < 0 then 0#64 - (encodeInline z >>> 1#64 ||| encodeInline z &&& biSignBit)
      else encodeInline z >>> 1#64 ||| encodeInline z &&& biSignBit).toNat = z.natAbs) :
    ∀ (J : Cont [i64]),
      (∀ (xs : Tup Val [i64]) (m_1 : Mem 64), m_1 = m ∧ xs.fst.toNat = z.natAbs → J xs m_1) →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
            (Arg.var (encodeInline z >>> 63#64), Arg.imm 0, PUnit.unit)) fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ (Op.mk (OpCode.sub (Ty.bits 64))
                (Arg.imm 0, Arg.var ((encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)),
                  PUnit.unit)) fun p =>
              Expr.jump J (Arg.var p.fst, PUnit.unit))
            (Expr.jump J (Arg.var ((encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)),
              PUnit.unit))) m := by
  intro J hJ
  sym =>
    fsteps
    · ftactic =>
        have hne0 : ¬ encodeInline z >>> 63#64 = 0#64 := by assumption
        have hlt : z < 0 := by
          by_cases h : z < 0
          · exact h
          · rw [hneg] at hne0; simp only [h, ↓reduceIte] at hne0
            exact False.elim (hne0 trivial)
        exact ⟨rfl, by
          change (0#64 - ((encodeInline z >>> 1#64) |||
            (encodeInline z &&& biSignBit))).toNat = z.natAbs
          simpa only [hlt, ↓reduceIte] using hmag⟩
    · ftactic =>
        have heq0 : encodeInline z >>> 63#64 = 0#64 := by assumption
        have hnn : ¬ z < 0 := fun h => by
          rw [hneg] at heq0; simp only [h, ↓reduceIte] at heq0
          exact absurd heq0 (by decide)
        exact ⟨rfl, by
          change ((encodeInline z >>> 1#64) |||
            (encodeInline z &&& biSignBit)).toNat = z.natAbs
          simpa only [hnn, ↓reduceIte] using hmag⟩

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

private theorem sep_swap12 (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem bipool_at_repack {pool : BitVec 64} {st : PoolState}
    {scr' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : scr'.length = st.scratch.length)
    (hm : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr scr' ⋆ R) m) :
    (BiPool.At pool { st with scratch := scr' } ⋆ R) m := by
  have hL : BiPool.LimbsAt pool { st with scratch := scr' } = BiPool.LimbsAt pool st := by
    unfold BiPool.LimbsAt; dsimp only; rw [hlen]
  unfold BiPool.At; rw [hL]; simpa only [sep_assoc] using hm

private theorem scr4_for_sub12 {L A B S3 S4 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (L ⋆ A ⋆ B ⋆ S3 ⋆ S4 ⋆ R) m) :
    (A ⋆ B ⋆ S3 ⋆ (L ⋆ S4 ⋆ R)) m := by
  have h0 : (L ⋆ (A ⋆ (B ⋆ (S3 ⋆ (S4 ⋆ R))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 L A, sep_swap12 L B, sep_swap12 L S3] at h0; simpa only [sep_assoc] using h0

private theorem scr4_repack12 {A B O L S4 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ O ⋆ (L ⋆ S4 ⋆ R)) m) :
    (L ⋆ A ⋆ B ⋆ O ⋆ S4 ⋆ R) m := by
  have h0 : (A ⋆ (B ⋆ (O ⋆ (L ⋆ (S4 ⋆ R))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 O L, sep_swap12 B L, sep_swap12 A L] at h0; simpa only [sep_assoc] using h0

private theorem unpack_f1_am {C0 C1 C2 C3 C4 Limbs S1 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs ⋆ S1 ⋆ Rest)) m) :
    (C0 ⋆ Limbs ⋆ S1 ⋆ ((C1 ⋆ C2 ⋆ C3 ⋆ C4) ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (S1 ⋆ Rest))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 C4 Limbs, sep_swap12 C3 Limbs, sep_swap12 C2 Limbs, sep_swap12 C1 Limbs,
    sep_swap12 C4 S1, sep_swap12 C3 S1, sep_swap12 C2 S1, sep_swap12 C1 S1] at h0
  simpa only [sep_assoc] using h0

private theorem unpack_f2_am {C0 Limbs A PM S2 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ A ⋆ (PM ⋆ S2 ⋆ Rest)) m) :
    (C0 ⋆ Limbs ⋆ S2 ⋆ (PM ⋆ A ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (A ⋆ (PM ⋆ (S2 ⋆ Rest))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 PM S2, sep_swap12 A S2, sep_swap12 A PM] at h0
  simpa only [sep_assoc] using h0

private theorem unpack_f3_am {C0 Limbs B C1 C2 C3 C4 A Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ B ⋆ ((C1 ⋆ C2 ⋆ C3 ⋆ C4) ⋆ A ⋆ Rest)) m) :
    ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ A ⋆ B ⋆ Rest) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (B ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (A ⋆ Rest)))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 B C1, sep_swap12 B C2, sep_swap12 B C3, sep_swap12 B C4,
    sep_swap12 Limbs C1, sep_swap12 Limbs C2, sep_swap12 Limbs C3, sep_swap12 Limbs C4,
    sep_swap12 B A] at h0
  simpa only [sep_assoc] using h0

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
    by
      have h0 : (BiPool.LimbsAt pool st ⋆ (array64 st.scratchPtr aBuf ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * k1)) bBuf ⋆
           (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2))) outBuf ⋆
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) rest ⋆ R))))) m := by
        simpa only [sep_assoc] using hm
      rw [sep_swap12 (array64 _ bBuf) (array64 _ outBuf),
        sep_swap12 (array64 _ aBuf) (array64 _ outBuf)] at h0
      simpa only [sep_assoc] using h0, ?_⟩
  dsimp only
  intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
  rw [hvEq, hzSign] at hlen' hden'
  obtain ⟨scr', hscr'Def⟩ : ∃ l, l = aBuf ++ bBuf ++ outBuf ++ rest := ⟨_, rfl⟩
  have hscr'Len : scr'.length = st.scratch.length := by
    rw [hscr'Def]; simp only [List.length_append, haLen, hbLen, hoLen]; exact hscrLen
  have hwf'' : PoolState.Wf { st' with scratch := scr' } :=
    ⟨hwf'.1, hwf'.2.1, by dsimp only; rw [hscr'Len]; exact hwf.2.2⟩
  have hExt'' : st.Extends { st' with scratch := scr' } :=
    ⟨hExt.1, hExt.2.1, hExt.2.2.1, hscr'Len, hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
  have hden'' : BigInt.Denotes { st' with scratch := scr' } res z :=
    BigInt.Denotes.mono (st := st') (st' := { st' with scratch := scr' })
      ⟨rfl, rfl, rfl, by dsimp only; rw [hscr'Len, hscrEq], Nat.le_refl _, rfl⟩ hden'
  dsimp only [wp]
  refine hQ res { st' with scratch := scr' } m' hwf'' hExt'' (by dsimp only; omega) hne' hden'' ?_
  have hjn := array64_join4 st.scratchPtr aBuf bBuf outBuf rest k1 k2 k3 haLen hbLen hoLen
  have hm'' : (BiPool.LimbsAt pool st' ⋆ array64 st'.scratchPtr scr' ⋆ R) m' := by
    have h1 : (BiPool.LimbsAt pool st' ⋆ (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2)))
        outBuf ⋆ (array64 st.scratchPtr aBuf ⋆
        (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * k1)) bBuf ⋆
         (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) rest ⋆ R))))) m' := by
      simpa only [sep_assoc] using hm'
    rw [sep_swap12 (array64 _ outBuf) (array64 _ aBuf),
      sep_swap12 (array64 _ outBuf) (array64 _ bBuf)] at h1
    have h2 : (BiPool.LimbsAt pool st' ⋆
        (array64 st.scratchPtr aBuf ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * k1)) bBuf ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2))) outBuf ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) rest) ⋆ R) m' := by
      simpa only [sep_assoc] using h1
    rwa [hjn, ← hscr'Def, ← hExt.2.1] at h2
  exact bipool_at_repack (hscr'Len.trans hExt.2.2.2.1.symm) hm''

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
  have hlimbs'Len : limbs'.length = st.limbs.length := by simp only [limbs', List.length_set]
  have hwf' : st'.Wf := ⟨by dsimp [st']; omega, by dsimp [st']; omega, hwf3⟩
  have hExt : st.Extends st' := by
    refine ⟨rfl, rfl, hlimbs'Len, rfl, by dsimp [st']; omega, ?_⟩
    dsimp only [st', limbs']
    rw [pool_set_extends_take (by omega), pool_set_extends_take (by omega),
      pool_set_extends_take (by omega)]
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (len := st.len) (by omega)
  have ⟨hni, hlim2⟩ := biLimbs_eq_two_of_hi_ne hhiNe hmulEq
  have hg : limbs'[st.len]'(by rw [hlimbs'Len]; omega) = 4#64 ||| rneg := by
    simp only [limbs']
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
  have hg1 : limbs'[st.len + 1]'(by rw [hlimbs'Len]; omega) = lo := by
    simp only [limbs']; rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  have hg2 : limbs'[st.len + 2]'(by rw [hlimbs'Len]; omega) = hi := by
    simp only [limbs', List.getElem_set_self]
  have hsl : (limbs'.drop (st.len + 1)).take 2 = [lo, hi] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hlimbs'Len, List.length_cons, List.length_nil]
      omega
    · intro i h1 _
      rw [List.getElem_take, List.getElem_drop]
      rcases i with _ | _ | i
      · exact hg1
      · simpa only [Nat.add_assoc, List.getElem_cons_succ, List.getElem_cons_zero] using hg2
      · simp only [List.length_take, List.length_drop, hlimbs'Len] at h1
        omega
  refine ⟨hwf', hExt, hresNe, Or.inr ⟨hni, hresNe, hresEv,
    by dsimp only [st']; rw [hresIdx, hlim2]; omega,
    by rw [hlim2]; omega,
    by rw [hlim2]; unfold biMaxLimbs; omega,
    by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩⟩
  · dsimp only [st']
    rw [hresIdx, hlim2, C0Grind.list_getD_eq_getElem (by rw [hlimbs'Len]; omega)]
    have h4or : (4#64 ||| rneg) = BitVec.ofNat 64 (4 + rneg.toNat) := by
      rcases hrBit with rfl | rfl <;> decide
    rw [hg, h4or, hrSgn]
    by_cases h : z < 0 <;> simp only [h, ↓reduceIte] <;> decide
  · dsimp only [st']
    rw [hresIdx, hlim2, hsl, limbsVal, limbsVal, limbsVal, Nat.mul_zero, Nat.add_zero]
    exact hmulEq
  · dsimp only [st']
    rw [hresIdx, hlim2, C0Grind.list_getD_eq_getElem (by rw [hlimbs'Len]; omega), hg2]
    exact hhiNe

private theorem cmpResult64_cases_am {a b : Nat} :
    (cmpResult64 a b = 0#64 → a = b) ∧
    (BitVec.slt 0#64 (cmpResult64 a b) = true → b < a) ∧
    (cmpResult64 a b ≠ 0#64 → ¬ BitVec.slt 0#64 (cmpResult64 a b) = true → a < b) := by
  unfold cmpResult64
  split
  · rename_i h1
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ _ => h1⟩
  · rename_i h1
    split
    · rename_i h2
      exact ⟨fun h => absurd h (by decide), fun _ => h2, fun _ hle => absurd (by decide) hle⟩
    · rename_i h2
      exact ⟨fun _ => by omega, fun h => absurd h (by decide), fun hne _ => absurd rfl hne⟩

private theorem bi_add_core_opp_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool : BitVec 64} {st : PoolState} {za zb zb' resZ : Int} {maxn : Nat}
    {aneg bneg : BitVec 64}
    {aBuf bBuf s3 s4 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hmaxLim : maxn ≤ biOpLimbLimit)
    (hnaMaxLe : biLimbs za ≤ maxn) (hnbMaxLe : biLimbs zb ≤ maxn)
    (hfree : maxn + 2 ≤ st.limbs.length - st.len)
    (haLen : aBuf.length = biLimbs za) (hbLen : bBuf.length = biLimbs zb)
    (hs3Len : s3.length = maxn + 1)
    (hs4Len : biLimbs za + biLimbs zb + (maxn + 1) + s4.length = st.scratch.length)
    (haVal : limbsVal (aBuf.take (biLimbs za)) = za.natAbs)
    (hbVal : limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs)
    (hzb'Abs : zb'.natAbs = zb.natAbs)
    (hresZEq : resZ = za + zb')
    (hresLimbs : biLimbs resZ ≤ maxn + 1)
    (hresMax : biLimbs resZ < biMaxLimbs)
    (hanegDef : aneg = if za < 0 then 1#64 else 0#64)
    (hbnegDef : bneg = if zb' < 0 then 1#64 else 0#64)
    (hdiff : aneg ≠ bneg)
    (hm3 : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) bBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64
          (8 * (biLimbs za + biLimbs zb + (maxn + 1)))) s4 ⋆ R) m3)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + maxn + 2 →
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
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  have hzaNegBit : aneg = 0#64 ∨ aneg = 1#64 := by rw [hanegDef]; exact ite_signBit_zero_or_one za
  have hzb'NegBit : bneg = 0#64 ∨ bneg = 1#64 := by rw [hbnegDef]; exact ite_signBit_zero_or_one zb'
  refine wp_call_spec hCmp ?_
  dsimp only [vals, Arg.val]
  refine ⟨aBuf, bBuf,
    BiPool.LimbsAt pool st ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
    by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
    by
      have h0 : (BiPool.LimbsAt pool st ⋆ (array64 st.scratchPtr aBuf ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
           (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R)))))
          m3 := by simpa only [sep_assoc] using hm3
      rw [sep_swap12 (BiPool.LimbsAt pool st) (array64 _ aBuf),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ bBuf)] at h0
      simpa only [sep_assoc] using h0, ?_⟩
  rw [hnaToNat, hnbToNat, haVal, hbVal]
  sym =>
    fsteps
    · ftactic =>
        have habEq : za.natAbs = zb.natAbs := cmpResult64_cases_am.1 hc
        have hres0 : resZ = 0 := by
          rw [hresZEq]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_eq_zero za zb' hdiff (by omega)
        obtain ⟨scr', hscr'Def⟩ : ∃ l, l = aBuf ++ bBuf ++ s3 ++ s4 := ⟨_, rfl⟩
        have hscr'Len : scr'.length = st.scratch.length := by
          rw [hscr'Def]; simp only [List.length_append, haLen, hbLen, hs3Len]; exact hs4Len
        have hwf'' : PoolState.Wf { st with scratch := scr' } :=
          ⟨hwf1, hwf2, by dsimp only; omega⟩
        have hExt'' : st.Extends { st with scratch := scr' } :=
          ⟨rfl, rfl, rfl, hscr'Len, Nat.le_refl _, rfl⟩
        have hden0 : BigInt.Denotes { st with scratch := scr' } 1#64 resZ := by
          rw [hres0]; exact Or.inl ⟨by unfold isInlineInt; omega, by decide⟩
        refine hQ 1#64 { st with scratch := scr' } m3 hwf'' hExt'' (by dsimp only; omega)
          (by decide) hden0 ?_
        have hjn := array64_join4 st.scratchPtr aBuf bBuf s3 s4 na nb (maxn + 1)
          haLen hbLen hs3Len
        have hm3' : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr scr' ⋆ R) m3 := by
          have h0 : (BiPool.LimbsAt pool st ⋆
              (array64 st.scratchPtr aBuf ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4) ⋆ R)
            m3 := by simpa only [sep_assoc] using hm3
          rwa [hjn, ← hscr'Def] at h0
        exact bipool_at_repack hscr'Len hm3'
    · ftactic =>
        have hgt : zb.natAbs < za.natAbs := cmpResult64_cases_am.2.1 hc
        refine wp_call_spec hSub ?_
        dsimp only [vals, Arg.val]
        refine ⟨aBuf, bBuf, s3,
          BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
          by rw [hnaToNat]; omega, by rw [hnbToNat]; omega, by rw [hnaToNat]; omega,
          by rw [hnaToNat, hnbToNat, haVal, hbVal]; omega, scr4_for_sub12 hm3, ?_⟩
        dsimp only
        intro outBuf m4 houtLen htnLe houtVal hm4
        clear hm3
        rw [hnaToNat, hnbToNat, haVal, hbVal] at htnLe houtVal ⊢
        have hdiffEq : (if aneg = 0#64 then ((za.natAbs - zb.natAbs : Nat) : Int)
            else -((za.natAbs - zb.natAbs : Nat) : Int)) = resZ := by
          rw [hanegDef, hresZEq, ← hzb'Abs]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_gt_eq za zb' hdiff (by omega)
        have habsEq := natAbs_eq_of_signed_ite hdiffEq
        rw [habsEq] at htnLe houtVal hdiffEq ⊢
        refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := maxn + 2)
          hPack hwf hzaNegBit haLen hbLen (by omega) hs4Len (by omega)
          (by unfold biOpLimbLimit at hmaxLim; omega) houtVal hdiffEq hresMax
          (by unfold PoolState.freeLimbs; omega) (by omega) (scr4_repack12 hm4)
          (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
            hQ res st' m' hwf' hExt (by omega) hne' hden' hm')
    · ftactic =>
        have hlt : za.natAbs < zb.natAbs :=
          cmpResult64_cases_am.2.2 (by assumption)
            (by simp only [hc, Bool.false_eq_true, not_false_eq_true])
        refine wp_call_spec hSub ?_
        dsimp only [vals, Arg.val]
        refine ⟨bBuf, aBuf, s3,
          BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
          by rw [hnbToNat]; omega, by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
          by rw [hnaToNat, hnbToNat, haVal, hbVal]; omega,
          by
            have h0 : (BiPool.LimbsAt pool st ⋆ (array64 st.scratchPtr aBuf ⋆
                (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                 (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                  (array64
                    (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R)))))
                m3 := by simpa only [sep_assoc] using hm3
            rw [sep_swap12 (array64 _ aBuf) (array64 _ bBuf),
              sep_swap12 (BiPool.LimbsAt pool st) (array64 _ bBuf),
              sep_swap12 (BiPool.LimbsAt pool st) (array64 _ aBuf),
              sep_swap12 (BiPool.LimbsAt pool st) (array64 _ s3)] at h0
            simpa only [sep_assoc] using h0, ?_⟩
        dsimp only
        intro outBuf m4 houtLen htnLe houtVal hm4
        clear hm3
        rw [hnaToNat, hnbToNat, haVal, hbVal] at htnLe houtVal ⊢
        have hdiffEq : (if bneg = 0#64 then ((zb.natAbs - za.natAbs : Nat) : Int)
            else -((zb.natAbs - za.natAbs : Nat) : Int)) = resZ := by
          rw [hbnegDef, hresZEq, ← hzb'Abs, Int.add_comm]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_gt_eq zb' za (fun h => hdiff h.symm) (by omega)
        have habsEq := natAbs_eq_of_signed_ite hdiffEq
        rw [habsEq] at htnLe houtVal hdiffEq ⊢
        refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := maxn + 2)
          hPack hwf hzb'NegBit haLen hbLen (by omega) hs4Len (by omega)
          (by unfold biOpLimbLimit at hmaxLim; omega) houtVal hdiffEq hresMax
          (by unfold PoolState.freeLimbs; omega) (by omega)
          (by
            have h0 : (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                (array64 st.scratchPtr aBuf ⋆
                 (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) outBuf ⋆
                  (BiPool.LimbsAt pool st ⋆
                   (array64
                     (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R)))))
                m4 := by simpa only [sep_assoc] using hm4
            rw [sep_swap12 (array64 _ bBuf) (array64 _ aBuf),
              sep_swap12 (array64 _ outBuf) (BiPool.LimbsAt pool st),
              sep_swap12 (array64 _ bBuf) (BiPool.LimbsAt pool st),
              sep_swap12 (array64 _ aBuf) (BiPool.LimbsAt pool st)] at h0
            simpa only [sep_assoc] using h0)
          (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
            hQ res st' m' hwf' hExt (by omega) hne' hden' hm')

private theorem bi_add_core_after_unpack_wp {Γ : Env}
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool flipB : BitVec 64} {st : PoolState} {za zb : Int}
    {aBuf bBuf s3 s4 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hflip : flipB = 0#64 ∨ flipB = 1#64)
    (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hnaMax : biLimbs za < biMaxLimbs) (hnbMax : biLimbs zb < biMaxLimbs)
    (hfree : max (biLimbs za) (biLimbs zb) + 2 ≤ st.limbs.length - st.len)
    (haBufLen : aBuf.length = biLimbs za) (hbBufLen : bBuf.length = biLimbs zb)
    (hs3Len : s3.length = max (biLimbs za) (biLimbs zb) + 1)
    (hs4Len : biLimbs za + biLimbs zb + (max (biLimbs za) (biLimbs zb) + 1) + s4.length =
      st.scratch.length)
    (haBufVal : limbsVal (aBuf.take (biLimbs za)) = za.natAbs)
    (hbBufVal : limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs)
    (hm3 : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) bBuf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64
        (8 * (biLimbs za + biLimbs zb + (max (biLimbs za) (biLimbs zb) + 1)))) s4 ⋆ R) m3)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + max (biLimbs za) (biLimbs zb) + 2 →
      res ≠ 0#64 →
      BigInt.Denotes st' res (if flipB = 0#64 then za + zb else za - zb) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za
    let nb := biLimbs zb
    let pB := st.scratchPtr + BitVec.ofNat 64 na * 8
    let pO := pB + BitVec.ofNat 64 nb * 8
    let hdrA := BitVec.ofNat 64 (2 * na + if za < 0 then 1 else 0)
    let hdrB := BitVec.ofNat 64 (2 * nb + if zb < 0 then 1 else 0)
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.and i64) (Arg.var hdrA, Arg.imm 1, ())) fun p_6 =>
        Expr.let_ (Op.mk (OpCode.and i64) (Arg.var hdrB, Arg.imm 1, ())) fun p_7 =>
        Expr.let_ (Op.mk (OpCode.xor i64) (Arg.var p_7.fst, Arg.var flipB, ())) fun p_8 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var p_6.fst, Arg.var p_8.fst, ())) fun p_9 =>
        Expr.jnz (Arg.var p_9.fst)
          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_add"
            (Arg.var st.scratchPtr, Arg.var (BitVec.ofNat 64 na), Arg.var pB,
             Arg.var (BitVec.ofNat 64 nb), Arg.var pO, ()) fun p =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
              (Arg.var pool, Arg.var p_6.fst, Arg.var pO, Arg.var p.fst, ()) fun p =>
            Expr.ret (Arg.var p.fst, ()))
          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
            (Arg.var st.scratchPtr, Arg.var (BitVec.ofNat 64 na), Arg.var pB,
             Arg.var (BitVec.ofNat 64 nb), ()) fun p_10 =>
            Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, ())) fun p_11 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p_10.fst, Arg.var p_11.fst, ())) fun p_12 =>
            Expr.jnz (Arg.var p_12.fst) (Expr.ret (Arg.imm 1, ()))
              (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, ())) fun p_13 =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i64 Ty.bool rfl)
                (Arg.var p_10.fst, Arg.var p_13.fst, ())) fun p_14 =>
              Expr.jnz (Arg.var p_14.fst)
                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                  (Arg.var st.scratchPtr, Arg.var (BitVec.ofNat 64 na), Arg.var pB,
                   Arg.var (BitVec.ofNat 64 nb), Arg.var pO, ()) fun p_15 =>
                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                    (Arg.var pool, Arg.var p_6.fst, Arg.var pO, Arg.var p_15.fst, ()) fun p =>
                  Expr.ret (Arg.var p.fst, ()))
                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                  (Arg.var pB, Arg.var (BitVec.ofNat 64 nb), Arg.var st.scratchPtr,
                   Arg.var (BitVec.ofNat 64 na), Arg.var pO, ()) fun p =>
                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                    (Arg.var pool, Arg.var p_8.fst, Arg.var pO, Arg.var p.fst, ()) fun p =>
                  Expr.ret (Arg.var p.fst, ()))))) m3 := by
  dsimp only
  let na := biLimbs za
  let nb := biLimbs zb
  let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  have hpb : st.scratchPtr + BitVec.ofNat 64 na * 8 =
      st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
    bv64_ptr_mul8 st.scratchPtr (by unfold biOpLimbLimit at hnaLim; omega)
  have hpo : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
      BitVec.ofNat 64 nb * 8 =
      st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
    bv64_ptr_add_mul8 st.scratchPtr
      (by unfold biOpLimbLimit at hnaLim; omega)
      (by unfold biOpLimbLimit at hnbLim; omega)
  sym =>
    fsteps
    · ftactic =>
        have hsame := hc
        let zb' : Int := if flipB = 0#64 then zb else -zb
        have hzb'Abs : zb'.natAbs = zb.natAbs := by
          dsimp only [zb']; split <;> simp only [Int.natAbs_neg]
        have hresZEq' : (if flipB = 0#64 then za + zb else za - zb) = za + zb' := by
          dsimp only [zb']; split <;> omega
        have hresLimbs : biLimbs (if flipB = 0#64 then za + zb else za - zb) ≤ maxn + 1 := by
          rcases hflip with rfl | rfl
          · simpa only [↓reduceIte] using biLimbs_add_le za zb
          · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]
            exact biLimbs_sub_le za zb
        have hresMax : biLimbs (if flipB = 0#64 then za + zb else za - zb) < biMaxLimbs := by
          unfold biOpLimbLimit at hnaLim hnbLim; unfold biMaxLimbs; omega
        have hanegEq := bv64_hdr_sign_bit (z := za) hnaMax
        have hbnegEq : ((BitVec.ofNat 64 (2 * biLimbs zb +
            if zb < 0 then 1 else 0) &&& 1) ^^^ flipB) =
            if zb' < 0 then 1#64 else 0#64 := by
          rw [bv64_hdr_sign_bit (z := zb) hnbMax]; exact bi_sign_bit_xor hbNe0 hflip
        have hzaNegBit := ite_signBit_zero_or_one za
        rw [hanegEq, hbnegEq] at hsame
        refine wp_call_spec hAdd ?_
        dsimp only [vals, Arg.val]
        refine ⟨aBuf, bBuf, s3,
          BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
          by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
          by rw [hnaToNat, hnbToNat]; omega,
          by rw [hnaToNat, hnbToNat]; unfold biOpLimbLimit at hnaLim hnbLim; omega,
          by rw [hpb, hpo]; exact scr4_for_sub12 hm3, ?_⟩
        dsimp only
        intro outBuf m4 houtLen htnLe houtVal hm4
        clear hm3
        rw [hpb, hpo] at hm4
        rw [hnaToNat, hnbToNat, haBufVal, hbBufVal] at htnLe houtVal ⊢
        have hsumEq :
            (if (if za < 0 then 1#64 else 0#64) = 0#64 then
              ((za.natAbs + zb.natAbs : Nat) : Int)
             else -((za.natAbs + zb.natAbs : Nat) : Int)) =
              if flipB = 0#64 then za + zb else za - zb := by
          rw [hresZEq', ← hzb'Abs]; exact bi_add_same_sign_eq za zb' hsame
        have habsEq := natAbs_eq_of_signed_ite hsumEq
        rw [habsEq] at htnLe houtVal hsumEq ⊢
        rw [hpb, hpo, hanegEq]
        refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := maxn + 2)
          hPack hwf hzaNegBit (by omega) (by omega) (by omega) hs4Len (by omega)
          (by unfold biOpLimbLimit at hnaLim hnbLim; omega) houtVal hsumEq hresMax
          (by unfold PoolState.freeLimbs; omega) (by omega) (scr4_repack12 hm4)
          (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
            hQ res st' m' hwf' hExt (by omega) hne' hden' hm')
    · ftactic =>
        have hdiff := hc
        let zb' : Int := if flipB = 0#64 then zb else -zb
        have hzb'Abs : zb'.natAbs = zb.natAbs := by
          dsimp only [zb']; split <;> simp only [Int.natAbs_neg]
        have hresZEq' : (if flipB = 0#64 then za + zb else za - zb) = za + zb' := by
          dsimp only [zb']; split <;> omega
        have hresLimbs : biLimbs (if flipB = 0#64 then za + zb else za - zb) ≤ maxn + 1 := by
          rcases hflip with rfl | rfl
          · simpa only [↓reduceIte] using biLimbs_add_le za zb
          · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]
            exact biLimbs_sub_le za zb
        have hresMax : biLimbs (if flipB = 0#64 then za + zb else za - zb) < biMaxLimbs := by
          unfold biOpLimbLimit at hnaLim hnbLim; unfold biMaxLimbs; omega
        have hanegEq := bv64_hdr_sign_bit (z := za) hnaMax
        have hbnegEq : ((BitVec.ofNat 64 (2 * biLimbs zb +
            if zb < 0 then 1 else 0) &&& 1) ^^^ flipB) =
            if zb' < 0 then 1#64 else 0#64 := by
          rw [bv64_hdr_sign_bit (z := zb) hnbMax]; exact bi_sign_bit_xor hbNe0 hflip
        rw [hanegEq, hbnegEq] at hdiff
        rw [hpb, hpo, hanegEq, hbnegEq]
        exact bi_add_core_opp_wp hCmp hSub hPack hwf hnaLim hnbLim
          (Nat.max_le.mpr ⟨hnaLim, hnbLim⟩) (Nat.le_max_left _ _) (Nat.le_max_right _ _)
          hfree haBufLen hbBufLen hs3Len hs4Len haBufVal hbBufVal
          hzb'Abs hresZEq' hresLimbs hresMax rfl rfl hdiff hm3 hQ

private theorem bi_add_core_general_wp {Γ : Env}
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b flipB : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hflip : flipB = 0#64 ∨ flipB = 1#64)
    (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hnaMax : biLimbs za < biMaxLimbs) (hnbMax : biLimbs zb < biMaxLimbs)
    (hfree : max (biLimbs za) (biLimbs zb) + 2 ≤ st.limbs.length - st.len)
    (hscr : biLimbs za + biLimbs zb + max (biLimbs za) (biLimbs zb) + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + max (biLimbs za) (biLimbs zb) + 2 →
      res ≠ 0#64 →
      BigInt.Denotes st' res (if flipB = 0#64 then za + zb else za - zb) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za
    let nb := biLimbs zb
    let maxn := max na nb
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64)
          (Arg.var (BitVec.ofNat 64 na), Arg.var (BitVec.ofNat 64 nb), ())) fun p =>
        Expr.let_ (Op.mk (OpCode.add i64)
          (Arg.var p.fst, Arg.var (BitVec.ofNat 64 maxn), ())) fun p =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 32, ())) fun p_1 =>
        Expr.load i64 (Arg.var p_1.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
          (Arg.var p.fst, Arg.var ld, ())) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 24, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.mul i64)
            (Arg.var (BitVec.ofNat 64 na), Arg.imm 8, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.mul i64)
            (Arg.var (BitVec.ofNat 64 nb), Arg.imm 8, ())) fun p_2 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_2.fst, ())) fun p_3 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
            (Arg.var pool, Arg.var a, Arg.var ld, ()) fun p_4 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
            (Arg.var pool, Arg.var b, Arg.var p.fst, ()) fun p_5 =>
          Expr.let_ (Op.mk (OpCode.and i64) (Arg.var p_4.fst, Arg.imm 1, ())) fun p_6 =>
          Expr.let_ (Op.mk (OpCode.and i64) (Arg.var p_5.fst, Arg.imm 1, ())) fun p_7 =>
          Expr.let_ (Op.mk (OpCode.xor i64) (Arg.var p_7.fst, Arg.var flipB, ())) fun p_8 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_6.fst, Arg.var p_8.fst, ())) fun p_9 =>
          Expr.jnz (Arg.var p_9.fst)
            (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_add"
              (Arg.var ld, Arg.var (BitVec.ofNat 64 na), Arg.var p.fst,
               Arg.var (BitVec.ofNat 64 nb), Arg.var p_3.fst, ()) fun p =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                (Arg.var pool, Arg.var p_6.fst, Arg.var p_3.fst, Arg.var p.fst, ()) fun p =>
              Expr.ret (Arg.var p.fst, ()))
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
              (Arg.var ld, Arg.var (BitVec.ofNat 64 na), Arg.var p.fst,
               Arg.var (BitVec.ofNat 64 nb), ()) fun p_10 =>
              Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, ())) fun p_11 =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var p_10.fst, Arg.var p_11.fst, ())) fun p_12 =>
              Expr.jnz (Arg.var p_12.fst) (Expr.ret (Arg.imm 1, ()))
                (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, ())) fun p_13 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i64 Ty.bool rfl)
                  (Arg.var p_10.fst, Arg.var p_13.fst, ())) fun p_14 =>
                Expr.jnz (Arg.var p_14.fst)
                  (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                    (Arg.var ld, Arg.var (BitVec.ofNat 64 na), Arg.var p.fst,
                     Arg.var (BitVec.ofNat 64 nb), Arg.var p_3.fst, ()) fun p_15 =>
                    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                      (Arg.var pool, Arg.var p_6.fst, Arg.var p_3.fst,
                        Arg.var p_15.fst, ()) fun p =>
                      Expr.ret (Arg.var p.fst, ()))
                  (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                    (Arg.var p.fst, Arg.var (BitVec.ofNat 64 nb), Arg.var ld,
                     Arg.var (BitVec.ofNat 64 na), Arg.var p_3.fst, ()) fun p =>
                    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                      (Arg.var pool, Arg.var p_8.fst, Arg.var p_3.fst, Arg.var p.fst, ()) fun p =>
                    Expr.ret (Arg.var p.fst, ())))))) m := by
  dsimp only
  let na := biLimbs za
  let nb := biLimbs zb
  let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  have hmaxToNat : (BitVec.ofNat 64 maxn).toNat = maxn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim hnbLim; omega)]
  have hneedToNat : (BitVec.ofNat 64 na + BitVec.ofNat 64 nb +
      BitVec.ofNat 64 maxn + 1#64).toNat = na + nb + maxn + 1 := by
    simp only [BitVec.toNat_add, hnaToNat, hnbToNat, hmaxToNat, show (1#64).toNat = 1 from rfl]
    unfold biOpLimbLimit at hnaLim hnbLim
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R)) m := by
    have h0 : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
        (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
         (cell64 (pool + 24#64) st.scratchPtr ⋆
          (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
           (array64 st.limbsPtr st.limbs ⋆ (array64 st.scratchPtr st.scratch ⋆ R))))))) m := by
      unfold BiPool.At BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
    rw [sep_swap12 (cell64 (pool + 16#64) _) (cell64 (pool + 24#64) _),
      sep_swap12 (cell64 (pool + 8#64) _) (cell64 (pool + 24#64) _),
      sep_swap12 (cell64 pool _) (cell64 (pool + 24#64) _),
      sep_swap12 (cell64 (pool + 16#64) _) (cell64 (pool + 32#64) _),
      sep_swap12 (cell64 (pool + 8#64) _) (cell64 (pool + 32#64) _),
      sep_swap12 (cell64 pool _) (cell64 (pool + 32#64) _)] at h0
    simpa only [sep_assoc] using h0
  generalize hRam : (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) = Ram at hmBox
  clear hRam
  sym =>
    fsteps
    ftactic =>
      clear hmBox Ram
      unfold BiPool.At BiPool.LimbsAt at hm
      obtain ⟨s1, s2, s3, s4, hs1Len, hs2Len, hs3Len, hs4Len, hsp4⟩ :
          ∃ s1 s2 s3 s4, s1.length = na ∧ s2.length = nb ∧ s3.length = maxn + 1 ∧
            na + nb + (maxn + 1) + s4.length = st.scratch.length ∧
            array64 st.scratchPtr st.scratch =
              (array64 st.scratchPtr s1 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4) :=
        ⟨st.scratch.take na, (st.scratch.drop na).take nb,
         (st.scratch.drop (na + nb)).take (maxn + 1), st.scratch.drop (na + nb + (maxn + 1)),
         List.length_take_of_le (by omega),
         by simp only [List.length_take, List.length_drop]; omega,
         by simp only [List.length_take, List.length_drop]; omega,
         by simp only [List.length_drop]; omega,
         array64_split4 st.scratchPtr st.scratch na nb (maxn + 1) (by omega)⟩
      have hpb : st.scratchPtr + BitVec.ofNat 64 na * 8 =
          st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
        bv64_ptr_mul8 st.scratchPtr (by unfold biOpLimbLimit at hnaLim; omega)
      have hpo : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
          BitVec.ofNat 64 nb * 8 =
          st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
        bv64_ptr_add_mul8 st.scratchPtr
          (by unfold biOpLimbLimit at hnaLim; omega)
          (by unfold biOpLimbLimit at hnbLim; omega)
      refine wp_call_spec hUnpack ?_
      dsimp only [vals, Arg.val]
      refine ⟨st, za, s1,
        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        cell64 (pool + 24#64) st.scratchPtr ⋆
        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
        hwf, hda, by omega,
        by rw [hsp4] at hm
           simpa only [sep_assoc] using unpack_f1_am (S1 := array64 st.scratchPtr s1)
             (by simpa only [sep_assoc] using hm), ?_⟩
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
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
        hwf, hdb, by omega,
        by rw [hpb]; simpa only [sep_assoc] using unpack_f2_am
             (PM := cell64 (pool + 8#64) _ ⋆ cell64 (pool + 16#64) _ ⋆
               cell64 (pool + 24#64) _ ⋆ cell64 (pool + 32#64) _)
             (S2 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2)
             (by simpa only [sep_assoc] using hm2), ?_⟩
      intro bBuf m3 hbBufLen hbBufVal _ hm3
      dsimp only
      clear hm hm2 hsp4
      rw [hpb] at hm3
      exact bi_add_core_after_unpack_wp hAdd hCmp hSub hPack hwf hflip hbNe0
        hnaLim hnbLim hnaMax hnbMax hfree (by omega) (by omega) hs3Len hs4Len
        haBufVal hbBufVal
        (by unfold BiPool.LimbsAt; simpa only [sep_assoc] using unpack_f3_am
              (C1 := cell64 (pool + 8#64) _) (C2 := cell64 (pool + 16#64) _)
              (C3 := cell64 (pool + 24#64) _) (C4 := cell64 (pool + 32#64) _)
              (A := array64 st.scratchPtr aBuf)
              (by simpa only [sep_assoc] using hm3)) hQ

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
              have hfl0 : flipB = 0#64 := by c0_grind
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
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; c0_grind
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; c0_grind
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
              exfalso; unfold biOpLimbLimit at hnaLim'; c0_grind
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnbLim'; c0_grind
          · ftactic =>
              refine wp_join_group (ts := [i64])
                (fun mv m' => m' = m ∧ mv.1 = BitVec.ofNat 64 maxn) ?_ ?_
              · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩
                subst hm1; subst hmv
                dsimp only [Blocks.get_here]
                exact bi_add_core_general_wp hUnpack hAdd hCmp hSub hPack hwf hflip hda hdb
                  hbNe0 hnaLim' hnbLim' hnaMax hnbMax hfree' (by omega) hm hQ
              · intro J hJ
                sym =>
                  fsteps
                  · ftactic =>
                      have hgt : nb < na := by c0_grind
                      exact ⟨rfl, by congr 1; exact (Nat.max_eq_left (by omega)).symm⟩
                  · ftactic =>
                      have hle : na ≤ nb := by c0_grind
                      exact ⟨rfl, by congr 1; exact (Nat.max_eq_right hle).symm⟩

/-! ## 12–13. `bi_add_wp` & `bi_sub_wp` -/

private noncomputable def biAddSubExpr (c : OpCode [i64, i64] [i64]) (flipImm : Int)
    (xs : Tup Val [i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i64) (Arg.var xs.snd.fst, Arg.var xs.snd.snd.fst, ())) fun p =>
  Expr.let_ (Op.mk (OpCode.and i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0, ())) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ (Op.mk (OpCode.lshr i64) (Arg.var xs.snd.fst, Arg.imm 1, ())) fun p =>
    Expr.let_ (Op.mk (OpCode.and i64)
      (Arg.var xs.snd.fst, Arg.imm 9223372036854775808, ())) fun p_1 =>
    Expr.let_ (Op.mk (OpCode.or i64) (Arg.var p.fst, Arg.var p_1.fst, ())) fun p =>
    Expr.let_ (Op.mk (OpCode.lshr i64) (Arg.var xs.snd.snd.fst, Arg.imm 1, ())) fun p_2 =>
    Expr.let_ (Op.mk (OpCode.and i64)
      (Arg.var xs.snd.snd.fst, Arg.imm 9223372036854775808, ())) fun p_3 =>
    Expr.let_ (Op.mk (OpCode.or i64) (Arg.var p_2.fst, Arg.var p_3.fst, ())) fun p_4 =>
    Expr.let_ (Op.mk c (Arg.var p.fst, Arg.var p_4.fst, ())) fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
      (Arg.var xs.fst, Arg.var p.fst, ()) fun p => Expr.ret (Arg.var p.fst, ()))
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_add_core"
      (Arg.var xs.fst, Arg.var xs.snd.fst, Arg.var xs.snd.snd.fst, Arg.imm flipImm, ()) fun p =>
      Expr.ret (Arg.var p.fst, ()))

private theorem wp_addsub_binop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (c : OpCode [i64, i64] [i64]) (opBv : BitVec 64 → BitVec 64 → BitVec 64)
    (hc : (c = OpCode.add i64 ∧ opBv = HAdd.hAdd) ∨ (c = OpCode.sub i64 ∧ opBv = HSub.hSub))
    (u1 u2 : BitVec 64) (k : Tup Val [i64] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (opBv u1 u2, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk c (Arg.var u1, Arg.var u2, ())) k) m := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · sym => fsteps; exact hk
  · sym => fsteps; exact hk

private theorem bi_addsub_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hCore : Γ.Has "bi_add_core" biAddCoreSpec)
    (c : OpCode [i64, i64] [i64]) (opBv : BitVec 64 → BitVec 64 → BitVec 64)
    (opInt : Int → Int → Int) (flipImm : Int) (flipB : BitVec 64)
    (hcOp : (c = OpCode.add i64 ∧ opBv = HAdd.hAdd) ∨ (c = OpCode.sub i64 ∧ opBv = HSub.hSub))
    (hInline : ∀ {a b : Int}, isInlineInt a → isInlineInt b →
      (opBv (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = opInt a b)
    (hFlip : (IntCast.intCast flipImm : BitVec 64) = flipB)
    (hCtor : flipB = 0#64 ∨ flipB = 1#64)
    (hMatch : ∀ a b : Int, (if flipB = 0#64 then a + b else a - b) = opInt a b) :
    ∀ (xs : Tup Val [i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      (∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
        let na := biLimbs za
        let nb := biLimbs zb
        let maxn := max na nb
        st.Wf ∧ BigInt.Denotes st xs.snd.fst za ∧ BigInt.Denotes st xs.snd.snd.fst zb ∧
        na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
        maxn + 2 ≤ st.freeLimbs ∧ na + nb + maxn + 1 ≤ st.scratch.length ∧
        (BiPool.At xs.fst st ⋆ R) m ∧
        ∀ res st' m',
          st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 2 →
          res ≠ 0#64 → BigInt.Denotes st' res (opInt za zb) →
          (BiPool.At xs.fst st' ⋆ R) m' → Q (res, ()) m') →
      wp Γ Q X (biAddSubExpr c flipImm xs) m := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let maxn := max (biLimbs za) (biLimbs zb)
  have hfree' : maxn + 2 ≤ st.freeLimbs := hfree
  dsimp only [biAddSubExpr]
  sym =>
    fsteps
    · ftactic =>
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by c0_grind
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        rcases hda with ⟨_, haEq⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, hbEq⟩ | ⟨hni, _⟩
          · subst haEq; subst hbEq
            have hres : (opBv ((encodeInline za >>> 1#64) ||| (encodeInline za &&& biSignBit))
                ((encodeInline zb >>> 1#64) ||| (encodeInline zb &&& biSignBit))).toInt =
                opInt za zb := by
              rw [encodeInline_sx hia, encodeInline_sx hib]; exact hInline hia hib
            apply wp_addsub_binop c opBv hcOp
            refine wp_call_spec hFrom ?_
            dsimp only [vals, Arg.val]
            refine ⟨st, R, hwf, by omega, hm, ?_⟩
            intro res st' m' hwf' hExt hlen' hne' hden' hm'
            have hden'' : BigInt.Denotes st' res (opInt za zb) := by
              change BigInt.Denotes st' res (opBv
                ((encodeInline za >>> 1#64) ||| (encodeInline za &&& biSignBit))
                ((encodeInline zb >>> 1#64) ||| (encodeInline zb &&& biSignBit))).toInt at hden'
              rwa [hres] at hden'
            exact hQ res st' m' hwf' hExt (by omega) hne' hden'' hm'
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        refine wp_call_spec hCore ?_
        dsimp only [vals, Arg.val]
        rw [show (IntCast.intCast flipImm : BitVec 64) = flipB from hFlip]
        refine ⟨st, za, zb, R, hwf, hCtor, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, ?_⟩
        dsimp only
        intro res st' m' hwf' hExt hlen' hne' hden' hm'
        rw [hMatch] at hden'
        exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

theorem bi_add_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hCore : Γ.Has "bi_add_core" biAddCoreSpec) :
    ∀ xs m Q X, biAddSpec xs m Q X → Func.wp Γ bi_add.body xs m Q X :=
  fun xs m Q X h => by
    dsimp only [Func.wp, bi_add, bi_add_body]
    exact bi_addsub_wp Γ hFrom hCore (OpCode.add i64) HAdd.hAdd HAdd.hAdd 0 0#64
      (Or.inl ⟨rfl, rfl⟩) (fun ha hb => bv64_ofInt_add_inline ha hb) rfl (Or.inl rfl)
      (fun _ _ => rfl) xs m Q X h

theorem bi_sub_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hCore : Γ.Has "bi_add_core" biAddCoreSpec) :
    ∀ xs m Q X, biSubSpec xs m Q X → Func.wp Γ bi_sub.body xs m Q X :=
  fun xs m Q X h => by
    dsimp only [Func.wp, bi_sub, bi_sub_body]
    exact bi_addsub_wp Γ hFrom hCore (OpCode.sub i64) HSub.hSub HSub.hSub 1 1#64
      (Or.inr ⟨rfl, rfl⟩) (fun ha hb => bv64_ofInt_sub_inline ha hb) rfl (Or.inr rfl)
      (fun _ _ => by simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]) xs m Q X h

/-! ## 14. `bi_mul_wp` -/

private theorem bi_mul_general_wp {Γ : Env}
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hnaMax : biLimbs za < biMaxLimbs) (hnbMax : biLimbs zb < biMaxLimbs)
    (hfree : biLimbs za + biLimbs zb + 1 ≤ st.freeLimbs)
    (hscr : 2 * (biLimbs za + biLimbs zb) ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + biLimbs za + biLimbs zb + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (za * zb) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za
    let nb := biLimbs zb
    wp Γ Q X
      (Expr.load i64 (Arg.var (pool + 32#64)) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
          (Arg.var (2#64 * (BitVec.ofNat 64 na + BitVec.ofNat 64 nb)), Arg.var ld, ())) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 24, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var (BitVec.ofNat 64 na), Arg.imm 8, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.mul i64)
            (Arg.var (BitVec.ofNat 64 nb), Arg.imm 8, ())) fun p_1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_1.fst, ())) fun p_2 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
            (Arg.var pool, Arg.var a, Arg.var ld, ()) fun p_3 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
            (Arg.var pool, Arg.var b, Arg.var p.fst, ()) fun p_4 =>
          Expr.let_ (Op.mk (OpCode.and i64) (Arg.var p_3.fst, Arg.imm 1, ())) fun p_5 =>
          Expr.let_ (Op.mk (OpCode.and i64) (Arg.var p_4.fst, Arg.imm 1, ())) fun p_6 =>
          Expr.let_ (Op.mk (OpCode.xor i64) (Arg.var p_5.fst, Arg.var p_6.fst, ())) fun p_7 =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
            (Arg.var ld, Arg.var (BitVec.ofNat 64 na), Arg.var p.fst,
             Arg.var (BitVec.ofNat 64 nb), Arg.var p_2.fst, ()) fun p =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
            (Arg.var pool, Arg.var p_7.fst, Arg.var p_2.fst, Arg.var p.fst, ()) fun p =>
          Expr.ret (Arg.var p.fst, ()))) m := by
  dsimp only
  let na := biLimbs za
  let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have ⟨hrBit, _, hrVal⟩ := bi_mul_sign_mag haNe0 hbNe0
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R)) m := by
    have h0 : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
        (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
         (cell64 (pool + 24#64) st.scratchPtr ⋆
          (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
           (array64 st.limbsPtr st.limbs ⋆ (array64 st.scratchPtr st.scratch ⋆ R))))))) m := by
      unfold BiPool.At BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
    rw [sep_swap12 (cell64 (pool + 16#64) _) (cell64 (pool + 24#64) _),
      sep_swap12 (cell64 (pool + 8#64) _) (cell64 (pool + 24#64) _),
      sep_swap12 (cell64 pool _) (cell64 (pool + 24#64) _),
      sep_swap12 (cell64 (pool + 16#64) _) (cell64 (pool + 32#64) _),
      sep_swap12 (cell64 (pool + 8#64) _) (cell64 (pool + 32#64) _),
      sep_swap12 (cell64 pool _) (cell64 (pool + 32#64) _)] at h0
    simpa only [sep_assoc] using h0
  generalize hRmul : (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) = Rmul at hmBox
  clear hRmul
  sym =>
    fsteps
    ftactic =>
      clear hmBox Rmul
      unfold BiPool.At BiPool.LimbsAt at hm
      obtain ⟨s1, s2, s3, s4, hs1Len, hs2Len, hs3Len, hs4Len, hsp4⟩ :
          ∃ s1 s2 s3 s4, s1.length = na ∧ s2.length = nb ∧ s3.length = na + nb ∧
            na + nb + (na + nb) + s4.length = st.scratch.length ∧
            array64 st.scratchPtr st.scratch =
              (array64 st.scratchPtr s1 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (na + nb)))) s4) :=
        ⟨st.scratch.take na, (st.scratch.drop na).take nb,
         (st.scratch.drop (na + nb)).take (na + nb), st.scratch.drop (na + nb + (na + nb)),
         List.length_take_of_le (by omega),
         by simp only [List.length_take, List.length_drop]; omega,
         by simp only [List.length_take, List.length_drop]; omega,
         by simp only [List.length_drop]; omega,
         array64_split4 st.scratchPtr st.scratch na nb (na + nb) (by omega)⟩
      have hpb : st.scratchPtr + BitVec.ofNat 64 na * 8 =
          st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
        bv64_ptr_mul8 st.scratchPtr (by unfold biOpLimbLimit at hnaLim; omega)
      have hpo : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
          BitVec.ofNat 64 nb * 8 =
          st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
        bv64_ptr_add_mul8 st.scratchPtr
          (by unfold biOpLimbLimit at hnaLim; omega)
          (by unfold biOpLimbLimit at hnbLim; omega)
      refine wp_call_spec hUnpack ?_
      dsimp only [vals, Arg.val]
      refine ⟨st, za, s1,
        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        cell64 (pool + 24#64) st.scratchPtr ⋆
        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (na + nb)))) s4 ⋆ R,
        hwf, hda, by omega,
        by rw [hsp4] at hm
           simpa only [sep_assoc] using unpack_f1_am (S1 := array64 st.scratchPtr s1)
             (by simpa only [sep_assoc] using hm), ?_⟩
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
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (na + nb)))) s4 ⋆ R,
        hwf, hdb, by omega,
        by rw [hpb]; simpa only [sep_assoc] using unpack_f2_am
             (PM := cell64 (pool + 8#64) _ ⋆ cell64 (pool + 16#64) _ ⋆
               cell64 (pool + 24#64) _ ⋆ cell64 (pool + 32#64) _)
             (S2 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2)
             (by simpa only [sep_assoc] using hm2), ?_⟩
      intro bBuf m3 hbBufLen hbBufVal _ hm3
      dsimp only
      clear hm hm2
      rw [hpb] at hm3
      have hm3L : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (na + nb)))) s4 ⋆ R) m3 := by
        unfold BiPool.LimbsAt
        simpa only [sep_assoc] using unpack_f3_am
          (C1 := cell64 (pool + 8#64) _) (C2 := cell64 (pool + 16#64) _)
          (C3 := cell64 (pool + 24#64) _) (C4 := cell64 (pool + 32#64) _)
          (A := array64 st.scratchPtr aBuf) (by simpa only [sep_assoc] using hm3)
      clear hm3
      have hanegEq := bv64_hdr_sign_bit (z := za) hnaMax
      have hbnegEq := bv64_hdr_sign_bit (z := zb) hnbMax
      refine wp_call_spec hMul ?_
      dsimp only [vals, Arg.val]
      refine ⟨aBuf, bBuf, s3,
        BiPool.LimbsAt pool st ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (na + nb)))) s4 ⋆ R,
        by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
        by rw [hnaToNat, hnbToNat]; omega,
        by rw [hnaToNat, hnbToNat]; unfold biOpLimbLimit at hnaLim hnbLim; omega,
        by rw [hpb, hpo]; exact scr4_for_sub12 hm3L, ?_⟩
      dsimp only [lift2, Arg.val]
      intro outBuf m4 houtLen htnLe houtVal hm4
      clear hm3L
      rw [hpb, hpo] at hm4
      rw [hnaToNat, hnbToNat, haBufVal, hbBufVal] at htnLe houtVal ⊢
      have hprodLimbs : biLimbs (za * zb) ≤ na + nb := biLimbs_mul_le za zb
      have hprodMax : biLimbs (za * zb) < biMaxLimbs := by
        unfold biOpLimbLimit at hnaLim hnbLim; unfold biMaxLimbs; omega
      have habsMul : za.natAbs * zb.natAbs = (za * zb).natAbs := (Int.natAbs_mul za zb).symm
      rw [habsMul] at htnLe houtVal hrVal ⊢
      rw [hpb, hpo, hanegEq, hbnegEq]
      refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := na + nb + 1)
        hPack hwf hrBit (by omega) (by omega) (by omega) hs4Len (by omega)
        (by unfold biOpLimbLimit at hnaLim hnbLim; omega) houtVal hrVal hprodMax
        (by unfold PoolState.freeLimbs at hfree ⊢; omega) (by omega) (scr4_repack12 hm4)
        (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
          hQ res st' m' hwf' hExt (by omega) hne' hden' hm')

private theorem bi_mul_inline_wp {Γ : Env}
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    {pool aNeg bNeg amag bmag : Val i64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hfree : 3 ≤ st.limbs.length - st.len)
    (haneg : aNeg = if za < 0 then 1#64 else 0#64)
    (hbneg : bNeg = if zb < 0 then 1#64 else 0#64)
    (hamagEq : amag.toNat = za.natAbs) (hbmagEq : bmag.toNat = zb.natAbs)
    (hum : (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat +
      2 ^ 64 * (BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64)).toNat = za.natAbs * zb.natAbs)
    (hrBit : ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 0#64 ∨
      ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 1#64)
    (hrSgn : ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) =
      if za * zb < 0 then 1#64 else 0#64)
    (hrVal : (if ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 0#64
      then (↑(za.natAbs * zb.natAbs) : Int) else -↑(za.natAbs * zb.natAbs)) = za * zb)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + 3 →
      res ≠ 0#64 → BigInt.Denotes st' res (za * zb) → (BiPool.At pool st' ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.xor i64) (Arg.var aNeg, Arg.var bNeg, ())) fun p =>
      Expr.let_ (Op.mk (OpCode.umulw 64) (Arg.var amag, Arg.var bmag, ())) fun p_1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var p_1.snd.fst, Arg.imm 0, ())) fun p_2 =>
      Expr.jnz (Arg.var p_2.fst)
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_from_mag1"
          (Arg.var pool, Arg.var p.fst, Arg.var p_1.fst, ()) fun p =>
          Expr.ret (Arg.var p.fst, ()))
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 8, ())) fun p_3 =>
        Expr.load i64 (Arg.var p_3.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 16, ())) fun p_4 =>
        Expr.load i64 (Arg.var p_4.fst) fun ld_1 =>
        Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var ld_1, Arg.var ld, ())) fun p_5 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var p_5.fst, Arg.imm 3, ())) fun p_6 =>
        Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 0, ()))
          (Expr.load i64 (Arg.var pool) fun ld_2 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ld, Arg.imm 8, ())) fun p_7 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_2, Arg.var p_7.fst, ())) fun p_8 =>
          Expr.let_ (Op.mk (OpCode.or i64) (Arg.imm 4, Arg.var p.fst, ())) fun p =>
          Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_8.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_2, Arg.var p.fst, ())) fun p =>
            Expr.store (t := i64) (Arg.var p_1.fst) (Arg.var p.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 2, ())) fun p =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_2, Arg.var p.fst, ())) fun p =>
              Expr.store (t := i64) (Arg.var p_1.snd.fst) (Arg.var p.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 3, ())) fun p =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 8, ())) fun p_9 =>
                Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_9.fst)
                  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p =>
                  Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                  Expr.ret (Arg.var p.fst, ())))))))) m := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hrnegEq : aNeg ^^^ bNeg =
      (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
    rw [haneg, hbneg]
  sym =>
    fsteps
    · ftactic =>
        let lo := amag * bmag
        have hloEq : lo.toNat = za.natAbs * zb.natAbs := by
          have hloBv : lo.toNat = (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat := by
            simp only [lo, BitVec.toNat_mul, BitVec.toNat_ofNat, hamagEq, hbmagEq]
          have hhi0 : (BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64)).toNat = 0 := by
            rw [Nat.shiftRight_eq_div_pow, ← hamagEq, ← hbmagEq, hc]; rfl
          rw [hhi0, Nat.mul_zero, Nat.add_zero] at hum
          rw [hloBv]; exact hum
        refine wp_call_spec hMag1 ?_
        dsimp only [vals, Arg.val, lift2]
        unfold BiPool.At at hm
        refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf,
          by change (aNeg ^^^ bNeg) = 0#64 ∨ (aNeg ^^^ bNeg) = 1#64
             rw [hrnegEq]; exact hrBit,
          by unfold PoolState.freeLimbs; omega,
          by simpa only [sep_assoc] using hm, ?_⟩
        dsimp only
        intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
        have hzEq : (if (aNeg ^^^ bNeg) = 0#64 then (lo.toNat : Int) else -(lo.toNat : Int)) =
            za * zb := by rw [hrnegEq, hloEq]; exact hrVal
        have hden'' : BigInt.Denotes st' res (za * zb) := by
          change BigInt.Denotes st' res
            (if (aNeg ^^^ bNeg) = 0#64 then (lo.toNat : Int) else -(lo.toNat : Int)) at hden'
          rwa [hzEq] at hden'
        refine hQ res st' m' hwf' hExt (by omega) hne' hden'' ?_
        unfold BiPool.At; rw [hExt.2.1, hscrEq]; simpa only [sep_assoc] using hm'
    · ftactic =>
        have hhiNe : BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64) ≠ 0#64 := hc
        unfold BiPool.At BiPool.LimbsAt at hm
        have hm0 : (cell64 pool st.limbsPtr ⋆
            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            array64 st.limbsPtr st.limbs ⋆
            (cell64 (pool + 24#64) st.scratchPtr ⋆
             cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             array64 st.scratchPtr st.scratch ⋆ R)) m := by
          have h0 : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
              (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
               (cell64 (pool + 24#64) st.scratchPtr ⋆
                (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                 (array64 st.limbsPtr st.limbs ⋆
                  (array64 st.scratchPtr st.scratch ⋆ R))))))) m := by
            simpa only [sep_assoc] using hm
          rw [sep_swap12 (cell64 (pool + 32#64) _) (array64 st.limbsPtr st.limbs),
            sep_swap12 (cell64 (pool + 24#64) _) (array64 st.limbsPtr st.limbs)] at h0
          simpa only [sep_assoc] using h0
        clear hm
        generalize hRmi : (cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R) = Rmi at hm0
        sym =>
          fsteps
          ftactic =>
            rename_i m1 pk0 hpk0 _ _ m2 pk1 hpk1 _ _ m3 pk2 hpk2 _ _ m4 hm4
            have hpk2Len : pk2.length = st.limbs.length := by
              rw [hpk2, hpk1, hpk0]; simp only [List.length_set]
            have hmulEq : (amag * bmag).toNat +
                2 ^ 64 * (BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64)).toNat =
                (za * zb).natAbs := by
              rw [Int.natAbs_mul]
              have h1 : (amag * bmag).toNat = (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat := by
                simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hamagEq, hbmagEq]
              have h2 : BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64) =
                  BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64) := by
                simp only [hamagEq, hbmagEq, Nat.shiftRight_eq_div_pow]
              rw [h1, h2]; exact hum
            have ⟨hwf', hExt, hresNe, hden'⟩ := bi_mul_inline_2limb_denotes
              (rneg := aNeg ^^^ bNeg) hwf (by omega)
              (by rw [hrnegEq]; exact hrBit)
              (by rw [hrnegEq]; exact hrSgn) hhiNe hmulEq
            rw [← hpk0, ← hpk1, ← hpk2] at hwf' hExt hden'
            have hlenBv := bv64_ofNat_add_nat st.len 3
            refine hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64)
              { st with len := st.len + 3, limbs := pk2 } m4 hwf' hExt
              (by dsimp only; omega) hresNe hden' ?_
            rw [← hRmi, hlenBv] at hm4
            unfold BiPool.At BiPool.LimbsAt; dsimp only
            rw [hpk2Len]
            have h0 : (cell64 pool st.limbsPtr ⋆
                (cell64 (pool + 8#64) (BitVec.ofNat 64 (st.len + 3)) ⋆
                 (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                  (array64 st.limbsPtr pk2 ⋆
                   (cell64 (pool + 24#64) st.scratchPtr ⋆
                    (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                     (array64 st.scratchPtr st.scratch ⋆ R))))))) m4 := by
              simpa only [sep_assoc] using hm4
            rw [sep_swap12 (array64 st.limbsPtr pk2) (cell64 (pool + 24#64) _),
              sep_swap12 (array64 st.limbsPtr pk2) (cell64 (pool + 32#64) _)] at h0
            simpa only [sep_assoc] using h0

theorem bi_mul_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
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
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; c0_grind
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; c0_grind
        have ⟨hrBit, hrSgn, hrVal⟩ := bi_mul_sign_mag haNe0 hbNe0
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by c0_grind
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
                exact bi_mul_inline_wp hMag1 hwf (by omega) haneg hbneg hamagEq hbmagEq
                  hum hrBit hrSgn hrVal hm
                  (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
                    hQ res st' m' hwf' hExt (by omega) hne' hden' hm')
              · exact inline_mag_join_wp hbneg hbmag
            · exact inline_mag_join_wp haneg hamag
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; c0_grind
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; c0_grind
        refine wp_call_spec hLen ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, za, R, hwf, hda, hm, ?_⟩
        refine wp_call_spec hLen ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
        sym =>
          fsteps
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnaLim'; c0_grind
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnbLim'; c0_grind
          · ftactic =>
              exact bi_mul_general_wp hUnpack hMul hPack hwf hda hdb haNe0 hbNe0
                hnaLim' hnbLim' hnaMax hnbMax hfree (by omega) hm hQ

end

end LeanQbe.T.Std.BigNum.Proofs
