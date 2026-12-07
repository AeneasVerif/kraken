module

public import LeanQbe.T.WfLemmas
public import LeanQbe.T.Examples.Crypto.X25519.Proofs1
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.FlatLemmas

/-!
# RFC 7748 X25519 Top-Level Functional Correctness & `ModuleOk` (`Proofs2`)

Proves end-to-end functional correctness (`<= std3`, `0` `sorry`) of:
- `ladderArithK_spec`: single Montgomery ladder differential-add-and-double step matching
  `Spec.ladderArith`.
- `x25519Scalarmult_correct`: full 255-step Montgomery ladder + clamping + Fermat inversion
  matching `Spec.x25519Nat`.
- `x25519Bytes_correct`: 6-argument byte-buffer wrapper matching `Spec.x25519Spec` bit-for-bit.
- `x25519Mod_ok`: closed `ModuleOk x25519Env x25519Mod` certificate across all 11 functions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.X25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum LeanQbe.T.Examples.Native.Curve25519Limbs

public section

/-! ## 1. Montgomery Ladder Step & `x25519_scalarmult` Functional Proof -/

private theorem callFeSqr_step2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSqr : ∀ args m Q X, feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (a0 a1 a2 a3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val Cont rs)
    (hk : ∀ y0 y1 y2 y3 : BitVec 64,
      limbsVal [y0, y1, y2, y3] = feSqr (limbsVal [a0, a1, a2, a3]) →
      limbsVal [y0, y1, y2, y3] < p25519 →
      wp Γ Q X (k (y0, y1, y2, y3, ())) m) :
    wp Γ Q X (.call "fe_sqr" (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
      (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m := by
  let P : Post [i64, i64, i64, i64] := fun (y0, y1, y2, y3, ()) m' =>
    m' = m ∧ limbsVal [y0, y1, y2, y3] = feSqr (limbsVal [a0, a1, a2, a3]) ∧
    limbsVal [y0, y1, y2, y3] < p25519
  exact ⟨P, fun _ _ _ _ => False,
    hSqr (a0, a1, a2, a3, ()) m P _ (fun y0 y1 y2 y3 h1 h2 => ⟨rfl, h1, h2⟩),
    fun ⟨y0, y1, y2, y3, ⟨⟩⟩ _ hP => hP.1 ▸ hk y0 y1 y2 y3 hP.2.1 hP.2.2,
    fun _ _ _ _ hx => nomatch hx⟩

private theorem callFeMulA24_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hA24 : ∀ args m Q X, feMulA24Spec args m Q X →
      Γ "fe_mul_a24" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (a0 a1 a2 a3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val Cont rs)
    (hk : ∀ y0 y1 y2 y3 : BitVec 64,
      limbsVal [y0, y1, y2, y3] = feMulA24 (limbsVal [a0, a1, a2, a3]) →
      limbsVal [y0, y1, y2, y3] < p25519 →
      wp Γ Q X (k (y0, y1, y2, y3, ())) m) :
    wp Γ Q X (.call "fe_mul_a24" (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
      (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m := by
  let P : Post [i64, i64, i64, i64] := fun (y0, y1, y2, y3, ()) m' =>
    m' = m ∧ limbsVal [y0, y1, y2, y3] = feMulA24 (limbsVal [a0, a1, a2, a3]) ∧
    limbsVal [y0, y1, y2, y3] < p25519
  exact ⟨P, fun _ _ _ _ => False,
    hA24 (a0, a1, a2, a3, ()) m P _ (fun y0 y1 y2 y3 h1 h2 => ⟨rfl, h1, h2⟩),
    fun ⟨y0, y1, y2, y3, ⟨⟩⟩ _ hP => hP.1 ▸ hk y0 y1 y2 y3 hP.2.1 hP.2.2,
    fun _ _ _ _ hx => nomatch hx⟩

private theorem callFeInv_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hInv : ∀ args m Q X, feInvSpec args m Q X →
      Γ "fe_inv" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (z0 z1 z2 z3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val Cont rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 →
      limbsVal [r0, r1, r2, r3] = feInvChain (limbsVal [z0, z1, z2, z3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      (array64 tmp tmp1 ⋆ R) m' →
      wp Γ Q X (k (r0, r1, r2, r3, ())) m') :
    wp Γ Q X (.call "fe_inv" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
      (Arg.var tmp, Arg.var z0, Arg.var z1, Arg.var z2, Arg.var z3, ()) k) m := by
  let P : Post [i64, i64, i64, i64] := fun (r0, r1, r2, r3, ()) m' =>
    ∃ tmp1 : List (BitVec 64),
      tmp1.length = 4 ∧
      limbsVal [r0, r1, r2, r3] = feInvChain (limbsVal [z0, z1, z2, z3]) ∧
      limbsVal [r0, r1, r2, r3] < p25519 ∧
      (array64 tmp tmp1 ⋆ R) m'
  exact ⟨P, fun _ _ _ _ => False,
    hInv (tmp, z0, z1, z2, z3, ()) m P _ ⟨tmp0, R, htmp0, hm,
      fun r0 r1 r2 r3 tmp1 m' hl hv hlt hm' => ⟨tmp1, hl, hv, hlt, hm'⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ m' ⟨tmp1, hl, hv, hlt, hm'⟩ => hk r0 r1 r2 r3 tmp1 m' hl hv hlt hm',
    fun _ _ _ _ hx => nomatch hx⟩

theorem ladderArithK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSqr : ∀ args m Q X, feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hMul : ∀ args m Q X, feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hA24 : ∀ args m Q X, feMulA24Spec args m Q X →
      Γ "fe_mul_a24" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hAdd : ∀ args m Q X, feAddPtSpec args m Q X →
      Γ "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSub : ∀ args m Q X, feSubPtSpec args m Q X →
      Γ "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm0 : (array64 tmp tmp0 ⋆ R) m)
    (x1_0 x1_1 x1_2 x1_3 x2_0 x2_1 x2_2 x2_3 z2_0 z2_1 z2_2 z2_3
      x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 : BitVec 64)
    (hx2 : limbsVal [x2_0, x2_1, x2_2, x2_3] < p25519)
    (hz2 : limbsVal [z2_0, z2_1, z2_2, z2_3] < p25519)
    (hx3 : limbsVal [x3_0, x3_1, x3_2, x3_3] < p25519)
    (hz3 : limbsVal [z3_0, z3_1, z3_2, z3_3] < p25519)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ (nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
             nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 : BitVec 64)
            (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 →
      (limbsVal [nx2_0, nx2_1, nx2_2, nx2_3],
       limbsVal [nz2_0, nz2_1, nz2_2, nz2_3],
       limbsVal [nx3_0, nx3_1, nx3_2, nx3_3],
       limbsVal [nz3_0, nz3_1, nz3_2, nz3_3]) =
        ladderArith
          (limbsVal [x1_0, x1_1, x1_2, x1_3])
          (limbsVal [x2_0, x2_1, x2_2, x2_3])
          (limbsVal [z2_0, z2_1, z2_2, z2_3])
          (limbsVal [x3_0, x3_1, x3_2, x3_3])
          (limbsVal [z3_0, z3_1, z3_2, z3_3]) →
      limbsVal [nx2_0, nx2_1, nx2_2, nx2_3] < p25519 →
      limbsVal [nz2_0, nz2_1, nz2_2, nz2_3] < p25519 →
      limbsVal [nx3_0, nx3_1, nx3_2, nx3_3] < p25519 →
      limbsVal [nz3_0, nz3_1, nz3_2, nz3_3] < p25519 →
      (array64 tmp tmp1 ⋆ R) m' →
      wp Γ Q X (k nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
                  nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3) m') :
    wp Γ Q X (ladderArithK tmp x1_0 x1_1 x1_2 x1_3 x2_0 x2_1 x2_2 x2_3
      z2_0 z2_1 z2_2 z2_3 x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 k) m := by
  unfold ladderArithK
  refine callFeAddK_spec hAdd htmp0 hm0 x2_0 x2_1 x2_2 x2_3 z2_0 z2_1 z2_2 z2_3 hx2 hz2 _
    fun a0 a1 a2 a3 m1 hA hAlt hm1 => ?_
  refine callFeSqr_step2 hSqr a0 a1 a2 a3 _ fun aa0 aa1 aa2 aa3 hAA hAAlt => ?_
  refine callFeSubK_spec hSub rfl hm1 x2_0 x2_1 x2_2 x2_3 z2_0 z2_1 z2_2 z2_3 hx2 hz2 _
    fun b0 b1 b2 b3 m2 hB hBlt hm2 => ?_
  refine callFeSqr_step2 hSqr b0 b1 b2 b3 _ fun bb0 bb1 bb2 bb3 hBB hBBlt => ?_
  refine callFeSubK_spec hSub rfl hm2 aa0 aa1 aa2 aa3 bb0 bb1 bb2 bb3 hAAlt hBBlt _
    fun e0 e1 e2 e3 m3 hE _ hm3 => ?_
  refine callFeAddK_spec hAdd rfl hm3 x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 hx3 hz3 _
    fun c0 c1 c2 c3 m4 hC _ hm4 => ?_
  refine callFeSubK_spec hSub rfl hm4 x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 hx3 hz3 _
    fun d0 d1 d2 d3 m5 hD _ hm5 => ?_
  refine callFeMulK_spec hMul rfl hm5 d0 d1 d2 d3 a0 a1 a2 a3 _
    fun da0 da1 da2 da3 m6 hDA hDAlt hm6 => ?_
  refine callFeMulK_spec hMul rfl hm6 c0 c1 c2 c3 b0 b1 b2 b3 _
    fun cb0 cb1 cb2 cb3 m7 hCB hCBlt hm7 => ?_
  refine callFeAddK_spec hAdd rfl hm7 da0 da1 da2 da3 cb0 cb1 cb2 cb3 hDAlt hCBlt _
    fun s0 s1 s2 s3 m8 hS _ hm8 => ?_
  refine callFeSqr_step2 hSqr s0 s1 s2 s3 _ fun nx3_0 nx3_1 nx3_2 nx3_3 hnx3 hnx3_lt => ?_
  refine callFeSubK_spec hSub rfl hm8 da0 da1 da2 da3 cb0 cb1 cb2 cb3 hDAlt hCBlt _
    fun df0 df1 df2 df3 m9 hDF _ hm9 => ?_
  refine callFeSqr_step2 hSqr df0 df1 df2 df3 _ fun sq0 sq1 sq2 sq3 hSQ _ => ?_
  refine callFeMulK_spec hMul rfl hm9 x1_0 x1_1 x1_2 x1_3 sq0 sq1 sq2 sq3 _
    fun nz3_0 nz3_1 nz3_2 nz3_3 m10 hnz3 hnz3_lt hm10 => ?_
  refine callFeMulK_spec hMul rfl hm10 aa0 aa1 aa2 aa3 bb0 bb1 bb2 bb3 _
    fun nx2_0 nx2_1 nx2_2 nx2_3 m11 hnx2 hnx2_lt hm11 => ?_
  refine callFeMulA24_step hA24 e0 e1 e2 e3 _ fun ae0 ae1 ae2 ae3 hAE hAElt => ?_
  refine callFeAddK_spec hAdd rfl hm11 aa0 aa1 aa2 aa3 ae0 ae1 ae2 ae3 hAAlt hAElt _
    fun aae0 aae1 aae2 aae3 m12 hAAE _ hm12 => ?_
  refine callFeMulK_spec hMul rfl hm12 e0 e1 e2 e3 aae0 aae1 aae2 aae3 _
    fun nz2_0 nz2_1 nz2_2 nz2_3 m13 hnz2 hnz2_lt hm13 => ?_
  refine hk nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
    nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 [e0, e1, e2, e3] m13 rfl ?_
    hnx2_lt hnz2_lt hnx3_lt hnz3_lt hm13
  unfold ladderArith
  dsimp only []
  rw [hnx2, hnz2, hnx3, hnz3, hAAE, hAE, hSQ, hDF, hS, hCB, hDA, hD, hC, hE, hBB, hB, hAA, hA]

private theorem bv64_bit_cases {x : BitVec 64} (hx : x.toNat < 2) : x = 0#64 ∨ x = 1#64 := by
  by_cases h0 : x.toNat = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq (show x.toNat = 1 by omega))

private theorem xor_bit_toNat {a b : BitVec 64} (ha : a.toNat < 2) (hb : b.toNat < 2) :
    (a ^^^ b).toNat = (if a.toNat = b.toNat then 0 else 1) ∧ (a ^^^ b).toNat < 2 := by
  rcases bv64_bit_cases ha with rfl | rfl <;>
    rcases bv64_bit_cases hb with rfl | rfl <;> decide

theorem x25519Scalarmult_correct (Γ : Env)
    (hSqr : ∀ args m Q X, feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hMul : ∀ args m Q X, feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hA24 : ∀ args m Q X, feMulA24Spec args m Q X →
      Γ "fe_mul_a24" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hAdd : ∀ args m Q X, feAddPtSpec args m Q X →
      Γ "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSub : ∀ args m Q X, feSubPtSpec args m Q X →
      Γ "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hCsw : ∀ args m Q X, feCswap2Spec args m Q X →
      Γ "fe_cswap2" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hInv : ∀ args m Q X, feInvSpec args m Q X →
      Γ "fe_inv" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X, x25519ScalarmultSpec args m Q X →
      Func.spec Γ x25519Scalarmult args m Q X := by
  rintro ⟨out, pscalar, pu, ⟨⟩⟩ m Q X ⟨ss, us, out0, R, hss, hus, hout0, hm, hQ⟩
  obtain ⟨s0, s1, s2, s3, rfl⟩ := list4_bv_eq hss
  obtain ⟨u0, u1, u2, u3, rfl⟩ := list4_bv_eq hus
  let ssL := [s0, s1, s2, s3]
  let usL := [u0, u1, u2, u3]
  let R_rest : Mem 64 → Prop := array64 pscalar ssL ⋆ array64 pu usL ⋆ R
  dsimp only [Func.spec, Func.wp, x25519Scalarmult]
  refine load4K_spec s0 s1 s2 s3 (R := array64 out out0 ⋆ array64 pu usL ⋆ R) (sep_ac hm) ?_
  refine load4K_spec u0 u1 u2 u3 (R := array64 out out0 ⋆ array64 pscalar ssL ⋆ R) (sep_ac hm) ?_
  refine clampScalar4K_spec s0 s1 s2 s3 _ fun k0 k1 k2 k3 hkNat => ?_
  refine decodeU4K_spec u0 u1 u2 u3 _ fun x1_0 x1_1 x1_2 x1_3 hx1Nat hx1Lt => ?_
  let kNat := limbsVal [k0, k1, k2, k3]
  let x1Nat := limbsVal [x1_0, x1_1, x1_2, x1_3]
  let finalSt := ladderLoop kNat x1Nat 255 ⟨1, 0, x1Nat, 1, 0⟩
  refine wp_loop_break_group
    (fun (fx2_0, fx2_1, fx2_2, fx2_3, fz2_0, fz2_1, fz2_2, fz2_3,
          fx3_0, fx3_1, fx3_2, fx3_3, fz3_0, fz3_1, fz3_2, fz3_3, fswap, ()) m1 =>
      fswap.toNat < 2 ∧
      (∃ tmpL, tmpL.length = 4 ∧ (array64 out tmpL ⋆ R_rest) m1) ∧
      LadderState.mk
        (limbsVal [fx2_0, fx2_1, fx2_2, fx2_3])
        (limbsVal [fz2_0, fz2_1, fz2_2, fz2_3])
        (limbsVal [fx3_0, fx3_1, fx3_2, fx3_3])
        (limbsVal [fz3_0, fz3_1, fz3_2, fz3_3])
        fswap.toNat = finalSt)
    (fun n (x2_0, x2_1, x2_2, x2_3, z2_0, z2_1, z2_2, z2_3,
            x3_0, x3_1, x3_2, x3_3, z3_0, z3_1, z3_2, z3_3, swap, rem, ()) m1 =>
      1 ≤ n ∧ n ≤ 255 ∧ rem = BitVec.ofNat 64 n ∧ swap.toNat < 2 ∧
      limbsVal [x2_0, x2_1, x2_2, x2_3] < p25519 ∧
      limbsVal [z2_0, z2_1, z2_2, z2_3] < p25519 ∧
      limbsVal [x3_0, x3_1, x3_2, x3_3] < p25519 ∧
      limbsVal [z3_0, z3_1, z3_2, z3_3] < p25519 ∧
      (∃ tmpL, tmpL.length = 4 ∧ (array64 out tmpL ⋆ R_rest) m1) ∧
      ladderLoop kNat x1Nat n
        ⟨limbsVal [x2_0, x2_1, x2_2, x2_3],
         limbsVal [z2_0, z2_1, z2_2, z2_3],
         limbsVal [x3_0, x3_1, x3_2, x3_3],
         limbsVal [z3_0, z3_1, z3_2, z3_3],
         swap.toNat⟩ = finalSt)
    ?_ ?_ ?_
  · intro _ ⟨fx2_0, fx2_1, fx2_2, fx2_3, fz2_0, fz2_1, fz2_2, fz2_3,
             fx3_0, fx3_1, fx3_2, fx3_3, fz3_0, fz3_1, fz3_2, fz3_3, fswap, ⟨⟩⟩ m1
      ⟨hfsw, ⟨tmp1, htmp1, hm1⟩, hst⟩
    dsimp only [Blocks.get_here]
    refine callCswap4K_spec hCsw fswap fx2_0 fx2_1 fx2_2 fx2_3 fx3_0 fx3_1 fx3_2 fx3_3 hfsw _
      fun rx2_0 rx2_1 rx2_2 rx2_3 _ _ _ _ hrx2 _ => ?_
    refine callCswap4K_spec hCsw fswap fz2_0 fz2_1 fz2_2 fz2_3 fz3_0 fz3_1 fz3_2 fz3_3 hfsw _
      fun rz2_0 rz2_1 rz2_2 rz2_3 _ _ _ _ hrz2 _ => ?_
    refine callFeInv_step hInv htmp1 hm1 rz2_0 rz2_1 rz2_2 rz2_3 _
      fun zi0 zi1 zi2 zi3 tmp2 m2 htmp2 hzi _ hm2 => ?_
    refine callFeMulK_spec hMul htmp2 hm2 rx2_0 rx2_1 rx2_2 rx2_3 zi0 zi1 zi2 zi3 _
      fun o0 o1 o2 o3 m3 ho holt hm3 => ?_
    refine store4K_spec (old := [rx2_0, rx2_1, rx2_2, rx2_3]) rfl hm3 fun m4 hm4 => ?_
    t_wp_unfold
    refine hQ [o0, o1, o2, o3] m4 rfl ?_ holt (by dsimp only [R_rest] at hm4; exact sep_ac hm4)
    have hrx2_fst : limbsVal [rx2_0, rx2_1, rx2_2, rx2_3] =
        (cswapNat fswap.toNat (limbsVal [fx2_0, fx2_1, fx2_2, fx2_3])
          (limbsVal [fx3_0, fx3_1, fx3_2, fx3_3])).1 := congrArg Prod.fst hrx2
    have hrz2_fst : limbsVal [rz2_0, rz2_1, rz2_2, rz2_3] =
        (cswapNat fswap.toNat (limbsVal [fz2_0, fz2_1, fz2_2, fz2_3])
          (limbsVal [fz3_0, fz3_1, fz3_2, fz3_3])).1 := congrArg Prod.fst hrz2
    unfold x25519Nat
    dsimp only []
    rw [← hkNat, ← hx1Nat]
    change limbsVal [o0, o1, o2, o3] = x25519Finish finalSt
    rw [← hst]
    unfold x25519Finish
    dsimp only []
    rw [ho, hzi, hrx2_fst, hrz2_fst]
  · intro B L n ⟨x2_0, x2_1, x2_2, x2_3, z2_0, z2_1, z2_2, z2_3,
                 x3_0, x3_1, x3_2, x3_3, z3_0, z3_1, z3_2, z3_3, swap, rem, ⟨⟩⟩ m1 hB hL
      ⟨hn1, hn255, hrem, hsw, hx2, hz2, hx3, hz3, ⟨tmp1, htmp1, hm1⟩, hloop⟩
    subst hrem
    dsimp only [Blocks.get_here]
    t_wp_unfold
    have hsub : BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
      cases n with
      | zero => omega
      | succ n' =>
        rw [Nat.succ_sub_one, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
    rw [hsub]
    have ht_toNat : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ht_lt256 : (BitVec.ofNat 64 (n - 1)).toNat < 256 := by omega
    refine extractBit4K_spec k0 k1 k2 k3 (BitVec.ofNat 64 (n - 1)) ht_lt256 _
      fun kt ⟨hkt_val, hkt_lt⟩ => ?_
    rw [ht_toNat] at hkt_val
    t_wp_unfold
    have ⟨hsw1_val, hsw1_lt⟩ := xor_bit_toNat hsw hkt_lt
    refine callCswap4K_spec hCsw (swap ^^^ kt) x2_0 x2_1 x2_2 x2_3 x3_0 x3_1 x3_2 x3_3 hsw1_lt _
      fun cx2_0 cx2_1 cx2_2 cx2_3 cx3_0 cx3_1 cx3_2 cx3_3 hcx hcx_lt => ?_
    refine callCswap4K_spec hCsw (swap ^^^ kt) z2_0 z2_1 z2_2 z2_3 z3_0 z3_1 z3_2 z3_3 hsw1_lt _
      fun cz2_0 cz2_1 cz2_2 cz2_3 cz3_0 cz3_1 cz3_2 cz3_3 hcz hcz_lt => ?_
    have ⟨hcx2_lt, hcx3_lt⟩ := hcx_lt hx2 hx3
    have ⟨hcz2_lt, hcz3_lt⟩ := hcz_lt hz2 hz3
    refine ladderArithK_spec hSqr hMul hA24 hAdd hSub htmp1 hm1
      x1_0 x1_1 x1_2 x1_3 cx2_0 cx2_1 cx2_2 cx2_3 cz2_0 cz2_1 cz2_2 cz2_3
      cx3_0 cx3_1 cx3_2 cx3_3 cz3_0 cz3_1 cz3_2 cz3_3
      hcx2_lt hcz2_lt hcx3_lt hcz3_lt _
      fun nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
          nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 tmp2 m2 htmp2
          harith hnx2 hnz2 hnx3 hnz3 hm2 => ?_
    t_wp_unfold
    have hstep_eq :
        LadderState.mk
          (limbsVal [nx2_0, nx2_1, nx2_2, nx2_3])
          (limbsVal [nz2_0, nz2_1, nz2_2, nz2_3])
          (limbsVal [nx3_0, nx3_1, nx3_2, nx3_3])
          (limbsVal [nz3_0, nz3_1, nz3_2, nz3_3])
          kt.toNat =
        ladderBitStep x1Nat ((kNat / 2 ^ (n - 1)) % 2)
          ⟨limbsVal [x2_0, x2_1, x2_2, x2_3],
           limbsVal [z2_0, z2_1, z2_2, z2_3],
           limbsVal [x3_0, x3_1, x3_2, x3_3],
           limbsVal [z3_0, z3_1, z3_2, z3_3],
           swap.toNat⟩ := by
      unfold ladderBitStep
      dsimp only []
      rw [← hkt_val, ← hsw1_val, ← hcx, ← hcz]
      change LadderState.mk _ _ _ _ kt.toNat =
        let p := ladderArith x1Nat (limbsVal [cx2_0, cx2_1, cx2_2, cx2_3])
          (limbsVal [cz2_0, cz2_1, cz2_2, cz2_3]) (limbsVal [cx3_0, cx3_1, cx3_2, cx3_3])
          (limbsVal [cz3_0, cz3_1, cz3_2, cz3_3])
        LadderState.mk p.1 p.2.1 p.2.2.1 p.2.2.2 kt.toNat
      dsimp only [x1Nat]
      rw [← harith]
    have hloop' :
        ladderLoop kNat x1Nat (n - 1)
          ⟨limbsVal [nx2_0, nx2_1, nx2_2, nx2_3],
           limbsVal [nz2_0, nz2_1, nz2_2, nz2_3],
           limbsVal [nx3_0, nx3_1, nx3_2, nx3_3],
           limbsVal [nz3_0, nz3_1, nz3_2, nz3_3],
           kt.toNat⟩ = finalSt := by
      rw [hstep_eq]
      cases n with
      | zero => omega
      | succ n' => simpa [ladderLoop] using hloop
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hne0 : n - 1 ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
      exact hL (n - 1) _ m2 (by omega)
        ⟨by omega, by omega, rfl, hkt_lt, hnx2, hnz2, hnx3, hnz3, ⟨tmp2, htmp2, hm2⟩, hloop'⟩
    · have hn0 : n - 1 = 0 := by
        have h := congrArg BitVec.toNat heq
        simpa [Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)] using h
      rw [hn0, ladderLoop] at hloop'
      exact hB _ m2 ⟨hkt_lt, ⟨tmp2, htmp2, hm2⟩, hloop'⟩
  · intro _ L _ hL
    t_wp_unfold
    refine hL 255 _ m ⟨by decide, by decide, rfl, by decide,
      by show limbsVal [1#64, 0#64, 0#64, 0#64] < p25519; decide,
      by show limbsVal [0#64, 0#64, 0#64, 0#64] < p25519; decide,
      hx1Lt,
      by show limbsVal [1#64, 0#64, 0#64, 0#64] < p25519; decide,
      ⟨out0, hout0, by dsimp only [R_rest]; exact sep_ac hm⟩,
      ?_⟩
    change ladderLoop kNat x1Nat 255
      ⟨limbsVal [1#64, 0#64, 0#64, 0#64], limbsVal [0#64, 0#64, 0#64, 0#64],
       x1Nat, limbsVal [1#64, 0#64, 0#64, 0#64], 0⟩ = finalSt
    have h1 : limbsVal [1#64, 0#64, 0#64, 0#64] = 1 := by decide
    have h0 : limbsVal [0#64, 0#64, 0#64, 0#64] = 0 := by decide
    rw [h1, h0]

/-! ## 2. Byte-Buffer Wrapper `x25519_bytes` Functional Proof -/

private theorem bv64_ofNat_eq_32_iff {n : Nat} (hn : n ≤ maxNativeArenaBytes) :
    BitVec.ofNat 64 n = (32 : BitVec 64) ↔ n = 32 := by
  have hlt : n < 2 ^ 64 := by unfold maxNativeArenaBytes at hn; omega
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hlt] using this
  · intro h; subst h; rfl

private theorem toBytes_ofInt64_eq' (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

private theorem bytes_to_words64' :
    ∀ (m : Nat) (bs : List UInt8),
      bs.length = 8 * m → ∃ xs : List (BitVec 64), xs.length = m ∧ bytes64 xs = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | m + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    let bs1 := bs.take 8
    let bs2 := bs.drop 8
    have hlen1 : bs1.length = 8 := List.length_take_of_le h8
    have hlen2 : bs2.length = 8 * m := by dsimp only [bs2]; rw [List.length_drop, hlen]; omega
    obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64' m bs2 hlen2
    let w : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    refine ⟨w :: xs, by simp [hxs], ?_⟩
    change Int.toBytes 8 w.toInt ++ bytes64 xs = bs
    rw [hbx, show Int.toBytes 8 w.toInt = bs1 from by
      dsimp only [w]; rw [toBytes_ofInt64_eq']
      have htb := Int.toBytes_ofBytes_all bs1; rwa [hlen1] at htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64' (xs : List (BitVec 64)) :
    bytesOf (t := i64) xs = bytes64 xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 ((toBits i64 x).setWidth 64).toInt ++ bytesOf (t := i64) rest =
      Int.toBytes 8 x.toInt ++ bytes64 rest
    rw [ih]; rfl

private theorem array64_eq_bytes64_At' (p : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((bytes64 xs).At p) := by
  funext m; apply propext; constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p xs h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64' xs))).symm
  · intro hm; rw [← hm]; exact array64_bytes p xs h

private theorem eq_At_to_array64_4 {p : BitVec 64} {bs : List UInt8} (hlen : bs.length = 32) :
    ∃ xs : List (BitVec 64),
      xs.length = 4 ∧ limbsVal xs = littleEndian bs ∧ Eq (bs.At p) = array64 p xs := by
  obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64' 4 bs hlen
  refine ⟨xs, hxs, ?_, ?_⟩
  · rw [← hbx, littleEndian_bytes64]
  · rw [array64_eq_bytes64_At' p xs (by rw [hxs]; decide), hbx]

theorem x25519Bytes_correct (Γ : Env)
    (hSc : ∀ args m Q X, x25519ScalarmultSpec args m Q X →
      Γ "x25519_scalarmult" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, x25519BytesEnvSpec args m Q X →
      Func.spec Γ x25519BytesBody args m Q X := by
  rintro ⟨pscalar, slen, pu, ulen, pout, olen, ⟨⟩⟩ m Q X
    ⟨sBs, uBs, out0Bs, R, hleS, hleU, hleO, hm, rfl, rfl, rfl, hQ⟩
  dsimp only [Func.spec, Func.wp, x25519BytesBody]
  t_wp_unfold
  refine ⟨fun hoks => ?_, fun hoks => ?_⟩
  · have hlenS : sBs.length = 32 := (bv64_ofNat_eq_32_iff hleS).mp hoks
    refine ⟨fun hoku => ?_, fun hoku => ?_⟩
    · have hlenU : uBs.length = 32 := (bv64_ofNat_eq_32_iff hleU).mp hoku
      refine ⟨fun hoko => ?_, fun hoko => ?_⟩
      · have hlenO : out0Bs.length = 32 := (bv64_ofNat_eq_32_iff hleO).mp hoko
        obtain ⟨ss, hss, hvalS, hAtS⟩ := eq_At_to_array64_4 (p := pscalar) hlenS
        obtain ⟨us, hus, hvalU, hAtU⟩ := eq_At_to_array64_4 (p := pu) hlenU
        obtain ⟨out0, hout0, _, hAtO⟩ := eq_At_to_array64_4 (p := pout) hlenO
        have hm' : (array64 pout out0 ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m := by
          rw [← hAtS, ← hAtU, ← hAtO]; exact sep_ac hm
        dsimp only [wp, vals, Arg.val]
        let P : Post [] := fun _ m' =>
          ∃ rs : List (BitVec 64),
            rs.length = 4 ∧
            limbsVal rs = x25519Nat (limbsVal ss) (limbsVal us) ∧
            limbsVal rs < p25519 ∧
            (array64 pout rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m'
        refine ⟨P, fun _ _ _ _ => False,
          hSc (pout, pscalar, pu, ()) m P _
            ⟨ss, us, out0, R, hss, hus, hout0, hm',
              fun rs m' hrs hval hlt hm'' => ⟨rs, hrs, hval, hlt, hm''⟩⟩,
          fun _ m' ⟨rs, hrs, hval, _, hm''⟩ => ?_,
          fun _ _ _ _ hx => nomatch hx⟩
        have hAtRs : array64 pout rs = Eq ((bytes64 rs).At pout) :=
          array64_eq_bytes64_At' pout rs (by omega)
        have hmOut : (Eq ((bytes64 rs).At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ R) m' := by
          rw [← hAtRs, hAtS, hAtU]; exact sep_ac hm''
        have hbytesEq : bytes64 rs = x25519Spec sBs uBs := by
          apply encodeBytes_injective
          unfold encodeBytes
          rw [bytes64_length, hrs, x25519Spec_length, littleEndian_bytes64, hval, hvalS, hvalU]
          unfold x25519Spec
          rw [littleEndian_encodeUCoordinate, Nat.mod_eq_of_lt (x25519Nat_lt _ _)]
        exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs, hlenO]) (Or.inr rfl)
          ⟨fun _ => ⟨hlenS, hlenU, hlenO⟩, fun _ => rfl⟩
          (fun _ => hbytesEq) (fun h => absurd h (by decide)) hmOut
      · have hneO : out0Bs.length ≠ 32 := fun h => hoko ((bv64_ofNat_eq_32_iff hleO).mpr h)
        exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h⟩ => absurd h hneO⟩
          (fun h => absurd h (by decide)) (fun _ => rfl) (sep_ac hm)
    · have hneU : uBs.length ≠ 32 := fun h => hoku ((bv64_ofNat_eq_32_iff hleU).mpr h)
      exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hneU⟩
        (fun h => absurd h (by decide)) (fun _ => rfl) (sep_ac hm)
  · have hneS : sBs.length ≠ 32 := fun h => hoks ((bv64_ofNat_eq_32_iff hleS).mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hneS⟩
      (fun h => absurd h (by decide)) (fun _ => rfl) (sep_ac hm)

/-! ## 3. Well-Formedness (`Func.Wf`), Acyclicity, and Closed `ModuleOk` -/

theorem feReduce5_wf : Func.Wf feReduce5Prog := by t_wf_reify
theorem feSqr_wf : Func.Wf feSqrProg := by t_wf_reify
theorem feSqrN_wf : Func.Wf feSqrNProg := by t_wf_reify
theorem feMulPt_wf : Func.Wf feMulPtProg := by t_wf_reify
theorem feMulA24_wf : Func.Wf feMulA24Prog := by t_wf_reify
theorem feAddPt_wf : Func.Wf feAddPtProg := by t_wf_reify
theorem feSubPt_wf : Func.Wf feSubPtProg := by t_wf_reify
theorem feCswap2_wf : Func.Wf feCswap2Prog := by t_wf_reify
theorem feInv_wf : Func.Wf feInvProg := by t_wf_reify
theorem x25519Scalarmult_wf : Func.Wf x25519Scalarmult := by t_wf_reify
theorem x25519Bytes_wf : Func.Wf x25519BytesBody := by t_wf_reify

theorem x25519Mod_checkAcyclic : x25519Mod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for the complete 11-function `x25519Mod` module (`<= std3`). -/
theorem x25519Mod_ok : ModuleOk x25519Env x25519Mod :=
  Module.moduleOk_of_checkAcyclic x25519Mod_checkAcyclic
    (fun fn h => by
      simp only [x25519Mod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact feReduce5_wf
      · exact feSqr_wf
      · exact feSqrN_wf
      · exact feMulPt_wf
      · exact feMulA24_wf
      · exact feAddPt_wf
      · exact feSubPt_wf
      · exact feCswap2_wf
      · exact feInv_wf
      · exact x25519Scalarmult_wf
      · exact x25519Bytes_wf)
    (fun fn h xs m Q X hc => by
      simp only [x25519Mod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact feReduce5_correct x25519Env xs m Q X hc
      · exact feSqr_correct x25519Env (fun _ _ _ _ h => h) xs m Q X hc
      · exact feSqrN_correct x25519Env (fun _ _ _ _ h => h) xs m Q X hc
      · exact feMulPt_correct x25519Env (fun _ _ _ _ h => h) xs m Q X hc
      · exact feMulA24_correct x25519Env (fun _ _ _ _ h => h) xs m Q X hc
      · exact feAddPt_correct x25519Env xs m Q X hc
      · exact feSubPt_correct x25519Env xs m Q X hc
      · exact feCswap2_correct x25519Env xs m Q X hc
      · exact feInv_correct x25519Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact x25519Scalarmult_correct x25519Env
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact x25519Bytes_correct x25519Env (fun _ _ _ _ h => h) xs m Q X hc)

end

end LeanQbe.T.Examples.Crypto.X25519
