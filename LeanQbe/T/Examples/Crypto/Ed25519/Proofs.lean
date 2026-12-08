/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Proofs1
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified RFC 8032 Edwards25519 Point Decoding, Scalar Arithmetic, `ModuleOk`, & `IsCT`
(`LeanQbe.T.Examples.Crypto.Ed25519.Proofs`)

Completes the verified functional correctness, module composition, DOIT safety, and smooth CT
noninterference proofs over `ed25519Mod` (`<= std3`), building on `Ed25519.Proofs1`:
- `ed25519_point_decode`, `ed25519_scalarmult`, `ed25519_scalarmult_base_raw`,
  `ed25519_scalarmult_base`, `ed25519_derive_pubkey`.
- Barrett scalar `mod edL` (`ed25519_scalar_reduce`, `ed25519_scalar_muladd`).
- All 9 6-arg `*_bytes` ABI wrappers (`Spec6At`-ready) &
  `ed25519Mod_ok : ModuleOk ed25519Env ed25519Mod`.
- Static DOIT safety & dynamic `ObsSem.ct` / `Func.IsCT` / `Func.ct_noninterference` /
  `Func.wp_and_ct_conj`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Ed25519

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum (p0 p1 p2 p3 load4K_spec store4K_spec add4K_spec
  sub4K_spec addImm4K_spec select4K_spec mulRow0K_spec mulRowAccK_spec limbsVal4_lt_pow256
  limbsVal4_eq)

public section

private theorem lo_mod_of_split {lo hi x M : Nat} (h : lo + M * hi = x) (hlt : lo < M) :
    x % M = lo := by
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem hi_div_of_split {lo hi x M : Nat} (h : lo + M * hi = x) (hlt : lo < M)
    (hp : 0 < M) : x / M = hi := by
  rw [← h, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]

private theorem edPointDecode_pure (inBs : List UInt8) (hlen : inBs.length = 32)
    (y signBit ys u v cand vrr nu cm x0 nx x t : Nat) (inR eqP eqN x0Z modNe : Bool)
    (hyDef : y = leBytesToNat inBs % 2 ^ 255)
    (hsbDef : signBit = leBytesToNat inBs / 2 ^ 255)
    (hinR : inR = true ↔ y < p25519)
    (hysDef : ys = if y < p25519 then y else y - p25519)
    (huDef : u = feSub (feSqr ys) 1)
    (hvDef : v = feAdd (feMul edD (feSqr ys)) 1)
    (hcandDef : cand =
      (have _y2 := feSqr ys; have v2 := feSqr v; have v3 := feMul v2 v;
       have v4 := feSqr v2; have v7 := feMul v3 v4;
       feMul (feMul u v3) (fePow252m3 (feMul u v7))))
    (hvrrDef : vrr = feMul v (feSqr cand))
    (hnuDef : nu = feNeg u)
    (heqP : eqP = true ↔ vrr = u)
    (heqN : eqN = true ↔ vrr = nu)
    (hcmDef : cm = feMul cand edSqrtM1)
    (hx0Def : x0 = if eqP = true then cand else cm)
    (hx0Z : x0Z = true ↔ x0 = 0)
    (hnxDef : nx = feNeg x0)
    (hmodNe : modNe = true ↔ x0 % 2 ≠ signBit)
    (hxDef : x = if modNe = true then nx else x0)
    (htDef : t = feMul x ys) :
    let okB := inR && (eqP || eqN) && !(x0Z && decide (signBit = 1))
    match edPointDecode inBs with
    | some P => okB = true ∧ P = { X := x, Y := ys, Z := 1, T := t }
    | none => okB = false := by
  intro okB
  by_cases hyge : y ≥ p25519
  · have hinRf : inR = false := Bool.eq_false_iff.mpr fun h => by have := hinR.mp h; omega
    have hdec : edPointDecode inBs = none := by
      dsimp only [edPointDecode]
      simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, ← hyDef, hyge]
    rw [hdec]; simp only [okB, hinRf, Bool.false_and]
  · have hylt : y < p25519 := Nat.lt_of_not_le hyge
    have hinRt : inR = true := hinR.mpr hylt
    have hys : ys = y := by simp only [hysDef, hylt, ↓reduceIte]
    have hu : u = feSub (feSqr y) 1 := by rw [huDef, hys]
    have hv : v = feAdd (feMul edD (feSqr y)) 1 := by rw [hvDef, hys]
    have hcand : cand =
        (have y2 := feSqr y; have u' := feSub y2 1;
         have v' := feAdd (feMul edD y2) 1;
         have v2 := feSqr v'; have v3 := feMul v2 v'; have v4 := feSqr v2;
         have v7 := feMul v3 v4;
         feMul (feMul u' v3) (fePow252m3 (feMul u' v7))) := by
      rw [hcandDef, huDef, hvDef, hys]
    have hdecBase := edPointDecode_lt inBs hlen y signBit u v cand hyDef hsbDef hylt hu hv hcand
    rw [hdecBase]
    by_cases hsq : eqP = true ∨ eqN = true
    · have hor : (eqP || eqN) = true := by
        rcases hsq with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
      have hx0 : x0 = if vrr = u then cand else feMul cand edSqrtM1 := by
        by_cases hp : eqP = true
        · simp only [hx0Def, hp, ↓reduceIte, heqP.mp hp]
        · have hp' : vrr ≠ u := fun h => hp (heqP.mpr h)
          simp only [hx0Def, hp, Bool.false_eq_true, ↓reduceIte, eq_false hp', hcmDef]
      have hsq' : vrr = u ∨ vrr = feNeg u := by
        rcases hsq with h | h
        · exact Or.inl (heqP.mp h)
        · exact Or.inr (by rw [heqN.mp h, hnuDef])
      by_cases hneg0 : x0Z = true ∧ signBit = 1
      · have hok : okB = false := by
          simp only [okB, hneg0.1, hneg0.2, decide_true, Bool.and_true, Bool.not_true,
            Bool.and_false]
        rw [edPointDecodeX_zero_neg y signBit u v cand vrr x0 hvrrDef hx0 hsq'
          (hx0Z.mp hneg0.1) hneg0.2]
        exact hok
      · have hnotNeg0 : (!(x0Z && decide (signBit = 1))) = true := by
          by_cases hx : x0Z = true
          · have hs : signBit ≠ 1 := fun h => hneg0 ⟨hx, h⟩
            simp only [hx, hs, decide_false, Bool.and_false, Bool.not_false]
          · simp only [Bool.eq_false_iff.mpr hx, Bool.false_and, Bool.not_false]
        have hok : okB = true := by dsimp only [okB]; rw [hinRt, hor, hnotNeg0]; rfl
        have hx0Nz : ¬ (x0 = 0 ∧ signBit = 1) := fun ⟨hz, hs⟩ => hneg0 ⟨hx0Z.mpr hz, hs⟩
        have hxEq : x = if x0 % 2 ≠ signBit then feNeg x0 else x0 := by
          by_cases hm : modNe = true
          · simp only [hxDef, hm, ↓reduceIte, eq_true (hmodNe.mp hm), hnxDef]
          · have hm' : ¬ (x0 % 2 ≠ signBit) := fun h => hm (hmodNe.mpr h)
            simp only [hxDef, hm, Bool.false_eq_true, ↓reduceIte, eq_false hm']
        rw [edPointDecodeX_some y signBit u v cand vrr x0 x hvrrDef hx0 hsq' hx0Nz hxEq]
        dsimp only
        rw [← hys, ← htDef]
        exact ⟨hok, rfl⟩
    · have heqPf : eqP = false := Bool.eq_false_iff.mpr fun h => hsq (Or.inl h)
      have heqNf : eqN = false := Bool.eq_false_iff.mpr fun h => hsq (Or.inr h)
      have hor : (eqP || eqN) = false := by rw [heqPf, heqNf]; rfl
      have hok : okB = false := by simp only [okB, hor, Bool.and_false, Bool.false_and]
      have hp' : vrr ≠ u := fun h => hsq (Or.inl (heqP.mpr h))
      have hn' : vrr ≠ feNeg u := fun h => hsq (Or.inr (heqN.mpr (by rw [h, hnuDef])))
      rw [edPointDecodeX_none_of y signBit u v cand vrr hvrrDef hp' hn']
      exact hok

private theorem decodeOkK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w3 eqP eqN x0Z : Bool) (signBv : BitVec 64) (hsignLt : signBv.toNat < 2)
    (k : BitVec 64 → Expr Val Cont rs) :
    (∀ okAll : BitVec 64,
      okAll = (if w3 && (eqP || eqN) && !(x0Z && decide (signBv.toNat = 1))
        then (1 : BitVec 64) else 0) →
      wp Γ Q X (k okAll) m) →
    wp Γ Q X (decodeOkK w3 eqP eqN x0Z signBv k) m := by
  intro hk
  unfold decodeOkK
  t_wp_unfold
  refine hk _ ?_
  have hsign01 : signBv = 0 ∨ signBv = 1 := by
    rcases (by omega : signBv.toNat = 0 ∨ signBv.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  rcases hsign01 with h | h <;> simp only [h] <;>
    cases w3 <;> cases eqP <;> cases eqN <;> cases x0Z <;> rfl

private theorem decodeModNe_iff (x0_0 x0_1 x0_2 x0_3 signBv : BitVec 64) (modNe : Bool)
    (hmodDef : modNe = (x0_0 &&& 1 != signBv)) :
    modNe = true ↔ limbsVal [x0_0, x0_1, x0_2, x0_3] % 2 ≠ signBv.toNat := by
  have hx0m : (x0_0 &&& 1).toNat = limbsVal [x0_0, x0_1, x0_2, x0_3] % 2 := by
    rw [limbsVal4_eq, show (1 : BitVec 64) = 1#64 from rfl, bv_and_one_toNat]
    have hp : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  rw [hmodDef, bne_iff_ne, ne_eq, ne_eq, ← hx0m]
  exact ⟨fun h heq => h (BitVec.eq_of_toNat_eq heq), fun h heq => h (congrArg BitVec.toNat heq)⟩

private theorem select4_limbsVal (c : Bool) (t0 t1 t2 t3 f0 f1 f2 f3 : BitVec 64) :
    limbsVal [if c = true then t0 else f0, if c = true then t1 else f1,
      if c = true then t2 else f2, if c = true then t3 else f3] =
      if c = true then limbsVal [t0, t1, t2, t3] else limbsVal [f0, f1, f2, f3] := by
  cases c <;> rfl

private theorem edPointDecode_limbs_finish
    (inBs : List UInt8) (hlen32 : inBs.length = 32) (y : Nat)
    (signBv ys0 ys1 ys2 ys3 x0 x1 x2 x3 t0 t1 t2 t3 rcBv
      fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3 ft0 ft1 ft2 ft3 : BitVec 64)
    (u v cand vrr nu cm x0v nx : Nat) (w3 eqP eqN x0Z modNe : Bool)
    (hsignNat : signBv.toNat = leBytesToNat inBs / 2 ^ 255)
    (hyNat : y = leBytesToNat inBs % 2 ^ 255)
    (hw3_lt : w3 = true ↔ y < p25519)
    (hysVal : limbsVal [ys0, ys1, ys2, ys3] = if y < p25519 then y else y - p25519)
    (hysLt : limbsVal [ys0, ys1, ys2, ys3] < p25519)
    (hu : u = feSub (feSqr (limbsVal [ys0, ys1, ys2, ys3])) 1)
    (hv : v = feAdd (feMul edD (feSqr (limbsVal [ys0, ys1, ys2, ys3]))) 1)
    (hcand : cand =
      have _y2 := feSqr (limbsVal [ys0, ys1, ys2, ys3]); have v2 := feSqr v;
      have v3 := feMul v2 v; have v4 := feSqr v2; have v7 := feMul v3 v4;
      feMul (feMul u v3) (fePow252m3 (feMul u v7)))
    (hvrr : vrr = feMul v (feSqr cand))
    (hnu : nu = feNeg u)
    (heqP : eqP = true ↔ vrr = u) (heqN : eqN = true ↔ vrr = nu)
    (hcm : cm = feMul cand edSqrtM1)
    (hx0v : x0v = if eqP = true then cand else cm)
    (hx0Z : x0Z = true ↔ x0v = 0)
    (hnx : nx = feNeg x0v)
    (hmodNe : modNe = true ↔ x0v % 2 ≠ signBv.toNat)
    (hxDef : limbsVal [x0, x1, x2, x3] = if modNe = true then nx else x0v)
    (hxLt : limbsVal [x0, x1, x2, x3] < p25519)
    (ht : limbsVal [t0, t1, t2, t3] =
      feMul (limbsVal [x0, x1, x2, x3]) (limbsVal [ys0, ys1, ys2, ys3]))
    (htLt : limbsVal [t0, t1, t2, t3] < p25519)
    (hrcEq : rcBv = if w3 && (eqP || eqN) && !(x0Z && decide (signBv.toNat = 1))
      then (1 : BitVec 64) else 0)
    (hfx0 : fx0 = if (rcBv != 0) = true then x0 else 0#64)
    (hfx1 : fx1 = if (rcBv != 0) = true then x1 else 0#64)
    (hfx2 : fx2 = if (rcBv != 0) = true then x2 else 0#64)
    (hfx3 : fx3 = if (rcBv != 0) = true then x3 else 0#64)
    (hfy0 : fy0 = if (rcBv != 0) = true then ys0 else 1#64)
    (hfy1 : fy1 = if (rcBv != 0) = true then ys1 else 0#64)
    (hfy2 : fy2 = if (rcBv != 0) = true then ys2 else 0#64)
    (hfy3 : fy3 = if (rcBv != 0) = true then ys3 else 0#64)
    (hft0 : ft0 = if (rcBv != 0) = true then t0 else 0#64)
    (hft1 : ft1 = if (rcBv != 0) = true then t1 else 0#64)
    (hft2 : ft2 = if (rcBv != 0) = true then t2 else 0#64)
    (hft3 : ft3 = if (rcBv != 0) = true then t3 else 0#64) :
    let outPt := match edPointDecode inBs with | some P => P | none => edPointNeutral
    ptLimbsOk fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3 1#64 0#64 0#64 0#64 ft0 ft1 ft2 ft3 outPt ∧
    (match edPointDecode inBs with
      | some P => rcBv = 1#64 ∧ outPt = P
      | none => rcBv = 0#64 ∧ outPt = edPointNeutral) := by
  have hpure := edPointDecode_pure inBs hlen32 y signBv.toNat (limbsVal [ys0, ys1, ys2, ys3])
    u v cand vrr nu cm x0v nx (limbsVal [x0, x1, x2, x3]) (limbsVal [t0, t1, t2, t3])
    w3 eqP eqN x0Z modNe hyNat hsignNat hw3_lt hysVal
    hu hv hcand hvrr hnu heqP heqN hcm hx0v hx0Z hnx hmodNe hxDef ht
  intro outPt
  cases hdec : edPointDecode inBs with
  | none =>
    simp only [hdec] at hpure
    have hrc0 : rcBv = 0#64 := by rw [hrcEq, hpure]; rfl
    have hne : (rcBv != 0) = false := by rw [hrc0]; decide
    simp only [outPt, hdec, ptLimbsOk, edPointNeutral, hfx0, hfx1, hfx2, hfx3,
      hfy0, hfy1, hfy2, hfy3, hft0, hft1, hft2, hft3, hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨zero_limbs4, zero_lt_p25519, one_limbs4, one_lt_p25519,
      one_limbs4, one_lt_p25519, zero_limbs4, zero_lt_p25519⟩, hrc0, trivial⟩
  | some P =>
    simp only [hdec] at hpure
    rcases hpure with ⟨hok, rfl⟩
    have hrc1 : rcBv = 1#64 := by rw [hrcEq, hok]; rfl
    have hne : (rcBv != 0) = true := by rw [hrc1]; decide
    simp only [outPt, hdec, ptLimbsOk, hfx0, hfx1, hfx2, hfx3,
      hfy0, hfy1, hfy2, hfy3, hft0, hft1, hft2, hft3, hne, ↓reduceIte]
    exact ⟨⟨trivial, hxLt, trivial, hysLt, one_limbs4, one_lt_p25519, trivial, htLt⟩,
      hrc1, trivial⟩

private theorem edDecodeXCoreK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out : BitVec 64} {R : Mem 64 → Prop}
    (hPow : ∀ args m Q X, fePow252m3Spec args m Q X →
      Γ "fe_pow252m3" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSqr : FeSqrHyp Γ) (hMul : FeMulHyp Γ) (hAdd : FeAddHyp Γ) (hSub : FeSubHyp Γ)
    (htmp : tmpMem4 out R m) (ys0 ys1 ys2 ys3 : BitVec 64)
    (_hysLt : limbsVal [ys0, ys1, ys2, ys3] < p25519)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool → Bool → Expr Val Cont rs)
    (hk : ∀ x0_0 x0_1 x0_2 x0_3 : BitVec 64, ∀ eqP eqN : Bool, ∀ u v cand vrr nu cm : Nat,
      ∀ m' : Mem 64,
      u = feSub (feSqr (limbsVal [ys0, ys1, ys2, ys3])) 1 →
      v = feAdd (feMul edD (feSqr (limbsVal [ys0, ys1, ys2, ys3]))) 1 →
      cand =
        (have _y2 := feSqr (limbsVal [ys0, ys1, ys2, ys3]); have v2 := feSqr v;
         have v3 := feMul v2 v; have v4 := feSqr v2; have v7 := feMul v3 v4;
         feMul (feMul u v3) (fePow252m3 (feMul u v7))) →
      vrr = feMul v (feSqr cand) →
      nu = feNeg u →
      (eqP = true ↔ vrr = u) →
      (eqN = true ↔ vrr = nu) →
      cm = feMul cand edSqrtM1 →
      limbsVal [x0_0, x0_1, x0_2, x0_3] = (if eqP = true then cand else cm) →
      limbsVal [x0_0, x0_1, x0_2, x0_3] < p25519 →
      tmpMem4 out R m' →
      wp Γ Q X (k x0_0 x0_1 x0_2 x0_3 eqP eqN) m') :
    wp Γ Q X (edDecodeXCoreK out ys0 ys1 ys2 ys3
      1#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 k) m := by
  unfold edDecodeXCoreK
  refine stepFeSqr hSqr ys0 ys1 ys2 ys3 _ fun y2_0 y2_1 y2_2 y2_3 hy2 hlty2 => ?_
  refine stepFeSub hSub htmp y2_0 y2_1 y2_2 y2_3 1#64 0#64 0#64 0#64 hlty2
    (one_limbs4 ▸ one_lt_p25519) _ fun u0 u1 u2 u3 m1 hu hltu hm1 => ?_
  refine const4K_spec _ _ _ _ _ ?_
  refine stepFeMul hMul hm1 edD0 edD1 edD2 edD3 y2_0 y2_1 y2_2 y2_3 _
    fun dy0 dy1 dy2 dy3 m2 hdy hltdy hm2 => ?_
  refine stepFeAdd hAdd hm2 dy0 dy1 dy2 dy3 1#64 0#64 0#64 0#64 hltdy
    (one_limbs4 ▸ one_lt_p25519) _ fun v0 v1 v2 v3 m3 hv hltv hm3 => ?_
  refine stepFeSqr hSqr v0 v1 v2 v3 _ fun v2_0 v2_1 v2_2 v2_3 hv2 hltv2 => ?_
  refine stepFeMul hMul hm3 v2_0 v2_1 v2_2 v2_3 v0 v1 v2 v3 _
    fun v3_0 v3_1 v3_2 v3_3 m4 hv3 hltv3 hm4 => ?_
  refine stepFeSqr hSqr v2_0 v2_1 v2_2 v2_3 _ fun v4_0 v4_1 v4_2 v4_3 hv4 hltv4 => ?_
  refine stepFeMul hMul hm4 v3_0 v3_1 v3_2 v3_3 v4_0 v4_1 v4_2 v4_3 _
    fun v7_0 v7_1 v7_2 v7_3 m5 hv7 hltv7 hm5 => ?_
  refine stepFeMul hMul hm5 u0 u1 u2 u3 v3_0 v3_1 v3_2 v3_3 _
    fun uv3_0 uv3_1 uv3_2 uv3_3 m6 huv3 hltuv3 hm6 => ?_
  refine stepFeMul hMul hm6 u0 u1 u2 u3 v7_0 v7_1 v7_2 v7_3 _
    fun uv7_0 uv7_1 uv7_2 uv7_3 m7 huv7 hltuv7 hm7 => ?_
  rcases hm7 with ⟨tmp7, hlen7, hm7'⟩
  refine wp_call_of_spec _ _ (hPow _ m7 _ X ⟨tmp7, R, hlen7, hm7',
    fun pw0 pw1 pw2 pw3 tmp8 m8 hlen8 hpw hltpw hm8 => ?_⟩)
  dsimp only [Arg.val] at hpw hm8
  have hm8' : tmpMem4 out R m8 := ⟨tmp8, hlen8, hm8⟩
  refine stepFeMul hMul hm8' uv3_0 uv3_1 uv3_2 uv3_3 pw0 pw1 pw2 pw3 _
    fun cand0 cand1 cand2 cand3 m9 hcand hltcand hm9 => ?_
  refine stepFeSqr hSqr cand0 cand1 cand2 cand3 _ fun c2_0 c2_1 c2_2 c2_3 hc2 hltc2 => ?_
  refine stepFeMul hMul hm9 v0 v1 v2 v3 c2_0 c2_1 c2_2 c2_3 _
    fun vrr0 vrr1 vrr2 vrr3 m10 hvrr hltvrr hm10 => ?_
  refine stepFeSub hSub hm10 0#64 0#64 0#64 0#64 u0 u1 u2 u3 (zero_limbs4 ▸ zero_lt_p25519) hltu _
    fun nu0 nu1 nu2 nu3 m11 hnu hltnu hm11 => ?_
  refine feEq4K_spec vrr0 vrr1 vrr2 vrr3 u0 u1 u2 u3 _ fun eqP heqP => ?_
  refine feEq4K_spec vrr0 vrr1 vrr2 vrr3 nu0 nu1 nu2 nu3 _ fun eqN heqN => ?_
  refine const4K_spec _ _ _ _ _ ?_
  refine stepFeMul hMul hm11 cand0 cand1 cand2 cand3 edSqrtM1_0 edSqrtM1_1 edSqrtM1_2 edSqrtM1_3 _
    fun cm0 cm1 cm2 cm3 m12 hcm hltcm hm12 => ?_
  refine select4K_vars eqP cand0 cand1 cand2 cand3 cm0 cm1 cm2 cm3 _
    fun x0_0 x0_1 x0_2 x0_3 hx00 hx01 hx02 hx03 => ?_
  refine hk x0_0 x0_1 x0_2 x0_3 eqP eqN
    (limbsVal [u0, u1, u2, u3]) (limbsVal [v0, v1, v2, v3])
    (limbsVal [cand0, cand1, cand2, cand3]) (limbsVal [vrr0, vrr1, vrr2, vrr3])
    (limbsVal [nu0, nu1, nu2, nu3]) (limbsVal [cm0, cm1, cm2, cm3]) m12
    (one_limbs4 ▸ hy2 ▸ hu)
    (edD_limbs ▸ one_limbs4 ▸ hy2 ▸ hdy ▸ hv)
    (by rw [hcand, hpw, huv3, huv7, hv7, hv4, hv3, hv2])
    (hc2 ▸ hvrr)
    (feNeg_eq_feSub_zero.symm ▸ zero_limbs4 ▸ hnu)
    heqP heqN
    (edSqrtM1_limbs ▸ hcm)
    (by rw [hx00, hx01, hx02, hx03, select4_limbsVal])
    (by cases hp : eqP <;> simp only [hx00, hx01, hx02, hx03, hp, ↓reduceIte,
          Bool.false_eq_true] <;> first | exact hltcand | exact hltcm)
    hm12

/-- Correctness of `ed25519_point_decode(out128, pin) -> rc`. -/
theorem ed25519PointDecode_correct (Γ : Env)
    (hPow : ∀ args m Q X, fePow252m3Spec args m Q X →
      Γ "fe_pow252m3" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSqr : ∀ args m Q X, X25519.feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hMul : ∀ args m Q X, X25519.feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hAdd : ∀ args m Q X, X25519.feAddPtSpec args m Q X →
      Γ "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSub : ∀ args m Q X, X25519.feSubPtSpec args m Q X →
      Γ "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X,
      ed25519PointDecodeSpec args m Q X → Func.spec Γ ed25519PointDecodeProg args m Q X := by
  rintro ⟨out128, pin, ⟨⟩⟩ m Q X ⟨inBs, inWs, out0, R, hinLen, hinBytes, houtLen, houtM, hinM, hQ⟩
  unfold Func.spec ed25519PointDecodeProg; dsimp only [Func.wp]
  rcases hinM with ⟨R2, hinM2⟩
  obtain ⟨r0, r1, r2, r3, rfl⟩ := X25519.list4_bv_eq hinLen
  refine Bignum.load4K_spec r0 r1 r2 r3 hinM2 ?_
  obtain ⟨a, b, c, d, ha, hb, hc, hd, _, hsplit⟩ := array64_split_16 out128 out0 houtLen
  rw [hsplit] at houtM
  let R' := array64 (out128 + 32#64) b ⋆ array64 (out128 + 64#64) c ⋆
    array64 (out128 + 96#64) d ⋆ R
  have htmp : tmpMem4 out128 R' m := ⟨a, ha, sep_ac (by simp only [R']; ac_rfl) houtM⟩
  t_wp_unfold
  refine wp_subb _ _ _ _ fun d0 w0 hd0 => ?_
  refine wp_subb _ _ _ _ fun d1 w1 hd1 => ?_
  refine wp_subb _ _ _ _ fun d2 w2 hd2 => ?_
  refine wp_subb _ _ _ _ fun d3 w3 hd3 => ?_
  t_wp_unfold
  dsimp only [Arg.val] at hd0 hd1 hd2 hd3 ⊢
  obtain ⟨signBv, hsignDef⟩ : ∃ v : BitVec 64, v = r3 >>> 63 := ⟨_, rfl⟩
  obtain ⟨y3Bv, hy3Def⟩ : ∃ v : BitVec 64, v = r3 &&& 9223372036854775807 := ⟨_, rfl⟩
  rw [← hsignDef] at ⊢
  rw [← hy3Def] at hd3 ⊢
  have hsignNat : signBv.toNat = leBytesToNat inBs / 2 ^ 255 := by
    rw [hinBytes, leBytesToNat_bytes64, limbsVal4_eq, hsignDef, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have hp : (2 : Nat) ^ 255 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) := by decide
    have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt
    omega
  have hyNat : limbsVal [r0, r1, r2, y3Bv] = leBytesToNat inBs % 2 ^ 255 := by
    rw [hinBytes, leBytesToNat_bytes64, limbsVal4_eq, limbsVal4_eq]
    have hy3 : y3Bv.toNat = r3.toNat % 2 ^ 63 := by
      have hm : (9223372036854775807 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - 1) := by decide
      rw [hy3Def, hm, BitVec.toNat_and, BitVec.toNat_ofNat,
        show (2 ^ 63 - 1) % 2 ^ 64 = 2 ^ 63 - 1 from by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [hy3]
    have hp : (2 : Nat) ^ 255 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) := by decide
    have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt
    omega
  have hpLimbs : limbsVal [p0, p1, p2, p3] = p25519 := by decide
  have hsubEq : limbsVal [d0, d1, d2, d3] + p25519 =
      limbsVal [r0, r1, r2, y3Bv] + w3.toNat * 2 ^ 256 := by
    rw [← hpLimbs]
    simp only [Bool.toNat_false, Nat.add_zero] at hd0
    simp only [limbsVal4_eq]
    have h64 : (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by decide
    omega
  have hw3_lt : w3 = true ↔ limbsVal [r0, r1, r2, y3Bv] < p25519 := by
    have hdlt := limbsVal4_lt_pow256 d0 d1 d2 d3
    have hylt := limbsVal4_lt_pow256 r0 r1 r2 y3Bv
    cases hw : w3 <;> simp [hw] at hsubEq ⊢ <;> omega
  refine select4K_vars w3 r0 r1 r2 y3Bv d0 d1 d2 d3 _
    fun ys0 ys1 ys2 ys3 hys0 hys1 hys2 hys3 => ?_
  have hysVal : limbsVal [ys0, ys1, ys2, ys3] =
      if limbsVal [r0, r1, r2, y3Bv] < p25519 then limbsVal [r0, r1, r2, y3Bv]
      else limbsVal [r0, r1, r2, y3Bv] - p25519 := by
    by_cases hw : w3 = true
    · have hlt := hw3_lt.mp hw
      simp only [hys0, hys1, hys2, hys3, hw, ↓reduceIte, hlt]
    · have hwf := Bool.eq_false_iff.mpr hw
      have hnlt : ¬ (limbsVal [r0, r1, r2, y3Bv] < p25519) := fun hlt => hw (hw3_lt.mpr hlt)
      simp only [hys0, hys1, hys2, hys3, hwf, Bool.false_eq_true, ↓reduceIte, hnlt]
      have hw0 : w3.toNat = 0 := by simp [hwf]
      omega
  have hysLt : limbsVal [ys0, ys1, ys2, ys3] < p25519 := by
    have hlt255 : limbsVal [r0, r1, r2, y3Bv] < 2 ^ 255 := by
      rw [hyNat]; exact Nat.mod_lt _ (Nat.two_pow_pos 255)
    have h2p : 2 ^ 255 < 2 * p25519 := by decide
    rw [hysVal]; split <;> omega
  refine const4K_spec _ _ _ _ _ ?_
  refine const4K_spec _ _ _ _ _ ?_
  refine edDecodeXCoreK_wp hPow hSqr hMul hAdd hSub htmp ys0 ys1 ys2 ys3 hysLt _
    fun x0_0 x0_1 x0_2 x0_3 eqP eqN u v cand vrr nu cm m12
      huEq hvEq hcandEq hvrrEq hnuDef heqP heqN hcmEq hx0Def hx0lt hm12 => ?_
  refine feEq4K_spec x0_0 x0_1 x0_2 x0_3 0#64 0#64 0#64 0#64 _ fun x0Z hx0Z => ?_
  refine stepFeSub hSub hm12 0#64 0#64 0#64 0#64 x0_0 x0_1 x0_2 x0_3
    (zero_limbs4 ▸ zero_lt_p25519) hx0lt _ fun nx0 nx1 nx2 nx3 m13 hnx hltnx hm13 => ?_
  t_wp_unfold
  obtain ⟨modNe, hmodDef⟩ : ∃ b : Bool, b = (x0_0 &&& 1 != signBv) := ⟨_, rfl⟩
  rw [← hmodDef]
  refine select4K_vars modNe nx0 nx1 nx2 nx3 x0_0 x0_1 x0_2 x0_3 _
    fun x0 x1 x2 x3 hx0e hx1e hx2e hx3e => ?_
  have hxlt : limbsVal [x0, x1, x2, x3] < p25519 := by
    by_cases hm : modNe = true
    · simp only [hx0e, hx1e, hx2e, hx3e, hm, ↓reduceIte]; exact hltnx
    · simp only [hx0e, hx1e, hx2e, hx3e, hm]; exact hx0lt
  refine stepFeMul hMul hm13 x0 x1 x2 x3 ys0 ys1 ys2 ys3 _
    fun t0 t1 t2 t3 m14 ht hltt hm14 => ?_
  have hsignLt : signBv.toNat < 2 := by
    have hlt256 : leBytesToNat inBs < 2 ^ (8 * 32) := by
      have hl : inBs.length = 32 := by rw [hinBytes]; simp [bytes64]
      exact hl ▸ leBytesToNat_lt inBs
    have hp : (2 : Nat) ^ (8 * 32) = 2 * 2 ^ 255 := by decide
    omega
  refine decodeOkK_spec w3 eqP eqN x0Z signBv hsignLt _ fun rcBv hrcDef => ?_
  t_wp_unfold
  refine select4K_vars (rcBv != 0) x0 x1 x2 x3 0#64 0#64 0#64 0#64 _
    fun fx0 fx1 fx2 fx3 hfx0 hfx1 hfx2 hfx3 => ?_
  refine select4K_vars (rcBv != 0) ys0 ys1 ys2 ys3 1#64 0#64 0#64 0#64 _
    fun fy0 fy1 fy2 fy3 hfy0 hfy1 hfy2 hfy3 => ?_
  refine select4K_vars (rcBv != 0) t0 t1 t2 t3 0#64 0#64 0#64 0#64 _
    fun ft0 ft1 ft2 ft3 hft0 hft1 hft2 hft3 => ?_
  have hmodNeIff := decodeModNe_iff x0_0 x0_1 x0_2 x0_3 signBv modNe hmodDef
  have hxDef : limbsVal [x0, x1, x2, x3] =
      if modNe = true then limbsVal [nx0, nx1, nx2, nx3]
      else limbsVal [x0_0, x0_1, x0_2, x0_3] := by
    rw [hx0e, hx1e, hx2e, hx3e, select4_limbsVal]
  have hx0Z_eq : x0Z = true ↔ limbsVal [x0_0, x0_1, x0_2, x0_3] = 0 := zero_limbs4 ▸ hx0Z
  have hnxEq : limbsVal [nx0, nx1, nx2, nx3] = feNeg (limbsVal [x0_0, x0_1, x0_2, x0_3]) :=
    feNeg_eq_feSub_zero.symm ▸ zero_limbs4 ▸ hnx
  have hlen32 : inBs.length = 32 := by rw [hinBytes]; simp [bytes64]
  obtain ⟨hptRes, hres⟩ := edPointDecode_limbs_finish inBs hlen32
    (limbsVal [r0, r1, r2, y3Bv]) signBv ys0 ys1 ys2 ys3 x0 x1 x2 x3 t0 t1 t2 t3 rcBv
    fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3 ft0 ft1 ft2 ft3 u v cand vrr nu cm
    (limbsVal [x0_0, x0_1, x0_2, x0_3]) (limbsVal [nx0, nx1, nx2, nx3])
    w3 eqP eqN x0Z modNe hsignNat hyNat hw3_lt hysVal hysLt huEq hvEq hcandEq hvrrEq hnuDef
    heqP heqN hcmEq hx0Def hx0Z_eq hnxEq hmodNeIff hxDef hxlt ht hltt
    hrcDef hfx0 hfx1 hfx2 hfx3 hfy0 hfy1 hfy2 hfy3 hft0 hft1 hft2 hft3
  rcases hm14 with ⟨tmp14, hlen14, hm14'⟩
  refine store128K_of_chunks (p := out128) (m := m14) (R := R) hlen14 hb hc hd
    (sep_ac (by simp only [R']; ac_rfl) hm14') hptRes _ fun mf hmf => ?_
  refine wp_ret _ ▸ hQ _ mf ?_
  cases hdec : edPointDecode inBs with
  | none => simp only [hdec] at hres hmf; exact ⟨hres.1, hmf⟩
  | some P => simp only [hdec] at hres hmf; exact ⟨hres.1, hmf⟩

private theorem edPointDouble_bounds (P : ExtPoint) : pointBounds (edPointDouble P) :=
  ⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _⟩

private theorem edPointAdd_bounds (P1 P2 : ExtPoint) : pointBounds (edPointAdd P1 P2) :=
  ⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _⟩

private theorem array64_chunks_of_pointMemAt {p : BitVec 64} {P : ExtPoint}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : pointBounds P) (hm : (pointMemAt p P ⋆ R) m) :
    ∃ out0 : List (BitVec 64), out0.length = 16 ∧ (array64 p out0 ⋆ R) m := by
  obtain ⟨xs, hlen, _, hEq⟩ := eq_At_to_array64_16 (p := p) (extPointBytes_length P)
  rw [← extPointBytes_to_pointMemAt hb, hEq] at hm
  exact ⟨xs, hlen, hm⟩

private theorem select16_ptLimbsOk (c : Bool)
    {P1 P2 : ExtPoint}
    {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
     e0 e1 e2 e3 f0 f1 f2 f3 g0 g1 g2 g3 h0 h1 h2 h3 : BitVec 64}
    (hp1 : ptLimbsOk a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 P1)
    (hp2 : ptLimbsOk e0 e1 e2 e3 f0 f1 f2 f3 g0 g1 g2 g3 h0 h1 h2 h3 P2) :
    ptLimbsOk
      (if c = true then a0 else e0) (if c = true then a1 else e1)
      (if c = true then a2 else e2) (if c = true then a3 else e3)
      (if c = true then b0 else f0) (if c = true then b1 else f1)
      (if c = true then b2 else f2) (if c = true then b3 else f3)
      (if c = true then c0 else g0) (if c = true then c1 else g1)
      (if c = true then c2 else g2) (if c = true then c3 else g3)
      (if c = true then d0 else h0) (if c = true then d1 else h1)
      (if c = true then d2 else h2) (if c = true then d3 else h3)
      (if c = true then P1 else P2) := by
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption

private theorem ptLimbsOk_neutral :
    ptLimbsOk 0#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 edPointNeutral :=
  ⟨zero_limbs4, zero_lt_p25519, one_limbs4, one_lt_p25519,
   one_limbs4, one_lt_p25519, zero_limbs4, zero_lt_p25519⟩

private theorem ptLimbsOk_base :
    ptLimbsOk edBx0 edBx1 edBx2 edBx3 edBy0 edBy1 edBy2 edBy3
      1#64 0#64 0#64 0#64 edBt0 edBt1 edBt2 edBt3 edPointBase :=
  ⟨edBx_limbs, edPointBase_bounds.1, edBy_limbs, edPointBase_bounds.2.1,
   one_limbs4, edPointBase_bounds.2.2.1, edBt_limbs, edPointBase_bounds.2.2.2⟩

private theorem rem_sub_one_eq {rem : Nat} (h1 : 1 ≤ rem) (h256 : rem ≤ 256) :
    (BitVec.ofNat 64 rem - 1#64 : BitVec 64) = BitVec.ofNat 64 (rem - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64)]
  omega

private theorem rem_sub_one_lt {rem : Nat} (h1 : 1 ≤ rem) (h256 : rem ≤ 256) :
    (BitVec.ofNat 64 (rem - 1)).toNat < 256 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv_bit_ne_zero_iff (bit : BitVec 64) {kv rem : Nat}
    (h1 : 1 ≤ rem) (h256 : rem ≤ 256)
    (hbit : bit.toNat = kv / 2 ^ (BitVec.ofNat 64 (rem - 1)).toNat % 2) :
    (bit != 0) = true ↔ (kv / 2 ^ (rem - 1)) % 2 = 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem - 1 < 2 ^ 64 from by omega)] at hbit
  constructor
  · intro h
    have hne : bit ≠ 0#64 := by simpa using h
    have hn0 : bit.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hlt : kv / 2 ^ (rem - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  · intro h1b; simp only [bne_iff_ne, ne_eq]
    intro h0; rw [h0] at hbit; simp at hbit; omega

/-- Correctness of `ed25519_scalarmult(out128, scalar32, pt128)`. -/
theorem ed25519Scalarmult_correct (Γ : Env)
    (hAdd : ∀ args m Q X, ed25519PointAddSpec args m Q X →
      Γ "ed25519_point_add" [i64, i64, i64] [] args m Q X)
    (hDbl : ∀ args m Q X, ed25519PointDoubleSpec args m Q X →
      Γ "ed25519_point_double" [i64, i64] [] args m Q X) :
    ∀ args m Q X,
      ed25519ScalarmultSpec args m Q X → Func.spec Γ ed25519ScalarmultProg args m Q X := by
  rintro ⟨out128, pscalar, pt, ⟨⟩⟩ m Q X ⟨P, ks, out0, R, hpb, hksLen, houtLen, hm, hksMem, hQ⟩
  unfold Func.spec ed25519ScalarmultProg; dsimp only [Func.wp]
  rcases hksMem with ⟨_, Rk, hkm⟩
  obtain ⟨k0, k1, k2, k3, rfl⟩ := X25519.list4_bv_eq hksLen
  refine Bignum.load4K_spec k0 k1 k2 k3 hkm ?_
  have hinM : (array64 out128 out0 ⋆ pointMemAt pt P ⋆ R) m := hm
  let kv := limbsVal [k0, k1, k2, k3]
  refine wp_loop_break_group
    (BrkPost := fun (fx0, fx1, fx2, fx3, fy0, fy1, fy2, fy3,
                     fz0, fz1, fz2, fz3, ft0, ft1, ft2, ft3, ()) mf =>
      ∃ outC : List (BitVec 64), outC.length = 16 ∧
        ptLimbsOk fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3 fz0 fz1 fz2 fz3 ft0 ft1 ft2 ft3
          (edScalarmult kv P) ∧
        (array64 out128 outC ⋆ pointMemAt pt P ⋆ R) mf)
    (Inv := fun rem (qx0, qx1, qx2, qx3, qy0, qy1, qy2, qy3,
                     qz0, qz1, qz2, qz3, qt0, qt1, qt2, qt3, remBv, ()) mi =>
      ∃ (curQ : ExtPoint) (outC : List (BitVec 64)),
        remBv = BitVec.ofNat 64 rem ∧ 1 ≤ rem ∧ rem ≤ 256 ∧
        outC.length = 16 ∧ pointBounds curQ ∧
        ptLimbsOk qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 qz0 qz1 qz2 qz3 qt0 qt1 qt2 qt3 curQ ∧
        edScalarmultAux rem kv P curQ = edScalarmult kv P ∧
        (array64 out128 outC ⋆ pointMemAt pt P ⋆ R) mi)
    ?_ ?_ ?_
  · rintro B ⟨fx0, fx1, fx2, fx3, fy0, fy1, fy2, fy3, fz0, fz1, fz2, fz3, ft0, ft1, ft2, ft3, ⟨⟩⟩
      mf ⟨outC, houtC, hpt, hmf⟩
    t_wp_unfold
    obtain ⟨a, b, c, d, ha, hb, hc, hd, _, hsplit⟩ := array64_split_16 out128 outC houtC
    rw [hsplit] at hmf
    refine store128K_of_chunks (R := pointMemAt pt P ⋆ R) ha hb hc hd
      (sep_ac (by ac_rfl) hmf) hpt _ fun mf' hmf' => ?_
    exact wp_ret _ ▸ hQ mf' (sep_ac (by ac_rfl) hmf')
  · rintro B L rem ⟨qx0, qx1, qx2, qx3, qy0, qy1, qy2, qy3,
                    qz0, qz1, qz2, qz3, qt0, qt1, qt2, qt3, remBv, ⟨⟩⟩
      mi hB hL ⟨curQ, outC, rfl, h1, h256, houtC, hqb, hptQ, haux, hmi⟩
    t_wp_unfold
    obtain ⟨a, b, c, d, ha, hb, hc, hd, _, hsplit⟩ := array64_split_16 out128 outC houtC
    rw [hsplit] at hmi
    refine store128K_of_chunks (R := pointMemAt pt P ⋆ R) ha hb hc hd
      (sep_ac (by ac_rfl) hmi) hptQ _ fun m1 hm1 => ?_
    obtain ⟨outC1, houtC1, hm1c⟩ := array64_chunks_of_pointMemAt hqb hm1
    refine wp_call_of_spec _ _ (hDbl _ m1 _ X ⟨curQ, outC1, pointMemAt pt P ⋆ R,
      hqb, houtC1, hm1c, ⟨pointMemAt pt P ⋆ R, hm1⟩, fun m2 hm2 => ?_⟩)
    dsimp only [Arg.val] at hm2
    have hdblB : pointBounds (edPointDouble curQ) := edPointDouble_bounds curQ
    refine load128K_of_read hdblB ⟨pointMemAt pt P ⋆ R, hm2⟩ _
      fun q2x0 q2x1 q2x2 q2x3 q2y0 q2y1 q2y2 q2y3
          q2z0 q2z1 q2z2 q2z3 q2t0 q2t1 q2t2 q2t3 hpt2 => ?_
    obtain ⟨outC2, houtC2, hm2c⟩ := array64_chunks_of_pointMemAt hdblB hm2
    refine wp_call_of_spec _ _ (hAdd _ m2 _ X ⟨edPointDouble curQ, P, outC2, pointMemAt pt P ⋆ R,
      hdblB, hpb, houtC2, hm2c, ⟨pointMemAt pt P ⋆ R, hm2⟩,
      ⟨pointMemAt out128 (edPointDouble curQ) ⋆ R, sep_ac (by ac_rfl) hm2⟩, fun m3 hm3 => ?_⟩)
    dsimp only [Arg.val] at hm3
    have haddB : pointBounds (edPointAdd (edPointDouble curQ) P) := edPointAdd_bounds _ _
    refine load128K_of_read haddB ⟨pointMemAt pt P ⋆ R, hm3⟩ _
      fun qpx0 qpx1 qpx2 qpx3 qpy0 qpy1 qpy2 qpy3
          qpz0 qpz1 qpz2 qpz3 qpt0 qpt1 qpt2 qpt3 hptp => ?_
    refine rem_sub_one_eq h1 h256 ▸ X25519.extractBit4K_spec k0 k1 k2 k3
      (BitVec.ofNat 64 (rem - 1)) (rem_sub_one_lt h1 h256) _ fun bit ⟨hbit, _⟩ => ?_
    t_wp_unfold
    refine select4K_vars _ qpx0 qpx1 qpx2 qpx3 q2x0 q2x1 q2x2 q2x3 _
      fun nx0 nx1 nx2 nx3 hnx0 hnx1 hnx2 hnx3 => ?_
    refine select4K_vars _ qpy0 qpy1 qpy2 qpy3 q2y0 q2y1 q2y2 q2y3 _
      fun ny0 ny1 ny2 ny3 hny0 hny1 hny2 hny3 => ?_
    refine select4K_vars _ qpz0 qpz1 qpz2 qpz3 q2z0 q2z1 q2z2 q2z3 _
      fun nz0 nz1 nz2 nz3 hnz0 hnz1 hnz2 hnz3 => ?_
    refine select4K_vars _ qpt0 qpt1 qpt2 qpt3 q2t0 q2t1 q2t2 q2t3 _
      fun nt0 nt1 nt2 nt3 hnt0 hnt1 hnt2 hnt3 => ?_
    have hbitIff := bv_bit_ne_zero_iff bit (kv := kv) h1 h256 hbit
    let takeAdd := (bit != 0)
    let nextQ := if takeAdd = true then edPointAdd (edPointDouble curQ) P else edPointDouble curQ
    have hnextEq : nextQ =
        if (kv / 2 ^ (rem - 1)) % 2 = 1 then edPointAdd (edPointDouble curQ) P
        else edPointDouble curQ := by
      by_cases hb : takeAdd = true
      · simp [nextQ, hb, hbitIff.mp hb]
      · have hnb : ¬ (kv / 2 ^ (rem - 1)) % 2 = 1 := fun h => hb (hbitIff.mpr h)
        simp [nextQ, hb, hnb]
    have hptNext :
        ptLimbsOk nx0 nx1 nx2 nx3 ny0 ny1 ny2 ny3 nz0 nz1 nz2 nz3 nt0 nt1 nt2 nt3 nextQ := by
      rw [hnx0, hnx1, hnx2, hnx3, hny0, hny1, hny2, hny3,
        hnz0, hnz1, hnz2, hnz3, hnt0, hnt1, hnt2, hnt3]
      exact select16_ptLimbsOk takeAdd hptp hpt2
    have hnextB : pointBounds nextQ := by
      dsimp only [nextQ]
      cases takeAdd
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hdblB
      · simp only [↓reduceIte]; exact haddB
    obtain ⟨outC3, houtC3, hm3c⟩ := array64_chunks_of_pointMemAt haddB hm3
    have hm3' : (array64 out128 outC3 ⋆ pointMemAt pt P ⋆ R) m3 := sep_ac (by ac_rfl) hm3c
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hauxStep : edScalarmultAux (rem - 1) kv P nextQ = edScalarmult kv P := by
      have hne' : nextQ = if kv / 2 ^ r' % 2 = 1 then edPointAdd (edPointDouble curQ) P
          else edPointDouble curQ := by
        simpa [hr'] using hnextEq
      rw [← haux, hr', edScalarmultAux]
      simp only [Nat.succ_sub_one, hne']
    t_wp_unfold
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hpos : rem - 1 ≠ 0 := fun h0 => hne (by simp [h0])
      exact hL (rem - 1) _ m3 (by omega)
        ⟨nextQ, outC3, rfl, by omega, by omega, houtC3, hnextB, hptNext, hauxStep, hm3'⟩
    · have h0 : rem - 1 = 0 := by
        have ht := congrArg BitVec.toNat heq
        simpa [Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64)] using ht
      rw [h0, edScalarmultAux] at hauxStep
      exact hB _ m3 ⟨outC3, houtC3, hauxStep ▸ hptNext, hm3'⟩
  · intro B L hB hL
    t_wp_unfold
    refine hL 256 _ m ⟨edPointNeutral, out0, rfl, by decide, by decide, houtLen,
      edPointNeutral_bounds, ptLimbsOk_neutral, rfl, hinM⟩

/-- Correctness of `ed25519_scalarmult_base_raw(out32, k0..k3)`. -/
theorem ed25519ScalarmultBaseRaw_correct (Γ : Env)
    (hSqr : ∀ args m Q X, X25519.feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hMul : ∀ args m Q X, X25519.feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hAdd : ∀ args m Q X, X25519.feAddPtSpec args m Q X →
      Γ "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSub : ∀ args m Q X, X25519.feSubPtSpec args m Q X →
      Γ "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hInv : ∀ args m Q X, X25519.feInvSpec args m Q X →
      Γ "fe_inv" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X,
      ed25519ScalarmultBaseRawSpec args m Q X →
        Func.spec Γ ed25519ScalarmultBaseRawProg args m Q X := by
  rintro ⟨out32, k0, k1, k2, k3, ⟨⟩⟩ m Q X ⟨out0, R, houtLen, hm, hQ⟩
  unfold Func.spec ed25519ScalarmultBaseRawProg; dsimp only [Func.wp]
  let kv := limbsVal [k0, k1, k2, k3]
  refine wp_loop_break_group
    (BrkPost := fun (fx0, fx1, fx2, fx3, fy0, fy1, fy2, fy3, fz0, fz1, fz2, fz3,
                     _ft0, _ft1, _ft2, _ft3, ()) mf =>
      limbsVal [fx0, fx1, fx2, fx3] = (edScalarmultBase kv).X ∧ (edScalarmultBase kv).X < p25519 ∧
      limbsVal [fy0, fy1, fy2, fy3] = (edScalarmultBase kv).Y ∧ (edScalarmultBase kv).Y < p25519 ∧
      limbsVal [fz0, fz1, fz2, fz3] = (edScalarmultBase kv).Z ∧ (edScalarmultBase kv).Z < p25519 ∧
      tmpMem4 out32 R mf)
    (Inv := fun rem (qx0, qx1, qx2, qx3, qy0, qy1, qy2, qy3,
                     qz0, qz1, qz2, qz3, qt0, qt1, qt2, qt3, remBv, ()) mi =>
      ∃ curQ : ExtPoint,
        remBv = BitVec.ofNat 64 rem ∧ 1 ≤ rem ∧ rem ≤ 256 ∧ pointBounds curQ ∧
        ptLimbsOk qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 qz0 qz1 qz2 qz3 qt0 qt1 qt2 qt3 curQ ∧
        edScalarmultAux rem kv edPointBase curQ = edScalarmultBase kv ∧
        tmpMem4 out32 R mi)
    ?_ ?_ ?_
  · rintro B ⟨fx0, fx1, fx2, fx3, fy0, fy1, fy2, fy3, fz0, fz1, fz2, fz3,
      _ft0, _ft1, _ft2, _ft3, ⟨⟩⟩ mf ⟨hx, hxlt, hy, hylt, hz, hzlt, htmp⟩
    t_wp_unfold
    rcases htmp with ⟨outF, houtF, hmf⟩
    refine edEncodePointK_wp hInv hMul houtF hmf fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3
      fz0 fz1 fz2 fz3 hx hy hz _ fun ws mf' hws hbytes hmf' => ?_
    exact wp_ret _ ▸ hQ ws mf' hws hbytes hmf'
  · rintro B L rem ⟨qx0, qx1, qx2, qx3, qy0, qy1, qy2, qy3,
                    qz0, qz1, qz2, qz3, qt0, qt1, qt2, qt3, remBv, ⟨⟩⟩
      mi hB hL ⟨curQ, rfl, h1, h256, hqb, hptQ, haux, htmp⟩
    t_wp_unfold
    refine edPointDoubleK_wp hSqr hMul hAdd hSub htmp qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3
      qz0 qz1 qz2 qz3 hptQ.1 hptQ.2.1 hptQ.2.2.1 hptQ.2.2.2.1 hptQ.2.2.2.2.1 hptQ.2.2.2.2.2.1 _
      fun q2x0 q2x1 q2x2 q2x3 q2y0 q2y1 q2y2 q2y3 q2z0 q2z1 q2z2 q2z3 q2t0 q2t1 q2t2 q2t3
          m1 hpt2 htmp1 => ?_
    refine const4K_spec _ _ _ _ _ ?_
    refine const4K_spec _ _ _ _ _ ?_
    refine const4K_spec _ _ _ _ _ ?_
    refine const4K_spec _ _ _ _ _ ?_
    refine edPointAddK_wp hMul hAdd hSub htmp1
      q2x0 q2x1 q2x2 q2x3 q2y0 q2y1 q2y2 q2y3 q2z0 q2z1 q2z2 q2z3 q2t0 q2t1 q2t2 q2t3
      edBx0 edBx1 edBx2 edBx3 edBy0 edBy1 edBy2 edBy3
      1#64 0#64 0#64 0#64 edBt0 edBt1 edBt2 edBt3
      hpt2 ptLimbsOk_base _
      fun qpx0 qpx1 qpx2 qpx3 qpy0 qpy1 qpy2 qpy3 qpz0 qpz1 qpz2 qpz3 qpt0 qpt1 qpt2 qpt3
          m2 hptp htmp2 => ?_
    refine rem_sub_one_eq h1 h256 ▸ X25519.extractBit4K_spec k0 k1 k2 k3
      (BitVec.ofNat 64 (rem - 1)) (rem_sub_one_lt h1 h256) _ fun bit ⟨hbit, _⟩ => ?_
    t_wp_unfold
    refine select4K_vars _ qpx0 qpx1 qpx2 qpx3 q2x0 q2x1 q2x2 q2x3 _
      fun nx0 nx1 nx2 nx3 hnx0 hnx1 hnx2 hnx3 => ?_
    refine select4K_vars _ qpy0 qpy1 qpy2 qpy3 q2y0 q2y1 q2y2 q2y3 _
      fun ny0 ny1 ny2 ny3 hny0 hny1 hny2 hny3 => ?_
    refine select4K_vars _ qpz0 qpz1 qpz2 qpz3 q2z0 q2z1 q2z2 q2z3 _
      fun nz0 nz1 nz2 nz3 hnz0 hnz1 hnz2 hnz3 => ?_
    refine select4K_vars _ qpt0 qpt1 qpt2 qpt3 q2t0 q2t1 q2t2 q2t3 _
      fun nt0 nt1 nt2 nt3 hnt0 hnt1 hnt2 hnt3 => ?_
    have hbitIff := bv_bit_ne_zero_iff bit (kv := kv) h1 h256 hbit
    let takeAdd := (bit != 0)
    let nextQ := if takeAdd = true then edPointAdd (edPointDouble curQ) edPointBase
      else edPointDouble curQ
    have hnextEq : nextQ =
        if (kv / 2 ^ (rem - 1)) % 2 = 1 then edPointAdd (edPointDouble curQ) edPointBase
        else edPointDouble curQ := by
      by_cases hb : takeAdd = true
      · simp [nextQ, hb, hbitIff.mp hb]
      · have hnb : ¬ (kv / 2 ^ (rem - 1)) % 2 = 1 := fun h => hb (hbitIff.mpr h)
        simp [nextQ, hb, hnb]
    have hptNext :
        ptLimbsOk nx0 nx1 nx2 nx3 ny0 ny1 ny2 ny3 nz0 nz1 nz2 nz3 nt0 nt1 nt2 nt3 nextQ := by
      rw [hnx0, hnx1, hnx2, hnx3, hny0, hny1, hny2, hny3,
        hnz0, hnz1, hnz2, hnz3, hnt0, hnt1, hnt2, hnt3]
      exact select16_ptLimbsOk takeAdd hptp hpt2
    have hnextB : pointBounds nextQ := by
      dsimp only [nextQ]
      cases takeAdd
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact edPointDouble_bounds _
      · simp only [↓reduceIte]; exact edPointAdd_bounds _ _
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hauxStep : edScalarmultAux (rem - 1) kv edPointBase nextQ = edScalarmultBase kv := by
      have hne' : nextQ = if kv / 2 ^ r' % 2 = 1 then edPointAdd (edPointDouble curQ) edPointBase
          else edPointDouble curQ := by
        simpa [hr'] using hnextEq
      rw [← haux, hr', edScalarmultAux]
      simp only [Nat.succ_sub_one, hne']
    t_wp_unfold
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hpos : rem - 1 ≠ 0 := fun h0 => hne (by simp [h0])
      exact hL (rem - 1) _ m2 (by omega)
        ⟨nextQ, rfl, by omega, by omega, hnextB, hptNext, hauxStep, htmp2⟩
    · have h0 : rem - 1 = 0 := by
        have ht := congrArg BitVec.toNat heq
        simpa [Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64)] using ht
      rw [h0, edScalarmultAux] at hauxStep
      rcases hptNext with ⟨hx, hxlt, hy, hylt, hz, hzlt, _, _⟩
      exact hB _ m2 ⟨hauxStep ▸ hx, hauxStep ▸ hxlt, hauxStep ▸ hy, hauxStep ▸ hylt,
        hauxStep ▸ hz, hauxStep ▸ hzlt, htmp2⟩
  · intro B L hB hL
    t_wp_unfold
    refine hL 256 _ m ⟨edPointNeutral, rfl, by decide, by decide, edPointNeutral_bounds,
      ptLimbsOk_neutral, rfl, ⟨out0, houtLen, hm⟩⟩

/-- Correctness of `ed25519_scalarmult_base(out32, scalar32)`. -/
theorem ed25519ScalarmultBase_correct (Γ : Env)
    (hRaw : ∀ args m Q X, ed25519ScalarmultBaseRawSpec args m Q X →
      Γ "ed25519_scalarmult_base_raw" [i64, i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X,
      ed25519ScalarmultBaseSpec args m Q X →
        Func.spec Γ ed25519ScalarmultBaseProg args m Q X := by
  rintro ⟨out32, pscalar, ⟨⟩⟩ m Q X ⟨ks, out0, R, hks, hout, hm, ⟨_, Rk, hkm⟩, hQ⟩
  unfold Func.spec ed25519ScalarmultBaseProg; dsimp only [Func.wp]
  obtain ⟨k0, k1, k2, k3, rfl⟩ := X25519.list4_bv_eq hks
  refine Bignum.load4K_spec k0 k1 k2 k3 hkm ?_
  refine wp_call_of_spec _ _ (hRaw _ m _ X ⟨out0, R, hout, hm, fun rs m' hrs hbytes hm' => ?_⟩)
  dsimp only [Arg.val] at hbytes hm' ⊢
  rw [wp_ret]
  exact hQ rs m' hrs (by rw [hbytes, edScalarmultBaseSpec, leBytesToNat_bytes64]) hm'

/-- Correctness of `ed25519_derive_pubkey(out32, h32)`. -/
theorem ed25519DerivePubkey_correct (Γ : Env)
    (hRaw : ∀ args m Q X, ed25519ScalarmultBaseRawSpec args m Q X →
      Γ "ed25519_scalarmult_base_raw" [i64, i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X,
      ed25519DerivePubkeySpec args m Q X → Func.spec Γ ed25519DerivePubkeyProg args m Q X := by
  rintro ⟨out32, ph, ⟨⟩⟩ m Q X ⟨hs, out0, R, hhs, hout, hm, ⟨_, Rh, hhm⟩, hQ⟩
  unfold Func.spec ed25519DerivePubkeyProg; dsimp only [Func.wp]
  obtain ⟨s0, s1, s2, s3, rfl⟩ := X25519.list4_bv_eq hhs
  refine Bignum.load4K_spec s0 s1 s2 s3 hhm ?_
  refine X25519.clampScalar4K_spec s0 s1 s2 s3 _ fun k0 k1 k2 k3 hclamp => ?_
  refine wp_call_of_spec _ _ (hRaw _ m _ X ⟨out0, R, hout, hm, fun rs m' hrs hbytes hm' => ?_⟩)
  dsimp only [Arg.val] at hbytes hm' ⊢
  rw [clampScalarNat_eq_x25519] at hclamp
  rw [wp_ret]
  exact hQ rs m' hrs (by rw [hbytes, hclamp, edDerivePubkeySpec, leBytesToNat_bytes64]) hm'

private theorem add_mul_lt {a b k m : Nat} (ha : a < k) (hb : b < m) : a + k * b < k * m := by
  calc a + k * b < k + k * b := Nat.add_lt_add_right ha _
    _ = k * (b + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ k * m := Nat.mul_le_mul_left k hb

private theorem limbsVal8_split (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    limbsVal [x0, x1, x2, x3, x4, x5, x6, x7] =
      limbsVal [x0, x1, x2, x3] + 2 ^ 256 * limbsVal [x4, x5, x6, x7] := by
  simp only [limbsVal]; omega

private theorem pow2_256_256 : (2 : Nat) ^ 256 * 2 ^ 256 = 2 ^ 512 := by
  have h := (Nat.pow_add 2 256 256).symm
  rwa [show (256 + 256 : Nat) = 512 from rfl] at h

private theorem pow2_384_128 : (2 : Nat) ^ 384 * 2 ^ 128 = 2 ^ 512 := by
  have h := (Nat.pow_add 2 384 128).symm
  rwa [show (384 + 128 : Nat) = 512 from rfl] at h

private theorem limbsVal8_lt_pow512 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    limbsVal [x0, x1, x2, x3, x4, x5, x6, x7] < 2 ^ 512 := by
  rw [limbsVal8_split, ← pow2_256_256]
  exact add_mul_lt (limbsVal4_lt_pow256 x0 x1 x2 x3) (limbsVal4_lt_pow256 x4 x5 x6 x7)

private theorem mulRow2_eq {C a0 a1 : Nat} {p0 p1 p2 p3 p4 q1 q2 q3 q4 q5 : BitVec 64}
    (hp : limbsVal [p0, p1, p2, p3, p4] = C * a0)
    (hq : limbsVal [q1, q2, q3, q4, q5] = C * a1 + limbsVal [p1, p2, p3, p4]) :
    limbsVal [p0, q1, q2, q3, q4, q5] = C * (a0 + 2 ^ 64 * a1) := by
  have h1 : limbsVal [p0, q1, q2, q3, q4, q5] =
      limbsVal [p0, p1, p2, p3, p4] + 2 ^ 64 * (C * a1) := by
    simp only [limbsVal] at hq ⊢; omega
  rw [h1, hp, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ 64) C, Nat.mul_assoc]

private theorem mulRow3_eq {C a0 a1 a2 : Nat}
    {u0 u1 u2 u3 u4 v1 v2 v3 v4 v5 w2 w3 w4 w5 w6 : BitVec 64}
    (hu : limbsVal [u0, u1, u2, u3, u4] = C * a0)
    (hv : limbsVal [v1, v2, v3, v4, v5] = C * a1 + limbsVal [u1, u2, u3, u4])
    (hw : limbsVal [w2, w3, w4, w5, w6] = C * a2 + limbsVal [v2, v3, v4, v5]) :
    limbsVal [u0, v1, w2, w3, w4, w5, w6] = C * (a0 + 2 ^ 64 * (a1 + 2 ^ 64 * a2)) := by
  have h1 := mulRow2_eq hu hv
  have h2 : limbsVal [u0, v1, w2, w3, w4, w5, w6] =
      limbsVal [u0, v1, v2, v3, v4, v5] + 2 ^ 128 * (C * a2) := by
    simp only [limbsVal] at hw ⊢; omega
  rw [h2, h1, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from by decide]
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]

private theorem barrett_stage1_add {r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6Bv x0 x1 x2 x3 x4 x5
    p0 q1 q2 q3 q4 q5 : BitVec 64} {c3 c4 c5 : Bool}
    (hr1_6 : r1_6Bv.toNat = c5.toNat)
    (hc3 : c3.toNat * 2 ^ 256 + limbsVal [r1_0, r1_1, r1_2, r1_3] =
      limbsVal [x0, x1, x2, x3] + limbsVal [p0, q1, q2, q3])
    (hc4 : c4.toNat * 2 ^ 64 + r1_4.toNat = x4.toNat + q4.toNat + c3.toNat)
    (hc5 : c5.toNat * 2 ^ 64 + r1_5.toNat = x5.toNat + q5.toNat + c4.toNat) :
    limbsVal [r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6Bv] =
      limbsVal [x0, x1, x2, x3, x4, x5] + limbsVal [p0, q1, q2, q3, q4, q5] := by
  simp only [limbsVal] at hc3 ⊢
  rw [hr1_6]
  omega

private theorem if_lt_eq_if_ge (a L : Nat) :
    (if a < L then a else a - L) = (if a ≥ L then a - L else a) := by
  by_cases h : a < L
  · simp [h, show ¬ a ≥ L by omega]
  · simp [h, show a ≥ L by omega]

private theorem edScalarReduce8K_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    (∀ z0 z1 z2 z3 : BitVec 64,
      limbsVal [z0, z1, z2, z3] = limbsVal [x0, x1, x2, x3, x4, x5, x6, x7] % edL →
      wp Γ Q X (k z0 z1 z2 z3) m) →
    wp Γ Q X (edScalarReduce8K x0 x1 x2 x3 x4 x5 x6 x7 k) m := by
  intro hk; unfold edScalarReduce8K
  refine const4K_spec _ _ _ _ _ ?_
  refine mulRow0K_spec edR0 edR1 edR2 edR3 x6 _ fun p0 p1 p2 p3 p4 hp => ?_
  refine mulRowAccK_spec edR0 edR1 edR2 edR3 x7 p1 p2 p3 p4 _ fun q1 q2 q3 q4 q5 hq => ?_
  refine add4K_spec x0 x1 x2 x3 p0 q1 q2 q3 _ fun r1_0 r1_1 r1_2 r1_3 c3 hc3 => ?_
  refine wp_addc _ _ _ _ fun r1_4 c4 hc4 => ?_
  refine wp_addc _ _ _ _ fun r1_5 c5 hc5 => ?_
  t_wp_unfold; dsimp only [Arg.val] at hp hq hc3 hc4 hc5 ⊢
  rw [edR_limbs] at hp hq
  let Xv := limbsVal [x0, x1, x2, x3, x4, x5, x6, x7]
  let r1 := Xv % 2 ^ 384 + (Xv / 2 ^ 384) * edR384
  have hxLt : Xv < 2 ^ 512 := limbsVal8_lt_pow512 x0 x1 x2 x3 x4 x5 x6 x7
  have hr1Lt : r1 < 2 ^ 385 := by
    have hr : edR384 < 2 ^ 250 := by decide
    have hlo : Xv % 2 ^ 384 < 2 ^ 384 := Nat.mod_lt _ (Nat.two_pow_pos 384)
    have hhi : Xv / 2 ^ 384 < 2 ^ 128 := Nat.div_lt_of_lt_mul (pow2_384_128 ▸ hxLt)
    have hmul : (Xv / 2 ^ 384) * edR384 < 2 ^ 128 * 2 ^ 250 := by
      have h1 := Nat.mul_le_mul (Nat.le_pred_of_lt hhi) (Nat.le_of_lt hr)
      have h2 : (2 ^ 128 - 1) * 2 ^ 250 < 2 ^ 128 * 2 ^ 250 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 250)
      exact Nat.lt_of_le_of_lt h1 h2
    have h384 : (2 : Nat) ^ 384 = 2 ^ 134 * 2 ^ 250 := by
      have h := Nat.pow_add 2 134 250
      rwa [show (134 + 250 : Nat) = 384 from rfl] at h
    have h385 : (2 : Nat) ^ 385 = 2 ^ 135 * 2 ^ 250 := by
      have h := Nat.pow_add 2 135 250
      rwa [show (135 + 250 : Nat) = 385 from rfl] at h
    have hs : (2 : Nat) ^ 134 + 2 ^ 128 ≤ 2 ^ 135 := by decide
    have hsum : r1 < 2 ^ 134 * 2 ^ 250 + 2 ^ 128 * 2 ^ 250 := by
      dsimp only [r1]; rw [← h384]; exact Nat.add_lt_add hlo hmul
    rw [h385, ← Nat.add_mul] at *
    exact Nat.lt_of_lt_of_le hsum (Nat.mul_le_mul_right _ hs)
  let r1_6Bv : BitVec 64 := if c5 = true then 1#64 else 0#64
  have hr1_6ToNat : r1_6Bv.toNat = c5.toNat := by cases c5 <;> rfl
  have hpx : limbsVal [p0, q1, q2, q3, q4, q5] =
      edR384 * (x6.toNat + 2 ^ 64 * x7.toNat) := mulRow2_eq hp hq
  have hr1Add := barrett_stage1_add hr1_6ToNat hc3 hc4 hc5
  have hr1Limbs : limbsVal [r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6Bv] = r1 := by
    have hsplitX : limbsVal [x0, x1, x2, x3, x4, x5] +
        2 ^ 384 * (x6.toNat + 2 ^ 64 * x7.toNat) = Xv := by
      simp only [Xv, limbsVal]; omega
    have hloLt : limbsVal [x0, x1, x2, x3, x4, x5] < 2 ^ 256 * 2 ^ 128 := by
      have hs : limbsVal [x0, x1, x2, x3, x4, x5] =
          limbsVal [x0, x1, x2, x3] + 2 ^ 256 * (x4.toNat + 2 ^ 64 * x5.toNat) := by
        simp only [limbsVal]; omega
      have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
      rw [hs, h128]
      exact add_mul_lt (limbsVal4_lt_pow256 _ _ _ _) (add_mul_lt x4.isLt x5.isLt)
    have hM384 : (2 : Nat) ^ 256 * 2 ^ 128 = 2 ^ 384 := by
      have h := (Nat.pow_add 2 256 128).symm
      rwa [show (256 + 128 : Nat) = 384 from rfl] at h
    have hsplitM : limbsVal [x0, x1, x2, x3, x4, x5] +
        (2 ^ 256 * 2 ^ 128) * (x6.toNat + 2 ^ 64 * x7.toNat) = Xv := by
      rw [hM384]; exact hsplitX
    have hloX : Xv % 2 ^ 384 = limbsVal [x0, x1, x2, x3, x4, x5] := by
      rw [← hM384]; exact lo_mod_of_split hsplitM hloLt
    have hhiX : Xv / 2 ^ 384 = x6.toNat + 2 ^ 64 * x7.toNat := by
      rw [← hM384]
      exact hi_div_of_split hsplitM hloLt
        (Nat.mul_pos (Nat.two_pow_pos 256) (Nat.two_pow_pos 128))
    have hloLt384 : limbsVal [x0, x1, x2, x3, x4, x5] < 2 ^ 384 := hM384 ▸ hloLt
    rw [hr1Add, hpx, ← hloX, ← hhiX, Nat.mul_comm]
  refine shr252To3K_spec r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6Bv
    (by rw [hr1_6ToNat]; cases c5 <;> decide) _ fun a0 a1 a2 ha => ?_
  have haEq : limbsVal [a0, a1, a2] = r1 / 2 ^ 252 := by rw [ha, hr1Limbs]
  have haLt : limbsVal [a0, a1, a2] < 2 ^ 133 := by
    have h385 : (2 : Nat) ^ 385 = 2 ^ 252 * 2 ^ 133 := by
      have h := Nat.pow_add 2 252 133
      rwa [show (252 + 133 : Nat) = 385 from rfl] at h
    rw [haEq]; exact Nat.div_lt_of_lt_mul (h385.symm ▸ hr1Lt)
  refine const4K_spec _ _ _ _ _ ?_
  refine mulRow0K_spec edMu0 edMu1 edMu2 edMu3 a0 _ fun u0 u1 u2 u3 u4 hu => ?_
  refine mulRowAccK_spec edMu0 edMu1 edMu2 edMu3 a1 u1 u2 u3 u4 _ fun v1 v2 v3 v4 v5 hv => ?_
  refine mulRowAccK_spec edMu0 edMu1 edMu2 edMu3 a2 v2 v3 v4 v5 _ fun w2 w3 w4 w5 w6 hw => ?_
  rw [edMu_limbs] at hu hv hw
  have hprodMu : limbsVal [u0, v1, w2, w3, w4, w5, w6] = limbsVal [a0, a1, a2] * edMu504 := by
    rw [mulRow3_eq hu hv hw, Nat.mul_comm]; simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
  have hw6Lt : w6.toNat < 2 ^ 60 := by
    have hmu : edMu504 < 2 ^ 253 := by decide
    have hmul : limbsVal [a0, a1, a2] * edMu504 < 2 ^ 384 * 2 ^ 60 := by
      have ha188 : limbsVal [a0, a1, a2] < 2 ^ 128 * 2 ^ 60 := Nat.lt_trans haLt (by decide)
      have hmu256 : edMu504 < 2 ^ 256 := Nat.lt_trans hmu (by decide)
      have hM384 : (2 : Nat) ^ 256 * 2 ^ 128 = 2 ^ 384 := by
        have h := (Nat.pow_add 2 256 128).symm
        rwa [show (256 + 128 : Nat) = 384 from rfl] at h
      have h1 := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt ha188) hmu256
        (Nat.mul_pos (Nat.two_pow_pos 128) (Nat.two_pow_pos 60))
      rw [show (2 : Nat) ^ 128 * 2 ^ 60 * 2 ^ 256 = (2 ^ 256 * 2 ^ 128) * 2 ^ 60 by ac_rfl,
        hM384] at h1
      exact h1
    have hle : 2 ^ 384 * w6.toNat ≤ limbsVal [u0, v1, w2, w3, w4, w5, w6] := by
      simp only [limbsVal]; omega
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (by rwa [hprodMu] at hle) hmul)
  refine shr252To3K_spec u0 v1 w2 w3 w4 w5 w6 hw6Lt _ fun k0 k1 k2 hkv => ?_
  have hqEq : limbsVal [k0, k1, k2] = ((r1 / 2 ^ 252) * edMu504) / 2 ^ 252 := by
    rw [hkv, hprodMu, haEq]
  refine const4K_spec _ _ _ _ _ ?_
  refine mulRow0K_spec edL0 edL1 edL2 edL3 k0 _ fun ql0 t1 t2 t3 t4 ht => ?_
  refine mulRowAccK_spec edL0 edL1 edL2 edL3 k1 t1 t2 t3 t4 _ fun ql1 s2 s3 s4 s5 hs => ?_
  refine mulRowAccK_spec edL0 edL1 edL2 edL3 k2 s2 s3 s4 s5 _ fun ql2 ql3 y4 y5 y6 hy => ?_
  rw [edL_limbs] at ht hs hy
  have hprodL : limbsVal [ql0, ql1, ql2, ql3, y4, y5, y6] = limbsVal [k0, k1, k2] * edL := by
    rw [mulRow3_eq ht hs hy, Nat.mul_comm]; simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
  refine sub4K_spec r1_0 r1_1 r1_2 r1_3 ql0 ql1 ql2 ql3 _ fun d0 d1 d2 d3 _w hd => ?_
  have hqle : limbsVal [k0, k1, k2] * edL ≤ r1 := by
    have hMpos : 0 < (2 : Nat) ^ 252 := Nat.two_pow_pos 252
    have h1 : limbsVal [k0, k1, k2] * 2 ^ 252 ≤ (r1 / 2 ^ 252) * edMu504 := by
      rw [hqEq]; exact Nat.div_mul_le_self _ _
    have h2 : edMu504 * edL ≤ 2 ^ 252 * 2 ^ 252 := by decide
    have h3 : (limbsVal [k0, k1, k2] * edL) * 2 ^ 252 ≤ r1 * 2 ^ 252 := by
      calc (limbsVal [k0, k1, k2] * edL) * 2 ^ 252
          = (limbsVal [k0, k1, k2] * 2 ^ 252) * edL := Nat.mul_right_comm _ _ _
        _ ≤ ((r1 / 2 ^ 252) * edMu504) * edL := Nat.mul_le_mul_right _ h1
        _ = (r1 / 2 ^ 252) * (edMu504 * edL) := Nat.mul_assoc _ _ _
        _ ≤ (r1 / 2 ^ 252) * (2 ^ 252 * 2 ^ 252) := Nat.mul_le_mul_left _ h2
        _ = ((r1 / 2 ^ 252) * 2 ^ 252) * 2 ^ 252 := (Nat.mul_assoc _ _ _).symm
        _ ≤ r1 * 2 ^ 252 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    exact Nat.le_of_mul_le_mul_right h3 hMpos
  have hbar := barrett_reduce_L_eq Xv hxLt
  have hdStep : limbsVal [d0, d1, d2, d3] = edBarrettStep Xv := by
    have hstep : edBarrettStep Xv = r1 - limbsVal [k0, k1, k2] * edL := by
      dsimp only [edBarrettStep]; rw [hqEq]
    have hdlt := limbsVal4_lt_pow256 d0 d1 d2 d3
    have hr1Split : limbsVal [r1_0, r1_1, r1_2, r1_3] +
        2 ^ 256 * limbsVal [r1_4, r1_5, r1_6Bv] = r1 := by
      rw [← hr1Limbs]; simp only [limbsVal]; omega
    have hqlSplit : limbsVal [ql0, ql1, ql2, ql3] +
        2 ^ 256 * limbsVal [y4, y5, y6] = limbsVal [k0, k1, k2] * edL := by
      rw [← hprodL]; simp only [limbsVal]; omega
    have hsubEq : limbsVal [d0, d1, d2, d3] + limbsVal [ql0, ql1, ql2, ql3] =
        limbsVal [r1_0, r1_1, r1_2, r1_3] + _w.toNat * 2 ^ 256 := hd
    have hcong : (limbsVal [d0, d1, d2, d3] : Int) % 2 ^ 256 =
        (edBarrettStep Xv : Int) % 2 ^ 256 := by
      have : (limbsVal [d0, d1, d2, d3] : Int) - edBarrettStep Xv =
          ((_w.toNat : Int) + (limbsVal [y4, y5, y6] : Int) -
            (limbsVal [r1_4, r1_5, r1_6Bv] : Int)) * 2 ^ 256 := by omega
      have hdiv : ((2 : Int) ^ 256) ∣ ((limbsVal [d0, d1, d2, d3] : Int) - edBarrettStep Xv) :=
        ⟨_, by rw [this, Int.mul_comm]⟩
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
    have h1 : (limbsVal [d0, d1, d2, d3] : Int) % 2 ^ 256 = limbsVal [d0, d1, d2, d3] := by
      exact_mod_cast Nat.mod_eq_of_lt hdlt
    have h2 : (edBarrettStep Xv : Int) % 2 ^ 256 = edBarrettStep Xv := by
      exact_mod_cast Nat.mod_eq_of_lt hbar.2.1
    rw [h1, h2] at hcong
    exact_mod_cast hcong
  refine condSubLK_spec d0 d1 d2 d3 _ fun y0 y1 y2 y3 hy => ?_
  refine condSubLK_spec y0 y1 y2 y3 _ fun z0 z1 z2 z3 hz => ?_
  refine hk z0 z1 z2 z3 ?_
  rw [hz, hy, hdStep, if_lt_eq_if_ge, if_lt_eq_if_ge]
  exact barrett_condSub2_eq Xv hxLt

/-- Correctness of `ed25519_scalar_reduce(out32, in64)`. -/
theorem ed25519ScalarReduce_correct (Γ : Env) :
    ∀ args m Q X,
      ed25519ScalarReduceSpec args m Q X → Func.spec Γ ed25519ScalarReduceProg args m Q X := by
  rintro ⟨out32, pin64, ⟨⟩⟩ m Q X ⟨ins, out0, R, hins, hout, hm, ⟨R2, hm2⟩, hQ⟩
  unfold Func.spec ed25519ScalarReduceProg; dsimp only [Func.wp]
  obtain ⟨xsLo, xsHi, hloL, hhiL, hcat, hsp⟩ := array64_split_4_4 pin64 ins hins
  rw [hsp] at hm2
  obtain ⟨x0, x1, x2, x3, hxlo⟩ := X25519.list4_bv_eq hloL
  obtain ⟨x4, x5, x6, x7, hxhi⟩ := X25519.list4_bv_eq hhiL
  subst hxlo; subst hxhi
  refine load4K_spec x0 x1 x2 x3 (R := array64 (pin64 + 32#64) [x4, x5, x6, x7] ⋆ R2)
    (sep_ac (by ac_rfl) hm2) ?_
  t_wp_unfold
  refine load4K_spec x4 x5 x6 x7 (R := array64 pin64 [x0, x1, x2, x3] ⋆ R2)
    (sep_ac (by simp only [show (32#64 : BitVec 64) = 32 from rfl]; ac_rfl) hm2) ?_
  refine edScalarReduce8K_wp x0 x1 x2 x3 x4 x5 x6 x7 _ fun r0 r1 r2 r3 hr => ?_
  refine store4K_spec hout hm fun mf hmf => ?_
  rw [wp_ret]
  exact hQ [r0, r1, r2, r3] mf rfl (by
    rw [bytes64_4_eq_natToLEBytes _ rfl, hr, hcat]
    change natToLEBytes 32 (limbsVal [x0, x1, x2, x3, x4, x5, x6, x7] % edL) =
      edScalarReduceBytes (bytes64 ([x0, x1, x2, x3] ++ [x4, x5, x6, x7]))
    dsimp only [edScalarReduceBytes, edScalarReduce]
    rw [leBytesToNat_bytes64]
    simp only [List.cons_append, List.nil_append]) hmf

private theorem muladd_sum_eq {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
    p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 64} {cw3 cw4 cw5 cw6 cw7 : Bool}
    (hp : limbsVal [p0, p1, p2, p3, p4, p5, p6, p7] =
      limbsVal [a0, a1, a2, a3] * limbsVal [b0, b1, b2, b3])
    (hcw3 : cw3.toNat * 2 ^ 256 + limbsVal [s0, s1, s2, s3] =
      limbsVal [p0, p1, p2, p3] + limbsVal [c0, c1, c2, c3])
    (hcw4 : cw4.toNat * 2 ^ 64 + s4.toNat =
      p4.toNat + BitVec.toNat (0#64 : BitVec 64) + cw3.toNat)
    (hcw5 : cw5.toNat * 2 ^ 64 + s5.toNat =
      p5.toNat + BitVec.toNat (0#64 : BitVec 64) + cw4.toNat)
    (hcw6 : cw6.toNat * 2 ^ 64 + s6.toNat =
      p6.toNat + BitVec.toNat (0#64 : BitVec 64) + cw5.toNat)
    (hcw7 : cw7.toNat * 2 ^ 64 + s7.toNat =
      p7.toNat + BitVec.toNat (0#64 : BitVec 64) + cw6.toNat) :
    limbsVal [s0, s1, s2, s3, s4, s5, s6, s7] =
      limbsVal [a0, a1, a2, a3] * limbsVal [b0, b1, b2, b3] + limbsVal [c0, c1, c2, c3] := by
  have hz : BitVec.toNat (0#64 : BitVec 64) = 0 := rfl
  have h256eq : (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by decide
  have hhiAdd : cw7.toNat * 2 ^ 256 + limbsVal [s4, s5, s6, s7] =
      limbsVal [p4, p5, p6, p7] + cw3.toNat := by
    rw [hz, Nat.add_zero] at hcw4 hcw5 hcw6 hcw7
    simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
    calc cw7.toNat * 2 ^ 256 +
          (s4.toNat + 2 ^ 64 * (s5.toNat + 2 ^ 64 * (s6.toNat + 2 ^ 64 * s7.toNat)))
        = s4.toNat + 2 ^ 64 * (s5.toNat + 2 ^ 64 *
            (s6.toNat + 2 ^ 64 * (cw7.toNat * 2 ^ 64 + s7.toNat))) := by
          rw [h256eq]; simp only [Nat.mul_add]; ac_rfl
      _ = s4.toNat + 2 ^ 64 * (s5.toNat + 2 ^ 64 *
            (cw6.toNat * 2 ^ 64 + s6.toNat + 2 ^ 64 * p7.toNat)) := by
          rw [hcw7]; simp only [Nat.mul_add]
          rw [Nat.mul_comm (2 ^ 64) cw6.toNat]; ac_rfl
      _ = s4.toNat + 2 ^ 64 * (cw5.toNat * 2 ^ 64 + s5.toNat +
            2 ^ 64 * (p6.toNat + 2 ^ 64 * p7.toNat)) := by
          rw [hcw6]; simp only [Nat.mul_add]
          rw [Nat.mul_comm (2 ^ 64) cw5.toNat]; ac_rfl
      _ = (cw4.toNat * 2 ^ 64 + s4.toNat) +
            2 ^ 64 * (p5.toNat + 2 ^ 64 * (p6.toNat + 2 ^ 64 * p7.toNat)) := by
          rw [hcw5]; simp only [Nat.mul_add]
          rw [Nat.mul_comm (2 ^ 64) cw4.toNat]; ac_rfl
      _ = (p4.toNat + 2 ^ 64 * (p5.toNat + 2 ^ 64 * (p6.toNat + 2 ^ 64 * p7.toNat))) +
            cw3.toNat := by
          rw [hcw4]; ac_rfl
  have hs8 := limbsVal8_split s0 s1 s2 s3 s4 s5 s6 s7
  have hp8 := limbsVal8_split p0 p1 p2 p3 p4 p5 p6 p7
  have haddEq : cw7.toNat * 2 ^ 512 + limbsVal [s0, s1, s2, s3, s4, s5, s6, s7] =
      limbsVal [a0, a1, a2, a3] * limbsVal [b0, b1, b2, b3] + limbsVal [c0, c1, c2, c3] := by
    rw [← pow2_256_256, hs8]
    calc cw7.toNat * (2 ^ 256 * 2 ^ 256) +
          (limbsVal [s0, s1, s2, s3] + 2 ^ 256 * limbsVal [s4, s5, s6, s7])
        = limbsVal [s0, s1, s2, s3] +
            2 ^ 256 * (cw7.toNat * 2 ^ 256 + limbsVal [s4, s5, s6, s7]) := by
          rw [Nat.mul_add, Nat.mul_left_comm cw7.toNat (2 ^ 256) (2 ^ 256),
            Nat.mul_comm cw7.toNat (2 ^ 256)]; ac_rfl
      _ = cw3.toNat * 2 ^ 256 + limbsVal [s0, s1, s2, s3] +
            2 ^ 256 * limbsVal [p4, p5, p6, p7] := by
          rw [hhiAdd, Nat.mul_add, Nat.mul_comm (2 ^ 256) cw3.toNat]; ac_rfl
      _ = (limbsVal [p0, p1, p2, p3] + 2 ^ 256 * limbsVal [p4, p5, p6, p7]) +
            limbsVal [c0, c1, c2, c3] := by
          rw [hcw3]; ac_rfl
      _ = limbsVal [a0, a1, a2, a3] * limbsVal [b0, b1, b2, b3] + limbsVal [c0, c1, c2, c3] := by
          rw [← hp8, hp]
  have ha := limbsVal4_lt_pow256 a0 a1 a2 a3
  have hb := limbsVal4_lt_pow256 b0 b1 b2 b3
  have hc := limbsVal4_lt_pow256 c0 c1 c2 c3
  have hmulLt : limbsVal [a0, a1, a2, a3] * limbsVal [b0, b1, b2, b3] +
      limbsVal [c0, c1, c2, c3] < 2 ^ 512 := by
    have h1 := Nat.mul_le_mul_right (limbsVal [b0, b1, b2, b3]) (Nat.le_pred_of_lt ha)
    have h2 : (2 ^ 256 - 1) * limbsVal [b0, b1, b2, b3] + limbsVal [c0, c1, c2, c3] <
        (2 ^ 256 - 1) * 2 ^ 256 + 2 ^ 256 :=
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hb)) hc
    have h3 : (2 ^ 256 - 1) * 2 ^ 256 + 2 ^ 256 = 2 ^ 256 * 2 ^ 256 := by
      calc (2 ^ 256 - 1) * 2 ^ 256 + 2 ^ 256
          = (2 ^ 256 - 1) * 2 ^ 256 + 1 * 2 ^ 256 := by rw [Nat.one_mul]
        _ = ((2 ^ 256 - 1) + 1) * 2 ^ 256 := by rw [Nat.add_mul]
        _ = 2 ^ 256 * 2 ^ 256 := by rw [Nat.sub_add_cancel (Nat.two_pow_pos 256)]
    rw [← pow2_256_256]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 _) (h3 ▸ h2)
  cases h7 : cw7
  · simp only [h7, Bool.toNat_false, Nat.zero_mul, Nat.zero_add] at haddEq; exact haddEq
  · simp only [h7, Bool.toNat_true] at haddEq
    rw [← pow2_256_256] at haddEq hmulLt
    have hge : 2 ^ 256 * 2 ^ 256 ≤
        1 * (2 ^ 256 * 2 ^ 256) + limbsVal [s0, s1, s2, s3, s4, s5, s6, s7] := by
      rw [Nat.one_mul]; exact Nat.le_add_right _ _
    exact absurd (haddEq ▸ hge) (Nat.not_le.mpr hmulLt)

set_option maxRecDepth 1024 in
/-- Correctness of `ed25519_scalar_muladd(out32, a32, b32, c32)`. -/
theorem ed25519ScalarMuladd_correct (Γ : Env) :
    ∀ args m Q X,
      ed25519ScalarMuladdSpec args m Q X → Func.spec Γ ed25519ScalarMuladdProg args m Q X := by
  rintro ⟨out32, pa, pb, pc, ⟨⟩⟩ m Q X
    ⟨as, bs, cs, out0, R, has, hbs, hcs, hout, hm, ⟨_, Ra, hma⟩, ⟨_, Rb, hmb⟩, ⟨_, Rc, hmc⟩, hQ⟩
  unfold Func.spec ed25519ScalarMuladdProg; dsimp only [Func.wp]
  obtain ⟨a0, a1, a2, a3, rfl⟩ := X25519.list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := X25519.list4_bv_eq hbs
  obtain ⟨c0, c1, c2, c3, rfl⟩ := X25519.list4_bv_eq hcs
  refine load4K_spec a0 a1 a2 a3 hma ?_
  refine load4K_spec b0 b1 b2 b3 hmb ?_
  refine load4K_spec c0 c1 c2 c3 hmc ?_
  apply X25519.mul4x4RegK_spec; intro p0 p1 p2 p3 p4 p5 p6 p7 hp
  refine add4K_spec p0 p1 p2 p3 c0 c1 c2 c3 _ fun s0 s1 s2 s3 cw3 hcw3 => ?_
  refine wp_addc _ _ _ _ fun s4 cw4 hcw4 => ?_
  refine wp_addc _ _ _ _ fun s5 cw5 hcw5 => ?_
  refine wp_addc _ _ _ _ fun s6 cw6 hcw6 => ?_
  refine wp_addc _ _ _ _ fun s7 cw7 hcw7 => ?_
  dsimp only [Arg.val] at hcw3 hcw4 hcw5 hcw6 hcw7 ⊢
  refine edScalarReduce8K_wp s0 s1 s2 s3 s4 s5 s6 s7 _ fun r0 r1 r2 r3 hr => ?_
  refine store4K_spec hout hm fun mf hmf => ?_
  have hsum := muladd_sum_eq hp hcw3 hcw4 hcw5 hcw6 hcw7
  rw [wp_ret]
  exact hQ [r0, r1, r2, r3] mf rfl (by
    rw [bytes64_4_eq_natToLEBytes _ rfl, hr, hsum, edScalarMulAddBytes,
      leBytesToNat_bytes64, leBytesToNat_bytes64, leBytesToNat_bytes64]) hmf

/-! ## 5c. 6-Argument Byte-Buffer Wrapper Proofs & `ModuleOk ed25519Env ed25519Mod` -/

private theorem bv64_ofNat_eq_iff {n k : Nat} (hn : n ≤ Native.maxNativeArenaBytes)
    (hk : k < 2 ^ 64) : BitVec.ofNat 64 n = BitVec.ofNat 64 k ↔ n = k := by
  have hn64 : n < 2 ^ 64 := by
    have ha : Native.maxNativeArenaBytes < 2 ^ 64 := by decide
    exact Nat.lt_of_le_of_lt hn ha
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hk] using ht
  · intro h; subst h; rfl

private theorem pt_of_extPointBytes {bs : List UInt8} (P : ExtPoint) (hb : pointBounds P)
    (heq : bs = extPointBytes P) :
    (⟨leBytesToNat (bs.take 32), leBytesToNat ((bs.drop 32).take 32),
      leBytesToNat ((bs.drop 64).take 32), leBytesToNat ((bs.drop 96).take 32)⟩ :
      ExtPoint) = P := by
  obtain ⟨hX, hY, hZ, hT⟩ := list_take_drop_pt hb heq
  rw [hX, hY, hZ, hT]

private theorem wrap2BufCheckK_correct {Γ : Env} (req0 reqOut : Nat) (callee : Sym)
    (hreq0 : req0 < 2 ^ 64) (hreqOut : reqOut < 2 ^ 64)
    {extraOk : List UInt8 → List UInt8 → Prop} {outFn : List UInt8 → List UInt8 → List UInt8}
    (hcall : ∀ (p0 p1 pout : BitVec 64) (in0Bs in1Bs out0Bs : List UInt8)
      (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost),
      in0Bs.length = req0 → out0Bs.length = reqOut → extraOk in0Bs in1Bs →
      (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m →
      (∀ m', (Eq ((outFn in0Bs in1Bs).At pout) ⋆ Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R) m' →
        (outFn in0Bs in1Bs).length = out0Bs.length → Q () m') →
      Γ callee [i64, i64] [] (pout, p0, ()) m Q X) :
    ∀ args m Q X,
      bytes6EnvSpec req0 reqOut none extraOk outFn args m Q X →
      Func.spec Γ (wrap2BufCheckK req0 reqOut callee) args m Q X := by
  rintro ⟨p0, l0, p1, l1, pout, lout, ⟨⟩⟩ m Q X
    ⟨in0Bs, in1Bs, out0Bs, R, hn0, hn1, hnout, hextra, hm, hl0, hl1, hlout, hQ⟩
  subst hl0; subst hl1; subst hlout
  unfold Func.spec wrap2BufCheckK; dsimp only [Func.wp]; t_wp_unfold
  have hc0 : BitVec.ofNat 64 in0Bs.length = BitVec.ofNat 64 req0 ↔ in0Bs.length = req0 :=
    bv64_ofNat_eq_iff hn0 hreq0
  have hcOut : BitVec.ofNat 64 out0Bs.length = BitVec.ofNat 64 reqOut ↔
      out0Bs.length = reqOut :=
    bv64_ofNat_eq_iff hnout hreqOut
  refine ⟨fun h0t => ⟨fun hOt => ?_, fun hOf => ?_⟩, fun h0f => ?_⟩
  · have hlen0 : in0Bs.length = req0 := hc0.mp h0t
    have hlenOut : out0Bs.length = reqOut := hcOut.mp hOt
    refine wp_call_of_spec _ _ (hcall p0 p1 pout in0Bs in1Bs out0Bs R m _ X hlen0 hlenOut
      hextra hm fun m' hm' hlenEq => ?_)
    rw [wp_ret]
    exact hQ 1#64 (outFn in0Bs in1Bs) m' hlenEq (Or.inr rfl)
      (by simp [hlen0, hlenOut]) (fun _ => rfl) (by simp) hm'
  · have hlenOut : out0Bs.length ≠ reqOut := fun h => hOf (hcOut.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h1 => absurd h1 (by decide), fun ⟨_, h2, _⟩ => False.elim (hlenOut h2)⟩
      (fun h1 => absurd h1 (by decide)) (fun _ => rfl) (sep_ac (by ac_rfl) hm)
  · have hlen0 : in0Bs.length ≠ req0 := fun h => h0f (hc0.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h1 => absurd h1 (by decide), fun ⟨h1, _, _⟩ => False.elim (hlen0 h1)⟩
      (fun h1 => absurd h1 (by decide)) (fun _ => rfl) (sep_ac (by ac_rfl) hm)

private theorem wrap3BufCheckK_correct {Γ : Env} (req0 req1 reqOut : Nat) (callee : Sym)
    (hreq0 : req0 < 2 ^ 64) (hreq1 : req1 < 2 ^ 64) (hreqOut : reqOut < 2 ^ 64)
    {extraOk : List UInt8 → List UInt8 → Prop} {outFn : List UInt8 → List UInt8 → List UInt8}
    (hcall : ∀ (p0 p1 pout : BitVec 64) (in0Bs in1Bs out0Bs : List UInt8)
      (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost),
      in0Bs.length = req0 → in1Bs.length = req1 → out0Bs.length = reqOut → extraOk in0Bs in1Bs →
      (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m →
      (∀ m', (Eq ((outFn in0Bs in1Bs).At pout) ⋆ Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R) m' →
        (outFn in0Bs in1Bs).length = out0Bs.length → Q () m') →
      Γ callee [i64, i64, i64] [] (pout, p0, p1, ()) m Q X) :
    ∀ args m Q X,
      bytes6EnvSpec req0 reqOut (some req1) extraOk outFn args m Q X →
      Func.spec Γ (wrap3BufCheckK req0 req1 reqOut callee) args m Q X := by
  rintro ⟨p0, l0, p1, l1, pout, lout, ⟨⟩⟩ m Q X
    ⟨in0Bs, in1Bs, out0Bs, R, hn0, hn1, hnout, hextra, hm, hl0, hl1, hlout, hQ⟩
  subst hl0; subst hl1; subst hlout
  unfold Func.spec wrap3BufCheckK; dsimp only [Func.wp]; t_wp_unfold
  have hc0 : BitVec.ofNat 64 in0Bs.length = BitVec.ofNat 64 req0 ↔ in0Bs.length = req0 :=
    bv64_ofNat_eq_iff hn0 hreq0
  have hc1 : BitVec.ofNat 64 in1Bs.length = BitVec.ofNat 64 req1 ↔ in1Bs.length = req1 :=
    bv64_ofNat_eq_iff hn1 hreq1
  have hcOut : BitVec.ofNat 64 out0Bs.length = BitVec.ofNat 64 reqOut ↔
      out0Bs.length = reqOut :=
    bv64_ofNat_eq_iff hnout hreqOut
  refine ⟨fun h0t => ⟨fun h1t => ⟨fun hOt => ?_, fun hOf => ?_⟩, fun h1f => ?_⟩, fun h0f => ?_⟩
  · have hlen0 := hc0.mp h0t; have hlen1 := hc1.mp h1t; have hlenOut := hcOut.mp hOt
    refine wp_call_of_spec _ _
      (hcall p0 p1 pout in0Bs in1Bs out0Bs R m _ X hlen0 hlen1 hlenOut hextra hm
        fun m' hm' hlenEq => ?_)
    rw [wp_ret]
    exact hQ 1#64 (outFn in0Bs in1Bs) m' hlenEq (Or.inr rfl)
      (by simp [hlen0, hlen1, hlenOut]) (fun _ => rfl) (by simp) hm'
  · have hne : out0Bs.length ≠ reqOut := fun h => hOf (hcOut.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h1 => absurd h1 (by decide), fun h => absurd h.2.1 hne⟩
      (fun h1 => absurd h1 (by decide)) (fun _ => rfl) (sep_ac (by ac_rfl) hm)
  · have hne : in1Bs.length ≠ req1 := fun h => h1f (hc1.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h1 => absurd h1 (by decide), fun h => absurd h.2.2 hne⟩
      (fun h1 => absurd h1 (by decide)) (fun _ => rfl) (sep_ac (by ac_rfl) hm)
  · have hne : in0Bs.length ≠ req0 := fun h => h0f (hc0.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h1 => absurd h1 (by decide), fun h => absurd h.1 hne⟩
      (fun h1 => absurd h1 (by decide)) (fun _ => rfl) (sep_ac (by ac_rfl) hm)

theorem bytes32_4words_of_At {p : BitVec 64} {bs : List UInt8} (h : bs.length = 32) :
    ∃ ws : List (BitVec 64), ws.length = 4 ∧ limbsVal ws = leBytesToNat bs ∧
      bytes64 ws = bs ∧ Eq (bs.At p) = array64 p ws := by
  obtain ⟨ws, hwLen, hwB⟩ := bytes_to_words64 4 bs h
  have hfit : 8 * ws.length ≤ 2 ^ 64 := by rw [hwLen]; decide
  refine ⟨ws, hwLen, ?_, hwB, ?_⟩
  · rw [← hwB, leBytesToNat_bytes64]
  · rw [array64_eq_bytes_pred p ws hfit, hwB]

/-- Correctness of `ed25519_scalarmult_base_bytes`. -/
theorem ed25519ScalarmultBaseBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519ScalarmultBaseSpec args m Q X →
      Γ "ed25519_scalarmult_base" [i64, i64] [] args m Q X) :
    ∀ args m Q X, ed25519ScalarmultBaseBytesSpec args m Q X →
      Func.spec Γ ed25519ScalarmultBaseBytesProg args m Q X := by
  refine wrap2BufCheckK_correct 32 32 "ed25519_scalarmult_base" (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut _ hm hQ
  obtain ⟨ks, hksLen, _, hksB, hksAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [houtAt] at hm
  refine hCallee _ m Q X ⟨ks, out0, Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R, hksLen, houtLen,
    sep_ac (by ac_rfl) hm,
    ⟨hksLen, ⟨array64 pout out0 ⋆ Eq (in1Bs.At p1) ⋆ R,
      by rw [← hksAt]; exact sep_ac (by ac_rfl) hm⟩⟩, fun rs m' hrs hres hm' => ?_⟩
  have hfit : 8 * rs.length ≤ 2 ^ 64 := by rw [hrs]; decide
  rw [array64_eq_bytes_pred pout rs hfit, hres, hksB] at hm'
  exact hQ m' (sep_ac (by ac_rfl) hm')
    (by simp [edScalarmultBaseSpec, edPointEncode, natToLEBytes_length, hOut])

/-- Correctness of `ed25519_derive_pubkey_bytes`. -/
theorem ed25519DerivePubkeyBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519DerivePubkeySpec args m Q X →
      Γ "ed25519_derive_pubkey" [i64, i64] [] args m Q X) :
    ∀ args m Q X, ed25519DerivePubkeyBytesSpec args m Q X →
      Func.spec Γ ed25519DerivePubkeyBytesProg args m Q X := by
  refine wrap2BufCheckK_correct 32 32 "ed25519_derive_pubkey" (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut _ hm hQ
  obtain ⟨hs, hhsLen, _, hhsB, hhsAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [houtAt] at hm
  refine hCallee _ m Q X ⟨hs, out0, Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R, hhsLen, houtLen,
    sep_ac (by ac_rfl) hm,
    ⟨hhsLen, ⟨array64 pout out0 ⋆ Eq (in1Bs.At p1) ⋆ R,
      by rw [← hhsAt]; exact sep_ac (by ac_rfl) hm⟩⟩, fun rs m' hrs hres hm' => ?_⟩
  have hfit : 8 * rs.length ≤ 2 ^ 64 := by rw [hrs]; decide
  rw [array64_eq_bytes_pred pout rs hfit, hres, hhsB] at hm'
  exact hQ m' (sep_ac (by ac_rfl) hm')
    (by simp [edDerivePubkeySpec, edPointEncode, natToLEBytes_length, hOut])

/-- Correctness of `ed25519_scalar_reduce_bytes`. -/
theorem ed25519ScalarReduceBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519ScalarReduceSpec args m Q X →
      Γ "ed25519_scalar_reduce" [i64, i64] [] args m Q X) :
    ∀ args m Q X, ed25519ScalarReduceBytesSpec args m Q X →
      Func.spec Γ ed25519ScalarReduceBytesProg args m Q X := by
  refine wrap2BufCheckK_correct 64 32 "ed25519_scalar_reduce" (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut _ hm hQ
  obtain ⟨ins, hinsLen, hinsB⟩ := bytes_to_words64 8 in0Bs h0
  have hfitIn : 8 * ins.length ≤ 2 ^ 64 := by rw [hinsLen]; decide
  have hinsAt : Eq (in0Bs.At p0) = array64 p0 ins := by
    rw [array64_eq_bytes_pred p0 ins hfitIn, hinsB]
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [houtAt] at hm
  refine hCallee _ m Q X ⟨ins, out0, Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R, hinsLen, houtLen,
    sep_ac (by ac_rfl) hm,
    ⟨array64 pout out0 ⋆ Eq (in1Bs.At p1) ⋆ R,
      by rw [← hinsAt]; exact sep_ac (by ac_rfl) hm⟩, fun rs m' hrs hres hm' => ?_⟩
  have hfit : 8 * rs.length ≤ 2 ^ 64 := by rw [hrs]; decide
  rw [array64_eq_bytes_pred pout rs hfit, hres, hinsB] at hm'
  exact hQ m' (sep_ac (by ac_rfl) hm') (by simp [edScalarReduceBytes, natToLEBytes_length, hOut])

/-- Correctness of `ed25519_point_double_bytes`. -/
theorem ed25519PointDoubleBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519PointDoubleSpec args m Q X →
      Γ "ed25519_point_double" [i64, i64] [] args m Q X) :
    ∀ args m Q X, ed25519PointDoubleBytesSpec args m Q X →
      Func.spec Γ ed25519PointDoubleBytesProg args m Q X := by
  refine wrap2BufCheckK_correct 128 128 "ed25519_point_double" (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut harg hm hQ
  obtain ⟨P, hbP, heqP⟩ := harg h0
  obtain ⟨out0, houtLen, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
  have hrP : readPointMem p0 P m :=
    ⟨Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R,
      sep_ac (by rw [← extPointBytes_to_pointMemAt hbP, heqP]; ac_rfl) hm⟩
  rw [houtAt] at hm
  refine hCallee _ m Q X ⟨P, out0, Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R, hbP, houtLen,
    sep_ac (by ac_rfl) hm, hrP, fun m' hm' => ?_⟩
  have hPeq := pt_of_extPointBytes P hbP heqP
  have hmOut0 : (Eq ((extPointBytes (edPointDouble P)).At pout) ⋆
      (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R)) m' :=
    sep_mono (fun _ h => pointMemAt_to_extPointBytes h) hm'
  have hmOut : (Eq ((extPointBytes (edPointDouble P)).At pout) ⋆
      Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R) m' :=
    sep_ac (by ac_rfl) hmOut0
  exact hQ m' (by simp only [h0, hPeq]; exact hmOut)
    (by simp [h0, extPointBytes_length, hOut])

/-- Correctness of `ed25519_encode_point_bytes`. -/
theorem ed25519EncodePointBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519EncodePointSpec args m Q X →
      Γ "ed25519_encode_point" [i64, i64] [] args m Q X) :
    ∀ args m Q X, ed25519EncodePointBytesSpec args m Q X →
      Func.spec Γ ed25519EncodePointBytesProg args m Q X := by
  refine wrap2BufCheckK_correct 128 32 "ed25519_encode_point" (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut harg hm hQ
  obtain ⟨P, hbP, heqP⟩ := harg h0
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  have hrP : readPointMem p0 P m :=
    ⟨Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R,
      sep_ac (by rw [← extPointBytes_to_pointMemAt hbP, heqP]; ac_rfl) hm⟩
  rw [houtAt] at hm
  refine hCallee _ m Q X ⟨P, out0, Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R, hbP, houtLen,
    sep_ac (by ac_rfl) hm, hrP, fun rs m' hrs hres hm' => ?_⟩
  have hfit : 8 * rs.length ≤ 2 ^ 64 := by rw [hrs]; decide
  rw [array64_eq_bytes_pred pout rs hfit, hres] at hm'
  have hPeq := pt_of_extPointBytes P hbP heqP
  exact hQ m' (by
    change (Eq ((match in0Bs.length with
      | 128 => edPointEncode ⟨leBytesToNat (in0Bs.take 32),
          leBytesToNat ((in0Bs.drop 32).take 32), leBytesToNat ((in0Bs.drop 64).take 32),
          leBytesToNat ((in0Bs.drop 96).take 32)⟩
      | _ => []).At pout) ⋆ Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R) m'
    simp only [h0, hPeq]; exact sep_ac (by ac_rfl) hm')
    (by simp [h0, edPointEncode, natToLEBytes_length, hOut])

/-- Correctness of `ed25519_point_add_bytes`. -/
theorem ed25519PointAddBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519PointAddSpec args m Q X →
      Γ "ed25519_point_add" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, ed25519PointAddBytesSpec args m Q X →
      Func.spec Γ ed25519PointAddBytesProg args m Q X := by
  refine wrap3BufCheckK_correct 128 128 128 "ed25519_point_add"
    (by decide) (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 h1 hOut ⟨harg0, harg1⟩ hm hQ
  obtain ⟨P1, hbP1, heqP1⟩ := harg0 h0
  obtain ⟨P2, hbP2, heqP2⟩ := harg1 h1
  obtain ⟨out0, houtLen, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
  have hrP1 : readPointMem p0 P1 m :=
    ⟨Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R,
      sep_ac (by rw [← extPointBytes_to_pointMemAt hbP1, heqP1]; ac_rfl) hm⟩
  have hrP2 : readPointMem p1 P2 m :=
    ⟨Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R,
      sep_ac (by rw [← extPointBytes_to_pointMemAt hbP2, heqP2]; ac_rfl) hm⟩
  rw [houtAt] at hm
  refine hCallee _ m Q X ⟨P1, P2, out0, Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R,
    hbP1, hbP2, houtLen, sep_ac (by ac_rfl) hm, hrP1, hrP2, fun m' hm' => ?_⟩
  have hP1 := pt_of_extPointBytes P1 hbP1 heqP1
  have hP2 := pt_of_extPointBytes P2 hbP2 heqP2
  have hmOut0 : (Eq ((extPointBytes (edPointAdd P1 P2)).At pout) ⋆
      (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R)) m' :=
    sep_mono (fun _ h => pointMemAt_to_extPointBytes h) hm'
  have hmOut : (Eq ((extPointBytes (edPointAdd P1 P2)).At pout) ⋆
      Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R) m' :=
    sep_ac (by ac_rfl) hmOut0
  exact hQ m' (by simp only [hP1, hP2]; exact hmOut) (by simp [extPointBytes_length, hOut])

/-- Correctness of `ed25519_scalarmult_bytes`. -/
theorem ed25519ScalarmultBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519ScalarmultSpec args m Q X →
      Γ "ed25519_scalarmult" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, ed25519ScalarmultBytesSpec args m Q X →
      Func.spec Γ ed25519ScalarmultBytesProg args m Q X := by
  refine wrap3BufCheckK_correct 32 128 128 "ed25519_scalarmult"
    (by decide) (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 h1 hOut harg hm hQ
  obtain ⟨P, hbP, heqP⟩ := harg h1
  obtain ⟨ks, hksLen, hksVal, _, hksAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, houtLen, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
  have hmPt : (array64 pout out0 ⋆ pointMemAt p1 P ⋆ (Eq (in0Bs.At p0) ⋆ R)) m := by
    rw [← houtAt, ← extPointBytes_to_pointMemAt hbP, ← heqP]
    exact sep_ac (by ac_rfl) hm
  have hrKs : readScalar4Mem p0 ks m :=
    ⟨hksLen, ⟨Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R,
      sep_ac (by rw [← hksAt]; ac_rfl) hm⟩⟩
  refine hCallee _ m Q X ⟨P, ks, out0, Eq (in0Bs.At p0) ⋆ R, hbP, hksLen, houtLen, hmPt, hrKs,
    fun m' hm' => ?_⟩
  have hP := pt_of_extPointBytes P hbP heqP
  have hm'0 := sep_ac (Q := pointMemAt pout (edScalarmult (limbsVal ks) P) ⋆
    (pointMemAt p1 P ⋆ (Eq (in0Bs.At p0) ⋆ R))) (by ac_rfl) hm'
  have hm1 : (Eq ((extPointBytes (edScalarmult (limbsVal ks) P)).At pout) ⋆
      (pointMemAt p1 P ⋆ (Eq (in0Bs.At p0) ⋆ R))) m' :=
    sep_mono (fun _ h => pointMemAt_to_extPointBytes h) hm'0
  rw [← extPointBytes_to_pointMemAt hbP, ← heqP] at hm1
  exact hQ m' (by dsimp only; rw [hP, ← hksVal]; exact sep_ac (by ac_rfl) hm1)
    (by simp only [extPointBytes_length, hOut])

/-- Correctness of `ed25519_point_decode_bytes`. -/
theorem ed25519PointDecodeBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519PointDecodeSpec args m Q X →
      Γ "ed25519_point_decode" [i64, i64] [i64] args m Q X) :
    ∀ args m Q X, ed25519PointDecodeBytesSpec args m Q X →
      Func.spec Γ ed25519PointDecodeBytesProg args m Q X := by
  rintro ⟨pin, l0, p1, l1, pout, lout, ⟨⟩⟩ m Q X
    ⟨in0Bs, in1Bs, out0Bs, R, hn0, hn1, hnout, hm, hl0, hl1, hlout, hQ⟩
  subst hl0; subst hl1; subst hlout
  unfold Func.spec ed25519PointDecodeBytesProg; dsimp only [Func.wp]; t_wp_unfold
  have hc0 : BitVec.ofNat 64 in0Bs.length = 32#64 ↔ in0Bs.length = 32 :=
    bv64_ofNat_eq_iff hn0 (by decide)
  have hcOut : BitVec.ofNat 64 out0Bs.length = 128#64 ↔ out0Bs.length = 128 :=
    bv64_ofNat_eq_iff hnout (by decide)
  refine ⟨fun h0t => ⟨fun hOt => ?_, fun hOf => ?_⟩, fun h0f => ?_⟩
  · have h0 := hc0.mp h0t; have hOut := hcOut.mp hOt
    obtain ⟨inWs, hinLen, _, hinB, hinAt⟩ := bytes32_4words_of_At (p := pin) h0
    obtain ⟨out0, houtLen, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
    rw [houtAt] at hm
    refine wp_call_of_spec _ _ ?_
    dsimp only [vals, Arg.val]
    refine hCallee _ m _ X ⟨in0Bs, inWs, out0,
      Eq (in0Bs.At pin) ⋆ Eq (in1Bs.At p1) ⋆ R, hinLen, hinB.symm, houtLen,
      sep_ac (by ac_rfl) hm, ⟨array64 pout out0 ⋆ Eq (in1Bs.At p1) ⋆ R,
        by rw [← hinAt]; exact sep_ac (by ac_rfl) hm⟩, fun rc m' hmatch => ?_⟩
    dsimp only; rw [wp_ret]
    cases hd : edPointDecode in0Bs with
    | none =>
      rw [hd] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
      have hmOut0 : (Eq ((extPointBytes edPointNeutral).At pout) ⋆
          (Eq (in0Bs.At pin) ⋆ Eq (in1Bs.At p1) ⋆ R)) m' :=
        sep_mono (fun _ h => pointMemAt_to_extPointBytes h) hm'
      have hmOut : (Eq ((extPointBytes edPointNeutral).At pout) ⋆
          Eq (in0Bs.At pin) ⋆ Eq (in1Bs.At p1) ⋆ R) m' :=
        sep_ac (by ac_rfl) hmOut0
      exact hQ 0#64 (extPointBytes edPointNeutral) m' (by simp [extPointBytes_length, hOut])
        (Or.inl rfl) (fun _ => by rw [hd]; exact ⟨rfl, rfl⟩)
        (fun hneg => absurd ⟨h0, hOut⟩ hneg) hmOut
    | some P =>
      rw [hd] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
      have hmOut0 : (Eq ((extPointBytes P).At pout) ⋆
          (Eq (in0Bs.At pin) ⋆ Eq (in1Bs.At p1) ⋆ R)) m' :=
        sep_mono (fun _ h => pointMemAt_to_extPointBytes h) hm'
      have hmOut : (Eq ((extPointBytes P).At pout) ⋆
          Eq (in0Bs.At pin) ⋆ Eq (in1Bs.At p1) ⋆ R) m' :=
        sep_ac (by ac_rfl) hmOut0
      exact hQ 1#64 (extPointBytes P) m' (by simp [extPointBytes_length, hOut])
        (Or.inr rfl) (fun _ => by rw [hd]; exact ⟨rfl, rfl⟩)
        (fun hneg => absurd ⟨h0, hOut⟩ hneg) hmOut
  · have hne : out0Bs.length ≠ 128 := fun h => hOf (hcOut.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl) (fun h => absurd h.2 hne) (fun _ => ⟨rfl, rfl⟩)
      (sep_ac (by ac_rfl) hm)
  · have hne : in0Bs.length ≠ 32 := fun h => h0f (hc0.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl) (fun h => absurd h.1 hne) (fun _ => ⟨rfl, rfl⟩)
      (sep_ac (by ac_rfl) hm)

/-- Correctness of `ed25519_scalar_muladd_bytes`. -/
theorem ed25519ScalarMuladdBytes_correct (Γ : Env)
    (hCallee : ∀ args m Q X, ed25519ScalarMuladdSpec args m Q X →
      Γ "ed25519_scalar_muladd" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, ed25519ScalarMuladdBytesSpec args m Q X →
      Func.spec Γ ed25519ScalarMuladdBytesProg args m Q X := by
  rintro ⟨p0, l0, p1, l1, pout, lout, ⟨⟩⟩ m Q X
    ⟨in0Bs, in1Bs, out0Bs, R, hn0, hn1, hnout, _, hm, hl0, hl1, hlout, hQ⟩
  subst hl0; subst hl1; subst hlout
  unfold Func.spec ed25519ScalarMuladdBytesProg; dsimp only [Func.wp]; t_wp_unfold
  have hc0 : BitVec.ofNat 64 in0Bs.length = 32#64 ↔ in0Bs.length = 32 :=
    bv64_ofNat_eq_iff hn0 (by decide)
  have hc1 : BitVec.ofNat 64 in1Bs.length = 64#64 ↔ in1Bs.length = 64 :=
    bv64_ofNat_eq_iff hn1 (by decide)
  have hcOut : BitVec.ofNat 64 out0Bs.length = 32#64 ↔ out0Bs.length = 32 :=
    bv64_ofNat_eq_iff hnout (by decide)
  refine ⟨fun h0t => ⟨fun h1t => ⟨fun hOt => ?_, fun hOf => ?_⟩, fun h1f => ?_⟩, fun h0f => ?_⟩
  · have h0 := hc0.mp h0t; have h1 := hc1.mp h1t; have hOut := hcOut.mp hOt
    let bBs := in1Bs.take 32
    let cBs := in1Bs.drop 32
    have hbLen : bBs.length = 32 := by simp [bBs, List.length_take, h1]
    have hcLen : cBs.length = 32 := by simp [cBs, List.length_drop, h1]
    have hsplitIn1 : Eq (in1Bs.At p1) = Eq (bBs.At p1) ⋆ Eq (cBs.At (p1 + 32#64)) := by
      have hcat : in1Bs = bBs ++ cBs := (List.take_append_drop 32 in1Bs).symm
      have hfit : bBs.length + cBs.length ≤ 2 ^ 64 := by rw [hbLen, hcLen]; decide
      have heq := eq_append_At p1 bBs cBs hfit
      rw [← hcat, hbLen] at heq
      exact heq
    obtain ⟨as, hasLen, _, hasB, hasAt⟩ := bytes32_4words_of_At (p := p0) h0
    obtain ⟨bs, hbsLen, _, hbsB, hbsAt⟩ := bytes32_4words_of_At (p := p1) hbLen
    obtain ⟨cs, hcsLen, _, hcsB, hcsAt⟩ := bytes32_4words_of_At (p := p1 + 32#64) hcLen
    obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
    have hm1 : (array64 p0 as ⋆ array64 p1 bs ⋆ array64 (p1 + 32#64) cs ⋆
        array64 pout out0 ⋆ R) m := by
      have hm0 := hm
      rw [hsplitIn1, hasAt, hbsAt, hcsAt, houtAt] at hm0
      exact sep_ac (by ac_rfl) hm0
    refine wp_call_of_spec _ _ ?_
    dsimp only [vals, Arg.val]
    refine hCallee _ m _ X ⟨as, bs, cs, out0,
      Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R, hasLen, hbsLen, hcsLen, houtLen,
      by rw [← houtAt]; exact sep_ac (by ac_rfl) hm,
      ⟨hasLen, ⟨array64 p1 bs ⋆ array64 (p1 + 32#64) cs ⋆ array64 pout out0 ⋆ R,
        sep_ac (by ac_rfl) hm1⟩⟩,
      ⟨hbsLen, ⟨array64 p0 as ⋆ array64 (p1 + 32#64) cs ⋆ array64 pout out0 ⋆ R,
        sep_ac (by ac_rfl) hm1⟩⟩,
      ⟨hcsLen, ⟨array64 p0 as ⋆ array64 p1 bs ⋆ array64 pout out0 ⋆ R,
        sep_ac (by ac_rfl) hm1⟩⟩,
      fun rs m' hrs hres hm' => ?_⟩
    dsimp only; rw [wp_ret]
    have hfit : 8 * rs.length ≤ 2 ^ 64 := by rw [hrs]; decide
    rw [array64_eq_bytes_pred pout rs hfit, hres, hasB, hbsB, hcsB] at hm'
    exact hQ 1#64 (edScalarMulAddBytes in0Bs bBs cBs) m'
      (by simp [edScalarMulAddBytes, natToLEBytes_length, hOut]) (Or.inr rfl)
      (by simp [h0, h1, hOut]) (fun _ => rfl) (by simp) (sep_ac (by ac_rfl) hm')
  · have hne : out0Bs.length ≠ 32 := fun h => hOf (hcOut.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h1 => absurd h1 (by decide), fun h => absurd h.2.1 hne⟩
      (fun h1 => absurd h1 (by decide)) (fun _ => rfl) (sep_ac (by ac_rfl) hm)
  · have hne : in1Bs.length ≠ 64 := fun h => h1f (hc1.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h1 => absurd h1 (by decide), fun h => absurd h.2.2 hne⟩
      (fun h1 => absurd h1 (by decide)) (fun _ => rfl) (sep_ac (by ac_rfl) hm)
  · have hne : in0Bs.length ≠ 32 := fun h => h0f (hc0.mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h1 => absurd h1 (by decide), fun h => absurd h.1 hne⟩
      (fun h1 => absurd h1 (by decide)) (fun _ => rfl) (sep_ac (by ac_rfl) hm)

private theorem ed25519Mod_checkAcyclic : ed25519Mod.checkAcyclic = true := by
  decide

theorem fePow252m3_wf : fePow252m3Prog.Wf := by t_wf_reify
theorem ed25519PointAdd_wf : ed25519PointAddProg.Wf := by t_wf_reify
theorem ed25519PointDouble_wf : ed25519PointDoubleProg.Wf := by t_wf_reify
theorem ed25519EncodePoint_wf : ed25519EncodePointProg.Wf := by t_wf_reify
theorem ed25519PointDecode_wf : ed25519PointDecodeProg.Wf := by t_wf_reify
theorem ed25519Scalarmult_wf : ed25519ScalarmultProg.Wf := by t_wf_reify
theorem ed25519ScalarmultBaseRaw_wf : ed25519ScalarmultBaseRawProg.Wf := by t_wf_reify
theorem ed25519ScalarmultBase_wf : ed25519ScalarmultBaseProg.Wf := by t_wf_reify
theorem ed25519DerivePubkey_wf : ed25519DerivePubkeyProg.Wf := by t_wf_reify
theorem ed25519ScalarReduce_wf : ed25519ScalarReduceProg.Wf := by t_wf_reify
theorem ed25519ScalarMuladd_wf : ed25519ScalarMuladdProg.Wf := by t_wf_reify
theorem ed25519ScalarmultBaseBytes_wf : ed25519ScalarmultBaseBytesProg.Wf := by t_wf_reify
theorem ed25519DerivePubkeyBytes_wf : ed25519DerivePubkeyBytesProg.Wf := by t_wf_reify
theorem ed25519PointDoubleBytes_wf : ed25519PointDoubleBytesProg.Wf := by t_wf_reify
theorem ed25519EncodePointBytes_wf : ed25519EncodePointBytesProg.Wf := by t_wf_reify
theorem ed25519ScalarReduceBytes_wf : ed25519ScalarReduceBytesProg.Wf := by t_wf_reify
theorem ed25519PointAddBytes_wf : ed25519PointAddBytesProg.Wf := by t_wf_reify
theorem ed25519ScalarmultBytes_wf : ed25519ScalarmultBytesProg.Wf := by t_wf_reify
theorem ed25519PointDecodeBytes_wf : ed25519PointDecodeBytesProg.Wf := by t_wf_reify
theorem ed25519ScalarMuladdBytes_wf : ed25519ScalarMuladdBytesProg.Wf := by t_wf_reify

/-- Complete sound module certificate for all 27 functions of `ed25519Mod`. -/
theorem ed25519Mod_ok : ModuleOk ed25519Env ed25519Mod := by
  refine Module.moduleOk_of_checkAcyclic ed25519Mod_checkAcyclic ?_ ?_
  · intro fn hmem
    simp only [ed25519Mod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact X25519.feReduce5_wf
    · exact X25519.feSqr_wf
    · exact X25519.feSqrN_wf
    · exact X25519.feMulPt_wf
    · exact X25519.feAddPt_wf
    · exact X25519.feSubPt_wf
    · exact X25519.feInv_wf
    · exact fePow252m3_wf
    · exact ed25519PointAdd_wf
    · exact ed25519PointDouble_wf
    · exact ed25519EncodePoint_wf
    · exact ed25519PointDecode_wf
    · exact ed25519Scalarmult_wf
    · exact ed25519ScalarmultBaseRaw_wf
    · exact ed25519ScalarmultBase_wf
    · exact ed25519DerivePubkey_wf
    · exact ed25519ScalarReduce_wf
    · exact ed25519ScalarMuladd_wf
    · exact ed25519ScalarmultBaseBytes_wf
    · exact ed25519DerivePubkeyBytes_wf
    · exact ed25519PointDoubleBytes_wf
    · exact ed25519EncodePointBytes_wf
    · exact ed25519ScalarReduceBytes_wf
    · exact ed25519PointAddBytes_wf
    · exact ed25519ScalarmultBytes_wf
    · exact ed25519PointDecodeBytes_wf
    · exact ed25519ScalarMuladdBytes_wf
  · intro fn hmem xs m Q X hPre
    simp only [ed25519Mod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact X25519.feReduce5_correct ed25519Env xs m Q X hPre
    · exact X25519.feSqr_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact X25519.feSqrN_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact X25519.feMulPt_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact X25519.feAddPt_correct ed25519Env xs m Q X hPre
    · exact X25519.feSubPt_correct ed25519Env xs m Q X hPre
    · exact X25519.feInv_correct ed25519Env
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hPre
    · exact fePow252m3_correct ed25519Env
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519PointAdd_correct ed25519Env
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519PointDouble_correct ed25519Env
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        xs m Q X hPre
    · exact ed25519EncodePoint_correct ed25519Env
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519PointDecode_correct ed25519Env
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519Scalarmult_correct ed25519Env
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519ScalarmultBaseRaw_correct ed25519Env
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519ScalarmultBase_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519DerivePubkey_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519ScalarReduce_correct ed25519Env xs m Q X hPre
    · exact ed25519ScalarMuladd_correct ed25519Env xs m Q X hPre
    · exact ed25519ScalarmultBaseBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519DerivePubkeyBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519PointDoubleBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519EncodePointBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519ScalarReduceBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519PointAddBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519ScalarmultBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519PointDecodeBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre
    · exact ed25519ScalarMuladdBytes_correct ed25519Env (fun _ _ _ _ h => h) xs m Q X hPre

end

end LeanQbe.T.Examples.Crypto.Ed25519
