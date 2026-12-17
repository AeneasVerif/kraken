/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `bssl_ecdsa_sign_p256_fixed_nonce`

Proves `bssl_ecdsa_sign_p256_fixed_nonce_wp` against `bsslEcdsaSignP256FixedNonceSpec ro`,
refining `Ref.ecdsaP256SignFixedWithNonce` (constant-time, branchless FIPS 186-4 signing with
`0^64` masked failure output and unconditional 15-buffer stack zeroization).
-/

set_option autoImplicit false
set_option maxRecDepth 4096
-- preflight: allow-maxhb: multi-stackalloc ECDSA P-256 signing WP proof with stack wipe
set_option maxHeartbeats 800000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem ordMontMul_toMont (d r : Nat) :
    ordMontMul d (ordToMont r) = ordMul d r := by
  unfold ordMontMul ordToMont ordMul
  calc (d * ((r * n256R) % n256) * n256RInv) % n256
      = ((d * ((r * n256R) % n256)) % n256 * n256RInv) % n256 := by rw [Nat.mod_mul_mod]
    _ = ((d * (r * n256R)) % n256 * n256RInv) % n256 := by rw [Nat.mul_mod_mod]
    _ = (d * (r * n256R) * n256RInv) % n256 := by rw [Nat.mod_mul_mod]
    _ = (d * r * (n256R * n256RInv)) % n256 := by
          rw [← Nat.mul_assoc d r n256R, Nat.mul_assoc (d * r) n256R n256RInv]
    _ = (d * r * ((n256R * n256RInv) % n256)) % n256 := by rw [Nat.mul_mod_mod]
    _ = (d * r) % n256 := by rw [n256R_mul_RInv_mod, Nat.mul_one]

private theorem limbsVal_n256R2Limbs : limbsVal (limbs64ToBv n256R2Limbs) = n256R2 := by decide

private theorem n256R2_lt_n256 : n256R2 < n256 := by decide

private theorem bytes64_reverse_eq_ecdsaNatToBe32 {xs : List (BitVec 64)} (hL : xs.length = 4) :
    (bytes64 xs).reverse = ecdsaNatToBe32 (limbsVal xs) := by
  have hlen : (bytes64 xs).reverse.length = 32 := by simp [bytes64_length, hL]
  have hbe : ecdsaBeToNat (bytes64 xs).reverse = limbsVal xs := by
    rw [← ecdsa_littleEndian_reverse_eq_beToNat, List.reverse_reverse, ecdsa_littleEndian_bytes64]
  rw [← hbe, ecdsaNatToBe32_beToNat hlen]

private theorem bigEndian32_eq_ecdsaBeToNat (bs : List UInt8) :
    bigEndian32 bs = ecdsaBeToNat bs :=
  ecdsa_littleEndian_reverse_eq_beToNat bs

private theorem encodeBE32_eq_ecdsaNatToBe32 (n : Nat) :
    encodeBE32 n = ecdsaNatToBe32 n := by
  have h1 : ecdsaBeToNat (encodeBE32 n) = n % 2 ^ 256 := by
    rw [← bigEndian32_eq_ecdsaBeToNat]; exact bigEndian32_encodeBE32 n
  have h2 : ecdsaBeToNat (ecdsaNatToBe32 n) = n % 2 ^ 256 := ecdsaBeToNat_natToBe32 n
  have h3 := ecdsaNatToBe32_beToNat (encodeBE32_length n)
  rw [h1, ← h2, ecdsaNatToBe32_beToNat (ecdsaNatToBe32_length n)] at h3
  exact h3.symm

private theorem ecdsaJacOfAff_G : ecdsaJacOfAff Gx Gy = JacPt.ofAff (.pt Gx Gy) := by
  unfold ecdsaJacOfAff JacPt.ofAff
  simp only [Nat.mod_eq_of_lt gx_lt, Nat.mod_eq_of_lt gy_lt]

private theorem jacPt_Z_lt_of_scalarMul_G (k : Nat) :
    (jacScalarMul k (JacPt.ofAff (.pt Gx Gy))).Z < p256 := by
  unfold jacScalarMul
  have hgo : ∀ (n : Nat) (acc : JacPt), acc.Z < p256 →
      (jacScalarMulLoop k (JacPt.ofAff (.pt Gx Gy)) n acc).Z < p256 := by
    intro n; induction n with
    | zero => intro acc h; exact h
    | succ n ih =>
      intro acc h
      unfold jacScalarMulLoop jacScalarStep
      apply ih
      have hdb : (jacDouble acc).Z < p256 := by unfold jacDouble; exact fpSub_lt _ _
      split
      · exact hdb
      · unfold jacAdd jacAddCore; dsimp only
        split
        · exact Nat.mod_lt _ p256_pos
        · split
          · exact Nat.mod_lt _ p256_pos
          · split
            · exact (jacDouble_canonical _).2.2
            · exact fpMul_lt _ _
  exact hgo 256 JacPt.inf (by decide)

private theorem bv64_and5_bool (b1 b2 b3 b4 b5 : Bool) :
    ((if b1 then 1#64 else 0#64) &&& (if b2 then 1#64 else 0#64) &&&
      (if b3 then 1#64 else 0#64) &&& (if b4 then 1#64 else 0#64) &&&
      (if b5 then 1#64 else 0#64)) =
      if (b1 && b2 && b3 && b4 && b5) then 1#64 else 0#64 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem sign_fixed_post_match {outRsPtr : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i32]}
    {privBs digBs nonceBs : List UInt8} {r4s s4s : List (BitVec 64)} {mFin : Mem 64}
    (hprivL : privBs.length = 32) (hdigL : digBs.length = 32) (hnonceL : nonceBs.length = 32)
    (hr4sL : r4s.length = 4) (hs4sL : s4s.length = 4)
    (hr4sV : limbsVal r4s =
      ecdsaBeToNat (((match p256KeygenSec1Spec nonceBs with
        | some s => s | none => List.replicate 65 0).drop 1).take 32) % n256)
    (hs4sV : ecdsaBeToNat nonceBs < n256 →
      limbsVal s4s = ordMul (ordInvChain (ecdsaBeToNat nonceBs))
        (ordAdd (digestToScalarP256 digBs)
          (ordMul (ecdsaBeToNat privBs) (limbsVal r4s))))
    (hQ : match ecdsaP256SignFixedWithNonce privBs digBs nonceBs with
      | some rs64 => ∀ m', (Eq (rs64.At outRsPtr) ⋆ R) m' → Q (1#32, ()) m'
      | none => ∀ m', (Eq ((List.replicate 64 0).At outRsPtr) ⋆ R) m' → Q (0#32, ()) m')
    (hmFin :
      let ptOkB := (p256KeygenSec1Spec nonceBs).isSome
      let allOkB := ordScalarValid (ecdsaBeToNat privBs) && ordScalarValid (ecdsaBeToNat nonceBs) &&
        ptOkB && ordScalarValid (limbsVal r4s) && ordScalarValid (limbsVal s4s)
      let rsOut := if (if allOkB then 1#64 else 0#64) = 0#64 then List.replicate 64 0
        else (bytes64 r4s).reverse ++ (bytes64 s4s).reverse
      (Eq (rsOut.At outRsPtr) ⋆ R) mFin) :
    let ptOkB := (p256KeygenSec1Spec nonceBs).isSome
    let allOkB := ordScalarValid (ecdsaBeToNat privBs) && ordScalarValid (ecdsaBeToNat nonceBs) &&
      ptOkB && ordScalarValid (limbsVal r4s) && ordScalarValid (limbsVal s4s)
    Q (BitVec.setWidth 32 (if allOkB then 1#64 else 0#64), ()) mFin := by
  dsimp only at hmFin ⊢
  let dNat := ecdsaBeToNat privBs
  let kNat := ecdsaBeToNat nonceBs
  let rNat := limbsVal r4s
  let ptOkB := (p256KeygenSec1Spec nonceBs).isSome
  let allOkB := ordScalarValid dNat && ordScalarValid kNat && ptOkB &&
    ordScalarValid rNat && ordScalarValid (limbsVal s4s)
  let rsOut := if (if allOkB then 1#64 else 0#64) = 0#64 then List.replicate 64 0
    else (bytes64 r4s).reverse ++ (bytes64 s4s).reverse
  change (Eq (rsOut.At outRsPtr) ⋆ R) mFin at hmFin
  change Q (BitVec.setWidth 32 (if allOkB then 1#64 else 0#64), ()) mFin
  have hspecUnf : ecdsaP256SignFixedWithNonce privBs digBs nonceBs =
      if !ordScalarValid dNat || !ordScalarValid kNat then none
      else
        let rPt := jacScalarMul kNat (JacPt.ofAff (.pt Gx Gy))
        if rPt.Z % p256 == 0 then none
        else
          let r := (jacToAffPair rPt).1 % n256
          if !ordScalarValid r then none
          else
            let s := ordMul (ordInvChain kNat)
              (ordAdd (digestToScalarP256 digBs) (ordMul dNat r))
            if !ordScalarValid s then none
            else some (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s) := by
    unfold ecdsaP256SignFixedWithNonce
    simp only [hprivL, hdigL, hnonceL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, ecdsaJacOfAff_G]; rfl
  rw [hspecUnf] at hQ
  by_cases hdk : ordScalarValid dNat = true ∧ ordScalarValid kNat = true
  · rcases hdk with ⟨hdV, hkV⟩
    have hkLt : kNat < n256 := (of_decide_eq_true hkV).2
    have hdkF : (!ordScalarValid dNat || !ordScalarValid kNat) = false := by simp [hdV, hkV]
    rw [hdkF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    let rPt := jacScalarMul kNat (JacPt.ofAff (.pt Gx Gy))
    change (match (if rPt.Z % p256 == 0 then none else
      let r := (jacToAffPair rPt).1 % n256
      if !ordScalarValid r then none else
        let s := ordMul (ordInvChain kNat) (ordAdd (digestToScalarP256 digBs) (ordMul dNat r))
        if !ordScalarValid s then none else some (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s)) with
      | some rs64 => ∀ m', (Eq (rs64.At outRsPtr) ⋆ R) m' → Q (1#32, ()) m'
      | none => ∀ m', (Eq ((List.replicate 64 0).At outRsPtr) ⋆ R) m' → Q (0#32, ()) m') at hQ
    have hrPtZLt : rPt.Z < p256 := jacPt_Z_lt_of_scalarMul_G kNat
    have hkgEq : p256KeygenSec1Spec nonceBs =
        if rPt.Z != 0 then some (sec1EncodeUncompressed (jacToAffPair rPt).1 (jacToAffPair rPt).2)
        else none := by
      unfold p256KeygenSec1Spec p256ScalarMulChecked
      rw [hnonceL]
      simp only [beq_self_eq_true, ↓reduceIte, bigEndian32_eq_ecdsaBeToNat,
        show p256ScalarValid (ecdsaBeToNat nonceBs) = true from hkV, p256OnCurveB_G, Bool.and_self]
      change (match if (rPt.Z != 0) = true then some (jacToAffPair rPt) else none with
        | some (ox, oy) => some (sec1EncodeUncompressed ox oy)
        | none => none) = _
      cases h : (rPt.Z != 0) <;> rfl
    by_cases hrz0 : rPt.Z = 0
    · have hptF : ptOkB = false := by simp [ptOkB, hkgEq, hrz0]
      have hallF : allOkB = false := by simp [allOkB, hptF]
      have hzm : (rPt.Z % p256 == 0) = true := by simp [hrz0]
      rw [hzm] at hQ; simp only [↓reduceIte] at hQ
      have hrc : BitVec.setWidth 32 (if allOkB then 1#64 else 0#64) = 0#32 := by
        rw [hallF]; decide
      have hrsZ : rsOut = List.replicate 64 0 := by simp [rsOut, hallF]
      rw [hrc]; rw [hrsZ] at hmFin; exact hQ mFin hmFin
    · have hptT : ptOkB = true := by simp [ptOkB, hkgEq, hrz0]
      have hrNatEq : rNat = (jacToAffPair rPt).1 % n256 := by
        have hsec : (match p256KeygenSec1Spec nonceBs with
            | some s => s | none => List.replicate 65 0) =
            sec1EncodeUncompressed (jacToAffPair rPt).1 (jacToAffPair rPt).2 := by
          simp [hkgEq, hrz0]
        rw [show rNat = limbsVal r4s from rfl, hr4sV, hsec, sec1EncodeUncompressed]
        have htk : (((0x04 : UInt8) :: encodeBE32 (jacToAffPair rPt).1 ++
            encodeBE32 (jacToAffPair rPt).2).drop 1).take 32 =
            encodeBE32 (jacToAffPair rPt).1 := by
          change (encodeBE32 (jacToAffPair rPt).1 ++ encodeBE32 (jacToAffPair rPt).2).take 32 = _
          rw [List.take_append_of_le_length (by rw [encodeBE32_length]; exact Nat.le_refl 32),
            List.take_of_length_le (by rw [encodeBE32_length]; exact Nat.le_refl 32)]
        rw [htk, ← bigEndian32_eq_ecdsaBeToNat, bigEndian32_encodeBE32]
        have hlt : (jacToAffPair rPt).1 < 2 ^ 256 :=
          Nat.lt_trans (fpMul_lt _ _) (by decide : p256 < 2 ^ 256)
        rw [Nat.mod_eq_of_lt hlt]
      have hsValEq : limbsVal s4s = ordMul (ordInvChain kNat)
          (ordAdd (digestToScalarP256 digBs) (ordMul dNat rNat)) := hs4sV hkLt
      have hzm : (rPt.Z % p256 == 0) = false := by
        rw [Nat.mod_eq_of_lt hrPtZLt]; exact beq_eq_false_iff_ne.mpr hrz0
      rw [hzm] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      rw [← hrNatEq] at hQ
      by_cases hrV : ordScalarValid rNat = true
      · have hrnF : (!ordScalarValid rNat) = false := by simp [hrV]
        rw [hrnF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        rw [← hsValEq] at hQ
        by_cases hsV : ordScalarValid (limbsVal s4s) = true
        · have hsnF : (!ordScalarValid (limbsVal s4s)) = false := by simp [hsV]
          rw [hsnF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
          have hallT : allOkB = true := by simp [allOkB, hdV, hkV, hptT, hrV, hsV]
          have hrc : BitVec.setWidth 32 (if allOkB then 1#64 else 0#64) = 1#32 := by
            rw [hallT]; decide
          have hrsEq : rsOut = ecdsaNatToBe32 rNat ++ ecdsaNatToBe32 (limbsVal s4s) := by
            dsimp only [rsOut]
            rw [hallT]; simp only [↓reduceIte, show ¬ ((1#64 : BitVec 64) = 0#64) by decide]
            rw [bytes64_reverse_eq_ecdsaNatToBe32 hr4sL, bytes64_reverse_eq_ecdsaNatToBe32 hs4sL]
          rw [hrc]; rw [hrsEq] at hmFin; exact hQ mFin hmFin
        · simp only [Bool.not_eq_true] at hsV
          have hsnT : (!ordScalarValid (limbsVal s4s)) = true := by simp [hsV]
          rw [hsnT] at hQ; simp only [↓reduceIte] at hQ
          have hallF : allOkB = false := by simp [allOkB, hsV]
          have hrc : BitVec.setWidth 32 (if allOkB then 1#64 else 0#64) = 0#32 := by
            rw [hallF]; decide
          have hrsZ : rsOut = List.replicate 64 0 := by simp [rsOut, hallF]
          rw [hrc]; rw [hrsZ] at hmFin; exact hQ mFin hmFin
      · simp only [Bool.not_eq_true] at hrV
        have hrnT : (!ordScalarValid rNat) = true := by simp [hrV]
        rw [hrnT] at hQ; simp only [↓reduceIte] at hQ
        have hallF : allOkB = false := by simp [allOkB, hrV]
        have hrc : BitVec.setWidth 32 (if allOkB then 1#64 else 0#64) = 0#32 := by
          rw [hallF]; decide
        have hrsZ : rsOut = List.replicate 64 0 := by simp [rsOut, hallF]
        rw [hrc]; rw [hrsZ] at hmFin; exact hQ mFin hmFin
  · have hbad : (!ordScalarValid dNat || !ordScalarValid kNat) = true := by
      cases hd : ordScalarValid dNat <;> cases hk : ordScalarValid kNat <;> simp_all
    have hallF : allOkB = false := by
      cases hd : ordScalarValid dNat <;> cases hk : ordScalarValid kNat <;> simp_all [allOkB]
    rw [hbad] at hQ; simp only [↓reduceIte] at hQ
    have hrc : BitVec.setWidth 32 (if allOkB then 1#64 else 0#64) = 0#32 := by
      rw [hallF]; decide
    have hrsZ : rsOut = List.replicate 64 0 := by simp [rsOut, hallF]
    rw [hrc]; rw [hrsZ] at hmFin; exact hQ mFin hmFin

private theorem sign_fixed_to_u64_step {ro : RoState} {Γ : Env} {X' : XPost}
    {dst src : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop} {mx : Mem 64}
    (hToU64 : Γ.Has "ecdsa_u8_to_u64x4" (ecdsaU8ToU64x4Spec ro)) (hxsL : xs.length = 4)
    (hmx : (region dst 32 ⋆ array64 src xs ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_u8_to_u64x4" [i64, i64] [] (dst, src, ()) mx P E ∧
      (∀ r mx', P r mx' → ∃ xs' : List (BitVec 64), xs'.length = 4 ∧
        limbsVal xs' = limbsVal xs ∧
        (array64 dst xs' ⋆ array64 src xs ⋆ F) mx' ∧ mx'.inter ro.mem = ∅) ∧
      (∀ g cs ys mx', E g cs ys mx' → X' g cs ys mx') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((array64 src xs ⋆ F) ⋆
    region dst 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region dst 32 ⋆ Eq mF) mx)
  have hfr : EcdsaFrameReadable ro mx (Eq mF) src (bytes64 xs) := Or.inl fun mr hmr => by
    subst hmr; exact ⟨F, array64_to_bytes_sep (by rw [hxsL]; decide) hmFP⟩
  refine ⟨fun _ mx' => ∃ xs' : List (BitVec 64), xs'.length = 4 ∧
      limbsVal xs' = limbsVal xs ∧ (array64 dst xs' ⋆ array64 src xs ⋆ F) mx' ∧
      mx'.inter ro.mem = ∅, X',
    hToU64 _ _ _ _ ⟨bytes64 xs, Eq mF, by rw [bytes64_length, hxsL], by fperm hmFEq, hfr,
      fun xs' mx' hxs'L _ hxs'V hmx' => by
        have hd' := sep_inter_empty_replace (by rw [hbs0L, bytes64_length, hxs'L]) hdmx
          hmxAt (array64_to_bytes_sep (xs := xs') (by rw [hxs'L]; decide) hmx')
        have hmx'' := sep_subst_eq_l (by fperm hmx' : (Eq mF ⋆ array64 dst xs') mx') hmFP
        exact ⟨xs', hxs'L, hxs'V.trans (ecdsa_littleEndian_bytes64 xs), by fperm hmx'', hd'⟩⟩,
    fun ⟨⟩ mx' h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_to_u8_step {ro : RoState} {Γ : Env} {X' : XPost}
    {dst src : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop} {mx : Mem 64}
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro)) (hxsL : xs.length = 4)
    (hmx : (region dst 32 ⋆ array64 src xs ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_u64x4_to_u8" [i64, i64] [] (dst, src, ()) mx P E ∧
      (∀ r mx', P r mx' → (array64 dst xs ⋆ array64 src xs ⋆ F) mx' ∧ mx'.inter ro.mem = ∅) ∧
      (∀ g cs ys mx', E g cs ys mx' → X' g cs ys mx') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((array64 src xs ⋆ F) ⋆
    region dst 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region dst 32 ⋆ Eq mF) mx)
  have hfr : EcdsaFrameReadable ro mx (Eq mF) src (bytes64 xs) := Or.inl fun mr hmr => by
    subst hmr; exact ⟨F, array64_to_bytes_sep (by rw [hxsL]; decide) hmFP⟩
  refine ⟨fun _ mx' => (array64 dst xs ⋆ array64 src xs ⋆ F) mx' ∧ mx'.inter ro.mem = ∅, X',
    hToU8 _ _ _ _ ⟨xs, Eq mF, hxsL, by fperm hmFEq, hfr, fun mx' hmx' => by
      have hd' := sep_inter_empty_replace (by rw [hbs0L, bytes64_length, hxsL]) hdmx hmxAt hmx'
      have hmxA := bytes_to_array64_sep (by rw [hxsL]; decide) hmx'
      have hmx'' := sep_subst_eq_l (by fperm hmxA : (Eq mF ⋆ array64 dst xs) mx') hmFP
      exact ⟨by fperm hmx'', hd'⟩⟩,
    fun ⟨⟩ mx' h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_mz_step {Γ : Env} {X' : XPost} {p : BitVec 64} {n : Nat}
    {F : Mem 64 → Prop} {mx : Mem 64}
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (hn : n < 2 ^ 64)
    (hmx : (region p n ⋆ F) mx) :
    ∃ P E, Γ "bssl_memzero_u8" [i64, i64] [] (p, BitVec.ofNat 64 n, ()) mx P E ∧
      (∀ r mx', P r mx' → (region p n ⋆ F) mx') ∧
      (∀ g cs ys mx', E g cs ys mx' → X' g cs ys mx') :=
  ⟨fun _ mx' => (Eq ((List.replicate n 0).At p) ⋆ F) mx', X',
    hMz _ _ _ _ ⟨F, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact hmx, fun _ h => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h; exact h⟩,
    fun ⟨⟩ mx' hmx' => eq_At_to_region_sep (bs := List.replicate n 0) (n := n)
      (by rw [List.length_replicate]) hmx',
    fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_keygen_step {ro : RoState} {Γ : Env} {X' : XPost}
    {noncePtr pRsec1 : BitVec 64} {nonceBs : List UInt8} {F : Mem 64 → Prop} {m m19 : Mem 64}
    (hKg : Γ.Has "p256_keygen_sec1" p256KeygenSec1Spec_wp)
    (hnonceL : nonceBs.length = 32) (hnonceR : EcdsaRamReadable m noncePtr nonceBs)
    (hm19 : (region pRsec1 65 ⋆ F ⋆ Eq m) m19) (hd19 : m19.inter ro.mem = ∅) :
    let ptOkB := (p256KeygenSec1Spec nonceBs).isSome
    let rSecTarget : List UInt8 := match p256KeygenSec1Spec nonceBs with
      | some bs => bs | none => List.replicate 65 0
    rSecTarget.length = 65 ∧
    ∃ P E, Γ "p256_keygen_sec1" [i64, i64, i64, i64] [i64]
        (noncePtr, 32#64, pRsec1, 65#64, ()) m19 P E ∧
      (∀ r m21, P r m21 → r.1 = (if ptOkB then 1#64 else 0#64) ∧
        (Eq (rSecTarget.At pRsec1) ⋆ F ⋆ Eq m) m21 ∧ m21.inter ro.mem = ∅) ∧
      (∀ g cs ys m21, E g cs ys m21 → X' g cs ys m21) := by
  intro ptOkB rSecTarget
  have hrSecTL : rSecTarget.length = 65 := by
    dsimp only [rSecTarget]
    cases h : p256KeygenSec1Spec nonceBs with
    | none => simp
    | some bs =>
      unfold p256KeygenSec1Spec at h
      split at h
      · split at h
        · injection h with h1; rw [← h1]; exact sec1EncodeUncompressed_length _ _
        · simp at h
      · simp at h
  obtain ⟨Rnon, hRnon⟩ := hnonceR
  obtain ⟨mlN, mrN, huN, hdN, hmlN, _⟩ := sep_iff.mp hRnon
  obtain ⟨m19F, hm19FEq, hm19FP⟩ := sep_exists_split (by fperm hm19 : ((F ⋆ Eq m) ⋆
    region pRsec1 65) m19)
  obtain ⟨rSec0, hrSec0L, hm19At⟩ := sep_region_to_bytes (by fperm hm19FEq : (region pRsec1 65 ⋆
    Eq m19F) m19)
  obtain ⟨m19NoM, hm19NMEq, _⟩ := sep_exists_split (by fperm hm19FP : (F ⋆ Eq m) m19F)
  have hEqM : (Eq (nonceBs.At noncePtr) ⋆ Eq mrN) m := sep_iff.mpr ⟨mlN, mrN, huN, hdN, hmlN, rfl⟩
  have hm19Kg : (Eq (nonceBs.At noncePtr) ⋆ Eq (rSec0.At pRsec1) ⋆ (Eq m19NoM ⋆ Eq mrN)) m19 := by
    have h1 := sep_subst_eq_l (by fperm hm19NMEq : (Eq m ⋆ Eq m19NoM) m19F) hEqM
    have h2 := sep_subst_eq_l (by fperm hm19At : (Eq m19F ⋆ Eq (rSec0.At pRsec1)) m19) h1
    fperm h2
  have hRec19F : ∀ mx, (Eq (nonceBs.At noncePtr) ⋆ (Eq m19NoM ⋆ Eq mrN)) mx → Eq m19F mx := by
    intro mx hmx
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp (by fperm hm19NMEq : (Eq m ⋆ Eq m19NoM) m19F)
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp (by fperm hmx : ((Eq (nonceBs.At noncePtr) ⋆
      Eq mrN) ⋆ Eq m19NoM) mx)
    obtain ⟨c2, d2, huc2, _, hc2, hd2⟩ := sep_iff.mp ha2
    have haEq : a1 = a2 := by rw [← ha1, ← huc2, ← hc2, ← hd2, ← huN, ← hmlN]
    exact show m19F = mx by rw [← hu1, ← hu2, haEq, ← hb1, ← hb2]
  refine ⟨hrSecTL, fun r m21 => r.1 = (if ptOkB then 1#64 else 0#64) ∧
      (Eq (rSecTarget.At pRsec1) ⋆ F ⋆ Eq m) m21 ∧ m21.inter ro.mem = ∅, X',
    hKg _ _ _ _ ⟨nonceBs, rSec0, Eq m19NoM ⋆ Eq mrN, by rw [hnonceL]; decide,
      by rw [hrSec0L]; decide, hm19Kg, by rw [hnonceL], by rw [hrSec0L],
      fun rc outBs m21 houtL hrc01 hrc1 hrc0 _ hm21 => by
        have hm21F : (Eq (outBs.At pRsec1) ⋆ Eq m19F) m21 := by
          have h := sep_mono hRec19F (by fperm hm21 : ((Eq (nonceBs.At noncePtr) ⋆ (Eq m19NoM ⋆
            Eq mrN)) ⋆ Eq (outBs.At pRsec1)) m21)
          fperm h
        have hd21 := sep_inter_empty_replace (by omega) hd19 hm19At hm21F
        have hm21U := sep_subst_eq_l (by fperm hm21F : (Eq m19F ⋆ Eq (outBs.At pRsec1)) m21) hm19FP
        cases hkg : p256KeygenSec1Spec nonceBs with
        | none =>
          have hrcZ : rc = 0#64 := by
            rcases hrc01 with h0 | h1
            · exact h0
            · have := (hrc1.mp h1).2; rw [hkg] at this; simp at this
          have houtZ : outBs = List.replicate 65 0 := (hrc0 hrcZ hrSec0L).2
          dsimp only; rw [hrcZ]
          simp only [ptOkB, rSecTarget, hkg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, houtZ ▸ (by fperm hm21U), hd21⟩
        | some kgBs =>
          have hrcO : rc = 1#64 := by
            rcases hrc01 with h0 | h1
            · have := (hrc0 h0 hrSec0L).1; rw [hkg] at this; simp at this
            · exact h1
          have houtEq : outBs = kgBs := by
            have := (hrc1.mp hrcO).2; rw [hkg] at this; exact (Option.some.inj this).symm
          dsimp only; rw [hrcO]
          simp only [ptOkB, rSecTarget, hkg, Option.isSome_some, ↓reduceIte]
          exact ⟨trivial, houtEq ▸ (by fperm hm21U), hd21⟩⟩,
    fun _ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_rxbe_swap_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pRle pRsec1 : BitVec 64} {rSecTarget : List UInt8} {F : Mem 64 → Prop} {m21 : Mem 64}
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec) (hrSecTL : rSecTarget.length = 65)
    (hm21 : (region pRle 32 ⋆ Eq (rSecTarget.At pRsec1) ⋆ F) m21) (hd21 : m21.inter ro.mem = ∅) :
    let rXBe := (rSecTarget.drop 1).take 32
    rXBe.length = 32 ∧
    ∃ P E, Γ "p256_be32_swap" [i64, i64] [] (pRle, pRsec1 + 1#64, ()) m21 P E ∧
      (∀ r m22, P r m22 → (Eq (rXBe.reverse.At pRle) ⋆ Eq (rSecTarget.At pRsec1) ⋆ F) m22 ∧
        m22.inter ro.mem = ∅) ∧
      (∀ g cs ys m22, E g cs ys m22 → X' g cs ys m22) := by
  intro rXBe
  have hrXBeL : rXBe.length = 32 := by simp [rXBe, hrSecTL]
  have hrSecSp : Eq (rSecTarget.At pRsec1) =
      (Eq ([rSecTarget[0]'(by omega)].At pRsec1) ⋆ Eq (rXBe.At (pRsec1 + 1#64)) ⋆
        Eq ((rSecTarget.drop 33).At (pRsec1 + 33#64))) := by
    have hSplit65 : ∀ (l : List UInt8) (hl : l.length = 65),
        l = [l[0]'(by omega)] ++ ((l.drop 1).take 32 ++ l.drop 33) := by
      intro l hl; rcases l with _ | ⟨b0, rest⟩
      · simp at hl
      · simp [List.take_append_drop]
    have hd1 : rSecTarget = [rSecTarget[0]'(by omega)] ++ (rXBe ++ rSecTarget.drop 33) :=
      hSplit65 rSecTarget hrSecTL
    conv => lhs; rw [hd1]
    rw [Mem.At_append_sep _ _ pRsec1 (by simp [hrXBeL, hrSecTL]), List.length_singleton,
      Mem.At_append_sep _ _ (pRsec1 + 1#64) (by simp [hrXBeL, hrSecTL]), hrXBeL,
      BitVec.add_assoc, show (1#64 : BitVec 64) + 32#64 = 33#64 from rfl, sep_assoc]
  obtain ⟨m21F, hm21FEq, hm21FP⟩ := sep_exists_split (by fperm hm21 : ((Eq (rSecTarget.At pRsec1) ⋆
    F) ⋆ region pRle 32) m21)
  obtain ⟨oldRle, holdRleL, hm21At⟩ := sep_region_to_bytes (by fperm hm21FEq : (region pRle 32 ⋆
    Eq m21F) m21)
  have hm21FSp := hm21FP; rw [hrSecSp] at hm21FSp
  obtain ⟨m21NoX, hm21NXEq, _⟩ := sep_exists_split (by fperm hm21FSp : (_ ⋆
    Eq (rXBe.At (pRsec1 + 1#64))) m21F)
  have hm21Sw : (Eq (oldRle.At pRle) ⋆ Eq (rXBe.At (pRsec1 + 1#64)) ⋆ Eq m21NoX) m21 := by
    have h := sep_subst_eq_l (by fperm hm21At : (Eq m21F ⋆ Eq (oldRle.At pRle)) m21) hm21NXEq
    fperm h
  have hRec21F : ∀ mx, (Eq (rXBe.At (pRsec1 + 1#64)) ⋆ Eq m21NoX) mx → Eq m21F mx := by
    intro mx hmx
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp (by fperm hm21NXEq : (Eq (rXBe.At (pRsec1 +
      1#64)) ⋆ Eq m21NoX) m21F)
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hmx
    exact show m21F = mx by rw [← hu1, ← hu2, ← ha1, ← ha2, ← hb1, ← hb2]
  refine ⟨hrXBeL, fun _ m22 => (Eq (rXBe.reverse.At pRle) ⋆ Eq (rSecTarget.At pRsec1) ⋆ F) m22 ∧
      m22.inter ro.mem = ∅, X',
    hSwap _ _ _ _ (Or.inl ⟨oldRle, rXBe, Eq m21NoX, holdRleL, hrXBeL, hm21Sw, fun m22 hm22 => by
      have hm22F : (Eq (rXBe.reverse.At pRle) ⋆ Eq m21F) m22 := by
        have h := sep_mono hRec21F (by fperm hm22 : ((Eq (rXBe.At (pRsec1 + 1#64)) ⋆ Eq m21NoX) ⋆
          Eq (rXBe.reverse.At pRle)) m22)
        fperm h
      have hd22 := sep_inter_empty_replace (by rw [holdRleL, List.length_reverse,
        hrXBeL]) hd21 hm21At hm22F
      have hm22U := sep_subst_eq_l (by fperm hm22F : (Eq m21F ⋆
        Eq (rXBe.reverse.At pRle)) m22) hm21FP
      exact ⟨by fperm hm22U, hd22⟩⟩),
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_collect_regs {pDle pKle pEle pRsec1 pRle pSle pRsBe pD4 pK4 pE4 pR4 pS4
    pRm pDr pKinv pOne : BitVec 64} {dLs kLs eLs0 d4s k4s e4s r4s s4s rms drs ki2 one4 : List
      (BitVec 64)}
    {rSecTarget rsOut : List UInt8} {Out : Mem 64 → Prop} {m43 : Mem 64}
    (hdLsL : dLs.length = 4) (hkLsL : kLs.length = 4) (heLs0L : eLs0.length = 4)
    (hrSecTL : rSecTarget.length = 65) (hr4sL : r4s.length = 4) (hs4sL : s4s.length = 4)
    (hrsOutL : rsOut.length = 64) (hd4sL : d4s.length = 4) (hk4sL : k4s.length = 4)
    (he4sL : e4s.length = 4) (hrmL : rms.length = 4) (hdrL : drs.length = 4)
    (hki2L : ki2.length = 4) (honeL : one4.length = 4)
    (hm43 : (Out ⋆ Eq (rsOut.At pRsBe) ⋆ Eq ((bytes64 s4s).At pSle) ⋆ Eq ((bytes64 r4s).At pRle) ⋆
        array64 pS4 s4s ⋆ array64 pKinv ki2 ⋆ array64 pDr drs ⋆ array64 pRm rms ⋆
        array64 pE4 e4s ⋆ array64 pEle eLs0 ⋆ array64 pK4 k4s ⋆ array64 pD4 d4s ⋆
        array64 pR4 r4s ⋆ Eq (rSecTarget.At pRsec1) ⋆ array64 pKle kLs ⋆ array64 pDle dLs ⋆
        array64 pOne one4) m43) :
    (region pDle 32 ⋆ region pKle 32 ⋆ region pEle 32 ⋆ region pRsec1 65 ⋆
      region pRle 32 ⋆ region pSle 32 ⋆ region pRsBe 64 ⋆ region pD4 32 ⋆ region pK4 32 ⋆
      region pE4 32 ⋆ region pR4 32 ⋆ region pS4 32 ⋆ region pRm 32 ⋆ region pDr 32 ⋆
      region pKinv 32 ⋆ region pOne 32 ⋆ Out) m43 := by
  have h1 := array64_to_region_sep (xs :=
    dLs) (by rw [hdLsL]) (by decide) (by fperm hm43 : (array64 pDle dLs ⋆ _) m43)
  have h2 := array64_to_region_sep (xs :=
    kLs) (by rw [hkLsL]) (by decide) (by fperm h1 : (array64 pKle kLs ⋆ _) m43)
  have h3 := array64_to_region_sep (xs :=
    eLs0) (by rw [heLs0L]) (by decide) (by fperm h2 : (array64 pEle eLs0 ⋆ _) m43)
  have h4 := eq_At_to_region_sep (n := 65) hrSecTL (by fperm h3 : (Eq (rSecTarget.At pRsec1) ⋆
    _) m43)
  have h5 := eq_At_to_region_sep (n := 32) (by rw [bytes64_length,
    hr4sL]) (by fperm h4 : (Eq ((bytes64 r4s).At pRle) ⋆ _) m43)
  have h6 := eq_At_to_region_sep (n := 32) (by rw [bytes64_length,
    hs4sL]) (by fperm h5 : (Eq ((bytes64 s4s).At pSle) ⋆ _) m43)
  have h7 := eq_At_to_region_sep (n := 64) hrsOutL (by fperm h6 : (Eq (rsOut.At pRsBe) ⋆ _) m43)
  have h8 := array64_to_region_sep (xs :=
    d4s) (by rw [hd4sL]) (by decide) (by fperm h7 : (array64 pD4 d4s ⋆ _) m43)
  have h9 := array64_to_region_sep (xs :=
    k4s) (by rw [hk4sL]) (by decide) (by fperm h8 : (array64 pK4 k4s ⋆ _) m43)
  have h10 := array64_to_region_sep (xs :=
    e4s) (by rw [he4sL]) (by decide) (by fperm h9 : (array64 pE4 e4s ⋆ _) m43)
  have h11 := array64_to_region_sep (xs :=
    r4s) (by rw [hr4sL]) (by decide) (by fperm h10 : (array64 pR4 r4s ⋆ _) m43)
  have h12 := array64_to_region_sep (xs :=
    s4s) (by rw [hs4sL]) (by decide) (by fperm h11 : (array64 pS4 s4s ⋆ _) m43)
  have h13 := array64_to_region_sep (xs :=
    rms) (by rw [hrmL]) (by decide) (by fperm h12 : (array64 pRm rms ⋆ _) m43)
  have h14 := array64_to_region_sep (xs :=
    drs) (by rw [hdrL]) (by decide) (by fperm h13 : (array64 pDr drs ⋆ _) m43)
  have h15 := array64_to_region_sep (xs :=
    ki2) (by rw [hki2L]) (by decide) (by fperm h14 : (array64 pKinv ki2 ⋆ _) m43)
  have h16 := array64_to_region_sep (xs :=
    one4) (by rw [honeL]) (by decide) (by fperm h15 : (array64 pOne one4 ⋆ _) m43)
  fperm h16

private theorem sign_fixed_reduce_inplace {ro : RoState} {Γ : Env} {X' : XPost}
    {p : BitVec 64} {xs0 : List (BitVec 64)} {v : Nat} {F : Mem 64 → Prop} {mx : Mem 64}
    (hRed : Γ.Has "ecdsa_ord_reduce_once" (ecdsaOrdReduceOnceSpec ro)) (hRo : EcdsaRoOk ro)
    (hxs0L : xs0.length = 4) (hxs0V : limbsVal xs0 = v)
    (hmx : (array64 p xs0 ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_reduce_once" [i64, i64] [] (p, p, ()) mx P E ∧
      (∀ r m', P r m' → ∃ xs : List (BitVec 64), xs.length = 4 ∧
        limbsVal xs = v % n256 ∧ limbsVal xs < n256 ∧
        (array64 p xs ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : (F ⋆ array64 p xs0) mx)
  have hmxAt := array64_to_bytes_sep (xs := xs0) (by rw [hxs0L]; decide) (by fperm hmFEq)
  refine ⟨fun _ m' => ∃ xs : List (BitVec 64), xs.length = 4 ∧ limbsVal xs = v % n256 ∧
      limbsVal xs < n256 ∧ (array64 p xs ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hRed _ _ _ _ ⟨hRo, hdmx, xs0, Eq mF, hxs0L,
      array64_to_region_sep (xs := xs0) (by rw [hxs0L]) (by decide) (by fperm hmFEq),
      Or.inl ⟨Eq mF, hmxAt⟩, fun xs m' hxsL _ hxsV hxsLt hm' => by
        have hd' := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hxs0L, hxsL])
          hdmx hmxAt (array64_to_bytes_sep (xs := xs) (by rw [hxsL]; decide) hm')
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 p xs) m') hmFP
        rw [hxs0V] at hxsV; exact ⟨xs, hxsL, hxsV, hxsLt, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_mul_fresh {ro : RoState} {Γ : Env} {X' : XPost}
    {pDst pA pB : BitVec 64} {as bs : List (BitVec 64)} {F : Mem 64 → Prop} {mx : Mem 64}
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro)) (hRo : EcdsaRoOk ro)
    (haL : as.length = 4) (hbL : bs.length = 4) (hbLt : limbsVal bs < n256)
    (hbrA : BytesReadable ro mx pA (bytes64 as)) (hbrB : BytesReadable ro mx pB (bytes64 bs))
    (hmx : (region pDst 32 ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_mul_mont" [i64, i64, i64] [] (pDst, pA, pB, ()) mx P E ∧
      (∀ r m', P r m' → ∃ rs : List (BitVec 64), rs.length = 4 ∧
        limbsVal rs = ordMontMul (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256 ∧
        (array64 pDst rs ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : (F ⋆ region pDst 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pDst 32 ⋆ Eq mF) mx)
  refine ⟨fun _ m' => ∃ rs : List (BitVec 64), rs.length = 4 ∧
      limbsVal rs = ordMontMul (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256 ∧
      (array64 pDst rs ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hMul _ _ _ _ ⟨hRo, hdmx, as, bs, Eq mF, haL, hbL, by fperm hmFEq, hbrA, hbrB,
      fun rs m' hrsL _ hrsV hm' => by
        have hd' := sep_inter_empty_replace (by rw [hbs0L, bytes64_length, hrsL]) hdmx hmxAt
          (array64_to_bytes_sep (xs := rs) (by rw [hrsL]; decide) hm')
        obtain ⟨hv, hlt⟩ := hrsV hbLt
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 pDst rs) m') hmFP
        exact ⟨rs, hrsL, hv, hlt, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_add_fresh {ro : RoState} {Γ : Env} {X' : XPost}
    {pDst pA pB : BitVec 64} {as bs : List (BitVec 64)} {F : Mem 64 → Prop} {mx : Mem 64}
    (hAdd : Γ.Has "ecdsa_ord_add" (ecdsaOrdAddSpec ro)) (hRo : EcdsaRoOk ro)
    (haL : as.length = 4) (hbL : bs.length = 4) (haLt : limbsVal as < n256) (hbLt : limbsVal bs <
      n256)
    (hbrA : BytesReadable ro mx pA (bytes64 as)) (hbrB : BytesReadable ro mx pB (bytes64 bs))
    (hmx : (region pDst 32 ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_add" [i64, i64, i64] [] (pDst, pA, pB, ()) mx P E ∧
      (∀ r m', P r m' → ∃ rs : List (BitVec 64), rs.length = 4 ∧
        limbsVal rs = ordAdd (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256 ∧
        (array64 pDst rs ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : (F ⋆ region pDst 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pDst 32 ⋆ Eq mF) mx)
  refine ⟨fun _ m' => ∃ rs : List (BitVec 64), rs.length = 4 ∧
      limbsVal rs = ordAdd (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256 ∧
      (array64 pDst rs ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hAdd _ _ _ _ ⟨hRo, hdmx, as, bs, Eq mF, haL, hbL, by fperm hmFEq, hbrA, hbrB,
      fun rs m' hrsL _ hrsV hm' => by
        have hd' := sep_inter_empty_replace (by rw [hbs0L, bytes64_length, hrsL]) hdmx hmxAt
          (array64_to_bytes_sep (xs := rs) (by rw [hrsL]; decide) hm')
        obtain ⟨hv, hlt⟩ := hrsV haLt hbLt
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 pDst rs) m') hmFP
        exact ⟨rs, hrsL, hv, hlt, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_swap_u64_to_be {Γ : Env} {X' : XPost}
    {pDst pSrc : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop} {mx : Mem 64}
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec) (hxsL : xs.length = 4)
    (hmx : (region pDst 32 ⋆ array64 pSrc xs ⋆ F) mx) :
    ∃ P E, Γ "p256_be32_swap" [i64, i64] [] (pDst, pSrc, ()) mx P E ∧
      (∀ r m', P r m' → (Eq ((bytes64 xs).reverse.At pDst) ⋆ Eq ((bytes64 xs).At pSrc) ⋆ F) m') ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨oldB, holdL, h1⟩ := sep_region_to_bytes (by fperm hmx : (region pDst 32 ⋆ _) mx)
  have h2 := array64_to_bytes_sep (xs := xs) (by rw [hxsL]; decide)
    (by fperm h1 : (array64 pSrc xs ⋆ _) mx)
  obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm h2 :
    (F ⋆ (Eq (oldB.At pDst) ⋆ Eq ((bytes64 xs).At pSrc))) mx)
  refine ⟨fun _ m' => (Eq ((bytes64 xs).reverse.At pDst) ⋆ Eq ((bytes64 xs).At pSrc) ⋆ F) m', X',
    hSwap _ _ _ _ (Or.inl ⟨oldB, bytes64 xs, Eq mR, holdL, by rw [bytes64_length, hxsL],
      by fperm hmREq, fun m' hm' => by
        dsimp only
        have h := sep_subst_eq_l (by fperm hm' : (Eq mR ⋆ _) m') hmRP; fperm h⟩),
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_inv0_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pKinv pK4 : BitVec 64} {k4s : List (BitVec 64)} {kNat : Nat}
    {F : Mem 64 → Prop} {mx : Mem 64}
    (hInv : Γ.Has "ecdsa_ord_inv0_mont" (ecdsaOrdInv0MontSpec ro)) (hRo : EcdsaRoOk ro)
    (hkL : k4s.length = 4) (hkV : limbsVal k4s = kNat)
    (hmx : (region pKinv 32 ⋆ array64 pK4 k4s ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_inv0_mont" [i64, i64] [] (pKinv, pK4, ()) mx P E ∧
      (∀ r m', P r m' → ∃ ki1 : List (BitVec 64), ki1.length = 4 ∧
        (kNat < n256 → limbsVal ki1 = ordMontInvChain kNat ∧ limbsVal ki1 < n256) ∧
        (array64 pKinv ki1 ⋆ array64 pK4 k4s ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((array64 pK4 k4s ⋆ F) ⋆
    region pKinv 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pKinv 32 ⋆ Eq mF) mx)
  have hbr : BytesReadable ro mx pK4 (bytes64 k4s) :=
    Or.inl ⟨_, array64_to_bytes_sep (by rw [hkL]; decide) (by fperm hmx : (array64 pK4 k4s ⋆ _) mx)⟩
  refine ⟨fun _ m' => ∃ ki1 : List (BitVec 64), ki1.length = 4 ∧
      (kNat < n256 → limbsVal ki1 = ordMontInvChain kNat ∧ limbsVal ki1 < n256) ∧
      (array64 pKinv ki1 ⋆ array64 pK4 k4s ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hInv _ _ _ _ ⟨hRo, hdmx, k4s, Eq mF, hkL, by fperm hmFEq, hbr, fun ki1 m' hki1L hki1V hm' => by
      have hd' := sep_inter_empty_replace (by rw [hbs0L, bytes64_length, hki1L]) hdmx
        hmxAt (array64_to_bytes_sep (xs := ki1) (by rw [hki1L]; decide) hm')
      have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 pKinv ki1) m') hmFP
      rw [hkV] at hki1V; exact ⟨ki1, hki1L, hki1V, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_from_mont_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pKinv pOne : BitVec 64} {ki1 : List (BitVec 64)} {kNat : Nat}
    {F : Mem 64 → Prop} {mx : Mem 64}
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro)) (hRo : EcdsaRoOk ro)
    (hki1L : ki1.length = 4)
    (hki1V : kNat < n256 → limbsVal ki1 = ordMontInvChain kNat ∧ limbsVal ki1 < n256)
    (hmx : (array64 pKinv ki1 ⋆ array64 pOne [1#64, 0#64, 0#64, 0#64] ⋆ F) mx)
    (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_mul_mont" [i64, i64, i64] [] (pKinv, pKinv, pOne, ()) mx P E ∧
      (∀ r m', P r m' → ∃ ki2 : List (BitVec 64), ki2.length = 4 ∧
        (kNat < n256 → limbsVal ki2 = ordFromMont (ordMontInvChain kNat) ∧ limbsVal ki2 < n256) ∧
        (array64 pKinv ki2 ⋆ array64 pOne [1#64, 0#64, 0#64, 0#64] ⋆ F) m' ∧
        m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  let one4 : List (BitVec 64) := [1#64, 0#64, 0#64, 0#64]
  have honeV : limbsVal one4 = 1 := by decide
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((array64 pOne one4 ⋆ F) ⋆
    array64 pKinv ki1) mx)
  have hmxAt := array64_to_bytes_sep (xs := ki1) (by rw [hki1L]; decide) (by fperm hmFEq)
  have hbrOne : BytesReadable ro mx pOne (bytes64 one4) :=
    Or.inl ⟨_, array64_to_bytes_sep (by decide) (by fperm hmx : (array64 pOne one4 ⋆ _) mx)⟩
  refine ⟨fun _ m' => ∃ ki2 : List (BitVec 64), ki2.length = 4 ∧
      (kNat < n256 → limbsVal ki2 = ordFromMont (ordMontInvChain kNat) ∧ limbsVal ki2 < n256) ∧
      (array64 pKinv ki2 ⋆ array64 pOne one4 ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hMul _ _ _ _ ⟨hRo, hdmx, ki1, one4, Eq mF, hki1L, rfl,
      array64_to_region_sep (xs := ki1) (by rw [hki1L]) (by decide) (by fperm hmFEq),
      Or.inl ⟨Eq mF, hmxAt⟩, hbrOne, fun ki2 m' hki2L _ hki2V hm' => by
        have hd' := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hki1L, hki2L])
          hdmx hmxAt (array64_to_bytes_sep (xs := ki2) (by rw [hki2L]; decide) hm')
        obtain ⟨hv, hlt⟩ := hki2V (by rw [honeV]; decide)
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 pKinv ki2) m') hmFP
        refine ⟨ki2, hki2L, fun hkn => ?_, by fperm hm'U, hd'⟩
        rw [(hki1V hkn).1, honeV, ordMontMul_one] at hv; exact ⟨hv, hlt⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem sign_fixed_mul_inv_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pS4 pKinv : BitVec 64} {s4a ki2 : List (BitVec 64)} {kNat aVal : Nat}
    {F : Mem 64 → Prop} {mx : Mem 64}
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro)) (hRo : EcdsaRoOk ro)
    (hs4aL : s4a.length = 4) (hki2L : ki2.length = 4) (hs4aV : limbsVal s4a = aVal)
    (hki2V : kNat < n256 → limbsVal ki2 = ordFromMont (ordMontInvChain kNat) ∧ limbsVal ki2 < n256)
    (hmx : (array64 pS4 s4a ⋆ array64 pKinv ki2 ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_mul_mont" [i64, i64, i64] [] (pS4, pS4, pKinv, ()) mx P E ∧
      (∀ r m', P r m' → ∃ s4s : List (BitVec 64), s4s.length = 4 ∧
        (kNat < n256 → limbsVal s4s = ordMul (ordInvChain kNat) aVal ∧ limbsVal s4s < n256) ∧
        (array64 pS4 s4s ⋆ array64 pKinv ki2 ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((array64 pKinv ki2 ⋆ F) ⋆
    array64 pS4 s4a) mx)
  have hmxAt := array64_to_bytes_sep (xs := s4a) (by rw [hs4aL]; decide) (by fperm hmFEq)
  have hbrKi2 : BytesReadable ro mx pKinv (bytes64 ki2) :=
    Or.inl ⟨_, array64_to_bytes_sep (by rw [hki2L]; decide) (by fperm hmx : (array64 pKinv ki2 ⋆
      _) mx)⟩
  refine ⟨fun _ m' => ∃ s4s : List (BitVec 64), s4s.length = 4 ∧
      (kNat < n256 → limbsVal s4s = ordMul (ordInvChain kNat) aVal ∧ limbsVal s4s < n256) ∧
      (array64 pS4 s4s ⋆ array64 pKinv ki2 ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hMul _ _ _ _ ⟨hRo, hdmx, s4a, ki2, Eq mF, hs4aL, hki2L,
      array64_to_region_sep (xs := s4a) (by rw [hs4aL]) (by decide) (by fperm hmFEq),
      Or.inl ⟨Eq mF, hmxAt⟩, hbrKi2, fun s4s m' hs4sL _ hs4sV hm' => by
        have hd' := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hs4aL, hs4sL])
          hdmx hmxAt (array64_to_bytes_sep (xs := s4s) (by rw [hs4sL]; decide) hm')
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 pS4 s4s) m') hmFP
        refine ⟨s4s, hs4sL, fun hkn => ?_, by fperm hm'U, hd'⟩
        obtain ⟨hkv, hklt⟩ := hki2V hkn
        obtain ⟨hv, hlt⟩ := hs4sV hklt
        rw [hs4aV, hkv, ordMontMul_inv_cancel, ← ordInvChain_eq_ordInv] at hv
        have hcomm : ordMul aVal (ordInvChain kNat) = ordMul (ordInvChain kNat) aVal := by
          unfold ordMul; rw [Nat.mul_comm]
        exact ⟨hv.trans hcomm, hlt⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_sign_p256_fixed_nonce`. -/
public theorem bssl_ecdsa_sign_p256_fixed_nonce_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hSVal : Γ.Has "p256_scalar_valid" p256ScalarValidSpec)
    (hKg : Γ.Has "p256_keygen_sec1" p256KeygenSec1Spec_wp)
    (hToU64 : Γ.Has "ecdsa_u8_to_u64x4" (ecdsaU8ToU64x4Spec ro))
    (hRed : Γ.Has "ecdsa_ord_reduce_once" (ecdsaOrdReduceOnceSpec ro))
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro))
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro))
    (hAdd : Γ.Has "ecdsa_ord_add" (ecdsaOrdAddSpec ro))
    (hInv : Γ.Has "ecdsa_ord_inv0_mont" (ecdsaOrdInv0MontSpec ro))
    (hMask : Γ.Has "bssl_ct_zero_mask" bsslCtZeroMaskSpec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslEcdsaSignP256FixedNonceSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_sign_p256_fixed_nonce_body a m Q X := by
  rintro ⟨privPtr, digPtr, noncePtr, outRsPtr, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaSignP256FixedNonceSpec at hspec; dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_sign_p256_fixed_nonce_body
  by_cases hNull : privPtr = 0#64 ∨ digPtr = 0#64 ∨ noncePtr = 0#64 ∨ outRsPtr = 0#64
  · rw [ite_eq_left hNull] at hspec
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
    by_cases hp0 : privPtr = 0#64
    · subst hp0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
      by_cases hd0 : digPtr = 0#64
      · subst hd0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hd0, fun _ => ?_⟩
        by_cases hk0 : noncePtr = 0#64
        · subst hk0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
        · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hk0, fun _ => ?_⟩
          have ho0 : outRsPtr = 0#64 := by
            rcases hNull with h | h | h | h
            · exact absurd h hp0
            · exact absurd h hd0
            · exact absurd h hk0
            · exact h
          subst ho0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hNull] at hspec
    obtain ⟨hRo, hdisj, privBs, digBs, nonceBs, R, hprivL, hdigL, hnonceL, hm0,
      hprivR, hdigR, hnonceR, hQ⟩ := hspec
    have hpNe : privPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hdNe : digPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hkNe : noncePtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hoNe : outRsPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨pOrdRR, R_ordRR, hOrdRRAddr, _, hOrdRRMem⟩ := hRo.order_rr
    have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
    have hse2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
    have hse3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := by decide
    have hse32 : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
    -- Step 4 null checks with single-head `rw [wpRoInd.eq_def]`
    iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
      liftCmp, CmpOp.evalBits, i64])
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hpNe, fun _ => ?_⟩
    iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
      liftCmp, CmpOp.evalBits, i64])
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hdNe, fun _ => ?_⟩
    iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
      liftCmp, CmpOp.evalBits, i64])
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hkNe, fun _ => ?_⟩
    iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
      liftCmp, CmpOp.evalBits, i64])
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hoNe, fun _ => ?_⟩
    -- 1. All 16 stackallocs (zero `.stackalloc`s remain after `one4`!)
    refine wpRoInd_sa_z1 32 3 (H := Eq m) rfl hdisj fun pDle m1 hm1 hd1 d1 hd1k => ?_
    refine wpRoInd_sa_z1 32 3 hm1 hd1 fun pKle m2 hm2 hd2 d2 hd2k => ?_
    refine wpRoInd_sa_z1 32 3 hm2 hd2 fun pEle m3 hm3 hd3 d3 hd3k => ?_
    refine wpRoInd_sa_z1_tail1 7 hm3 hd3 fun pRsec1 m4 hm4 hd4 d4 hd4k => ?_
    refine wpRoInd_sa_z1 32 3 hm4 hd4 fun pRle m5 hm5 hd5 d5 hd5k => ?_
    refine wpRoInd_sa_z1 32 3 hm5 hd5 fun pSle m6 hm6 hd6 d6 hd6k => ?_
    refine wpRoInd_sa_z1 64 7 hm6 hd6 fun pRsBe m7 hm7 hd7 d7 hd7k => ?_
    refine wpRoInd_sa_z8 32 3 hm7 hd7 fun pD4 m8 hm8 hd8 d8 hd8k => ?_
    refine wpRoInd_sa_z8 32 3 hm8 hd8 fun pK4 m9 hm9 hd9 d9 hd9k => ?_
    refine wpRoInd_sa_z8 32 3 hm9 hd9 fun pE4 m10 hm10 hd10 d10 hd10k => ?_
    refine wpRoInd_sa_z8 32 3 hm10 hd10 fun pR4 m11 hm11 hd11 d11 hd11k => ?_
    refine wpRoInd_sa_z8 32 3 hm11 hd11 fun pS4 m12 hm12 hd12 d12 hd12k => ?_
    refine wpRoInd_sa_z8 32 3 hm12 hd12 fun pRm m13 hm13 hd13 d13 hd13k => ?_
    refine wpRoInd_sa_z8 32 3 hm13 hd13 fun pDr m14 hm14 hd14 d14 hd14k => ?_
    refine wpRoInd_sa_z8 32 3 hm14 hd14 fun pKinv m15 hm15 hd15 d15 hd15k => ?_
    refine wpRoInd_sa_z8_zeros 3 hm15 hd15 fun pOne m16 hm16 hd16 d16 hd16k => ?_
    -- Step `one4[0..3] = [1, 0, 0, 0]` cleanly first (16 head steps), then unfold straight-line
    -- calls!
    have hmul0 : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
    have hmul1 : BitVec.signExtend 64 (1 : BitVec 32) * (8 : BitVec 64) = 8#64 := by decide
    have hmul2 : BitVec.signExtend 64 (2 : BitVec 32) * (8 : BitVec 64) = 16#64 := by decide
    have hmul3 : BitVec.signExtend 64 (3 : BitVec 32) * (8 : BitVec 64) = 24#64 := by decide
    iterate 16 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
      lift1, lift2, i32, i64])
    rw [hmul0, hmul1, hmul2, hmul3, BitVec.add_zero]
    -- `one4[0..3] = [1, 0, 0, 0]`
    have hm16' : (array64 pOne [0#64, 0#64, 0#64, 0#64] ⋆
        (region pKinv 32 ⋆ region pDr 32 ⋆ region pRm 32 ⋆ region pS4 32 ⋆ region pR4 32 ⋆
          region pE4 32 ⋆ region pK4 32 ⋆ region pD4 32 ⋆ region pRsBe 64 ⋆ region pSle 32 ⋆
          region pRle 32 ⋆ region pRsec1 65 ⋆ region pEle 32 ⋆ region pKle 32 ⋆
          region pDle 32 ⋆ Eq m)) m16 := by
      have h := hm16; simp only [List.replicate] at h; fperm h
    obtain ⟨hsO0, hm16_0⟩ := array64_store_idx (i := 0) (by decide) 1#64 hm16'
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsO0 hm16_0
    have hd16_0 := storeMem_inter_eq_empty_of_disjoint (v := 1#64) hd16 hsO0
    obtain ⟨hsO1, hm16_1⟩ := array64_store_idx (i := 1) (by decide) 0#64 hm16_0
    have hd16_1 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd16_0 hsO1
    obtain ⟨hsO2, hm16_2⟩ := array64_store_idx (i := 2) (by decide) 0#64 hm16_1
    have hd16_2 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd16_1 hsO2
    obtain ⟨hsO3, hm16_3⟩ := array64_store_idx (i := 3) (by decide) 0#64 hm16_2
    have hd17 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd16_2 hsO3
    refine ⟨hsO0, hsO1, hsO2, hsO3, ?_⟩
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
    simp (config := { zeta := false, zetaDelta := false, singlePass := true }) only
      [show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 from rfl, hse0, hse1, hse32,
        BitVec.add_zero]
    let one4 : List (BitVec 64) := [1#64, 0#64, 0#64, 0#64]
    -- 2. `p256_be32_swap(pDle, privPtr)` & `p256_be32_swap(pKle, noncePtr)`
    obtain ⟨PdSw, EdSw, hCdSw, hPdSw, hEdSw⟩ := ecdsa_be32_swap_step (ro := ro) hSwap hprivL hprivR
      (by fperm hm16_3 : (region pDle 32 ⋆ _ ⋆ Eq m) _) hd17
    refine ⟨PdSw, EdSw, hCdSw, fun ⟨⟩ m18 hm18' => ?_, hEdSw⟩
    obtain ⟨hm18, hd18⟩ := hPdSw () m18 hm18'
    obtain ⟨PkSw, EkSw, hCkSw, hPkSw, hEkSw⟩ := ecdsa_be32_swap_step (ro :=
      ro) hSwap hnonceL hnonceR
      (by fperm hm18 : (region pKle 32 ⋆ _ ⋆ Eq m) m18) hd18
    refine ⟨PkSw, EkSw, hCkSw, fun ⟨⟩ m19 hm19' => ?_, hEkSw⟩
    obtain ⟨hm19, hd19⟩ := hPkSw () m19 hm19'
    -- `d_ok = p256_scalar_valid(pDle)`, `k_ok = p256_scalar_valid(pKle)`
    obtain ⟨dLs, hdLsL, _, hdLsV, hm19D⟩ := ecdsa_bytes32_to_array64_val
      (by simp [hprivL]) (by fperm hm19 : (Eq (privBs.reverse.At pDle) ⋆ _) m19)
    obtain ⟨kLs, hkLsL, _, hkLsV, hm19DK⟩ := ecdsa_bytes32_to_array64_val
      (by simp [hnonceL]) (by fperm hm19D : (Eq (nonceBs.reverse.At pKle) ⋆ _) m19)
    rw [ecdsa_littleEndian_reverse_eq_beToNat] at hdLsV hkLsV
    let dNat := ecdsaBeToNat privBs
    let kNat := ecdsaBeToNat nonceBs
    refine ⟨fun r m20 => r.1 = (if ordScalarValid dNat then 1#64 else 0#64) ∧ m20 = m19, _,
      hSVal _ _ _ _ ⟨dLs, _, hdLsL, by fperm hm19DK, by rw [hdLsV]; exact ⟨rfl, rfl⟩⟩,
      fun ⟨dOk, ⟨⟩⟩ m20 ⟨hdOk, hm20⟩ => ?_, fun _ _ _ _ hx => hx⟩
    subst hdOk; rw [hm20]
    refine ⟨fun r m20 => r.1 = (if ordScalarValid kNat then 1#64 else 0#64) ∧ m20 = m19, _,
      hSVal _ _ _ _ ⟨kLs, _, hkLsL, by fperm hm19DK, by rw [hkLsV]; exact ⟨rfl, rfl⟩⟩,
      fun ⟨kOk, ⟨⟩⟩ m20 ⟨hkOk, hm20⟩ => ?_, fun _ _ _ _ hx => hx⟩
    subst hkOk; rw [hm20]
    -- 3. `pt_ok = p256_keygen_sec1(noncePtr, 32, pRsec1, 65)`
    let ptOkB := (p256KeygenSec1Spec nonceBs).isSome
    let rSecTarget : List UInt8 := match p256KeygenSec1Spec nonceBs with
      | some bs => bs | none => List.replicate 65 0
    obtain ⟨hrSecTL, Pkg, Ekg, hCkg, hPkg, hEkg⟩ := sign_fixed_keygen_step (ro := ro) hKg
      hnonceL hnonceR (by fperm hm19DK : (region pRsec1 65 ⋆ _ ⋆ Eq m) m19) hd19
    refine ⟨Pkg, Ekg, hCkg, fun ⟨ptOk, ⟨⟩⟩ m21 h21' => ?_, hEkg⟩
    obtain ⟨hptOk, hm21U, hd21⟩ := hPkg (ptOk, ()) m21 h21'
    subst hptOk
    -- 4. `p256_be32_swap(pRle, pRsec1 + 1)`
    let rXBe := (rSecTarget.drop 1).take 32
    obtain ⟨hrXBeL, Prx, Erx, hCrx, hPrx, hErx⟩ := sign_fixed_rxbe_swap_step (ro := ro) hSwap
      hrSecTL (by fperm hm21U : (region pRle 32 ⋆ Eq (rSecTarget.At pRsec1) ⋆ _) m21) hd21
    refine ⟨Prx, Erx, hCrx, fun ⟨⟩ m22 h22' => ?_, hErx⟩
    obtain ⟨hm22U, hd22⟩ := hPrx () m22 h22'
    obtain ⟨rLs0, hrLs0L, _, hrLs0V, hm22R⟩ := ecdsa_bytes32_to_array64_val
      (by rw [List.length_reverse]; exact hrXBeL) (by fperm hm22U : (Eq (rXBe.reverse.At pRle) ⋆
        _) m22)
    rw [ecdsa_littleEndian_reverse_eq_beToNat] at hrLs0V
    -- `ecdsa_u8_to_u64x4(pR4, pRle)`, `ecdsa_ord_reduce_once(pR4, pR4)`, `ecdsa_u64x4_to_u8(pRle,
    -- pR4)`, `r_ok = p256_scalar_valid(pRle)`
    obtain ⟨Pr4, Er4, hCr4, hPr4, hEr4⟩ := sign_fixed_to_u64_step hToU64 hrLs0L
      (by fperm hm22R : (region pR4 32 ⋆ array64 pRle rLs0 ⋆ _) m22) hd22
    refine ⟨Pr4, Er4, hCr4, fun ⟨⟩ m23 hm23' => ?_, hEr4⟩
    obtain ⟨r4s0, hr4s0L, hr4s0V, hm23, hd23⟩ := hPr4 () m23 hm23'
    rw [hrLs0V] at hr4s0V
    let rNat := ecdsaBeToNat rXBe % n256
    obtain ⟨PredR, EredR, hCredR, hPredR, hEredR⟩ :=
      sign_fixed_reduce_inplace hRed hRo hr4s0L hr4s0V
      (by fperm hm23 : (array64 pR4 r4s0 ⋆ _) m23) hd23
    refine ⟨PredR, EredR, hCredR, fun ⟨⟩ m24 h24' => ?_, hEredR⟩
    obtain ⟨r4s, hr4sL, hr4sV, hr4sLt, hm24U, hd24⟩ := hPredR () m24 h24'
    have hm24RleReg := array64_to_region_sep (xs := rLs0) (n := 32) (by rw [hrLs0L]) (by decide)
      (by fperm hm24U : (array64 pRle rLs0 ⋆ _) m24)
    have hm24RleReg' : (region pRle 32 ⋆ array64 pR4 r4s ⋆
        (array64 pKle kLs ⋆ array64 pDle dLs ⋆ array64 pOne one4 ⋆
          region pKinv 32 ⋆ region pDr 32 ⋆ region pRm 32 ⋆ region pS4 32 ⋆ region pE4 32 ⋆
          region pK4 32 ⋆ region pD4 32 ⋆ region pRsBe 64 ⋆ region pSle 32 ⋆
          Eq (rSecTarget.At pRsec1) ⋆ region pEle 32 ⋆ Eq m)) m24 := by
      have h := hm24RleReg; simp only [List.set] at h; dsimp only [one4]; fperm h
    obtain ⟨Pr8, Er8, hCr8, hPr8, hEr8⟩ := sign_fixed_to_u8_step hToU8 hr4sL hm24RleReg' hd24
    refine ⟨Pr8, Er8, hCr8, fun ⟨⟩ m25 hm25' => ?_, hEr8⟩
    obtain ⟨hm25, hd25⟩ := hPr8 () m25 hm25'
    refine ⟨fun r m26 => r.1 = (if ordScalarValid rNat then 1#64 else 0#64) ∧ m26 = m25, _,
      hSVal _ _ _ _ ⟨r4s, _, hr4sL, by fperm hm25, by rw [hr4sV]; exact ⟨rfl, rfl⟩⟩,
      fun ⟨rOk, ⟨⟩⟩ m26 ⟨hrOk, hm26⟩ => ?_, fun _ _ _ _ hx => hx⟩
    subst hrOk; rw [hm26]
    -- 5. `d4`, `k4`, `e_le`, `e4`, `ecdsa_ord_reduce_once(e4, e4)`
    obtain ⟨Pd4, Ed4, hCd4, hPd4, hEd4⟩ := sign_fixed_to_u64_step hToU64 hdLsL
      (by fperm hm25 : (region pD4 32 ⋆ array64 pDle dLs ⋆ _) m25) hd25
    refine ⟨Pd4, Ed4, hCd4, fun ⟨⟩ m27 hm27' => ?_, hEd4⟩
    obtain ⟨d4s, hd4sL, hd4sV, hm27, hd27⟩ := hPd4 () m27 hm27'
    rw [hdLsV] at hd4sV
    obtain ⟨Pk4, Ek4, hCk4, hPk4, hEk4⟩ := sign_fixed_to_u64_step hToU64 hkLsL
      (by fperm hm27 : (region pK4 32 ⋆ array64 pKle kLs ⋆ _) m27) hd27
    refine ⟨Pk4, Ek4, hCk4, fun ⟨⟩ m28 hm28' => ?_, hEk4⟩
    obtain ⟨k4s, hk4sL, hk4sV, hm28, hd28⟩ := hPk4 () m28 hm28'
    rw [hkLsV] at hk4sV
    obtain ⟨PeSw, EeSw, hCeSw, hPeSw, hEeSw⟩ := ecdsa_be32_swap_step (ro := ro) hSwap hdigL hdigR
      (by fperm hm28 : (region pEle 32 ⋆ _ ⋆ Eq m) m28) hd28
    refine ⟨PeSw, EeSw, hCeSw, fun ⟨⟩ m29 hm29' => ?_, hEeSw⟩
    obtain ⟨hm29, hd29⟩ := hPeSw () m29 hm29'
    obtain ⟨eLs0, heLs0L, _, heLs0V, hm29E⟩ := ecdsa_bytes32_to_array64_val
      (by simp [hdigL]) (by fperm hm29 : (Eq (digBs.reverse.At pEle) ⋆ _) m29)
    rw [ecdsa_littleEndian_reverse_eq_beToNat] at heLs0V
    obtain ⟨Pe4, Ee4, hCe4, hPe4, hEe4⟩ := sign_fixed_to_u64_step hToU64 heLs0L
      (by fperm hm29E : (region pE4 32 ⋆ array64 pEle eLs0 ⋆ _) m29) hd29
    refine ⟨Pe4, Ee4, hCe4, fun ⟨⟩ m30 hm30' => ?_, hEe4⟩
    obtain ⟨e4s0, he4s0L, he4s0V, hm30, hd30⟩ := hPe4 () m30 hm30'
    rw [heLs0V] at he4s0V
    let eVal := digestToScalarP256 digBs
    have heValEq : ecdsaBeToNat digBs % n256 = eVal := by
      unfold eVal digestToScalarP256; rw [List.take_of_length_le (by omega)]
    obtain ⟨PredE, EredE, hCredE, hPredE, hEredE⟩ :=
      sign_fixed_reduce_inplace hRed hRo he4s0L he4s0V
      (by fperm hm30 : (array64 pE4 e4s0 ⋆ _) m30) hd30
    refine ⟨PredE, EredE, hCredE, fun ⟨⟩ m31 h31' => ?_, hEredE⟩
    obtain ⟨e4s, he4sL, he4sV, he4sLt, hm31U, hd31⟩ := hPredE () m31 h31'
    rw [heValEq] at he4sV
    -- 6. Scalar chain: `r_mont = r4 * R²`, `dr = d4 * r_mont`, `s4 = dr + e4`, `k_inv = inv0(k4) *
    -- 1`, `s4 = s4 * k_inv`
    refine ⟨pOrdRR, hOrdRRAddr, ?_⟩
    have hbrR4 : BytesReadable ro m31 pR4 (bytes64 r4s) :=
      Or.inl ⟨_, array64_to_bytes_sep (by rw [hr4sL]; decide) (by fperm hm31U : (array64 pR4 r4s ⋆
        _) m31)⟩
    have hbrRR : BytesReadable ro m31 pOrdRR (bytes64 (limbs64ToBv n256R2Limbs)) :=
      Or.inr ⟨hd31, R_ordRR, hOrdRRMem⟩
    obtain ⟨Prm, Erm, hCrm, hPrm, hErm⟩ := sign_fixed_mul_fresh hMul hRo hr4sL rfl
      (by rw [limbsVal_n256R2Limbs]; exact n256R2_lt_n256) hbrR4 hbrRR
      (by fperm hm31U : (region pRm 32 ⋆ _) m31) hd31
    refine ⟨Prm, Erm, hCrm, fun ⟨⟩ m32 h32' => ?_, hErm⟩
    obtain ⟨rms, hrmL, hrmV, hrmLt, hm32U, hd32⟩ := hPrm () m32 h32'
    rw [hr4sV, limbsVal_n256R2Limbs, ordMontMul_R2] at hrmV
    -- `dr = d4 * r_mont`
    have hbrD4 : BytesReadable ro m32 pD4 (bytes64 d4s) :=
      Or.inl ⟨_, array64_to_bytes_sep (by rw [hd4sL]; decide) (by fperm hm32U : (array64 pD4 d4s ⋆
        _) m32)⟩
    have hbrRm : BytesReadable ro m32 pRm (bytes64 rms) :=
      Or.inl ⟨_, array64_to_bytes_sep (by rw [hrmL]; decide) (by fperm hm32U : (array64 pRm rms ⋆
        _) m32)⟩
    obtain ⟨Pdr, Edr, hCdr, hPdr, hEdr⟩ := sign_fixed_mul_fresh hMul hRo hd4sL hrmL hrmLt
      hbrD4 hbrRm (by fperm hm32U : (region pDr 32 ⋆ _) m32) hd32
    refine ⟨Pdr, Edr, hCdr, fun ⟨⟩ m33 h33' => ?_, hEdr⟩
    obtain ⟨drs, hdrL, hdrV, hdrLt, hm33U, hd33⟩ := hPdr () m33 h33'
    rw [hd4sV, hrmV, ordMontMul_toMont] at hdrV
    -- `s4 = dr + e4`
    have hbrDr : BytesReadable ro m33 pDr (bytes64 drs) :=
      Or.inl ⟨_, array64_to_bytes_sep (by rw [hdrL]; decide) (by fperm hm33U : (array64 pDr drs ⋆
        _) m33)⟩
    have hbrE4 : BytesReadable ro m33 pE4 (bytes64 e4s) :=
      Or.inl ⟨_, array64_to_bytes_sep (by rw [he4sL]; decide) (by fperm hm33U : (array64 pE4 e4s ⋆
        _) m33)⟩
    obtain ⟨Ps4a, Es4a, hCs4a, hPs4a, hEs4a⟩ :=
      sign_fixed_add_fresh hAdd hRo hdrL he4sL hdrLt he4sLt
      hbrDr hbrE4 (by fperm hm33U : (region pS4 32 ⋆ _) m33) hd33
    refine ⟨Ps4a, Es4a, hCs4a, fun ⟨⟩ m34 h34' => ?_, hEs4a⟩
    obtain ⟨s4a, hs4aL, hs4aV, hs4aLt, hm34U, hd34⟩ := hPs4a () m34 h34'
    rw [hdrV, he4sV, show ordAdd (ordMul dNat rNat) eVal = ordAdd eVal (ordMul dNat rNat) by
      unfold ordAdd; rw [Nat.add_comm]] at hs4aV
    -- `k_inv = inv0(k4)` & `k_inv = mul(k_inv, one4)` & `s4 = mul(s4, k_inv)`
    obtain ⟨Pki1, Eki1, hCki1, hPki1, hEki1⟩ := sign_fixed_inv0_step hInv hRo hk4sL hk4sV
      (by fperm hm34U : (region pKinv 32 ⋆ array64 pK4 k4s ⋆ _) m34) hd34
    refine ⟨Pki1, Eki1, hCki1, fun ⟨⟩ m35 h35' => ?_, hEki1⟩
    obtain ⟨ki1, hki1L, hki1V, hm35U, hd35⟩ := hPki1 () m35 h35'
    obtain ⟨Pki2, Eki2, hCki2, hPki2, hEki2⟩ := sign_fixed_from_mont_step hMul hRo hki1L hki1V
      (by fperm hm35U : (array64 pKinv ki1 ⋆ array64 pOne one4 ⋆ _) m35) hd35
    refine ⟨Pki2, Eki2, hCki2, fun ⟨⟩ m36 h36' => ?_, hEki2⟩
    obtain ⟨ki2, hki2L, hki2V, hm36U, hd36⟩ := hPki2 () m36 h36'
    obtain ⟨Ps4f, Es4f, hCs4f, hPs4f, hEs4f⟩ := sign_fixed_mul_inv_step hMul hRo hs4aL hki2L
      hs4aV hki2V (by fperm hm36U : (array64 pS4 s4a ⋆ array64 pKinv ki2 ⋆ _) m36) hd36
    refine ⟨Ps4f, Es4f, hCs4f, fun ⟨⟩ m37 h37' => ?_, hEs4f⟩
    obtain ⟨s4s, hs4sL, hs4sV, hm37U, hd37⟩ := hPs4f () m37 h37'
    -- 7. `ecdsa_u64x4_to_u8(pSle, pS4)` & `s_ok = p256_scalar_valid(pSle)`
    obtain ⟨Ps8, Es8, hCs8, hPs8, hEs8⟩ := sign_fixed_to_u8_step hToU8 hs4sL
      (by fperm hm37U : (region pSle 32 ⋆ array64 pS4 s4s ⋆ _) m37) hd37
    refine ⟨Ps8, Es8, hCs8, fun ⟨⟩ m38 hm38' => ?_, hEs8⟩
    obtain ⟨hm38, hd38⟩ := hPs8 () m38 hm38'
    refine ⟨fun r m39 => r.1 = (if ordScalarValid (limbsVal s4s) then 1#64 else 0#64) ∧ m39 = m38,
      _,
      hSVal _ _ _ _ ⟨s4s, _, hs4sL, by fperm hm38, ⟨rfl, rfl⟩⟩,
      fun ⟨sOk, ⟨⟩⟩ m39 ⟨hsOk, hm39⟩ => ?_, fun _ _ _ _ hx => hx⟩
    subst hsOk; rw [hm39]
    -- 8. `p256_be32_swap(pRsBe, pRle)` & `p256_be32_swap(pRsBe + 32, pSle)`
    have hm38Sp := region_split_sep (p := pRsBe) (a := 32) (b := 32) (by decide)
      (by fperm hm38 : (region pRsBe 64 ⋆ _) m38)
    obtain ⟨PswR, EswR, hCswR, hPswR, hEswR⟩ := sign_fixed_swap_u64_to_be hSwap hr4sL
      (by fperm hm38Sp : (region pRsBe 32 ⋆ array64 pRle r4s ⋆ _) m38)
    refine ⟨PswR, EswR, hCswR, fun ⟨⟩ m40 h40' => ?_, hEswR⟩
    have hm40U := hPswR () m40 h40'
    obtain ⟨PswS, EswS, hCswS, hPswS, hEswS⟩ := sign_fixed_swap_u64_to_be hSwap hs4sL
      (by fperm hm40U : (region (pRsBe + 32#64) 32 ⋆ array64 pSle s4s ⋆ _) m40)
    refine ⟨PswS, EswS, hCswS, fun ⟨⟩ m41 h41' => ?_, hEswS⟩
    have hm41 := hPswS () m41 h41'
    -- 9. `bssl_ct_zero_mask(pRsBe, 64, all_ok)` + `bssl_memcpy_u8(outRsPtr, pRsBe, 64)`
    let allOkB : Bool := ordScalarValid dNat && ordScalarValid kNat && ptOkB &&
      ordScalarValid rNat && ordScalarValid (limbsVal s4s)
    rw [bv64_and5_bool]
    let rsCand : List UInt8 := (bytes64 r4s).reverse ++ (bytes64 s4s).reverse
    have hrsCandL : rsCand.length = 64 := by simp [rsCand, bytes64_length, hr4sL, hs4sL]
    have hm41Cat : (Eq (rsCand.At pRsBe) ⋆
        (Eq ((bytes64 s4s).At pSle) ⋆ Eq ((bytes64 r4s).At pRle) ⋆ array64 pS4 s4s ⋆
          array64 pKinv ki2 ⋆ array64 pDr drs ⋆ array64 pRm rms ⋆ array64 pE4 e4s ⋆
          array64 pEle eLs0 ⋆ array64 pK4 k4s ⋆ array64 pD4 d4s ⋆ array64 pR4 r4s ⋆
          Eq (rSecTarget.At pRsec1) ⋆ array64 pKle kLs ⋆ array64 pDle dLs ⋆ array64 pOne one4 ⋆
          Eq m)) m41 := by
      dsimp only [rsCand]
      rw [Mem.At_append_sep _ _ pRsBe (by simp [bytes64_length, hr4sL, hs4sL]),
        List.length_reverse, bytes64_length, hr4sL]
      fperm hm41
    let rsOut : List UInt8 := if (if allOkB then 1#64 else 0#64) = 0#64
      then List.replicate 64 0 else rsCand
    have hrsOutL : rsOut.length = 64 := by dsimp only [rsOut]; split <;> simp [hrsCandL]
    refine ⟨fun _ m42 => (Eq (rsOut.At pRsBe) ⋆
        (Eq ((bytes64 s4s).At pSle) ⋆ Eq ((bytes64 r4s).At pRle) ⋆ array64 pS4 s4s ⋆
          array64 pKinv ki2 ⋆ array64 pDr drs ⋆ array64 pRm rms ⋆ array64 pE4 e4s ⋆
          array64 pEle eLs0 ⋆ array64 pK4 k4s ⋆ array64 pD4 d4s ⋆ array64 pR4 r4s ⋆
          Eq (rSecTarget.At pRsec1) ⋆ array64 pKle kLs ⋆ array64 pDle dLs ⋆ array64 pOne one4 ⋆
          Eq m)) m42, _,
      hMask _ _ _ _ ⟨rsCand, _, by rw [hrsCandL]; rfl, hm41Cat, fun m42 hm42 => by
        rw [show (64 : BitVec 64).toNat = 64 from rfl] at hm42; exact hm42⟩,
      fun ⟨⟩ m42 hm42 => ?_, fun _ _ _ _ hx => hx⟩
    dsimp only at hm42
    let F_outTail : Mem 64 → Prop :=
      Eq ((bytes64 s4s).At pSle) ⋆ Eq ((bytes64 r4s).At pRle) ⋆
        array64 pS4 s4s ⋆ array64 pKinv ki2 ⋆ array64 pDr drs ⋆ array64 pRm rms ⋆
        array64 pE4 e4s ⋆ array64 pEle eLs0 ⋆ array64 pK4 k4s ⋆ array64 pD4 d4s ⋆
        array64 pR4 r4s ⋆ Eq (rSecTarget.At pRsec1) ⋆ array64 pKle kLs ⋆ array64 pDle dLs ⋆
        array64 pOne one4 ⋆ R
    let F_out : Mem 64 → Prop := Eq (rsOut.At pRsBe) ⋆ F_outTail
    have hm42Out : (region outRsPtr 64 ⋆ F_out) m42 := by
      unfold F_out F_outTail
      have h := sep_subst_eq_l (by fperm hm42 : (Eq m ⋆ _) m42) hm0; fperm h
    refine ⟨fun _ m43 => (Eq (rsOut.At outRsPtr) ⋆ F_out) m43, _,
      hCpy _ _ _ _ (Or.inr (Or.inr ⟨rsOut, F_out, by rw [hrsOutL]; rfl,
        by rw [show (64 : BitVec 64).toNat = 64 from rfl]; exact hm42Out,
        Or.inl fun mr hmr => ⟨F_outTail, hmr⟩, fun _ h => h⟩)),
      fun ⟨⟩ m43 hm43 => ?_, fun _ _ _ _ hx => hx⟩
    dsimp only at hm43; unfold F_out F_outTail at hm43
    -- 10. 15 unconditional `bssl_memzero_u8` scrubs!
    have hm43Regs := sign_fixed_collect_regs hdLsL hkLsL heLs0L hrSecTL hr4sL hs4sL hrsOutL
      hd4sL hk4sL he4sL hrmL hdrL hki2L (by decide : one4.length = 4)
      (Out := Eq (rsOut.At outRsPtr) ⋆ R) (by fperm hm43)
    obtain ⟨_, _, c1, p1, e1⟩ := sign_fixed_mz_step hMz (p := pDle) (n := 32) (by decide)
      (by fperm hm43Regs)
    refine ⟨_, _, c1, fun ⟨⟩ mZ1 hZ1 => ?_, e1⟩; have mZ1h := p1 () mZ1 hZ1
    obtain ⟨_, _, c2, p2, e2⟩ := sign_fixed_mz_step hMz (p := pKle) (n := 32) (by decide)
      (by fperm mZ1h)
    refine ⟨_, _, c2, fun ⟨⟩ mZ2 hZ2 => ?_, e2⟩; have mZ2h := p2 () mZ2 hZ2
    obtain ⟨_, _, c3, p3, e3⟩ := sign_fixed_mz_step hMz (p := pEle) (n := 32) (by decide)
      (by fperm mZ2h)
    refine ⟨_, _, c3, fun ⟨⟩ mZ3 hZ3 => ?_, e3⟩; have mZ3h := p3 () mZ3 hZ3
    obtain ⟨_, _, c4, p4, e4⟩ := sign_fixed_mz_step hMz (p := pRsec1) (n := 65) (by decide)
      (by fperm mZ3h)
    refine ⟨_, _, c4, fun ⟨⟩ mZ4 hZ4 => ?_, e4⟩; have mZ4h := p4 () mZ4 hZ4
    obtain ⟨_, _, c5, p5, e5⟩ := sign_fixed_mz_step hMz (p := pRle) (n := 32) (by decide)
      (by fperm mZ4h)
    refine ⟨_, _, c5, fun ⟨⟩ mZ5 hZ5 => ?_, e5⟩; have mZ5h := p5 () mZ5 hZ5
    obtain ⟨_, _, c6, p6, e6⟩ := sign_fixed_mz_step hMz (p := pSle) (n := 32) (by decide)
      (by fperm mZ5h)
    refine ⟨_, _, c6, fun ⟨⟩ mZ6 hZ6 => ?_, e6⟩; have mZ6h := p6 () mZ6 hZ6
    obtain ⟨_, _, c7, p7, e7⟩ := sign_fixed_mz_step hMz (p := pRsBe) (n := 64) (by decide)
      (by fperm mZ6h)
    refine ⟨_, _, c7, fun ⟨⟩ mZ7 hZ7 => ?_, e7⟩; have mZ7h := p7 () mZ7 hZ7
    obtain ⟨_, _, c8, p8, e8⟩ := sign_fixed_mz_step hMz (p := pD4) (n := 32) (by decide)
      (by fperm mZ7h)
    refine ⟨_, _, c8, fun ⟨⟩ mZ8 hZ8 => ?_, e8⟩; have mZ8h := p8 () mZ8 hZ8
    obtain ⟨_, _, c9, p9, e9⟩ := sign_fixed_mz_step hMz (p := pK4) (n := 32) (by decide)
      (by fperm mZ8h)
    refine ⟨_, _, c9, fun ⟨⟩ mZ9 hZ9 => ?_, e9⟩; have mZ9h := p9 () mZ9 hZ9
    obtain ⟨_, _, c10, p10, e10⟩ := sign_fixed_mz_step hMz (p := pE4) (n := 32) (by decide)
      (by fperm mZ9h)
    refine ⟨_, _, c10, fun ⟨⟩ mZ10 hZ10 => ?_, e10⟩; have mZ10h := p10 () mZ10 hZ10
    obtain ⟨_, _, c11, p11, e11⟩ := sign_fixed_mz_step hMz (p := pR4) (n := 32) (by decide)
      (by fperm mZ10h)
    refine ⟨_, _, c11, fun ⟨⟩ mZ11 hZ11 => ?_, e11⟩; have mZ11h := p11 () mZ11 hZ11
    obtain ⟨_, _, c12, p12, e12⟩ := sign_fixed_mz_step hMz (p := pS4) (n := 32) (by decide)
      (by fperm mZ11h)
    refine ⟨_, _, c12, fun ⟨⟩ mZ12 hZ12 => ?_, e12⟩; have mZ12h := p12 () mZ12 hZ12
    obtain ⟨_, _, c13, p13, e13⟩ := sign_fixed_mz_step hMz (p := pRm) (n := 32) (by decide)
      (by fperm mZ12h)
    refine ⟨_, _, c13, fun ⟨⟩ mZ13 hZ13 => ?_, e13⟩; have mZ13h := p13 () mZ13 hZ13
    obtain ⟨_, _, c14, p14, e14⟩ := sign_fixed_mz_step hMz (p := pDr) (n := 32) (by decide)
      (by fperm mZ13h)
    refine ⟨_, _, c14, fun ⟨⟩ mZ14 hZ14 => ?_, e14⟩; have mZ14h := p14 () mZ14 hZ14
    obtain ⟨_, _, c15, p15, e15⟩ := sign_fixed_mz_step hMz (p := pKinv) (n := 32) (by decide)
      (by fperm mZ14h)
    refine ⟨_, _, c15, fun ⟨⟩ mZ15 hZ15 => ?_, e15⟩; have mZ15h := p15 () mZ15 hZ15
    -- 11. Unwind all 16 stack frames & dispatch `sign_fixed_post_match`!
    let rcFin : BitVec 32 := BitVec.setWidth 32 (if allOkB then 1#64 else 0#64)
    have hFinPost : ∀ mFin, (Eq (rsOut.At outRsPtr) ⋆ R) mFin → Q (rcFin, ()) mFin := by
      intro mFin hmFin
      dsimp only [rcFin, rsOut, allOkB, rsCand, rNat] at hmFin ⊢
      simp only [← hr4sV] at hmFin ⊢
      exact sign_fixed_post_match hprivL hdigL hnonceL hr4sL hs4sL hr4sV
        (fun hkLt => hr4sV ▸ (hs4sV hkLt).1) hQ hmFin
    exact hd16k (rcFin, ()) mZ15 _ (by fperm mZ15h) fun mA hmA => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hd15k (rcFin, ()) mA _ (by fperm hmA) fun mB hmB => by
        dsimp only [wpRoInd, vals, Arg.val]
        exact hd14k (rcFin, ()) mB _ (by fperm hmB) fun mC hmC => by
          dsimp only [wpRoInd, vals, Arg.val]
          exact hd13k (rcFin, ()) mC _ (by fperm hmC) fun mD hmD => by
            dsimp only [wpRoInd, vals, Arg.val]
            exact hd12k (rcFin, ()) mD _ (by fperm hmD) fun mE hmE => by
              dsimp only [wpRoInd, vals, Arg.val]
              exact hd11k (rcFin, ()) mE _ (by fperm hmE) fun mF hmF => by
                dsimp only [wpRoInd, vals, Arg.val]
                exact hd10k (rcFin, ()) mF _ (by fperm hmF) fun mG hmG => by
                  dsimp only [wpRoInd, vals, Arg.val]
                  exact hd9k (rcFin, ()) mG _ (by fperm hmG) fun mH hmH => by
                    dsimp only [wpRoInd, vals, Arg.val]
                    exact hd8k (rcFin, ()) mH _ (by fperm hmH) fun mI hmI => by
                      dsimp only [wpRoInd, vals, Arg.val]
                      exact hd7k (rcFin, ()) mI _ (by fperm hmI) fun mJ hmJ => by
                        dsimp only [wpRoInd, vals, Arg.val]
                        exact hd6k (rcFin, ()) mJ _ (by fperm hmJ) fun mK hmK => by
                          dsimp only [wpRoInd, vals, Arg.val]
                          exact hd5k (rcFin, ()) mK _ (by fperm hmK) fun mL hmL => by
                            dsimp only [wpRoInd, vals, Arg.val]
                            exact hd4k (rcFin, ()) mL _ (by fperm hmL) fun mM hmM => by
                              dsimp only [wpRoInd, vals, Arg.val]
                              exact hd3k (rcFin, ()) mM _ (by fperm hmM) fun mN hmN => by
                                dsimp only [wpRoInd, vals, Arg.val]
                                exact hd2k (rcFin, ()) mN _ (by fperm hmN) fun mO hmO => by
                                  dsimp only [wpRoInd, vals, Arg.val]
                                  exact hd1k (rcFin, ()) mO _ (by fperm hmO) hFinPost

#assert_std3 bssl_ecdsa_sign_p256_fixed_nonce_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
