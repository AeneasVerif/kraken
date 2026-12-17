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
# FrameCalc WP Proof for `bssl_ecdsa_verify_p256_fixed`

Proves `bssl_ecdsa_verify_p256_fixed_wp` against `bsslEcdsaVerifyP256FixedSpec ro`, refining
`Ref.ecdsaP256VerifyFixed` via `ordMontMul_inv_cancel`, `jacNorm_equiv`, `jacAdd_proj_equiv`, and
`ecdsaCmpXCoordMont_iff` (leaving memory untouched on every path).
-/

set_option autoImplicit false
set_option maxRecDepth 4096
-- preflight: allow-maxhb: multi-stackalloc P-256 ECDSA verify (u1*G + u2*Q + cmp_x) WP proof
set_option maxHeartbeats 800000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem ecdsaJacOfAff_eq_ofAff {x y : Nat} (hx : x < p256) (hy : y < p256) :
    ecdsaJacOfAff x y = JacPt.ofAff (.pt x y) := by
  unfold ecdsaJacOfAff JacPt.ofAff
  simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem ecdsaJacScalarMul_eq (k : Nat) (P : JacPt) :
    ecdsaJacScalarMul k P = jacScalarMul k P := rfl

private theorem jacPt_Z_lt_of_scalarMul (k : Nat) (P : JacPt) :
    (jacScalarMul k P).Z < p256 := by
  unfold jacScalarMul
  have hgo : ∀ (n : Nat) (acc : JacPt), acc.Z < p256 → (jacScalarMulLoop k P n acc).Z < p256 := by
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

private theorem ecdsa_verify_cmp_bridge {u1 u2 qx qy r : Nat}
    (hqx : qx < p256) (hqy : qy < p256) (hr1 : 1 ≤ r) (hrn : r < n256) :
    let P1 := jacScalarMul u1 (JacPt.ofAff (.pt Gx Gy))
    let P2 := jacScalarMul u2 (JacPt.ofAff (.pt qx qy))
    let (ox1, oy1) := p256ScalarMul u1 Gx Gy
    let (ox2, oy2) := p256ScalarMul u2 qx qy
    let J1 := if P1.Z = 0 then JacPt.inf else jacToMont ⟨ox1, oy1, 1⟩
    let J2 := if P2.Z = 0 then JacPt.inf else jacToMont ⟨ox2, oy2, 1⟩
    let sumM := jacAddMont J1 J2
    let sumS := jacAdd (ecdsaJacScalarMul u1 (ecdsaJacOfAff Gx Gy))
                       (ecdsaJacScalarMul u2 (ecdsaJacOfAff qx qy))
    ecdsaCmpXCoordMont sumM r =
      if sumS.Z % p256 == 0 then false else (jacToAffPair sumS).1 % n256 == r := by
  dsimp only
  let P1 := jacScalarMul u1 (JacPt.ofAff (.pt Gx Gy))
  let P2 := jacScalarMul u2 (JacPt.ofAff (.pt qx qy))
  let ox1 := (p256ScalarMul u1 Gx Gy).1
  let oy1 := (p256ScalarMul u1 Gx Gy).2
  let ox2 := (p256ScalarMul u2 qx qy).1
  let oy2 := (p256ScalarMul u2 qx qy).2
  let J1 := if P1.Z = 0 then JacPt.inf else jacToMont ⟨ox1, oy1, 1⟩
  let J2 := if P2.Z = 0 then JacPt.inf else jacToMont ⟨ox2, oy2, 1⟩
  let sumM := jacAddMont J1 J2
  let sumS := jacAdd (ecdsaJacScalarMul u1 (ecdsaJacOfAff Gx Gy))
                     (ecdsaJacScalarMul u2 (ecdsaJacOfAff qx qy))
  change ecdsaCmpXCoordMont sumM r =
    if sumS.Z % p256 == 0 then false else (jacToAffPair sumS).1 % n256 == r
  have hGx : Gx < p256 := by decide
  have hGy : Gy < p256 := by decide
  have hsumS : sumS = jacAdd P1 P2 := by
    dsimp only [sumS, P1, P2]
    rw [ecdsaJacOfAff_eq_ofAff hGx hGy, ecdsaJacOfAff_eq_ofAff hqx hqy]
    rfl
  have hJ1Can : J1.canonical := by
    dsimp only [J1]; split
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨toMont_lt _, toMont_lt _, toMont_lt _⟩
  have hJ2Can : J2.canonical := by
    dsimp only [J2]; split
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨toMont_lt _, toMont_lt _, toMont_lt _⟩
  have hsumMCan : sumM.canonical := jacAddMont_canonical J1 J2
  have hFrom1 : jacFromMont J1 = if P1.Z % p256 = 0 then JacPt.inf
      else ⟨(jacToAffPair P1).1, (jacToAffPair P1).2, 1⟩ := by
    have hZlt : P1.Z < p256 := jacPt_Z_lt_of_scalarMul u1 (JacPt.ofAff (.pt Gx Gy))
    rw [Nat.mod_eq_of_lt hZlt]
    dsimp only [J1, ox1, oy1]
    by_cases h0 : P1.Z = 0
    · simp only [h0, ↓reduceIte, jacFromMont, JacPt.inf, fromMont_zero]
    · simp only [h0, ↓reduceIte]
      have haff : p256ScalarMul u1 Gx Gy = jacToAffPair P1 := rfl
      have hlt1 : (jacToAffPair P1).1 < p256 := fpMul_lt _ _
      have hlt2 : (jacToAffPair P1).2 < p256 := fpMul_lt _ _
      simp only [haff, jacFromMont, jacToMont, fromMont_toMont, Nat.mod_eq_of_lt hlt1,
        Nat.mod_eq_of_lt hlt2, show 1 % p256 = 1 by decide]
  have hFrom2 : jacFromMont J2 = if P2.Z % p256 = 0 then JacPt.inf
      else ⟨(jacToAffPair P2).1, (jacToAffPair P2).2, 1⟩ := by
    have hZlt : P2.Z < p256 := jacPt_Z_lt_of_scalarMul u2 (JacPt.ofAff (.pt qx qy))
    rw [Nat.mod_eq_of_lt hZlt]
    dsimp only [J2, ox2, oy2]
    by_cases h0 : P2.Z = 0
    · simp only [h0, ↓reduceIte, jacFromMont, JacPt.inf, fromMont_zero]
    · simp only [h0, ↓reduceIte]
      have haff : p256ScalarMul u2 qx qy = jacToAffPair P2 := rfl
      have hlt1 : (jacToAffPair P2).1 < p256 := fpMul_lt _ _
      have hlt2 : (jacToAffPair P2).2 < p256 := fpMul_lt _ _
      simp only [haff, jacFromMont, jacToMont, fromMont_toMont, Nat.mod_eq_of_lt hlt1,
        Nat.mod_eq_of_lt hlt2, show 1 % p256 = 1 by decide]
  have hEq1 : JacEquiv P1 (jacFromMont J1) := hFrom1 ▸ jacNorm_equiv P1
  have hEq2 : JacEquiv P2 (jacFromMont J2) := hFrom2 ▸ jacNorm_equiv P2
  have hFromAdd : jacFromMont sumM = jacAdd (jacFromMont J1) (jacFromMont J2) :=
    jacFromMont_add J1 J2
  have hEqSum : JacEquiv sumS (jacFromMont sumM) := by
    rw [hsumS, hFromAdd]; exact jacAdd_proj_equiv hEq1 hEq2
  have hZ_iff : sumM.Z ≠ 0 ↔ (jacFromMont sumM).Z % p256 ≠ 0 := by
    constructor
    · intro hne hz
      dsimp only [jacFromMont] at hz
      have h1 : fromMont sumM.Z = 0 := by
        rw [Nat.mod_eq_of_lt (fromMont_lt _)] at hz; exact hz
      have h2 := (fromMont_eq_zero_iff sumM.Z).mp h1
      rw [Nat.mod_eq_of_lt hsumMCan.2.2] at h2; exact hne h2
    · intro hne hz; apply hne
      simp [jacFromMont, hz, fromMont_zero]
  apply Bool.eq_iff_iff.mpr
  rw [ecdsaCmpXCoordMont_iff hsumMCan hr1 hrn, hZ_iff]
  rcases hEqSum with ⟨hsZ0, hmZ0⟩ | ⟨hsZne, hmZne, hxEq, _⟩
  · simp [hsZ0, hmZ0]
  · have haffEq : (jacToAffPair sumS).1 = (jacToAffPair (jacFromMont sumM)).1 := by
      have h1 := (jacEquiv_iff_aff_x sumS (jacFromMont sumM) hsZne hmZne hxEq)
      exact h1
    have hsb : (sumS.Z % p256 == 0) = false := beq_eq_false_iff_ne.mpr hsZne
    simp [hsb, hmZne, haffEq]
where
  jacEquiv_iff_aff_x (A B : JacPt) (hAz : A.Z % p256 ≠ 0) (hBz : B.Z % p256 ≠ 0)
      (hx : fpMul A.X (fpSqr B.Z) = fpMul B.X (fpSqr A.Z)) :
      (jacToAffPair A).1 = (jacToAffPair B).1 := by
    have h1 := jacAdd_proj_equiv (P := A) (P' := B) (Q := JacPt.inf) (Q' := JacPt.inf)
    -- Direct algebraic cancellation via `fpInv_mul_self`!
    rw [jacToAffPair_eq_fpInv, jacToAffPair_eq_fpInv]
    have hposA : 1 ≤ A.Z % p256 := by omega
    have hposB : 1 ≤ B.Z % p256 := by omega
    have hiA : fpMul (fpInv A.Z) A.Z = 1 := by
      have h := fpInv_mul_self hposA (Nat.mod_lt _ (by decide : 0 < p256))
      rw [show fpInv (A.Z % p256) = fpInv A.Z from (Nat.pow_mod A.Z (p256 - 2) p256).symm] at h
      unfold fpMul at h ⊢; rwa [Nat.mul_mod_mod] at h
    have hiB : fpMul (fpInv B.Z) B.Z = 1 := by
      have h := fpInv_mul_self hposB (Nat.mod_lt _ (by decide : 0 < p256))
      rw [show fpInv (B.Z % p256) = fpInv B.Z from (Nat.pow_mod B.Z (p256 - 2) p256).symm] at h
      unfold fpMul at h ⊢; rwa [Nat.mul_mod_mod] at h
    have hsq : ∀ u v w, fpMul u v = 1 → fpMul (fpMul w (fpSqr v)) (fpSqr u) = w % p256 := by
      intro u v w huv; unfold fpMul at huv ⊢; unfold fpSqr
      calc (w * (v * v % p256) % p256 * (u * u % p256)) % p256
          = (w * ((u * v) * (u * v))) % p256 := by
              simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]; congr 1; ac_rfl
        _ = (w * ((u * v % p256) * (u * v % p256) % p256)) % p256 := by
              rw [← Nat.mul_mod_mod w, ← Nat.mul_mod (u * v) (u * v)]
        _ = w % p256 := by rw [huv, Nat.mul_one, Nat.mul_mod_mod, Nat.mul_one]
    have hre : ∀ x y z, fpMul (fpMul x y) z = fpMul (fpMul x z) y := fun x y z => by
      unfold fpMul; simp only [Nat.mod_mul_mod]; congr 1; ac_rfl
    have hmod : ∀ x y, fpMul (x % p256) y = fpMul x y := fun x y => by
      unfold fpMul; rw [Nat.mod_mul_mod]
    have hc := congrArg (fun t => fpMul (fpMul t (fpSqr (fpInv A.Z))) (fpSqr (fpInv B.Z))) hx
    rw [hre (fpMul A.X _), hsq _ _ A.X hiB, hmod, hsq _ _ B.X hiA, hmod] at hc
    exact hc

private theorem gen_le_decode_Gx :
    littleEndian (decodeBytesAux Gx 32) = Gx := by
  have h := (decodeBytesAux_eq_iff Gx (decodeBytesAux Gx 32)).mp rfl
  have hlt : Gx < 2 ^ (8 * 32) := Nat.lt_trans gx_lt (by decide : p256 < 2 ^ (8 * 32))
  rw [decodeBytesAux_length, Nat.mod_eq_of_lt hlt] at h
  exact h.symm

private theorem gen_le_decode_Gy :
    littleEndian (decodeBytesAux Gy 32) = Gy := by
  have h := (decodeBytesAux_eq_iff Gy (decodeBytesAux Gy 32)).mp rfl
  have hlt : Gy < 2 ^ (8 * 32) := Nat.lt_trans gy_lt (by decide : p256 < 2 ^ (8 * 32))
  rw [decodeBytesAux_length, Nat.mod_eq_of_lt hlt] at h
  exact h.symm

private theorem verify_step_one4 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q' : Post [i32]} {X' : XPost} {pOne : BitVec 64} {H' : Mem 64 → Prop} {mx : Mem 64}
    {k : Expr Val Cont [i32]}
    (hmx : (array64 pOne [0#64, 0#64, 0#64, 0#64] ⋆ H') mx) (hdmx : mx.inter ro.mem = ∅)
    (hk : ∀ mx', (array64 pOne [1#64, 0#64, 0#64, 0#64] ⋆ H') mx' → mx'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q' X' k mx') :
    wpRoInd ro Γ Ψ Q' X'
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8#64,
         ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOne, Arg.var p.fst,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.imm 1#64) (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1#32, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst,
           Arg.imm 8#64, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOne,
           Arg.var p.fst, ()) } fun p =>
         Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p.fst)
          (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2#32,
            ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst,
             Arg.imm 8#64, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOne,
             Arg.var p.fst, ()) } fun p =>
           Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p.fst)
            (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3#32,
              ()) } fun p =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst,
               Arg.imm 8#64, ()) } fun p =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOne,
               Arg.var p.fst, ()) } fun p =>
             Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p.fst) k)))) mx := by
  iterate 16 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
    lift2, i32, i64])
  simp only [show BitVec.signExtend 64 (0#32 : BitVec 32) * 8#64 = 0#64 by decide,
    show BitVec.signExtend 64 (1#32 : BitVec 32) * 8#64 = 8#64 by decide,
    show BitVec.signExtend 64 (2#32 : BitVec 32) * 8#64 = 16#64 by decide,
    show BitVec.signExtend 64 (3#32 : BitVec 32) * 8#64 = 24#64 by decide, BitVec.add_zero]
  obtain ⟨hs0, hm_0⟩ := array64_store_idx (i := 0) (by decide) 1#64 hmx
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs0 hm_0
  have hd_0 := storeMem_inter_eq_empty_of_disjoint (v := 1#64) hdmx hs0
  obtain ⟨hs1, hm_1⟩ := array64_store_idx (i := 1) (by decide) 0#64 hm_0
  have hd_1 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd_0 hs1
  obtain ⟨hs2, hm_2⟩ := array64_store_idx (i := 2) (by decide) 0#64 hm_1
  have hd_2 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd_1 hs2
  obtain ⟨hs3, hm_3⟩ := array64_store_idx (i := 3) (by decide) 0#64 hm_2
  have hd_3 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd_2 hs3
  exact ⟨hs0, hs1, hs2, hs3, hk _ hm_3 hd_3⟩

private theorem verify_copy_u64_step {ro : RoState} {Γ : Env} {X' : XPost}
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

private theorem verify_to_u8_step {ro : RoState} {Γ : Env} {X' : XPost}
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

private theorem verify_reg_to_affAny (p : BitVec 64) (F : Mem 64 → Prop) (mx : Mem 64)
    (hmx : (region p 64 ⋆ F) mx) : (affAny p ⋆ F) mx := by
  have h := region_to_wsMem 2 p F mx (by decide) hmx
  simp only [wsMem, sep_emp] at h; unfold affAny; fperm h

private theorem verify_affMem_to_reg (p : BitVec 64) (x y : Nat) (mx : Mem 64)
    (hmx : affMem p x y mx) : region p 64 mx := by
  have h1 : (wsMem 2 p ⋆ emp) mx := by
    simp only [wsMem, sep_emp]; unfold affMem at hmx
    have ha := sep_mono (fun _ h => feMem_to_feAny h) hmx
    have hb := sep_mono_r (fun _ h => feMem_to_feAny h) ha; fperm hb
  have h2 := wsMem_to_region 2 p emp mx (by decide) h1; rwa [sep_emp] at h2

private theorem verify_ws22_to_reg (p : BitVec 64) (mx : Mem 64)
    (hmx : wsMem 22 p mx) : region p 704 mx := by
  have h := wsMem_to_region 22 p emp mx (by decide) (by rw [sep_emp]; exact hmx)
  rwa [sep_emp] at h

private theorem verify_jacMem_to_reg (p : BitVec 64) (P : JacPt) (mx : Mem 64)
    (hmx : jacMem p P mx) : region p 96 mx := by
  have h1 : (wsMem 3 p ⋆ emp) mx := by
    simp only [wsMem, sep_emp]; unfold jacMem at hmx
    have ha := sep_mono (fun _ h => feMem_to_feAny h) (by fperm hmx : (feMem p P.X ⋆ _) mx)
    have hb := sep_mono (fun _ h => feMem_to_feAny h) (by fperm ha : (feMem (p + 32#64) P.Y ⋆ _) mx)
    have hc := sep_mono (fun _ h => feMem_to_feAny h) (by fperm hb : (feMem (p + 64#64) P.Z ⋆ _) mx)
    rw [BitVec.add_assoc, show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl]; fperm hc
  have h2 := wsMem_to_region 3 p emp mx (by decide) h1; rwa [sep_emp] at h2

private theorem verify_affDet (p : BitVec 64) (x y : Nat) (mx1 mx2 : Mem 64)
    (h1 : affMem p x y mx1) (h2 : affMem p x y mx2) : mx1 = mx2 := by
  obtain ⟨a1, b1, hu1, _, ⟨x1, hx1L, hx1V, _, hax1⟩, ⟨y1, hy1L, hy1V, _, hay1⟩⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ⟨x2, hx2L, hx2V, _, hax2⟩, ⟨y2, hy2L, hy2V, _, hay2⟩⟩ := sep_iff.mp h2
  have hbx : bytes64 x1 = bytes64 x2 :=
    (ecdsa_bytes64_eq_iff_limbsVal_eq hx1L hx2L).mpr (hx1V.trans hx2V.symm)
  have hby : bytes64 y1 = bytes64 y2 :=
    (ecdsa_bytes64_eq_iff_limbsVal_eq hy1L hy2L).mpr (hy1V.trans hy2V.symm)
  have haEq : a1 = a2 := by
    have ha1 := array64_to_bytes_sep (by rw [hx1L]; decide) (by rw [sep_emp]; exact hax1)
    have ha2 := array64_to_bytes_sep (by rw [hx2L]; decide) (by rw [sep_emp]; exact hax2)
    rw [sep_emp] at ha1 ha2; rw [← ha1, ← ha2, hbx]
  have hbEq : b1 = b2 := by
    have hb1 := array64_to_bytes_sep (by rw [hy1L]; decide) (by rw [sep_emp]; exact hay1)
    have hb2 := array64_to_bytes_sep (by rw [hy2L]; decide) (by rw [sep_emp]; exact hay2)
    rw [sep_emp] at hb1 hb2; rw [← hb1, ← hb2, hby]
  rw [← hu1, ← hu2, haEq, hbEq]

private theorem verify_jacDet (p : BitVec 64) (P : JacPt) (mx1 mx2 : Mem 64)
    (h1 : jacMem p P mx1) (h2 : jacMem p P mx2) : mx1 = mx2 := by
  have hFeDet : ∀ (q : BitVec 64) (v : Nat) ma mb, feMem q v ma → feMem q v mb → ma = mb := by
    rintro q v ma mb ⟨x1, hx1L, hx1V, _, hax1⟩ ⟨x2, hx2L, hx2V, _, hax2⟩
    have hb := (ecdsa_bytes64_eq_iff_limbsVal_eq hx1L hx2L).mpr (hx1V.trans hx2V.symm)
    have ha1 := array64_to_bytes_sep (by rw [hx1L]; decide) (by rw [sep_emp]; exact hax1)
    have ha2 := array64_to_bytes_sep (by rw [hx2L]; decide) (by rw [sep_emp]; exact hax2)
    rw [sep_emp] at ha1 ha2; rw [← ha1, ← ha2, hb]
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  obtain ⟨c1, d1, huc1, _, hc1, hd1⟩ := sep_iff.mp ha1
  obtain ⟨c2, d2, huc2, _, hc2, hd2⟩ := sep_iff.mp ha2
  rw [← hu1, ← hu2, ← huc1, ← huc2, hFeDet _ _ c1 c2 hc1 hc2,
    hFeDet _ _ d1 d2 hd1 hd2, hFeDet _ _ b1 b2 hb1 hb2]

private theorem verify_disj_keep2 {ro : RoState} {A1 A2 : Mem 64 → Prop} {p1 p2 : BitVec 64}
    {n1 n2 : Nat} {mF ma mb : Mem 64} (hdma : ma.inter ro.mem = ∅)
    (hA1 : ∀ mx, A1 mx → region p1 n1 mx) (hA2 : ∀ mx, A2 mx → region p2 n2 mx)
    (hma : (region p1 n1 ⋆ region p2 n2 ⋆ Eq mF) ma) (hmb : (A1 ⋆ A2 ⋆ Eq mF) mb) :
    mb.inter ro.mem = ∅ := by
  obtain ⟨bs1a, h1a, hma1⟩ := sep_region_to_bytes (by fperm hma : (region p1 n1 ⋆ _) ma)
  obtain ⟨bs2a, h2a, hma2⟩ := sep_region_to_bytes (by fperm hma1 : (region p2 n2 ⋆ _) ma)
  have hmbR : (region p1 n1 ⋆ region p2 n2 ⋆ Eq mF) mb := by
    have h1 := sep_mono hA1 (by fperm hmb : (A1 ⋆ _) mb)
    have h2 := sep_mono hA2 (by fperm h1 : (A2 ⋆ _) mb); fperm h2
  obtain ⟨bs1b, h1b, hmb1⟩ := sep_region_to_bytes (by fperm hmbR : (region p1 n1 ⋆ _) mb)
  obtain ⟨bs2b, h2b, hmb2⟩ := sep_region_to_bytes (by fperm hmb1 : (region p2 n2 ⋆ _) mb)
  obtain ⟨a1, k1, hu1, _, ha1, hk1⟩ := sep_iff.mp (by fperm hma2 :
    ((Eq (bs1a.At p1) ⋆ Eq (bs2a.At p2)) ⋆ Eq mF) ma)
  obtain ⟨a2, k2, hu2, _, ha2, hk2⟩ := sep_iff.mp (by fperm hmb2 :
    ((Eq (bs1b.At p1) ⋆ Eq (bs2b.At p2)) ⋆ Eq mF) mb)
  obtain ⟨x1, y1, hux1, _, hx1, hy1⟩ := sep_iff.mp ha1
  obtain ⟨x2, y2, hux2, _, hx2, hy2⟩ := sep_iff.mp ha2
  apply Std.ExtHashMap.ext_getElem?; intro kk
  have hn : (ma.inter ro.mem)[kk]? = none := by rw [hdma]; simp
  by_cases hkr : kk ∈ ro.mem
  · simp [Std.ExtHashMap.getElem?_inter, hkr] at hn ⊢
    intro hkb; rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkb
    apply hn; rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases hkb with hka | hkk
    · left
      rw [← hux2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hka
      rw [← hux1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
      rcases hka with h1 | h2
      · left; rw [← hx2] at h1; rw [← hx1]
        obtain ⟨j, hj, rfl⟩ := (mem_At_iff bs1b p1 kk).mp h1
        exact (mem_At_iff bs1a p1 _).mpr ⟨j, by omega, rfl⟩
      · right; rw [← hy2] at h2; rw [← hy1]
        obtain ⟨j, hj, rfl⟩ := (mem_At_iff bs2b p2 kk).mp h2
        exact (mem_At_iff bs2a p2 _).mpr ⟨j, by omega, rfl⟩
    · exact Or.inr (hk1 ▸ hk2 ▸ hkk)
  · simp [hkr]

private theorem verify_scalarmult_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pOut pSc pPt pWs : BitVec 64} {us : List (BitVec 64)} {uVal px py : Nat}
    {F : Mem 64 → Prop} {mx : Mem 64}
    (hSm : Γ.Has "p256_scalarmult_checked" p256ScalarmultCheckedSpec)
    (huL : us.length = 4) (huV : limbsVal us = uVal)
    (hmx : (region pOut 64 ⋆ region pWs 704 ⋆ array64 pSc us ⋆ affMem pPt px py ⋆ F) mx)
    (hdmx : mx.inter ro.mem = ∅) :
    ∃ Pq E, Γ "p256_scalarmult_checked" [i64, i64, i64, i64] [i64]
        (pOut, pSc, pPt, pWs, ()) mx Pq E ∧
      (∀ r m', Pq r m' →
        let P := jacScalarMul uVal (JacPt.ofAff (.pt px py))
        ∃ rx ry : Nat,
          rx = (if P.Z ≠ 0 then (p256ScalarMul uVal px py).1 else 0) ∧
          ry = (if P.Z ≠ 0 then (p256ScalarMul uVal px py).2 else 0) ∧
          r.1 = (if P.Z ≠ 0 then 1#64 else 0#64) ∧
          (affMem pOut rx ry ⋆ wsMem 22 pWs ⋆ array64 pSc us ⋆ affMem pPt px py ⋆ F) m' ∧
          m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  let P := jacScalarMul uVal (JacPt.ofAff (.pt px py))
  let rx := if P.Z ≠ 0 then (p256ScalarMul uVal px py).1 else 0
  let ry := if P.Z ≠ 0 then (p256ScalarMul uVal px py).2 else 0
  let nzBv : BitVec 64 := if P.Z ≠ 0 then 1#64 else 0#64
  obtain ⟨mKeep, hmKEq, hmKP⟩ := sep_exists_split (by fperm hmx :
    ((array64 pSc us ⋆ affMem pPt px py ⋆ F) ⋆ (region pOut 64 ⋆ region pWs 704)) mx)
  obtain ⟨mSub1, hmS1Eq, hmS1P⟩ := sep_exists_split (by fperm hmKP :
    ((affMem pPt px py ⋆ F) ⋆ array64 pSc us) mKeep)
  obtain ⟨mSub2, hmS2Eq, _⟩ := sep_exists_split (by fperm hmS1P : (F ⋆ affMem pPt px py) mSub1)
  have hRecKeep : ∀ my, (array64 pSc us ⋆ affMem pPt px py ⋆ Eq mSub2) my → Eq mKeep my := by
    intro my hmy
    have h1 : (array64 pSc us ⋆ Eq mSub1) my := by
      have hf : ∀ m', (affMem pPt px py ⋆ Eq mSub2) m' → Eq mSub1 m' := fun m' hm' => by
        obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp (by fperm hmS2Eq : (affMem pPt px py ⋆
          Eq mSub2) mSub1)
        obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hm'
        exact show mSub1 = m' by rw [← hu1, ← hu2, verify_affDet pPt px py a1 a2 ha1 ha2, ← hb1,
          ← hb2]
      have h := sep_mono hf (by fperm hmy : ((affMem pPt px py ⋆ Eq mSub2) ⋆ array64 pSc us) my)
      fperm h
    exact sep_array64_eq_det (by rw [huL]; decide) (by fperm hmS1Eq) h1
  have hmSm : (affAny pOut ⋆ array64 pSc us ⋆ affMem pPt px py ⋆ wsMem 22 pWs ⋆ Eq mSub2) mx := by
    have h1 := sep_subst_eq_l hmS1Eq hmS2Eq
    have h2 := sep_subst_eq_l hmKEq h1
    have h3 := region_to_wsMem 22 pWs _ mx (by decide) (by fperm h2 : (region pWs 704 ⋆ _) mx)
    have h4 := verify_reg_to_affAny pOut _ mx (by fperm h3 : (region pOut 64 ⋆ _) mx)
    fperm h4
  refine ⟨fun r m' => ∃ rx' ry' : Nat, rx' = rx ∧ ry' = ry ∧ r.1 = nzBv ∧
      (affMem pOut rx' ry' ⋆ wsMem 22 pWs ⋆ array64 pSc us ⋆ affMem pPt px py ⋆ F) m' ∧
      m'.inter ro.mem = ∅, X',
    hSm _ _ _ _ ⟨us, px, py, Eq mSub2, huL, hmSm, fun m' hm' => by
      rw [huV] at hm'
      have hK : (affMem pOut rx ry ⋆ wsMem 22 pWs ⋆ Eq mKeep) m' := by
        have h := sep_mono hRecKeep (by fperm hm' : ((array64 pSc us ⋆ affMem pPt px py ⋆
          Eq mSub2) ⋆ _) m')
        fperm h
      have hd' := verify_disj_keep2 hdmx (verify_affMem_to_reg pOut rx ry) (verify_ws22_to_reg pWs)
        (by fperm hmKEq) hK
      have hU := sep_subst_eq_l (by fperm hK : (Eq mKeep ⋆ _) m') hmKP
      exact ⟨rx, ry, rfl, rfl, by dsimp only; rw [huV], by fperm hU, hd'⟩⟩,
    fun _ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem verify_aff_to_jac_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pJac pAff nz : BitVec 64} {rx ry : Nat} {F : Mem 64 → Prop} {mx : Mem 64}
    (hAffJ : Γ.Has "ecdsa_aff_to_jac_mont" (ecdsaAffToJacMontSpec ro)) (hRo : EcdsaRoOk ro)
    (hmx : (region pJac 96 ⋆ affMem pAff rx ry ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_aff_to_jac_mont" [i64, i64, i64] [] (pJac, pAff, nz, ()) mx P E ∧
      (∀ r m', P r m' → ∃ J : JacPt,
        J = (if nz = 0#64 then JacPt.inf else jacToMont ⟨rx, ry, 1⟩) ∧
        (jacMem pJac J ⋆ affMem pAff rx ry ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  let J : JacPt := if nz = 0#64 then JacPt.inf else jacToMont ⟨rx, ry, 1⟩
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((affMem pAff rx ry ⋆ F) ⋆
    region pJac 96) mx)
  obtain ⟨mSub, hmSubEq, _⟩ := sep_exists_split (by fperm hmFP : (F ⋆ affMem pAff rx ry) mF)
  have hmA : (region pJac 96 ⋆ EcdsaAffMem pAff rx ry ⋆ Eq mSub) mx := by
    rw [← affMem_eq_ecdsaAffMem]; have h := sep_subst_eq_l hmFEq hmSubEq; fperm h
  refine ⟨fun _ m' => ∃ J' : JacPt, J' = J ∧ (jacMem pJac J' ⋆ affMem pAff rx ry ⋆ F) m' ∧
      m'.inter ro.mem = ∅, X',
    hAffJ _ _ _ _ ⟨hRo, hdmx, rx, ry, Eq mSub, hmA, fun m' hm' => by
      rw [← affMem_eq_ecdsaAffMem, ← jacMem_eq_ecdsaJacMem] at hm'
      have hEqF : ∀ my, (affMem pAff rx ry ⋆ Eq mSub) my → Eq mF my := fun my hmy => by
        obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp (by fperm hmSubEq : (affMem pAff rx ry ⋆
          Eq mSub) mF)
        obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hmy
        exact show mF = my by rw [← hu1, ← hu2, verify_affDet pAff rx ry a1 a2 ha1 ha2, ← hb1,
          ← hb2]
      have hm'F : (jacMem pJac J ⋆ Eq mF) m' := by
        have h := sep_mono hEqF (by fperm hm' : ((affMem pAff rx ry ⋆ Eq mSub) ⋆ jacMem pJac J) m')
        fperm h
      obtain ⟨bs0, hbs0L, hmAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pJac 96 ⋆
        Eq mF) mx)
      obtain ⟨bs1, hbs1L, hm'At⟩ :=
        sep_region_to_bytes (sep_mono (verify_jacMem_to_reg pJac J) hm'F)
      have hd' := sep_inter_empty_replace (by omega) hdmx hmAt hm'At
      have hm'U := sep_subst_eq_l (by fperm hm'F : (Eq mF ⋆ jacMem pJac J) m') hmFP
      exact ⟨J, rfl, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem verify_point_add_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pSumJ p1Jac p2Jac pWs : BitVec 64} {J1 J2 : JacPt} {F : Mem 64 → Prop} {mx : Mem 64}
    (hAdd : Γ.Has "p256_point_add" p256PointAddSpec)
    (hmx : (region pSumJ 96 ⋆ wsMem 22 pWs ⋆ jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆ F) mx)
    (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "p256_point_add" [i64, i64, i64, i64] [] (pSumJ, p1Jac, p2Jac, pWs, ()) mx P E ∧
      (∀ r m', P r m' → ∃ sumM : JacPt, sumM = jacAddMont J1 J2 ∧
        (jacMem pSumJ sumM ⋆ wsMem 22 pWs ⋆ jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆ F) m' ∧
        m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  let sumM := jacAddMont J1 J2
  have hmRegWs : (region pSumJ 96 ⋆ region pWs 704 ⋆
      (jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆ F)) mx := by
    have h := wsMem_to_region 22 pWs _ mx (by decide) (by fperm hmx : (wsMem 22 pWs ⋆ _) mx)
    fperm h
  obtain ⟨mKeep, hmKEq, hmKP⟩ := sep_exists_split (by fperm hmRegWs :
    ((jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆ F) ⋆ (region pSumJ 96 ⋆ region pWs 704)) mx)
  obtain ⟨mSub1, hmS1Eq, hmS1P⟩ := sep_exists_split (by fperm hmKP :
    ((jacMem p2Jac J2 ⋆ F) ⋆ jacMem p1Jac J1) mKeep)
  obtain ⟨mSub2, hmS2Eq, _⟩ := sep_exists_split (by fperm hmS1P : (F ⋆ jacMem p2Jac J2) mSub1)
  have hRecKeep : ∀ my, (jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆ Eq mSub2) my → Eq mKeep my := by
    intro my hmy
    have h1 : (jacMem p1Jac J1 ⋆ Eq mSub1) my := by
      have hf : ∀ m', (jacMem p2Jac J2 ⋆ Eq mSub2) m' → Eq mSub1 m' := fun m' hm' => by
        obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp (by fperm hmS2Eq : (jacMem p2Jac J2 ⋆
          Eq mSub2) mSub1)
        obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hm'
        exact show mSub1 = m' by rw [← hu1, ← hu2, verify_jacDet p2Jac J2 a1 a2 ha1 ha2, ← hb1,
          ← hb2]
      have h := sep_mono hf (by fperm hmy : ((jacMem p2Jac J2 ⋆ Eq mSub2) ⋆ jacMem p1Jac J1) my)
      fperm h
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp (by fperm hmS1Eq : (jacMem p1Jac J1 ⋆
      Eq mSub1) mKeep)
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h1
    exact show mKeep = my by rw [← hu1, ← hu2, verify_jacDet p1Jac J1 a1 a2 ha1 ha2, ← hb1, ← hb2]
  have hmAdd : (jacAny pSumJ ⋆ jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆ wsMem 12 pWs ⋆
      (wsMem 10 (pWs + 384#64) ⋆ Eq mSub2)) mx := by
    have h1 := sep_subst_eq_l hmS1Eq hmS2Eq
    have h2 := sep_subst_eq_l hmKEq h1
    have h3 := region_to_wsMem 22 pWs _ mx (by decide) (by fperm h2 : (region pWs 704 ⋆ _) mx)
    have h4 := region_to_wsMem 3 pSumJ _ mx (by decide) (by fperm h3 : (region pSumJ 96 ⋆ _) mx)
    rw [show wsMem 22 pWs = (wsMem 12 pWs ⋆ wsMem 10 (pWs + 384#64)) from wsMem_add 12 10 pWs] at h4
    have hws3 : wsMem 3 pSumJ = jacAny pSumJ := by
      funext my; simp only [wsMem, jacAny, sep_emp, BitVec.add_assoc,
        show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    rw [hws3] at h4; fperm h4
  refine ⟨fun _ m' => ∃ s' : JacPt, s' = sumM ∧
      (jacMem pSumJ s' ⋆ wsMem 22 pWs ⋆ jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆ F) m' ∧
      m'.inter ro.mem = ∅, X',
    hAdd _ _ _ _ (Or.inl ⟨J1, J2, wsMem 10 (pWs + 384#64) ⋆ Eq mSub2, hmAdd, fun m' hm' => by
      have hK : (jacMem pSumJ sumM ⋆ wsMem 22 pWs ⋆ Eq mKeep) m' := by
        have h1 : (wsMem 22 pWs ⋆ jacMem pSumJ sumM ⋆ jacMem p1Jac J1 ⋆
            jacMem p2Jac J2 ⋆ Eq mSub2) m' := by
          rw [show wsMem 22 pWs = (wsMem 12 pWs ⋆ wsMem 10 (pWs + 384#64)) from wsMem_add 12 10 pWs]
          fperm hm'
        have h2 := sep_mono hRecKeep (by fperm h1 :
          ((jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆ Eq mSub2) ⋆ (jacMem pSumJ sumM ⋆ wsMem 22 pWs)) m')
        fperm h2
      have hd' := verify_disj_keep2 hdmx (verify_jacMem_to_reg pSumJ sumM) (verify_ws22_to_reg pWs)
        (by fperm hmKEq) hK
      have hU := sep_subst_eq_l (by fperm hK : (Eq mKeep ⋆ _) m') hmKP
      exact ⟨sumM, rfl, by fperm hU, hd'⟩⟩),
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem verify_reclaim_all20 {pSumJ p2Jac p1Jac p2Aff p1Aff pWs pQle pGle pU2Le pU1Le
    pEle pOne pU2_4 pU1_4 pSinv pE4 pS4 pR4 pSle pRle : BitVec 64}
    {sumM J1 J2 : JacPt} {rx1 ry1 rx2 ry2 qx qy : Nat}
    {u1s u2s eLs0 one4 si2 e4s s4s r4s sLs rLs : List (BitVec 64)} {M : Mem 64 →
      Prop} {m44 : Mem 64}
    (hu2L : u2s.length = 4) (hu1L : u1s.length = 4) (heLs0L : eLs0.length = 4)
    (honeL : one4.length = 4) (hsi2L : si2.length = 4) (he4sL : e4s.length = 4)
    (hs4sL : s4s.length = 4) (hr4sL : r4s.length = 4) (hsLsL : sLs.length = 4) (hrLsL : rLs.length =
      4)
    (hm44 : (jacMem pSumJ sumM ⋆ wsMem 22 pWs ⋆ jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆
        affMem p2Aff rx2 ry2 ⋆ affMem p1Aff rx1 ry1 ⋆ affMem pGle Gx Gy ⋆ array64 pU1Le u1s ⋆
        array64 pU2Le u2s ⋆ affMem pQle qx qy ⋆ array64 pRle rLs ⋆ array64 pSle sLs ⋆
        array64 pR4 r4s ⋆ array64 pS4 s4s ⋆ array64 pE4 e4s ⋆ array64 pSinv si2 ⋆
        array64 pU1_4 u1s ⋆ array64 pU2_4 u2s ⋆ array64 pOne one4 ⋆ array64 pEle eLs0 ⋆ M) m44) :
    ((region pSle 32 ⋆ region pRle 32 ⋆ M) ⋆ region pR4 32 ⋆ region pS4 32 ⋆ region pE4 32 ⋆
      region pSinv 32 ⋆ region pU1_4 32 ⋆ region pU2_4 32 ⋆ region pOne 32 ⋆ region pEle 32 ⋆
      region pU1Le 32 ⋆ region pU2Le 32 ⋆ region pGle 64 ⋆ region pQle 64 ⋆ region pWs 704 ⋆
      region p1Aff 64 ⋆ region p2Aff 64 ⋆ region p1Jac 96 ⋆ region p2Jac 96 ⋆
      region pSumJ 96) m44 := by
  have h1 := sep_mono (verify_jacMem_to_reg pSumJ sumM) (by fperm hm44 : (jacMem pSumJ sumM ⋆
    _) m44)
  have h2 := sep_mono (verify_jacMem_to_reg p2Jac J2) (by fperm h1 : (jacMem p2Jac J2 ⋆ _) m44)
  have h3 := sep_mono (verify_jacMem_to_reg p1Jac J1) (by fperm h2 : (jacMem p1Jac J1 ⋆ _) m44)
  have h4 := sep_mono (verify_affMem_to_reg p2Aff rx2 ry2) (by fperm h3 : (affMem p2Aff rx2 ry2 ⋆
    _) m44)
  have h5 := sep_mono (verify_affMem_to_reg p1Aff rx1 ry1) (by fperm h4 : (affMem p1Aff rx1 ry1 ⋆
    _) m44)
  have h6 := sep_mono (verify_ws22_to_reg pWs) (by fperm h5 : (wsMem 22 pWs ⋆ _) m44)
  have h7 := sep_mono (verify_affMem_to_reg pQle qx qy) (by fperm h6 : (affMem pQle qx qy ⋆ _) m44)
  have h8 := sep_mono (verify_affMem_to_reg pGle Gx Gy) (by fperm h7 : (affMem pGle Gx Gy ⋆ _) m44)
  have h9 := array64_to_region_sep (xs :=
    u2s) (by rw [hu2L]) (by decide) (by fperm h8 : (array64 pU2Le u2s ⋆ _) m44)
  have h10 := array64_to_region_sep (xs :=
    u1s) (by rw [hu1L]) (by decide) (by fperm h9 : (array64 pU1Le u1s ⋆ _) m44)
  have h11 := array64_to_region_sep (xs :=
    eLs0) (by rw [heLs0L]) (by decide) (by fperm h10 : (array64 pEle eLs0 ⋆ _) m44)
  have h12 := array64_to_region_sep (xs :=
    one4) (by rw [honeL]) (by decide) (by fperm h11 : (array64 pOne one4 ⋆ _) m44)
  have h13 := array64_to_region_sep (xs :=
    u2s) (by rw [hu2L]) (by decide) (by fperm h12 : (array64 pU2_4 u2s ⋆ _) m44)
  have h14 := array64_to_region_sep (xs :=
    u1s) (by rw [hu1L]) (by decide) (by fperm h13 : (array64 pU1_4 u1s ⋆ _) m44)
  have h15 := array64_to_region_sep (xs :=
    si2) (by rw [hsi2L]) (by decide) (by fperm h14 : (array64 pSinv si2 ⋆ _) m44)
  have h16 := array64_to_region_sep (xs :=
    e4s) (by rw [he4sL]) (by decide) (by fperm h15 : (array64 pE4 e4s ⋆ _) m44)
  have h17 := array64_to_region_sep (xs :=
    s4s) (by rw [hs4sL]) (by decide) (by fperm h16 : (array64 pS4 s4s ⋆ _) m44)
  have h18 := array64_to_region_sep (xs :=
    r4s) (by rw [hr4sL]) (by decide) (by fperm h17 : (array64 pR4 r4s ⋆ _) m44)
  have h19 := array64_to_region_sep (xs :=
    sLs) (by rw [hsLsL]) (by decide) (by fperm h18 : (array64 pSle sLs ⋆ _) m44)
  have h20 := array64_to_region_sep (xs :=
    rLs) (by rw [hrLsL]) (by decide) (by fperm h19 : (array64 pRle rLs ⋆ _) m44)
  fperm h20

private theorem verify_ord_mul_inv_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pDst pA pB : BitVec 64} {as bs : List (BitVec 64)} {aVal sVal : Nat}
    {F : Mem 64 → Prop} {mx : Mem 64}
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro)) (hRo : EcdsaRoOk ro)
    (haL : as.length = 4) (hbL : bs.length = 4)
    (haV : limbsVal as = aVal) (hbV : limbsVal bs = ordFromMont (ordMontInvChain sVal))
    (hbLt : limbsVal bs < n256)
    (hmx : (region pDst 32 ⋆ array64 pA as ⋆ array64 pB bs ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_mul_mont" [i64, i64, i64] [] (pDst, pA, pB, ()) mx P E ∧
      (∀ r m', P r m' → ∃ us : List (BitVec 64), us.length = 4 ∧
        limbsVal us = ordMul aVal (ordInvChain sVal) ∧
        (array64 pDst us ⋆ array64 pA as ⋆ array64 pB bs ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((array64 pA as ⋆ array64 pB bs ⋆
    F) ⋆ region pDst 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pDst 32 ⋆ Eq mF) mx)
  have hbrA : BytesReadable ro mx pA (bytes64 as) :=
    Or.inl ⟨_, array64_to_bytes_sep (by rw [haL]; decide) (by fperm hmx : (array64 pA as ⋆ _) mx)⟩
  have hbrB : BytesReadable ro mx pB (bytes64 bs) :=
    Or.inl ⟨_, array64_to_bytes_sep (by rw [hbL]; decide) (by fperm hmx : (array64 pB bs ⋆ _) mx)⟩
  refine ⟨fun _ m' => ∃ us : List (BitVec 64), us.length = 4 ∧
      limbsVal us = ordMul aVal (ordInvChain sVal) ∧
      (array64 pDst us ⋆ array64 pA as ⋆ array64 pB bs ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hMul _ _ _ _ ⟨hRo, hdmx, as, bs, Eq mF, haL, hbL, by fperm hmFEq, hbrA, hbrB,
      fun us m' huL _ huV hm' => by
        have hd' := sep_inter_empty_replace (by rw [hbs0L, bytes64_length, huL]) hdmx
          hmxAt (array64_to_bytes_sep (xs := us) (by rw [huL]; decide) hm')
        obtain ⟨hv, _⟩ := huV hbLt
        rw [haV, hbV, ordMontMul_inv_cancel, ← ordInvChain_eq_ordInv] at hv
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 pDst us) m') hmFP
        exact ⟨us, huL, hv, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem verify_ro_fe_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pDst pSrc : BitVec 64} {v : Nat} {F R_ro : Mem 64 → Prop} {mx : Mem 64}
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro))
    (hvLt : v < p256) (hdecV : littleEndian (decodeBytesAux v 32) = v)
    (hro : (Eq ((decodeBytesAux v 32).At pSrc) ⋆ R_ro) ro.mem)
    (hmx : (region pDst 32 ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_u64x4_to_u8" [i64, i64] [] (pDst, pSrc, ()) mx P E ∧
      (∀ r m', P r m' → (feMem pDst v ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  let ls := FiatCrypto.Kit.decodeLimbs64 4 (decodeBytesAux v 32)
  have hl : ls.length = 4 := FiatCrypto.Kit.decodeLimbs64_length 4 _
  have hb : bytes64 ls = decodeBytesAux v 32 :=
    FiatCrypto.Kit.bytes64_decodeLimbs64 4 _ (by rw [decodeBytesAux_length])
  have hv : limbsVal ls = v := by rw [← ecdsa_littleEndian_bytes64, hb]; exact hdecV
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : (F ⋆ region pDst 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pDst 32 ⋆ Eq mF) mx)
  refine ⟨fun _ m' => (feMem pDst v ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hToU8 _ _ _ _ ⟨ls, Eq mF, hl, by fperm hmFEq, Or.inr ⟨hdmx, R_ro, by rw [hb]; exact hro⟩,
      fun m' hm' => by
        have hd' := sep_inter_empty_replace (by rw [hbs0L, bytes64_length, hl]) hdmx hmxAt hm'
        have hA := bytes_to_array64_sep (by rw [hl]; decide) hm'
        have hFe : (feMem pDst v ⋆ Eq mF) m' := sep_mono (fun _ h => ⟨ls, hl, hv, hvLt, h⟩) hA
        have hU := sep_subst_eq_l (by fperm hFe : (Eq mF ⋆ feMem pDst v) m') hmFP
        exact ⟨by fperm hU, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem verify_decode_pub_bounds {pubBs : List UInt8} {qx qy : Nat}
    (hdec : ecdsaP256DecodePubSec1 pubBs = some (qx, qy)) :
    qx = ecdsaBeToNat ((pubBs.drop 1).take 32) ∧ qy = ecdsaBeToNat (pubBs.drop 33) ∧
      qx < p256 ∧ qy < p256 := by
  unfold ecdsaP256DecodePubSec1 at hdec
  split at hdec
  · dsimp only at hdec
    split at hdec
    · rename_i hon
      injection hdec with hp; injection hp with h1 h2
      unfold ecdsaP256OnCurveB at hon
      have hon' := of_decide_eq_true hon
      exact ⟨h1.symm, h2.symm, h1 ▸ hon'.1, h2 ▸ hon'.2.1⟩
    · simp at hdec
  · simp at hdec

private theorem verify_ord_reduce_step {ro : RoState} {Γ : Env} {X' : XPost}
    {p : BitVec 64} {xs0 : List (BitVec 64)} {digBs : List UInt8} {F : Mem 64 → Prop} {mx : Mem 64}
    (hRed : Γ.Has "ecdsa_ord_reduce_once" (ecdsaOrdReduceOnceSpec ro)) (hRo : EcdsaRoOk ro)
    (hdigL : digBs.length = 32) (hxs0L : xs0.length = 4) (hxs0V : limbsVal xs0 = ecdsaBeToNat digBs)
    (hmx : (array64 p xs0 ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_reduce_once" [i64, i64] [] (p, p, ()) mx P E ∧
      (∀ r m', P r m' → ∃ xs : List (BitVec 64), xs.length = 4 ∧
        limbsVal xs = digestToScalarP256 digBs ∧ limbsVal xs < n256 ∧
        (array64 p xs ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : (F ⋆ array64 p xs0) mx)
  have hmxAt := array64_to_bytes_sep (xs := xs0) (by rw [hxs0L]; decide) (by fperm hmFEq)
  have heValEq : ecdsaBeToNat digBs % n256 = digestToScalarP256 digBs := by
    unfold digestToScalarP256; rw [List.take_of_length_le (by omega)]
  refine ⟨fun _ m' => ∃ xs : List (BitVec 64), xs.length = 4 ∧
      limbsVal xs = digestToScalarP256 digBs ∧ limbsVal xs < n256 ∧
      (array64 p xs ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hRed _ _ _ _ ⟨hRo, hdmx, xs0, Eq mF, hxs0L,
      array64_to_region_sep (xs := xs0) (by rw [hxs0L]) (by decide) (by fperm hmFEq),
      Or.inl ⟨Eq mF, hmxAt⟩, fun xs m' hxsL _ hxsV hxsLt hm' => by
        have hd' := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hxs0L, hxsL])
          hdmx hmxAt (array64_to_bytes_sep (xs := xs) (by rw [hxsL]; decide) hm')
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 p xs) m') hmFP
        rw [hxs0V, heValEq] at hxsV; exact ⟨xs, hxsL, hxsV, hxsLt, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem verify_ord_inv_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pDst pSrc : BitVec 64} {s4s : List (BitVec 64)} {sVal : Nat} {F : Mem 64 → Prop} {mx : Mem 64}
    (hInv : Γ.Has "ecdsa_ord_inv0_mont" (ecdsaOrdInv0MontSpec ro)) (hRo : EcdsaRoOk ro)
    (hsL : s4s.length = 4) (hsV : limbsVal s4s = sVal) (hsLt : sVal < n256)
    (hmx : (region pDst 32 ⋆ array64 pSrc s4s ⋆ F) mx) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_inv0_mont" [i64, i64] [] (pDst, pSrc, ()) mx P E ∧
      (∀ r m', P r m' → ∃ si1 : List (BitVec 64), si1.length = 4 ∧
        limbsVal si1 = ordMontInvChain sVal ∧ limbsVal si1 < n256 ∧
        (array64 pDst si1 ⋆ array64 pSrc s4s ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((array64 pSrc s4s ⋆ F) ⋆
    region pDst 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pDst 32 ⋆ Eq mF) mx)
  have hbr : BytesReadable ro mx pSrc (bytes64 s4s) :=
    Or.inl ⟨_, array64_to_bytes_sep (by rw [hsL]; decide) (by fperm hmx : (array64 pSrc s4s ⋆
      _) mx)⟩
  refine ⟨fun _ m' => ∃ si1 : List (BitVec 64), si1.length = 4 ∧
      limbsVal si1 = ordMontInvChain sVal ∧ limbsVal si1 < n256 ∧
      (array64 pDst si1 ⋆ array64 pSrc s4s ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hInv _ _ _ _ ⟨hRo, hdmx, s4s, Eq mF, hsL, by fperm hmFEq, hbr,
      fun si1 m' hsi1L hsi1V hm' => by
        have hd' := sep_inter_empty_replace (by rw [hbs0L, bytes64_length, hsi1L]) hdmx
          hmxAt (array64_to_bytes_sep (xs := si1) (by rw [hsi1L]; decide) hm')
        obtain ⟨hv, hlt⟩ := hsi1V (by rw [hsV]; exact hsLt)
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 pDst si1) m') hmFP
        rw [hsV] at hv; exact ⟨si1, hsi1L, hv, hlt, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem verify_ord_from_mont_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pSinv pOne : BitVec 64} {si1 : List (BitVec 64)} {sVal : Nat} {F : Mem 64 → Prop} {mx : Mem 64}
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro)) (hRo : EcdsaRoOk ro)
    (hsi1L : si1.length = 4) (hsi1V : limbsVal si1 = ordMontInvChain sVal)
    (hmx : (array64 pSinv si1 ⋆ array64 pOne [1#64, 0#64, 0#64, 0#64] ⋆ F) mx)
    (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_ord_mul_mont" [i64, i64, i64] [] (pSinv, pSinv, pOne, ()) mx P E ∧
      (∀ r m', P r m' → ∃ si2 : List (BitVec 64), si2.length = 4 ∧
        limbsVal si2 = ordFromMont (ordMontInvChain sVal) ∧ limbsVal si2 < n256 ∧
        (array64 pSinv si2 ⋆ array64 pOne [1#64, 0#64, 0#64, 0#64] ⋆ F) m' ∧ m'.inter ro.mem = ∅) ∧
      (∀ g cs ys m', E g cs ys m' → X' g cs ys m') := by
  let one4 : List (BitVec 64) := [1#64, 0#64, 0#64, 0#64]
  have honeV : limbsVal one4 = 1 := by decide
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : ((array64 pOne one4 ⋆ F) ⋆
    array64 pSinv si1) mx)
  have hmxAt := array64_to_bytes_sep (xs := si1) (by rw [hsi1L]; decide) (by fperm hmFEq)
  have hbrOne : BytesReadable ro mx pOne (bytes64 one4) :=
    Or.inl ⟨_, array64_to_bytes_sep (by decide) (by fperm hmx : (array64 pOne one4 ⋆ _) mx)⟩
  refine ⟨fun _ m' => ∃ si2 : List (BitVec 64), si2.length = 4 ∧
      limbsVal si2 = ordFromMont (ordMontInvChain sVal) ∧ limbsVal si2 < n256 ∧
      (array64 pSinv si2 ⋆ array64 pOne one4 ⋆ F) m' ∧ m'.inter ro.mem = ∅, X',
    hMul _ _ _ _ ⟨hRo, hdmx, si1, one4, Eq mF, hsi1L, rfl,
      array64_to_region_sep (xs := si1) (by rw [hsi1L]) (by decide) (by fperm hmFEq),
      Or.inl ⟨Eq mF, hmxAt⟩, hbrOne, fun si2 m' hsi2L _ hsi2V hm' => by
        have hd' := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hsi1L, hsi2L])
          hdmx hmxAt (array64_to_bytes_sep (xs := si2) (by rw [hsi2L]; decide) hm')
        obtain ⟨hv, hlt⟩ := hsi2V (by rw [honeV]; decide)
        have hm'U := sep_subst_eq_l (by fperm hm' : (Eq mF ⋆ array64 pSinv si2) m') hmFP
        rw [hsi1V, honeV, ordMontMul_one] at hv; exact ⟨si2, hsi2L, hv, hlt, by fperm hm'U, hd'⟩⟩,
    fun ⟨⟩ _ h => h, fun _ _ _ _ hx => hx⟩

private theorem verify_spec_bridge {pubBs digBs sigBs : List UInt8} {qx qy : Nat}
    (hdigL : digBs.length = 32) (hsigL : sigBs.length = 64)
    (hdec : ecdsaP256DecodePubSec1 pubBs = some (qx, qy))
    (hqxLt : qx < p256) (hqyLt : qy < p256)
    (hrOk : ordScalarValid (ecdsaBeToNat (sigBs.take 32)) = true)
    (hsOk : ordScalarValid (ecdsaBeToNat (sigBs.drop 32)) = true) :
    let rVal := ecdsaBeToNat (sigBs.take 32)
    let sVal := ecdsaBeToNat (sigBs.drop 32)
    let u1 := ordMul (digestToScalarP256 digBs) (ordInvChain sVal)
    let u2 := ordMul rVal (ordInvChain sVal)
    let P1 := jacScalarMul u1 (JacPt.ofAff (.pt Gx Gy))
    let P2 := jacScalarMul u2 (JacPt.ofAff (.pt qx qy))
    let J1 : JacPt := if (if P1.Z ≠ 0 then 1#64 else 0#64) = 0#64 then JacPt.inf
      else jacToMont ⟨if P1.Z ≠ 0 then (p256ScalarMul u1 Gx Gy).1 else 0,
        if P1.Z ≠ 0 then (p256ScalarMul u1 Gx Gy).2 else 0, 1⟩
    let J2 : JacPt := if (if P2.Z ≠ 0 then 1#64 else 0#64) = 0#64 then JacPt.inf
      else jacToMont ⟨if P2.Z ≠ 0 then (p256ScalarMul u2 qx qy).1 else 0,
        if P2.Z ≠ 0 then (p256ScalarMul u2 qx qy).2 else 0, 1⟩
    ecdsaCmpXCoordMont (jacAddMont J1 J2) rVal = ecdsaP256VerifyFixed pubBs digBs sigBs := by
  intro rVal sVal u1 u2 P1 P2 J1 J2
  have hrBounds : 1 ≤ rVal ∧ rVal < n256 := by
    unfold ordScalarValid at hrOk; exact of_decide_eq_true hrOk
  have hJ1Eq : J1 = if P1.Z = 0 then JacPt.inf
      else jacToMont ⟨(p256ScalarMul u1 Gx Gy).1, (p256ScalarMul u1 Gx Gy).2, 1⟩ := by
    dsimp only [J1]; by_cases h0 : P1.Z = 0 <;> simp [h0]
  have hJ2Eq : J2 = if P2.Z = 0 then JacPt.inf
      else jacToMont ⟨(p256ScalarMul u2 qx qy).1, (p256ScalarMul u2 qx qy).2, 1⟩ := by
    dsimp only [J2]; by_cases h0 : P2.Z = 0 <;> simp [h0]
  have hbr := ecdsa_verify_cmp_bridge (u1 := u1) (u2 := u2) (r := rVal)
    hqxLt hqyLt hrBounds.1 hrBounds.2
  dsimp only at hbr
  rw [hJ1Eq, hJ2Eq, hbr]
  unfold ecdsaP256VerifyFixed
  simp only [hdigL, hsigL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hdec]
  simp only [hrOk, hsOk, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem vf_sext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {n w : Nat} {a : Arg Val (.bits n)} {k : Tup Val [.bits w] → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k (BitVec.signExtend w a.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op1 (.sext n w) a) k) m := hk

private theorem vf_mul {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)} {k : Tup Val [.bits n] → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val * b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.mul (.bits n)) a b) k) m := hk

private theorem vf_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)} {k : Tup Val [.bits n] → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.add (.bits n)) a b) k) m := hk

private theorem vf_roAddr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {s : Sym} {p : BitVec 64} {k : BitVec 64 → Expr Val Cont [i32]}
    (ha : ro.addr s = some p) (hk : wpRoInd ro Γ Ψ Q X (k p) m) :
    wpRoInd ro Γ Ψ Q X (.roAddr s k) m := ⟨p, ha, hk⟩

private theorem vf_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {as bs : List Ty} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont [i32]} {P : Post bs} {E : XPost}
    (hc : Γ f as bs (vals args) m P E) (hp : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m')
    (he : ∀ g cs xs m', E g cs xs m' → X g cs xs m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m := ⟨P, E, hc, hp, he⟩

private theorem vf_cmp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {op : CmpOp} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bool] → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k (CmpOp.evalBits op a.val b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.cmp op (.bits n)) a b) k) m := hk

private theorem vf_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {c : Arg Val .bool} {t f : Expr Val Cont [i32]}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X f m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t f) m := ⟨ht, hf⟩

private theorem vf_ret {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i32]}
    (h : Q (vals args) m) : wpRoInd ro Γ Ψ Q X (.ret args) m := h

private theorem vf_jump {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {j : Cont ts} {args : Tup (Arg Val) ts}
    (h : j (vals args) m) : wpRoInd ro Γ Ψ Q X (.jump j args) m := h

private theorem verify_pack_aff_pair {pGle pQle : BitVec 64} {qxBe qyBe : List UInt8}
    {qx qy : Nat} {F : Mem 64 → Prop} {m32 : Mem 64}
    (hqxBeL : qxBe.length = 32) (hqyBeL : qyBe.length = 32)
    (hqxEq : qx = ecdsaBeToNat qxBe) (hqyEq : qy = ecdsaBeToNat qyBe)
    (hqxLt : qx < p256) (hqyLt : qy < p256)
    (hm32 : (feMem pGle Gx ⋆ feMem (pGle + 32#64) Gy ⋆ Eq (qxBe.reverse.At pQle) ⋆
        Eq (qyBe.reverse.At (pQle + 32#64)) ⋆ F) m32) :
    (affMem pGle Gx Gy ⋆ affMem pQle qx qy ⋆ F) m32 := by
  obtain ⟨qxLs, hqxLsL, _, hqxLsV, hm32Qx⟩ := ecdsa_bytes32_to_array64_val
    (by simp [hqxBeL]) (by fperm hm32 : (Eq (qxBe.reverse.At pQle) ⋆ _) m32)
  obtain ⟨qyLs, hqyLsL, _, hqyLsV, hm32Qy⟩ := ecdsa_bytes32_to_array64_val
    (by simp [hqyBeL]) (by fperm hm32Qx : (Eq (qyBe.reverse.At (pQle + 32#64)) ⋆ _) m32)
  rw [ecdsa_littleEndian_reverse_eq_beToNat, ← hqxEq] at hqxLsV
  rw [ecdsa_littleEndian_reverse_eq_beToNat, ← hqyEq] at hqyLsV
  have h1 : (feMem pQle qx ⋆ _) m32 :=
    sep_mono (fun _ h => ⟨qxLs, hqxLsL, hqxLsV, hqxLt, h⟩) (by fperm hm32Qy)
  have h2 : (feMem (pQle + 32#64) qy ⋆ _) m32 :=
    sep_mono (fun _ h => ⟨qyLs, hqyLsL, hqyLsV, hqyLt, h⟩) (by fperm h1)
  unfold affMem; fperm h2

private theorem verify_cmp_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pSumJ pRle : BitVec 64} {sumM : JacPt} {rLs : List (BitVec 64)} {rVal : Nat}
    {F : Mem 64 → Prop} {m44 : Mem 64}
    (hCmp : Γ.Has "ecdsa_p256_cmp_x_coordinate" (ecdsaP256CmpXCoordinateSpec ro)) (hRo : EcdsaRoOk
      ro)
    (hrLsL : rLs.length = 4) (hrLsV : limbsVal rLs = rVal) (hr1 : 1 ≤ rVal) (hrn : rVal < n256)
    (hm44 : (jacMem pSumJ sumM ⋆ array64 pRle rLs ⋆ F) m44) (hd44 : m44.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_p256_cmp_x_coordinate" [i64, i64] [i32] (pSumJ, pRle, ()) m44 P E ∧
      (∀ r m45, P r m45 → r.1 = (if ecdsaCmpXCoordMont sumM rVal then 1#32 else 0#32) ∧ m45 = m44) ∧
      (∀ g cs ys m45, E g cs ys m45 → X' g cs ys m45) := by
  have hm44Cmp : (EcdsaJacMem pSumJ sumM ⋆ array64 pRle rLs ⋆ F) m44 := by
    rw [← jacMem_eq_ecdsaJacMem]; exact hm44
  exact ⟨fun r m45 => r.1 = (if ecdsaCmpXCoordMont sumM rVal then 1#32 else 0#32) ∧ m45 = m44, X',
    hCmp _ _ _ _ ⟨hRo, hd44, sumM, rLs, F, hrLsL, by rw [hrLsV]; exact hr1,
      by rw [hrLsV]; exact hrn, hm44Cmp, by rw [hrLsV]; exact ⟨rfl, rfl⟩⟩,
    fun _ _ h => h, fun _ _ _ _ hx => hx⟩

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_verify_p256_fixed`. -/
public theorem bssl_ecdsa_verify_p256_fixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPubV : Γ.Has "bssl_ecdsa_p256_pubkey_valid" (bsslEcdsaP256PubkeyValidSpec ro))
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hSVal : Γ.Has "p256_scalar_valid" p256ScalarValidSpec)
    (hToU64 : Γ.Has "ecdsa_u8_to_u64x4" (ecdsaU8ToU64x4Spec ro))
    (hRed : Γ.Has "ecdsa_ord_reduce_once" (ecdsaOrdReduceOnceSpec ro))
    (hInv : Γ.Has "ecdsa_ord_inv0_mont" (ecdsaOrdInv0MontSpec ro))
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro))
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro))
    (hSm : Γ.Has "p256_scalarmult_checked" p256ScalarmultCheckedSpec)
    (hAffJ : Γ.Has "ecdsa_aff_to_jac_mont" (ecdsaAffToJacMontSpec ro))
    (hAdd : Γ.Has "p256_point_add" p256PointAddSpec)
    (hCmp : Γ.Has "ecdsa_p256_cmp_x_coordinate" (ecdsaP256CmpXCoordinateSpec ro)) :
    ∀ a m Q X, bsslEcdsaVerifyP256FixedSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_verify_p256_fixed_body a m Q X := by
  rintro ⟨pubPtr, digPtr, sigPtr, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaVerifyP256FixedSpec at hspec; dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_verify_p256_fixed_body
  by_cases hNull : pubPtr = 0#64 ∨ digPtr = 0#64 ∨ sigPtr = 0#64
  · rw [ite_eq_left hNull] at hspec
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
    by_cases hp0 : pubPtr = 0#64
    · subst hp0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
      by_cases hd0 : digPtr = 0#64
      · subst hd0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hd0, fun _ => ?_⟩
        have hs0 : sigPtr = 0#64 := by
          rcases hNull with h | h | h
          · exact absurd h hp0
          · exact absurd h hd0
          · exact h
        subst hs0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hNull] at hspec
    obtain ⟨hRo, hdisj, pubBs, digBs, sigBs, hpubL, hdigL, hsigL, hpubR, hdigR, hsigR, hQ⟩ := hspec
    have hpNe : pubPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hdNe : digPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hsNe : sigPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr h))
    have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    have hse4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
    have hse32 : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
    obtain ⟨pGen, R_gen, hGenAddr, _, hGenMem⟩ := hRo.gen_le
    -- Step null guards and `bssl_ecdsa_p256_pubkey_valid(pubPtr)`
    refine vf_cmp (vf_jnz (fun ht => absurd (beq_iff_eq.mp ht) hpNe) fun _ =>
      vf_cmp (vf_jnz (fun ht => absurd (beq_iff_eq.mp ht) hdNe) fun _ =>
      vf_cmp (vf_jnz (fun ht => absurd (beq_iff_eq.mp ht) hsNe) fun _ => ?_)))
    -- 1. `bssl_ecdsa_p256_pubkey_valid(pubPtr)`
    have hPubPre : bsslEcdsaP256PubkeyValidSpec ro (pubPtr, ()) m
        (fun r m' => r.1 = (if (ecdsaP256DecodePubSec1 pubBs).isSome then 1#32 else 0#32) ∧
          m' = m) X := by
      unfold bsslEcdsaP256PubkeyValidSpec; dsimp only; rw [ite_eq_right hpNe]
      exact ⟨hRo, hdisj, pubBs, hpubL, hpubR, ⟨rfl, rfl⟩⟩
    refine vf_call (P := fun r m' => r.1 =
      (if (ecdsaP256DecodePubSec1 pubBs).isSome then 1#32 else 0#32) ∧
        m' = m) (E := X) (hPubV _ _ _ _ hPubPre) (fun ⟨pv, ⟨⟩⟩ m0 ⟨hpv, hm0⟩ => ?_)
      (fun _ _ _ _ hx => hx)
    subst hpv; rw [hm0]
    refine vf_cmp (vf_jnz (fun hgood => ?_) fun hbadPub => by
      cases hdec : ecdsaP256DecodePubSec1 pubBs with
      | none =>
        have hvf : ecdsaP256VerifyFixed pubBs digBs sigBs = false := by
          unfold ecdsaP256VerifyFixed; simp [hdigL, hsigL, hdec]
        rw [hvf] at hQ; exact vf_ret hQ
      | some _ => rw [hdec] at hbadPub; simp [Arg.val, CmpOp.evalBits] at hbadPub)
    cases hdec : ecdsaP256DecodePubSec1 pubBs with
    | none => rw [hdec] at hgood; simp [Arg.val, CmpOp.evalBits] at hgood
    | some qxy =>
      rcases qxy with ⟨qx, qy⟩
      -- Extract `qx`, `qy` bounds from `hdec`
      obtain ⟨hqxEq, hqyEq, hqxLt, hqyLt⟩ := verify_decode_pub_bounds hdec
      -- 2. Stackalloc `r_le[32]`, `s_le[32]`
      refine wpRoInd_sa_z1 32 3 (H := Eq m) rfl hdisj fun pRle m1 hm1 hd1 dRle hdRle => ?_
      refine wpRoInd_sa_z1 32 3 hm1 hd1 fun pSle m2 hm2 hd2 dSle hdSle => ?_
      let X2 : XPost := fun g cs xs mo => ((X g cs xs ⋆ region pRle 32) ⋆ region pSle 32) mo
      have hRet2 : ∀ (rc : BitVec 32) mf, (region pSle 32 ⋆ region pRle 32 ⋆ Eq m) mf →
          Q (rc, ()) m → dSle (rc, ()) mf := fun rc mf hmf hq =>
        hdSle (rc, ()) mf (region pRle 32 ⋆ Eq m) (by fperm hmf) fun mA hmA =>
          vf_jump (hdRle (rc, ()) mA (Eq m) (by fperm hmA) fun mB hmB => by subst hmB; exact hq)
      let rBe := sigBs.take 32; let sBe := sigBs.drop 32
      have hrBeL : rBe.length = 32 := by simp [rBe, hsigL]
      have hsBeL : sBe.length = 32 := by simp [sBe, hsigL]
      have hrRead : EcdsaRamReadable m sigPtr rBe := by
        have h := ecdsaRamReadable_slice hsigR (off := 0) (len := 32) (by omega) (by omega)
        simpa [rBe] using h
      have hsRead : EcdsaRamReadable m (sigPtr + 32#64) sBe := by
        have h := ecdsaRamReadable_slice hsigR (off := 32) (len := 32) (by omega) (by omega)
        rw [List.take_of_length_le (by simp [hsigL])] at h; exact h
      -- `p256_be32_swap(pRle, sigPtr)`
      obtain ⟨P1, E1, hC1, hP1, hE1⟩ := ecdsa_be32_swap_step (ro := ro) (X := X2) hSwap hrBeL hrRead
        (by fperm hm2 : (region pRle 32 ⋆ region pSle 32 ⋆ Eq m) m2) hd2
      refine vf_sext (vf_add (vf_call (P := P1) (E := E1)
        (by dsimp only [vals, Arg.val]; rw [hse0, BitVec.add_zero]; exact hC1)
        (fun ⟨⟩ m3 hm3' => ?_) hE1))
      obtain ⟨hm3, hd3⟩ := hP1 () m3 hm3'
      -- `p256_be32_swap(pSle, sigPtr + 32)`
      obtain ⟨P2, E2, hC2, hP2, hE2⟩ := ecdsa_be32_swap_step (ro := ro) (X := X2) hSwap hsBeL hsRead
        (by fperm hm3 : (region pSle 32 ⋆ Eq (rBe.reverse.At pRle) ⋆ Eq m) m3) hd3
      refine vf_sext (vf_add (vf_add (vf_call (P := P2) (E := E2)
        (by dsimp only [vals, Arg.val]; rw [hse0, BitVec.add_zero]; exact hC2)
        (fun ⟨⟩ m4 hm4' => ?_) hE2)))
      obtain ⟨hm4, hd4⟩ := hP2 () m4 hm4'
      -- `p256_scalar_valid(pRle)` & `p256_scalar_valid(pSle)`
      obtain ⟨rLs, hrLsL, _, hrLsV, hm4R⟩ := ecdsa_bytes32_to_array64_val
        (by simp [hrBeL]) (by fperm hm4 : (Eq (rBe.reverse.At pRle) ⋆ _) m4)
      obtain ⟨sLs, hsLsL, _, hsLsV, hm4RS⟩ := ecdsa_bytes32_to_array64_val
        (by simp [hsBeL]) (by fperm hm4R : (Eq (sBe.reverse.At pSle) ⋆ _) m4)
      rw [ecdsa_littleEndian_reverse_eq_beToNat] at hrLsV hsLsV
      have hm4Back : (region pSle 32 ⋆ region pRle 32 ⋆ Eq m) m4 := by
        have h1 := array64_to_region_sep (xs := sLs) (by rw [hsLsL]) (by decide) hm4RS
        have h2 := array64_to_region_sep (xs := rLs) (by rw [hrLsL]) (by decide)
          (by fperm h1 : (array64 pRle rLs ⋆ _) m4)
        fperm h2
      refine vf_sext (vf_add (vf_call
        (P := fun r m5 => r.1 = (if ordScalarValid (ecdsaBeToNat rBe) then 1#64 else 0#64) ∧
          m5 = m4)
        (E := X2)
        (by dsimp only [vals, Arg.val]; rw [hse0, BitVec.add_zero]
            exact hSVal _ _ _ _ ⟨rLs, _, hrLsL, by fperm hm4RS, by rw [hrLsV]; exact ⟨rfl, rfl⟩⟩)
        (fun ⟨rv, ⟨⟩⟩ m5 ⟨hrv, hm5⟩ => ?_) (fun _ _ _ _ hx => hx)))
      subst hrv; rw [hm5]
      refine vf_cmp (vf_jnz (fun hbadR => by
        have hrOk : ordScalarValid (ecdsaBeToNat rBe) = false := by
          dsimp only [Arg.val, CmpOp.evalBits] at hbadR
          cases h : ordScalarValid (ecdsaBeToNat rBe)
          · rfl
          · simp [h] at hbadR
        have hvf : ecdsaP256VerifyFixed pubBs digBs sigBs = false := by
          unfold ecdsaP256VerifyFixed; simp [hdigL, hsigL, hdec, hrOk, rBe]
        rw [hvf] at hQ; exact vf_jump (hRet2 0#32 m4 hm4Back hQ)) fun hgoodR => ?_)
      have hrOk : ordScalarValid (ecdsaBeToNat rBe) = true := by
        dsimp only [Arg.val, CmpOp.evalBits] at hgoodR
        cases h : ordScalarValid (ecdsaBeToNat rBe)
        · simp [h] at hgoodR
        · rfl
      refine vf_sext (vf_add (vf_call
        (P := fun r m5 => r.1 = (if ordScalarValid (ecdsaBeToNat sBe) then 1#64 else 0#64) ∧
          m5 = m4)
        (E := X2)
        (by dsimp only [vals, Arg.val]; rw [hse0, BitVec.add_zero]
            exact hSVal _ _ _ _ ⟨sLs, _, hsLsL, by fperm hm4RS, by rw [hsLsV]; exact ⟨rfl, rfl⟩⟩)
        (fun ⟨sv, ⟨⟩⟩ m5 ⟨hsv, hm5⟩ => ?_) (fun _ _ _ _ hx => hx)))
      subst hsv; rw [hm5]
      refine vf_cmp (vf_jnz (fun hbadS => by
        have hsOk : ordScalarValid (ecdsaBeToNat sBe) = false := by
          dsimp only [Arg.val, CmpOp.evalBits] at hbadS
          cases h : ordScalarValid (ecdsaBeToNat sBe)
          · rfl
          · simp [h] at hbadS
        have hvf : ecdsaP256VerifyFixed pubBs digBs sigBs = false := by
          unfold ecdsaP256VerifyFixed; simp [hdigL, hsigL, hdec, hsOk, sBe]
        rw [hvf] at hQ; exact vf_jump (hRet2 0#32 m4 hm4Back hQ)) fun hgoodS => ?_)
      have hsOk : ordScalarValid (ecdsaBeToNat sBe) = true := by
        dsimp only [Arg.val, CmpOp.evalBits] at hgoodS
        cases h : ordScalarValid (ecdsaBeToNat sBe)
        · simp [h] at hgoodS
        · rfl
      have hrBounds : 1 ≤ ecdsaBeToNat rBe ∧ ecdsaBeToNat rBe < n256 := by
        unfold ordScalarValid at hrOk; exact of_decide_eq_true hrOk
      have hsBounds : 1 ≤ ecdsaBeToNat sBe ∧ ecdsaBeToNat sBe < n256 := by
        unfold ordScalarValid at hsOk; exact of_decide_eq_true hsOk
      -- 3. Stackalloc `r4`, `s4`, `e4`, `s_inv`, `u1_4`, `u2_4`, `one4` (7 × 32B align 8)
      refine wpRoInd_sa_z8 32 3 hm4RS hd4 fun pR4 m5 hm5 hd5 dR4 hdR4 => ?_
      refine wpRoInd_sa_z8 32 3 hm5 hd5 fun pS4 m6 hm6 hd6 dS4 hdS4 => ?_
      refine wpRoInd_sa_z8 32 3 hm6 hd6 fun pE4 m7 hm7 hd7 dE4 hdE4 => ?_
      refine wpRoInd_sa_z8 32 3 hm7 hd7 fun pSinv m8 hm8 hd8 dSinv hdSinv => ?_
      refine wpRoInd_sa_z8 32 3 hm8 hd8 fun pU1_4 m9 hm9 hd9 dU1_4 hdU1_4 => ?_
      refine wpRoInd_sa_z8 32 3 hm9 hd9 fun pU2_4 m10 hm10 hd10 dU2_4 hdU2_4 => ?_
      refine wpRoInd_sa_z8_zeros 3 hm10 hd10 fun pOne m11 hm11 hd11 dOne hdOne => ?_
      refine verify_step_one4 (by simpa [List.replicate] using hm11) hd11 fun m12 hm12 hd12 => ?_
      let one4 : List (BitVec 64) := [1#64, 0#64, 0#64, 0#64]
      let X9 : XPost := fun g cs xs mo =>
        ((((((((X2 g cs xs ⋆ region pR4 32) ⋆ region pS4 32) ⋆ region pE4 32) ⋆
          region pSinv 32) ⋆ region pU1_4 32) ⋆ region pU2_4 32) ⋆ region pOne 32)) mo
      have hm0z : (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 := rfl
      have hm0s : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
      -- `ecdsa_u8_to_u64x4(pR4, pRle)` & `ecdsa_u8_to_u64x4(pS4, pSle)`
      obtain ⟨Pr4, Er4, hCr4, hPr4, hEr4⟩ := verify_copy_u64_step (X' := X9) hToU64 hrLsL
        (by fperm hm12 : (region pR4 32 ⋆ array64 pRle rLs ⋆ _) m12) hd12
      refine vf_sext (vf_mul (vf_add (vf_sext (vf_add (vf_call (P := Pr4) (E := Er4)
        (by dsimp only [vals, Arg.val]; simp only [hse0, hm0z, BitVec.add_zero]; exact hCr4)
        (fun ⟨⟩ m13 hm13' => ?_) hEr4)))))
      obtain ⟨r4s, hr4sL, hr4sV, hm13, hd13⟩ := hPr4 () m13 hm13'
      rw [hrLsV] at hr4sV
      obtain ⟨Ps4, Es4, hCs4, hPs4, hEs4⟩ := verify_copy_u64_step (X' := X9) hToU64 hsLsL
        (by fperm hm13 : (region pS4 32 ⋆ array64 pSle sLs ⋆ _) m13) hd13
      refine vf_sext (vf_mul (vf_add (vf_sext (vf_add (vf_call (P := Ps4) (E := Es4)
        (by dsimp only [vals, Arg.val]; simp only [hse0, hm0z, BitVec.add_zero]; exact hCs4)
        (fun ⟨⟩ m14 hm14' => ?_) hEs4)))))
      obtain ⟨s4s, hs4sL, hs4sV, hm14, hd14⟩ := hPs4 () m14 hm14'
      rw [hsLsV] at hs4sV
      -- 4. Stackalloc `e_le[32]`, swap `digest32` -> `e_le`, `ecdsa_u8_to_u64x4(pE4, pEle)`,
      -- `ecdsa_ord_reduce_once(pE4, pE4)`
      refine wpRoInd_sa_z1 32 3 hm14 hd14 fun pEle m15 hm15 hd15 dEle hdEle => ?_
      let X10 : XPost := fun g cs xs mo => (X9 g cs xs ⋆ region pEle 32) mo
      obtain ⟨PeSw, EeSw, hCeSw, hPeSw, hEeSw⟩ := ecdsa_be32_swap_step (ro := ro) (X := X10)
        hSwap hdigL hdigR (by fperm hm15 : (region pEle 32 ⋆ _ ⋆ Eq m) m15) hd15
      refine vf_sext (vf_add (vf_call (P := PeSw) (E := EeSw)
        (by dsimp only [vals, Arg.val]; rw [hse0, BitVec.add_zero]; exact hCeSw)
        (fun ⟨⟩ m16 hm16' => ?_) hEeSw))
      obtain ⟨hm16, hd16⟩ := hPeSw () m16 hm16'
      obtain ⟨eLs0, heLs0L, _, heLs0V, hm16E⟩ := ecdsa_bytes32_to_array64_val
        (by simp [hdigL]) (by fperm hm16 : (Eq (digBs.reverse.At pEle) ⋆ _) m16)
      rw [ecdsa_littleEndian_reverse_eq_beToNat] at heLs0V
      obtain ⟨Pe4, Ee4, hCe4, hPe4, hEe4⟩ := verify_copy_u64_step (X' := X10) hToU64 heLs0L
        (by fperm hm16E : (region pE4 32 ⋆ array64 pEle eLs0 ⋆ _) m16) hd16
      refine vf_sext (vf_mul (vf_add (vf_sext (vf_add (vf_call (P := Pe4) (E := Ee4)
        (by dsimp only [vals, Arg.val]; simp only [hse0, hm0z, BitVec.add_zero]; exact hCe4)
        (fun ⟨⟩ m17 hm17' => ?_) hEe4)))))
      obtain ⟨e4s0, he4s0L, he4s0V, hm17, hd17⟩ := hPe4 () m17 hm17'
      rw [heLs0V] at he4s0V
      -- `ecdsa_ord_reduce_once(pE4, pE4)`
      let eVal := digestToScalarP256 digBs
      obtain ⟨PredE, EredE, hCredE, hPredE, hEredE⟩ := verify_ord_reduce_step (X' := X10) hRed hRo
        hdigL he4s0L he4s0V (by fperm hm17 : (array64 pE4 e4s0 ⋆ _) m17) hd17
      refine vf_sext (vf_mul (vf_add (vf_sext (vf_mul (vf_add (vf_call (P := PredE) (E := EredE)
        (by dsimp only [vals, Arg.val]; simp only [hm0s, BitVec.add_zero]; exact hCredE)
        (fun ⟨⟩ m18 h18' => ?_) hEredE))))))
      obtain ⟨e4s, he4sL, he4sV, he4sLt, hm18U, hd18⟩ := hPredE () m18 h18'
      -- 5. `s_inv = ordInv0Mont(s4); s_inv = ordMulMont(s_inv, one4); u1 = ordMulMont(e4, s_inv);
      -- u2 = ordMulMont(r4, s_inv)`
      obtain ⟨Pinv, Einv, hCinv, hPinv, hEinv⟩ := verify_ord_inv_step (X' := X10) hInv hRo
        hs4sL hs4sV hsBounds.2 (by fperm hm18U : (region pSinv 32 ⋆ array64 pS4 s4s ⋆ _) m18) hd18
      refine vf_sext (vf_mul (vf_add (vf_sext (vf_mul (vf_add (vf_call (P := Pinv) (E := Einv)
        (by dsimp only [vals, Arg.val]; simp only [hm0s, BitVec.add_zero]; exact hCinv)
        (fun ⟨⟩ m19 h19' => ?_) hEinv))))))
      obtain ⟨si1, hsi1L, hsi1V, _, hm19U, hd19⟩ := hPinv () m19 h19'
      -- `ecdsa_ord_mul_mont(pSinv, pSinv, pOne)` -> `ordFromMont (ordMontInvChain s)`
      obtain ⟨Pfm, Efm, hCfm, hPfm, hEfm⟩ := verify_ord_from_mont_step (X' := X10) hMul hRo
        hsi1L hsi1V (by fperm hm19U : (array64 pSinv si1 ⋆ array64 pOne one4 ⋆ _) m19) hd19
      refine vf_sext (vf_mul (vf_add (vf_sext (vf_mul (vf_add (vf_sext (vf_mul (vf_add
        (vf_call (P := Pfm) (E := Efm)
          (by dsimp only [vals, Arg.val]; simp only [hm0s, BitVec.add_zero]; exact hCfm)
          (fun ⟨⟩ m20 h20' => ?_) hEfm)))))))))
      obtain ⟨si2, hsi2L, hsi2V, hsi2Lt, hm20U, hd20⟩ := hPfm () m20 h20'
      -- `ecdsa_ord_mul_mont(pU1_4, pE4, pSinv)` -> `u1 = ordMul eVal (ordInvChain s)`
      let u1Val := ordMul eVal (ordInvChain (ecdsaBeToNat sBe))
      let u2Val := ordMul (ecdsaBeToNat rBe) (ordInvChain (ecdsaBeToNat sBe))
      obtain ⟨PmU1, EmU1, hCmU1, hPmU1, hEmU1⟩ := verify_ord_mul_inv_step (X' := X10) hMul hRo
        he4sL hsi2L he4sV hsi2V hsi2Lt
        (by fperm hm20U : (region pU1_4 32 ⋆ array64 pE4 e4s ⋆ array64 pSinv si2 ⋆ _) m20) hd20
      refine vf_sext (vf_mul (vf_add (vf_sext (vf_mul (vf_add (vf_sext (vf_mul (vf_add
        (vf_call (P := PmU1) (E := EmU1)
          (by dsimp only [vals, Arg.val]; simp only [hm0s, BitVec.add_zero]; exact hCmU1)
          (fun ⟨⟩ m21 hm21' => ?_) hEmU1)))))))))
      obtain ⟨u1s, hu1L, hu1V, hm21U, hd21⟩ := hPmU1 () m21 hm21'
      -- `ecdsa_ord_mul_mont(pU2_4, pR4, pSinv)` -> `u2 = ordMul r (ordInvChain s)`
      obtain ⟨PmU2, EmU2, hCmU2, hPmU2, hEmU2⟩ := verify_ord_mul_inv_step (X' := X10) hMul hRo
        hr4sL hsi2L hr4sV hsi2V hsi2Lt
        (by fperm hm21U : (region pU2_4 32 ⋆ array64 pR4 r4s ⋆ array64 pSinv si2 ⋆ _) m21) hd21
      refine vf_sext (vf_mul (vf_add (vf_sext (vf_mul (vf_add (vf_sext (vf_mul (vf_add
        (vf_call (P := PmU2) (E := EmU2)
          (by dsimp only [vals, Arg.val]; simp only [hm0s, BitVec.add_zero]; exact hCmU2)
          (fun ⟨⟩ m22 hm22' => ?_) hEmU2)))))))))
      obtain ⟨u2s, hu2L, hu2V, hm22U, hd22⟩ := hPmU2 () m22 hm22'
      -- 6. Stackalloc `u1_le[32]`, `u2_le[32]`, `g_le[64]`, `q_le[64]`
      refine wpRoInd_sa_z1 32 3 hm22U hd22 fun pU1Le m23 hm23 hd23 dU1Le hdU1Le => ?_
      refine wpRoInd_sa_z1 32 3 hm23 hd23 fun pU2Le m24 hm24 hd24 dU2Le hdU2Le => ?_
      refine wpRoInd_sa_z1 64 7 hm24 hd24 fun pGle m25 hm25 hd25 dGle hdGle => ?_
      refine wpRoInd_sa_z1 64 7 hm25 hd25 fun pQle m26 hm26 hd26 dQle hdQle => ?_
      let X14 : XPost := fun g cs xs mo =>
        (((((X10 g cs xs ⋆ region pU1Le 32) ⋆ region pU2Le 32) ⋆ region pGle 64) ⋆
          region pQle 64)) mo
      -- `ecdsa_u64x4_to_u8(pU1Le, pU1_4)` & `(pU2Le, pU2_4)`
      obtain ⟨Pu1, Eu1, hCu1, hPu1, hEu1⟩ := verify_to_u8_step (X' := X14) hToU8 hu1L
        (by fperm hm26 : (region pU1Le 32 ⋆ array64 pU1_4 u1s ⋆ _) m26) hd26
      refine vf_sext (vf_add (vf_sext (vf_mul (vf_add (vf_call (P := Pu1) (E := Eu1)
        (by dsimp only [vals, Arg.val]; simp only [hse0, hm0z, BitVec.add_zero]; exact hCu1)
        (fun ⟨⟩ m27 hm27' => ?_) hEu1)))))
      obtain ⟨hm27, hd27⟩ := hPu1 () m27 hm27'
      obtain ⟨Pu2, Eu2, hCu2, hPu2, hEu2⟩ := verify_to_u8_step (X' := X14) hToU8 hu2L
        (by fperm hm27 : (region pU2Le 32 ⋆ array64 pU2_4 u2s ⋆ _) m27) hd27
      refine vf_sext (vf_add (vf_sext (vf_mul (vf_add (vf_call (P := Pu2) (E := Eu2)
        (by dsimp only [vals, Arg.val]; simp only [hse0, hm0z, BitVec.add_zero]; exact hCu2)
        (fun ⟨⟩ m28 hm28' => ?_) hEu2)))))
      obtain ⟨hm28, hd28⟩ := hPu2 () m28 hm28'
      -- `ecdsa_u64x4_to_u8(pGle, &k_p256_gen_le[0])` & `(pGle + 32, &k_p256_gen_le[4])`
      have hGenSp : (Eq ((decodeBytesAux Gx 32).At pGen) ⋆
          Eq ((decodeBytesAux Gy 32).At (pGen + 32#64)) ⋆ R_gen) ro.mem := by
        have h := hGenMem
        rw [Mem.At_append_sep _ _ pGen (by simp [decodeBytesAux_length]),
          decodeBytesAux_length] at h; fperm h
      have hm28Gsp := region_split_sep (p := pGle) (a := 32) (b := 32) (by decide)
        (by fperm hm28 : (region pGle 64 ⋆ _) m28)
      obtain ⟨Pgx, Egx, hCgx, hPgx, hEgx⟩ := verify_ro_fe_step (X' := X14) hToU8
        (by decide : Gx < p256) gen_le_decode_Gx (by fperm hGenSp)
        (by fperm hm28Gsp : (region pGle 32 ⋆ _) m28) hd28
      refine vf_sext (vf_add (vf_roAddr hGenAddr (vf_sext (vf_mul (vf_add
        (vf_call (P := Pgx) (E := Egx)
          (by dsimp only [vals, Arg.val]; simp only [hse0, hm0z, BitVec.add_zero]; exact hCgx)
          (fun ⟨⟩ m29 hm29' => ?_) hEgx))))))
      obtain ⟨hm29U, hd29⟩ := hPgx () m29 hm29'
      obtain ⟨Pgy, Egy, hCgy, hPgy, hEgy⟩ := verify_ro_fe_step (X' := X14) hToU8
        (by decide : Gy < p256) gen_le_decode_Gy (by fperm hGenSp)
        (by fperm hm29U : (region (pGle + 32#64) 32 ⋆ _) m29) hd29
      refine vf_sext (vf_add (vf_roAddr hGenAddr (vf_sext (vf_mul (vf_add
        (vf_call (P := Pgy) (E := Egy)
          (by dsimp only [vals, Arg.val]
              simp only [hse32, hse4, show (4#64 : BitVec 64) * (8 : BitVec 64) = 32#64 from rfl]
              exact hCgy)
          (fun ⟨⟩ m30 hm30' => ?_) hEgy))))))
      obtain ⟨hm30U, hd30⟩ := hPgy () m30 hm30'
      -- `p256_be32_swap(pQle, pubPtr + 1)` & `(pQle + 32, pubPtr + 33)`
      have hm30Qsp := region_split_sep (p := pQle) (a := 32) (b := 32) (by decide)
        (by fperm hm30U : (region pQle 64 ⋆ _) m30)
      let qxBe := (pubBs.drop 1).take 32; let qyBe := pubBs.drop 33
      have hqxBeL : qxBe.length = 32 := by simp [qxBe, hpubL]
      have hqyBeL : qyBe.length = 32 := by simp [qyBe, hpubL]
      have hqxRead : EcdsaRamReadable m (pubPtr + 1#64) qxBe :=
        ecdsaRamReadable_slice hpubR (off := 1) (len := 32) (by omega) (by omega)
      have hqyRead : EcdsaRamReadable m (pubPtr + 33#64) qyBe := by
        have h := ecdsaRamReadable_slice hpubR (off := 33) (len := 32) (by omega) (by omega)
        rw [List.take_of_length_le (by simp [hpubL])] at h; exact h
      obtain ⟨Pqx, Eqx, hCqx, hPqx, hEqx⟩ := ecdsa_be32_swap_step (ro := ro) (X := X14) hSwap
        hqxBeL hqxRead (by fperm hm30Qsp : (region pQle 32 ⋆ _ ⋆ Eq m) m30) hd30
      refine vf_sext (vf_add (vf_add (vf_call (P := Pqx) (E := Eqx)
        (by dsimp only [vals, Arg.val]; rw [hse0, BitVec.add_zero]; exact hCqx)
        (fun ⟨⟩ m31 hm31' => ?_) hEqx)))
      obtain ⟨hm31, hd31⟩ := hPqx () m31 hm31'
      obtain ⟨Pqy, Eqy, hCqy, hPqy, hEqy⟩ := ecdsa_be32_swap_step (ro := ro) (X := X14) hSwap
        hqyBeL hqyRead (by fperm hm31 : (region (pQle + 32#64) 32 ⋆ _ ⋆ Eq m) m31) hd31
      refine vf_sext (vf_add (vf_add (vf_call (P := Pqy) (E := Eqy)
        (by dsimp only [vals, Arg.val]; rw [hse32]; exact hCqy)
        (fun ⟨⟩ m32 hm32' => ?_) hEqy)))
      obtain ⟨hm32, hd32⟩ := hPqy () m32 hm32'
      -- Package `affMem pGle Gx Gy` and `affMem pQle qx qy`!
      let Rest14 : Mem 64 → Prop :=
        array64 pSle sLs ⋆ array64 pR4 r4s ⋆ array64 pS4 s4s ⋆ array64 pE4 e4s ⋆
          array64 pSinv si2 ⋆ array64 pU1_4 u1s ⋆ array64 pU2_4 u2s ⋆
          array64 pOne one4 ⋆ array64 pEle eLs0 ⋆ Eq m
      have hm32Aff : (affMem pGle Gx Gy ⋆ affMem pQle qx qy ⋆ array64 pU1Le u1s ⋆
          array64 pU2Le u2s ⋆ array64 pRle rLs ⋆ Rest14) m32 := by
        have h := verify_pack_aff_pair hqxBeL hqyBeL hqxEq hqyEq hqxLt hqyLt
          (F := array64 pU1Le u1s ⋆ array64 pU2Le u2s ⋆ array64 pRle rLs ⋆ Rest14)
          (by unfold Rest14; fperm hm32)
        fperm h
      -- 7. Stackalloc `ws[704]` (> 256 -> `wpRoInd_sa_region` + `wpRoInd_zero_bytes_loop_reg`),
      -- `p1_aff[64]`, `p2_aff[64]`, `p1_jac[96]`, `p2_jac[96]`, `sum_jac[96]`
      refine wpRoInd_sa_region (size := 704) (align := 1) hm32Aff ⟨by decide, ⟨16, rfl⟩, by decide⟩
        hd32 fun pWs m33 hm33 hd33 dWs hdWs => ?_
      refine wpRoInd_zero_bytes_loop_reg (by decide) hm33 hd33 fun m34 hm34 hd34 => ?_
      refine wpRoInd_sa_z1 64 7 hm34 hd34 fun p1Aff m35 hm35 hd35 d1A hd1A => ?_
      refine wpRoInd_sa_z1 64 7 hm35 hd35 fun p2Aff m36 hm36 hd36 d2A hd2A => ?_
      refine wpRoInd_sa_z1 96 11 hm36 hd36 fun p1Jac m37 hm37 hd37 d1J hd1J => ?_
      refine wpRoInd_sa_z1 96 11 hm37 hd37 fun p2Jac m38 hm38 hd38 d2J hd2J => ?_
      refine wpRoInd_sa_z1 96 11 hm38 hd38 fun pSumJ m39 hm39 hd39 dSJ hdSJ => ?_
      -- Zero stackallocs left! Unfold `wpRoInd` cleanly for the final 6 calls!
      let X20 : XPost := fun g cs xs mo =>
        (((((((X14 g cs xs ⋆ region pWs 704) ⋆ region p1Aff 64) ⋆ region p2Aff 64) ⋆
          region p1Jac 96) ⋆ region p2Jac 96) ⋆ region pSumJ 96)) mo
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
      simp only [hse0, BitVec.add_zero]
      -- 8. `nz1 = p256_scalarmult_checked(p1Aff, pU1Le, pGle, pWs)`
      obtain ⟨Pm1, Em1, hCm1, hPm1, hEm1⟩ := verify_scalarmult_step (X' := X20) hSm hu1L hu1V
        (by fperm hm39 : (region p1Aff 64 ⋆ region pWs 704 ⋆ array64 pU1Le u1s ⋆ affMem pGle Gx Gy ⋆
          _) m39) hd39
      refine ⟨Pm1, Em1, hCm1, fun ⟨nz1, ⟨⟩⟩ m40 h40' => ?_, hEm1⟩
      obtain ⟨rx1, ry1, hrx1, hry1, hnz1, hm40U, hd40⟩ := hPm1 (nz1, ()) m40 h40'
      -- 9. `nz2 = p256_scalarmult_checked(p2Aff, pU2Le, pQle, pWs)`
      have hm40RegWs := wsMem_to_region 22 pWs _ m40 (by decide)
        (by fperm hm40U : (wsMem 22 pWs ⋆ _) m40)
      obtain ⟨Pm2, Em2, hCm2, hPm2, hEm2⟩ := verify_scalarmult_step (X' := X20) hSm hu2L hu2V
        (by fperm hm40RegWs : (region p2Aff 64 ⋆ region pWs 704 ⋆ array64 pU2Le u2s ⋆
          affMem pQle qx qy ⋆ _) m40) hd40
      refine ⟨Pm2, Em2, hCm2, fun ⟨nz2, ⟨⟩⟩ m41 h41' => ?_, hEm2⟩
      obtain ⟨rx2, ry2, hrx2, hry2, hnz2, hm41U, hd41⟩ := hPm2 (nz2, ()) m41 h41'
      -- 10. `ecdsa_aff_to_jac_mont(p1Jac, p1Aff, nz1)` & `(p2Jac, p2Aff, nz2)`
      obtain ⟨Pj1, Ej1, hCj1, hPj1, hEj1⟩ := verify_aff_to_jac_step (X' := X20) hAffJ hRo
        (by fperm hm41U : (region p1Jac 96 ⋆ affMem p1Aff rx1 ry1 ⋆ _) m41) hd41
      refine ⟨Pj1, Ej1, hCj1, fun ⟨⟩ m42 h42' => ?_, hEj1⟩
      obtain ⟨J1, hJ1, hm42U, hd42⟩ := hPj1 () m42 h42'
      obtain ⟨Pj2, Ej2, hCj2, hPj2, hEj2⟩ := verify_aff_to_jac_step (X' := X20) hAffJ hRo
        (by fperm hm42U : (region p2Jac 96 ⋆ affMem p2Aff rx2 ry2 ⋆ _) m42) hd42
      refine ⟨Pj2, Ej2, hCj2, fun ⟨⟩ m43 h43' => ?_, hEj2⟩
      obtain ⟨J2, hJ2, hm43U, hd43⟩ := hPj2 () m43 h43'
      -- 11. `p256_point_add(pSumJ, p1Jac, p2Jac, pWs)`
      obtain ⟨Padd, Eadd, hCadd, hPadd, hEadd⟩ := verify_point_add_step (X' := X20) hAdd
        (by fperm hm43U : (region pSumJ 96 ⋆ wsMem 22 pWs ⋆ jacMem p1Jac J1 ⋆ jacMem p2Jac J2 ⋆
          _) m43) hd43
      refine ⟨Padd, Eadd, hCadd, fun ⟨⟩ m44 h44' => ?_, hEadd⟩
      obtain ⟨sumM, hsumM, hm44U, hd44⟩ := hPadd () m44 h44'
      -- 12. `ecdsa_p256_cmp_x_coordinate(pSumJ, pRle)` + release all 20 stack frames!
      obtain ⟨Pcmp, Ecmp, hCcmp, hPcmp, hEcmp⟩ := verify_cmp_step (X' := X20) hCmp hRo hrLsL
        hrLsV hrBounds.1 hrBounds.2
        (by fperm hm44U : (jacMem pSumJ sumM ⋆ array64 pRle rLs ⋆ _) m44) hd44
      refine ⟨Pcmp, Ecmp, hCcmp, fun ⟨rc, ⟨⟩⟩ m45 h45' => ?_, hEcmp⟩
      obtain ⟨hrc, hm45⟩ := hPcmp (rc, ()) m45 h45'
      have hSpec : ecdsaCmpXCoordMont sumM (ecdsaBeToNat rBe) =
          ecdsaP256VerifyFixed pubBs digBs sigBs := by
        rw [hsumM, hJ1, hJ2, hnz1, hnz2, hrx1, hry1, hrx2, hry2]
        exact verify_spec_bridge hdigL hsigL hdec hqxLt hqyLt hrOk hsOk
      subst hrc; rw [hm45, hSpec]
      -- Collapse all 20 stack regions back and unwind!
      have hm44AllReg := verify_reclaim_all20 (pSumJ := pSumJ) (p2Jac := p2Jac) (p1Jac := p1Jac)
        (p2Aff := p2Aff) (p1Aff := p1Aff) (pWs := pWs) (pQle := pQle) (pGle := pGle)
        (pU2Le := pU2Le) (pU1Le := pU1Le) (pEle := pEle) (pOne := pOne) (pU2_4 := pU2_4)
        (pU1_4 := pU1_4) (pSinv := pSinv) (pE4 := pE4) (pS4 := pS4) (pR4 := pR4)
        (pSle := pSle) (pRle := pRle) hu2L hu1L heLs0L (by decide : one4.length = 4)
        hsi2L he4sL hs4sL hr4sL hsLsL hrLsL (M := Eq m) (by unfold Rest14 at hm44U; fperm hm44U)
      let rcFin : BitVec 32 := if ecdsaP256VerifyFixed pubBs digBs sigBs then 1#32 else 0#32
      exact hdSJ (rcFin, ()) m44 _ hm44AllReg fun mA hmA =>
        vf_jump (hd2J (rcFin, ()) mA _ hmA fun mB hmB =>
        vf_jump (hd1J (rcFin, ()) mB _ hmB fun mC hmC =>
        vf_jump (hd2A (rcFin, ()) mC _ hmC fun mD hmD =>
        vf_jump (hd1A (rcFin, ()) mD _ hmD fun mE hmE =>
        vf_jump (hdWs (rcFin, ()) mE _ hmE fun mF hmF =>
        vf_jump (hdQle (rcFin, ()) mF _ hmF fun mG hmG =>
        vf_jump (hdGle (rcFin, ()) mG _ hmG fun mH hmH =>
        vf_jump (hdU2Le (rcFin, ()) mH _ hmH fun mI hmI =>
        vf_jump (hdU1Le (rcFin, ()) mI _ hmI fun mJ hmJ =>
        vf_jump (hdEle (rcFin, ()) mJ _ hmJ fun mK hmK =>
        vf_jump (hdOne (rcFin, ()) mK _ hmK fun mL hmL =>
        vf_jump (hdU2_4 (rcFin, ()) mL _ hmL fun mM hmM =>
        vf_jump (hdU1_4 (rcFin, ()) mM _ hmM fun mN hmN =>
        vf_jump (hdSinv (rcFin, ()) mN _ hmN fun mO hmO =>
        vf_jump (hdE4 (rcFin, ()) mO _ hmO fun mP hmP =>
        vf_jump (hdS4 (rcFin, ()) mP _ hmP fun mQ hmQ =>
        vf_jump (hdR4 (rcFin, ()) mQ _ hmQ fun mR' hmR' =>
        vf_jump (hRet2 rcFin mR' hmR' hQ))))))))))))))))))

#assert_std3 bssl_ecdsa_verify_p256_fixed_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
