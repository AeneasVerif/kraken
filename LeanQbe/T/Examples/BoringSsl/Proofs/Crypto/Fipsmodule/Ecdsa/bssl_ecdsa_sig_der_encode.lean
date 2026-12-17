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
# FrameCalc WP Proof for `bssl_ecdsa_sig_der_encode`

Proves `bssl_ecdsa_sig_der_encode_wp` against `bsslEcdsaSigDerEncodeSpec`, refining
`Ref.ecdsaDerEncodeSig` (`8..72` B canonical ASN.1 DER `SEQUENCE { INTEGER r, INTEGER s }`).
-/

set_option autoImplicit false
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem wp_zeroU64From {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {sz : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs} :
    ∀ {off cnt : Nat} {m : Mem 64},
      (region p sz ⋆ R) m → off + 8 * cnt ≤ sz → sz ≤ 2 ^ 64 →
      (∀ m', (region p sz ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (ecdsaZeroU64From p off cnt k) m
  | _, 0, _, hm, _, _, hk => hk _ hm
  | off, cnt + 1, _, hm, hfit, hsz, hk => by
    dsimp only [ecdsaZeroU64From, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
    have hst := store_region_off_u64 (off := off) (by omega) hsz 0#64 hm
    exact ⟨hst.1, wp_zeroU64From hst.2 (by omega) hsz hk⟩

private theorem wp_sa_z1 {Γ : Env} {rs ts : List Ty} (sz cnt : Nat)
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wp Γ Q X (k res) m') → d res m_out) →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wp Γ Q X (.stackalloc sz 1 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (ecdsaZeroU64From p 8 cnt (b p d))) k) m := by
  refine ⟨⟨by decide, ⟨16, rfl⟩, hsz⟩, fun p bs _ hlen mA hmA done hdone => ?_⟩
  have hmReg0 : (region p sz ⋆ H) mA :=
    bytes_to_region_sep hlen (by have h := sep_subst_eq_l hmA hm; fperm h)
  have hst0 := store_region_off_u64 (off := 0) (by omega) (by omega) 0#64 hmReg0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0
  refine ⟨hst0.1, wp_zeroU64From hst0.2 (by omega) (by omega) fun mZ hmZ =>
    hb p mZ hmZ done fun res m_out H' hsep hk =>
      hdone res m_out (let ⟨m', h1, h2⟩ := sep_exists_split hsep; ⟨m', h1, hk m' h2⟩)⟩

private theorem littleEndian_reverse_eq_beToNat (bs : List UInt8) :
    littleEndian bs.reverse = ecdsaBeToNat bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    rw [List.reverse_cons, littleEndian_append, List.length_reverse, ih, ecdsaBeToNat_cons]
    simp only [littleEndian, Nat.mul_zero, Nat.add_zero]
    rw [show (2 : Nat) ^ (8 * tl.length) = 256 ^ tl.length by rw [Nat.pow_mul],
      Nat.mul_comm, Nat.add_comm]

private theorem derEncodeInt32_len_bounds {be32 : List UInt8} (h : be32.length = 32) :
    3 ≤ (ecdsaDerEncodeInt32 be32).length ∧ (ecdsaDerEncodeInt32 be32).length ≤ 35 := by
  have hle : (stripLeadingZeros be32).length ≤ 32 := by
    have go : ∀ l : List UInt8, l ≠ [] → (stripLeadingZeros l).length ≤ l.length := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons b tl ih =>
        intro _; cases tl with
        | nil => simp [stripLeadingZeros]
        | cons b2 tl2 =>
          by_cases hb : b = 0
          · subst hb
            have h1 := ih (List.cons_ne_nil b2 tl2)
            simp only [stripLeadingZeros, List.length_cons] at h1 ⊢; omega
          · unfold stripLeadingZeros; split
            · rename_i he; cases he
            · rename_i he; cases he
            · rename_i he; injection he with h0; exact absurd h0 hb
            · exact Nat.le_refl _
    rw [← h]; exact go be32 (by intro he; subst he; simp at h)
  have hne : stripLeadingZeros be32 ≠ [] := by
    have go : ∀ l : List UInt8, stripLeadingZeros l ≠ [] := by
      intro l; induction l with
      | nil => decide
      | cons b tl ih =>
        cases tl with
        | nil => simp [stripLeadingZeros]
        | cons b2 tl2 =>
          by_cases hb : b = 0
          · subst hb; simpa [stripLeadingZeros] using ih
          · unfold stripLeadingZeros; split
            · rename_i he; cases he
            · rename_i he; cases he
            · rename_i he; injection he with h0; exact absurd h0 hb
            · exact List.cons_ne_nil _ _
    exact go be32
  unfold ecdsaDerEncodeInt32
  cases hm : stripLeadingZeros be32 with
  | nil => exact absurd hm hne
  | cons b0 tl =>
    rw [hm] at hle; dsimp only; split <;> simp only [List.length_cons] at hle ⊢ <;> omega

private theorem swap_into_region_wp {Γ : Env} {X : XPost} {dst src : BitVec 64} {bs : List UInt8}
    {A R : Mem 64 → Prop} {m0 : Mem 64}
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hbsL : bs.length = 32) (hread : ∀ mr, R mr → EcdsaRamReadable mr src bs)
    (hm0 : (region dst 32 ⋆ A ⋆ R) m0) :
    ∃ P E,
      Γ "p256_be32_swap" [i64, i64] [] (dst, src, ()) m0 P E ∧
      (∀ r m1, P r m1 → (Eq (bs.reverse.At dst) ⋆ A ⋆ R) m1) ∧
      (∀ g cs xs m1, E g cs xs m1 → X g cs xs m1) := by
  obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hm0 : (R ⋆ (region dst 32 ⋆ A)) m0)
  obtain ⟨R0, hR0⟩ := hread mR hmRP
  obtain ⟨ml, mr, hu, hd, hml, _⟩ := sep_iff.mp hR0
  have hmSp : (region dst 32 ⋆ Eq (bs.At src) ⋆ (A ⋆ Eq mr)) m0 := by
    have hEq : (Eq (bs.At src) ⋆ Eq mr) mR := sep_iff.mpr ⟨ml, mr, hu, hd, hml, rfl⟩
    have h := sep_subst_eq_l hmREq hEq; fperm h
  obtain ⟨oldBs, holdL, hmAt⟩ := sep_region_to_bytes (by fperm hmSp :
    (region dst 32 ⋆ (Eq (bs.At src) ⋆ (A ⋆ Eq mr))) m0)
  refine ⟨fun _ m1 => (Eq (bs.reverse.At dst) ⋆ Eq (bs.At src) ⋆ (A ⋆ Eq mr)) m1, X,
    hSwap _ _ _ _ (Or.inl ⟨oldBs, bs, A ⋆ Eq mr, holdL, hbsL, by fperm hmAt, fun _ h => h⟩),
    fun ⟨⟩ m1 hm1 => by
      dsimp only at hm1
      have hEq : ∀ m', (Eq (bs.At src) ⋆ Eq mr) m' → R m' := by
        intro m' hm'
        obtain ⟨a, b, hu', _, ha, hb⟩ := sep_iff.mp hm'
        have hm'Eq : m' = mR := by rw [← hu', ← hu, ← ha, hml, ← hb]
        exact hm'Eq ▸ hmRP
      have h := sep_mono hEq (by fperm hm1 : ((Eq (bs.At src) ⋆ Eq mr) ⋆ (Eq (bs.reverse.At dst) ⋆
        A)) m1)
      fperm h,
    fun _ _ _ _ hx => hx⟩

private theorem bytes32_to_array64_val {p : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs.length = 32) (hm : (Eq (bs.At p) ⋆ F) m) :
    ∃ xs : List (BitVec 64), xs.length = 4 ∧ limbsVal xs = littleEndian bs ∧
      (array64 p xs ⋆ F) m := by
  have hxs := FiatCrypto.Kit.bytes64_decodeLimbs64 4 bs (by omega)
  refine ⟨FiatCrypto.Kit.decodeLimbs64 4 bs, FiatCrypto.Kit.decodeLimbs64_length 4 bs, ?_, ?_⟩
  · rw [← ecdsa_littleEndian_bytes64, hxs]
  · exact bytes_to_array64_sep (by rw [FiatCrypto.Kit.decodeLimbs64_length]; decide)
      (by rwa [hxs])

private theorem der_encode_assemble_buf {pTmp outDerPtr : BitVec 64} {encR encS : List UInt8}
    {outCap : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hr1 : 3 ≤ encR.length) (hr2 : encR.length ≤ 35)
    (hs1 : 3 ≤ encS.length) (hs2 : encS.length ≤ 35)
    (hfit : (0x30 :: UInt8.ofNat (encR ++ encS).length :: (encR ++ encS)).length ≤ outCap.toNat)
    (hm : (Eq ([0x30, UInt8.ofNat (encR ++ encS).length].At pTmp) ⋆
        Eq (encS.At (pTmp + 2#64 + BitVec.ofNat 64 encR.length)) ⋆
        region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length)
          (35 - encS.length) ⋆
        region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + 35#64) (35 - encR.length) ⋆
        Eq (encR.At (pTmp + 2#64)) ⋆ region outDerPtr outCap.toNat ⋆ F) m) :
    let derBs := 0x30 :: UInt8.ofNat (encR ++ encS).length :: (encR ++ encS)
    (Eq (derBs.At pTmp) ⋆
      region (pTmp + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
      region outDerPtr derBs.length ⋆
      region (outDerPtr + BitVec.ofNat 64 derBs.length) (outCap.toNat - derBs.length) ⋆ F) m := by
  intro derBs
  let body := encR ++ encS
  have htotL : derBs.length = 2 + (encR.length + encS.length) := by
    simp [derBs, List.length_append]; omega
  have hbodyAt : (Eq (body.At (pTmp + 2#64)) ⋆
      (Eq ([0x30, UInt8.ofNat body.length].At pTmp) ⋆
        region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length)
          (35 - encS.length) ⋆
        region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + 35#64) (35 - encR.length) ⋆
        region outDerPtr outCap.toNat ⋆ F)) m := by
    rw [show body = encR ++ encS from rfl, Mem.At_append_sep _ _ (pTmp + 2#64) (by omega)]
    fperm hm
  have hderAt : (Eq (derBs.At pTmp) ⋆
      (region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length)
          (35 - encS.length) ⋆
        region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + 35#64) (35 - encR.length) ⋆
        region outDerPtr outCap.toNat ⋆ F)) m := by
    have h2 : derBs = [0x30, UInt8.ofNat body.length] ++ body := rfl
    rw [h2, Mem.At_append_sep _ _ pTmp (by simp [body]; omega)]; fperm hbodyAt
  have haT : pTmp + 2#64 + BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length =
      pTmp + BitVec.ofNat 64 derBs.length := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, htotL]
  have haT2 : pTmp + BitVec.ofNat 64 derBs.length + BitVec.ofNat 64 (35 - encS.length) =
      pTmp + 2#64 + BitVec.ofNat 64 encR.length + 35#64 := by
    rw [← haT, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have htailM : (region (pTmp + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
      (Eq (derBs.At pTmp) ⋆ region outDerPtr outCap.toNat ⋆ F)) m := by
    rw [show 72 - derBs.length = (35 - encS.length) + (35 - encR.length) by omega,
      region_split (a := pTmp + BitVec.ofNat 64 derBs.length) (by omega), haT2, ← haT]
    fperm hderAt
  have hfit' : derBs.length ≤ outCap.toNat := hfit
  have houtSp := region_split_sep (p := outDerPtr) (a := derBs.length)
    (b := outCap.toNat - derBs.length) (by omega)
    (by rw [show derBs.length + (outCap.toNat - derBs.length) = outCap.toNat by omega]
        fperm htailM)
  fperm houtSp

private theorem der_encode_reclaim_tmp_fail {pTmp : BitVec 64} {encR encS : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hr1 : 3 ≤ encR.length) (hr2 : encR.length ≤ 35)
    (hs1 : 3 ≤ encS.length) (hs2 : encS.length ≤ 35)
    (hm : (Eq (encS.At (pTmp + 2#64 + BitVec.ofNat 64 encR.length)) ⋆
        region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length)
          (35 - encS.length) ⋆
        region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + 35#64) (35 - encR.length) ⋆
        Eq (encR.At (pTmp + 2#64)) ⋆ region pTmp 2 ⋆ F) m) :
    (region pTmp 72 ⋆ F) m := by
  let tot := 2 + (encR.length + encS.length)
  have haT : pTmp + 2#64 + BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length =
      pTmp + BitVec.ofNat 64 tot := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, tot]
  have haT2 : pTmp + BitVec.ofNat 64 tot + BitVec.ofNat 64 (35 - encS.length) =
      pTmp + 2#64 + BitVec.ofNat 64 encR.length + 35#64 := by
    rw [← haT, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 := eq_At_to_region_sep (n := encR.length) rfl (by fperm hm : (Eq (encR.At (pTmp + 2#64)) ⋆
    _) m)
  have h2 := eq_At_to_region_sep (n := encS.length) rfl
    (by fperm h1 : (Eq (encS.At (pTmp + 2#64 + BitVec.ofNat 64 encR.length)) ⋆ _) m)
  have hspA : region (pTmp + 2#64) (encR.length + encS.length) =
      (region (pTmp + 2#64) encR.length ⋆
        region (pTmp + 2#64 + BitVec.ofNat 64 encR.length) encS.length) :=
    region_split (a := pTmp + 2#64) (n1 := encR.length) (n2 := encS.length) (by omega)
  have hspB : region pTmp tot = (region pTmp 2 ⋆
    region (pTmp + 2#64) (encR.length + encS.length)) :=
    region_split (a := pTmp) (n1 := 2) (n2 := encR.length + encS.length) (by omega)
  have hspC : region (pTmp + BitVec.ofNat 64 tot) (72 - tot) =
      (region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length)
        (35 - encS.length) ⋆
       region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + 35#64) (35 - encR.length)) := by
    have h := region_split (a := pTmp + BitVec.ofNat 64 tot)
      (n1 := 35 - encS.length) (n2 := 35 - encR.length) (by omega)
    rw [show (35 - encS.length) + (35 - encR.length) = 72 - tot by omega, haT2] at h
    rw [h, haT]
  have hspD : region pTmp 72 = (region pTmp tot ⋆ region (pTmp + BitVec.ofNat 64 tot) (72 - tot)) :=
    by
    have h := region_split (a := pTmp) (n1 := tot) (n2 := 72 - tot) (by omega)
    rw [show tot + (72 - tot) = 72 by omega] at h; exact h
  rw [hspD, hspB, hspA, hspC]; fperm h2

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_sig_der_encode`. -/
public theorem bssl_ecdsa_sig_der_encode_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hSVal : Γ.Has "p256_scalar_valid" p256ScalarValidSpec)
    (hWInt : Γ.Has "ecdsa_der_write_int32" (ecdsaDerWriteInt32Spec ro))
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslEcdsaSigDerEncodeSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_sig_der_encode_body a m Q X := by
  rintro ⟨rsPtr, outDerPtr, outCap, outLenPtr, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaSigDerEncodeSpec at hspec
  dsimp only at hspec
  refine Base.wp_to_wpRoInd ?_
  unfold Func.wp bssl_ecdsa_sig_der_encode_body
  by_cases hol0 : outLenPtr = 0#64
  · rw [ite_eq_left hol0] at hspec; subst hol0
    dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    intro ⟨J, ⟨⟩⟩ hJ
    refine ⟨fun ht => absurd ht (by decide), fun _ => hJ.1 () m ?_⟩
    dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    by_cases hr0 : rsPtr = 0#64
    · subst hr0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hr0, fun _ => ?_⟩
      by_cases hd0 : outDerPtr = 0#64
      · subst hd0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hd0, fun _ => ?_⟩
        exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hol0] at hspec
    have holNe : (outLenPtr != (0 : BitVec 64)) = true := bne_iff_ne.mpr hol0
    by_cases hBad : rsPtr = 0#64 ∨ outDerPtr = 0#64
    · rw [ite_eq_left hBad] at hspec
      obtain ⟨R, hm0, hQ⟩ := hspec
      obtain ⟨vL0, hmL0⟩ := region_to_cell64 hm0
      obtain ⟨hstL, hm1⟩ := store_cell64 0#64 hmL0
      dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      intro ⟨J, ⟨⟩⟩ hJ
      refine ⟨fun _ => ⟨hstL, hJ.1 () _ ?_⟩, fun hf => absurd (holNe.symm.trans hf) (by decide)⟩
      dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      have hQ1 := hQ _ hm1
      by_cases hr0 : rsPtr = 0#64
      · subst hr0; exact ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hr0, fun _ => ?_⟩
        have hd0 : outDerPtr = 0#64 := hBad.resolve_left hr0; subst hd0
        exact ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩
    · rw [ite_eq_right hBad] at hspec
      obtain ⟨rsBs, R, hrsL, hm0, hrsR, hQ⟩ := hspec
      have hrNe : rsPtr ≠ 0#64 := fun h => hBad (Or.inl h)
      have hdNe : outDerPtr ≠ 0#64 := fun h => hBad (Or.inr h)
      obtain ⟨vL0, hmL0⟩ := region_to_cell64 (by fperm hm0 :
        (region outLenPtr 8 ⋆ (region outDerPtr outCap.toNat ⋆ R)) m)
      obtain ⟨hstL, hm1⟩ := store_cell64 0#64 hmL0
      let m1 := storeMem m i64 outLenPtr 0#64
      -- Step outer null guard with single-head `rw [wp.eq_def]; dsimp only` so `.stackalloc` stays
      -- folded!
      rw [wp.eq_def]; dsimp only
      intro ⟨J, ⟨⟩⟩ hJ
      iterate 2 (rw [wp.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
        lift2, liftCmp, CmpOp.evalBits, i32, i64])
      refine ⟨fun _ => ?_, fun hf => absurd (holNe.symm.trans hf) (by decide)⟩
      iterate 2 (rw [wp.eq_def]; dsimp only [vals, Arg.val])
      refine ⟨hstL, hJ.1 () m1 ?_⟩
      iterate 2 (rw [wp.eq_def]; dsimp only [Blocks.get, op2, Op.wp, OpCode.wp, vals, Arg.val,
        lift2, liftCmp, CmpOp.evalBits, i64])
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hrNe, fun _ => ?_⟩
      iterate 2 (rw [wp.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64])
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hdNe, fun _ => ?_⟩
      iterate 2 (rw [wp.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64])
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hol0, fun _ => ?_⟩
      -- Stackalloc `r_le[32]`, `s_le[32]`
      refine wp_sa_z1 32 3 hm1 fun pRle m2 hm2 dR hdR => ?_
      refine wp_sa_z1 32 3 hm2 fun pSle m3 hm3 dS hdS => ?_
      let X2 : XPost := fun g cs xs mo => ((X g cs xs ⋆ region pRle 32) ⋆ region pSle 32) mo
      let rBe := rsBs.take 32
      let sBe := rsBs.drop 32
      have hrBeL : rBe.length = 32 := by simp [rBe, hrsL]
      have hsBeL : sBe.length = 32 := by simp [sBe, hrsL]
      have hrR : ∀ mr, R mr → EcdsaRamReadable mr rsPtr rBe := fun mr hmr => by
        have h := ecdsaRamReadable_slice (hrsR mr hmr) (off := 0) (len := 32) (by omega) (by omega)
        simpa [rBe] using h
      have hsR : ∀ mr, R mr → EcdsaRamReadable mr (rsPtr + 32#64) sBe := fun mr hmr => by
        have h := ecdsaRamReadable_slice (hrsR mr hmr) (off := 32) (len := 32) (by omega) (by omega)
        rw [List.take_of_length_le (by simp [hrsL])] at h; exact h
      have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
      -- 1. `p256_be32_swap(pRle, rsPtr)`
      iterate 3 (rw [wp.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
        lift2, i32, i64])
      rw [hse0, BitVec.add_zero]
      obtain ⟨P1, E1, hC1, hP1, hE1⟩ := swap_into_region_wp (X := X2)
        (A := region pSle 32 ⋆ cell64 outLenPtr 0#64 ⋆ region outDerPtr outCap.toNat)
        hSwap hrBeL hrR (by fperm hm3)
      refine ⟨P1, E1, hC1, fun ⟨⟩ m4 hm4' => ?_, hE1⟩
      have hm4 := hP1 () m4 hm4'
      -- 2. `p256_be32_swap(pSle, rsPtr + 32)`
      iterate 4 (rw [wp.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
        lift2, i32, i64])
      rw [hse0, BitVec.add_zero]
      obtain ⟨P2, E2, hC2, hP2, hE2⟩ := swap_into_region_wp (X := X2)
        (A := Eq (rBe.reverse.At pRle) ⋆ cell64 outLenPtr 0#64 ⋆ region outDerPtr outCap.toNat)
        hSwap hsBeL hsR (by fperm hm4)
      refine ⟨P2, E2, hC2, fun ⟨⟩ m5 hm5' => ?_, hE2⟩
      have hm5 := hP2 () m5 hm5'
      -- 3. `p256_scalar_valid(pRle)`
      obtain ⟨rLimbs, hrLimbsL, hrLimbsV, hm5R⟩ := bytes32_to_array64_val
        (by simp [hrBeL]) (by fperm hm5 : (Eq (rBe.reverse.At pRle) ⋆ _) m5)
      obtain ⟨sLimbs, hsLimbsL, hsLimbsV, hm5RS⟩ := bytes32_to_array64_val
        (by simp [hsBeL]) (by fperm hm5R : (Eq (sBe.reverse.At pSle) ⋆ _) m5)
      rw [littleEndian_reverse_eq_beToNat] at hrLimbsV hsLimbsV
      have hBack2 : ∀ (rc : BitVec 32) mf,
          (array64 pRle rLimbs ⋆ array64 pSle sLimbs ⋆
            (region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) mf →
          (∀ m', (region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (rc, ()) m') →
          ∃ m', (Eq m' ⋆ region pSle 32) mf ∧
            ∃ m'', (Eq m'' ⋆ region pRle 32) m' ∧ Q (rc, ()) m'' := by
        intro rc mf hmf hq
        have h1 := array64_to_region_sep (xs := sLimbs) (by rw [hsLimbsL]) (by decide)
          (by fperm hmf : (array64 pSle sLimbs ⋆ _) mf)
        have h2 := array64_to_region_sep (xs := rLimbs) (by rw [hrLimbsL]) (by decide)
          (by fperm h1 : (array64 pRle rLimbs ⋆ _) mf)
        obtain ⟨m', hm', hp'⟩ := sep_exists_split (by fperm h2 :
          ((region pRle 32 ⋆ (region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) ⋆
            region pSle 32) mf)
        obtain ⟨m'', hm'', hp''⟩ := sep_exists_split (by fperm hp' :
          ((region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) ⋆ region pRle 32) m')
        exact ⟨m', hm', m'', hm'', hq m'' hp''⟩
      iterate 3 (rw [wp.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
        lift2, i32, i64])
      rw [hse0, BitVec.add_zero]
      refine ⟨fun r m6 => r.1 = (if ordScalarValid (ecdsaBeToNat rBe) then 1#64 else 0#64) ∧
          m6 = m5, X2,
        hSVal _ _ _ _ ⟨rLimbs, _, hrLimbsL, by fperm hm5RS,
          by rw [hrLimbsV]; exact ⟨rfl, rfl⟩⟩,
        fun ⟨r1, ⟨⟩⟩ m6 ⟨hr1, hm6⟩ => ?_, fun _ _ _ _ hx => hx⟩
      subst hr1; rw [hm6]
      iterate 2 (rw [wp.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64])
      by_cases hrv : ordScalarValid (ecdsaBeToNat rBe) = true
      · simp only [hrv, ↓reduceIte]
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        -- 4. `p256_scalar_valid(pSle)`
        iterate 3 (rw [wp.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
          lift2, i32, i64])
        rw [hse0, BitVec.add_zero]
        refine ⟨fun r m6 => r.1 = (if ordScalarValid (ecdsaBeToNat sBe) then 1#64 else 0#64) ∧
            m6 = m5, X2,
          hSVal _ _ _ _ ⟨sLimbs, _, hsLimbsL, by fperm hm5RS,
            by rw [hsLimbsV]; exact ⟨rfl, rfl⟩⟩,
          fun ⟨r2, ⟨⟩⟩ m6 ⟨hr2, hm6⟩ => ?_, fun _ _ _ _ hx => hx⟩
        subst hr2; rw [hm6]
        iterate 2 (rw [wp.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i64])
        by_cases hsv : ordScalarValid (ecdsaBeToNat sBe) = true
        · simp only [hsv, ↓reduceIte]
          refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          -- 5. Stackalloc `tmp[72]` (`wp_sa_z1 72 8`)
          refine wp_sa_z1 72 8 hm5RS fun pTmp m6 hm6 dT hdT => ?_
          let X3 : XPost := fun g cs xs mo => (X2 g cs xs ⋆ region pTmp 72) mo
          let encR := ecdsaDerEncodeInt32 rBe
          let encS := ecdsaDerEncodeInt32 sBe
          have hrb1 : 3 ≤ encR.length := (derEncodeInt32_len_bounds hrBeL).1
          have hrb2 : encR.length ≤ 35 := (derEncodeInt32_len_bounds hrBeL).2
          have hsb1 : 3 ≤ encS.length := (derEncodeInt32_len_bounds hsBeL).1
          have hsb2 : encS.length ≤ 35 := (derEncodeInt32_len_bounds hsBeL).2
          let body := encR ++ encS
          let derBs := 0x30 :: UInt8.ofNat body.length :: body
          have hderEq : ecdsaDerEncodeSig rsBs = some derBs := by
            unfold ecdsaDerEncodeSig
            have hne64 : (rsBs.length != 64) = false := by simp [hrsL]
            simp only [hne64, Bool.false_eq_true, ↓reduceIte]
            change (if !ordScalarValid (ecdsaBeToNat rBe) ||
                !ordScalarValid (ecdsaBeToNat sBe) then none else some derBs) = some derBs
            simp only [hrv, hsv, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [hderEq] at hQ
          have htotL : derBs.length = 2 + (encR.length + encS.length) := by
            simp [derBs, body, List.length_append]; omega
          -- Split `region pTmp 72` into `2 + 35 + 35`
          have htmpSp : (region pTmp 2 ⋆ region (pTmp + 2#64) 35 ⋆
              region (pTmp + 37#64) 35 ⋆
              (array64 pRle rLimbs ⋆ array64 pSle sLimbs ⋆
                region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m6 := by
            have h1 := region_split_sep (p := pTmp) (a := 2) (b := 70) (by decide)
              (by fperm hm6 : (region pTmp 72 ⋆ _) m6)
            have h2 := region_split_sep (p := pTmp + 2#64) (a := 35) (b := 35) (by decide)
              (by fperm h1 : (region (pTmp + 2#64) 70 ⋆ _) m6)
            rw [show pTmp + 2#64 + 35#64 = pTmp + 37#64 by bv_omega] at h2
            fperm h2
          -- 6. `ecdsa_der_write_int32(pTmp + 2, rsPtr)`
          dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          have hse2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
          rw [hse2]
          have hfrR : EcdsaFrameReadable ro m6
              (region pTmp 2 ⋆ region (pTmp + 37#64) 35 ⋆ array64 pRle rLimbs ⋆
                array64 pSle sLimbs ⋆ region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)
              rsPtr rBe := Or.inl fun mr hmr => by
            obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hmr : (R ⋆ _) mr)
            obtain ⟨R0, hR0⟩ := hrR mR hmRP
            exact ⟨R0 ⋆ _, by have h := sep_subst_eq_l hmREq hR0; fperm h⟩
          refine ⟨fun r m7 => r.1 = BitVec.ofNat 64 encR.length ∧
              (Eq (encR.At (pTmp + 2#64)) ⋆
                region (pTmp + 2#64 + BitVec.ofNat 64 encR.length) (35 - encR.length) ⋆
                region pTmp 2 ⋆ region (pTmp + 37#64) 35 ⋆ array64 pRle rLimbs ⋆
                array64 pSle sLimbs ⋆ region outDerPtr outCap.toNat ⋆
                cell64 outLenPtr 0#64 ⋆ R) m7, X3,
            hWInt _ _ _ _ ⟨rBe, _, hrBeL, by fperm htmpSp, hfrR, fun m7 hm7 => ⟨rfl, by fperm hm7⟩⟩,
            fun ⟨rLen, ⟨⟩⟩ m7 ⟨hrLen, hm7⟩ => ?_, fun _ _ _ _ hx => hx⟩
          subst hrLen
          -- Merge `region (pTmp + 2 + encR.length) (35 - encR.length)` + `region (pTmp + 37) 35`
          -- into `region (pTmp + 2 + encR.length) 35 ⋆ region (pTmp + 2 + encR.length + 35) (35 -
          -- encR.length)`
          have hm7S : (region (pTmp + (2 : BitVec 64) + BitVec.ofNat 64 encR.length) 35 ⋆
              region (pTmp + (2 : BitVec 64) + BitVec.ofNat 64 encR.length + 35#64)
                (35 - encR.length) ⋆
              Eq (encR.At (pTmp + 2#64)) ⋆ region pTmp 2 ⋆ array64 pRle rLimbs ⋆
              array64 pSle sLimbs ⋆ region outDerPtr outCap.toNat ⋆
              cell64 outLenPtr 0#64 ⋆ R) m7 := by
            have ha1 : pTmp + 2#64 + BitVec.ofNat 64 encR.length +
                BitVec.ofNat 64 (35 - encR.length) = pTmp + 37#64 := by
              rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hmerge : (region (pTmp + 2#64 + BitVec.ofNat 64 encR.length)
                ((35 - encR.length) + 35) ⋆
                (Eq (encR.At (pTmp + 2#64)) ⋆ region pTmp 2 ⋆ array64 pRle rLimbs ⋆
                  array64 pSle sLimbs ⋆ region outDerPtr outCap.toNat ⋆
                  cell64 outLenPtr 0#64 ⋆ R)) m7 := by
              rw [region_split (a := pTmp + 2#64 + BitVec.ofNat 64 encR.length) (by omega), ha1]
              fperm hm7
            rw [show (35 - encR.length) + 35 = 35 + (35 - encR.length) by omega] at hmerge
            have hsp := region_split_sep (p := pTmp + 2#64 + BitVec.ofNat 64 encR.length)
              (a := 35) (b := 35 - encR.length) (by omega) hmerge
            fperm hsp
          -- 7. `ecdsa_der_write_int32(pTmp + (2 + r_len), rsPtr + 32)`
          have hfrS : EcdsaFrameReadable ro m7
              (region (pTmp + (2 : BitVec 64) + BitVec.ofNat 64 encR.length + 35#64)
                (35 - encR.length) ⋆
                Eq (encR.At (pTmp + 2#64)) ⋆ region pTmp 2 ⋆ array64 pRle rLimbs ⋆
                array64 pSle sLimbs ⋆ region outDerPtr outCap.toNat ⋆
                cell64 outLenPtr 0#64 ⋆ R)
              (rsPtr + 32#64) sBe := Or.inl fun mr hmr => by
            obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hmr : (R ⋆ _) mr)
            obtain ⟨R0, hR0⟩ := hsR mR hmRP
            exact ⟨R0 ⋆ _, by have h := sep_subst_eq_l hmREq hR0; fperm h⟩
          have haddS : pTmp + ((2 : BitVec 64) + BitVec.ofNat 64 encR.length) =
              pTmp + (2 : BitVec 64) + BitVec.ofNat 64 encR.length := by bv_omega
          rw [haddS]
          refine ⟨fun r m8 => r.1 = BitVec.ofNat 64 encS.length ∧
              (Eq (encS.At (pTmp + 2#64 + BitVec.ofNat 64 encR.length)) ⋆
                region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length)
                  (35 - encS.length) ⋆
                region (pTmp + 2#64 + BitVec.ofNat 64 encR.length + 35#64) (35 - encR.length) ⋆
                Eq (encR.At (pTmp + 2#64)) ⋆ region pTmp 2 ⋆ array64 pRle rLimbs ⋆
                array64 pSle sLimbs ⋆ region outDerPtr outCap.toNat ⋆
                cell64 outLenPtr 0#64 ⋆ R) m8, X3,
            hWInt _ _ _ _ ⟨sBe, _, hsBeL, by fperm hm7S, hfrS, fun m8 hm8 => ⟨rfl, by fperm hm8⟩⟩,
            fun ⟨sLen, ⟨⟩⟩ m8 ⟨hsLen, hm8⟩ => ?_, fun _ _ _ _ hx => hx⟩
          subst hsLen
          -- Collapse trailing regions back into `region (pTmp + total) (72 - total)`
          have hbodyAdd : BitVec.ofNat 64 encR.length + BitVec.ofNat 64 encS.length =
              BitVec.ofNat 64 body.length := by
            apply BitVec.eq_of_toNat_eq; simp [body, BitVec.toNat_add, BitVec.toNat_ofNat]
          have htotAdd : (2 : BitVec 64) + (BitVec.ofNat 64 encR.length +
            BitVec.ofNat 64 encS.length) =
              BitVec.ofNat 64 derBs.length := by
            rw [hbodyAdd, htotL]; apply BitVec.eq_of_toNat_eq
            simp [body, BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [htotAdd]
          by_cases hfit : derBs.length ≤ outCap.toNat
          · have hgtF : outCap.ult (BitVec.ofNat 64 derBs.length) = false := by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : derBs.length < 2 ^ 64), decide_eq_false_iff_not]
              omega
            refine ⟨fun ht => absurd (hgtF.symm.trans ht) (by decide), fun _ => ?_⟩
            -- Write `tmp[0] = 0x30`, `tmp[1] = body_len`, memcpy `tmp[0..total)` -> `outDerPtr`,
            -- `*outLenPtr = total`
            have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
            simp only [hse0, hse1, BitVec.add_zero]
            obtain ⟨h20, hh20L, hm8H⟩ := sep_region_to_bytes (by fperm hm8 : (region pTmp 2 ⋆ _) m8)
            obtain ⟨hs0, hm9_0⟩ := Base.store_byte_off pTmp h20 2 0
              (BitVec.setWidth 8 (48 : BitVec 32)) _ m8 hh20L
              (by decide) (by decide) hm8H
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs0 hm9_0
            let blBv : BitVec 8 := BitVec.setWidth 8 (BitVec.ofNat 64 encR.length +
              BitVec.ofNat 64 encS.length)
            obtain ⟨hs1, hm9_1⟩ := Base.store_byte_off pTmp _ 2 1 blBv _ _ (by simp [hh20L])
              (by decide) (by decide) hm9_0
            refine ⟨hs0, hs1, ?_⟩
            have hblU8 : UInt8.ofNat blBv.toNat = UInt8.ofNat body.length := by
              apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              simp [blBv, hbodyAdd, BitVec.toNat_ofNat, body]
            have hhdr2 : (h20.set 0 (UInt8.ofNat (BitVec.setWidth 8 (48 : BitVec 32)).toNat)).set 1
                (UInt8.ofNat blBv.toNat) = [0x30, UInt8.ofNat body.length] := by
              rcases h20 with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at hh20L; done)
              simp [hblU8]
            rw [hhdr2] at hm9_1
            let m9_1 := storeMem (storeMem m8 i8 pTmp (BitVec.setWidth 8 (48 : BitVec 32)))
              i8 (pTmp + 1#64) blBv
            -- Assemble `Eq (derBs.At pTmp) ⋆ region (pTmp + total) (72 - total)`
            have hm9Der : (Eq (derBs.At pTmp) ⋆
                region (pTmp + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                region outDerPtr derBs.length ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length) (outCap.toNat - derBs.length) ⋆
                cell64 outLenPtr 0#64 ⋆ array64 pRle rLimbs ⋆ array64 pSle sLimbs ⋆ R) m9_1 := by
              have h := der_encode_assemble_buf hrb1 hrb2 hsb1 hsb2 hfit
                (F := cell64 outLenPtr 0#64 ⋆ array64 pRle rLimbs ⋆ array64 pSle sLimbs ⋆ R)
                (by fperm hm9_1)
              dsimp only at h; fperm h
            -- 8. `bssl_memcpy_u8(outDerPtr, pTmp, total)`
            refine ⟨fun _ m10 => (Eq (derBs.At outDerPtr) ⋆
                (Eq (derBs.At pTmp) ⋆
                  region (pTmp + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                  region (outDerPtr + BitVec.ofNat 64 derBs.length) (outCap.toNat - derBs.length) ⋆
                  cell64 outLenPtr 0#64 ⋆ array64 pRle rLimbs ⋆ array64 pSle sLimbs ⋆ R)) m10, X3,
              hCpy _ _ _ _ (Or.inr (Or.inr ⟨derBs, _,
                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : derBs.length < 2 ^ 64)],
                by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : derBs.length < 2 ^ 64)]
                  fperm hm9Der,
                Or.inl fun mr hmr =>
                  ⟨region (pTmp + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                    region (outDerPtr + BitVec.ofNat 64 derBs.length) (outCap.toNat -
                      derBs.length) ⋆
                    cell64 outLenPtr 0#64 ⋆ array64 pRle rLimbs ⋆ array64 pSle sLimbs ⋆ R,
                   by fperm hmr⟩, fun _ h => h⟩)),
              fun ⟨⟩ m10 hm10 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm10
            -- 9. `*outLenPtr = total` and release `pTmp`, `pSle`, `pRle`
            obtain ⟨hsOutL, hm11⟩ := store_cell64 (BitVec.ofNat 64 derBs.length)
              (by fperm hm10 : (cell64 outLenPtr 0#64 ⋆ _) m10)
            refine ⟨hsOutL, ?_⟩
            dsimp only at hQ; rw [ite_eq_left hfit] at hQ
            let m11 := storeMem m10 i64 outLenPtr (BitVec.ofNat 64 derBs.length)
            have htmpBack : (region pTmp 72 ⋆ region pRle 32 ⋆ region pSle 32 ⋆
                (Eq (derBs.At outDerPtr) ⋆
                  region (outDerPtr + BitVec.ofNat 64 derBs.length) (outCap.toNat - derBs.length) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R)) m11 := by
              have h1 := eq_At_to_region_sep (n := derBs.length) rfl
                (by fperm hm11 : (Eq (derBs.At pTmp) ⋆ _) m11)
              have h2 : (region pTmp 72 ⋆
                  (Eq (derBs.At outDerPtr) ⋆
                    region (outDerPtr + BitVec.ofNat 64 derBs.length) (outCap.toNat -
                      derBs.length) ⋆
                    cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆
                    array64 pRle rLimbs ⋆ array64 pSle sLimbs ⋆ R)) m11 := by
                have hsp72 : region pTmp 72 = (region pTmp derBs.length ⋆
                    region (pTmp + BitVec.ofNat 64 derBs.length) (72 - derBs.length)) := by
                  have h := region_split (a := pTmp) (n1 := derBs.length) (n2 :=
                    72 - derBs.length) (by omega)
                  rw [show derBs.length + (72 - derBs.length) = 72 by omega] at h; exact h
                rw [hsp72]; fperm h1
              have h3 := array64_to_region_sep (xs := rLimbs) (by rw [hrLimbsL]) (by decide)
                (by fperm h2 : (array64 pRle rLimbs ⋆ _) m11)
              have h4 := array64_to_region_sep (xs := sLimbs) (by rw [hsLimbsL]) (by decide)
                (by fperm h3 : (array64 pSle sLimbs ⋆ _) m11)
              fperm h4
            obtain ⟨mT, hmT, hpT⟩ := sep_exists_split (by fperm htmpBack : (_ ⋆ region pTmp 72) m11)
            obtain ⟨mS, hmS, hpS⟩ := sep_exists_split (by fperm hpT : (_ ⋆ region pSle 32) mT)
            obtain ⟨mR', hmR', hpR'⟩ := sep_exists_split (by fperm hpS : (_ ⋆ region pRle 32) mS)
            exact hdT (1#32, ()) m11 (Eq mT) hmT fun m1 hm1 => by
              subst hm1; dsimp only [wp, vals, Arg.val]
              exact hdS (1#32, ()) mT (Eq mS) hmS fun m2 hm2 => by
                subst hm2; dsimp only [wp, vals, Arg.val]
                exact hdR (1#32, ()) mS (Eq mR') hmR' fun m3 hm3 => by
                  subst hm3; exact hQ mR' (by fperm hpR')
          · have hgtT : outCap.ult (BitVec.ofNat 64 derBs.length) = true := by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : derBs.length < 2 ^ 64), decide_eq_true_eq]
              omega
            refine ⟨fun _ => ?_, fun hf => absurd (hgtT.symm.trans hf) (by decide)⟩
            dsimp only at hQ; rw [ite_eq_right hfit] at hQ
            have htmpBack : (region pTmp 72 ⋆
                (array64 pRle rLimbs ⋆ array64 pSle sLimbs ⋆
                  (region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R))) m8 :=
              der_encode_reclaim_tmp_fail hrb1 hrb2 hsb1 hsb2 (by fperm hm8)
            obtain ⟨mT, hmT, hpT⟩ := sep_exists_split (by fperm htmpBack : (_ ⋆ region pTmp 72) m8)
            obtain ⟨m', hm', m'', hm'', hq''⟩ := hBack2 0#32 mT (by fperm hpT) hQ
            exact hdT (0#32, ()) m8 (Eq mT) hmT fun m1 hm1 => by
              subst hm1; dsimp only [wp, vals, Arg.val]
              exact hdS (0#32, ()) mT (Eq m') hm' fun m2 hm2 => by
                subst hm2; dsimp only [wp, vals, Arg.val]
                exact hdR (0#32, ()) m' (Eq m'') hm'' fun m3 hm3 => by
                  subst hm3; exact hq''
        · simp only [Bool.not_eq_true] at hsv
          simp only [hsv, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          rw [wp.eq_def]; dsimp only [vals, Arg.val]
          have hnone : ecdsaDerEncodeSig rsBs = none := by
            unfold ecdsaDerEncodeSig; simp [hrsL, hsv, sBe]
          rw [hnone] at hQ
          obtain ⟨m', hm', m'', hm'', hq''⟩ := hBack2 0#32 m5 (by fperm hm5RS) hQ
          exact hdS (0#32, ()) m5 (Eq m') hm' fun m1 hm1 => by
            subst hm1
            rw [wp.eq_def]; dsimp only [vals, Arg.val]
            exact hdR (0#32, ()) m' (Eq m'') hm'' fun m2 hm2 => by
              subst hm2; exact hq''
      · simp only [Bool.not_eq_true] at hrv
        simp only [hrv, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        rw [wp.eq_def]; dsimp only [vals, Arg.val]
        have hnone : ecdsaDerEncodeSig rsBs = none := by
          unfold ecdsaDerEncodeSig; simp [hrsL, hrv, rBe]
        rw [hnone] at hQ
        obtain ⟨m', hm', m'', hm'', hq''⟩ := hBack2 0#32 m5 (by fperm hm5RS) hQ
        exact hdS (0#32, ()) m5 (Eq m') hm' fun m1 hm1 => by
          subst hm1
          rw [wp.eq_def]; dsimp only [vals, Arg.val]
          exact hdR (0#32, ()) m' (Eq m'') hm'' fun m2 hm2 => by
            subst hm2; exact hq''

#assert_std3 bssl_ecdsa_sig_der_encode_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
