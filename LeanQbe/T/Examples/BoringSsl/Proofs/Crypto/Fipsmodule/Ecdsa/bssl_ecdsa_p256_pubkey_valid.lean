/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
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
# FrameCalc WP Proof for `bssl_ecdsa_p256_pubkey_valid`

Proves `bssl_ecdsa_p256_pubkey_valid_wp` against `bsslEcdsaP256PubkeyValidSpec ro`, refining
`Ref.ecdsaP256DecodePubSec1` via `p256_be32_swap`, `ecdsa_u8_to_u64x4`, `ecdsa_fe_lt_p256`, and
`p256_point_on_curve`.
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
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem littleEndian_reverse_eq_beToNat (bs : List UInt8) :
    littleEndian bs.reverse = ecdsaBeToNat bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    rw [List.reverse_cons, littleEndian_append, List.length_reverse, ih, ecdsaBeToNat_cons]
    simp only [littleEndian, Nat.mul_zero, Nat.add_zero]
    rw [show (2 : Nat) ^ (8 * tl.length) = 256 ^ tl.length by
      rw [Nat.pow_mul], Nat.mul_comm, Nat.add_comm]

private theorem sep_eq_slice_split {A : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m m_all : Mem 64} (hm : (A ⋆ Eq m) m_all) (hread : EcdsaRamReadable m p bs) :
    ∃ m_r, (A ⋆ Eq (bs.At p) ⋆ Eq m_r) m_all ∧
      ∀ (B : Mem 64 → Prop) m', (B ⋆ Eq (bs.At p) ⋆ Eq m_r) m' → (B ⋆ Eq m) m' := by
  obtain ⟨R0, hR0⟩ := hread
  obtain ⟨ml, mr, hu, hd, hml, _⟩ := sep_iff.mp hR0
  refine ⟨mr, ?_, fun B m' hm' => ?_⟩
  · have hEq : (Eq (bs.At p) ⋆ Eq mr) m := sep_iff.mpr ⟨ml, mr, hu, hd, hml, rfl⟩
    have h := sep_subst_eq_l (by fperm hm : (Eq m ⋆ A) m_all) hEq
    fperm h
  · have hEq : ∀ m0, (Eq (bs.At p) ⋆ Eq mr) m0 → Eq m m0 := by
      intro m0 hm0; obtain ⟨a, b, hu0, _, ha, hb⟩ := sep_iff.mp hm0
      rw [← hu0, ← hu, ← ha, hml, ← hb]
    have h := sep_mono hEq (by fperm hm' : ((Eq (bs.At p) ⋆ Eq mr) ⋆ B) m')
    fperm h

private theorem region192_to_wsMem6 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 192 ⋆ R) m) : (wsMem 6 p ⋆ R) m := by
  have hgo : ∀ (k : Nat) (_hk : 32 * k ≤ 2 ^ 64) (q : BitVec 64) (F : Mem 64 → Prop) (ml : Mem 64),
      (region q (32 * k) ⋆ F) ml → (wsMem k q ⋆ F) ml := by
    intro k; induction k with
    | zero =>
      intro _ q F ml hml
      simpa only [Nat.mul_zero, region_zero, wsMem] using hml
    | succ k ih =>
      intro hk q F ml hml
      rw [show 32 * (k + 1) = 32 + 32 * k by omega] at hml
      have hsp := region_split_sep (p := q) (a := 32) (b := 32 * k) (by omega) hml
      obtain ⟨v0, v1, v2, v3, hv⟩ := region32_to_array64 (by fperm hsp)
      have hfe : (feAny q ⋆ (region (q + 32#64) (32 * k) ⋆ F)) ml :=
        sep_mono (fun _ h => ⟨[v0, v1, v2, v3], rfl, h⟩) (by fperm hv)
      have hrec := ih (by omega) (q + 32#64) (feAny q ⋆ F) ml (by fperm hfe)
      unfold wsMem; fperm hrec
  exact hgo 6 (by decide) p R m hm

private theorem wsMem6_to_region192 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (wsMem 6 p ⋆ R) m) : (region p 192 ⋆ R) m := by
  have hgo : ∀ (k : Nat) (_hk : 32 * k ≤ 2 ^ 64) (q : BitVec 64) (F : Mem 64 → Prop) (ml : Mem 64),
      (wsMem k q ⋆ F) ml → (region q (32 * k) ⋆ F) ml := by
    intro k; induction k with
    | zero =>
      intro _ q F ml hml
      simpa only [Nat.mul_zero, region_zero, wsMem] using hml
    | succ k ih =>
      intro hk q F ml hml
      unfold wsMem at hml
      have hfe : (region q 32 ⋆ (wsMem k (q + 32#64) ⋆ F)) ml :=
        sep_mono (fun _ (h : feAny q _) => by
          obtain ⟨xs, hxl, hxa⟩ := h
          have h1 := array64_to_region_sep (p := q) (R := emp) (by omega : 8 * xs.length = 32)
            (by decide) (by simpa [sep_emp] using hxa)
          simpa [sep_emp] using h1) (by fperm hml)
      have hrec := ih (by omega) (q + 32#64) (region q 32 ⋆ F) ml (by fperm hfe)
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, region_split (a := q) (by omega)]
      fperm hrec
  exact hgo 6 (by decide) p R m hm

private theorem p256_be32_swap_step {ro : RoState} {Γ : Env} {X : XPost}
    {dst src : BitVec 64} {bs : List UInt8} {A : Mem 64 → Prop} {m m0 : Mem 64}
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hbsL : bs.length = 32) (hread : EcdsaRamReadable m src bs)
    (hm0 : (region dst 32 ⋆ A ⋆ Eq m) m0) (hd0 : m0.inter ro.mem = ∅) :
    ∃ P E,
      Γ "p256_be32_swap" [i64, i64] [] (dst, src, ()) m0 P E ∧
      (∀ r m1, P r m1 → (Eq (bs.reverse.At dst) ⋆ A ⋆ Eq m) m1 ∧ m1.inter ro.mem = ∅) ∧
      (∀ g cs xs m1, E g cs xs m1 → X g cs xs m1) := by
  obtain ⟨m_r, hmSp, hRejoin⟩ := sep_eq_slice_split (by fperm hm0 : ((region dst 32 ⋆ A) ⋆ Eq m) m0)
    hread
  obtain ⟨oldBs, holdL, hmAt⟩ := sep_region_to_bytes (by fperm hmSp :
    (region dst 32 ⋆ (Eq (bs.At src) ⋆ (A ⋆ Eq m_r))) m0)
  obtain ⟨mA, hmAEq, hmAPred⟩ := sep_exists_split (by fperm hmAt :
    ((A ⋆ Eq m_r) ⋆ (Eq (bs.At src) ⋆ Eq (oldBs.At dst))) m0)
  obtain ⟨mRest, hmRestEq, hmRestP⟩ := sep_exists_split (by fperm hmAEq :
    ((Eq (bs.At src) ⋆ Eq mA) ⋆ Eq (oldBs.At dst)) m0)
  refine ⟨fun _ m1 => (Eq (bs.reverse.At dst) ⋆ A ⋆ Eq m) m1 ∧ m1.inter ro.mem = ∅, X,
    hSwap _ _ _ _ (Or.inl ⟨oldBs, bs, Eq mA, holdL, hbsL, by fperm hmAEq, fun m1 hm1 => by
      have hm1Rest : (Eq (bs.reverse.At dst) ⋆ Eq mRest) m1 := by
        have hEq : ∀ mf, (Eq (bs.At src) ⋆ Eq mA) mf → Eq mRest mf := by
          intro mf hmf
          obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hmRestP
          obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hmf
          rw [← hu2, ← hu1, ← ha2, ← ha1, ← hb2, ← hb1]
        have h := sep_mono hEq (by fperm hm1 : ((Eq (bs.At src) ⋆ Eq mA) ⋆
          Eq (bs.reverse.At dst)) m1)
        fperm h
      have hd1 : m1.inter ro.mem = ∅ :=
        sep_inter_empty_replace (by rw [holdL, List.length_reverse, hbsL]) hd0
          (by fperm hmRestEq) hm1Rest
      have hm1Full : (Eq (bs.reverse.At dst) ⋆ Eq (bs.At src) ⋆ A ⋆ Eq m_r) m1 := by
        have h := sep_subst_eq_l (by fperm hm1 : (Eq mA ⋆ (Eq (bs.reverse.At dst) ⋆
          Eq (bs.At src))) m1)
          hmAPred
        fperm h
      exact ⟨by
        have hr := hRejoin (Eq (bs.reverse.At dst) ⋆ A) m1 (by fperm hm1Full)
        fperm hr, hd1⟩⟩),
    fun _ _ h => h, fun _ _ _ _ hx => hx⟩

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_p256_pubkey_valid`. -/
public theorem bssl_ecdsa_p256_pubkey_valid_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hToU64 : Γ.Has "ecdsa_u8_to_u64x4" (ecdsaU8ToU64x4Spec ro))
    (hLtP : Γ.Has "ecdsa_fe_lt_p256" (ecdsaFeLtP256Spec ro))
    (hOnC : Γ.Has "p256_point_on_curve" p256PointOnCurveSpec) :
    ∀ a m Q X, bsslEcdsaP256PubkeyValidSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_p256_pubkey_valid_body a m Q X := by
  rintro ⟨pubPtr, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaP256PubkeyValidSpec at hspec
  dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_p256_pubkey_valid_body
  by_cases hp0 : pubPtr = 0#64
  · rw [ite_eq_left hp0] at hspec
    subst hp0
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i64]
    exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hp0] at hspec
    obtain ⟨hRo, hdisj, pubBs, hpubL, hpubR, hQ⟩ := hspec
    have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    have hse32 : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
    rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
      liftCmp, CmpOp.evalBits, i8, i32, i64]
    rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
    rw [wpRoInd.eq_def]; dsimp only [op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
    rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
    rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val, i8]
    rw [hse0, BitVec.add_zero]
    have hpubBR : BytesReadable ro m pubPtr pubBs := Or.inl hpubR
    have hld0 := load_byte_of_bytesReadable hpubBR (i := 0) (by omega) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hld0
    refine ⟨(pubBs[0]'(by omega)).toBitVec, hld0, ?_⟩
    rw [wpRoInd.eq_def]; dsimp only [op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i8, i32]
    rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
      CmpOp.evalBits, i32]
    rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
    by_cases htag : pubBs[0]'(by omega) = 0x04
    · have hneF : (BitVec.setWidth 32 (pubBs[0]'(by omega)).toBitVec != (4 : BitVec 32)) =
          false := by rw [htag]; decide
      refine ⟨fun ht => absurd (hneF.symm.trans ht) (by decide), fun _ => ?_⟩
      refine wpRoInd_sa_z1 64 7 (H := Eq m) rfl hdisj fun pPt m1 hm1 hd1 d1 hd1k => ?_
      refine wpRoInd_sa_z1 192 23 hm1 hd1 fun pWs m2 hm2 hd2 d2 hd2k => ?_
      refine wpRoInd_sa_z8 32 3 hm2 hd2 fun pX m3 hm3 hd3 d3 hd3k => ?_
      refine wpRoInd_sa_z8 32 3 hm3 hd3 fun pY m4 hm4 hd4 d4 hd4k => ?_
      let X4 : XPost := fun g cs xs mo =>
        ((((X g cs xs ⋆ region pPt 64) ⋆ region pWs 192) ⋆ region pX 32) ⋆ region pY 32) mo
      let xBe := (pubBs.drop 1).take 32
      let yBe := pubBs.drop 33
      have hxBeL : xBe.length = 32 := by simp [xBe, hpubL]
      have hyBeL : yBe.length = 32 := by simp [yBe, hpubL]
      let xNat := ecdsaBeToNat xBe
      let yNat := ecdsaBeToNat yBe
      have hdecEq : (ecdsaP256DecodePubSec1 pubBs).isSome = ecdsaP256OnCurveB xNat yNat := by
        unfold ecdsaP256DecodePubSec1
        have hhd : pubBs[0]? = some 0x04 := by rw [List.getElem?_eq_getElem (by omega), htag]
        simp only [hpubL, beq_self_eq_true, hhd, Bool.and_self, ↓reduceIte]
        cases ecdsaP256OnCurveB xNat yNat <;> rfl
      have hptSp : (region pPt 32 ⋆ region (pPt + 32#64) 32 ⋆
          region pWs 192 ⋆ region pX 32 ⋆ region pY 32 ⋆ Eq m) m4 := by
        have h1 := region_split_sep (p := pPt) (a := 32) (b := 32) (by decide)
          (by fperm hm4 : (region pPt 64 ⋆ _) m4)
        fperm h1
      -- Helper to reclaim all 4 stack frames and return `rc`
      have hRetAll : ∀ (rc : BitVec 32) (mf : Mem 64),
          (region pPt 64 ⋆ region pWs 192 ⋆ region pX 32 ⋆ region pY 32 ⋆ Eq m) mf →
          Q (rc, ()) m →
          ∃ m', (Eq m' ⋆ region pY 32) mf ∧
            ∃ m'', (Eq m'' ⋆ region pX 32) m' ∧
              ∃ m''', (Eq m''' ⋆ region pWs 192) m'' ∧
                ∃ m'''', (Eq m'''' ⋆ region pPt 64) m''' ∧ Q (rc, ()) m'''' := by
        intro rc mf hmf hq
        obtain ⟨m3', h3', h3p⟩ := sep_exists_split (by fperm hmf :
          ((region pPt 64 ⋆ region pWs 192 ⋆ region pX 32 ⋆ Eq m) ⋆ region pY 32) mf)
        obtain ⟨m2', h2', h2p⟩ := sep_exists_split (by fperm h3p :
          ((region pPt 64 ⋆ region pWs 192 ⋆ Eq m) ⋆ region pX 32) m3')
        obtain ⟨m1', h1', h1p⟩ := sep_exists_split (by fperm h2p :
          ((region pPt 64 ⋆ Eq m) ⋆ region pWs 192) m2')
        exact ⟨m3', h3', m2', h2', m1', h1', m, by fperm h1p, hq⟩
      have hRetD4 : ∀ (rc : BitVec 32) (mf : Mem 64),
          (region pPt 64 ⋆ region pWs 192 ⋆ region pX 32 ⋆ region pY 32 ⋆ Eq m) mf →
          Q (rc, ()) m → d4 (rc, ()) mf := fun rc mf hmf hq => by
        obtain ⟨m3', h3', m2', h2', m1', h1', m0', h0', hq0⟩ := hRetAll rc mf hmf hq
        exact hd4k (rc, ()) mf (Eq m3') h3' fun mA hmA => by
          subst hmA; dsimp only [wpRoInd, vals, Arg.val]
          exact hd3k (rc, ()) m3' (Eq m2') h2' fun mB hmB => by
            subst hmB; dsimp only [wpRoInd, vals, Arg.val]
            exact hd2k (rc, ()) m2' (Eq m1') h1' fun mC hmC => by
              subst hmC; dsimp only [wpRoInd, vals, Arg.val]
              exact hd1k (rc, ()) m1' (Eq m0') h0' fun mD hmD => by
                subst hmD; exact hq0
      -- 1. `p256_be32_swap(pPt, pubPtr + 1)`
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hse0, BitVec.add_zero]
      have hxRead : EcdsaRamReadable m (pubPtr + 1#64) xBe :=
        ecdsaRamReadable_slice hpubR (off := 1) (len := 32) (by omega) (by omega)
      have hyRead : EcdsaRamReadable m (pubPtr + 33#64) yBe := by
        have h := ecdsaRamReadable_slice hpubR (off := 33) (len := 32) (by omega) (by omega)
        rw [List.take_of_length_le (by simp [hpubL])] at h
        exact h
      obtain ⟨P1, E1, hC1, hP1, hE1⟩ := p256_be32_swap_step (ro := ro) (X := X4)
        (A := region (pPt + 32#64) 32 ⋆ region pWs 192 ⋆ region pX 32 ⋆ region pY 32)
        hSwap hxBeL hxRead (by fperm hptSp) hd4
      refine ⟨P1, E1, hC1, fun ⟨⟩ m5 hm5' => ?_, hE1⟩
      obtain ⟨hm5, hd5⟩ := hP1 () m5 hm5'
      -- 2. `p256_be32_swap(pPt + 32, pubPtr + 33)`
      rw [hse32]
      obtain ⟨P2, E2, hC2, hP2, hE2⟩ := p256_be32_swap_step (ro := ro) (X := X4)
        (A := Eq (xBe.reverse.At pPt) ⋆ region pWs 192 ⋆ region pX 32 ⋆ region pY 32)
        hSwap hyBeL hyRead (by fperm hm5) hd5
      refine ⟨P2, E2, hC2, fun ⟨⟩ m6 hm6' => ?_, hE2⟩
      obtain ⟨hm6, hd6⟩ := hP2 () m6 hm6'
      -- 3. `ecdsa_u8_to_u64x4(pX, pPt)`
      simp only [show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      obtain ⟨mR6, hm6Eq, hmR6⟩ := sep_exists_split (by fperm hm6 :
        ((Eq (xBe.reverse.At pPt) ⋆ Eq (yBe.reverse.At (pPt + 32#64)) ⋆
          region pWs 192 ⋆ region pY 32 ⋆ Eq m) ⋆ region pX 32) m6)
      obtain ⟨bsX0, hbsX0L, hm6At⟩ := sep_region_to_bytes (by fperm hm6Eq :
        (region pX 32 ⋆ Eq mR6) m6)
      refine ⟨fun _ m7 => ∃ xs : List (BitVec 64), xs.length = 4 ∧ bytes64 xs = xBe.reverse ∧
          limbsVal xs = xNat ∧
          (array64 pX xs ⋆ Eq (xBe.reverse.At pPt) ⋆ Eq (yBe.reverse.At (pPt + 32#64)) ⋆
            region pWs 192 ⋆ region pY 32 ⋆ Eq m) m7 ∧ m7.inter ro.mem = ∅, X4,
        hToU64 _ _ _ _ ⟨xBe.reverse, Eq mR6, by simp [hxBeL], by fperm hm6Eq,
          Or.inl fun mr hmr => by
            subst hmr
            exact ⟨Eq (yBe.reverse.At (pPt + 32#64)) ⋆ region pWs 192 ⋆ region pY 32 ⋆ Eq m,
              by fperm hmR6⟩,
          fun xs m7 hxsL hxsB hxsV hm7 => by
            have hd7 : m7.inter ro.mem = ∅ :=
              sep_inter_empty_replace (by rw [hbsX0L, bytes64_length, hxsL]) hd6 hm6At
                (array64_to_bytes_sep (by omega) hm7)
            have hm7' := sep_subst_eq_l (by fperm hm7 : (Eq mR6 ⋆ array64 pX xs) m7) hmR6
            exact ⟨xs, hxsL, hxsB, hxsV.trans (littleEndian_reverse_eq_beToNat xBe),
              by fperm hm7', hd7⟩⟩,
        fun ⟨⟩ m7 ⟨xs, hxsL, hxsB, hxsV, hm7, hd7⟩ => ?_, fun _ _ _ _ hx => hx⟩
      -- 4. `ecdsa_u8_to_u64x4(pY, pPt + 32)`
      obtain ⟨mR7, hm7Eq, hmR7⟩ := sep_exists_split (by fperm hm7 :
        ((array64 pX xs ⋆ Eq (xBe.reverse.At pPt) ⋆ Eq (yBe.reverse.At (pPt + 32#64)) ⋆
          region pWs 192 ⋆ Eq m) ⋆ region pY 32) m7)
      obtain ⟨bsY0, hbsY0L, hm7At⟩ := sep_region_to_bytes (by fperm hm7Eq :
        (region pY 32 ⋆ Eq mR7) m7)
      refine ⟨fun _ m8 => ∃ ys : List (BitVec 64), ys.length = 4 ∧ bytes64 ys = yBe.reverse ∧
          limbsVal ys = yNat ∧
          (array64 pY ys ⋆ array64 pX xs ⋆ Eq (xBe.reverse.At pPt) ⋆
            Eq (yBe.reverse.At (pPt + 32#64)) ⋆ region pWs 192 ⋆ Eq m) m8 ∧
          m8.inter ro.mem = ∅, X4,
        hToU64 _ _ _ _ ⟨yBe.reverse, Eq mR7, by simp [hyBeL], by fperm hm7Eq,
          Or.inl fun mr hmr => by
            subst hmr
            exact ⟨array64 pX xs ⋆ Eq (xBe.reverse.At pPt) ⋆ region pWs 192 ⋆ Eq m, by fperm hmR7⟩,
          fun ys m8 hysL hysB hysV hm8 => by
            have hd8 : m8.inter ro.mem = ∅ :=
              sep_inter_empty_replace (by rw [hbsY0L, bytes64_length, hysL]) hd7 hm7At
                (array64_to_bytes_sep (by omega) hm8)
            have hm8' := sep_subst_eq_l (by fperm hm8 : (Eq mR7 ⋆ array64 pY ys) m8) hmR7
            exact ⟨ys, hysL, hysB, hysV.trans (littleEndian_reverse_eq_beToNat yBe),
              by fperm hm8', hd8⟩⟩,
        fun ⟨⟩ m8 ⟨ys, hysL, hysB, hysV, hm8, hd8⟩ => ?_, fun _ _ _ _ hx => hx⟩
      -- Helper to turn `(array64 pY ys ⋆ array64 pX xs ⋆ Eq x ⋆ Eq y ⋆ region pWs 192 ⋆ Eq m)`
      -- back into the 4-region frame for `hRetAll`
      have hBack4 : ∀ mf, (array64 pY ys ⋆ array64 pX xs ⋆ Eq (xBe.reverse.At pPt) ⋆
            Eq (yBe.reverse.At (pPt + 32#64)) ⋆ region pWs 192 ⋆ Eq m) mf →
          (region pPt 64 ⋆ region pWs 192 ⋆ region pX 32 ⋆ region pY 32 ⋆ Eq m) mf := by
        intro mf hmf
        have h1 := array64_to_region_sep (by rw [hysL]) (by decide)
          (by fperm hmf : (array64 pY ys ⋆ _) mf)
        have h2 := array64_to_region_sep (by rw [hxsL]) (by decide)
          (by fperm h1 : (array64 pX xs ⋆ _) mf)
        have h3 := eq_At_to_region_sep (by simp [hxBeL] : xBe.reverse.length = 32)
          (by fperm h2 : (Eq (xBe.reverse.At pPt) ⋆ _) mf)
        have h4 := eq_At_to_region_sep (by simp [hyBeL] : yBe.reverse.length = 32)
          (by fperm h3 : (Eq (yBe.reverse.At (pPt + 32#64)) ⋆ _) mf)
        have hpt : (region pPt 64 ⋆ (region pWs 192 ⋆ region pX 32 ⋆ region pY 32 ⋆ Eq m)) mf := by
          have hsp : region pPt 64 = (region pPt 32 ⋆ region (pPt + 32#64) 32) :=
            region_split (a := pPt) (n1 := 32) (n2 := 32) (by decide)
          rw [hsp]; fperm h4
        fperm hpt
      -- 5. `ecdsa_fe_lt_p256(pX)`
      have hbrX : BytesReadable ro m8 pX (bytes64 xs) :=
        Or.inl ⟨_, array64_to_bytes_sep (by omega) (by fperm hm8 : (array64 pX xs ⋆ _) m8)⟩
      refine ⟨fun r m9 => r.1 = (if xNat < p256 then 1#64 else 0#64) ∧ m9 = m8, X4,
        hLtP _ _ _ _ ⟨hRo, hd8, xs, hxsL, hbrX, by rw [hxsV]; exact ⟨rfl, rfl⟩⟩,
        fun ⟨r1, ⟨⟩⟩ m9 ⟨hr1, hm9⟩ => ?_, fun _ _ _ _ hx => hx⟩
      subst hr1; rw [hm9]
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      by_cases hxLt : xNat < p256
      · simp only [hxLt, ↓reduceIte]
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        -- 6. `ecdsa_fe_lt_p256(pY)`
        have hbrY : BytesReadable ro m8 pY (bytes64 ys) :=
          Or.inl ⟨_, array64_to_bytes_sep (by omega) (by fperm hm8 : (array64 pY ys ⋆ _) m8)⟩
        refine ⟨fun r m9 => r.1 = (if yNat < p256 then 1#64 else 0#64) ∧ m9 = m8, X4,
          hLtP _ _ _ _ ⟨hRo, hd8, ys, hysL, hbrY, by rw [hysV]; exact ⟨rfl, rfl⟩⟩,
          fun ⟨r2, ⟨⟩⟩ m9 ⟨hr2, hm9⟩ => ?_, fun _ _ _ _ hx => hx⟩
        subst hr2; rw [hm9]
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i32, i64]
        by_cases hyLt : yNat < p256
        · simp only [hyLt, ↓reduceIte]
          refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          -- 7. `p256_point_on_curve(pPt, pWs)`
          have hmAff : (affMem pPt xNat yNat ⋆ wsMem 6 pWs ⋆
              (array64 pY ys ⋆ array64 pX xs ⋆ Eq m)) m8 := by
            have h1 := bytes_to_array64_sep (xs := xs) (by omega)
              (by rw [hxsB]; fperm hm8 : (Eq ((bytes64 xs).At pPt) ⋆ _) m8)
            have h2 := bytes_to_array64_sep (xs := ys) (by omega)
              (by rw [hysB]; fperm h1 : (Eq ((bytes64 ys).At (pPt + 32#64)) ⋆ _) m8)
            have h3 := region192_to_wsMem6 (by fperm h2 : (region pWs 192 ⋆ _) m8)
            have hfeX : (feMem pPt xNat ⋆ _) m8 :=
              sep_mono (fun _ h => ⟨xs, hxsL, hxsV, hxLt, h⟩) (by fperm h3)
            have hfeY : (feMem (pPt + 32#64) yNat ⋆ _) m8 :=
              sep_mono (fun _ h => ⟨ys, hysL, hysV, hyLt, h⟩) (by fperm hfeX)
            unfold affMem; fperm hfeY
          refine ⟨fun r m9 => r.1 = (if p256OnCurveB xNat yNat then 1#64 else 0#64) ∧
              (affMem pPt xNat yNat ⋆ wsMem 6 pWs ⋆
                (array64 pY ys ⋆ array64 pX xs ⋆ Eq m)) m9, X4,
            hOnC _ _ _ _ ⟨xNat, yNat, array64 pY ys ⋆ array64 pX xs ⋆ Eq m, hmAff,
              fun m9 hm9 => ⟨rfl, hm9⟩⟩,
            fun ⟨rc, ⟨⟩⟩ m9 ⟨hrc, hm9⟩ => ?_, fun _ _ _ _ hx => hx⟩
          subst hrc
          intro ⟨J, ⟨⟩⟩ hJ
          have hm9Reg : (region pPt 64 ⋆ region pWs 192 ⋆ region pX 32 ⋆ region pY 32 ⋆ Eq m) m9 :=
            by
            have hws := wsMem6_to_region192 (by fperm hm9 : (wsMem 6 pWs ⋆ _) m9)
            have hxR := array64_to_region_sep (by rw [hxsL]) (by decide)
              (by fperm hws : (array64 pX xs ⋆ _) m9)
            have hyR := array64_to_region_sep (by rw [hysL]) (by decide)
              (by fperm hxR : (array64 pY ys ⋆ _) m9)
            unfold affMem at hyR
            have hfeToReg : ∀ (p : BitVec 64) (v : Nat) m0, feMem p v m0 → region p 32 m0 := by
              rintro p v m0 ⟨xs', hxl', _, _, hxa'⟩
              have h1 := array64_to_region_sep (p := p) (xs := xs') (R := emp) (by rw [hxl'])
                (by decide) (by simpa [sep_emp] using hxa')
              simpa [sep_emp] using h1
            have hpxR : (region pPt 32 ⋆ (feMem (pPt + 32#64) yNat ⋆ region pWs 192 ⋆
                region pX 32 ⋆ region pY 32 ⋆ Eq m)) m9 :=
              sep_mono (hfeToReg pPt xNat) (by fperm hyR)
            have hpyR : (region (pPt + 32#64) 32 ⋆ (region pPt 32 ⋆ region pWs 192 ⋆
                region pX 32 ⋆ region pY 32 ⋆ Eq m)) m9 :=
              sep_mono (hfeToReg (pPt + 32#64) yNat) (by fperm hpxR)
            have hsp : region pPt 64 = (region pPt 32 ⋆ region (pPt + 32#64) 32) :=
              region_split (a := pPt) (n1 := 32) (n2 := 32) (by decide)
            have hpt : (region pPt 64 ⋆ (region pWs 192 ⋆ region pX 32 ⋆ region pY 32 ⋆ Eq m)) m9 :=
              by
              rw [hsp]; fperm hpyR
            fperm hpt
          rw [hdecEq] at hQ
          have honEq : p256OnCurveB xNat yNat = ecdsaP256OnCurveB xNat yNat := rfl
          rw [honEq]
          cases hon : ecdsaP256OnCurveB xNat yNat with
          | true =>
            rw [hon] at hQ; simp only [↓reduceIte] at hQ ⊢
            exact ⟨fun _ => hJ.1 (1#32, ()) m9 (hRetD4 1#32 m9 hm9Reg hQ),
              fun hf => absurd hf (by decide)⟩
          | false =>
            rw [hon] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ ⊢
            exact ⟨fun ht => absurd ht (by decide),
              fun _ => hJ.1 (0#32, ()) m9 (hRetD4 0#32 m9 hm9Reg hQ)⟩
        · simp only [hyLt, ↓reduceIte]
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          have honF : ecdsaP256OnCurveB xNat yNat = false := by
            unfold ecdsaP256OnCurveB; exact decide_eq_false (by intro h; exact hyLt h.2.1)
          rw [hdecEq, honF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
          exact hRetD4 0#32 m8 (hBack4 m8 hm8) hQ
      · simp only [hxLt, ↓reduceIte]
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        have honF : ecdsaP256OnCurveB xNat yNat = false := by
          unfold ecdsaP256OnCurveB; exact decide_eq_false (by intro h; exact hxLt h.1)
        rw [hdecEq, honF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        exact hRetD4 0#32 m8 (hBack4 m8 hm8) hQ
    · have hneT : (BitVec.setWidth 32 (pubBs[0]'(by omega)).toBitVec != (4 : BitVec 32)) =
          true := by
        apply bne_iff_ne.mpr; intro heq; apply htag
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat heq
        simpa [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (pubBs[0]'(by omega)).toBitVec.isLt] using this
      have hnone : (ecdsaP256DecodePubSec1 pubBs).isSome = false := by
        unfold ecdsaP256DecodePubSec1
        have hhd : pubBs[0]? = some (pubBs[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
        have hneq : (pubBs[0]? == some 0x04) = false := by
          rw [hhd]; apply beq_eq_false_iff_ne.mpr; intro he; injection he with h; exact htag h
        simp [hneq]
      rw [hnone] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      exact ⟨fun _ => hQ, fun hf => absurd (hneT.symm.trans hf) (by decide)⟩

#assert_std3 bssl_ecdsa_p256_pubkey_valid_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
