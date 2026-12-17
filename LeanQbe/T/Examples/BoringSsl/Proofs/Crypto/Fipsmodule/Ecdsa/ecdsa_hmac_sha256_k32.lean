/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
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
# FrameCalc WP Proof for `ecdsa_hmac_sha256_k32`

Proves `ecdsa_hmac_sha256_k32_wp` against `ecdsaHmacSha256K32Spec`, refining RFC 2104
`HmacHkdf.hmacSha256` for 32-byte keys with complete stack zeroization of `ipad`, `opad`, and
`inner`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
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

private theorem hmac_pad_32 (key : List UInt8) (hlen : key.length = 32) (padB : UInt8) :
    HmacHkdf.xorPad (HmacHkdf.hmacNormalizeKey key) padB =
      key.map (· ^^^ padB) ++ List.replicate 32 padB := by
  unfold HmacHkdf.xorPad HmacHkdf.hmacNormalizeKey
  simp only [hlen, show ¬ (64 < 32) by decide, ↓reduceIte, show 64 - 32 = 32 from rfl,
    List.map_append, List.map_replicate]
  congr 1; exact congrArg (List.replicate 32) (by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (0#8 ^^^ padB.toBitVec).toNat = padB.toBitVec.toNat; simp)

private theorem u8_xor_bv32 (b padB : UInt8) :
    UInt8.ofNat (BitVec.setWidth 8 (BitVec.setWidth 32 b.toBitVec ^^^
      BitVec.setWidth 32 padB.toBitVec)).toNat = b ^^^ padB := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hb : b.toBitVec.toNat < 256 := b.toBitVec.isLt
  have hp : padB.toBitVec.toNat < 256 := padB.toBitVec.isLt
  have hxor : (b.toBitVec.toNat ^^^ padB.toBitVec.toNat) < 2 ^ 8 :=
    Nat.xor_lt_two_pow (n := 8) hb hp
  change (BitVec.ofNat 8 (BitVec.setWidth 8 (BitVec.setWidth 32 b.toBitVec ^^^
      BitVec.setWidth 32 padB.toBitVec)).toNat).toNat = (b.toBitVec ^^^ padB.toBitVec).toNat
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_xor,
    Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : padB.toBitVec.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt hxor]

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_hmac_sha256_k32`. -/
public theorem ecdsa_hmac_sha256_k32_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_md_sha256_init" bsslMdSha256InitSpec)
    (hUpd : Γ.Has "bssl_md_sha256_update" (bsslMdSha256UpdateSpec ro))
    (hFin : Γ.Has "bssl_md_sha256_final" bsslMdSha256FinalSpec)
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, ecdsaHmacSha256K32Spec a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_hmac_sha256_k32_body a m Q X := by
  rintro ⟨out32, keyPtr, msgPtr, msgLen, ⟨⟩⟩ m Q X
    ⟨keyBs, msgBs, R, hkeyL, hmsgL, hbits, hm0, hkeyR, hmsgR, hQ⟩
  refine Base.wp_to_wpRoInd ?_
  unfold Func.wp ecdsa_hmac_sha256_k32_body
  -- 4 stackallocs: `ipad[64]`, `opad[64]`, `inner[32]`, `ctx[112]`
  refine wp_sa_z1 64 7 (H := Eq m) rfl fun pIp m1 hm1 dIp hdIp => ?_
  refine wp_sa_z1 64 7 hm1 fun pOp m2 hm2 dOp hdOp => ?_
  refine wp_sa_z1 32 3 hm2 fun pIn m3 hm3 dIn hdIn => ?_
  refine wp_sa_z1 112 13 hm3 fun pCtx m4 hm4 dCtx hdCtx => ?_
  let X4 : XPost := fun g cs xs mo =>
    ((((X g cs xs ⋆ region pIp 64) ⋆ region pOp 64) ⋆ region pIn 32) ⋆ region pCtx 112) mo
  let ipadTarget := HmacHkdf.xorPad (HmacHkdf.hmacNormalizeKey keyBs) 0x36
  let opadTarget := HmacHkdf.xorPad (HmacHkdf.hmacNormalizeKey keyBs) 0x5c
  have hipEq : ipadTarget = keyBs.map (· ^^^ 0x36) ++ List.replicate 32 0x36 :=
    hmac_pad_32 keyBs hkeyL 0x36
  have hopEq : opadTarget = keyBs.map (· ^^^ 0x5c) ++ List.replicate 32 0x5c :=
    hmac_pad_32 keyBs hkeyL 0x5c
  have hipL : ipadTarget.length = 64 := by rw [hipEq]; simp [hkeyL]
  have hopL : opadTarget.length = 64 := by rw [hopEq]; simp [hkeyL]
  obtain ⟨ip0, hip0L, hm4_ip⟩ := sep_region_to_bytes (by fperm hm4 : (region pIp 64 ⋆ _) m4)
  obtain ⟨op0, hop0L, hm4_op⟩ := sep_region_to_bytes (by fperm hm4_ip : (region pOp 64 ⋆ _) m4)
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  -- Loop 1 (`0..32`): `ipad[i] = key32[i] ^ 0x36; opad[i] = key32[i] ^ 0x5c;`
  intro ⟨J1, ⟨⟩⟩ hJ1
  have hLoop1 : ∀ (rem i : Nat) (ml : Mem 64), rem = 32 - i → i ≤ 32 →
      ∀ (curIp curOp : List UInt8), curIp.length = 64 → curOp.length = 64 →
        curIp.take i = ipadTarget.take i → curOp.take i = opadTarget.take i →
        (Eq (curIp.At pIp) ⋆ Eq (curOp.At pOp) ⋆ region pIn 32 ⋆ region pCtx 112 ⋆ Eq m) ml →
        J1 (BitVec.ofNat 64 i, ()) ml := by
    intro rem; induction rem with
    | zero =>
      intro i ml hrem hi curIp curOp hciL hcoL hpi hpo hml
      have hieq : i = 32 := by omega
      subst hieq
      apply hJ1.1
      dsimp only [Blocks.get, wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      have hUltF : (BitVec.ofNat 64 32).ult (32 : BitVec 64) = false := by decide
      refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
      -- Loop 2 (`32..64`): `ipad[i] = 0x36; opad[i] = 0x5c;`
      intro ⟨J2, ⟨⟩⟩ hJ2
      have hLoop2 : ∀ (rem2 j : Nat) (ml2 : Mem 64), rem2 = 64 - j → 32 ≤ j → j ≤ 64 →
          ∀ (cIp cOp : List UInt8), cIp.length = 64 → cOp.length = 64 →
            cIp.take j = ipadTarget.take j → cOp.take j = opadTarget.take j →
            (Eq (cIp.At pIp) ⋆ Eq (cOp.At pOp) ⋆ region pIn 32 ⋆ region pCtx 112 ⋆ Eq m) ml2 →
            J2 (BitVec.ofNat 64 j, ()) ml2 := by
        intro rem2; induction rem2 with
        | zero =>
          intro j ml2 hrem2 hj32 hj64 cIp cOp hci2L hco2L hpi2 hpo2 hml2
          have hjeq : j = 64 := by omega
          subst hjeq
          apply hJ2.1
          dsimp only [Blocks.get, wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
            liftCmp, CmpOp.evalBits, i8, i32, i64]
          have hUlt2F : (BitVec.ofNat 64 64).ult (64 : BitVec 64) = false := by decide
          refine ⟨fun ht => absurd (hUlt2F.symm.trans ht) (by decide), fun _ => ?_⟩
          have hcIpEq : cIp = ipadTarget := by
            rw [← List.take_length (l := cIp), hci2L, hpi2, ← hipL, List.take_length]
          have hcOpEq : cOp = opadTarget := by
            rw [← List.take_length (l := cOp), hco2L, hpo2, ← hopL, List.take_length]
          rw [hcIpEq, hcOpEq] at hml2
          simp only [hse0, BitVec.add_zero]
          -- 1. `bssl_md_sha256_init(pCtx)`
          refine ⟨fun _ m5 => (BsslSha256CtxMem [] pCtx ⋆
              (Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ region pIn 32 ⋆ Eq m)) m5, X4,
            hInit _ _ _ _ ⟨_, by fperm hml2, fun _ h => h⟩,
            fun ⟨⟩ m5 hm5 => ?_, fun _ _ _ _ hx => hx⟩
          dsimp only at hm5
          -- 2. `bssl_md_sha256_update(pCtx, pIp, 64)`
          have hfrIp : DigestFrameBytesReadable
              (Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ region pIn 32 ⋆ Eq m)
              pIp ipadTarget := fun mr hmr =>
            ⟨Eq (opadTarget.At pOp) ⋆ region pIn 32 ⋆ Eq m, by fperm hmr⟩
          refine ⟨fun _ m6 => (BsslSha256CtxMem ([] ++ ipadTarget) pCtx ⋆
              (Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ region pIn 32 ⋆ Eq m)) m6, X4,
            hUpd _ _ _ _ (by
              dsimp only [bsslMdSha256UpdateSpec, vals, Arg.val]
              rw [ite_eq_right (by decide : (64 : BitVec 64) ≠ 0#64)]
              exact ⟨[], ipadTarget, _, by rw [hipL]; rfl, by simp [hipL], hm5, hfrIp, fun _ h =>
                h⟩),
            fun ⟨⟩ m6 hm6 => ?_, fun _ _ _ _ hx => hx⟩
          dsimp only at hm6; rw [List.nil_append] at hm6
          -- 3. `if (msg_len > 0) bssl_md_sha256_update(pCtx, msg, msg_len)`
          intro ⟨J3, ⟨⟩⟩ hJ3
          have hAfterMsg : ∀ m7, (BsslSha256CtxMem (ipadTarget ++ msgBs) pCtx ⋆
              (Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ region pIn 32 ⋆ Eq m)) m7 →
              J3 () m7 := fun m7 hm7 => by
            apply hJ3.1
            dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            simp only [hse0, BitVec.add_zero]
            -- 4. `bssl_md_sha256_final(pIn, pCtx)`
            let innerBs := Sha256.sha256Digest (ipadTarget ++ msgBs)
            have hinL : innerBs.length = 32 := rfl
            refine ⟨fun _ m8 => (Eq (innerBs.At pIn) ⋆
                Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
                (Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ Eq m)) m8, X4,
              hFin _ _ _ _ ⟨ipadTarget ++ msgBs,
                Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ Eq m,
                by simp [hipL]; exact hbits, by fperm hm7, fun _ h => h⟩,
              fun ⟨⟩ m8 hm8 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm8
            -- 5. `bssl_md_sha256_init(pCtx)`
            have hm8Reg : (region pCtx bsslSha256CtxBytes ⋆
                (Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆
                  Eq m)) m8 := by
              have h1 := eq_At_to_region_sep (bs := List.replicate bsslSha256CtxBytes 0) (n := 112)
                (by rw [List.length_replicate]; rfl)
                (by fperm hm8 : (Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
                  _) m8)
              fperm h1
            refine ⟨fun _ m9 => (BsslSha256CtxMem [] pCtx ⋆
                (Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ Eq m)) m9,
                  X4,
              hInit _ _ _ _ ⟨_, hm8Reg, fun _ h => h⟩,
              fun ⟨⟩ m9 hm9 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm9
            -- 6. `bssl_md_sha256_update(pCtx, pOp, 64)`
            have hfrOp : DigestFrameBytesReadable
                (Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ Eq m)
                pOp opadTarget := fun mr hmr =>
              ⟨Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq m, by fperm hmr⟩
            refine ⟨fun _ m10 => (BsslSha256CtxMem ([] ++ opadTarget) pCtx ⋆
                (Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ Eq m)) m10,
                  X4,
              hUpd _ _ _ _ (by
                dsimp only [bsslMdSha256UpdateSpec, vals, Arg.val]
                rw [ite_eq_right (by decide : (64 : BitVec 64) ≠ 0#64)]
                exact ⟨[], opadTarget, _, by rw [hopL]; rfl, by simp [hopL], hm9, hfrOp, fun _ h =>
                  h⟩),
              fun ⟨⟩ m10 hm10 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm10; rw [List.nil_append] at hm10
            -- 7. `bssl_md_sha256_update(pCtx, pIn, 32)`
            have hfrIn : DigestFrameBytesReadable
                (Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ Eq m)
                pIn innerBs := fun mr hmr =>
              ⟨Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ Eq m, by fperm hmr⟩
            refine ⟨fun _ m11 => (BsslSha256CtxMem (opadTarget ++ innerBs) pCtx ⋆
                (Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ Eq m)) m11,
                  X4,
              hUpd _ _ _ _ (by
                dsimp only [bsslMdSha256UpdateSpec, vals, Arg.val]
                rw [ite_eq_right (by decide : (32 : BitVec 64) ≠ 0#64)]
                exact ⟨opadTarget, innerBs, _, by rw [hinL]; rfl, by simp [hopL, hinL], hm10, hfrIn,
                  fun _ h => h⟩),
              fun ⟨⟩ m11 hm11 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm11
            -- 8. `bssl_md_sha256_final(out32, pCtx)` -> writes `HmacHkdf.hmacSha256 keyBs msgBs`!
            have hm11Out : (region out32 32 ⋆ BsslSha256CtxMem (opadTarget ++ innerBs) pCtx ⋆
                (Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ R)) m11 :=
                  by
              have h := sep_subst_eq_l (by fperm hm11 : (Eq m ⋆ _) m11) hm0
              fperm h
            let macBs := Sha256.sha256Digest (opadTarget ++ innerBs)
            have hmacEq : macBs = HmacHkdf.hmacSha256 keyBs msgBs := rfl
            refine ⟨fun _ m12 => (Eq (macBs.At out32) ⋆
                Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
                (Eq (innerBs.At pIn) ⋆ Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ R)) m12,
                  X4,
              hFin _ _ _ _ ⟨opadTarget ++ innerBs, _, by simp [hopL, hinL], hm11Out, fun _ h => h⟩,
              fun ⟨⟩ m12 hm12 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm12
            -- 9. Three `bssl_memzero_u8` scrubs (`pIp`, `pOp`, `pIn`) & frame releases
            have hregIp12 : (region pIp 64 ⋆
                (Eq (macBs.At out32) ⋆
                  Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
                  Eq (innerBs.At pIn) ⋆ Eq (opadTarget.At pOp) ⋆ R)) m12 := by
              have h1 := eq_At_to_region_sep (n :=
                64) hipL (by fperm hm12 : (Eq (ipadTarget.At pIp) ⋆ _) m12)
              fperm h1
            refine ⟨fun _ m13 => (Eq ((List.replicate 64 (0 : UInt8)).At pIp) ⋆
                (Eq (macBs.At out32) ⋆
                  Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
                  Eq (innerBs.At pIn) ⋆ Eq (opadTarget.At pOp) ⋆ R)) m13, X4,
              hMz _ _ _ _ ⟨_, hregIp12, fun _ h => h⟩,
              fun ⟨⟩ m13 hm13 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm13
            have hregOp13 : (region pOp 64 ⋆
                (Eq ((List.replicate 64 (0 : UInt8)).At pIp) ⋆ Eq (macBs.At out32) ⋆
                  Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
                  Eq (innerBs.At pIn) ⋆ R)) m13 := by
              have h1 := eq_At_to_region_sep (n :=
                64) hopL (by fperm hm13 : (Eq (opadTarget.At pOp) ⋆ _) m13)
              fperm h1
            refine ⟨fun _ m14 => (Eq ((List.replicate 64 (0 : UInt8)).At pOp) ⋆
                (Eq ((List.replicate 64 (0 : UInt8)).At pIp) ⋆ Eq (macBs.At out32) ⋆
                  Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
                  Eq (innerBs.At pIn) ⋆ R)) m14, X4,
              hMz _ _ _ _ ⟨_, hregOp13, fun _ h => h⟩,
              fun ⟨⟩ m14 hm14 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm14
            have hregIn14 : (region pIn 32 ⋆
                (Eq ((List.replicate 64 (0 : UInt8)).At pOp) ⋆
                  Eq ((List.replicate 64 (0 : UInt8)).At pIp) ⋆ Eq (macBs.At out32) ⋆
                  Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆ R)) m14 := by
              have h1 := eq_At_to_region_sep (n := 32) hinL (by fperm hm14 : (Eq (innerBs.At pIn) ⋆
                _) m14)
              fperm h1
            refine ⟨fun _ m15 => (Eq ((List.replicate 32 (0 : UInt8)).At pIn) ⋆
                (Eq ((List.replicate 64 (0 : UInt8)).At pOp) ⋆
                  Eq ((List.replicate 64 (0 : UInt8)).At pIp) ⋆ Eq (macBs.At out32) ⋆
                  Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆ R)) m15, X4,
              hMz _ _ _ _ ⟨_, hregIn14, fun _ h => h⟩,
              fun ⟨⟩ m15 hm15 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm15
            have hfin : ((Eq ((HmacHkdf.hmacSha256 keyBs msgBs).At out32) ⋆ R) ⋆
                region pIp 64 ⋆ region pOp 64 ⋆ region pIn 32 ⋆ region pCtx 112) m15 := by
              rw [hmacEq] at hm15
              have h1 := eq_At_to_region_sep (bs := List.replicate 32 0) (n := 32)
                (by rw [List.length_replicate]) hm15
              have h2 := eq_At_to_region_sep (bs := List.replicate 64 0) (n := 64)
                (by rw [List.length_replicate])
                (by fperm h1 : (Eq ((List.replicate 64 (0 : UInt8)).At pOp) ⋆ _) m15)
              have h3 := eq_At_to_region_sep (bs := List.replicate 64 0) (n := 64)
                (by rw [List.length_replicate])
                (by fperm h2 : (Eq ((List.replicate 64 (0 : UInt8)).At pIp) ⋆ _) m15)
              have h4 := eq_At_to_region_sep (bs := List.replicate bsslSha256CtxBytes 0) (n := 112)
                (by rw [List.length_replicate]; rfl)
                (by fperm h3 : (Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
                  _) m15)
              fperm h4
            exact hdCtx () m15 ((Eq ((HmacHkdf.hmacSha256 keyBs msgBs).At out32) ⋆ R) ⋆
                region pIp 64 ⋆ region pOp 64 ⋆ region pIn 32) (by fperm hfin) fun m16 hm16 =>
              hdIn () m16 ((Eq ((HmacHkdf.hmacSha256 keyBs msgBs).At out32) ⋆ R) ⋆
                  region pIp 64 ⋆ region pOp 64) (by fperm hm16) fun m17 hm17 =>
                hdOp () m17 ((Eq ((HmacHkdf.hmacSha256 keyBs msgBs).At out32) ⋆ R) ⋆
                    region pIp 64) (by fperm hm17) fun m18 hm18 =>
                  hdIp () m18 (Eq ((HmacHkdf.hmacSha256 keyBs msgBs).At out32) ⋆ R)
                    (by fperm hm18) fun m19 hm19 => hQ m19 hm19
          by_cases h0 : msgLen = 0#64
          · subst h0
            have hnil : msgBs = [] := List.eq_nil_of_length_eq_zero hmsgL
            subst hnil
            exact ⟨fun ht => absurd ht (by decide), fun _ => hAfterMsg m6 (by simpa using hm6)⟩
          · have hpos : (0#64 : BitVec 64).ult msgLen = true := by
              simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
              exact Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
            refine ⟨fun _ => ?_, fun hf => absurd (hpos.symm.trans hf) (by decide)⟩
            have hfrMsg : DigestFrameBytesReadable
                (Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ region pIn 32 ⋆ Eq m)
                msgPtr msgBs := fun mr hmr => by
              obtain ⟨Rm, hRm⟩ := hmsgR h0
              exact ⟨Rm ⋆ _, by
                have h := sep_subst_eq_l (by fperm hmr : (Eq m ⋆ _) mr) hRm
                fperm h⟩
            refine ⟨fun _ m7 => (BsslSha256CtxMem (ipadTarget ++ msgBs) pCtx ⋆
                (Eq (ipadTarget.At pIp) ⋆ Eq (opadTarget.At pOp) ⋆ region pIn 32 ⋆ Eq m)) m7, X4,
              hUpd _ _ _ _ (by
                dsimp only [bsslMdSha256UpdateSpec, vals, Arg.val]
                rw [ite_eq_right h0]
                exact ⟨ipadTarget, msgBs, _, hmsgL, by simp [hipL]; exact hbits, hm6, hfrMsg,
                  fun _ h => h⟩),
              fun ⟨⟩ m7 hm7 => hAfterMsg m7 hm7, fun _ _ _ _ hx => hx⟩
        | succ rem2 ih2 =>
          intro j ml2 hrem2 hj32 hj64 cIp cOp hci2L hco2L hpi2 hpo2 hml2
          have hjlt : j < 64 := by omega
          apply hJ2.1
          dsimp only [Blocks.get, wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
            liftCmp, CmpOp.evalBits, i8, i32, i64]
          have hUlt2 : (BitVec.ofNat 64 j).ult (64 : BitVec 64) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
              show (64 : BitVec 64).toNat = 64 from rfl, decide_eq_true_eq]; exact hjlt
          refine ⟨fun _ => ?_, fun hf => absurd (hUlt2.symm.trans hf) (by decide)⟩
          obtain ⟨hs1, hm2_1⟩ := Base.store_byte_off pIp cIp 64 j
            (BitVec.setWidth 8 (54 : BitVec 32))
            (Eq (cOp.At pOp) ⋆ region pIn 32 ⋆ region pCtx 112 ⋆ Eq m) ml2 hci2L hjlt (by decide)
            (by fperm hml2)
          obtain ⟨hs2, hm2_2⟩ := Base.store_byte_off pOp cOp 64 j
            (BitVec.setWidth 8 (92 : BitVec 32))
            (Eq ((cIp.set j 0x36).At pIp) ⋆ region pIn 32 ⋆ region pCtx 112 ⋆ Eq m) _ hco2L hjlt
            (by decide) (by fperm hm2_1)
          refine ⟨hs1, hs2, ?_⟩
          have hadd1 : BitVec.ofNat 64 j + (1 : BitVec 64) = BitVec.ofNat 64 (j + 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)]
          rw [hadd1]
          have hgetIp : ipadTarget[j]'(by omega) = 0x36 := by
            have h1 : ipadTarget[j]'(by omega) =
                (keyBs.map (· ^^^ 0x36) ++ List.replicate 32 0x36)[j]'(by simp [hkeyL]; omega) := by
              simp only [hipEq]
            rw [h1, List.getElem_append_right (by simp [hkeyL]; omega), List.getElem_replicate]
          have hgetOp : opadTarget[j]'(by omega) = 0x5c := by
            have h1 : opadTarget[j]'(by omega) =
                (keyBs.map (· ^^^ 0x5c) ++ List.replicate 32 0x5c)[j]'(by simp [hkeyL]; omega) := by
              simp only [hopEq]
            rw [h1, List.getElem_append_right (by simp [hkeyL]; omega), List.getElem_replicate]
          have hpi2' : (cIp.set j 0x36).take (j + 1) = ipadTarget.take (j + 1) := by
            rw [List.take_succ_eq_append_getElem (by simp [hci2L]; omega),
              List.take_succ_eq_append_getElem (by omega : j < ipadTarget.length),
              List.take_set_of_le (Nat.le_refl j), hpi2, List.getElem_set_self, hgetIp]
          have hpo2' : (cOp.set j 0x5c).take (j + 1) = opadTarget.take (j + 1) := by
            rw [List.take_succ_eq_append_getElem (by simp [hco2L]; omega),
              List.take_succ_eq_append_getElem (by omega : j < opadTarget.length),
              List.take_set_of_le (Nat.le_refl j), hpo2, List.getElem_set_self, hgetOp]
          exact ih2 (j + 1) _ (by omega) (by omega) (by omega) (cIp.set j 0x36) (cOp.set j 0x5c)
            (by simp [hci2L]) (by simp [hco2L]) hpi2' hpo2' (by fperm hm2_2)
      exact hLoop2 32 32 ml rfl (Nat.le_refl 32) (by decide) curIp curOp hciL hcoL hpi hpo hml
    | succ rem ih1 =>
      intro i ml hrem hi curIp curOp hciL hcoL hpi hpo hml
      have hilt : i < 32 := by omega
      apply hJ1.1
      dsimp only [Blocks.get, wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      have hUlt1 : (BitVec.ofNat 64 i).ult (32 : BitVec 64) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          show (32 : BitVec 64).toNat = 32 from rfl, decide_eq_true_eq]; exact hilt
      refine ⟨fun _ => ?_, fun hf => absurd (hUlt1.symm.trans hf) (by decide)⟩
      have hkeyL_ml : EcdsaRamReadable ml keyPtr keyBs := by
        obtain ⟨Rk, hRk⟩ := hkeyR
        exact ⟨Rk ⋆ _, by have h := sep_subst_eq_l (by fperm hml : (Eq m ⋆ _) ml) hRk; fperm h⟩
      have hroE : ∀ m0 : Mem 64, roLoadMem RoState.empty.mem m0 = m0 := fun m0 => by
        apply Std.ExtHashMap.ext_getElem?; intro k
        simp [roLoadMem, RoState.empty, Std.ExtHashMap.getElem?_union]
      have hldK : loadVal ml i8 (keyPtr + BitVec.ofNat 64 i) = some
        (keyBs[i]'(by omega)).toBitVec := by
        have h := load_byte_of_bytesReadable (ro := RoState.empty) (Or.inl hkeyL_ml)
          (i := i) (by omega) (by omega)
        rwa [hroE] at h
      let bi := keyBs[i]'(by omega)
      let ipBv : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 32 bi.toBitVec ^^^ (54 : BitVec 32))
      let opBv : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 32 bi.toBitVec ^^^ (92 : BitVec 32))
      obtain ⟨hs1, hm1_1⟩ := Base.store_byte_off pIp curIp 64 i ipBv
        (Eq (curOp.At pOp) ⋆ region pIn 32 ⋆ region pCtx 112 ⋆ Eq m) ml hciL (by omega) (by decide)
        (by fperm hml)
      have hkeyL_1 : EcdsaRamReadable (storeMem ml i8 (pIp +
        BitVec.ofNat 64 i) ipBv) keyPtr keyBs := by
        obtain ⟨Rk, hRk⟩ := hkeyR
        exact ⟨Rk ⋆ _, by have h := sep_subst_eq_l (by fperm hm1_1 : (Eq m ⋆ _) _) hRk; fperm h⟩
      have hldK2 : loadVal (storeMem ml i8 (pIp + BitVec.ofNat 64 i) ipBv) i8
          (keyPtr + BitVec.ofNat 64 i) = some bi.toBitVec := by
        have h := load_byte_of_bytesReadable (ro := RoState.empty) (Or.inl hkeyL_1)
          (i := i) (by omega) (by omega)
        rwa [hroE] at h
      obtain ⟨hs2, hm1_2⟩ := Base.store_byte_off pOp curOp 64 i opBv
        (Eq ((curIp.set i (UInt8.ofNat ipBv.toNat)).At pIp) ⋆ region pIn 32 ⋆
          region pCtx 112 ⋆ Eq m) _ hcoL (by omega) (by decide) (by fperm hm1_1)
      refine ⟨bi.toBitVec, hldK, hs1, bi.toBitVec, hldK2, hs2, ?_⟩
      have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
      rw [hadd1]
      have hipB : UInt8.ofNat ipBv.toNat = ipadTarget[i]'(by omega) := by
        have hx := u8_xor_bv32 bi 0x36
        change UInt8.ofNat ipBv.toNat = bi ^^^ 0x36 at hx
        rw [hx]
        have h1 : ipadTarget[i]'(by omega) =
            (keyBs.map (· ^^^ 0x36) ++ List.replicate 32 0x36)[i]'(by simp [hkeyL]; omega) := by
          simp only [hipEq]
        rw [h1, List.getElem_append_left (by simp [hkeyL]; omega), List.getElem_map]
      have hopB : UInt8.ofNat opBv.toNat = opadTarget[i]'(by omega) := by
        have hx := u8_xor_bv32 bi 0x5c
        change UInt8.ofNat opBv.toNat = bi ^^^ 0x5c at hx
        rw [hx]
        have h1 : opadTarget[i]'(by omega) =
            (keyBs.map (· ^^^ 0x5c) ++ List.replicate 32 0x5c)[i]'(by simp [hkeyL]; omega) := by
          simp only [hopEq]
        rw [h1, List.getElem_append_left (by simp [hkeyL]; omega), List.getElem_map]
      have hpi' : (curIp.set i (UInt8.ofNat ipBv.toNat)).take (i + 1) = ipadTarget.take (i + 1) :=
        by
        rw [List.take_succ_eq_append_getElem (by simp [hciL]; omega),
          List.take_succ_eq_append_getElem (by omega : i < ipadTarget.length),
          List.take_set_of_le (Nat.le_refl i), hpi, List.getElem_set_self, hipB]
      have hpo' : (curOp.set i (UInt8.ofNat opBv.toNat)).take (i + 1) = opadTarget.take (i + 1) :=
        by
        rw [List.take_succ_eq_append_getElem (by simp [hcoL]; omega),
          List.take_succ_eq_append_getElem (by omega : i < opadTarget.length),
          List.take_set_of_le (Nat.le_refl i), hpo, List.getElem_set_self, hopB]
      exact ih1 (i + 1) _ (by omega) (by omega) (curIp.set i (UInt8.ofNat ipBv.toNat))
        (curOp.set i (UInt8.ofNat opBv.toNat)) (by simp [hciL]) (by simp [hcoL])
        hpi' hpo' (by fperm hm1_2)
  exact hLoop1 32 0 m4 rfl (by decide) ip0 op0 hip0L hop0L rfl rfl (by fperm hm4_op)

#assert_std3 ecdsa_hmac_sha256_k32_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
