/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_rsa_verify_pkcs1_pss_mgf1`

Proves `bssl_rsa_verify_pkcs1_pss_mgf1_wp` against `bsslRsaVerifyPkcs1PssMgf1Spec ro`: validates
modulus bit bounds, leading masked bits, `0xbc` trailer, runs `bssl_pkcs1_mgf1` and XOR masking,
checks `PS == 0x00* || 0x01`, hashes `0x00^8 || mHash || salt`, and verifies `H' == H` via
`bssl_ct_memeq`, matching RFC 8017 §9.1.2 `Ref.RsaPss.emsaPssVerify`.
-/

set_option autoImplicit false
-- preflight: allow-maxhb: RFC 8017 EMSA-PSS-VERIFY MGF1 unmasking and hash check WP proof
set_option maxHeartbeats 800000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

private theorem pss_digest_len (alg : RsaHashAlg) (bs : List UInt8) :
    (rsaHashDigest alg bs).length = alg.digestLen := by
  cases alg with
  | sha256 => rfl
  | sha384 => exact LeanQbe.T.Examples.Crypto.Sha384.Spec.sha384_length bs
  | sha512 => exact LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512_length bs

private theorem pss_alg_bounds (alg : RsaHashAlg) :
    32 ≤ alg.digestLen ∧ alg.digestLen ≤ 64 := by
  cases alg <;> decide

private theorem pss_mgf1_len (alg : RsaHashAlg) (seed : List UInt8) (maskLen : Nat) :
    (mgf1 (rsaHashDigest alg) alg.digestLen seed maskLen).length = maskLen := by
  have hB := pss_alg_bounds alg
  have hauxL : ∀ n s, (mgf1Aux (rsaHashDigest alg) seed n s).length = n * alg.digestLen := by
    intro n; induction n with
    | zero => intro _; simp [mgf1Aux]
    | succ n ih =>
      intro s; simp only [mgf1Aux, List.length_append, pss_digest_len, ih (s + 1)]
      rw [Nat.succ_mul, Nat.add_comm]
  dsimp only [mgf1]
  by_cases hm0 : maskLen = 0
  · subst hm0; simp
  · rw [show (alg.digestLen == 0 || maskLen == 0) = false by
      simp [show alg.digestLen ≠ 0 by omega, hm0]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.length_take_of_le]
    rw [hauxL]
    have hdiv := Nat.div_add_mod (maskLen + alg.digestLen - 1) alg.digestLen
    have hmod := Nat.mod_lt (maskLen + alg.digestLen - 1) (by omega : 0 < alg.digestLen)
    rw [Nat.mul_comm] at hdiv; omega

private theorem xorBytes_len : ∀ (xs ys : List UInt8),
    xs.length = ys.length → (xorBytes xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [xorBytes, List.length_cons]
    exact congrArg Nat.succ (xorBytes_len xs ys (Nat.succ.inj h))
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h

private theorem xorBytes_getElem : ∀ (xs ys : List UInt8) (i : Nat)
    (hlen : xs.length = ys.length) (hi : i < xs.length),
    (xorBytes xs ys)[i]'(by rw [xorBytes_len xs ys hlen]; exact hi) =
      (xs[i]'hi) ^^^ (ys[i]'(by omega))
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, hlen, hi =>
    xorBytes_getElem xs ys i (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hi)
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen

private theorem maskTopByte_len (msBits : Nat) (bs : List UInt8) :
    (maskTopByte msBits bs).length = bs.length := by
  cases bs with
  | nil => rfl
  | cons _ _ => dsimp only [maskTopByte]; split <;> rfl

private theorem maskTopByte_ne0_set0 (msBits : Nat) (bs : List UInt8)
    (hms : msBits ≠ 0) (hne : 0 < bs.length) :
    maskTopByte msBits bs =
      bs.set 0 ((bs[0]'hne) &&& UInt8.ofNat (0xff / 2 ^ (8 - msBits))) := by
  cases bs with
  | nil => simp at hne
  | cons b0 rest =>
    dsimp only [maskTopByte]
    rw [show (msBits == 0) = false from beq_eq_false_iff_ne.mpr hms]
    rfl

private theorem u8_xor_via_u32 (a b : UInt8) :
    UInt8.ofNat (BitVec.setWidth 8 (BitVec.setWidth 32 a.toBitVec ^^^
      BitVec.setWidth 32 b.toBitVec)).toNat = b ^^^ a := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _)]
  change (BitVec.setWidth 8 (BitVec.setWidth 32 a.toBitVec ^^^
    BitVec.setWidth 32 b.toBitVec)).toNat = (b.toBitVec ^^^ a.toBitVec).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_xor,
    bv_zext_toNat (by decide), bv_zext_toNat (by decide), Nat.xor_comm]
  have hlt : b.toBitVec.toNat ^^^ a.toBitVec.toNat < 2 ^ 8 :=
    Nat.xor_lt_two_pow b.toBitVec.isLt a.toBitVec.isLt
  exact Nat.mod_eq_of_lt hlt

private theorem u8_and_top_mask_eq (b : UInt8) (msBits : BitVec 32) (hms : msBits.toNat < 8) :
    (BitVec.setWidth 32 b.toBitVec &&&
      BitVec.setWidth 32 (BitVec.setWidth 8 ((255#32 : BitVec 32) <<< msBits.toNat))) =
      BitVec.setWidth 32 (b &&& UInt8.ofNat ((0xff * 2 ^ msBits.toNat) % 256)).toBitVec := by
  have hmask : BitVec.setWidth 8 ((255#32 : BitVec 32) <<< msBits.toNat) =
      (UInt8.ofNat ((0xff * 2 ^ msBits.toNat) % 256)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 8 ((255#32 : BitVec 32) <<< msBits.toNat)).toNat =
      ((0xff * 2 ^ msBits.toNat) % 256) % 256
    rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, show (255#32 : BitVec 32).toNat = 0xff
      from rfl, Nat.shiftLeft_eq, Nat.mod_mod]
    have hlt32 : 0xff * 2 ^ msBits.toNat < 2 ^ 32 := by
      have hp : 2 ^ msBits.toNat ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlt32]
  rw [hmask]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_zext_toNat (by decide), bv_zext_toNat (by decide),
    bv_zext_toNat (by decide)]
  rfl

private theorem u8_and_keep_mask_eq (b : UInt8) (msBits : BitVec 32)
    (hmsPos : 0 < msBits.toNat) (hmsLt : msBits.toNat < 8) :
    UInt8.ofNat (BitVec.setWidth 8 (BitVec.setWidth 32 b.toBitVec &&&
      BitVec.setWidth 32 (BitVec.setWidth 8 ((255#32 : BitVec 32) >>>
        ((8#32 - msBits).toNat % 32))))).toNat =
      b &&& UInt8.ofNat (0xff / 2 ^ (8 - msBits.toNat)) := by
  have hsub : (8#32 - msBits).toNat = 8 - msBits.toNat := by
    have hle : msBits ≤ 8#32 := by rw [BitVec.le_def]; change msBits.toNat ≤ 8; omega
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have hsh : (8#32 - msBits).toNat % 32 = 8 - msBits.toNat := by
    rw [hsub, Nat.mod_eq_of_lt (by omega)]
  have hmask : BitVec.setWidth 8 ((255#32 : BitVec 32) >>> ((8#32 - msBits).toNat % 32)) =
      (UInt8.ofNat (0xff / 2 ^ (8 - msBits.toNat))).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [hsh, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      show (255#32 : BitVec 32).toNat = 0xff from rfl, Nat.shiftRight_eq_div_pow]
    change (0xff / 2 ^ (8 - msBits.toNat)) % 256 = (0xff / 2 ^ (8 - msBits.toNat)) % 256
    rfl
  rw [hmask]; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _),
    BitVec.toNat_setWidth, BitVec.toNat_and, bv_zext_toNat (by decide), bv_zext_toNat (by decide)]
  have hlt : b.toBitVec.toNat &&& (UInt8.ofNat (0xff / 2 ^ (8 - msBits.toNat))).toBitVec.toNat <
      2 ^ 8 :=
    Nat.lt_of_le_of_lt Nat.and_le_left b.toBitVec.isLt
  rw [Nat.mod_eq_of_lt hlt]; exact (BitVec.toNat_and _ _).symm

private theorem bv8_ofInt_ofBytes_take1_drop (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes ((bs.drop i).take 1)) = (bs[i]'hi).toBitVec := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
  apply BitVec.eq_of_toNat_eq
  have hlt := (bs[i]'hi).toBitVec.isLt
  rw [show Int.ofBytes [bs[i]'hi] = ((bs[i]'hi).toNat : Int) by simp [Int.ofBytes],
    BitVec.toNat_ofInt]
  dsimp only [UInt8.toNat] at hlt ⊢; omega

private theorem pss_mem_inter_union {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) : (m1.union m2).inter r = ∅ := by
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.getElem?_empty]
  cases hk : ((m1.union m2).inter r)[k]? with
  | none => rfl
  | some _ =>
    have hm := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at hm
    rcases hm with ⟨h1m | h2m, hkr⟩
    · have hi : k ∈ m1.inter r := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1m, hkr⟩
      rw [h1] at hi; exact absurd hi (by simp)
    · have hi : k ∈ m2.inter r := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h2m, hkr⟩
      rw [h2] at hi; exact absurd hi (by simp)

private theorem pss_region_disj_ro {ro : RoState} {p : BitVec 64} {bs : List UInt8} {n : Nat}
    (hl : bs.length = n) (hd : (bs.At p).inter ro.mem = ∅) :
    ∀ mr, region p n mr → mr.inter ro.mem = ∅ := by
  rintro mr ⟨bs', hl', rfl⟩
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.getElem?_empty]
  cases hk : ((bs'.At p).inter ro.mem)[k]? with
  | none => rfl
  | some _ =>
    have hmem := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff] at hmem
    rcases hmem with ⟨⟨i, hi, rfl⟩, hro⟩
    have hi2 : p + BitVec.ofNat 64 i ∈ (bs.At p).inter ro.mem := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff]
      exact ⟨⟨i, by omega, rfl⟩, hro⟩
    rw [hd] at hi2; exact absurd hi2 (by simp)

private theorem pss_stack_ptr_ne_zero {ro : RoState} {m m1 : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hres : rsaNullReserved ro m)
    (hlen : 0 < bs.length) (hall : (Eq m ⋆ bytes p bs) m1)
    (hdisjB : (bs.At p).inter ro.mem = ∅) : p ≠ 0#64 := by
  intro hp0; subst hp0
  rw [bytes_eq_eq_At] at hall
  rcases sep_iff.mp hall with ⟨_, mR, _, hd, rfl, hR⟩
  have hmemR : (0#64 : BitVec 64) ∈ mR := by
    rw [← hR, mem_At_iff]; exact ⟨0, hlen, by simp⟩
  rcases hres with h0m | h0ro
  · have hi : (0#64 : BitVec 64) ∈ m.inter mR := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0m, hmemR⟩
    rw [hd] at hi; exact absurd hi (by simp)
  · have hi : (0#64 : BitVec 64) ∈ (bs.At 0#64).inter ro.mem := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hR.symm ▸ hmemR, h0ro⟩
    rw [hdisjB] at hi; exact absurd hi (by simp)

private theorem pss_null_lift {ro : RoState} {P : Mem 64 → Prop} {m m1 : Mem 64}
    (h : (P ⋆ Eq m) m1) (hres : rsaNullReserved ro m) : rsaNullReserved ro m1 := by
  rcases hres with h0m | h0ro
  · left; rcases sep_iff.mp h with ⟨_, _, hu, _, _, rfl⟩
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr h0m
  · exact Or.inr h0ro

private theorem pss_sep_subst_eq_l {P Q : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (Eq m0 ⋆ P) m1) (h0 : Q m0) : (Q ⋆ P) m1 := by
  rcases sep_iff.mp h1 with ⟨_, mP, hu, hd, rfl, hP⟩
  exact sep_iff.mpr ⟨m0, mP, hu, hd, h0, hP⟩

private theorem pss_frame_slice {R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {off len : Nat} (hr : DigestFrameBytesReadable R p bs)
    (hle : off + len ≤ bs.length) (hfit : bs.length < 2 ^ 64) :
    DigestFrameBytesReadable R (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  intro mr hmr
  obtain ⟨R', hR'⟩ := hr mr hmr
  exact ⟨_, sep_slice_focus p bs bs.length off len R' mr rfl hle hfit hR'⟩

private theorem pss_frame_extend {P R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (hr : DigestFrameBytesReadable R p bs) : DigestFrameBytesReadable (P ⋆ R) p bs := by
  intro mr hmr
  rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, _, hR⟩
  obtain ⟨R', hm2⟩ := hr m2 hR
  exact ⟨R' ⋆ Eq m1, by
    have h1 : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
    fperm h1⟩

private theorem pss_load_byte_frame {ro : RoState} {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (i : Nat) (hi : i < bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (P ⋆ R) m) (hr : DigestFrameBytesReadable R p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  obtain ⟨R', hm'⟩ := pss_frame_extend hr m hm
  exact load_byte_off_ro ro p bs bs.length i R' m rfl hi hfit hm'

private theorem pss_disj_sep_eq_m {ro : RoState} {P : Mem 64 → Prop} {m m' : Mem 64}
    (h : (P ⋆ Eq m) m') (hP : ∀ ma, P ma → ma.inter ro.mem = ∅) (hm : m.inter ro.mem = ∅) :
    m'.inter ro.mem = ∅ := by
  rcases sep_iff.mp h with ⟨ma, _, hu, _, hma, rfl⟩
  rw [← hu]; exact pss_mem_inter_union (hP ma hma) hm

private theorem pss_disj_sep_2 {ro : RoState} {A B : Mem 64 → Prop}
    (hA : ∀ ma, A ma → ma.inter ro.mem = ∅) (hB : ∀ mb, B mb → mb.inter ro.mem = ∅) :
    ∀ mc, (A ⋆ B) mc → mc.inter ro.mem = ∅ := by
  intro mc hmc; rcases sep_iff.mp hmc with ⟨ma, mb, hu, _, ha, hb⟩
  rw [← hu]; exact pss_mem_inter_union (hA ma ha) (hB mb hb)

private theorem pss_reclaim2 {dbPtr hbPtr : BitVec 64} {m m' : Mem 64}
    (hm' : (region hbPtr 64 ⋆ region dbPtr 512 ⋆ Eq m) m') :
    ∃ mH, (Eq mH ⋆ region hbPtr 64) m' ∧ (Eq m ⋆ region dbPtr 512) mH := by
  rcases sep_iff.mp (by fperm hm' : ((region dbPtr 512 ⋆ Eq m) ⋆ region hbPtr 64) m') with
    ⟨mH, mHb, hu1, hd1, hmH, hHb⟩
  exact ⟨mH, sep_iff.mpr ⟨mH, mHb, hu1, hd1, rfl, hHb⟩, by fperm hmH⟩

private theorem pss_reclaim5 {dbPtr hbPtr ctxPtr hpPtr zPtr : BitVec 64} {m m' : Mem 64}
    (hm' : (region zPtr 8 ⋆ region hpPtr 64 ⋆ region ctxPtr 208 ⋆
      region hbPtr 64 ⋆ region dbPtr 512 ⋆ Eq m) m') :
    ∃ mZ mHp mCtx mHb,
      (Eq mZ ⋆ region zPtr 8) m' ∧
      (Eq mHp ⋆ region hpPtr 64) mZ ∧
      (Eq mCtx ⋆ region ctxPtr 208) mHp ∧
      (Eq mHb ⋆ region hbPtr 64) mCtx ∧
      (Eq m ⋆ region dbPtr 512) mHb := by
  rcases sep_iff.mp (by fperm hm' :
    ((region hpPtr 64 ⋆ region ctxPtr 208 ⋆ region hbPtr 64 ⋆ region dbPtr 512 ⋆ Eq m) ⋆
      region zPtr 8) m') with ⟨mZ, m1, hu1, hd1, hmZ, h1⟩
  rcases sep_iff.mp (by fperm hmZ :
    ((region ctxPtr 208 ⋆ region hbPtr 64 ⋆ region dbPtr 512 ⋆ Eq m) ⋆
      region hpPtr 64) mZ) with ⟨mHp, m2, hu2, hd2, hmHp, h2⟩
  rcases sep_iff.mp (by fperm hmHp :
    ((region hbPtr 64 ⋆ region dbPtr 512 ⋆ Eq m) ⋆
      region ctxPtr 208) mHp) with ⟨mCtx, m3, hu3, hd3, hmCtx, h3⟩
  obtain ⟨mHb, hHb, hDb⟩ := pss_reclaim2 hmCtx
  exact ⟨mZ, mHp, mCtx, mHb,
    sep_iff.mpr ⟨mZ, m1, hu1, hd1, rfl, h1⟩,
    sep_iff.mpr ⟨mHp, m2, hu2, hd2, rfl, h2⟩,
    sep_iff.mpr ⟨mCtx, m3, hu3, hd3, rfl, h3⟩,
    hHb, hDb⟩

private theorem pss_early_bad_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hLen : Γ.Has "bssl_rsa_hash_len" bsslRsaHashLenSpec)
    {modBits hashId : BitVec 32} {mHashPtr mHashLen emPtr emLen : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} {X : XPost} {alg : RsaHashAlg}
    (hAlg : RsaHashAlg.ofId? (UInt32.ofBitVec hashId) = some alg)
    (hbad : modBits.toNat < rsaMinBits ∨ modBits.toNat > rsaMaxBits ∨
      mHashPtr = 0#64 ∨ emPtr = 0#64 ∨ mHashLen.toNat ≠ alg.digestLen ∨
      emLen.toNat ≠ (modBits.toNat + 7) / 8)
    (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_rsa_verify_pkcs1_pss_mgf1_body
      (modBits, hashId, mHashPtr, mHashLen, emPtr, emLen, ()) m Q X := by
  unfold Func.wpRoInd bssl_rsa_verify_pkcs1_pss_mgf1_body
  have hminB : rsaMinBits = 2048 := rfl
  have hmaxB : rsaMaxBits = 4096 := rfl
  by_cases hlo : modBits.toNat < rsaMinBits
  · have : modBits.toNat < 2048 := by omega
    sym => fsteps_nogrp
  by_cases hhi : modBits.toNat > rsaMaxBits
  · have : 4096 < modBits.toNat := by omega
    sym => fsteps_nogrp
  have hAlgB := pss_alg_bounds alg
  have hmdNe0 : BitVec.ofNat 64 alg.digestLen ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change alg.digestLen = 0 at this; omega
  have hmdToNat : (BitVec.ofNat 64 alg.digestLen).toNat = alg.digestLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; tactic =>
    refine rsa_wpRoInd_call_has (hint := .auto) hLen
      (fun r m1 => r.1 = BitVec.ofNat 64 alg.digestLen ∧ m = m1)
      (by dsimp only [bsslRsaHashLenSpec, vals, Arg.val]; rw [hAlg]; exact ⟨rfl, rfl⟩)
      fun ⟨hl, ⟨⟩⟩ m1 ⟨hhl, hm1⟩ => by
        subst hhl; cases hm1
        by_cases hmh0 : mHashPtr = 0#64
        · subst hmh0; sym => fsteps_nogrp
        by_cases hem0 : emPtr = 0#64
        · subst hem0; sym => fsteps_nogrp
        by_cases hmhl : mHashLen.toNat ≠ alg.digestLen
        · have hne : mHashLen ≠ BitVec.ofNat 64 alg.digestLen := fun h =>
            hmhl (by rw [h, hmdToNat])
          sym => fsteps_nogrp
        have heml : emLen.toNat ≠ (modBits.toNat + 7) / 8 := by
          rcases hbad with h | h | h | h | h | h
          · exact absurd h hlo
          · exact absurd h hhi
          · exact absurd h hmh0
          · exact absurd h hem0
          · exact absurd h hmhl
          · exact h
        have hexp : (BitVec.setWidth 64 ((modBits + (7 : BitVec 32)) >>>
            ((3 : BitVec 32).toNat % 32))).toNat = (modBits.toNat + 7) / 8 := by
          have h3 : (3 : BitVec 32).toNat % 32 = 3 := rfl
          have hadd : (modBits + (7 : BitVec 32)).toNat = modBits.toNat + 7 := by
            rw [BitVec.toNat_add, show (7 : BitVec 32).toNat = 7 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [h3, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hadd,
            Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hne : emLen ≠ BitVec.setWidth 64 ((modBits + (7 : BitVec 32)) >>>
            ((3 : BitVec 32).toNat % 32)) := fun h => heml (by rw [h, hexp])
        sym => fsteps_nogrp

private theorem pss_xor_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {dbPtr emPtr mdbLen : BitVec 64}
    {dbMask maskedDb : List UInt8} {R_x : Mem 64 → Prop} {m0 : Mem 64}
    {kExit : Expr Val Cont rs}
    (hmdbLe : mdbLen.toNat ≤ 512) (hmaskL : dbMask.length = mdbLen.toNat)
    (hembL : maskedDb.length = mdbLen.toNat)
    (hm0 : (Eq (dbMask.At dbPtr) ⋆ R_x) m0) (hrEm : DigestFrameBytesReadable R_x emPtr maskedDb)
    (hExit : ∀ ml, (Eq ((xorBytes maskedDb dbMask).At dbPtr) ⋆ R_x) ml →
      wpRoInd ro Γ Ψ Q X kExit ml) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { code := .cmp .ult i64 .bool rfl, args := (Arg.var p.1, Arg.var mdbLen, ()) }
            fun p1 =>
          .jnz (Arg.var p1.1)
            (.let_ { code := .add i64, args := (Arg.var dbPtr, Arg.var p.1, ()) } fun q1 =>
             .let_ { code := .add i64, args := (Arg.var dbPtr, Arg.var p.1, ()) } fun q2 =>
             .load i8 (Arg.var q2.1) fun ld1 =>
             .let_ { code := .add i64, args := (Arg.var emPtr, Arg.var p.1, ()) } fun q3 =>
             .load i8 (Arg.var q3.1) fun ld2 =>
             .let_ { code := .zext 8 32, args := (Arg.var ld1, ()) } fun q4 =>
             .let_ { code := .zext 8 32, args := (Arg.var ld2, ()) } fun q5 =>
             .let_ { code := .xor i32, args := (Arg.var q4.1, Arg.var q5.1, ()) } fun q6 =>
             .let_ { code := .trunc 32 8, args := (Arg.var q6.1, ()) } fun q7 =>
             .store (Arg.var q7.1) (Arg.var q1.1)
               (.let_ { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun q8 =>
                .let_ { code := .add i64, args := (Arg.var p.1, Arg.var q8.1, ()) } fun q9 =>
                .jump Js.1 (Arg.var q9.1, ())))
            kExit) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 64), ()))) m0 := by
  let xored := xorBytes maskedDb dbMask
  have hxL : xored.length = mdbLen.toNat := by
    rw [xorBytes_len maskedDb dbMask (by omega), hembL]
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ mdbLen.toNat ∧
    (Eq ((xored.take i.toNat ++ dbMask.drop i.toNat).At dbPtr) ⋆ R_x) ml
  refine rsa_wpRoInd_loop_inv Inv (fun (i, ()) _ => mdbLen.toNat - i.toNat)
    (fun J hJ => hJ (0#64, ()) m0 ⟨Nat.zero_le _, by simpa using hm0⟩)
    (fun J (i, ()) ml ⟨hile, hml⟩ ih => ?_)
  by_cases hlt : i.toNat < mdbLen.toNat
  · let cur := xored.take i.toNat ++ dbMask.drop i.toNat
    have hpref : (xored.take i.toNat).length = i.toNat := List.length_take_of_le (by omega)
    have hcurL : cur.length = mdbLen.toNat := by
      simp only [cur, List.length_append, hpref, List.length_drop, hmaskL]; omega
    have hiOfNat : BitVec.ofNat 64 i.toNat = i :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
    have hcurAt : cur[i.toNat]'(by omega) = dbMask[i.toNat]'(by omega) := by
      simp [cur, hpref]
    have hldEm : loadVal (roLoadMem ro.mem ml) i8 (emPtr + i) =
        some (maskedDb[i.toNat]'(by omega)).toBitVec := by
      have h := pss_load_byte_frame (ro := ro) i.toNat (by omega) (by omega) hml hrEm
      rwa [hiOfNat] at h
    have hcurSet : cur.set i.toNat (xored[i.toNat]'(by omega)) =
        xored.take (i.toNat + 1) ++ dbMask.drop (i.toNat + 1) := by
      dsimp only [cur]
      rw [List.take_succ_eq_append_getElem (by omega), List.set_append_right _ _ (by omega),
        hpref, Nat.sub_self, List.drop_eq_getElem_cons (by omega : i.toNat < dbMask.length),
        List.set_cons_zero, List.append_assoc, List.singleton_append]
    have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : mdbLen.toNat - (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
        mdbLen.toNat - i.toNat := by rw [hi1]; omega
    let bvXor := BitVec.setWidth 8
      (BitVec.setWidth 32 (dbMask[i.toNat]'(by omega)).toBitVec ^^^
       BitVec.setWidth 32 (maskedDb[i.toNat]'(by omega)).toBitVec)
    have hxorEq : UInt8.ofNat bvXor.toNat = xored[i.toNat]'(by omega) := by
      dsimp only [bvXor, xored]
      rw [u8_xor_via_u32, xorBytes_getElem maskedDb dbMask i.toNat (by omega) (by omega)]
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      refine ⟨(maskedDb[i.toNat]'(by omega)).toBitVec, hldEm, ?_⟩
      sym =>
        fsteps_nogrp
        tactic => exact hdec
        tactic =>
          rename_i ld m' pk pk_h _ hm'
          refine ⟨by rw [hi1]; omega, ?_⟩
          rw [hi1, ← hcurSet]
          have hldEq : ld = (dbMask[i.toNat]'(by omega)).toBitVec := by
            change BitVec.ofInt 8 (Int.ofBytes ((cur.drop i.toNat).take 1)) = _
            rw [bv8_ofInt_ofBytes_take1_drop cur i.toNat (by omega), hcurAt]
          have hpkEq : pk = cur.set i.toNat (xored[i.toNat]'(by omega)) := by
            rw [pk_h, hldEq, toBytes_1_bv8, hxorEq]
            have hsp : cur = cur.take i.toNat ++ (cur[i.toNat]'(by omega) :: cur.drop (i.toNat + 1))
                := by rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
            have hsetSp : cur.set i.toNat (xored[i.toNat]'(by omega)) =
                cur.take i.toNat ++ [xored[i.toNat]'(by omega)] ++ cur.drop (i.toNat + 1) := by
              conv => lhs; rw [hsp]
              rw [List.set_append_right _ _
                    (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
                List.length_take_of_le (by omega), Nat.sub_self, List.set_cons_zero,
                List.append_assoc, List.singleton_append]
            rw [hsetSp]
          rwa [hpkEq] at hm'
  · have hiEq : i.toNat = mdbLen.toNat := by omega
    rw [hiEq, ← hxL, List.take_length, hxL, ← hmaskL, List.drop_length, List.append_nil] at hml
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hExit ml hml

private theorem pss_ps_zero_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {dbPtr psLen : BitVec 64}
    {db : List UInt8} {R_p : Mem 64 → Prop} {m0 : Mem 64}
    {doneC : Cont [i32]} {kExit : Expr Val Cont rs}
    (hpsLe : psLen.toNat ≤ db.length) (hdbFit : db.length < 2 ^ 64)
    (hm0 : (Eq (db.At dbPtr) ⋆ R_p) m0)
    (hFail : (db.take psLen.toNat).all (· == 0) = false → doneC (0#32, ()) m0)
    (hPass : (db.take psLen.toNat).all (· == 0) = true → wpRoInd ro Γ Ψ Q X kExit m0) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { code := .cmp .ult i64 .bool rfl, args := (Arg.var p.1, Arg.var psLen, ()) }
            fun p1 =>
          .jnz (Arg.var p1.1)
            (.let_ { code := .add i64, args := (Arg.var dbPtr, Arg.var p.1, ()) } fun q1 =>
             .load i8 (Arg.var q1.1) fun ld =>
             .let_ { code := .zext 8 32, args := (Arg.var ld, ()) } fun q2 =>
             .let_ { code := .cmp .ne i32 .bool rfl,
                     args := (Arg.var q2.1, Arg.imm (0 : BitVec 32), ()) } fun q3 =>
             .jnz (Arg.var q3.1) (.jump doneC (Arg.imm (0 : BitVec 32), ()))
               (.let_ { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun q4 =>
                .let_ { code := .add i64, args := (Arg.var p.1, Arg.var q4.1, ()) } fun q5 =>
                .jump Js.1 (Arg.var q5.1, ())))
            kExit) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 64), ()))) m0 := by
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ psLen.toNat ∧ (db.take i.toNat).all (· == 0) = true ∧ m0 = ml
  refine rsa_wpRoInd_loop_inv Inv (fun (i, ()) _ => psLen.toNat - i.toNat)
    (fun J hJ => hJ (0#64, ()) m0 ⟨Nat.zero_le _, rfl, rfl⟩)
    (fun J (i, ()) ml ⟨hile, hall, hml⟩ ih => ?_)
  cases hml
  by_cases hlt : i.toNat < psLen.toNat
  · have hiDb : i.toNat < db.length := by omega
    have hiOfNat : BitVec.ofNat 64 i.toNat = i :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
    have hld : loadVal (roLoadMem ro.mem m0) i8 (dbPtr + i) = some (db[i.toNat]'hiDb).toBitVec := by
      have h := load_byte_off_ro ro dbPtr db db.length i.toNat R_p m0 rfl hiDb hdbFit hm0
      rwa [hiOfNat] at h
    have hldEq : BitVec.ofInt 8 (Int.ofBytes ((db.drop i.toNat).take 1)) =
        (db[i.toNat]'hiDb).toBitVec := bv8_ofInt_ofBytes_take1_drop db i.toNat hiDb
    by_cases hnz : db[i.toNat]'hiDb ≠ 0
    · have hne32 : BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes ((db.drop i.toNat).take 1))) ≠
          0#32 := by
        rw [hldEq]
        exact (bv8_zext32_ne_zero _).mpr fun h => hnz (UInt8.toBitVec_inj.mp h)
      have hallF : (db.take psLen.toNat).all (· == 0) = false := by
        rw [List.all_eq_false]
        refine ⟨db[i.toNat]'hiDb, ?_, by simp [hnz]⟩
        have hmem : (db.take psLen.toNat)[i.toNat]'(by rw [List.length_take_of_le hpsLe]; exact hlt)
            = db[i.toNat]'hiDb := List.getElem_take
        rw [← hmem]; exact List.getElem_mem _
      dsimp only [Blocks.get]
      sym => fsteps_nogrp; tactic => exact hallF
    · have hz : db[i.toNat]'hiDb = 0 := Classical.not_not.mp hnz
      have heq32 : BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes ((db.drop i.toNat).take 1))) =
          0#32 := by rw [hldEq, hz]; rfl
      have hallNext : (db.take (i.toNat + 1)).all (· == 0) = true := by
        rw [List.take_succ_eq_append_getElem hiDb, List.all_append, hall, hz]; rfl
      have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
        have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
        rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hdec : psLen.toNat - (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
          psLen.toNat - i.toNat := by rw [hi1]; omega
      dsimp only [Blocks.get]
      sym =>
        fsteps_nogrp
        tactic => exact hdec
        tactic => exact ⟨by rw [hi1]; omega, by rw [hi1]; exact hallNext, rfl⟩
  · have hiEq : i.toNat = psLen.toNat := by omega
    rw [hiEq] at hall
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hPass hall

private theorem pss_final_hash_cmp_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost}
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHInit : Γ.Has "rsa_hash_init" rsaHashInitSpec)
    (hHUpd : Γ.Has "rsa_hash_update" (rsaHashUpdateSpec ro))
    (hHFin : Γ.Has "rsa_hash_final" rsaHashFinalSpec)
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    {hashId : BitVec 32} {alg : RsaHashAlg}
    {mHashPtr hPtr dbPtr psBv ctxPtr hpPtr zPtr : BitVec 64}
    {mHashBs hBs dbFinal : List UInt8} {RdbRest : Mem 64 → Prop} {mj mZ : Mem 64}
    {doneZ : Cont [i32]}
    (hRo : RsaPssRodataOk ro) (hAlg : RsaHashAlg.ofId? (UInt32.ofBitVec hashId) = some alg)
    (hmhL : mHashBs.length = alg.digestLen) (hhBsL : hBs.length = alg.digestLen)
    (hpsFit : psBv.toNat + 1 + alg.digestLen ≤ dbFinal.length) (hdbFit : dbFinal.length ≤ 512)
    (hmj : (Eq (dbFinal.At dbPtr) ⋆ RdbRest) mj)
    (hmZR : (region zPtr 8 ⋆ region hpPtr 64 ⋆ region ctxPtr 208 ⋆ Eq mj) mZ)
    (hmZDisj : mZ.inter ro.mem = ∅)
    (hrMh_mj : DigestFrameBytesReadable (Eq mj) mHashPtr mHashBs)
    (hrH_mj : DigestFrameBytesReadable (Eq mj) hPtr hBs)
    (hDone : ∀ m12, (region zPtr 8 ⋆ region hpPtr 64 ⋆ region ctxPtr 208 ⋆ Eq mj) m12 →
      let salt := (dbFinal.drop (psBv.toNat + 1)).take alg.digestLen
      let hPrime := rsaHashDigest alg (kRsaPssZeroes ++ mHashBs ++ salt)
      doneZ (if hPrime == hBs then 1#32 else 0#32, ()) m12) :
    wpRoInd ro Γ Ψ Q X
      (.roAddr "k_rsa_pss_zeroes" fun roZ =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun a0 =>
        .let_ { code := .add i64, args := (Arg.var zPtr, Arg.var a0.1, ()) } fun a1 =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun a2 =>
        .let_ { code := .add i64, args := (Arg.var roZ, Arg.var a2.1, ()) } fun a3 =>
        .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
          (Arg.var a1.1, Arg.var a3.1, Arg.imm (8 : BitVec 64), ()) fun _ =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun b0 =>
        .let_ { code := .add i64, args := (Arg.var ctxPtr, Arg.var b0.1, ()) } fun b1 =>
        .call (as := [i32, i64]) (bs := [i32]) "rsa_hash_init"
          (Arg.var hashId, Arg.var b1.1, ()) fun _ =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun c0 =>
        .let_ { code := .add i64, args := (Arg.var ctxPtr, Arg.var c0.1, ()) } fun c1 =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun c2 =>
        .let_ { code := .add i64, args := (Arg.var zPtr, Arg.var c2.1, ()) } fun c3 =>
        .call (as := [i32, i64, i64, i64]) (bs := [i32]) "rsa_hash_update"
          (Arg.var hashId, Arg.var c1.1, Arg.var c3.1, Arg.imm (8 : BitVec 64), ()) fun _ =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun d0 =>
        .let_ { code := .add i64, args := (Arg.var ctxPtr, Arg.var d0.1, ()) } fun d1 =>
        .call (as := [i32, i64, i64, i64]) (bs := [i32]) "rsa_hash_update"
          (Arg.var hashId, Arg.var d1.1, Arg.var mHashPtr,
            Arg.var (BitVec.ofNat 64 alg.digestLen), ()) fun _ =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun e0 =>
        .let_ { code := .add i64, args := (Arg.var ctxPtr, Arg.var e0.1, ()) } fun e1 =>
        .let_ { code := .add i64, args := (Arg.var psBv, Arg.imm (1 : BitVec 64), ()) } fun e2 =>
        .let_ { code := .add i64, args := (Arg.var dbPtr, Arg.var e2.1, ()) } fun e3 =>
        .call (as := [i32, i64, i64, i64]) (bs := [i32]) "rsa_hash_update"
          (Arg.var hashId, Arg.var e1.1, Arg.var e3.1,
            Arg.var (BitVec.ofNat 64 alg.digestLen), ()) fun _ =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun f0 =>
        .let_ { code := .add i64, args := (Arg.var hpPtr, Arg.var f0.1, ()) } fun f1 =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun f2 =>
        .let_ { code := .add i64, args := (Arg.var ctxPtr, Arg.var f2.1, ()) } fun f3 =>
        .call (as := [i32, i64, i64]) (bs := [i32]) "rsa_hash_final"
          (Arg.var hashId, Arg.var f1.1, Arg.var f3.1, ()) fun _ =>
        .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun g0 =>
        .let_ { code := .add i64, args := (Arg.var hpPtr, Arg.var g0.1, ()) } fun g1 =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "bssl_ct_memeq"
          (Arg.var g1.1, Arg.var hPtr, Arg.var (BitVec.ofNat 64 alg.digestLen), ()) fun eqR =>
        .group (sig := [[i32]])
          (fun _ => .cons (fun r => .jump doneZ (Arg.var r.1, ())) .nil)
          (fun J =>
            .let_ { code := .cmp .eq i64 .bool rfl,
                    args := (Arg.var eqR.1, Arg.imm (1 : BitVec 64), ()) } fun cEq =>
            .jnz (Arg.var cEq.1) (.jump J.1 (Arg.imm (1 : BitVec 32), ()))
              (.jump J.1 (Arg.imm (0 : BitVec 32), ())))) mZ := by
  have hAlgB := pss_alg_bounds alg
  have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hmdNe0 : BitVec.ofNat 64 alg.digestLen ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change alg.digestLen = 0 at this; omega
  have hmdToNat : (BitVec.ofNat 64 alg.digestLen).toNat = alg.digestLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨roZPtr, RroZ, hroZAddr, hroZMem⟩ := hRo.1
  refine ⟨roZPtr, hroZAddr, ?_⟩
  let RzRest := region hpPtr 64 ⋆ region ctxPtr 208 ⋆ Eq mj
  sym => fsteps_nogrp; tactic =>
    refine rsa_wpRoInd_call_has (hint := .auto) hCopy
      (fun _ m7 => (Eq (kRsaPssZeroes.At zPtr) ⋆ RzRest) m7)
      (by
        dsimp only [bsslMemcpyU8Spec, vals, Arg.val, lift2]
        rw [hsext0, BitVec.add_zero, BitVec.add_zero]
        right; right
        exact ⟨kRsaPssZeroes, RzRest, rfl, by dsimp only [RzRest]; fperm hmZR,
          Or.inr ⟨hmZDisj, RroZ, hroZMem⟩, fun _ h => h⟩)
      fun _ m7 hm7 => by
        let RctxH := Eq (kRsaPssZeroes.At zPtr) ⋆ region hpPtr 64 ⋆ Eq mj
        sym => fsteps_nogrp; tactic =>
          refine rsa_wpRoInd_call_has (hint := .auto) hHInit
            (fun _ m8 => (RsaHashCtxMem alg [] ctxPtr ⋆ RctxH) m8)
            (by
              dsimp only [rsaHashInitSpec, vals, Arg.val, lift2]
              rw [hAlg, hsext0, BitVec.add_zero]
              exact ⟨RctxH, by dsimp only [RctxH, RzRest] at hm7 ⊢; fperm hm7, fun _ h => h⟩)
            fun _ m8 hm8 => by
              sym => fsteps_nogrp; tactic =>
                refine rsa_wpRoInd_call_has (hint := .auto) hHUpd
                  (fun _ m9 => (RsaHashCtxMem alg kRsaPssZeroes ctxPtr ⋆ RctxH) m9)
                  (by
                    dsimp only [rsaHashUpdateSpec, vals, Arg.val, lift2]
                    rw [hAlg, hsext0, BitVec.add_zero, BitVec.add_zero]; dsimp only
                    rw [ite_eq_right (by decide : (8 : BitVec 64) ≠ 0#64)]
                    refine ⟨[], kRsaPssZeroes, RctxH, rfl, by cases alg <;> decide, hm8,
                      fun mr hmr =>
                        ⟨region hpPtr 64 ⋆ Eq mj, by dsimp only [RctxH] at hmr; fperm hmr⟩,
                      fun _ h => by simpa using h⟩)
                  fun _ m9 hm9 => by
                    sym => fsteps_nogrp; tactic =>
                      refine rsa_wpRoInd_call_has (hint := .auto) hHUpd
                        (fun _ m10 => (RsaHashCtxMem alg (kRsaPssZeroes ++ mHashBs) ctxPtr ⋆
                          RctxH) m10)
                        (by
                          dsimp only [rsaHashUpdateSpec, vals, Arg.val, lift2]
                          rw [hAlg, hsext0, BitVec.add_zero]; dsimp only
                          rw [ite_eq_right hmdNe0, hmdToNat]
                          refine ⟨kRsaPssZeroes, mHashBs, RctxH, hmhL,
                            by cases alg <;> simp [rsaHashMaxBytes, kRsaPssZeroes] <;> omega,
                            hm9, pss_frame_extend hrMh_mj, fun _ h => h⟩)
                        fun _ m10 hm10 => by
                          let salt := (dbFinal.drop (psBv.toNat + 1)).take alg.digestLen
                          have hsaltL : salt.length = alg.digestLen := by
                            rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
                          have hps1 : psBv + (1 : BitVec 64) =
                              BitVec.ofNat 64 (psBv.toNat + 1) := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                              show (1 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hrSalt_mj : DigestFrameBytesReadable (Eq mj)
                              (dbPtr + (psBv + (1 : BitVec 64))) salt := by
                            rw [hps1]
                            have hrDb_mj : DigestFrameBytesReadable (Eq mj) dbPtr dbFinal :=
                              fun mr hmr => ⟨RdbRest, hmr ▸ hmj⟩
                            exact pss_frame_slice hrDb_mj hpsFit (by omega)
                          sym => fsteps_nogrp; tactic =>
                            refine rsa_wpRoInd_call_has (hint := .auto) hHUpd
                              (fun _ m11 => (RsaHashCtxMem alg (kRsaPssZeroes ++ mHashBs ++ salt)
                                ctxPtr ⋆ RctxH) m11)
                              (by
                                dsimp only [rsaHashUpdateSpec, vals, Arg.val, lift2]
                                rw [hAlg, hsext0, BitVec.add_zero]; dsimp only
                                rw [ite_eq_right hmdNe0, hmdToNat]
                                refine ⟨kRsaPssZeroes ++ mHashBs, salt, RctxH, hsaltL,
                                  by cases alg <;> simp [rsaHashMaxBytes, kRsaPssZeroes] <;> omega,
                                  hm10, pss_frame_extend hrSalt_mj, fun _ h => h⟩)
                              fun _ m11 hm11 => by
                                let hPrime := rsaHashDigest alg (kRsaPssZeroes ++ mHashBs ++ salt)
                                have hspHp : region hpPtr 64 =
                                    (region hpPtr alg.digestLen ⋆
                                     region (hpPtr + BitVec.ofNat 64 alg.digestLen)
                                       (64 - alg.digestLen)) := by
                                  have h := region_split (a := hpPtr) (n1 := alg.digestLen)
                                    (n2 := 64 - alg.digestLen) (by omega)
                                  rwa [show alg.digestLen + (64 - alg.digestLen) = 64 by omega] at h
                                let Rfin := Eq (kRsaPssZeroes.At zPtr) ⋆
                                  region (hpPtr + BitVec.ofNat 64 alg.digestLen)
                                    (64 - alg.digestLen) ⋆ Eq mj
                                sym => fsteps_nogrp; tactic =>
                                  refine rsa_wpRoInd_call_has (hint := .auto) hHFin
                                    (fun _ m12 => (Eq (hPrime.At hpPtr) ⋆ region ctxPtr 208 ⋆
                                      Rfin) m12)
                                    (by
                                      dsimp only [rsaHashFinalSpec, vals, Arg.val, lift2]
                                      rw [hAlg, hsext0, BitVec.add_zero, BitVec.add_zero]
                                      refine ⟨kRsaPssZeroes ++ mHashBs ++ salt, Rfin,
                                        by cases alg <;> simp [rsaHashMaxBytes, kRsaPssZeroes] <;>
                                          omega,
                                        by dsimp only [RctxH] at hm11; rw [hspHp] at hm11
                                           dsimp only [Rfin]; fperm hm11,
                                        fun _ h => h⟩)
                                    fun _ m12 hm12 => by
                                      have hrH_m12 : BytesReadable ro m12 hPtr hBs := by
                                        left
                                        obtain ⟨R', hR'⟩ := hrH_mj mj rfl
                                        have h1 := pss_sep_subst_eq_l
                                          (by dsimp only [Rfin] at hm12; fperm hm12 :
                                            (Eq mj ⋆ _) m12) hR'
                                        exact ⟨_, by fperm h1⟩
                                      have hrHp_m12 : BytesReadable ro m12 hpPtr hPrime :=
                                        Or.inl ⟨region ctxPtr 208 ⋆ Rfin, by fperm hm12⟩
                                      have hm12Back : (region zPtr 8 ⋆ region hpPtr 64 ⋆
                                          region ctxPtr 208 ⋆ Eq mj) m12 := by
                                        have h1 := eq_At_to_region_sep (p := hpPtr)
                                          (n := alg.digestLen) (pss_digest_len alg _)
                                          (by fperm hm12)
                                        have h2 := eq_At_to_region_sep (p := zPtr) (n := 8) rfl
                                          (by dsimp only [Rfin] at h1; fperm h1)
                                        rw [hspHp]; fperm h2
                                      sym => fsteps_nogrp; tactic =>
                                        refine rsa_wpRoInd_call_has (hint := .auto) hEq
                                          (fun r m13 => r.1 = (if hPrime = hBs then 1#64 else 0#64)
                                            ∧ m12 = m13)
                                          (by
                                            dsimp only [bsslCtMemeqSpec, vals, Arg.val, lift2]
                                            rw [hsext0, BitVec.add_zero, hmdToNat]
                                            exact ⟨hPrime, hBs, pss_digest_len alg _, hhBsL,
                                              hrHp_m12, hrH_m12, ⟨rfl, rfl⟩⟩)
                                          fun ⟨eqV, ⟨⟩⟩ m13 ⟨heqV, hm13⟩ => by
                                            subst heqV; cases hm13
                                            have hD := hDone m12 hm12Back
                                            by_cases hmatch : hPrime = hBs
                                            · have hbeq : (rsaHashDigest alg (kRsaPssZeroes ++
                                                  mHashBs ++ (dbFinal.drop (psBv.toNat + 1)).take
                                                    alg.digestLen) == hBs) = true :=
                                                beq_iff_eq.mpr hmatch
                                              rw [ite_eq_left hmatch]
                                              dsimp only at hD; rw [hbeq] at hD
                                              simp only [↓reduceIte] at hD
                                              sym => fsteps_nogrp
                                            · have hbeq : (rsaHashDigest alg (kRsaPssZeroes ++
                                                  mHashBs ++ (dbFinal.drop (psBv.toNat + 1)).take
                                                    alg.digestLen) == hBs) = false :=
                                                beq_eq_false_iff_ne.mpr hmatch
                                              rw [ite_eq_right hmatch]
                                              dsimp only at hD; rw [hbeq] at hD
                                              simp only [Bool.false_eq_true, ↓reduceIte] at hD
                                              sym => fsteps_nogrp

private theorem pss_prefix_arith (alg : RsaHashAlg) (modBits : BitVec 32)
    (mHashLen emLen : BitVec 64)
    (hnbRange : 2048 ≤ modBits.toNat ∧ modBits.toNat ≤ 4096)
    (hmhlEq : mHashLen.toNat = alg.digestLen)
    (hemlEq : emLen.toNat = (modBits.toNat + 7) / 8) :
    BitVec.ofNat 64 alg.digestLen ≠ 0#64 ∧
    (BitVec.ofNat 64 alg.digestLen).toNat = alg.digestLen ∧
    mHashLen = BitVec.ofNat 64 alg.digestLen ∧
    emLen = BitVec.setWidth 64
      ((modBits + (7 : BitVec 32)) >>> ((3 : BitVec 32).toNat % 32)) ∧
    ((modBits - (1 : BitVec 32)) &&& (7 : BitVec 32)).toNat = (modBits.toNat - 1) % 8 := by
  have hAlgB := pss_alg_bounds alg
  have hmdToNat : (BitVec.ofNat 64 alg.digestLen).toNat = alg.digestLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmdNe0 : BitVec.ofNat 64 alg.digestLen ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [hmdToNat] at this; change alg.digestLen = 0 at this; omega
  have hmhBv : mHashLen = BitVec.ofNat 64 alg.digestLen :=
    BitVec.eq_of_toNat_eq (by rw [hmhlEq, hmdToNat])
  have hexpEq : (BitVec.setWidth 64 ((modBits + (7 : BitVec 32)) >>>
      ((3 : BitVec 32).toNat % 32))).toNat = (modBits.toNat + 7) / 8 := by
    have h3 : (3 : BitVec 32).toNat % 32 = 3 := rfl
    have hadd : (modBits + (7 : BitVec 32)).toNat = modBits.toNat + 7 := by
      rw [BitVec.toNat_add, show (7 : BitVec 32).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [h3, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hadd,
      Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hemBv : emLen = BitVec.setWidth 64 ((modBits + (7 : BitVec 32)) >>>
      ((3 : BitVec 32).toNat % 32)) := BitVec.eq_of_toNat_eq (by rw [hemlEq, hexpEq])
  have hmsBv : ((modBits - (1 : BitVec 32)) &&& (7 : BitVec 32)).toNat =
      (modBits.toNat - 1) % 8 := by
    have h1 : (1 : BitVec 32) ≤ modBits := by
      rw [BitVec.le_def]; change 1 ≤ modBits.toNat; omega
    rw [BitVec.toNat_and, BitVec.toNat_sub_of_le h1, show (1 : BitVec 32).toNat = 1 from rfl,
      show (7 : BitVec 32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨hmdNe0, hmdToNat, hmhBv, hemBv, hmsBv⟩

private theorem pss_emsa_top_bad (alg : RsaHashAlg) (mHashBs emBs : List UInt8) (modBitsN : Nat)
    (hnbRange : 2048 ≤ modBitsN ∧ modBitsN ≤ 4096)
    (hmhL : mHashBs.length = alg.digestLen) (hemL : emBs.length = (modBitsN + 7) / 8)
    (hemPos : 0 < emBs.length)
    (htopBad : (emBs[0]'hemPos &&& UInt8.ofNat ((0xff * 2 ^ ((modBitsN - 1) % 8)) % 256)) ≠ 0) :
    emsaPssVerify (rsaHashDigest alg) alg.digestLen mHashBs emBs modBitsN alg.digestLen =
      false := by
  have hAlgB := pss_alg_bounds alg
  have hminB : rsaMinBits = 2048 := rfl
  have hmaxB : rsaMaxBits = 4096 := rfl
  have hem0Get : emBs.getD 0 0 = emBs[0]'hemPos := by simp [List.getD, hemPos]
  unfold emsaPssVerify; dsimp only
  have hc1 : (decide (modBitsN < rsaMinBits) || decide (modBitsN > rsaMaxBits) ||
      (alg.digestLen == 0)) = false := by
    simp [hminB, hmaxB, show alg.digestLen ≠ 0 by omega]; omega
  have hc2 : (mHashBs.length != alg.digestLen) = false := by rw [hmhL]; exact bne_self_eq_false _
  have hc3 : (emBs.length != (modBitsN + 7) / 8) = false := by rw [hemL]; exact bne_self_eq_false _
  rw [hc1, hc2, hc3]; simp only [Bool.false_eq_true, ↓reduceIte, hem0Get]
  rw [bne_iff_ne.mpr htopBad]; simp

private theorem pss_emsa_after_top (alg : RsaHashAlg) (mHashBs emBs : List UInt8) (modBitsN : Nat)
    (hnbRange : 2048 ≤ modBitsN ∧ modBitsN ≤ 4096)
    (hmhL : mHashBs.length = alg.digestLen) (hemL : emBs.length = (modBitsN + 7) / 8)
    (hemPos : 0 < emBs.length)
    (htopOk : (emBs[0]'hemPos &&& UInt8.ofNat ((0xff * 2 ^ ((modBitsN - 1) % 8)) % 256)) = 0) :
    let msBitsN := (modBitsN - 1) % 8
    let emBs' := if msBitsN == 0 then emBs.drop 1 else emBs
    emsaPssVerify (rsaHashDigest alg) alg.digestLen mHashBs emBs modBitsN alg.digestLen =
      if emBs'.getD (emBs'.length - 1) 0 != 0xbc then false
      else
        let maskedDbLen := emBs'.length - alg.digestLen - 1
        let maskedDb := emBs'.take maskedDbLen
        let h := (emBs'.drop maskedDbLen).take alg.digestLen
        let dbMask := mgf1 (rsaHashDigest alg) alg.digestLen h maskedDbLen
        let db := maskTopByte msBitsN (xorBytes maskedDb dbMask)
        let psLen := maskedDbLen - alg.digestLen - 1
        let ps := db.take psLen
        let sep := db.getD psLen 0
        let salt := (db.drop (psLen + 1)).take alg.digestLen
        if !(ps.all (· == 0)) || sep != 0x01 then false
        else rsaHashDigest alg (kRsaPssZeroes ++ mHashBs ++ salt) == h := by
  have hAlgB := pss_alg_bounds alg
  have hminB : rsaMinBits = 2048 := rfl
  have hmaxB : rsaMaxBits = 4096 := rfl
  have hem0Get : emBs.getD 0 0 = emBs[0]'hemPos := by simp [List.getD, hemPos]
  have hem'Ge : 255 ≤ (if ((modBitsN - 1) % 8 == 0) then emBs.drop 1 else emBs).length := by
    by_cases h0 : (modBitsN - 1) % 8 = 0 <;> simp [h0, hemL] <;> omega
  have hminOk : ¬ ((if ((modBitsN - 1) % 8 == 0) then emBs.drop 1 else emBs).length <
      alg.digestLen + alg.digestLen + 2) := by omega
  unfold emsaPssVerify; dsimp only
  have hc1 : (decide (modBitsN < rsaMinBits) || decide (modBitsN > rsaMaxBits) ||
      (alg.digestLen == 0)) = false := by
    simp [hminB, hmaxB, show alg.digestLen ≠ 0 by omega]; omega
  have hc2 : (mHashBs.length != alg.digestLen) = false := by rw [hmhL]; exact bne_self_eq_false _
  have hc3 : (emBs.length != (modBitsN + 7) / 8) = false := by rw [hemL]; exact bne_self_eq_false _
  rw [hc1, hc2, hc3]; simp only [Bool.false_eq_true, ↓reduceIte, hem0Get]
  rw [show (emBs[0]'hemPos &&& UInt8.ofNat ((0xff * 2 ^ ((modBitsN - 1) % 8)) % 256) != 0) =
    false by rw [htopOk]; rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (if (if ((modBitsN - 1) % 8 == 0) then emBs.drop 1 else emBs).length <
      alg.digestLen + alg.digestLen + 2 then false else _) = _
  rw [ite_eq_right hminOk]

private theorem pss_len_arith (alg : RsaHashAlg) (emL' : BitVec 64) (n : Nat)
    (hem'L : n = emL'.toNat) (hnGe : 255 ≤ n ∧ n ≤ 512) :
    let mdbBv := emL' - BitVec.ofNat 64 alg.digestLen - (1 : BitVec 64)
    let psBv := mdbBv - BitVec.ofNat 64 alg.digestLen - (1 : BitVec 64)
    (BitVec.ofNat 64 alg.digestLen <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) +
      (2 : BitVec 64)).toNat = 2 * alg.digestLen + 2 ∧
    (emL' - (1 : BitVec 64)).toNat = n - 1 ∧
    BitVec.ofNat 64 (n - 1) = emL' - (1 : BitVec 64) ∧
    mdbBv.toNat = n - alg.digestLen - 1 ∧
    BitVec.ofNat 64 (n - alg.digestLen - 1) = mdbBv ∧
    psBv.toNat = n - alg.digestLen - 1 - alg.digestLen - 1 ∧
    BitVec.ofNat 64 (n - alg.digestLen - 1 - alg.digestLen - 1) = psBv := by
  have hAlgB := pss_alg_bounds alg
  have hmdToNat : (BitVec.ofNat 64 alg.digestLen).toNat = alg.digestLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsh1 : (BitVec.ofNat 64 alg.digestLen <<<
      ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) +
      (2 : BitVec 64)).toNat = 2 * alg.digestLen + 2 := by
    have hs1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
    rw [hs1, BitVec.toNat_add, BitVec.toNat_shiftLeft, hmdToNat, Nat.shiftLeft_eq,
      show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hlastSub : (emL' - (1 : BitVec 64)).toNat = n - 1 := by
    have hle1 : (1 : BitVec 64) ≤ emL' := by rw [BitVec.le_def]; change 1 ≤ emL'.toNat; omega
    rw [BitVec.toNat_sub_of_le hle1, show (1 : BitVec 64).toNat = 1 from rfl, hem'L]
  have hlastOfNat : BitVec.ofNat 64 (n - 1) = emL' - (1 : BitVec 64) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hlastSub, Nat.mod_eq_of_lt (by omega)])
  have hmdbBv : (emL' - BitVec.ofNat 64 alg.digestLen - (1 : BitVec 64)).toNat =
      n - alg.digestLen - 1 := by
    have h1 : BitVec.ofNat 64 alg.digestLen ≤ emL' := by rw [BitVec.le_def, hmdToNat]; omega
    have hs1 : (emL' - BitVec.ofNat 64 alg.digestLen).toNat = n - alg.digestLen := by
      rw [BitVec.toNat_sub_of_le h1, hmdToNat, hem'L]
    have h2 : (1 : BitVec 64) ≤ emL' - BitVec.ofNat 64 alg.digestLen := by
      rw [BitVec.le_def, hs1]; change 1 ≤ n - alg.digestLen; omega
    rw [BitVec.toNat_sub_of_le h2, hs1]; rfl
  have hmdbOfNat : BitVec.ofNat 64 (n - alg.digestLen - 1) =
      emL' - BitVec.ofNat 64 alg.digestLen - (1 : BitVec 64) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hmdbBv, Nat.mod_eq_of_lt (by omega)])
  let mdbBv := emL' - BitVec.ofNat 64 alg.digestLen - (1 : BitVec 64)
  have hpsBv : (mdbBv - BitVec.ofNat 64 alg.digestLen - (1 : BitVec 64)).toNat =
      n - alg.digestLen - 1 - alg.digestLen - 1 := by
    have h1 : BitVec.ofNat 64 alg.digestLen ≤ mdbBv := by
      rw [BitVec.le_def, hmdToNat, hmdbBv]; omega
    have hs1 : (mdbBv - BitVec.ofNat 64 alg.digestLen).toNat =
        n - alg.digestLen - 1 - alg.digestLen := by
      rw [BitVec.toNat_sub_of_le h1, hmdToNat, hmdbBv]
    have h2 : (1 : BitVec 64) ≤ mdbBv - BitVec.ofNat 64 alg.digestLen := by
      rw [BitVec.le_def, hs1]; change 1 ≤ n - alg.digestLen - 1 - alg.digestLen; omega
    rw [BitVec.toNat_sub_of_le h2, hs1]; rfl
  have hpsOfNat : BitVec.ofNat 64 (n - alg.digestLen - 1 - alg.digestLen - 1) =
      mdbBv - BitVec.ofNat 64 alg.digestLen - (1 : BitVec 64) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hpsBv, Nat.mod_eq_of_lt (by omega)])
  exact ⟨hsh1, hlastSub, hlastOfNat, hmdbBv, hmdbOfNat, hpsBv, hpsOfNat⟩

private theorem pss_combine_3bufs {ro : RoState} {m mj mCtx mHp mZ : Mem 64}
    {dbPtr hbPtr ctxPtr hpPtr zPtr : BitVec 64} {pkCtx pkHp : List UInt8}
    (hpkCtxL : pkCtx.length = 208) (hpkHpL : pkHp.length = 64)
    (hmCtx' : (Eq mj ⋆ bytes ctxPtr pkCtx) mCtx)
    (hmHp' : (Eq mCtx ⋆ bytes hpPtr pkHp) mHp)
    (hmZ' : (Eq mHp ⋆ bytes zPtr (Int.toBytes 8 (0#64).toInt)) mZ)
    (hrec2 : (region hbPtr 64 ⋆ region dbPtr 512 ⋆ Eq m) mj)
    (hzDisjFn : ∀ m_r, region zPtr 8 m_r → m_r.inter ro.mem = ∅)
    (hhpDisjFn : ∀ m_r, region hpPtr 64 m_r → m_r.inter ro.mem = ∅)
    (hctxDisjFn : ∀ m_r, region ctxPtr 208 m_r → m_r.inter ro.mem = ∅)
    (hhbDisjFn : ∀ m_r, region hbPtr 64 m_r → m_r.inter ro.mem = ∅)
    (hdbDisjFn : ∀ m_r, region dbPtr 512 m_r → m_r.inter ro.mem = ∅)
    (hDisj : m.inter ro.mem = ∅) :
    (region zPtr 8 ⋆ region hpPtr 64 ⋆ region ctxPtr 208 ⋆ Eq mj) mZ ∧
    mZ.inter ro.mem = ∅ := by
  have hmZR0 : (region zPtr 8 ⋆ Eq mHp) mZ := by
    rw [bytes_eq_eq_At] at hmZ'
    exact eq_At_to_region_sep (Int.toBytes_length 8 _) (by fperm hmZ')
  have hmCtxR : (region ctxPtr 208 ⋆ Eq mj) mCtx := by
    rw [bytes_eq_eq_At] at hmCtx'
    exact eq_At_to_region_sep hpkCtxL (by fperm hmCtx')
  have hmHpR : (region hpPtr 64 ⋆ region ctxPtr 208 ⋆ Eq mj) mHp := by
    rw [bytes_eq_eq_At] at hmHp'
    have h1 := eq_At_to_region_sep hpkHpL (by fperm hmHp')
    have h2 := pss_sep_subst_eq_l (by fperm h1) hmCtxR
    fperm h2
  have hmZR : (region zPtr 8 ⋆ region hpPtr 64 ⋆ region ctxPtr 208 ⋆ Eq mj) mZ := by
    have h2 := pss_sep_subst_eq_l (by fperm hmZR0) hmHpR
    fperm h2
  have hmZDisj : mZ.inter ro.mem = ∅ := by
    have h1 := pss_sep_subst_eq_l (by fperm hmZR : (Eq mj ⋆ _) mZ) hrec2
    exact pss_disj_sep_eq_m (by fperm h1)
      (pss_disj_sep_2 hzDisjFn (pss_disj_sep_2 hhpDisjFn
        (pss_disj_sep_2 hctxDisjFn (pss_disj_sep_2 hhbDisjFn hdbDisjFn)))) hDisj
  exact ⟨hmZR, hmZDisj⟩

private theorem pss_lift_frame_mj {R P : Mem 64 → Prop} {m mj : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (hRm : R m) (hmj : (Eq m ⋆ P) mj) (hr : DigestFrameBytesReadable R p bs) :
    DigestFrameBytesReadable (Eq mj) p bs := fun mr hmr => by
  subst hmr
  have h1 := pss_sep_subst_eq_l hmj (hr m hRm |>.choose_spec)
  exact ⟨_, by fperm h1⟩

private theorem pss_top_mask_pk_eq (dbXor : List UInt8) (modBits : BitVec 32)
    (hdbPos : 0 < dbXor.length)
    (hms0 : (modBits.toNat - 1) % 8 ≠ 0)
    (hmsBv : ((modBits - 1#32) &&& 7#32).toNat = (modBits.toNat - 1) % 8) :
    let ld0 : BitVec 8 := BitVec.ofInt 8 (Int.ofBytes ((dbXor.drop 0).take 1))
    let km : BitVec 32 := BitVec.setWidth 32
      (BitVec.setWidth 8 (255#32 >>> ((8#32 - (modBits - 1#32 &&& 7#32)).toNat % 32)))
    Int.toBytes 1 (BitVec.setWidth 8 (BitVec.setWidth 32 ld0 &&& km)).toInt ++ dbXor.drop 1 =
      maskTopByte ((modBits.toNat - 1) % 8) dbXor := by
  dsimp only
  have hldEq : BitVec.ofInt 8 (Int.ofBytes ((dbXor.drop 0).take 1)) =
      (dbXor[0]'hdbPos).toBitVec := bv8_ofInt_ofBytes_take1_drop dbXor 0 hdbPos
  have hfinSet := maskTopByte_ne0_set0 ((modBits.toNat - 1) % 8) dbXor hms0 hdbPos
  have hkm := u8_and_keep_mask_eq (dbXor[0]'hdbPos) ((modBits - 1#32) &&& 7#32)
    (by rw [hmsBv]; omega) (by rw [hmsBv]; omega)
  rw [hmsBv] at hkm
  rw [hldEq, toBytes_1_bv8, hkm, hfinSet]
  cases dbXor with
  | cons _ _ => rfl
  | nil => exact absurd hdbPos (Nat.not_lt_zero _)

/-- FrameCalc V2.9 WP proof for `bssl_rsa_verify_pkcs1_pss_mgf1`. -/
public theorem bssl_rsa_verify_pkcs1_pss_mgf1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLen : Γ.Has "bssl_rsa_hash_len" bsslRsaHashLenSpec)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMgf1 : Γ.Has "bssl_pkcs1_mgf1" (bsslPkcs1Mgf1Spec ro))
    (hHInit : Γ.Has "rsa_hash_init" rsaHashInitSpec)
    (hHUpd : Γ.Has "rsa_hash_update" (rsaHashUpdateSpec ro))
    (hHFin : Γ.Has "rsa_hash_final" rsaHashFinalSpec)
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, bsslRsaVerifyPkcs1PssMgf1Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_verify_pkcs1_pss_mgf1_body a m Q X := by
  rintro ⟨modBits, hashId, mHashPtr, mHashLen, emPtr, emLen, ⟨⟩⟩ m Q X
    ⟨hRo, hDisj, hNull, hspec⟩
  cases hAlg : RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
  | none =>
    rw [hAlg] at hspec; dsimp only at hspec
    unfold Func.wpRoInd bssl_rsa_verify_pkcs1_pss_mgf1_body
    by_cases hlo : modBits.toNat < 2048
    · sym => fsteps_nogrp
    by_cases hhi : 4096 < modBits.toNat
    · sym => fsteps_nogrp
    sym => fsteps_nogrp; tactic =>
      refine rsa_wpRoInd_call_has (hint := .auto) hLen (fun r m1 => r.1 = 0#64 ∧ m = m1)
        (by dsimp only [bsslRsaHashLenSpec, vals, Arg.val]; rw [hAlg]; exact ⟨rfl, rfl⟩)
        fun ⟨hl, ⟨⟩⟩ m1 ⟨hhl, hm1⟩ => by subst hhl; cases hm1; sym => fsteps_nogrp
  | some alg =>
    rw [hAlg] at hspec; dsimp only at hspec
    by_cases hbad : modBits.toNat < rsaMinBits ∨ modBits.toNat > rsaMaxBits ∨
        mHashPtr = 0#64 ∨ emPtr = 0#64 ∨ mHashLen.toNat ≠ alg.digestLen ∨
        emLen.toNat ≠ (modBits.toNat + 7) / 8
    · rw [ite_eq_left hbad] at hspec
      exact pss_early_bad_wp hLen hAlg hbad hspec
    rw [ite_eq_right hbad] at hspec
    rcases hspec with ⟨mHashBs, emBs, R, hmhL, hemL, hRm, hrMh, hrEm, hQ⟩
    have hminB : rsaMinBits = 2048 := rfl
    have hmaxB : rsaMaxBits = 4096 := rfl
    have hnbRange : 2048 ≤ modBits.toNat ∧ modBits.toNat ≤ 4096 :=
      ⟨by omega, by omega⟩
    have hAlgB := pss_alg_bounds alg
    have hmhNe0 : mHashPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hemNe0 : emPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hmhlEq : mHashLen.toNat = alg.digestLen :=
      Classical.not_not.mp fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hemlEq : emLen.toNat = (modBits.toNat + 7) / 8 :=
      Classical.not_not.mp fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    obtain ⟨hmdNe0, hmdToNat, hmhBv, hemBv, hmsBv⟩ :=
      pss_prefix_arith alg modBits mHashLen emLen hnbRange hmhlEq hemlEq
    have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    let msBitsBv := (modBits - (1 : BitVec 32)) &&& (7 : BitVec 32)
    let msBitsN := (modBits.toNat - 1) % 8
    have hmsLt8 : msBitsBv.toNat < 8 := by rw [hmsBv]; omega
    have hemPos : 0 < emBs.length := by omega
    have hldEm0 : loadVal (roLoadMem ro.mem m) i8 (emPtr + 0#64) =
        some (emBs[0]'hemPos).toBitVec := by
      obtain ⟨R', hm'⟩ := hrEm m hRm
      exact load_byte_off_ro ro emPtr emBs emBs.length 0 R' m rfl hemPos (by omega) hm'
    have hem0Get : emBs.getD 0 0 = emBs[0]'hemPos := by simp [List.getD, hemPos]
    unfold Func.wpRoInd bssl_rsa_verify_pkcs1_pss_mgf1_body
    sym => fsteps_nogrp; tactic =>
      refine rsa_wpRoInd_call_has (hint := .auto) hLen
        (fun r m1 => r.1 = BitVec.ofNat 64 alg.digestLen ∧ m = m1)
        (by dsimp only [bsslRsaHashLenSpec, vals, Arg.val]; rw [hAlg]; exact ⟨rfl, rfl⟩)
        fun ⟨hl, ⟨⟩⟩ m1 ⟨hhl, hm1⟩ => by
          subst hhl; cases hm1
          sym => fsteps_nogrp; tactic =>
            refine ⟨(emBs[0]'hemPos).toBitVec, by rwa [hsext0], ?_⟩
            have htopAnd := u8_and_top_mask_eq (emBs[0]'hemPos) msBitsBv hmsLt8
            rw [hmsBv] at htopAnd
            by_cases htopBad : (emBs[0]'hemPos &&& UInt8.ofNat ((0xff * 2 ^ msBitsN) % 256)) ≠ 0
            · have hne32 : (BitVec.setWidth 32 (emBs[0]'hemPos).toBitVec &&&
                  BitVec.setWidth 32 (BitVec.setWidth 8 ((255#32 : BitVec 32) <<<
                    (msBitsBv.toNat % 32)))) ≠ 0#32 := by
                rw [Nat.mod_eq_of_lt (by omega : msBitsBv.toNat < 32), hmsBv, htopAnd]
                exact (bv8_zext32_ne_zero _).mpr fun h => htopBad (UInt8.toBitVec_inj.mp h)
              have hpssF := pss_emsa_top_bad alg mHashBs emBs modBits.toNat hnbRange
                (by rw [hmhL, hmhlEq]) (by rw [hemL, hemlEq]) hemPos htopBad
              rw [hpssF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps_nogrp
            · have htopOk : (emBs[0]'hemPos &&& UInt8.ofNat ((0xff * 2 ^ msBitsN) % 256)) = 0 :=
                Classical.not_not.mp htopBad
              have heq32 : (BitVec.setWidth 32 (emBs[0]'hemPos).toBitVec &&&
                  BitVec.setWidth 32 (BitVec.setWidth 8 ((255 : BitVec 32) <<<
                    (((modBits - (1 : BitVec 32)) &&& (7 : BitVec 32)).toNat % 32)))) = 0#32 := by
                rw [Nat.mod_eq_of_lt (by omega : msBitsBv.toNat < 32), hmsBv,
                  show (255 : BitVec 32) = 255#32 from rfl, htopAnd, htopOk]; rfl
              let emBs' := if msBitsN == 0 then emBs.drop 1 else emBs
              have hemBs'L : emBs'.length =
                  if msBitsN = 0 then (modBits.toNat + 7) / 8 - 1 else (modBits.toNat + 7) / 8 := by
                dsimp only [emBs']; by_cases h0 : msBitsN = 0 <;> simp [h0, hemL, hemlEq]
              sym => fstep; fstep; fstep; fstep; fstep; tactic =>
                -- Join after if (ms_bits == 0) { em = em + 1; em_len = em_len - 1; }
                refine rsa_wpRoInd_join_group (ts := [i64, i64])
                  (fun (emP', emL', ()) mj =>
                    m = mj ∧ emBs'.length = emL'.toNat ∧
                    DigestFrameBytesReadable R emP' emBs')
                  (fun _ (emP', emL', ()) mj ⟨hmj, hem'L, hrEm'⟩ => ?_)
                  (fun Jms hJms => by
                    by_cases h0 : msBitsN = 0
                    · have hbv0 : msBitsBv = 0#32 := BitVec.eq_of_toNat_eq (by rw [hmsBv]; exact h0)
                      have hdrop : emBs' = emBs.drop 1 := by simp [emBs', h0]
                      have hlen1 : (emLen - (1 : BitVec 64)).toNat = emBs'.length := by
                        have hle1 : (1 : BitVec 64) ≤ emLen := by
                          rw [BitVec.le_def]; change 1 ≤ emLen.toNat; omega
                        rw [BitVec.toNat_sub_of_le hle1, show (1 : BitVec 64).toNat = 1 from rfl,
                          hemBs'L, ite_eq_left h0, hemlEq]
                      have hrDrop : DigestFrameBytesReadable R (emPtr + 1#64) emBs' := by
                        rw [hdrop]
                        have h := pss_frame_slice hrEm (off := 1) (len := emBs.length - 1)
                          (by omega) (by omega)
                        rwa [List.take_of_length_le (by simp)] at h
                      sym => fsteps_nogrp; tactic => exact ⟨rfl, hlen1.symm, hrDrop⟩
                    · have hbvNe : msBitsBv ≠ 0#32 := fun h =>
                        h0 (by have := congrArg BitVec.toNat h; rwa [hmsBv] at this)
                      have hsame : emBs' = emBs := by
                        dsimp only [emBs']
                        rw [show (msBitsN == 0) = false from beq_eq_false_iff_ne.mpr h0]; rfl
                      sym => fsteps_nogrp; tactic =>
                        exact ⟨rfl, by rw [hsame, hemL], by rwa [hsame]⟩)
                cases hmj
                have hem'Ge : 255 ≤ emBs'.length ∧ emBs'.length ≤ 512 := by
                  rw [hemBs'L]; split <;> omega
                obtain ⟨hsh1, hlastSub, hlastOfNat, hmdbBv, hmdbOfNat, hpsBv, hpsOfNat⟩ :=
                  pss_len_arith alg emL' emBs'.length hem'L hem'Ge
                have hlastLt : emBs'.length - 1 < emBs'.length := by omega
                have hldLast : loadVal (roLoadMem ro.mem m) i8 (emP' + (emL' - (1 : BitVec 64))) =
                    some (emBs'[emBs'.length - 1]'hlastLt).toBitVec := by
                  obtain ⟨R', hm'⟩ := hrEm' m hRm
                  have h := load_byte_off_ro ro emP' emBs' emBs'.length (emBs'.length - 1) R' m rfl
                    hlastLt (by omega) hm'
                  rwa [hlastOfNat] at h
                have hlastGet : emBs'.getD (emBs'.length - 1) 0 = emBs'[emBs'.length - 1]'hlastLt :=
                  by simp [List.getD, hlastLt]
                have hpssStep1 := pss_emsa_after_top alg mHashBs emBs modBits.toNat hnbRange
                  (by rw [hmhL, hmhlEq]) (by rw [hemL, hemlEq]) hemPos htopOk
                rw [hpssStep1] at hQ
                sym => fsteps_nogrp; tactic =>
                  refine ⟨(emBs'[emBs'.length - 1]'hlastLt).toBitVec, hldLast, ?_⟩
                  by_cases hbc : emBs'[emBs'.length - 1]'hlastLt ≠ 0xbc
                  · have hne32 : BitVec.setWidth 32 (emBs'[emBs'.length - 1]'hlastLt).toBitVec ≠
                        188#32 := fun h => hbc (by
                          apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
                          have := congrArg BitVec.toNat h
                          rwa [bv_zext_toNat (by decide)] at this)
                    rw [hlastGet, bne_iff_ne.mpr hbc] at hQ
                    simp only [↓reduceIte, Bool.false_eq_true] at hQ
                    sym => fsteps_nogrp
                  · have hbcEq : emBs'[emBs'.length - 1]'hlastLt = 0xbc := Classical.not_not.mp hbc
                    have heq32 : BitVec.setWidth 32 (emBs'[emBs'.length - 1]'hlastLt).toBitVec =
                        188#32 := by rw [hbcEq]; rfl
                    rw [hlastGet, hbcEq] at hQ
                    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hQ
                    -- Allocate stack db[512] and h_buf[64]
                    let mdbLenN := emBs'.length - alg.digestLen - 1
                    let mdbBv := emL' - BitVec.ofNat 64 alg.digestLen - (1 : BitVec 64)
                    let maskedDb := emBs'.take mdbLenN
                    let hBs := (emBs'.drop mdbLenN).take alg.digestLen
                    have hmaskedL : maskedDb.length = mdbLenN := List.length_take_of_le (by omega)
                    have hhBsL : hBs.length = alg.digestLen := by
                      rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
                    have hrMasked : DigestFrameBytesReadable R emP' maskedDb := by
                      have h := pss_frame_slice hrEm' (off := 0) (len := mdbLenN) (by omega)
                        (by omega)
                      simpa [maskedDb] using h
                    have hrH : DigestFrameBytesReadable R (emP' + mdbBv) hBs := by
                      dsimp only [mdbBv, mdbLenN]; rw [← hmdbOfNat]
                      exact pss_frame_slice hrEm' (off := mdbLenN) (len := alg.digestLen)
                        (by omega) (by omega)
                    have hrMh_m : DigestFrameBytesReadable (Eq m) mHashPtr mHashBs :=
                      fun mr hmr => hmr ▸ hrMh m hRm
                    have hrEm'_m : DigestFrameBytesReadable (Eq m) emP' maskedDb :=
                      fun mr hmr => hmr ▸ hrMasked m hRm
                    have hrH_m : DigestFrameBytesReadable (Eq m) (emP' + mdbBv) hBs :=
                      fun mr hmr => hmr ▸ hrH m hRm
                    sym => fsteps_nogrp; tactic =>
                      rename_i dbPtr dbBs _ hdbBsL hdisjDb mD1 hmD1 _ _
                      have hdbNe0 : dbPtr ≠ 0#64 :=
                        pss_stack_ptr_ne_zero hNull (by omega) hmD1 hdisjDb
                      have hdbDisjFn := pss_region_disj_ro hdbBsL hdisjDb
                      refine wpRoInd_zero_init_loop (by decide) hdbBsL
                        (by rw [bytes_eq_eq_At] at hmD1; fperm hmD1) fun mD2 hmD2 _ => ?_
                      have hmD2r : (region dbPtr 512 ⋆ Eq m) mD2 :=
                        eq_At_to_region_sep (List.length_replicate ..) hmD2
                      have hNullD2 : rsaNullReserved ro mD2 := pss_null_lift hmD2r hNull
                      sym => fstep; tactic =>
                        rename_i hbPtr hbBs _ hhbBsL hdisjHb mH1 hmH1 _ _
                        have hhbNe0 : hbPtr ≠ 0#64 :=
                          pss_stack_ptr_ne_zero hNullD2 (by omega) hmH1 hdisjHb
                        have hhbDisjFn := pss_region_disj_ro hhbBsL hdisjHb
                        sym => fsteps_nogrp; tactic =>
                          rename_i mH2 pkH _ hpkHL hmH2
                          have hmH2r : (region hbPtr 64 ⋆ region dbPtr 512 ⋆ Eq m) mH2 := by
                            rw [bytes_eq_eq_At] at hmH2
                            have h1 := eq_At_to_region_sep (p := hbPtr) (bs := pkH) (n := 64)
                              (by omega) (by fperm hmH2)
                            have h2 := pss_sep_subst_eq_l (by fperm h1) hmD2r
                            fperm h2
                          have hspHb : region hbPtr 64 =
                              (region hbPtr alg.digestLen ⋆
                               region (hbPtr + BitVec.ofNat 64 alg.digestLen)
                                 (64 - alg.digestLen)) := by
                            have h := region_split (a := hbPtr) (n1 := alg.digestLen)
                              (n2 := 64 - alg.digestLen) (by omega)
                            rwa [show alg.digestLen + (64 - alg.digestLen) = 64 by omega] at h
                          have hspDb : region dbPtr 512 =
                              (region dbPtr mdbLenN ⋆
                               region (dbPtr + BitVec.ofNat 64 mdbLenN) (512 - mdbLenN)) := by
                            have h := region_split (a := dbPtr) (n1 := mdbLenN)
                              (n2 := 512 - mdbLenN) (by omega)
                            rwa [show mdbLenN + (512 - mdbLenN) = 512 by omega] at h
                          rw [hspHb, hspDb] at hmH2r
                          let RhbRest := region (hbPtr + BitVec.ofNat 64 alg.digestLen)
                            (64 - alg.digestLen) ⋆ region dbPtr mdbLenN ⋆
                            region (dbPtr + BitVec.ofNat 64 mdbLenN) (512 - mdbLenN) ⋆ Eq m
                          -- 1. bssl_memcpy_u8(&h_buf[0], h_ptr, h_len)
                          refine rsa_wpRoInd_call_has (hint := .auto) hCopy
                            (fun _ m3 => (Eq (hBs.At hbPtr) ⋆ RhbRest) m3)
                            (by
                              dsimp only [bsslMemcpyU8Spec, vals, Arg.val, lift2]
                              rw [hsext0, BitVec.add_zero, hmdToNat]
                              right; right
                              refine ⟨hBs, RhbRest, hhBsL, by dsimp only [RhbRest]; fperm hmH2r,
                                Or.inl (pss_frame_extend hrH_m), fun _ h => h⟩)
                            fun _ m3 hm3 => by
                              let RdbRest := Eq (hBs.At hbPtr) ⋆
                                region (hbPtr + BitVec.ofNat 64 alg.digestLen)
                                  (64 - alg.digestLen) ⋆
                                region (dbPtr + BitVec.ofNat 64 mdbLenN) (512 - mdbLenN) ⋆ Eq m
                              let dbMask := mgf1 (rsaHashDigest alg) alg.digestLen hBs mdbLenN
                              have hdbMaskL : dbMask.length = mdbLenN :=
                                pss_mgf1_len alg hBs mdbLenN
                              -- 2. bssl_pkcs1_mgf1(&db[0], masked_db_len, &h_buf[0], h_len, id)
                              sym => fsteps_nogrp; tactic =>
                                refine rsa_wpRoInd_call_has (hint := .auto) hMgf1
                                  (fun r m4 => r.1 = 1#32 ∧ (Eq (dbMask.At dbPtr) ⋆ RdbRest) m4)
                                  (by
                                    dsimp only [bsslPkcs1Mgf1Spec, vals, Arg.val, lift2]
                                    rw [hAlg, hsext0, BitVec.add_zero, BitVec.add_zero]; dsimp only
                                    have hnoN : ¬ ((mdbBv ≠ 0#64 ∧ dbPtr = 0#64) ∨
                                        (BitVec.ofNat 64 alg.digestLen ≠ 0#64 ∧ hbPtr = 0#64)) := by
                                      intro h; rcases h with h | h
                                      · exact hdbNe0 h.2
                                      · exact hhbNe0 h.2
                                    rw [ite_eq_right hnoN, hmdbBv, hmdToNat]
                                    refine ⟨hBs, RdbRest, hhBsL,
                                      by have : rsaMaxBytes = 512 := rfl; omega,
                                      by cases alg <;> decide,
                                      by dsimp only [RdbRest, RhbRest] at hm3 ⊢; fperm hm3,
                                      Or.inr (fun mr hmr =>
                                        ⟨region (hbPtr + BitVec.ofNat 64 alg.digestLen)
                                          (64 - alg.digestLen) ⋆
                                         region (dbPtr + BitVec.ofNat 64 mdbLenN)
                                           (512 - mdbLenN) ⋆ Eq m,
                                         by dsimp only [RdbRest] at hmr; fperm hmr⟩),
                                      fun _ => trivial, fun _ h => ⟨rfl, h⟩⟩)
                                  fun ⟨rcM, ⟨⟩⟩ m4 ⟨hrcM, hm4⟩ => by
                                    subst hrcM
                                    sym => fsteps_nogrp; tactic =>
                                      -- 3. XOR loop: db[i] ^= em'[i]
                                      refine pss_xor_loop_wp (by rw [hmdbBv]; omega)
                                        (by rw [hmdbBv]; exact hdbMaskL)
                                        (by rw [hmdbBv]; exact hmaskedL) hm4
                                        (pss_frame_extend hrEm'_m) fun m5 hm5 => ?_
                                      let dbXor := xorBytes maskedDb dbMask
                                      have hdbXorL : dbXor.length = mdbLenN := by
                                        rw [xorBytes_len maskedDb dbMask (by omega), hmaskedL]
                                      let dbFinal := maskTopByte msBitsN dbXor
                                      have hdbFinL : dbFinal.length = mdbLenN := by
                                        rw [maskTopByte_len, hdbXorL]
                                      -- 4. Join after if (ms_bits != 0) db[0] &= keep_mask
                                      refine rsa_wpRoInd_join_group
                                        (fun _ mj => (Eq (dbFinal.At dbPtr) ⋆ RdbRest) mj)
                                        (fun _ _ mj hmj => ?_)
                                        (fun Jm hJm => by
                                          by_cases hms0 : msBitsN = 0
                                          · have hbv0 : msBitsBv = 0#32 :=
                                              BitVec.eq_of_toNat_eq (by rw [hmsBv]; exact hms0)
                                            have hsame : dbFinal = dbXor := by
                                              dsimp only [dbFinal, maskTopByte]
                                              cases dbXor with
                                              | nil => rfl
                                              | cons _ _ => simp [hms0]
                                            sym => fsteps_nogrp; tactic =>
                                              rw [hsame]; exact hm5
                                          · have hbvNe : msBitsBv ≠ 0#32 := fun h =>
                                              hms0 (by have := congrArg BitVec.toNat h
                                                       rwa [hmsBv] at this)
                                            have hdbPos : 0 < dbXor.length := by omega
                                            sym => fsteps_nogrp; tactic =>
                                              rename_i ld0 m6 pk0 pk0_h _ hm6
                                              have hpkEq : pk0 = dbFinal := by
                                                rw [pk0_h]
                                                exact pss_top_mask_pk_eq dbXor modBits hdbPos hms0
                                                  hmsBv
                                              rwa [hpkEq] at hm6)
                                      -- 5. Check PS zero bytes + 0x01 separator
                                      let psLenN := mdbLenN - alg.digestLen - 1
                                      let psBv := mdbBv - BitVec.ofNat 64 alg.digestLen -
                                        (1 : BitVec 64)
                                      change psBv.toNat = psLenN at hpsBv
                                      change BitVec.ofNat 64 psLenN = psBv at hpsOfNat
                                      have hrec2 : (region hbPtr 64 ⋆ region dbPtr 512 ⋆ Eq m) mj :=
                                        by
                                          have h1 := eq_At_to_region_sep (p := dbPtr)
                                            (n := mdbLenN) hdbFinL hmj
                                          have h2 := eq_At_to_region_sep (p := hbPtr)
                                            (n := alg.digestLen) hhBsL
                                            (by dsimp only [RdbRest] at h1; fperm h1)
                                          rw [hspHb, hspDb]; fperm h2
                                      obtain ⟨mH_e, hHb_e, hDb_e⟩ := pss_reclaim2 hrec2
                                      sym => fsteps_nogrp; tactic =>
                                        refine pss_ps_zero_loop_wp (by rw [hpsBv, hdbFinL]; omega)
                                          (by omega) hmj
                                          (fun hallF => by
                                            rw [hpsBv] at hallF
                                            have hfail : (!(dbFinal.take psLenN).all (· == 0) ||
                                                (dbFinal.getD psLenN 0 != 0x01)) = true := by
                                              simp [hallF]
                                            rw [hfail] at hQ
                                            simp only [↓reduceIte, Bool.false_eq_true] at hQ
                                            sym => fsteps_nogrp; tactic =>
                                              refine ⟨mH_e, hHb_e, ?_⟩
                                              sym => fsteps_nogrp; tactic =>
                                                refine ⟨m, hDb_e, ?_⟩
                                                sym => fsteps_nogrp)
                                          fun hallT => by
                                            rw [hpsBv] at hallT
                                            have hsepLt : psLenN < dbFinal.length := by omega
                                            have hldSep : loadVal (roLoadMem ro.mem mj) i8
                                                (dbPtr + psBv) =
                                                some (dbFinal[psLenN]'hsepLt).toBitVec := by
                                              have h := load_byte_off_ro ro dbPtr dbFinal
                                                dbFinal.length psLenN RdbRest mj rfl hsepLt
                                                (by omega) hmj
                                              rwa [hpsOfNat] at h
                                            have hsepGet : dbFinal.getD psLenN 0 =
                                                dbFinal[psLenN]'hsepLt := by
                                              simp [List.getD, hsepLt]
                                            sym => fsteps_nogrp; tactic =>
                                              refine ⟨(dbFinal[psLenN]'hsepLt).toBitVec, hldSep, ?_⟩
                                              by_cases hsepBad : dbFinal[psLenN]'hsepLt ≠ 0x01
                                              · have hne32 : BitVec.setWidth 32
                                                    (dbFinal[psLenN]'hsepLt).toBitVec ≠ 1#32 :=
                                                  fun h => hsepBad (by
                                                    apply UInt8.toBitVec_inj.mp
                                                    apply BitVec.eq_of_toNat_eq
                                                    have := congrArg BitVec.toNat h
                                                    rwa [bv_zext_toNat (by decide)] at this)
                                                have hfail : (!(dbFinal.take psLenN).all (· == 0) ||
                                                    (dbFinal.getD psLenN 0 != 0x01)) = true := by
                                                  rw [hsepGet, bne_iff_ne.mpr hsepBad]; simp
                                                rw [hfail] at hQ
                                                simp only [↓reduceIte, Bool.false_eq_true] at hQ
                                                sym => fsteps_nogrp; tactic =>
                                                  refine ⟨mH_e, hHb_e, ?_⟩
                                                  sym => fsteps_nogrp; tactic =>
                                                    refine ⟨m, hDb_e, ?_⟩
                                                    sym => fsteps_nogrp
                                              · have hsep1 : dbFinal[psLenN]'hsepLt = 0x01 :=
                                                  Classical.not_not.mp hsepBad
                                                have heq32 : BitVec.setWidth 32
                                                    (dbFinal[psLenN]'hsepLt).toBitVec = 1#32 := by
                                                  rw [hsep1]; rfl
                                                have hokPs : (!(dbFinal.take psLenN).all (· == 0) ||
                                                    (dbFinal.getD psLenN 0 != 0x01)) = false := by
                                                  rw [hallT, hsepGet, hsep1]; rfl
                                                rw [hokPs] at hQ
                                                simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                                                -- 6. Stack allocate ctx[208], h_prime[64], zeroes
                                                sym => fsteps_nogrp; tactic =>
                                                  rename_i zPtr zBs _ hzBsL hdisjZ _ _ _
                                                    hdoneZ mZ hmZ
                                                  have hexZ : ∃ (mHp : Mem 64), mHp = _ ∧
                                                      (Eq mHp ⋆ bytes zPtr
                                                        (Int.toBytes 8 (0#64).toInt)) mZ :=
                                                    ⟨_, rfl, hmZ⟩
                                                  rcases hexZ with ⟨mHp, hmHpEq, hmZ'⟩
                                                  have hexHp : ∃ (mCtx : Mem 64)
                                                      (hpPtr : BitVec 64) (pkHp bsHp : List UInt8),
                                                      mCtx = _ ∧ hpPtr = _ ∧
                                                        (Eq mCtx ⋆ bytes hpPtr pkHp) mHp ∧
                                                        pkHp.length = 64 ∧ bsHp.length = 64 ∧
                                                        (bsHp.At hpPtr).inter ro.mem = ∅ :=
                                                    ⟨_, _, _, _, rfl, rfl,
                                                      by rw [hmHpEq]; assumption, by omega,
                                                      by assumption, by assumption⟩
                                                  rcases hexHp with ⟨mCtx, hpPtr, pkHp, bsHp,
                                                    hmCtxEq, hhpEq, hmHp', hpkHpL, hbsHpL,
                                                    hdisjHp⟩
                                                  have hexCtx : ∃ (ctxPtr : BitVec 64)
                                                      (pkCtx bsCtx : List UInt8), ctxPtr = _ ∧
                                                        (Eq mj ⋆ bytes ctxPtr pkCtx) mCtx ∧
                                                        pkCtx.length = 208 ∧ bsCtx.length = 208 ∧
                                                        (bsCtx.At ctxPtr).inter ro.mem = ∅ :=
                                                    ⟨_, _, _, rfl, by rw [hmCtxEq]; assumption,
                                                      by omega, by assumption, by assumption⟩
                                                  rcases hexCtx with ⟨ctxPtr, pkCtx, bsCtx, hctxEq,
                                                    hmCtx', hpkCtxL, hbsCtxL, hdisjCtx⟩
                                                  obtain ⟨hmZR, hmZDisj⟩ := pss_combine_3bufs
                                                    hpkCtxL hpkHpL hmCtx' hmHp' hmZ' hrec2
                                                    (pss_region_disj_ro hzBsL hdisjZ)
                                                    (pss_region_disj_ro hbsHpL hdisjHp)
                                                    (pss_region_disj_ro hbsCtxL hdisjCtx)
                                                    hhbDisjFn hdbDisjFn hDisj
                                                  rw [← hhpEq, ← hctxEq]
                                                  have hrMh_mj := pss_lift_frame_mj hRm
                                                    (by dsimp only [RdbRest] at hmj
                                                        fperm hmj : (Eq m ⋆ _) mj) hrMh
                                                  have hrH_mj := pss_lift_frame_mj hRm
                                                    (by dsimp only [RdbRest] at hmj
                                                        fperm hmj : (Eq m ⋆ _) mj) hrH
                                                  refine pss_final_hash_cmp_wp hCopy hHInit hHUpd
                                                    hHFin hEq hRo hAlg (by rw [hmhL, hmhlEq]) hhBsL
                                                    (by rw [hpsBv, hdbFinL]; omega)
                                                    (by rw [hdbFinL]; omega) hmj hmZR hmZDisj
                                                    hrMh_mj hrH_mj fun m12 hm12Back => by
                                                      have hrec5 : (region zPtr 8 ⋆
                                                          region hpPtr 64 ⋆ region ctxPtr 208 ⋆
                                                          region hbPtr 64 ⋆ region dbPtr 512 ⋆
                                                          Eq m) m12 := by
                                                        have h1 := pss_sep_subst_eq_l
                                                          (by fperm hm12Back : (Eq mj ⋆ _) m12)
                                                          hrec2
                                                        fperm h1
                                                      obtain ⟨mZ_e, mHp_e, mCtx_e, mHb_e,
                                                        hZe, hHpe, hCtxe, hHbe, hDbe⟩ :=
                                                        pss_reclaim5 hrec5
                                                      rw [hhpEq] at hHpe
                                                      rw [hctxEq] at hCtxe
                                                      rw [hpsBv]
                                                      exact hdoneZ _ m12 ⟨mZ_e, hZe, by
                                                        sym => fsteps_nogrp; tactic =>
                                                          refine ⟨mHp_e, hHpe, ?_⟩
                                                          sym => fsteps_nogrp; tactic =>
                                                            refine ⟨mCtx_e, hCtxe, ?_⟩
                                                            sym => fsteps_nogrp; tactic =>
                                                              refine ⟨mHb_e, hHbe, ?_⟩
                                                              sym => fsteps_nogrp; tactic =>
                                                                refine ⟨m, hDbe, ?_⟩
                                                                sym => fsteps_nogrp⟩

#assert_std3 bssl_rsa_verify_pkcs1_pss_mgf1_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
