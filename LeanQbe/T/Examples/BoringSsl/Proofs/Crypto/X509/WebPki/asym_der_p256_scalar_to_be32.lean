/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `asym_der_p256_scalar_to_be32`

Proves `asym_der_p256_scalar_to_be32_wp` against `asymDerP256ScalarToBe32Spec ro`
(`parseDerP256Scalar32`, strict minimal DER unsigned integer to 32-byte BE NIST P-256 scalar
satisfying `1 ≤ v < n256`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private def zeroU64From {rs : List Ty} (p : Val i64) (off : Nat) :
    Nat → Expr Val Cont rs → Expr Val Cont rs
  | 0, k => k
  | n + 1, k =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p, Arg.imm (BitVec.ofNat 64 off), ()) } fun q =>
    .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (zeroU64From p (off + 8) n k)

private theorem store_region_u64_off {p : BitVec 64} {n off : Nat}
    (hfit : off + 8 ≤ n) (hn : n ≤ 2 ^ 64) (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    storeOk m i64 (p + BitVec.ofNat 64 off) ∧
      (region p n ⋆ R) (storeMem m i64 (p + BitVec.ofNat 64 off) v) := by
  have hSp1 : region p n = (region p off ⋆ region (p + BitVec.ofNat 64 off) (n - off)) := by
    have h := region_split (a := p) (n1 := off) (n2 := n - off) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at h
  have hSp2 : region (p + BitVec.ofNat 64 off) (n - off) =
      (region (p + BitVec.ofNat 64 off) 8 ⋆
        region (p + BitVec.ofNat 64 off + 8#64) (n - off - 8)) := by
    have h := region_split (a := p + BitVec.ofNat 64 off) (n1 := 8) (n2 := n - off - 8) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at h
  rw [hSp1, hSp2] at hm
  obtain ⟨old, hmCell⟩ := region_to_cell64
    (by fperm hm : (region (p + BitVec.ofNat 64 off) 8 ⋆
      (region p off ⋆ region (p + BitVec.ofNat 64 off + 8#64) (n - off - 8) ⋆ R)) m)
  obtain ⟨hok, hm'⟩ := store_cell64 v hmCell
  refine ⟨hok, ?_⟩
  have hmReg := sep_mono (fun _ h => cell_to_region (b := 8) h) hm'
  rw [hSp1, hSp2]; fperm hmReg

private theorem wpRoInd_zero_u64_0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hm : (region p n ⋆ R) m) (h8 : 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (Arg.imm 0#64) (Arg.var p) k) m := by
  have hst := store_region_u64_off (off := 0) (by omega) hn 0#64 hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst
  exact ⟨hst.1, hk _ hst.2⟩

private theorem wpRoInd_zero_u64_off {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {off : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p n ⋆ R) m) (hfit : off.toNat + 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p, Arg.imm off, ()) } fun q =>
                        .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) k) m := by
  have hst := store_region_u64_off (off := off.toNat) hfit hn 0#64 hm
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at hst
  exact ⟨hst.1, hk _ hst.2⟩

private theorem wpRoInd_zeroU64From {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {sz : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} :
    ∀ {off cnt : Nat} {m : Mem 64}, (region p sz ⋆ R) m → off + 8 * cnt ≤ sz → sz ≤ 2 ^ 64 →
      (∀ m', (region p sz ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') →
      wpRoInd ro Γ Ψ Q X (zeroU64From p off cnt k) m
  | _, 0, _, hm, _, _, hk => hk _ hm
  | off, cnt + 1, _, hm, hfit, hsz, hk =>
    wpRoInd_zero_u64_off hm (by simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]; omega) hsz
      fun _ h1 => wpRoInd_zeroU64From h1 (by omega) hsz hk

private theorem wpRoInd_sa_z1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    (sz cnt : Nat) {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 →
      ∀ d : Cont ts,
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → d res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wpRoInd ro Γ Ψ Q X (.stackalloc sz 1 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroU64From p 8 cnt (b p d))) k) m :=
  wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, hsz⟩ fun p _ h0 _ _ _ _ d hd =>
    wpRoInd_zero_u64_0 h0 (by omega) (by omega) fun _ h1 =>
      wpRoInd_zeroU64From h1 (by omega) (by omega) fun _ h2 => hb p _ h2 d hd

private theorem fromBytesBE_eq_littleEndian_reverse (bs : List UInt8) :
    fromBytesBE bs = littleEndian bs.reverse := by
  have haux : ∀ (xs : List UInt8) (acc : Nat),
      xs.foldl (fun a b => a * 256 + b.toNat) acc =
        littleEndian xs.reverse + 2 ^ (8 * xs.length) * acc := by
    intro xs; induction xs with
    | nil => intro acc; simp [littleEndian]
    | cons b rest ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, littleEndian_append, List.length_reverse,
        littleEndian, Nat.mul_zero, Nat.add_zero, List.length_cons]
      rw [ih (acc * 256 + b.toNat)]
      have hpow : 2 ^ (8 * (rest.length + 1)) = 2 ^ (8 * rest.length) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [hpow, Nat.mul_add, Nat.mul_comm acc 256, ← Nat.mul_assoc]; omega
  simpa [fromBytesBE] using haux bs 0

private theorem fromBytesBE_zeros_append (n : Nat) (bs : List UInt8) :
    fromBytesBE (List.replicate n 0 ++ bs) = fromBytesBE bs := by
  induction n with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ, fromBytesBE] using ih

private theorem wpRoInd_call_memcpy_var {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {dst src nBv : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hl : bs.length = nBv.toNat) (hm : (region dst nBv.toNat ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R src bs)
    (hk : ∀ m', (Eq (bs.At dst) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
      (Arg.var dst, Arg.var src, Arg.var nBv, ()) k) m := by
  refine wpRoInd_call_has hCpy (fun () m' => (Eq (bs.At dst) ⋆ R) m') ?_ fun () m' hm' => hk m' hm'
  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
  exact Or.inr (Or.inr ⟨bs, R, hl, hm, hfb, fun _ h => h⟩)

private theorem wpRoInd_sub64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} (hk : wpRoInd ro Γ Ψ Q X (k (a.val - b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m :=
  hk

/-- Canonical FrameCalc V2.9 WP proof for `asym_der_p256_scalar_to_be32`. -/
public theorem asym_der_p256_scalar_to_be32_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hValid : Γ.Has "p256_scalar_valid" p256ScalarValidSpec) :
    ∀ a m Q X, asymDerP256ScalarToBe32Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_der_p256_scalar_to_be32_body a m Q X := by
  rintro ⟨inPtr, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_der_p256_scalar_to_be32_body
  dsimp only [asymDerP256ScalarToBe32Spec] at hspec
  by_cases hi0 : inPtr = 0#64
  · subst hi0; rw [ite_eq_left rfl] at hspec
    refine wpRoInd_call_has hInt (fun r m' => r.1 = 0#32 ∧ m' = m) ?_ ?_
    · dsimp only [asymIsValidDerIntegerSpec, vals, Arg.val]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'; exact wpRoInd_jnz_ne0_0 hspec
  rw [ite_eq_right hi0] at hspec
  obtain ⟨_, cbs, R, hm, hBody⟩ := hspec
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0] at hBody
    refine wpRoInd_call_has hInt (fun r m' => r.1 = 0#32 ∧ m' = m) ?_ ?_
    · dsimp only [asymIsValidDerIntegerSpec, vals, Arg.val]
      rw [ite_eq_right hi0]; refine ⟨cbs, region outPtr 32 ⋆ R, by fperm hm, ?_⟩
      rw [ite_eq_left hl0]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'; exact wpRoInd_jnz_ne0_0 hBody
  rw [ite_eq_right hl0] at hBody
  obtain ⟨bs, hbsLen, hfb, hMatch⟩ := hBody
  have hbsBr : BytesReadable ro m cbs.data bs :=
    webPkiFrameBytesReadable_to_bytesReadable (by fperm hm) hfb
  have hLdData : loadVal (roLoadMem ro.mem m) i64 inPtr = some cbs.data :=
    load_cbs_data_ro (by fperm hm)
  have hLdLen : loadVal (roLoadMem ro.mem m) i64 (inPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro (by fperm hm)
  have hOneNe : decide ((1 : BitVec 32) ≠ 0#32) = true := by decide
  refine wpRoInd_call_is_valid_der_integer24 hInt hi0 hbsLen (by fperm hm) hbsBr ?_
  rw [hOneNe]
  cases hVal : derIntegerValid24 bs true with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hNone : parseDerP256Scalar32 bs = none := by simp [parseDerP256Scalar32, hVal]
    rw [hNone] at hMatch
    exact wpRoInd_jnz_ne0_0 (hMatch m hm)
  | true =>
    simp only [↓reduceIte]; refine wpRoInd_jnz_ne0_1 ?_
    have hPos : 0 < bs.length := by
      have : cbs.len.toNat ≠ 0 := fun hz => hl0 (BitVec.eq_of_toNat_eq hz); omega
    have hbsFit : bs.length < 2 ^ 64 := hbsLen ▸ cbs.len.isLt
    let offN : Nat := if decide (bs.length > 1) && bs.getD 0 0 == 0x00 then 1 else 0
    have hoffLe : offN ≤ bs.length := by dsimp only [offN]; split <;> omega
    have hbodyEq : (if decide (bs.length > 1) && bs.getD 0 0 == 0x00 then bs.drop 1 else bs) =
        bs.drop offN := by dsimp only [offN]; split <;> simp
    let body := bs.drop offN
    have hBodyLen : body.length = bs.length - offN := List.length_drop
    refine wpRoInd_join_group (fun r mj => mj = m ∧ r.1 = BitVec.ofNat 64 offN) ?_ ?_
    · rintro _ ⟨offBv, ⟨⟩⟩ mj ⟨hmj, hoffEq⟩; subst mj; subst hoffEq
      refine ⟨cbs.len, hLdLen, ?_⟩
      have hOffLt : offN < 2 ^ 64 := by omega
      have hMagEq : cbs.len - BitVec.ofNat 64 offN = BitVec.ofNat 64 body.length := by
        apply BitVec.eq_of_toNat_eq
        have hle : BitVec.ofNat 64 offN ≤ cbs.len := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt]; omega
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, ← hbsLen,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64), hBodyLen]
      dsimp only
      refine wpRoInd_sub64 ?_
      dsimp only [Arg.val]
      rw [hMagEq]
      by_cases hMag0 : body.length = 0
      · have hEq0 : (BitVec.ofNat 64 body.length == 0#64) = true := by rw [hMag0]; rfl
        have hNone : parseDerP256Scalar32 bs = none := by
          unfold parseDerP256Scalar32; rw [hVal]; dsimp only; rw [hbodyEq]
          have hnil : bs.drop offN = [] := List.eq_nil_of_length_eq_zero hMag0
          simp [hnil]
        rw [hNone] at hMatch
        exact ⟨fun _ => hMatch m hm, fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
      have hNe0 : (BitVec.ofNat 64 body.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)] at ht
        exact hMag0 ht
      refine ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => ?_⟩
      by_cases hGt32 : body.length > 32
      · have hUgt : (32#64 : BitVec 64).ult (BitVec.ofNat 64 body.length) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64),
            show (32#64 : BitVec 64).toNat = 32 from rfl, decide_eq_true_eq]; exact hGt32
        have hNone : parseDerP256Scalar32 bs = none := by
          unfold parseDerP256Scalar32; rw [hVal]; dsimp only; rw [hbodyEq]
          rw [show decide ((bs.drop offN).length > 32) = true from decide_eq_true hGt32]; simp
        rw [hNone] at hMatch
        exact ⟨fun _ => hMatch m hm, fun hf => absurd (hUgt.symm.trans hf) (by decide)⟩
      have hUgtF : (32#64 : BitVec 64).ult (BitVec.ofNat 64 body.length) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64),
          show (32#64 : BitVec 64).toNat = 32 from rfl, decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hUgtF.symm.trans ht) (by decide), fun _ => ?_⟩
      let padN : Nat := 32 - body.length
      have hPadEq : (32#64 : BitVec 64) - BitVec.ofNat 64 body.length = BitVec.ofNat 64 padN := by
        apply BitVec.eq_of_toNat_eq
        have hle : BitVec.ofNat 64 body.length ≤ 32#64 := by
          rw [BitVec.le_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)]
          change body.length ≤ 32; omega
        rw [BitVec.toNat_sub_of_le hle, show (32#64 : BitVec 64).toNat = 32 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padN < 2 ^ 64)]
      have hRegSplit : region outPtr 32 =
          (region outPtr padN ⋆ region (outPtr + BitVec.ofNat 64 padN) body.length) := by
        have h := region_split (a := outPtr) (n1 := padN) (n2 := body.length) (by omega)
        rwa [show padN + body.length = 32 by omega] at h
      have hPadToNat : (BitVec.ofNat 64 padN).toNat = padN := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padN < 2 ^ 64)]
      have hBodyToNat : (BitVec.ofNat 64 body.length).toNat = body.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)]
      refine wpRoInd_sub64 ?_
      dsimp only [Arg.val]
      rw [show (32 : BitVec 64) = 32#64 from rfl, hPadEq]
      refine wpRoInd_join_group
        (P := fun () m1 =>
          (Eq (cbs.At inPtr) ⋆ Eq ((List.replicate padN (0 : UInt8)).At outPtr) ⋆
            region (outPtr + BitVec.ofNat 64 padN) body.length ⋆ R) m1 ∧
          WebPkiFrameBytesReadable ro m1 R cbs.data bs)
        ?_ ?_
      · rintro _ ⟨⟩ m1 ⟨hm1, hfb1⟩
        have hLdData1 : loadVal (roLoadMem ro.mem m1) i64 inPtr = some cbs.data :=
          load_cbs_data_ro (by fperm hm1)
        refine ⟨cbs.data, hLdData1, ?_⟩
        dsimp only
        have hfbBody : WebPkiFrameBytesReadable ro m1 R
            (cbs.data + BitVec.ofNat 64 offN) body := by
          have hs := frameBytesReadable_slice hfb1 (off := offN) (len := body.length)
            (by omega) (by omega)
          have heq : (bs.drop offN).take body.length = body :=
            List.take_of_length_le (by simp [body])
          exact heq ▸ hs
        have hfbBodyR : WebPkiFrameBytesReadable ro m1
            (Eq (cbs.At inPtr) ⋆ Eq ((List.replicate padN (0 : UInt8)).At outPtr) ⋆ R)
            (cbs.data + BitVec.ofNat 64 offN) body :=
          frameBytesReadable_weaken_R hfbBody fun mr hmr =>
            ⟨Eq (cbs.At inPtr) ⋆ Eq ((List.replicate padN (0 : UInt8)).At outPtr), by fperm hmr⟩
        have hm1Cpy : (region (outPtr + BitVec.ofNat 64 padN) (BitVec.ofNat 64 body.length).toNat ⋆
            (Eq (cbs.At inPtr) ⋆ Eq ((List.replicate padN (0 : UInt8)).At outPtr) ⋆ R)) m1 := by
          rw [hBodyToNat]; fperm hm1
        refine wpRoInd_call_memcpy_var hCpy hBodyToNat.symm hm1Cpy hfbBodyR fun m2 hm2 => ?_
        let s32 : List UInt8 := List.replicate padN 0 ++ body
        have hs32Len : s32.length = 32 := by simp [s32, padN]; omega
        have hm2S32 : (Eq (cbs.At inPtr) ⋆ Eq (s32.At outPtr) ⋆ R) m2 := by
          have hApp := Mem.At_append_sep (List.replicate padN (0 : UInt8)) body outPtr
            (by simp [padN]; omega)
          rw [List.length_replicate] at hApp
          have h1 : ((Eq ((List.replicate padN (0 : UInt8)).At outPtr) ⋆
              Eq (body.At (outPtr + BitVec.ofNat 64 padN))) ⋆ (Eq (cbs.At inPtr) ⋆ R)) m2 := by
            fperm hm2
          rw [← hApp] at h1; fperm h1
        refine wpRoInd_sa_z1 32 3 hm2S32 fun pLe m3 hm3 dLe hdLe => ?_
        have hAdd0 : ∀ x : BitVec 64, x + BitVec.signExtend 64 (0 : BitVec 32) = x := fun x => by
          rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
        obtain ⟨oldLe, holdLe, hm3Le⟩ :
            ∃ oldLe : List UInt8, oldLe.length = 32 ∧
              (Eq (oldLe.At pLe) ⋆ (Eq (cbs.At inPtr) ⋆ Eq (s32.At outPtr) ⋆ R)) m3 := by
          obtain ⟨oldLe, h1⟩ := sep_ex_l.mp hm3
          obtain ⟨hl, h2⟩ := sep_pure_l.mp h1
          exact ⟨oldLe, hl, sep_mono (fun _ h => h.symm) h2⟩
        change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "p256_be32_swap"
          (Arg.var (pLe + BitVec.signExtend 64 (0 : BitVec 32)), Arg.var outPtr, ()) _) m3
        rw [hAdd0]
        refine wpRoInd_call_has hSwap
          (fun () m' => (Eq (s32.reverse.At pLe) ⋆ Eq (s32.At outPtr) ⋆
            Eq (cbs.At inPtr) ⋆ R) m')
          (Or.inl ⟨oldLe, s32, Eq (cbs.At inPtr) ⋆ R, holdLe, hs32Len, by fperm hm3Le,
            fun _ h => by dsimp only [Arg.val] at h ⊢; fperm h⟩)
          fun () m4 hm4 => ?_
        change wpRoInd ro Γ Ψ _ _ (.call (as := [i64]) (bs := [i64]) "p256_scalar_valid"
          (Arg.var (pLe + BitVec.signExtend 64 (0 : BitVec 32)), ()) _) m4
        rw [hAdd0]
        have hs32RevLen : s32.reverse.length = 32 := by simp [hs32Len]
        have hAtArr := eq_At_to_array64_n (p := pLe) 4 (by decide) hs32RevLen
        have hm4Arr : (array64 pLe (decodeLimbs64 4 s32.reverse) ⋆
            (Eq (s32.At outPtr) ⋆ Eq (cbs.At inPtr) ⋆ R)) m4 := by
          rw [← hAtArr]; fperm hm4
        let v := fromBytesBE body
        have hvLimbs : limbsVal (decodeLimbs64 4 s32.reverse) = v := by
          rw [limbsVal_decodeLimbs64_32 hs32RevLen, ← fromBytesBE_eq_littleEndian_reverse]
          exact fromBytesBE_zeros_append padN body
        refine wpRoInd_call_has hValid
          (fun r m' => r.1 = (if p256ScalarValid v then 1#64 else 0#64) ∧ m' = m4)
          ⟨decodeLimbs64 4 s32.reverse, Eq (s32.At outPtr) ⋆ Eq (cbs.At inPtr) ⋆ R,
            decodeLimbs64_length 4 _, hm4Arr, by rw [hvLimbs]; exact ⟨rfl, rfl⟩⟩ ?_
        rintro ⟨validBv, ⟨⟩⟩ m' ⟨hvalidEq, hm'Eq⟩; subst hvalidEq; subst m'
        change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
          (Arg.var (pLe + BitVec.signExtend 64 (0 : BitVec 32)), Arg.imm 32#64, ()) _) m4
        rw [hAdd0]
        have hm4Reg : (region pLe (32#64 : BitVec 64).toNat ⋆
            (Eq (s32.At outPtr) ⋆ Eq (cbs.At inPtr) ⋆ R)) m4 :=
          bytes_to_region_sep hs32RevLen (by fperm hm4)
        refine wpRoInd_call_memzero hZero hm4Reg fun m5 hm5 _ => ?_
        have hm5Reg : ((Eq (cbs.At inPtr) ⋆ Eq (s32.At outPtr) ⋆ R) ⋆ region pLe 32) m5 := by
          have h1 := bytes_to_region_sep List.length_replicate hm5; fperm h1
        have hParseEq : parseDerP256Scalar32 bs =
            if p256ScalarValid v then some s32 else none := by
          unfold parseDerP256Scalar32 p256ScalarValid
          rw [hVal]; dsimp only; rw [hbodyEq]
          have hneE : (bs.drop offN).isEmpty = false := by
            cases h : bs.drop offN with
            | nil => exact absurd (by simp [body, h]) hMag0
            | cons _ _ => rfl
          have hle32 : decide ((bs.drop offN).length > 32) = false := by
            rw [decide_eq_false_iff_not]; exact hGt32
          simp only [hneE, hle32, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          change (if (decide (1 ≤ v) && decide (v < p256Order)) = true then some s32 else none) =
            (if decide (1 ≤ v ∧ v < n256) = true then some s32 else none)
          have hOrd : p256Order = n256 := rfl
          rw [hOrd]; by_cases h1 : 1 ≤ v <;> by_cases h2 : v < n256 <;> simp [h1, h2]
        rw [hParseEq] at hMatch
        refine wpRoInd_join_group
          (P := fun r m_out => r.1 = (if p256ScalarValid v then 1#32 else 0#32) ∧ m_out = m5)
          (fun _ ⟨rc, ⟨⟩⟩ m_out ⟨hrc, hmo⟩ => by
            subst hrc; subst hmo
            refine hdLe _ _ (Eq (cbs.At inPtr) ⋆ Eq (s32.At outPtr) ⋆ R) hm5Reg fun m' hm' => ?_
            cases hsv : p256ScalarValid v with
            | true =>
              simp only [hsv, ↓reduceIte] at hMatch ⊢
              exact hMatch m' hm'
            | false =>
              simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hMatch ⊢
              have hm'R := bytes_to_region_sep hs32Len (by fperm hm' :
                (Eq (s32.At outPtr) ⋆ (Eq (cbs.At inPtr) ⋆ R)) m')
              exact hMatch m' (by fperm hm'R))
          fun J hJ => ?_
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i64]
        cases hsv : p256ScalarValid v with
        | true =>
          simp only [↓reduceIte]
          exact ⟨fun _ => hJ (1#32, ()) m5 ⟨by simp [hsv], rfl⟩,
            fun hf => absurd hf (by decide)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun ht => absurd ht (by decide),
            fun _ => hJ (0#32, ()) m5 ⟨by simp [hsv], rfl⟩⟩
      · intro J hJ
        by_cases hPad0 : padN = 0
        · have hUgt : (0#64 : BitVec 64).ult (BitVec.ofNat 64 padN) = false := by
            rw [hPad0]; decide
          refine ⟨fun ht => absurd (hUgt.symm.trans ht) (by decide), fun _ => ?_⟩
          have hm1 : (Eq (cbs.At inPtr) ⋆ Eq ((List.replicate padN (0 : UInt8)).At outPtr) ⋆
              region (outPtr + BitVec.ofNat 64 padN) body.length ⋆ R) m := by
            rw [hRegSplit] at hm
            rw [hPad0] at hm ⊢
            have h0 : region outPtr 0 = Eq (([] : List UInt8).At outPtr) := by
              funext ma; simp [region, eq_comm]
            rw [h0] at hm
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm ⊢
            fperm hm
          exact hJ () m ⟨hm1, hfb⟩
        · have hUgt : (0#64 : BitVec 64).ult (BitVec.ofNat 64 padN) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : padN < 2 ^ 64),
              show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]; omega
          refine ⟨fun _ => ?_, fun hf => absurd (hUgt.symm.trans hf) (by decide)⟩
          have hmZ : (region outPtr (BitVec.ofNat 64 padN).toNat ⋆
              (Eq (cbs.At inPtr) ⋆ region (outPtr + BitVec.ofNat 64 padN) body.length ⋆ R)) m := by
            rw [hPadToNat]; rw [hRegSplit] at hm; fperm hm
          refine wpRoInd_call_memzero hZero hmZ fun m1 hm1 hdom1 => ?_
          dsimp only [Arg.val] at hm1
          rw [hPadToNat] at hm1
          exact hJ () m1 ⟨by fperm hm1,
            frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom1)⟩
    · intro J hJ
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      refine ⟨cbs.len, hLdLen, ?_⟩
      by_cases hGt1 : bs.length > 1
      · have hUgt1 : (1#64 : BitVec 64).ult cbs.len = true := by
          simp only [BitVec.ult, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_true_eq]
          omega
        refine ⟨fun _ => ?_, fun hf => absurd (hUgt1.symm.trans hf) (by decide)⟩
        refine ⟨cbs.data, hLdData, ?_⟩
        have hb0 := load_byte_of_bytesReadable hbsBr hPos hbsFit
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb0
        refine ⟨(bs[0]'hPos).toBitVec, by
          rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
          exact hb0, ?_⟩
        have hGet0 : bs.getD 0 0 = bs[0]'hPos := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPos]
        by_cases hz0 : bs[0]'hPos = 0x00
        · have hEq0 : (BitVec.setWidth 32 (bs[0]'hPos).toBitVec == 0#32) = true := by
            rw [hz0]; rfl
          exact ⟨fun _ => hJ (1#64, ()) m
              ⟨rfl, by dsimp only [offN]; rw [hGet0, hz0]; simp [hGt1]⟩,
            fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
        · have hNe0 : (BitVec.setWidth 32 (bs[0]'hPos).toBitVec == 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            exact hz0 ((bv8_zext32_eq_iff (bs[0]'hPos) 0x00).mp heq)
          exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
            fun _ => hJ (0#64, ()) m ⟨rfl, by dsimp only [offN]; rw [hGet0]; simp [hGt1, hz0]⟩⟩
      · have hUgt1 : (1#64 : BitVec 64).ult cbs.len = false := by
          simp only [BitVec.ult, show (1#64 : BitVec 64).toNat = 1 from rfl,
            decide_eq_false_iff_not]; omega
        exact ⟨fun ht => absurd (hUgt1.symm.trans ht) (by decide),
          fun _ => hJ (0#64, ()) m ⟨rfl, by simp [offN, hGt1]⟩⟩

#assert_std3 asym_der_p256_scalar_to_be32_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
