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
# FrameCalc V2.9 WP Proof for `asym_check_p256_sec1_point`

Proves `asym_check_p256_sec1_point_wp` against `asymCheckP256Sec1PointSpec ro`
(`isValidP256Sec1Point`, SEC1 uncompressed NIST P-256 curve membership validation).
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
    (hk : ∀ m', (region p n ⋆ R) m' → (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (Arg.imm 0#64) (Arg.var p) k) m := by
  have hst := store_region_u64_off (off := 0) (by omega) hn 0#64 hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst
  exact ⟨hst.1, hk _ hst.2 fun hd => storeMem_inter_eq_empty_of_disjoint hd hst.1⟩

private theorem wpRoInd_zero_u64_off {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {off : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p n ⋆ R) m) (hfit : off.toNat + 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p, Arg.imm off, ()) } fun q =>
                        .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) k) m := by
  have hst := store_region_u64_off (off := off.toNat) hfit hn 0#64 hm
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at hst
  exact ⟨hst.1, hk _ hst.2 fun hd => storeMem_inter_eq_empty_of_disjoint hd hst.1⟩

private theorem wpRoInd_zeroU64From {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {sz : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} :
    ∀ {off cnt : Nat} {m : Mem 64}, (region p sz ⋆ R) m → off + 8 * cnt ≤ sz → sz ≤ 2 ^ 64 →
      (∀ m', (region p sz ⋆ R) m' → (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
        wpRoInd ro Γ Ψ Q X k m') →
      wpRoInd ro Γ Ψ Q X (zeroU64From p off cnt k) m
  | _, 0, _, hm, _, _, hk => hk _ hm id
  | off, cnt + 1, _, hm, hfit, hsz, hk =>
    wpRoInd_zero_u64_off hm (by simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]; omega) hsz
      fun _ h1 hd1 => wpRoInd_zeroU64From h1 (by omega) hsz fun _ h2 hd2 =>
        hk _ h2 fun hd => hd2 (hd1 hd)

private theorem wpRoInd_sa_z1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    (sz cnt : Nat) {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      ∀ d : Cont ts,
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → d res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wpRoInd ro Γ Ψ Q X (.stackalloc sz 1 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroU64From p 8 cnt (b p d))) k) m :=
  wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, hsz⟩ fun p _ h0 hd0 _ _ _ d hd =>
    wpRoInd_zero_u64_0 h0 (by omega) (by omega) fun _ h1 hd1 =>
      wpRoInd_zeroU64From h1 (by omega) (by omega) fun _ h2 hd2 =>
        hb p _ h2 (fun h => hd2 (hd1 (hd0 h))) d hd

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

private theorem p256OnCurveB_eq_sec1 (rest : List UInt8) (hlen : rest.length = 64) :
    p256OnCurveB (fromBytesBE (rest.take 32)) (fromBytesBE (rest.drop 32)) =
      isValidP256Sec1Point (0x04 :: rest) := by
  let x := fromBytesBE (rest.take 32)
  let y := fromBytesBE (rest.drop 32)
  have hMod :
      fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 =
        ((((x * x) % p256Prime) * x) % p256Prime + ((p256Prime - 3) * x) % p256Prime + p256B) %
          p256Prime := by
    unfold fpAdd fpMul fpSqr a256 b256 p256Prime p256B p256
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  unfold isValidP256Sec1Point p256OnCurveB
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  change decide (x < p256 ∧ y < p256 ∧
      fpSqr y = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256) =
    (decide (x < p256Prime) && decide (y < p256Prime) &&
      decide ((y * y) % p256Prime =
        ((((x * x) % p256Prime) * x) % p256Prime + ((p256Prime - 3) * x) % p256Prime + p256B) %
          p256Prime))
  rw [hMod]
  have hp : p256 = p256Prime := rfl
  have hsq : fpSqr y = (y * y) % p256Prime := rfl
  rw [hp, hsq]
  by_cases hx : x < p256Prime <;> by_cases hy : y < p256Prime <;> simp [hx, hy]

private theorem fbr_of_br_sep {ro : RoState} {m mCur : Mem 64} {A : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hbr : BytesReadable ro m p bs) (hDisj : mCur.inter ro.mem = ∅) :
    WebPkiFrameBytesReadable ro mCur (A ⋆ Eq m) p bs := by
  rcases hbr with ⟨R', hm'⟩ | ⟨_, R_ro, hro⟩
  · refine Or.inl fun mr hmr => ?_
    obtain ⟨ma, mm, hu, hd, _, rfl⟩ := sep_iff.mp hmr
    exact ⟨Eq ma ⋆ R', by
      have h1 : (Eq m ⋆ Eq ma) mr :=
        sep_iff.mpr ⟨m, ma, by rw [union_comm_of_disjoint _ _ (disjoint_symm hd), hu],
          disjoint_symm hd, rfl, rfl⟩
      have h2 := sep_subst_eq_l h1 hm'
      fperm h2⟩
  · exact Or.inr ⟨hDisj, R_ro, hro⟩

private theorem wpRoInd_call_be32_swap {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {dst src : BitVec 64} {srcBs : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hSwap : Γ.Has "p256_be32_swap" (p256Be32SwapRoSpec ro))
    (hlen : srcBs.length = 32) (hm : (region dst 32 ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R src srcBs)
    (hk : ∀ m', (Eq (srcBs.reverse.At dst) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := []) "p256_be32_swap"
      (Arg.var dst, Arg.var src, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm : (R ⋆ region dst 32) m)
  have hmEq : (region dst 32 ⋆ Eq mR) m := by fperm hmSplit
  have hfbEq : WebPkiFrameBytesReadable ro m (Eq mR) src srcBs := by
    rcases hfb with hram | hro
    · exact Or.inl fun mr hmr => hmr ▸ hram mR hR
    · exact Or.inr hro
  refine wpRoInd_call_has hSwap (fun () m' => (Eq (srcBs.reverse.At dst) ⋆ Eq mR) m')
    ⟨srcBs, Eq mR, hlen, hmEq, hfbEq, fun _ h => h⟩ fun () m' hm'Eq => ?_
  have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
    sep_eq_same_dom (fun _ _ => bytes_region_same_dom (by simp [hlen])) hmEq hm'Eq
  exact hk m' (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom

private theorem eq_At_32_to_feMem {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hlen : bs.length = 32) (hlt : littleEndian bs < p256) (hm : Eq (bs.At p) m) :
    feMem p (littleEndian bs) m := by
  rw [eq_At_to_array64_n 4 (by decide) hlen] at hm
  exact ⟨decodeLimbs64 4 bs, decodeLimbs64_length 4 bs, limbsVal_decodeLimbs64_32 hlen, hlt, hm⟩

private theorem region_192_to_wsMem6 {p : BitVec 64} {m : Mem 64} (hm : region p 192 m) :
    wsMem 6 p m := by
  obtain ⟨bs, hlen, hEq⟩ := hm
  exact eq_At_to_wsMem 6 p bs (by omega) (by decide) hEq.symm

private theorem wsMem6_to_region_192 {p : BitVec 64} {m : Mem 64} (hm : wsMem 6 p m) :
    region p 192 m := by
  obtain ⟨bs, hlen, hEq⟩ := wsMem_to_eq_At 6 p (by decide) hm
  exact ⟨bs, hlen, hEq.symm⟩

private theorem affMem_to_region_64 {p : BitVec 64} {x y : Nat} {m : Mem 64}
    (hm : affMem p x y m) : region p 64 m :=
  ⟨decodeBytesAux x 32 ++ decodeBytesAux y 32,
    by simp [decodeBytesAux_length], (affMem_to_eq_At hm).symm⟩

/-- Canonical FrameCalc V2.9 WP proof for `asym_check_p256_sec1_point`. -/
public theorem asym_check_p256_sec1_point_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : WebPkiRo ro)
    (hLt : Γ.Has "asym_be32_lt" (asymBe32LtSpec ro))
    (hSwap : Γ.Has "p256_be32_swap" (p256Be32SwapRoSpec ro))
    (hCurve : Γ.Has "p256_point_on_curve" p256PointOnCurveSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, asymCheckP256Sec1PointSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_check_p256_sec1_point_body a m Q X := by
  rintro ⟨ptPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_check_p256_sec1_point_body
  dsimp only [asymCheckP256Sec1PointSpec] at hspec
  by_cases hp0 : ptPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  rw [ite_eq_right hp0] at hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  obtain ⟨_, hDisj, bs, hbsLen, hbsBr, hQ⟩ := hspec
  have hAdd0 : ∀ x : BitVec 64, x + BitVec.signExtend 64 (0 : BitVec 32) = x := fun x => by
    rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
  have hAdd1 : ∀ x : BitVec 64, x + BitVec.signExtend 64 (1 : BitVec 32) = x + 1#64 := fun x => by
    rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
  have hAdd32 : ∀ x : BitVec 64, x + BitVec.signExtend 64 (32 : BitVec 32) = x + 32#64 := fun x =>
    by rw [show BitVec.signExtend 64 (32 : BitVec 32) = 32#64 by decide]
  have hAdd33 : ∀ x : BitVec 64, x + BitVec.signExtend 64 (33 : BitVec 32) = x + 33#64 := fun x =>
    by rw [show BitVec.signExtend 64 (33 : BitVec 32) = 33#64 by decide]
  rcases bs with _ | ⟨b0, rest⟩
  · simp at hbsLen
  have hRestLen : rest.length = 64 := by simp at hbsLen; omega
  have hLd0 : loadVal (roLoadMem ro.mem m) i8 (ptPtr + BitVec.signExtend 64 (0 : BitVec 32)) =
      some b0.toBitVec := by
    rw [hAdd0]
    have h := load_byte_of_bytesReadable hbsBr (i := 0) (by simp) (by omega)
    simpa [show BitVec.ofNat 64 0 = 0#64 from rfl] using h
  refine ⟨b0.toBitVec, hLd0, ?_⟩
  by_cases hb0 : b0 ≠ 0x04
  · have hNe4 : (BitVec.setWidth 32 b0.toBitVec != 4#32) = true := by
      rw [bne_iff_ne]; intro heq; exact hb0 ((bv8_zext32_eq_iff b0 0x04).mp heq)
    have hF : isValidP256Sec1Point (b0 :: rest) = false := by
      unfold isValidP256Sec1Point; split
      · simp_all
      · rfl
    rw [hF] at hQ
    exact ⟨fun _ => hQ, fun hf => absurd (hNe4.symm.trans hf) (by decide)⟩
  have hb0Eq : b0 = 0x04 := Classical.not_not.mp hb0; subst hb0Eq
  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
  let xBs := rest.take 32
  let yBs := rest.drop 32
  have hxLen : xBs.length = 32 := by simp [xBs, hRestLen]
  have hyLen : yBs.length = 32 := by simp [yBs, hRestLen]
  have hxBr : BytesReadable ro m (ptPtr + 1#64) xBs := by
    have hs := bytesReadable_slice hbsBr (off := 1) (len := 32) (by omega) (by omega)
    simpa [xBs] using hs
  have hyBr : BytesReadable ro m (ptPtr + 33#64) yBs := by
    have hs := bytesReadable_slice hbsBr (off := 33) (len := 32) (by omega) (by omega)
    have hyEq : (((0x04 :: rest).drop 33).take 32) = yBs := by
      simp [yBs, List.take_of_length_le (show (rest.drop 32).length ≤ 32 by simp [hRestLen])]
    rw [hyEq] at hs; exact hs
  obtain ⟨pPrime, hPrimeAddr, _, hPrimeBr⟩ := webPkiRoHasBytes_readable hRo.p256_prime_be hDisj
  refine ⟨pPrime, hPrimeAddr, ?_⟩
  change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_be32_lt"
    (Arg.var (ptPtr + BitVec.signExtend 64 (1 : BitVec 32)),
      Arg.var (pPrime + BitVec.signExtend 64 (0 : BitVec 32)), ()) _) m
  rw [hAdd1, hAdd0]
  refine wpRoInd_call_has hLt
    (fun r m' => r.1 = (if fromBytesBE xBs < p256Prime then 1#32 else 0#32) ∧ m' = m)
    ⟨xBs, kP256PrimeBe, hxLen, rfl, hxBr, hPrimeBr,
      by rw [fromBytesBE_kP256PrimeBe]; exact ⟨rfl, rfl⟩⟩
    ?_
  rintro ⟨rc1, ⟨⟩⟩ m' ⟨hr1, hm'⟩; subst hr1; subst m'
  by_cases hxLt : fromBytesBE xBs < p256Prime
  · rw [ite_eq_left hxLt]; refine wpRoInd_jnz_ne0_1 ?_
    refine ⟨pPrime, hPrimeAddr, ?_⟩
    change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_be32_lt"
      (Arg.var (ptPtr + BitVec.signExtend 64 (33 : BitVec 32)),
        Arg.var (pPrime + BitVec.signExtend 64 (0 : BitVec 32)), ()) _) m
    rw [hAdd33, hAdd0]
    refine wpRoInd_call_has hLt
      (fun r m' => r.1 = (if fromBytesBE yBs < p256Prime then 1#32 else 0#32) ∧ m' = m)
      ⟨yBs, kP256PrimeBe, hyLen, rfl, hyBr, hPrimeBr,
        by rw [fromBytesBE_kP256PrimeBe]; exact ⟨rfl, rfl⟩⟩
      ?_
    rintro ⟨rc2, ⟨⟩⟩ m' ⟨hr2, hm'⟩; subst hr2; subst m'
    by_cases hyLt : fromBytesBE yBs < p256Prime
    · rw [ite_eq_left hyLt]; refine wpRoInd_jnz_ne0_1 ?_
      refine wpRoInd_sa_z1 64 7 (H := Eq m) rfl fun pPt m1 hm1 hDisj1 dPt hdPt => ?_
      refine wpRoInd_sa_z1 192 23 hm1 fun pWs m2 hm2 hDisj2 dWs hdWs => ?_
      have hDisj2' : m2.inter ro.mem = ∅ := hDisj2 (hDisj1 hDisj)
      have hm2S : (region pPt 32 ⋆ (region (pPt + 32#64) 32 ⋆ region pWs 192 ⋆ Eq m)) m2 := by
        have hSp : region pPt 64 = (region pPt 32 ⋆ region (pPt + 32#64) 32) :=
          region_split (a := pPt) (n1 := 32) (n2 := 32) (by decide)
        rw [hSp] at hm2; fperm hm2
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "p256_be32_swap"
        (Arg.var (pPt + BitVec.signExtend 64 (0 : BitVec 32)),
          Arg.var (ptPtr + BitVec.signExtend 64 (1 : BitVec 32)), ()) _) m2
      rw [hAdd0, hAdd1]
      have hfbX : WebPkiFrameBytesReadable ro m2
          (region (pPt + 32#64) 32 ⋆ region pWs 192 ⋆ Eq m) (ptPtr + 1#64) xBs :=
        fbr_of_br_sep (A := region (pPt + 32#64) 32 ⋆ region pWs 192) hxBr hDisj2'
      refine wpRoInd_call_be32_swap hSwap hxLen hm2S hfbX fun m3 hm3 hdom3 => ?_
      have hDisj3 : m3.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom3 hDisj2'
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "p256_be32_swap"
        (Arg.var (pPt + BitVec.signExtend 64 (32 : BitVec 32)),
          Arg.var (ptPtr + BitVec.signExtend 64 (33 : BitVec 32)), ()) _) m3
      rw [hAdd32, hAdd33]
      have hfbY : WebPkiFrameBytesReadable ro m3
          ((Eq (xBs.reverse.At pPt) ⋆ region pWs 192) ⋆ Eq m) (ptPtr + 33#64) yBs :=
        fbr_of_br_sep hyBr hDisj3
      refine wpRoInd_call_be32_swap hSwap hyLen (by fperm hm3) hfbY fun m4 hm4 _ => ?_
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := [i64]) "p256_point_on_curve"
        (Arg.var (pPt + BitVec.signExtend 64 (0 : BitVec 32)),
          Arg.var (pWs + BitVec.signExtend 64 (0 : BitVec 32)), ()) _) m4
      rw [hAdd0, hAdd0]
      let x := fromBytesBE xBs
      let y := fromBytesBE yBs
      have hxEq : littleEndian xBs.reverse = x := (fromBytesBE_eq_littleEndian_reverse xBs).symm
      have hyEq : littleEndian yBs.reverse = y := (fromBytesBE_eq_littleEndian_reverse yBs).symm
      have hm4Aff : (affMem pPt x y ⋆ wsMem 6 pWs ⋆ Eq m) m4 := by
        have hX : (feMem pPt x ⋆ (Eq (yBs.reverse.At (pPt + 32#64)) ⋆
            region pWs 192 ⋆ Eq m)) m4 :=
          sep_mono (fun _ h => hxEq ▸ eq_At_32_to_feMem (by simp [hxLen]) (hxEq.symm ▸ hxLt) h)
            (by fperm hm4)
        have hY : (feMem (pPt + 32#64) y ⋆ (feMem pPt x ⋆ region pWs 192 ⋆ Eq m)) m4 :=
          sep_mono (fun _ h => hyEq ▸ eq_At_32_to_feMem (by simp [hyLen]) (hyEq.symm ▸ hyLt) h)
            (by fperm hX)
        have hW : (wsMem 6 pWs ⋆ (feMem pPt x ⋆ feMem (pPt + 32#64) y ⋆ Eq m)) m4 :=
          sep_mono (fun _ => region_192_to_wsMem6) (by fperm hY)
        rw [affMem_eq]; fperm hW
      refine wpRoInd_call_has hCurve
        (fun r m' => r.1 = (if p256OnCurveB x y then 1#64 else 0#64) ∧
          (affMem pPt x y ⋆ wsMem 6 pWs ⋆ Eq m) m')
        ⟨x, y, Eq m, hm4Aff, fun m' hm' => ⟨rfl, hm'⟩⟩ ?_
      rintro ⟨ok, ⟨⟩⟩ m5 ⟨hok, hm5⟩; subst hok
      have hm5Reg : (region pPt 64 ⋆ (region pWs 192 ⋆ Eq m)) m5 := by
        have h1 := sep_mono (fun _ => affMem_to_region_64)
          (by fperm hm5 : (affMem pPt x y ⋆ (wsMem 6 pWs ⋆ Eq m)) m5)
        have h2 := sep_mono (fun _ => wsMem6_to_region_192)
          (by fperm h1 : (wsMem 6 pWs ⋆ (region pPt 64 ⋆ Eq m)) m5)
        fperm h2
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
        (Arg.var (pPt + BitVec.signExtend 64 (0 : BitVec 32)), Arg.imm 64#64, ()) _) m5
      rw [hAdd0]
      refine wpRoInd_call_memzero hZero hm5Reg fun m6 hm6 _ => ?_
      have hm6Reg : (region pWs 192 ⋆ (region pPt 64 ⋆ Eq m)) m6 := by
        have h1 := bytes_to_region_sep (List.length_replicate) hm6; fperm h1
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
        (Arg.var (pWs + BitVec.signExtend 64 (0 : BitVec 32)), Arg.imm 192#64, ()) _) m6
      rw [hAdd0]
      refine wpRoInd_call_memzero hZero hm6Reg fun m7 hm7 _ => ?_
      have hm7Reg : (region pWs 192 ⋆ region pPt 64 ⋆ Eq m) m7 := by
        have h := bytes_to_region_sep List.length_replicate hm7; fperm h
      have hResEq : isValidP256Sec1Point (0x04 :: rest) = p256OnCurveB x y :=
        (p256OnCurveB_eq_sec1 rest hRestLen).symm
      rw [hResEq] at hQ
      refine wpRoInd_join_group
        (P := fun r m_out => r.1 = (if p256OnCurveB x y then 1#32 else 0#32) ∧ m_out = m7)
        (fun _ ⟨rc, ⟨⟩⟩ m_out ⟨hrc, hmo⟩ => by
          subst hrc; subst hmo
          exact hdWs _ _ (Eq m ⋆ region pPt 64) (by fperm hm7Reg) fun _ h1 =>
            hdPt _ _ (Eq m) h1 fun _ heq => heq ▸ hQ)
        fun J hJ => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      cases hc : p256OnCurveB x y with
      | true =>
        simp only [↓reduceIte]
        exact ⟨fun _ => hJ (1#32, ()) m7 ⟨by simp [hc], rfl⟩,
          fun hf => absurd hf (by decide)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun ht => absurd ht (by decide),
          fun _ => hJ (0#32, ()) m7 ⟨by simp [hc], rfl⟩⟩
    · rw [ite_eq_right hyLt]; refine wpRoInd_jnz_ne0_0 ?_
      have hF : isValidP256Sec1Point (0x04 :: rest) = false := by
        rw [← p256OnCurveB_eq_sec1 rest hRestLen]
        unfold p256OnCurveB; rw [decide_eq_false_iff_not]; intro ⟨_, h, _⟩; exact hyLt h
      rw [hF] at hQ; exact hQ
  · rw [ite_eq_right hxLt]; refine wpRoInd_jnz_ne0_0 ?_
    have hF : isValidP256Sec1Point (0x04 :: rest) = false := by
      rw [← p256OnCurveB_eq_sec1 rest hRestLen]
      unfold p256OnCurveB; rw [decide_eq_false_iff_not]; intro ⟨h, _, _⟩; exact hxLt h
    rw [hF] at hQ; exact hQ

#assert_std3 asym_check_p256_sec1_point_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
