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
# FrameCalc WP Proof for `bssl_ecdsa_sign_p256_sha256`

Proves `bssl_ecdsa_sign_p256_sha256_wp` against `bsslEcdsaSignP256Sha256Spec ro`, refining
`Spec.ecdsaP256SignSha256` (RFC 6979 §3.2 deterministic + §3.6 optional 32-byte entropy hedged
ECDSA-P256 signing with 32-iteration retry loop and full 8-buffer stack wipe).
-/

set_option autoImplicit false
set_option maxRecDepth 4096
-- preflight: allow-maxhb: RFC 6979 HMAC-DRBG hedged nonce loop ECDSA signing WP proof
set_option maxHeartbeats 800000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem hmacSha256_length (k msg : List UInt8) :
    (HmacHkdf.hmacSha256 k msg).length = 32 := rfl

private theorem bytes64_rev_eq_natToBe32 {xs : List (BitVec 64)} (hL : xs.length = 4) :
    (bytes64 xs).reverse = ecdsaNatToBe32 (limbsVal xs) := by
  have hlen : (bytes64 xs).reverse.length = 32 := by simp [bytes64_length, hL]
  have hbe : ecdsaBeToNat (bytes64 xs).reverse = limbsVal xs := by
    rw [← ecdsa_littleEndian_reverse_eq_beToNat, List.reverse_reverse, ecdsa_littleEndian_bytes64]
  rw [← hbe, ecdsaNatToBe32_beToNat hlen]

private theorem der_encode_sig_len_le_72 {rs64 der : List UInt8}
    (h : ecdsaDerEncodeSig rs64 = some der) : der.length ≤ 72 := by
  have hdec := ecdsaDerDecodeSig_encode h
  unfold ecdsaDerDecodeSig at hdec
  split at hdec
  · simp at hdec
  · rename_i hl
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hl
    unfold ecdsaP256MaxDerLen at hl; omega

private theorem sign_fixed_some_len64 {priv dig nonce rs64 : List UInt8}
    (h : ecdsaP256SignFixedWithNonce priv dig nonce = some rs64) : rs64.length = 64 := by
  unfold ecdsaP256SignFixedWithNonce at h
  split at h
  · simp at h
  · dsimp only at h; split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · injection h with h1; rw [← h1]
            simp [ecdsaNatToBe32_length]

private theorem sign_fixed_some_der_some {priv dig nonce rs64 : List UInt8}
    (h : ecdsaP256SignFixedWithNonce priv dig nonce = some rs64) :
    ∃ der, ecdsaDerEncodeSig rs64 = some der ∧ der.length ≤ 72 := by
  unfold ecdsaP256SignFixedWithNonce at h
  split at h
  · simp at h
  · dsimp only at h; split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i _ _ _ hrn hsn
            have hrOk : ordScalarValid ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                (ecdsaJacOfAff Gx Gy))).1 % n256) = true := by
              cases hc : ordScalarValid ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                (ecdsaJacOfAff Gx Gy))).1 % n256) <;> simp_all
            have hsOk : ordScalarValid (ordMul (ordInvChain (ecdsaBeToNat nonce))
                (ordAdd (digestToScalarP256 dig)
                  (ordMul (ecdsaBeToNat priv) ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                    (ecdsaJacOfAff Gx Gy))).1 % n256)))) = true := by
              cases hc : ordScalarValid (ordMul (ordInvChain (ecdsaBeToNat nonce))
                (ordAdd (digestToScalarP256 dig)
                  (ordMul (ecdsaBeToNat priv) ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                    (ecdsaJacOfAff Gx Gy))).1 % n256)))) <;> simp_all
            injection h with hrs; subst hrs
            have hrL := ecdsaNatToBe32_length ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
              (ecdsaJacOfAff Gx Gy))).1 % n256)
            have hsL := ecdsaNatToBe32_length (ordMul (ordInvChain (ecdsaBeToNat nonce))
              (ordAdd (digestToScalarP256 dig)
                (ordMul (ecdsaBeToNat priv) ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                  (ecdsaJacOfAff Gx Gy))).1 % n256))))
            have hrLt : (jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                (ecdsaJacOfAff Gx Gy))).1 % n256 < 2 ^ 256 :=
              Nat.lt_trans (Nat.mod_lt _ n256_pos) (by decide : n256 < 2 ^ 256)
            have hsLt : ordMul (ordInvChain (ecdsaBeToNat nonce))
                (ordAdd (digestToScalarP256 dig)
                  (ordMul (ecdsaBeToNat priv) ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                    (ecdsaJacOfAff Gx Gy))).1 % n256))) < 2 ^ 256 :=
              Nat.lt_trans (Nat.mod_lt _ n256_pos) (by decide : n256 < 2 ^ 256)
            let rB := ecdsaNatToBe32 ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
              (ecdsaJacOfAff Gx Gy))).1 % n256)
            let sB := ecdsaNatToBe32 (ordMul (ordInvChain (ecdsaBeToNat nonce))
              (ordAdd (digestToScalarP256 dig)
                (ordMul (ecdsaBeToNat priv) ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                  (ecdsaJacOfAff Gx Gy))).1 % n256))))
            have henc : ecdsaDerEncodeSig (rB ++ sB) =
                some (0x30 :: UInt8.ofNat (ecdsaDerEncodeInt32 rB ++
                  ecdsaDerEncodeInt32 sB).length ::
                  (ecdsaDerEncodeInt32 rB ++ ecdsaDerEncodeInt32 sB)) := by
              unfold ecdsaDerEncodeSig
              have hlen64 : ((rB ++ sB).length != 64) = false := by simp [rB, sB, hrL, hsL]
              have htk : (rB ++ sB).take 32 = rB := by
                rw [List.take_append_of_le_length (by rw [hrL]; exact Nat.le_refl 32),
                  List.take_of_length_le (by rw [hrL]; exact Nat.le_refl 32)]
              have hdr : (rB ++ sB).drop 32 = sB := by
                rw [List.drop_append_of_le_length (by rw [hrL]; exact Nat.le_refl 32),
                  List.drop_of_length_le (by rw [hrL]; exact Nat.le_refl 32),
                  List.nil_append]
              have hrBe : ecdsaBeToNat rB = (jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat nonce)
                  (ecdsaJacOfAff Gx Gy))).1 % n256 := by
                rw [ecdsaBeToNat_natToBe32, Nat.mod_eq_of_lt hrLt]
              have hsBe : ecdsaBeToNat sB = ordMul (ordInvChain (ecdsaBeToNat nonce))
                  (ordAdd (digestToScalarP256 dig)
                    (ordMul (ecdsaBeToNat priv) ((jacToAffPair (ecdsaJacScalarMul (ecdsaBeToNat
                      nonce)
                      (ecdsaJacOfAff Gx Gy))).1 % n256))) := by
                rw [ecdsaBeToNat_natToBe32, Nat.mod_eq_of_lt hsLt]
              simp only [hlen64, Bool.false_eq_true, ↓reduceIte, htk, hdr, hrBe, hsBe, hrOk, hsOk,
                Bool.not_true, Bool.or_self]
            exact ⟨_, henc, der_encode_sig_len_le_72 henc⟩

/-! ### Reusable Call & AST Stage Helpers -/

private abbrev ptrU8E (p : BitVec 64) (idx : BitVec 32)
    (k : Val i64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .let_ (op1 (.sext 32 64) (Arg.imm idx)) fun a =>
  .let_ (op2 (.add i64) (Arg.var p) (Arg.var a.1)) fun b => k b.1

private abbrev ptrU64E (p : BitVec 64) (idx : BitVec 32)
    (k : Val i64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .let_ (op1 (.sext 32 64) (Arg.imm idx)) fun a =>
  .let_ (op2 (.mul i64) (Arg.var a.1) (Arg.imm 8#64)) fun b =>
  .let_ (op2 (.add i64) (Arg.var p) (Arg.var b.1)) fun c => k c.1

private abbrev mzU8E (p : BitVec 64) (n : Nat)
    (k : Tup Val [] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  ptrU8E p 0#32 fun q =>
    .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
      (Arg.var q, Arg.imm (BitVec.ofNat 64 n), ()) k

private abbrev mzU64E (p : BitVec 64) (n : Nat)
    (k : Tup Val [] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  ptrU64E p 0#32 fun q =>
    .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
      (Arg.var q, Arg.imm (BitVec.ofNat 64 n), ()) k

private theorem sh_sext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {n w : Nat} {a : Arg Val (.bits n)}
    {k : Tup Val [.bits w] → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k (BitVec.signExtend w a.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op1 (.sext n w) a) k) m := hk

private theorem sh_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.add (.bits n)) a b) k) m := hk

private theorem sh_cmp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {op : CmpOp} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bool] → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k (CmpOp.evalBits op a.val b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.cmp op (.bits n)) a b) k) m := hk

private theorem sh_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {c : Arg Val .bool} {t f : Expr Val Cont [i32]}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X f m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t f) m := ⟨ht, hf⟩

private theorem sh_jump {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {ts : List Ty} {j : Cont ts} {args : Tup (Arg Val) ts}
    (h : j (vals args) m) : wpRoInd ro Γ Ψ Q X (.jump j args) m := h

private theorem sh_ret {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i32]}
    (h : Q (vals args) m) : wpRoInd ro Γ Ψ Q X (.ret args) m := h

private theorem sh_store {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {t : Ty} {v : Arg Val t} {a : Arg Val i64} {k : Expr Val Cont [i32]}
    (hs : storeOk m t a.val) (hk : wpRoInd ro Γ Ψ Q X k (storeMem m t a.val v.val)) :
    wpRoInd ro Γ Ψ Q X (.store (t := t) v a k) m := ⟨hs, hk⟩

private theorem sh_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {ts : List Ty}
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont [i32]}
    {entry : Tup Cont [ts] → Expr Val Cont [i32]}
    (h : ∀ K : Cont ts,
      (∀ xs ml, wpRoInd ro Γ Ψ Q X (body (K, ()) xs) ml → K xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (K, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun Ks =>
      Blocks.cons (body Ks) Blocks.nil) entry) m :=
  fun ⟨K, ⟨⟩⟩ hK => h K hK.1

private theorem sh_ptrU8_0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {k : Val i64 → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k p) m) :
    wpRoInd ro Γ Ψ Q X (ptrU8E p 0#32 k) m := by
  have h : p + BitVec.signExtend 64 0#32 = p := by
    rw [show BitVec.signExtend 64 0#32 = 0#64 by decide, BitVec.add_zero]
  change wpRoInd ro Γ Ψ Q X (k (p + BitVec.signExtend 64 0#32)) m
  rw [h]; exact hk

private theorem sh_ptrU64_0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {k : Val i64 → Expr Val Cont [i32]}
    (hk : wpRoInd ro Γ Ψ Q X (k p) m) :
    wpRoInd ro Γ Ψ Q X (ptrU64E p 0#32 k) m := by
  have h : p + BitVec.signExtend 64 0#32 * 8#64 = p := by
    rw [show BitVec.signExtend 64 0#32 * 8#64 = 0#64 by decide, BitVec.add_zero]
  change wpRoInd ro Γ Ψ Q X (k (p + BitVec.signExtend 64 0#32 * 8#64)) m
  rw [h]; exact hk

private theorem sh_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {m : Mem 64} {as bs : List Ty} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont [i32]} {P : Post bs} {E : XPost}
    (hc : Γ f as bs (vals args) m P E)
    (hp : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m')
    (he : ∀ g cs xs m', E g cs xs m' → X g cs xs m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m := ⟨P, E, hc, hp, he⟩

private theorem wr_mz_u8 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {mx : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]}
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (hn : n < 2 ^ 64)
    (hmx : (region p n ⋆ F) mx)
    (hk : ∀ mx', (region p n ⋆ F) mx' → wpRoInd ro Γ Ψ Q X (k ()) mx') :
    wpRoInd ro Γ Ψ Q X (mzU8E p n k) mx :=
  sh_ptrU8_0 (sh_call
    (P := fun _ mx' => (Eq ((List.replicate n 0).At p) ⋆ F) mx') (E := X)
    (hMz _ _ _ _ ⟨F, by dsimp only [vals, Arg.val]; rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn]; exact hmx,
      fun _ h => by dsimp only [vals, Arg.val] at h; rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn] at h; exact h⟩)
    (fun ⟨⟩ mx' hmx' => hk mx' (eq_At_to_region_sep (bs := List.replicate n 0) (n := n)
      (by rw [List.length_replicate]) hmx'))
    (fun _ _ _ _ hx => hx))

private theorem wr_mz_u64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {mx : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]}
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (hn : n < 2 ^ 64)
    (hmx : (region p n ⋆ F) mx)
    (hk : ∀ mx', (region p n ⋆ F) mx' → wpRoInd ro Γ Ψ Q X (k ()) mx') :
    wpRoInd ro Γ Ψ Q X (mzU64E p n k) mx :=
  sh_ptrU64_0 (sh_call
    (P := fun _ mx' => (Eq ((List.replicate n 0).At p) ⋆ F) mx') (E := X)
    (hMz _ _ _ _ ⟨F, by dsimp only [vals, Arg.val]; rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn]; exact hmx,
      fun _ h => by dsimp only [vals, Arg.val] at h; rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn] at h; exact h⟩)
    (fun ⟨⟩ mx' hmx' => hk mx' (eq_At_to_region_sep (bs := List.replicate n 0) (n := n)
      (by rw [List.length_replicate]) hmx'))
    (fun _ _ _ _ hx => hx))

private theorem sha256_hmac_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pDst pKey pMsg : BitVec 64} {kBs mBs : List UInt8} {n : Nat}
    {F : Mem 64 → Prop} {mx : Mem 64}
    (hHmac : Γ.Has "ecdsa_hmac_sha256_k32" ecdsaHmacSha256K32Spec)
    (hkL : kBs.length = 32) (hmL : mBs.length = n)
    (hmb : (64 + n) * 8 < 2 ^ 64) (hn : n < 2 ^ 64)
    (hmx : (region pDst 32 ⋆ F) mx) (hkr : EcdsaRamReadable mx pKey kBs)
    (hmr : n ≠ 0 → EcdsaRamReadable mx pMsg mBs) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "ecdsa_hmac_sha256_k32" [i64, i64, i64, i64] []
        (pDst, pKey, pMsg, BitVec.ofNat 64 n, ()) mx P E ∧
      (∀ r mx', P r mx' → (Eq ((HmacHkdf.hmacSha256 kBs mBs).At pDst) ⋆ F) mx' ∧
        mx'.inter ro.mem = ∅) ∧
      (∀ g cs ys mx', E g cs ys mx' → X' g cs ys mx') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : (F ⋆ region pDst 32) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pDst 32 ⋆ Eq mF) mx)
  refine ⟨fun _ mx' => (Eq ((HmacHkdf.hmacSha256 kBs mBs).At pDst) ⋆ F) mx' ∧
      mx'.inter ro.mem = ∅, X',
    hHmac _ _ _ _ ⟨kBs, mBs, Eq mF, hkL,
      by rw [hmL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn], by rw [hmL]; exact hmb,
      by fperm hmFEq, hkr, fun hne => hmr (fun hz => hne (by rw [hz])),
      fun mx' hmx' => by
        have hd' := sep_inter_empty_replace (by rw [hbs0L, hmacSha256_length]) hdmx hmxAt hmx'
        have hmx'' := sep_subst_eq_l (by fperm hmx' : (Eq mF ⋆ _) mx') hmFP
        exact ⟨by fperm hmx'', hd'⟩⟩,
    fun ⟨⟩ mx' h => h, fun _ _ _ _ hx => hx⟩

private theorem sha256_cpy_step {ro : RoState} {Γ : Env} {X' : XPost}
    {pDst pSrc : BitVec 64} {srcBs : List UInt8} {n : Nat}
    {F : Mem 64 → Prop} {mx : Mem 64}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hsL : srcBs.length = n) (hn : n < 2 ^ 64) (hmx : (region pDst n ⋆ F) mx)
    (hfr : ∀ mr, F mr → EcdsaRamReadable mr pSrc srcBs) (hdmx : mx.inter ro.mem = ∅) :
    ∃ P E, Γ "bssl_memcpy_u8" [i64, i64, i64] []
        (pDst, pSrc, BitVec.ofNat 64 n, ()) mx P E ∧
      (∀ r mx', P r mx' → (Eq (srcBs.At pDst) ⋆ F) mx' ∧ mx'.inter ro.mem = ∅) ∧
      (∀ g cs ys mx', E g cs ys mx' → X' g cs ys mx') := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hmx : (F ⋆ region pDst n) mx)
  obtain ⟨bs0, hbs0L, hmxAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region pDst n ⋆ Eq mF) mx)
  refine ⟨fun _ mx' => (Eq (srcBs.At pDst) ⋆ F) mx' ∧ mx'.inter ro.mem = ∅, X',
    hCpy _ _ _ _ (Or.inr (Or.inr ⟨srcBs, Eq mF,
      by rw [hsL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn],
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; fperm hmFEq,
      Or.inl fun mr hmr => by subst hmr; exact hfr mF hmFP, fun mx' hmx' => by
        have hd' := sep_inter_empty_replace (by omega) hdmx hmxAt hmx'
        have hmx'' := sep_subst_eq_l (by fperm hmx' : (Eq mF ⋆ _) mx') hmFP
        exact ⟨by fperm hmx'', hd'⟩⟩)),
    fun ⟨⟩ mx' h => h, fun _ _ _ _ hx => hx⟩

/-! ### Stage 1: Digest Computation & `h1 = bits2octets(H(m))` -/

private theorem sign_sha256_digest_h1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q5 : Post [i32]} {X5 : XPost}
    {msgPtr msgLen pDig pH1Le pH1Be pH1_4 pDle : BitVec 64}
    {msgBs : List UInt8} {m1 m8 : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]}
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hSha : Γ.Has "ecdsa_sha256_one_shot" ecdsaSha256OneShotSpec)
    (hToU64 : Γ.Has "ecdsa_u8_to_u64x4" (ecdsaU8ToU64x4Spec ro))
    (hRed : Γ.Has "ecdsa_ord_reduce_once" (ecdsaOrdReduceOnceSpec ro))
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro))
    (hRo : EcdsaRoOk ro) (hmsgL : msgBs.length = msgLen.toNat) (hbits : msgBs.length * 8 < 2 ^ 64)
    (hmsgR : msgLen ≠ 0#64 → EcdsaRamReadable m1 msgPtr msgBs)
    (hm8 : (region pH1_4 32 ⋆ region pH1Be 32 ⋆ region pH1Le 32 ⋆ region pDig 32 ⋆
      region pDle 32 ⋆ Eq m1) m8)
    (hd8 : m8.inter ro.mem = ∅)
    (hk : ∀ (h1Ls : List (BitVec 64)) (m14 : Mem 64),
      let digBs := Sha256.sha256Digest msgBs
      let h1Be := ecdsaNatToBe32 (digestToScalarP256 digBs)
      h1Ls.length = 4 → limbsVal h1Ls = digestToScalarP256 digBs →
      (Eq (h1Be.At pH1Be) ⋆ Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq (digBs.At pDig) ⋆
        array64 pH1_4 h1Ls ⋆ region pDle 32 ⋆ Eq m1) m14 →
      m14.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q5 X5 (k ()) m14) :
    wpRoInd ro Γ Ψ Q5 X5
      (ptrU8E pDig 0#32 fun a0 =>
       .call (as := [i64, i64, i64]) (bs := []) "ecdsa_sha256_one_shot"
         (Arg.var a0, Arg.var msgPtr, Arg.var msgLen, ()) fun _ =>
       ptrU8E pH1Le 0#32 fun a1 => ptrU8E pDig 0#32 fun a2 =>
       .call (as := [i64, i64]) (bs := []) "p256_be32_swap" (Arg.var a1, Arg.var a2, ()) fun _ =>
       ptrU64E pH1_4 0#32 fun a3 => ptrU8E pH1Le 0#32 fun a4 =>
       .call (as := [i64, i64]) (bs := []) "ecdsa_u8_to_u64x4" (Arg.var a3, Arg.var a4, ()) fun _ =>
       ptrU64E pH1_4 0#32 fun a5 => ptrU64E pH1_4 0#32 fun a6 =>
       .call (as := [i64, i64]) (bs := []) "ecdsa_ord_reduce_once" (Arg.var a5, Arg.var a6,
         ()) fun _ =>
       ptrU8E pH1Le 0#32 fun a7 => ptrU64E pH1_4 0#32 fun a8 =>
       .call (as := [i64, i64]) (bs := []) "ecdsa_u64x4_to_u8" (Arg.var a7, Arg.var a8, ()) fun _ =>
       ptrU8E pH1Be 0#32 fun a9 => ptrU8E pH1Le 0#32 fun a10 =>
       .call (as := [i64, i64]) (bs := []) "p256_be32_swap" (Arg.var a9, Arg.var a10, ()) k) m8 :=
         by
  let digBs := Sha256.sha256Digest msgBs
  have hdigBsL : digBs.length = 32 := rfl
  -- 1. `ecdsa_sha256_one_shot(pDig, msgPtr, msgLen)`
  obtain ⟨m8F, hm8FEq, hm8FP⟩ := sep_exists_split (by fperm hm8 : (_ ⋆ region pDig 32) m8)
  obtain ⟨bsD0, hbsD0L, hm8At⟩ := sep_region_to_bytes (by fperm hm8FEq : (region pDig 32 ⋆
    Eq m8F) m8)
  have hmsgR8 : msgLen ≠ 0#64 → EcdsaRamReadable m8 msgPtr msgBs := fun hne => by
    obtain ⟨Rm, hRm⟩ := hmsgR hne
    exact ⟨Rm ⋆ _, by have h := sep_subst_eq_l (by fperm hm8 : (Eq m1 ⋆ _) m8) hRm; fperm h⟩
  refine sh_ptrU8_0 (sh_call
    (P := fun _ m9 => (Eq (digBs.At pDig) ⋆ Eq m8F) m9 ∧ m9.inter ro.mem = ∅) (E := X5)
    (hSha _ _ _ _ ⟨msgBs, Eq m8F, hmsgL, hbits, by fperm hm8FEq, hmsgR8, fun m9 hm9 =>
      ⟨hm9, sep_inter_empty_replace (by rw [hbsD0L, hdigBsL]) hd8 hm8At hm9⟩⟩)
    (fun ⟨⟩ m9 ⟨hm9, hd9⟩ => ?_) (fun _ _ _ _ hx => hx))
  have hm9U := sep_subst_eq_l (by fperm hm9 : (Eq m8F ⋆ Eq (digBs.At pDig)) m9) hm8FP
  -- 2. `p256_be32_swap(pH1Le, pDig)`
  obtain ⟨m9F, hm9FEq, hm9FP⟩ := sep_exists_split (by fperm hm9U : (_ ⋆ region pH1Le 32) m9)
  obtain ⟨oldH1L, holdH1LL, hm9At⟩ := sep_region_to_bytes (by fperm hm9FEq : (region pH1Le 32 ⋆
    Eq m9F) m9)
  obtain ⟨m9NoD, hm9NDEq, _⟩ := sep_exists_split (by fperm hm9FP : (_ ⋆ Eq (digBs.At pDig)) m9F)
  have hm9Sw : (Eq (oldH1L.At pH1Le) ⋆ Eq (digBs.At pDig) ⋆ Eq m9NoD) m9 := by
    have h := sep_subst_eq_l (by fperm hm9At : (Eq m9F ⋆ Eq (oldH1L.At pH1Le)) m9) hm9NDEq; fperm h
  have hRec9F : ∀ mx, (Eq (digBs.At pDig) ⋆ Eq m9NoD) mx → Eq m9F mx := by
    intro mx hmx
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp (by fperm hm9NDEq : (Eq (digBs.At pDig) ⋆
      Eq m9NoD) m9F)
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hmx
    exact show m9F = mx by rw [← hu1, ← hu2, ← ha1, ← ha2, ← hb1, ← hb2]
  refine sh_ptrU8_0 (sh_ptrU8_0 (sh_call
    (P := fun _ m10 => (Eq (digBs.reverse.At pH1Le) ⋆ Eq m9F) m10 ∧ m10.inter ro.mem = ∅) (E := X5)
    (hSwap _ _ _ _ (Or.inl ⟨oldH1L, digBs, Eq m9NoD, holdH1LL, hdigBsL, hm9Sw, fun m10 hm10 => by
      have hm10F : (Eq (digBs.reverse.At pH1Le) ⋆ Eq m9F) m10 := by
        have h := sep_mono hRec9F (by fperm hm10 : ((Eq (digBs.At pDig) ⋆ Eq m9NoD) ⋆
          Eq (digBs.reverse.At pH1Le)) m10)
        fperm h
      exact ⟨hm10F, sep_inter_empty_replace (by rw [holdH1LL, List.length_reverse,
        hdigBsL]) hd9 hm9At hm10F⟩⟩))
    (fun ⟨⟩ m10 ⟨hm10, hd10⟩ => ?_) (fun _ _ _ _ hx => hx)))
  have hm10U := sep_subst_eq_l (by fperm hm10 : (Eq m9F ⋆ Eq (digBs.reverse.At pH1Le)) m10) hm9FP
  -- 3. `ecdsa_u8_to_u64x4(pH1_4, pH1Le)`
  obtain ⟨m10F, hm10FEq, hm10FP⟩ := sep_exists_split (by fperm hm10U : (_ ⋆ region pH1_4 32) m10)
  obtain ⟨bsH40, hbsH40L, hm10At⟩ := sep_region_to_bytes (by fperm hm10FEq : (region pH1_4 32 ⋆
    Eq m10F) m10)
  have hfrH1L : EcdsaFrameReadable ro m10 (Eq m10F) pH1Le digBs.reverse :=
    Or.inl fun mr hmr => by subst hmr; exact ⟨_, by fperm hm10FP⟩
  refine sh_ptrU64_0 (sh_ptrU8_0 (sh_call
    (P := fun _ m11 => ∃ h1Ls0 : List (BitVec 64), h1Ls0.length = 4 ∧
      limbsVal h1Ls0 = ecdsaBeToNat digBs ∧ (array64 pH1_4 h1Ls0 ⋆ Eq m10F) m11 ∧
      m11.inter ro.mem = ∅) (E := X5)
    (hToU64 _ _ _ _ ⟨digBs.reverse, Eq m10F, by simp [hdigBsL], by fperm hm10FEq, hfrH1L,
      fun xs m11 hxsL _ hxsV hm11 => by
        have hd11 := sep_inter_empty_replace (by rw [hbsH40L, bytes64_length, hxsL]) hd10
          hm10At (array64_to_bytes_sep (xs := xs) (by rw [hxsL]; decide) hm11)
        exact ⟨xs, hxsL, hxsV.trans (ecdsa_littleEndian_reverse_eq_beToNat digBs), hm11, hd11⟩⟩)
    (fun ⟨⟩ m11 ⟨h1Ls0, hh1L0, hh1V0, hm11, hd11⟩ => ?_) (fun _ _ _ _ hx => hx)))
  -- 4. `ecdsa_ord_reduce_once(pH1_4, pH1_4)`
  have hm11At := array64_to_bytes_sep (xs := h1Ls0) (by rw [hh1L0]; decide) hm11
  let h1Val := digestToScalarP256 digBs
  have hh1ValEq : ecdsaBeToNat digBs % n256 = h1Val := by
    unfold h1Val digestToScalarP256
    rw [List.take_of_length_le (by rw [hdigBsL]; exact Nat.le_refl 32)]
  refine sh_ptrU64_0 (sh_ptrU64_0 (sh_call
    (P := fun _ m12 => ∃ h1Ls : List (BitVec 64), h1Ls.length = 4 ∧ limbsVal h1Ls = h1Val ∧
      (array64 pH1_4 h1Ls ⋆ Eq m10F) m12 ∧ m12.inter ro.mem = ∅) (E := X5)
    (hRed _ _ _ _ ⟨hRo, hd11, h1Ls0, Eq m10F, hh1L0,
      array64_to_region_sep (xs := h1Ls0) (by rw [hh1L0]) (by decide) hm11,
      Or.inl ⟨Eq m10F, hm11At⟩, fun xs m12 hxsL _ hxsV _ hm12 => by
        have hd12 := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hh1L0, hxsL])
          hd11 hm11At (array64_to_bytes_sep (xs := xs) (by rw [hxsL]; decide) hm12)
        rw [hh1V0, hh1ValEq] at hxsV; exact ⟨xs, hxsL, hxsV, hm12, hd12⟩⟩)
    (fun ⟨⟩ m12 ⟨h1Ls, hh1L, hh1V, hm12, hd12⟩ => ?_) (fun _ _ _ _ hx => hx)))
  have hm12U := sep_subst_eq_l (by fperm hm12 : (Eq m10F ⋆ array64 pH1_4 h1Ls) m12) hm10FP
  -- 5. `ecdsa_u64x4_to_u8(pH1Le, pH1_4)`
  obtain ⟨m12F, hm12FEq, hm12FP⟩ := sep_exists_split (by fperm hm12U : (_ ⋆
    Eq (digBs.reverse.At pH1Le)) m12)
  have hm12Reg : (region pH1Le 32 ⋆ Eq m12F) m12 :=
    eq_At_to_region_sep (n := 32) (by rw [List.length_reverse, hdigBsL]) (by fperm hm12FEq)
  have hfrH14 : EcdsaFrameReadable ro m12 (Eq m12F) pH1_4 (bytes64 h1Ls) :=
    Or.inl fun mr hmr => by
      subst hmr
      exact ⟨_, array64_to_bytes_sep (by rw [hh1L]; decide) (by fperm hm12FP : (array64 pH1_4 h1Ls ⋆
        _) m12F)⟩
  refine sh_ptrU8_0 (sh_ptrU64_0 (sh_call
    (P := fun _ m13 => (Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq m12F) m13 ∧ m13.inter ro.mem = ∅) (E :=
      X5)
    (hToU8 _ _ _ _ ⟨h1Ls, Eq m12F, hh1L, hm12Reg, hfrH14, fun m13 hm13 =>
      ⟨hm13, sep_inter_empty_replace (by rw [List.length_reverse, hdigBsL, bytes64_length,
        hh1L]) hd12
        (by fperm hm12FEq) hm13⟩⟩)
    (fun ⟨⟩ m13 ⟨hm13, hd13⟩ => ?_) (fun _ _ _ _ hx => hx)))
  have hm13U := sep_subst_eq_l (by fperm hm13 : (Eq m12F ⋆ Eq ((bytes64 h1Ls).At pH1Le)) m13) hm12FP
  -- 6. `p256_be32_swap(pH1Be, pH1Le)`
  obtain ⟨m13F, hm13FEq, hm13FP⟩ := sep_exists_split (by fperm hm13U : (_ ⋆ region pH1Be 32) m13)
  obtain ⟨oldH1B, holdH1BL, hm13At⟩ := sep_region_to_bytes (by fperm hm13FEq : (region pH1Be 32 ⋆
    Eq m13F) m13)
  obtain ⟨m13NoL, hm13NLEq, _⟩ := sep_exists_split (by fperm hm13FP : (_ ⋆
    Eq ((bytes64 h1Ls).At pH1Le)) m13F)
  have hm13Sw : (Eq (oldH1B.At pH1Be) ⋆ Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq m13NoL) m13 := by
    have h := sep_subst_eq_l (by fperm hm13At : (Eq m13F ⋆ Eq (oldH1B.At pH1Be)) m13) hm13NLEq
    fperm h
  have hRec13F : ∀ mx, (Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq m13NoL) mx → Eq m13F mx := by
    intro mx hmx
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ :=
      sep_iff.mp (by fperm hm13NLEq : (Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq m13NoL) m13F)
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hmx
    exact show m13F = mx by rw [← hu1, ← hu2, ← ha1, ← ha2, ← hb1, ← hb2]
  let h1Be := ecdsaNatToBe32 h1Val
  have hh1BeEq : (bytes64 h1Ls).reverse = h1Be := by rw [bytes64_rev_eq_natToBe32 hh1L, hh1V]
  have hh1BeL : h1Be.length = 32 := ecdsaNatToBe32_length h1Val
  refine sh_ptrU8_0 (sh_ptrU8_0 (sh_call
    (P := fun _ m14 => (Eq (h1Be.At pH1Be) ⋆ Eq m13F) m14 ∧ m14.inter ro.mem = ∅) (E := X5)
    (hSwap _ _ _ _ (Or.inl ⟨oldH1B, bytes64 h1Ls, Eq m13NoL, holdH1BL, by rw [bytes64_length, hh1L],
      hm13Sw, fun m14 hm14 => by
        rw [hh1BeEq] at hm14
        have hm14F : (Eq (h1Be.At pH1Be) ⋆ Eq m13F) m14 := by
          have h := sep_mono hRec13F (by fperm hm14 : ((Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq m13NoL) ⋆
            Eq (h1Be.At pH1Be)) m14)
          fperm h
        exact ⟨hm14F, sep_inter_empty_replace (by rw [holdH1BL, hh1BeL]) hd13 hm13At hm14F⟩⟩))
    (fun ⟨⟩ m14 ⟨hm14, hd14⟩ => ?_) (fun _ _ _ _ hx => hx)))
  have hm14U := sep_subst_eq_l (by fperm hm14 : (Eq m13F ⋆ Eq (h1Be.At pH1Be)) m14) hm13FP
  exact hk h1Ls m14 hh1L hh1V (by fperm hm14U) hd14

/-! ### Stage 2: RFC 6979 §3.2(b)-(g) (+ §3.6 Entropy) Seed & `(K, V)` Initialization -/

private theorem seed_region129_split (pSeed : BitVec 64) :
    region pSeed 129 =
      (region pSeed 32 ⋆ region (pSeed + 32#64) 1 ⋆ region (pSeed + 33#64) 32 ⋆
        region (pSeed + 65#64) 32 ⋆ region (pSeed + 97#64) 32) := by
  have h1 : region pSeed 129 = (region pSeed 32 ⋆ region (pSeed + 32#64) 97) :=
    region_split (a := pSeed) (n1 := 32) (n2 := 97) (by decide)
  have h2 : region (pSeed + 32#64) 97 =
      (region (pSeed + 32#64) 1 ⋆ region (pSeed + 33#64) 96) := by
    have h := region_split (a := pSeed + 32#64) (n1 := 1) (n2 := 96) (by decide)
    rw [show pSeed + 32#64 + 1#64 = pSeed + 33#64 by bv_omega] at h; exact h
  have h3 : region (pSeed + 33#64) 96 =
      (region (pSeed + 33#64) 32 ⋆ region (pSeed + 65#64) 64) := by
    have h := region_split (a := pSeed + 33#64) (n1 := 32) (n2 := 64) (by decide)
    rw [show pSeed + 33#64 + 32#64 = pSeed + 65#64 by bv_omega] at h; exact h
  have h4 : region (pSeed + 65#64) 64 =
      (region (pSeed + 65#64) 32 ⋆ region (pSeed + 97#64) 32) := by
    have h := region_split (a := pSeed + 65#64) (n1 := 32) (n2 := 32) (by decide)
    rw [show pSeed + 65#64 + 32#64 = pSeed + 97#64 by bv_omega] at h; exact h
  rw [h1, h2, h3, h4]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem seed_cat4_At {pSeed : BitVec 64} {a b c : List UInt8} {tag : UInt8}
    (ha : a.length = 32) (hb : b.length = 32) (hc : c.length = 32) :
    Eq ((a ++ [tag] ++ b ++ c).At pSeed) =
      (Eq (a.At pSeed) ⋆ Eq ([tag].At (pSeed + 32#64)) ⋆
        Eq (b.At (pSeed + 33#64)) ⋆ Eq (c.At (pSeed + 65#64))) := by
  have h1 : (a ++ [tag]).length = 33 := by simp only [List.length_append, ha, List.length_singleton]
  have h2 : (a ++ [tag] ++ b).length = 65 := by simp only [List.length_append, h1, hb]
  rw [Mem.At_append_sep _ _ pSeed (by rw [h2, hc]; decide), h2,
    Mem.At_append_sep _ _ pSeed (by rw [h1, hb]; decide), h1,
    Mem.At_append_sep _ _ pSeed (by rw [ha, List.length_singleton]; decide), ha]

private theorem seed_cat5_At {pSeed : BitVec 64} {a b c d : List UInt8} {tag : UInt8}
    (ha : a.length = 32) (hb : b.length = 32) (hc : c.length = 32) (hd : d.length = 32) :
    Eq ((a ++ [tag] ++ b ++ c ++ d).At pSeed) =
      (Eq (a.At pSeed) ⋆ Eq ([tag].At (pSeed + 32#64)) ⋆
        Eq (b.At (pSeed + 33#64)) ⋆ Eq (c.At (pSeed + 65#64)) ⋆
        Eq (d.At (pSeed + 97#64))) := by
  have h3 : (a ++ [tag] ++ b ++ c).length = 97 := by
    simp only [List.length_append, ha, hb, hc, List.length_singleton]
  rw [Mem.At_append_sep _ _ pSeed (by rw [h3, hd]; decide), h3, seed_cat4_At ha hb hc]

private theorem seed_split2_At {pSeed : BitVec 64} {vX privBs h1Be entTail : List UInt8}
    {bSep : UInt8} (hvXL : vX.length = 32) (hprivL : privBs.length = 32)
    (hh1BeL : h1Be.length = 32) (hentLe : entTail.length ≤ 32) :
    Eq ((vX ++ [bSep] ++ privBs ++ h1Be ++ entTail).At pSeed) =
      (Eq (vX.At pSeed) ⋆ Eq ([bSep].At (pSeed + 32#64)) ⋆
        Eq ((privBs ++ h1Be ++ entTail).At (pSeed + 33#64))) := by
  have h1 : vX ++ [bSep] ++ privBs ++ h1Be ++ entTail =
      vX ++ ([bSep] ++ (privBs ++ h1Be ++ entTail)) := by simp [List.append_assoc]
  rw [h1, Mem.At_append_sep _ _ pSeed (by simp [hvXL, hprivL, hh1BeL]; omega),
    hvXL, Mem.At_append_sep _ _ (pSeed + 32#64) (by simp [hprivL, hh1BeL]; omega),
    List.length_singleton, BitVec.add_assoc,
    show (32#64 : BitVec 64) + 1#64 = 33#64 from rfl, sep_assoc]

private theorem seed_base_read {BaseF Extra : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (hB : ∀ mr, BaseF mr → EcdsaRamReadable mr p bs) :
    ∀ mr, (Extra ⋆ BaseF) mr → EcdsaRamReadable mr p bs := fun mr hmr => by
  obtain ⟨mB, hmBEq, hmBP⟩ := sep_exists_split (by fperm hmr : (BaseF ⋆ Extra) mr)
  obtain ⟨Rm, hRm⟩ := hB mB hmBP
  exact ⟨Rm ⋆ Extra, by have h := sep_subst_eq_l hmBEq hRm; fperm h⟩

private theorem sign_sha256_seed_init {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q9 : Post [i32]} {X9 : XPost}
    {privPtr entPtr pH1Be pV pK pSeed pRs : BitVec 64}
    {privBs h1Be : List UInt8} {ent? : Option (List UInt8)}
    {BaseF : Mem 64 → Prop} {m18 : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHmac : Γ.Has "ecdsa_hmac_sha256_k32" ecdsaHmacSha256K32Spec)
    (hprivL : privBs.length = 32) (hh1BeL : h1Be.length = 32)
    (hentIff : entPtr = 0#64 ↔ ent? = none)
    (hprivBase : ∀ mr, BaseF mr → EcdsaRamReadable mr privPtr privBs)
    (hh1BeBase : ∀ mr, BaseF mr → EcdsaRamReadable mr pH1Be h1Be)
    (hentBase : ∀ eb, ent? = some eb → eb.length = 32 ∧ ∀ mr, BaseF mr →
      EcdsaRamReadable mr entPtr eb)
    (hm18B : (region pV 32 ⋆ region pK 32 ⋆ region pSeed 129 ⋆ region pRs 64 ⋆ BaseF) m18)
    (hd18 : m18.inter ro.mem = ∅)
    (hk : ∀ mH4,
      let entTail : List UInt8 := ent?.getD []
      let v0 := List.replicate 32 (0x01 : UInt8)
      let k0 := List.replicate 32 (0x00 : UInt8)
      let k1 := HmacHkdf.hmacSha256 k0 (v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail)
      let v1 := HmacHkdf.hmacSha256 k1 v0
      let k2 := HmacHkdf.hmacSha256 k1 (v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail)
      let v2 := HmacHkdf.hmacSha256 k2 v1
      (region pSeed 129 ⋆ Eq (v2.At pV) ⋆ Eq (k2.At pK) ⋆ region pRs 64 ⋆ BaseF) mH4 →
      mH4.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q9 X9 (k ()) mH4) :
    wpRoInd ro Γ Ψ Q9 X9
      (.group (sig := [[i64]]) (fun Js =>
        Blocks.cons (fun (i : Tup Val [i64]) =>
          .let_ (op2 (.cmp .ult i64) (Arg.var i.1) (Arg.imm 32#64)) fun c =>
          .jnz (Arg.var c.1)
            (.let_ (op2 (.add i64) (Arg.var pV) (Arg.var i.1)) fun pv =>
             .let_ (op1 (.trunc 32 8) (Arg.imm 1#32)) fun b1 =>
             .store (t := i8) (Arg.var b1.1) (Arg.var pv.1)
             (.let_ (op2 (.add i64) (Arg.var pK) (Arg.var i.1)) fun pk =>
              .let_ (op1 (.trunc 32 8) (Arg.imm 0#32)) fun b0 =>
              .store (t := i8) (Arg.var b0.1) (Arg.var pk.1)
              (.let_ (op2 (.add i64) (Arg.var i.1) (Arg.imm 1#64)) fun i1 =>
               .jump Js.1 (Arg.var i1.1, ()))))
            (.group (sig := [[i64]]) (fun _ =>
              Blocks.cons (fun (slen : Tup Val [i64]) =>
                ptrU8E pSeed 0#32 fun s0 => ptrU8E pV 0#32 fun v0p =>
                .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                  (Arg.var s0, Arg.var v0p, Arg.imm 32#64, ()) fun _ =>
                ptrU8E pSeed 32#32 fun s32 =>
                .let_ (op1 (.trunc 32 8) (Arg.imm 0#32)) fun z0 =>
                .store (t := i8) (Arg.var z0.1) (Arg.var s32)
                (ptrU8E pSeed 33#32 fun s33 =>
                 .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                   (Arg.var s33, Arg.var privPtr, Arg.imm 32#64, ()) fun _ =>
                 ptrU8E pSeed 65#32 fun s65 => ptrU8E pH1Be 0#32 fun h0 =>
                 .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                   (Arg.var s65, Arg.var h0, Arg.imm 32#64, ()) fun _ =>
                 .group (sig := [[]]) (fun _ =>
                   Blocks.cons (fun _ =>
                     ptrU8E pK 0#32 fun k1a => ptrU8E pK 0#32 fun k1b => ptrU8E pSeed 0#32 fun s1 =>
                     .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_hmac_sha256_k32"
                       (Arg.var k1a, Arg.var k1b, Arg.var s1, Arg.var slen.1, ()) fun _ =>
                     ptrU8E pV 0#32 fun v1a => ptrU8E pK 0#32 fun k1c => ptrU8E pV 0#32 fun v1b =>
                     .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_hmac_sha256_k32"
                       (Arg.var v1a, Arg.var k1c, Arg.var v1b, Arg.imm 32#64, ()) fun _ =>
                     ptrU8E pSeed 0#32 fun s0b => ptrU8E pV 0#32 fun v0b =>
                     .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                       (Arg.var s0b, Arg.var v0b, Arg.imm 32#64, ()) fun _ =>
                     ptrU8E pSeed 32#32 fun s32b =>
                     .let_ (op1 (.trunc 32 8) (Arg.imm 1#32)) fun o1 =>
                     .store (t := i8) (Arg.var o1.1) (Arg.var s32b)
                     (ptrU8E pK 0#32 fun k2a => ptrU8E pK 0#32 fun k2b =>
                       ptrU8E pSeed 0#32 fun s2 =>
                      .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_hmac_sha256_k32"
                        (Arg.var k2a, Arg.var k2b, Arg.var s2, Arg.var slen.1, ()) fun _ =>
                      ptrU8E pV 0#32 fun v2a => ptrU8E pK 0#32 fun k2c => ptrU8E pV 0#32 fun v2b =>
                      .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_hmac_sha256_k32"
                        (Arg.var v2a, Arg.var k2c, Arg.var v2b, Arg.imm 32#64, ()) k))
                   Blocks.nil)
                   (fun Kent =>
                     .let_ (op2 (.cmp .ne i64) (Arg.var entPtr) (Arg.imm 0#64)) fun ce =>
                     .jnz (Arg.var ce.1)
                       (ptrU8E pSeed 97#32 fun s97 =>
                        .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                          (Arg.var s97, Arg.var entPtr, Arg.imm 32#64, ()) fun _ =>
                        .jump Kent.1 ())
                       (.jump Kent.1 ()))))
              Blocks.nil)
              (fun Ksl =>
                .let_ (op2 (.cmp .ne i64) (Arg.var entPtr) (Arg.imm 0#64)) fun ce =>
                .jnz (Arg.var ce.1) (.jump Ksl.1 (Arg.imm 129#64, ()))
                  (.jump Ksl.1 (Arg.imm 97#64, ())))))
          Blocks.nil)
        (fun Js => .jump Js.1 (Arg.imm 0#64, ()))) m18 := by
  have hse0 : BitVec.signExtend 64 0#32 = 0#64 := by decide
  have hse32 : BitVec.signExtend 64 32#32 = 32#64 := by decide
  have hse33 : BitVec.signExtend 64 33#32 = 33#64 := by decide
  have hse65 : BitVec.signExtend 64 65#32 = 65#64 := by decide
  have hse97 : BitVec.signExtend 64 97#32 = 97#64 := by decide
  obtain ⟨vInit0, hvInit0L, hm18V⟩ := sep_region_to_bytes
    (by fperm hm18B : (region pV 32 ⋆ (region pK 32 ⋆ region pSeed 129 ⋆ region pRs 64 ⋆
      BaseF)) m18)
  obtain ⟨kInit0, hkInit0L, hm18VK⟩ := sep_region_to_bytes
    (by fperm hm18V : (region pK 32 ⋆ (Eq (vInit0.At pV) ⋆ region pSeed 129 ⋆ region pRs 64 ⋆
      BaseF)) m18)
  let v0 := List.replicate 32 (0x01 : UInt8)
  let k0 := List.replicate 32 (0x00 : UInt8)
  refine wpRoInd_loop_mem (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
    (μ := fun i => 32 - i)
    (Inv := fun i ml => i ≤ 32 ∧ ml.inter ro.mem = ∅ ∧
      ∃ cv ck : List UInt8, cv.length = 32 ∧ ck.length = 32 ∧
        cv.take i = v0.take i ∧ ck.take i = k0.take i ∧
        (Eq (cv.At pV) ⋆ Eq (ck.At pK) ⋆ region pSeed 129 ⋆ region pRs 64 ⋆ BaseF) ml)
    (hentry := fun J1 hJ1 => by
      rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
      exact hJ1 0 m18 ⟨Nat.zero_le 32, hd18, vInit0, kInit0, hvInit0L, hkInit0L,
        rfl, rfl, by fperm hm18VK⟩)
    (hbody := fun J1 i ml ⟨hi, hmd, cv, ck, hcvL, hckL, hpv, hpk, hml⟩ ih1 => by
      simp only [Blocks.get]
      iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
        lift2, liftCmp, CmpOp.evalBits, i64])
      by_cases hilt : i < 32
      · have hUlt : (BitVec.ofNat 64 i).ult 32#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (32#64 : BitVec 64).toNat = 32 from rfl, decide_eq_true_eq]; exact hilt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        obtain ⟨hs1, hm_1⟩ := Base.store_byte_off pV cv 32 i (BitVec.setWidth 8 1#32)
          (Eq (ck.At pK) ⋆ region pSeed 129 ⋆ region pRs 64 ⋆ BaseF) ml hcvL hilt (by decide)
          (by fperm hml)
        have h1u : UInt8.ofNat (BitVec.setWidth 8 1#32).toNat = 1 := rfl
        rw [h1u] at hm_1
        have hd_1 := storeMem_inter_eq_empty_of_disjoint (v := BitVec.setWidth 8 1#32) hmd hs1
        obtain ⟨hs2, hm_2⟩ := Base.store_byte_off pK ck 32 i (BitVec.setWidth 8 0#32)
          (Eq ((cv.set i 1).At pV) ⋆ region pSeed 129 ⋆ region pRs 64 ⋆ BaseF) _ hckL hilt
          (by decide) (by fperm hm_1)
        have h0u : UInt8.ofNat (BitVec.setWidth 8 0#32).toNat = 0 := rfl
        rw [h0u] at hm_2
        have hd_2 := storeMem_inter_eq_empty_of_disjoint (v := BitVec.setWidth 8 0#32) hd_1 hs2
        refine ⟨hs1, hs2, ?_⟩
        have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        rw [hadd1]
        have hpv' : (cv.set i 1).take (i + 1) = v0.take (i + 1) := by
          rw [List.take_succ_eq_append_getElem (by simp [hcvL]; omega),
            List.take_succ_eq_append_getElem (by simp [v0]; omega),
            List.take_set_of_le (Nat.le_refl i), hpv, List.getElem_set_self]
          dsimp only [v0]; rw [List.getElem_replicate]
        have hpk' : (ck.set i 0).take (i + 1) = k0.take (i + 1) := by
          rw [List.take_succ_eq_append_getElem (by simp [hckL]; omega),
            List.take_succ_eq_append_getElem (by simp [k0]; omega),
            List.take_set_of_le (Nat.le_refl i), hpk, List.getElem_set_self]
          dsimp only [k0]; rw [List.getElem_replicate]
        exact ih1 (i + 1) _ (by omega) ⟨by omega, hd_2, cv.set i 1, ck.set i 0,
          by simp [hcvL], by simp [hckL], hpv', hpk', by fperm hm_2⟩
      · have hieq : i = 32 := by omega
        have hUltF : (BitVec.ofNat 64 i).ult 32#64 = false := by rw [hieq]; decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        have hcvEq : cv = v0 := by
          rw [← List.take_length (l := cv), hcvL, ← hieq, hpv, hieq]; simp [v0]
        have hckEq : ck = k0 := by
          rw [← List.take_length (l := ck), hckL, ← hieq, hpk, hieq]; simp [k0]
        rw [hcvEq, hckEq] at hml
        let entTail : List UInt8 := ent?.getD []
        have hentTailL : entTail.length = if entPtr = 0#64 then 0 else 32 := by
          cases he : ent? with
          | none =>
            have h0 : entPtr = 0#64 := hentIff.mpr he
            dsimp only [entTail]; rw [he, ite_eq_left h0]; rfl
          | some eb =>
            have hne : entPtr ≠ 0#64 := fun h0 => by
              have := hentIff.mp h0; rw [he] at this; cases this
            dsimp only [entTail]; rw [he, ite_eq_right hne]; exact (hentBase eb he).1
        have hSeedSp := seed_region129_split pSeed
        rw [wpRoInd.eq_def]; dsimp only
        intro ⟨K_sl, ⟨⟩⟩ hKsl
        have hSeedRun : ∀ (slen : Nat), slen = (if entPtr = 0#64 then 97 else 129) →
            K_sl (BitVec.ofNat 64 slen, ()) ml := fun slen hslenEq => by
          apply hKsl.1
          have hmlS := hml; rw [hSeedSp] at hmlS
          iterate 5 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
            Arg.val, lift1, lift2, i32, i64])
          simp only [hse0, BitVec.add_zero]
          let FS0 : Mem 64 → Prop :=
            region (pSeed + 32#64) 1 ⋆ region (pSeed + 33#64) 32 ⋆ region (pSeed + 65#64) 32 ⋆
              region (pSeed + 97#64) 32 ⋆ Eq (v0.At pV) ⋆ Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF
          obtain ⟨_, _, cS0, pS0, eS0⟩ := sha256_cpy_step (X' := X9) (pDst := pSeed) (pSrc := pV)
            (srcBs := v0) (F := FS0) hCpy (n := 32) (by simp [v0]) (by decide)
            (by unfold FS0; fperm hmlS)
            (fun mr hmr => ⟨region (pSeed + 32#64) 1 ⋆ region (pSeed + 33#64) 32 ⋆
              region (pSeed + 65#64) 32 ⋆ region (pSeed + 97#64) 32 ⋆ Eq (k0.At pK) ⋆
              region pRs 64 ⋆ BaseF, by unfold FS0 at hmr; fperm hmr⟩) hmd
          refine ⟨_, _, cS0, fun ⟨⟩ mS0 hS0' => ?_, eS0⟩
          obtain ⟨hmS0, hdS0⟩ := pS0 () mS0 hS0'
          unfold FS0 at hmS0
          iterate 4 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
            Arg.val, lift1, lift2, i8, i32, i64])
          rw [hse32]
          obtain ⟨b320, hb320L, hmS0b⟩ := sep_region_to_bytes
            (by fperm hmS0 : (region (pSeed + 32#64) 1 ⋆ (Eq (v0.At pSeed) ⋆
              region (pSeed + 33#64) 32 ⋆ region (pSeed + 65#64) 32 ⋆ region (pSeed + 97#64) 32 ⋆
              Eq (v0.At pV) ⋆ Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF)) mS0)
          obtain ⟨hs32, hmS1⟩ := Base.store_byte_off (pSeed + 32#64) b320 1 0
            (BitVec.setWidth 8 0#32) _ mS0 hb320L (by decide) (by decide) hmS0b
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs32 hmS1
          have hdS1 := storeMem_inter_eq_empty_of_disjoint (v := BitVec.setWidth 8 0#32) hdS0 hs32
          have hb32Eq : b320.set 0 (UInt8.ofNat (BitVec.setWidth 8 0#32).toNat) = [0x00] := by
            rcases b320 with _ | ⟨x, _ | ⟨y, tl⟩⟩
            · cases hb320L
            · rfl
            · cases hb320L
          rw [hb32Eq] at hmS1
          refine ⟨hs32, ?_⟩
          iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
            Arg.val, lift1, lift2, i32, i64])
          rw [hse33]
          let FS1 : Mem 64 → Prop :=
            Eq ([0x00].At (pSeed + 32#64)) ⋆ Eq (v0.At pSeed) ⋆ region (pSeed + 65#64) 32 ⋆
              region (pSeed + 97#64) 32 ⋆ Eq (v0.At pV) ⋆ Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF
          obtain ⟨_, _, cS1, pS1, eS1⟩ := sha256_cpy_step (X' := X9) (pDst := pSeed + 33#64)
            (pSrc := privPtr) (srcBs := privBs) (F := FS1) hCpy (n := 32) hprivL (by decide)
            (by unfold FS1; fperm hmS1) (seed_base_read hprivBase) hdS1
          refine ⟨_, _, cS1, fun ⟨⟩ mS2 hS2' => ?_, eS1⟩
          obtain ⟨hmS2, hdS2⟩ := pS1 () mS2 hS2'
          unfold FS1 at hmS2
          iterate 5 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
            Arg.val, lift1, lift2, i32, i64])
          rw [hse65, hse0, BitVec.add_zero]
          let FS2 : Mem 64 → Prop :=
            Eq (privBs.At (pSeed + 33#64)) ⋆ Eq ([0x00].At (pSeed + 32#64)) ⋆ Eq (v0.At pSeed) ⋆
              region (pSeed + 97#64) 32 ⋆ Eq (v0.At pV) ⋆ Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF
          obtain ⟨_, _, cS2, pS2, eS2⟩ := sha256_cpy_step (X' := X9) (pDst := pSeed + 65#64)
            (pSrc := pH1Be) (srcBs := h1Be) (F := FS2) hCpy (n := 32) hh1BeL (by decide)
            (by unfold FS2; fperm hmS2) (seed_base_read hh1BeBase) hdS2
          refine ⟨_, _, cS2, fun ⟨⟩ mS3 hS3' => ?_, eS2⟩
          obtain ⟨hmS3, hdS3⟩ := pS2 () mS3 hS3'
          unfold FS2 at hmS3
          rw [wpRoInd.eq_def]; dsimp only
          intro ⟨K_ent, ⟨⟩⟩ hKent
          have hAfterEnt : ∀ mS4,
              (Eq ((v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                (if entPtr = 0#64 then region (pSeed + 97#64) 32 else emp) ⋆
                Eq (v0.At pV) ⋆ Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF) mS4 →
              mS4.inter ro.mem = ∅ → K_ent () mS4 := fun mS4 hmS4 hdS4 => by
            apply hKent.1
            let tailR : Mem 64 → Prop := if entPtr = 0#64 then region (pSeed + 97#64) 32 else emp
            have hseedL : (v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail).length = slen := by
              simp [v0, hprivL, hh1BeL, hentTailL, hslenEq]; split <;> omega
            let k1 := HmacHkdf.hmacSha256 k0 (v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail)
            let v1 := HmacHkdf.hmacSha256 k1 v0
            let k2 := HmacHkdf.hmacSha256 k1 (v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail)
            let v2 := HmacHkdf.hmacSha256 k2 v1
            have hmS4Kreg : (region pK 32 ⋆ (Eq ((v0 ++ [0x00] ++ privBs ++ h1Be ++
              entTail).At pSeed) ⋆
                tailR ⋆ Eq (v0.At pV) ⋆ region pRs 64 ⋆ BaseF)) mS4 :=
              eq_At_to_region_sep (bs := k0) (n := 32) (by simp [k0]) (by fperm hmS4)
            obtain ⟨_, _, cH1, pH1, eH1⟩ := sha256_hmac_step (X' := X9) hHmac
              (pDst := pK) (pKey := pK) (pMsg := pSeed)
              (kBs := k0) (mBs := v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail) (n := slen)
              (by simp [k0]) hseedL (by rw [hslenEq]; split <;> decide)
              (by rw [hslenEq]; split <;> decide) hmS4Kreg
              ⟨Eq ((v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆ tailR ⋆ Eq (v0.At pV) ⋆
                region pRs 64 ⋆ BaseF, by unfold tailR; fperm hmS4⟩
              (fun _ => ⟨tailR ⋆ Eq (v0.At pV) ⋆ Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF,
                by unfold tailR; fperm hmS4⟩) hdS4
            refine sh_ptrU8_0 (sh_ptrU8_0 (sh_ptrU8_0 (sh_call cH1 (fun ⟨⟩ mH1 hH1' => ?_) eH1)))
            obtain ⟨hmH1, hdH1⟩ := pH1 () mH1 hH1'
            have hmH1Vreg : (region pV 32 ⋆ (Eq (k1.At pK) ⋆
                Eq ((v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                tailR ⋆ region pRs 64 ⋆ BaseF)) mH1 :=
              eq_At_to_region_sep (bs := v0) (n := 32) (by simp [v0]) (by fperm hmH1)
            obtain ⟨_, _, cH2, pH2, eH2⟩ := sha256_hmac_step (X' := X9) hHmac
              (pDst := pV) (pKey := pK) (pMsg := pV) (kBs := k1) (mBs := v0) (n := 32)
              (hmacSha256_length _ _) (by simp [v0]) (by decide) (by decide) hmH1Vreg
              ⟨Eq ((v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆ tailR ⋆ Eq (v0.At pV) ⋆
                region pRs 64 ⋆ BaseF, by fperm hmH1⟩
              (fun _ => ⟨Eq (k1.At pK) ⋆ Eq ((v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                tailR ⋆ region pRs 64 ⋆ BaseF, by fperm hmH1⟩) hdH1
            refine sh_ptrU8_0 (sh_ptrU8_0 (sh_ptrU8_0 (sh_call cH2 (fun ⟨⟩ mH2 hH2' => ?_) eH2)))
            obtain ⟨hmH2, hdH2⟩ := pH2 () mH2 hH2'
            have hSeedSplit2 : ∀ (vX : List UInt8) (bSep : UInt8), vX.length = 32 →
                Eq ((vX ++ [bSep] ++ privBs ++ h1Be ++ entTail).At pSeed) =
                (Eq (vX.At pSeed) ⋆ Eq ([bSep].At (pSeed + 32#64)) ⋆
                  Eq ((privBs ++ h1Be ++ entTail).At (pSeed + 33#64))) := fun vX bSep hvXL =>
              seed_split2_At hvXL hprivL hh1BeL (by rw [hentTailL]; split <;> omega)
            iterate 5 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
              Arg.val, lift1, lift2, i32, i64])
            simp only [hse0, BitVec.add_zero]
            rw [hSeedSplit2 v0 0x00 (by simp [v0])] at hmH2
            let FS3 : Mem 64 → Prop :=
              Eq ([0x00].At (pSeed + 32#64)) ⋆ Eq ((privBs ++ h1Be ++ entTail).At (pSeed + 33#64)) ⋆
                Eq (v1.At pV) ⋆ Eq (k1.At pK) ⋆ tailR ⋆ region pRs 64 ⋆ BaseF
            have hmH2S0 : (region pSeed 32 ⋆ FS3) mH2 :=
              eq_At_to_region_sep (bs := v0) (n := 32) (by simp [v0]) (by unfold FS3; fperm hmH2)
            obtain ⟨_, _, cS3, pS3, eS3⟩ := sha256_cpy_step (X' := X9) (pDst := pSeed) (pSrc := pV)
              (srcBs := v1) (F := FS3) hCpy (n := 32) (hmacSha256_length _ _) (by decide) hmH2S0
              (fun mr hmr => ⟨Eq ([0x00].At (pSeed + 32#64)) ⋆
                Eq ((privBs ++ h1Be ++ entTail).At (pSeed + 33#64)) ⋆ Eq (k1.At pK) ⋆ tailR ⋆
                region pRs 64 ⋆ BaseF, by unfold FS3 at hmr; fperm hmr⟩) hdH2
            refine ⟨_, _, cS3, fun ⟨⟩ mS5 hS5' => ?_, eS3⟩
            obtain ⟨hmS5, hdS5⟩ := pS3 () mS5 hS5'
            unfold FS3 at hmS5
            iterate 4 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
              Arg.val, lift1, lift2, i8, i32, i64])
            rw [hse32]
            obtain ⟨hs32', hmS6⟩ := Base.store_byte_off (pSeed + 32#64) [0x00] 1 0
              (BitVec.setWidth 8 1#32)
              (Eq (v1.At pSeed) ⋆ Eq ((privBs ++ h1Be ++ entTail).At (pSeed + 33#64)) ⋆
                Eq (v1.At pV) ⋆ Eq (k1.At pK) ⋆ tailR ⋆ region pRs 64 ⋆ BaseF)
              mS5 rfl (by decide) (by decide) (by fperm hmS5)
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs32' hmS6
            have hdS6 := storeMem_inter_eq_empty_of_disjoint (v :=
              BitVec.setWidth 8 1#32) hdS5 hs32'
            have h1set : ([0x00] : List UInt8).set 0 (UInt8.ofNat (BitVec.setWidth 8 1#32).toNat) =
              [0x01] := rfl
            rw [h1set] at hmS6
            refine ⟨hs32', ?_⟩
            let mS6 := storeMem mS5 i8 (pSeed + 32#64) (BitVec.setWidth 8 1#32)
            have hmS6Cat : (Eq ((v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                Eq (v1.At pV) ⋆ Eq (k1.At pK) ⋆ tailR ⋆ region pRs 64 ⋆ BaseF) mS6 := by
              rw [hSeedSplit2 v1 0x01 (hmacSha256_length _ _)]; fperm hmS6
            have hv1L : v1.length = 32 := rfl
            have hseedL2 : (v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail).length = slen := by
              simp only [List.length_append, List.length_singleton, hv1L, hprivL, hh1BeL,
                hentTailL, hslenEq]; split <;> omega
            have hmS6Kreg : (region pK 32 ⋆ (Eq ((v1 ++ [0x01] ++ privBs ++ h1Be ++
              entTail).At pSeed) ⋆
                Eq (v1.At pV) ⋆ tailR ⋆ region pRs 64 ⋆ BaseF)) mS6 :=
              eq_At_to_region_sep (bs := k1) (n := 32) (hmacSha256_length _ _) (by fperm hmS6Cat)
            obtain ⟨_, _, cH3, pH3, eH3⟩ := sha256_hmac_step (X' := X9) hHmac
              (pDst := pK) (pKey := pK) (pMsg := pSeed)
              (kBs := k1) (mBs := v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail) (n := slen)
              (hmacSha256_length _ _) hseedL2 (by rw [hslenEq]; split <;> decide)
              (by rw [hslenEq]; split <;> decide) hmS6Kreg
              ⟨Eq ((v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆ Eq (v1.At pV) ⋆ tailR ⋆
                region pRs 64 ⋆ BaseF, by fperm hmS6Cat⟩
              (fun _ => ⟨Eq (v1.At pV) ⋆ Eq (k1.At pK) ⋆ tailR ⋆ region pRs 64 ⋆ BaseF,
                by fperm hmS6Cat⟩) hdS6
            refine sh_ptrU8_0 (sh_ptrU8_0 (sh_ptrU8_0 (sh_call cH3 (fun ⟨⟩ mH3 hH3' => ?_) eH3)))
            obtain ⟨hmH3, hdH3⟩ := pH3 () mH3 hH3'
            have hmH3Vreg : (region pV 32 ⋆ (Eq (k2.At pK) ⋆
                Eq ((v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                tailR ⋆ region pRs 64 ⋆ BaseF)) mH3 :=
              eq_At_to_region_sep (bs := v1) (n := 32) (hmacSha256_length _ _) (by fperm hmH3)
            obtain ⟨_, _, cH4, pH4, eH4⟩ := sha256_hmac_step (X' := X9) hHmac
              (pDst := pV) (pKey := pK) (pMsg := pV) (kBs := k2) (mBs := v1) (n := 32)
              (hmacSha256_length _ _) (hmacSha256_length _ _) (by decide) (by decide) hmH3Vreg
              ⟨Eq ((v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆ Eq (v1.At pV) ⋆ tailR ⋆
                region pRs 64 ⋆ BaseF, by fperm hmH3⟩
              (fun _ => ⟨Eq (k2.At pK) ⋆ Eq ((v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                tailR ⋆ region pRs 64 ⋆ BaseF, by fperm hmH3⟩) hdH3
            refine sh_ptrU8_0 (sh_ptrU8_0 (sh_ptrU8_0 (sh_call cH4 (fun ⟨⟩ mH4 hH4' => ?_) eH4)))
            obtain ⟨hmH4, hdH4⟩ := pH4 () mH4 hH4'
            have hmH4SeedReg : (region pSeed 129 ⋆ Eq (v2.At pV) ⋆ Eq (k2.At pK) ⋆
                region pRs 64 ⋆ BaseF) mH4 := by
              have h1 := eq_At_to_region_sep (n := slen) hseedL2
                (by fperm hmH4 : (Eq ((v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                  _) mH4)
              by_cases he0 : entPtr = 0#64
              · have hsl97 : slen = 97 := by simp [hslenEq, he0]
                have htr : tailR = region (pSeed + 97#64) 32 := by simp [tailR, he0]
                rw [hsl97, htr] at h1
                have hsp : region pSeed 129 = (region pSeed 97 ⋆ region (pSeed + 97#64) 32) :=
                  region_split (a := pSeed) (n1 := 97) (n2 := 32) (by decide)
                rw [hsp]; fperm h1
              · have hsl129 : slen = 129 := by simp [hslenEq, he0]
                have htr : tailR = emp := by simp [tailR, he0]
                rw [hsl129, htr] at h1; fperm h1
            exact hk mH4 hmH4SeedReg hdH4
          iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
            lift2, liftCmp, CmpOp.evalBits, i64])
          cases he : ent? with
          | none =>
            have h0 : entPtr = 0#64 := hentIff.mpr he
            have hneF : (entPtr != 0#64) = false := by rw [h0]; decide
            refine ⟨fun ht => absurd (hneF.symm.trans ht) (by decide), fun _ => ?_⟩
            rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
            have hmS3Cat : (Eq ((v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                (if entPtr = 0#64 then region (pSeed + 97#64) 32 else emp) ⋆
                Eq (v0.At pV) ⋆ Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF) mS3 := by
              have htail : entTail = [] := by dsimp only [entTail]; rw [he]; rfl
              rw [htail, List.append_nil, ite_eq_left h0,
                seed_cat4_At List.length_replicate hprivL hh1BeL]
              fperm hmS3
            exact hAfterEnt mS3 hmS3Cat hdS3
          | some entBs =>
            have hne : entPtr ≠ 0#64 := fun h0 => by
              have := hentIff.mp h0; rw [he] at this; cases this
            have hneT : (entPtr != 0#64) = true := bne_iff_ne.mpr hne
            have hEB := hentBase entBs he
            refine ⟨fun _ => ?_, fun hf => absurd (hneT.symm.trans hf) (by decide)⟩
            iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
              Arg.val, lift1, lift2, i32, i64])
            rw [hse97]
            let FEnt : Mem 64 → Prop :=
              Eq (h1Be.At (pSeed + 65#64)) ⋆ Eq (privBs.At (pSeed + 33#64)) ⋆
                Eq ([0x00].At (pSeed + 32#64)) ⋆ Eq (v0.At pSeed) ⋆ Eq (v0.At pV) ⋆
                Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF
            obtain ⟨_, _, cEnt, pEnt, eEnt⟩ := sha256_cpy_step (X' := X9) (pDst := pSeed + 97#64)
              (pSrc := entPtr) (srcBs := entBs) (F := FEnt) hCpy (n := 32)
              hEB.1 (by decide) (by unfold FEnt; fperm hmS3) (seed_base_read hEB.2) hdS3
            refine ⟨_, _, cEnt, fun ⟨⟩ mS4 hS4' => ?_, eEnt⟩
            obtain ⟨hmS4, hdS4⟩ := pEnt () mS4 hS4'
            unfold FEnt at hmS4
            rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
            have hmS4Cat : (Eq ((v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail).At pSeed) ⋆
                (if entPtr = 0#64 then region (pSeed + 97#64) 32 else emp) ⋆
                Eq (v0.At pV) ⋆ Eq (k0.At pK) ⋆ region pRs 64 ⋆ BaseF) mS4 := by
              have htail : entTail = entBs := by dsimp only [entTail]; rw [he]; rfl
              rw [htail, ite_eq_right hne,
                seed_cat5_At List.length_replicate hprivL hh1BeL hEB.1]
              fperm hmS4
            exact hAfterEnt mS4 hmS4Cat hdS4
        iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
          lift2, liftCmp, CmpOp.evalBits, i64])
        by_cases he0 : entPtr = 0#64
        · have hneF : (entPtr != 0#64) = false := by rw [he0]; decide
          exact ⟨fun ht => absurd (hneF.symm.trans ht) (by decide),
            fun _ => by
              rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
              exact hSeedRun 97 (by simp [he0])⟩
        · have hneT : (entPtr != 0#64) = true := bne_iff_ne.mpr he0
          exact ⟨fun _ => by
              rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
              exact hSeedRun 129 (by simp [he0]),
            fun hf => absurd (hneT.symm.trans hf) (by decide)⟩)

/-! ### Stage 3: 32-Iteration RFC 6979 §3.2(h) Retry Loop + 8-Buffer Stack Wipe -/

private theorem sign_sha256_retry_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q9 : Post [i32]} {X9 : XPost}
    {privPtr outDerPtr outLenPtr pDig pH1Le pH1Be pH1_4 pV pK pSeed pRs pDle : BitVec 64}
    {privBs digBs h1Be k2 v2 : List UInt8} {h1Ls : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 mH4 : Mem 64} {dRs : Cont [i32]}
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHmac : Γ.Has "ecdsa_hmac_sha256_k32" ecdsaHmacSha256K32Spec)
    (hSignF : Γ.Has "bssl_ecdsa_sign_p256_fixed_nonce" (bsslEcdsaSignP256FixedNonceSpec ro))
    (hDerE : Γ.Has "bssl_ecdsa_sig_der_encode" bsslEcdsaSigDerEncodeSpec)
    (hRo : EcdsaRoOk ro)
    (hpNe : privPtr ≠ 0#64) (hoNe : outDerPtr ≠ 0#64) (hol0 : outLenPtr ≠ 0#64)
    (hpDigNe : pDig ≠ 0#64) (hpVNe : pV ≠ 0#64) (hpRsNe : pRs ≠ 0#64)
    (hprivL : privBs.length = 32) (hdigBsL : digBs.length = 32)
    (hh1BeL : h1Be.length = 32) (hh1L : h1Ls.length = 4)
    (hk2L : k2.length = 32) (hv2L : v2.length = 32)
    (hm1 : (cell64 outLenPtr 0#64 ⋆ region outDerPtr 72 ⋆ R) m1)
    (hprivR1 : EcdsaRamReadable m1 privPtr privBs)
    (hmH4 : (region pSeed 129 ⋆ Eq (v2.At pV) ⋆ Eq (k2.At pK) ⋆ region pRs 64 ⋆
      (Eq (h1Be.At pH1Be) ⋆ Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq (digBs.At pDig) ⋆
        array64 pH1_4 h1Ls ⋆ region pDle 32 ⋆ Eq m1)) mH4)
    (hdH4 : mH4.inter ro.mem = ∅)
    (hFinish : ∀ (retBv : BitVec 32) (mZ8 : Mem 64),
      (region pDig 32 ⋆ region pH1Le 32 ⋆ region pH1Be 32 ⋆ region pH1_4 32 ⋆
        region pV 32 ⋆ region pK 32 ⋆ region pSeed 129 ⋆ region pRs 64 ⋆
        region pDle 32 ⋆
        (match rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs ecdsaMaxSignIters k2 v2 with
          | some derBs => fun mo => retBv = 1#32 ∧
              (Eq (derBs.At outDerPtr) ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) mo
          | none => fun mo => retBv = 0#32 ∧
              (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R) mo)) mZ8 →
      dRs (retBv, ()) mZ8) :
    wpRoInd ro Γ Ψ Q9 X9
      (.group (sig := [[i32]]) (fun _ =>
        Blocks.cons (fun (ret : Tup Val [i32]) =>
          mzU8E pDig 32 fun _ =>
          mzU8E pH1Le 32 fun _ =>
          mzU8E pH1Be 32 fun _ =>
          mzU64E pH1_4 32 fun _ =>
          mzU8E pV 32 fun _ =>
          mzU8E pK 32 fun _ =>
          mzU8E pSeed 129 fun _ =>
          mzU8E pRs 64 fun _ =>
          .jump dRs (Arg.var ret.1, ()))
        Blocks.nil)
        (fun Kdone =>
          .group (sig := [[i64]]) (fun Jlp =>
            Blocks.cons (fun (it : Tup Val [i64]) =>
              .let_ (op2 (.cmp .ult i64) (Arg.var it.1) (Arg.imm 32#64)) fun c =>
              .jnz (Arg.var c.1)
                (ptrU8E pV 0#32 fun v0a => ptrU8E pK 0#32 fun k0a => ptrU8E pV 0#32 fun v0b =>
                 .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_hmac_sha256_k32"
                   (Arg.var v0a, Arg.var k0a, Arg.var v0b, Arg.imm 32#64, ()) fun _ =>
                 ptrU8E pDig 0#32 fun d0 => ptrU8E pV 0#32 fun v0c => ptrU8E pRs 0#32 fun r0 =>
                 .call (as := [i64, i64, i64, i64]) (bs := [i32]) "bssl_ecdsa_sign_p256_fixed_nonce"
                   (Arg.var privPtr, Arg.var d0, Arg.var v0c, Arg.var r0, ()) fun ok =>
                 .let_ (op2 (.cmp .eq i32) (Arg.var ok.1) (Arg.imm 1#32)) fun eq1 =>
                 .jnz (Arg.var eq1.1)
                   (ptrU8E pRs 0#32 fun r1 =>
                    .call (as := [i64, i64, i64, i64]) (bs := [i32]) "bssl_ecdsa_sig_der_encode"
                      (Arg.var r1, Arg.var outDerPtr, Arg.imm 72#64, Arg.var outLenPtr,
                        ()) fun enc =>
                    .jump Kdone.1 (Arg.var enc.1, ()))
                   (ptrU8E pSeed 0#32 fun s0 => ptrU8E pV 0#32 fun v0d =>
                    .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                      (Arg.var s0, Arg.var v0d, Arg.imm 32#64, ()) fun _ =>
                    ptrU8E pSeed 32#32 fun s32 =>
                    .let_ (op1 (.trunc 32 8) (Arg.imm 0#32)) fun z0 =>
                    .store (t := i8) (Arg.var z0.1) (Arg.var s32)
                    (ptrU8E pK 0#32 fun k1a => ptrU8E pK 0#32 fun k1b => ptrU8E pSeed 0#32 fun s1 =>
                     .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_hmac_sha256_k32"
                       (Arg.var k1a, Arg.var k1b, Arg.var s1, Arg.imm 33#64, ()) fun _ =>
                     ptrU8E pV 0#32 fun v1a => ptrU8E pK 0#32 fun k1c => ptrU8E pV 0#32 fun v1b =>
                     .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_hmac_sha256_k32"
                       (Arg.var v1a, Arg.var k1c, Arg.var v1b, Arg.imm 32#64, ()) fun _ =>
                     .let_ (op2 (.add i64) (Arg.var it.1) (Arg.imm 1#64)) fun it1 =>
                     .jump Jlp.1 (Arg.var it1.1, ()))))
                (.jump Kdone.1 (Arg.imm 0#32, ())))
            Blocks.nil)
            (fun Jlp => .jump Jlp.1 (Arg.imm 0#64, ())))) mH4 := by
  have hse0 : BitVec.signExtend 64 0#32 = 0#64 := by decide
  have hse32 : BitVec.signExtend 64 32#32 = 32#64 := by decide
  let BaseF : Mem 64 → Prop :=
    Eq (h1Be.At pH1Be) ⋆ Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq (digBs.At pDig) ⋆
      array64 pH1_4 h1Ls ⋆ region pDle 32 ⋆ Eq m1
  rw [wpRoInd.eq_def]; dsimp only
  intro ⟨K_done, ⟨⟩⟩ hKdone
  have hDoDone : ∀ (retBv : BitVec 32) mFin0,
      (region pDig 32 ⋆ region pH1Le 32 ⋆ region pH1Be 32 ⋆ region pH1_4 32 ⋆
        region pV 32 ⋆ region pK 32 ⋆ region pSeed 129 ⋆ region pRs 64 ⋆
        region pDle 32 ⋆
        (match rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs ecdsaMaxSignIters k2 v2 with
          | some derBs => fun mo => retBv = 1#32 ∧
              (Eq (derBs.At outDerPtr) ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) mo
          | none => fun mo => retBv = 0#32 ∧
              (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R) mo)) mFin0 →
      K_done (retBv, ()) mFin0 := fun retBv mFin0 hmFin0 => by
    apply hKdone.1
    refine wr_mz_u8 hMz (by decide) (by fperm hmFin0) fun mZ1 hmZ1 => ?_
    refine wr_mz_u8 hMz (by decide) (by fperm hmZ1) fun mZ2 hmZ2 => ?_
    refine wr_mz_u8 hMz (by decide) (by fperm hmZ2) fun mZ3 hmZ3 => ?_
    refine wr_mz_u64 hMz (by decide) (by fperm hmZ3) fun mZ4 hmZ4 => ?_
    refine wr_mz_u8 hMz (by decide) (by fperm hmZ4) fun mZ5 hmZ5 => ?_
    refine wr_mz_u8 hMz (by decide) (by fperm hmZ5) fun mZ6 hmZ6 => ?_
    refine wr_mz_u8 hMz (by decide) (by fperm hmZ6) fun mZ7 hmZ7 => ?_
    refine wr_mz_u8 hMz (by decide) (by fperm hmZ7) fun mZ8 hmZ8 => ?_
    rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
    exact hFinish retBv mZ8 (by fperm hmZ8)
  rw [wpRoInd.eq_def]; dsimp only
  intro ⟨J_lp, ⟨⟩⟩ hJlp
  have hRunLoop : ∀ (fuel iter : Nat) (kCur vCur : List UInt8) (mlL : Mem 64),
      fuel = 32 - iter → iter ≤ 32 → kCur.length = 32 → vCur.length = 32 →
      rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs fuel kCur vCur =
        rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs ecdsaMaxSignIters k2 v2 →
      (region pSeed 129 ⋆ Eq (vCur.At pV) ⋆ Eq (kCur.At pK) ⋆
        region pRs 64 ⋆ BaseF) mlL → mlL.inter ro.mem = ∅ →
      J_lp (BitVec.ofNat 64 iter, ()) mlL := by
    intro fuel; induction fuel with
    | zero =>
      intro iter kCur vCur mlL hfuel hiter hkL hvL hloopEq hmlL _
      have hieq : iter = 32 := by omega
      subst hieq; apply hJlp.1
      iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals,
        Arg.val, lift2, liftCmp, CmpOp.evalBits, i64])
      have hUltF : (BitVec.ofNat 64 32).ult 32#64 = false := by decide
      refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
      rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
      have hnone : rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs
          ecdsaMaxSignIters k2 v2 = none := hloopEq.symm
      have hBack : (region pDig 32 ⋆ region pH1Le 32 ⋆ region pH1Be 32 ⋆
          region pH1_4 32 ⋆ region pV 32 ⋆ region pK 32 ⋆ region pSeed 129 ⋆
          region pRs 64 ⋆ region pDle 32 ⋆
          (fun mo => (0#32 : BitVec 32) = 0#32 ∧
            (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R) mo)) mlL := by
        unfold BaseF at hmlL
        have h1 := sep_subst_eq_l (by fperm hmlL : (Eq m1 ⋆ _) mlL) hm1
        have h2 := eq_At_to_region_sep (n := 32) hh1BeL (by fperm h1 : (Eq (h1Be.At pH1Be) ⋆ _) mlL)
        have h3 := eq_At_to_region_sep (n := 32) (by rw [bytes64_length,
          hh1L]) (by fperm h2 : (Eq ((bytes64 h1Ls).At pH1Le) ⋆ _) mlL)
        have h4 := eq_At_to_region_sep (n := 32) hdigBsL (by fperm h3 : (Eq (digBs.At pDig) ⋆
          _) mlL)
        have h5 := array64_to_region_sep (xs :=
          h1Ls) (by rw [hh1L]) (by decide) (by fperm h4 : (array64 pH1_4 h1Ls ⋆ _) mlL)
        have h6 := eq_At_to_region_sep (n := 32) hvL (by fperm h5 : (Eq (vCur.At pV) ⋆ _) mlL)
        have h7 := eq_At_to_region_sep (n := 32) hkL (by fperm h6 : (Eq (kCur.At pK) ⋆ _) mlL)
        have h8 := sep_mono
          (fun mo (hmo : (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R) mo) =>
            (⟨rfl, hmo⟩ : (0#32 : BitVec 32) = 0#32 ∧ (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆
              R) mo))
          (by fperm h7 : ((region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R) ⋆
            (region pDig 32 ⋆ region pH1Le 32 ⋆ region pH1Be 32 ⋆ region pH1_4 32 ⋆
              region pV 32 ⋆ region pK 32 ⋆ region pSeed 129 ⋆ region pRs 64 ⋆ region pDle 32)) mlL)
        fperm h8
      exact hDoDone 0#32 mlL (by rw [hnone]; exact hBack)
    | succ fuel ihL =>
      intro iter kCur vCur mlL hfuel hiter hkL hvL hloopEq hmlL hmdL
      have hilt : iter < 32 := by omega
      apply hJlp.1
      iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals,
        Arg.val, lift2, liftCmp, CmpOp.evalBits, i64])
      have hUlt : (BitVec.ofNat 64 iter).ult 32#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : iter < 2 ^ 64),
          show (32#64 : BitVec 64).toNat = 32 from rfl, decide_eq_true_eq]; exact hilt
      refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
      -- 1. `vNext = hmac(kCur, vCur)`
      let vNext := HmacHkdf.hmacSha256 kCur vCur
      have hmlLVreg : (region pV 32 ⋆ (region pSeed 129 ⋆ Eq (kCur.At pK) ⋆
          region pRs 64 ⋆ BaseF)) mlL := eq_At_to_region_sep (n := 32) hvL (by fperm hmlL)
      obtain ⟨_, _, cV, pV', eV⟩ := sha256_hmac_step (X' := X9) hHmac (pDst := pV) (pKey := pK)
        (pMsg := pV) (kBs := kCur) (mBs := vCur) (n := 32) hkL hvL (by decide) (by decide)
        hmlLVreg ⟨region pSeed 129 ⋆ Eq (vCur.At pV) ⋆ region pRs 64 ⋆ BaseF, by fperm hmlL⟩
        (fun _ => ⟨region pSeed 129 ⋆ Eq (kCur.At pK) ⋆ region pRs 64 ⋆ BaseF, by fperm hmlL⟩) hmdL
      refine sh_ptrU8_0 (sh_ptrU8_0 (sh_ptrU8_0 (sh_call cV (fun ⟨⟩ mL1 hL1' => ?_) eV)))
      obtain ⟨hmL1, hdL1⟩ := pV' () mL1 hL1'
      -- 2. `bssl_ecdsa_sign_p256_fixed_nonce(privPtr, pDig, pV, pRs)`
      obtain ⟨mL1F, hmL1FEq, hmL1FP⟩ := sep_exists_split (by fperm hmL1 : (_ ⋆ region pRs 64) mL1)
      obtain ⟨bsRs0, hbsRs0L, hmL1At⟩ := sep_region_to_bytes (by fperm hmL1FEq : (region pRs 64 ⋆
        Eq mL1F) mL1)
      have hprivL1 : EcdsaRamReadable mL1 privPtr privBs := by
        unfold BaseF at hmL1
        obtain ⟨Rm, hRm⟩ := hprivR1
        exact ⟨Rm ⋆ _, by have h := sep_subst_eq_l (by fperm hmL1 : (Eq m1 ⋆ _) mL1) hRm; fperm h⟩
      have hdigL1 : EcdsaRamReadable mL1 pDig digBs := by
        unfold BaseF at hmL1; exact ⟨_, by fperm hmL1⟩
      have hvL1 : EcdsaRamReadable mL1 pV vNext := ⟨_, by fperm hmL1⟩
      have hSignPre : bsslEcdsaSignP256FixedNonceSpec ro (privPtr, pDig, pV, pRs, ()) mL1
          (fun r mL2 =>
            match ecdsaP256SignFixedWithNonce privBs digBs vNext with
            | some rs64 => r.1 = 1#32 ∧ (Eq (rs64.At pRs) ⋆ Eq mL1F) mL2 ∧ mL2.inter ro.mem = ∅
            | none => r.1 = 0#32 ∧ (Eq ((List.replicate 64 0).At pRs) ⋆ Eq mL1F) mL2 ∧
                mL2.inter ro.mem = ∅) X9 := by
        unfold bsslEcdsaSignP256FixedNonceSpec; dsimp only
        rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                             · exact hpNe h
                             · exact hpDigNe h
                             · exact hpVNe h
                             · exact hpRsNe h)]
        refine ⟨hRo, hdL1, privBs, digBs, vNext, Eq mL1F, hprivL, hdigBsL,
          hmacSha256_length _ _, by fperm hmL1FEq, hprivL1, hdigL1, hvL1, ?_⟩
        cases hsf : ecdsaP256SignFixedWithNonce privBs digBs vNext with
        | some rs64 =>
          intro mL2 hmL2
          exact ⟨rfl, hmL2, sep_inter_empty_replace (by rw [hbsRs0L, sign_fixed_some_len64 hsf])
            hdL1 hmL1At hmL2⟩
        | none =>
          intro mL2 hmL2
          exact ⟨rfl, hmL2, sep_inter_empty_replace (by rw [hbsRs0L, List.length_replicate])
            hdL1 hmL1At hmL2⟩
      refine sh_ptrU8_0 (sh_ptrU8_0 (sh_ptrU8_0
        (sh_call (hSignF _ _ _ _ hSignPre) (fun ⟨okF, ⟨⟩⟩ mL2 hmL2 => ?_) (fun _ _ _ _ hx => hx))))
      iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
        lift2, liftCmp, CmpOp.evalBits, i32])
      cases hsf : ecdsaP256SignFixedWithNonce privBs digBs vNext with
      | some rs64 =>
        rw [hsf] at hmL2; rcases hmL2 with ⟨rfl, hmL2, _⟩
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
          Arg.val, lift1, lift2, i32, i64])
        rw [hse0, BitVec.add_zero]
        obtain ⟨derBs, hderEq, hderLe⟩ := sign_fixed_some_der_some hsf
        have hloopRes : rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs
            ecdsaMaxSignIters k2 v2 = some derBs := by
          rw [← hloopEq]; unfold rfc6979P256SignLoop; dsimp only
          change (match ecdsaP256SignFixedWithNonce privBs digBs vNext with
            | some rs => ecdsaDerEncodeSig rs
            | none => _) = some derBs
          rw [hsf]; exact hderEq
        have hmL2U := sep_subst_eq_l (by fperm hmL2 : (Eq mL1F ⋆ Eq (rs64.At pRs)) mL2) hmL1FP
        have hmL2Enc : (region outDerPtr 72 ⋆ region outLenPtr 8 ⋆
            (Eq (rs64.At pRs) ⋆ region pSeed 129 ⋆ Eq (vNext.At pV) ⋆
              Eq (kCur.At pK) ⋆ Eq (h1Be.At pH1Be) ⋆
              Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq (digBs.At pDig) ⋆
              array64 pH1_4 h1Ls ⋆ region pDle 32 ⋆ R)) mL2 := by
          unfold BaseF at hmL2U
          have h1 := sep_subst_eq_l (by fperm hmL2U : (Eq m1 ⋆ _) mL2) hm1
          have h2 := sep_mono (fun _ h => cell_to_region (b := 8)
            (by simpa only [cell64_eq_cell] using h))
            (by fperm h1 : (cell64 outLenPtr 0#64 ⋆ _) mL2)
          fperm h2
        have hEncPre : bsslEcdsaSigDerEncodeSpec (pRs, outDerPtr, 72#64, outLenPtr, ()) mL2
            (fun r mL3 => r.1 = 1#32 ∧
              (Eq (derBs.At outDerPtr) ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆
                Eq (rs64.At pRs) ⋆ region pSeed 129 ⋆ Eq (vNext.At pV) ⋆
                Eq (kCur.At pK) ⋆ Eq (h1Be.At pH1Be) ⋆
                Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq (digBs.At pDig) ⋆
                array64 pH1_4 h1Ls ⋆ region pDle 32 ⋆ R) mL3) X9 := by
          unfold bsslEcdsaSigDerEncodeSpec; dsimp only
          rw [ite_eq_right hol0, ite_eq_right (by
            intro h; rcases h with h | h
            · exact hpRsNe h
            · exact hoNe h)]
          let FEncTail : Mem 64 → Prop :=
            region pSeed 129 ⋆ Eq (vNext.At pV) ⋆ Eq (kCur.At pK) ⋆ Eq (h1Be.At pH1Be) ⋆
              Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq (digBs.At pDig) ⋆ array64 pH1_4 h1Ls ⋆
              region pDle 32 ⋆ R
          refine ⟨rs64, Eq (rs64.At pRs) ⋆ FEncTail, sign_fixed_some_len64 hsf,
            by rw [show (72#64 : BitVec 64).toNat = 72 from rfl]; unfold FEncTail; fperm hmL2Enc,
            fun mr hmr => ⟨FEncTail, hmr⟩, ?_⟩
          rw [hderEq]; dsimp only
          rw [show (72#64 : BitVec 64).toNat = 72 from rfl, ite_eq_left hderLe]
          intro mL3 hmL3; unfold FEncTail at hmL3; exact ⟨rfl, by fperm hmL3⟩
        refine ⟨_, _, hDerE _ _ _ _ hEncPre, fun ⟨retE, ⟨⟩⟩ mL3 ⟨hretE, hmL3⟩ => ?_,
          fun _ _ _ _ hx => hx⟩
        subst hretE; rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
        have hmL3Done : (region pDig 32 ⋆ region pH1Le 32 ⋆ region pH1Be 32 ⋆
            region pH1_4 32 ⋆ region pV 32 ⋆ region pK 32 ⋆ region pSeed 129 ⋆
            region pRs 64 ⋆ region pDle 32 ⋆
            (fun mo => (1#32 : BitVec 32) = 1#32 ∧
              (Eq (derBs.At outDerPtr) ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) mo)) mL3 := by
          have h1 := eq_At_to_region_sep (n :=
            64) (sign_fixed_some_len64 hsf) (by fperm hmL3 : (Eq (rs64.At pRs) ⋆ _) mL3)
          have h2 := eq_At_to_region_sep (n :=
            32) (hmacSha256_length _ _) (by fperm h1 : (Eq (vNext.At pV) ⋆ _) mL3)
          have h3 := eq_At_to_region_sep (n := 32) hkL (by fperm h2 : (Eq (kCur.At pK) ⋆ _) mL3)
          have h4 := eq_At_to_region_sep (n := 32) hh1BeL (by fperm h3 : (Eq (h1Be.At pH1Be) ⋆
            _) mL3)
          have h5 := eq_At_to_region_sep (n := 32) (by rw [bytes64_length,
            hh1L]) (by fperm h4 : (Eq ((bytes64 h1Ls).At pH1Le) ⋆ _) mL3)
          have h6 := eq_At_to_region_sep (n := 32) hdigBsL (by fperm h5 : (Eq (digBs.At pDig) ⋆
            _) mL3)
          have h7 := array64_to_region_sep (xs :=
            h1Ls) (by rw [hh1L]) (by decide) (by fperm h6 : (array64 pH1_4 h1Ls ⋆ _) mL3)
          have h8 := sep_mono
            (fun mo (hmo : (Eq (derBs.At outDerPtr) ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) mo) =>
              (⟨rfl, hmo⟩ : (1#32 : BitVec 32) = 1#32 ∧ (Eq (derBs.At outDerPtr) ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) mo))
            (by fperm h7 : ((Eq (derBs.At outDerPtr) ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) ⋆
              (region pDig 32 ⋆ region pH1Le 32 ⋆ region pH1Be 32 ⋆ region pH1_4 32 ⋆
                region pV 32 ⋆ region pK 32 ⋆ region pSeed 129 ⋆ region pRs 64 ⋆
                  region pDle 32)) mL3)
          fperm h8
        exact hDoDone 1#32 mL3 (by rw [hloopRes]; exact hmL3Done)
      | none =>
        rw [hsf] at hmL2; rcases hmL2 with ⟨rfl, hmL2, hdL2⟩
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        have hmL2U := sep_subst_eq_l (by fperm hmL2 : (Eq mL1F ⋆
          Eq ((List.replicate 64 0).At pRs)) mL2) hmL1FP
        have hmL2Rs := eq_At_to_region_sep (bs := List.replicate 64 0) (n := 64)
          (by rw [List.length_replicate]) (by fperm hmL2U : (Eq ((List.replicate 64 0).At pRs) ⋆
            _) mL2)
        have hsp33 : region pSeed 129 =
            (region pSeed 32 ⋆ region (pSeed + 32#64) 1 ⋆ region (pSeed + 33#64) 96) := by
          have h1 : region pSeed 129 = (region pSeed 32 ⋆ region (pSeed + 32#64) 97) :=
            region_split (a := pSeed) (n1 := 32) (n2 := 97) (by decide)
          have h2 : region (pSeed + 32#64) 97 =
              (region (pSeed + 32#64) 1 ⋆ region (pSeed + 33#64) 96) := by
            have h := region_split (a := pSeed + 32#64) (n1 := 1) (n2 := 96) (by decide)
            rw [show pSeed + 32#64 + 1#64 = pSeed + 33#64 by bv_omega] at h; exact h
          rw [h1, h2]
          funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
        rw [hsp33] at hmL2Rs
        iterate 5 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
          Arg.val, lift1, lift2, i32, i64])
        simp only [hse0, BitVec.add_zero]
        let FL2 : Mem 64 → Prop :=
          region (pSeed + 32#64) 1 ⋆ region (pSeed + 33#64) 96 ⋆ Eq (vNext.At pV) ⋆
            Eq (kCur.At pK) ⋆ region pRs 64 ⋆ BaseF
        obtain ⟨_, _, cSv, pSv, eSv⟩ := sha256_cpy_step (X' := X9) (pDst := pSeed) (pSrc := pV)
          (srcBs := vNext) (F := FL2) hCpy (n := 32) (hmacSha256_length _ _) (by decide)
          (by unfold FL2; fperm hmL2Rs)
          (fun mr hmr => ⟨region (pSeed + 32#64) 1 ⋆ region (pSeed + 33#64) 96 ⋆ Eq (kCur.At pK) ⋆
            region pRs 64 ⋆ BaseF, by unfold FL2 at hmr; fperm hmr⟩) hdL2
        refine ⟨_, _, cSv, fun ⟨⟩ mL3 hL3' => ?_, eSv⟩
        obtain ⟨hmL3, hdL3⟩ := pSv () mL3 hL3'
        unfold FL2 at hmL3
        iterate 4 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
          Arg.val, lift1, lift2, i8, i32, i64])
        rw [hse32]
        obtain ⟨b0l, hb0lL, hmL3b⟩ := sep_region_to_bytes
          (by fperm hmL3 : (region (pSeed + 32#64) 1 ⋆ (Eq (vNext.At pSeed) ⋆
            region (pSeed + 33#64) 96 ⋆ Eq (vNext.At pV) ⋆ Eq (kCur.At pK) ⋆
            region pRs 64 ⋆ BaseF)) mL3)
        obtain ⟨hs0l, hmL4⟩ := Base.store_byte_off (pSeed + 32#64) b0l 1 0
          (BitVec.setWidth 8 0#32) _ mL3 hb0lL (by decide) (by decide) hmL3b
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs0l hmL4
        have hdL4 := storeMem_inter_eq_empty_of_disjoint (v := BitVec.setWidth 8 0#32) hdL3 hs0l
        have hb0lEq : b0l.set 0 (UInt8.ofNat (BitVec.setWidth 8 0#32).toNat) = [0x00] := by
          rcases b0l with _ | ⟨x, _ | ⟨y, tl⟩⟩
          · cases hb0lL
          · rfl
          · cases hb0lL
        rw [hb0lEq] at hmL4
        refine ⟨hs0l, ?_⟩
        let mL4 := storeMem mL3 i8 (pSeed + 32#64) (BitVec.setWidth 8 0#32)
        have hvNextL : vNext.length = 32 := rfl
        have hmL4Cat : (Eq ((vNext ++ [0x00]).At pSeed) ⋆ region (pSeed + 33#64) 96 ⋆
            Eq (vNext.At pV) ⋆ Eq (kCur.At pK) ⋆ region pRs 64 ⋆ BaseF) mL4 := by
          rw [Mem.At_append_sep _ _ pSeed (by rw [hvNextL]; decide), hvNextL]
          fperm hmL4
        let kNext := HmacHkdf.hmacSha256 kCur (vNext ++ [0x00])
        let vNext2 := HmacHkdf.hmacSha256 kNext vNext
        have hmL4Kreg : (region pK 32 ⋆ (Eq ((vNext ++ [0x00]).At pSeed) ⋆
            region (pSeed + 33#64) 96 ⋆ Eq (vNext.At pV) ⋆ region pRs 64 ⋆ BaseF)) mL4 :=
          eq_At_to_region_sep (n := 32) hkL (by fperm hmL4Cat)
        obtain ⟨_, _, cKn, pKn, eKn⟩ := sha256_hmac_step (X' := X9) hHmac (pDst := pK) (pKey := pK)
          (pMsg := pSeed) (kBs := kCur) (mBs := vNext ++ [0x00]) (n := 33) hkL
          (by simp only [List.length_append, List.length_singleton,
            hvNextL]) (by decide) (by decide) hmL4Kreg
          ⟨Eq ((vNext ++ [0x00]).At pSeed) ⋆ region (pSeed + 33#64) 96 ⋆ Eq (vNext.At pV) ⋆
            region pRs 64 ⋆ BaseF, by fperm hmL4Cat⟩
          (fun _ => ⟨region (pSeed + 33#64) 96 ⋆ Eq (vNext.At pV) ⋆ Eq (kCur.At pK) ⋆
            region pRs 64 ⋆ BaseF, by fperm hmL4Cat⟩) hdL4
        refine sh_ptrU8_0 (sh_ptrU8_0 (sh_ptrU8_0 (sh_call cKn (fun ⟨⟩ mL5 hL5' => ?_) eKn)))
        obtain ⟨hmL5, hdL5⟩ := pKn () mL5 hL5'
        have hmL5Vreg : (region pV 32 ⋆ (Eq (kNext.At pK) ⋆
            Eq ((vNext ++ [0x00]).At pSeed) ⋆ region (pSeed + 33#64) 96 ⋆
            region pRs 64 ⋆ BaseF)) mL5 :=
          eq_At_to_region_sep (n := 32) hvNextL (by fperm hmL5)
        obtain ⟨_, _, cVn, pVn, eVn⟩ := sha256_hmac_step (X' := X9) hHmac (pDst := pV) (pKey := pK)
          (pMsg := pV) (kBs := kNext) (mBs := vNext) (n := 32) (hmacSha256_length _ _)
          hvNextL (by decide) (by decide) hmL5Vreg
          ⟨Eq ((vNext ++ [0x00]).At pSeed) ⋆ region (pSeed + 33#64) 96 ⋆ Eq (vNext.At pV) ⋆
            region pRs 64 ⋆ BaseF, by fperm hmL5⟩
          (fun _ => ⟨Eq (kNext.At pK) ⋆ Eq ((vNext ++ [0x00]).At pSeed) ⋆
            region (pSeed + 33#64) 96 ⋆ region pRs 64 ⋆ BaseF, by fperm hmL5⟩) hdL5
        refine sh_ptrU8_0 (sh_ptrU8_0 (sh_ptrU8_0 (sh_call cVn (fun ⟨⟩ mL6 hL6' => ?_) eVn)))
        obtain ⟨hmL6, hdL6⟩ := pVn () mL6 hL6'
        iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
          i64])
        have hmL6Seed : (region pSeed 129 ⋆ Eq (vNext2.At pV) ⋆ Eq (kNext.At pK) ⋆
            region pRs 64 ⋆ BaseF) mL6 := by
          have h1 := eq_At_to_region_sep (n := 33)
            (by simp only [List.length_append, List.length_singleton, hvNextL])
            (by fperm hmL6 : (Eq ((vNext ++ [0x00]).At pSeed) ⋆ _) mL6)
          have hsp129 : region pSeed 129 = (region pSeed 33 ⋆ region (pSeed + 33#64) 96) :=
            region_split (a := pSeed) (n1 := 33) (n2 := 96) (by decide)
          rw [hsp129]; fperm h1
        have hadd1 : BitVec.ofNat 64 iter + 1#64 = BitVec.ofNat 64 (iter + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : iter < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : iter + 1 < 2 ^ 64)]
        rw [hadd1]
        have hloopNext : rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs fuel kNext vNext2 =
            rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs ecdsaMaxSignIters k2 v2 := by
          rw [← hloopEq]
          have hstep : rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs (fuel + 1) kCur vCur =
              match ecdsaP256SignFixedWithNonce privBs digBs vNext with
              | some rs64 => ecdsaDerEncodeSig rs64
              | none => rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs fuel kNext vNext2 :=
                  rfl
          rw [hstep, hsf]
        exact ihL (iter + 1) kNext vNext2 mL6 (by omega) (by omega)
          (hmacSha256_length _ _) (hmacSha256_length _ _) hloopNext hmL6Seed hdL6
  rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
  exact hRunLoop 32 0 k2 v2 mH4 rfl (by decide) hk2L hv2L rfl hmH4 hdH4

/-! ### Top-Level WP Proof for `bssl_ecdsa_sign_p256_sha256` -/

private theorem ecdsaP256SignDerWithHmac_eq
    (hashFn : List UInt8 → List UInt8) (hmacFn : List UInt8 → List UInt8 → List UInt8)
    (privBs msgBs : List UInt8) (ent? : Option (List UInt8))
    (hprivL : privBs.length = 32) (hdValid : ordScalarValid (ecdsaBeToNat privBs) = true)
    (hentL : ∀ eb, ent? = some eb → eb.length = 32) :
    let digBs := hashFn msgBs
    let h1Be := ecdsaNatToBe32 (digestToScalarP256 digBs)
    let entTail := ent?.getD []
    let v0 := List.replicate 32 (0x01 : UInt8)
    let k0 := List.replicate 32 (0x00 : UInt8)
    let k1 := hmacFn k0 (v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail)
    let v1 := hmacFn k1 v0
    let k2 := hmacFn k1 (v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail)
    let v2 := hmacFn k2 v1
    ecdsaP256SignDerWithHmac hashFn hmacFn privBs msgBs ent? =
      rfc6979P256SignLoop hmacFn privBs digBs ecdsaMaxSignIters k2 v2 := by
  intro digBs h1Be entTail v0 k0 k1 v1 k2 v2
  unfold ecdsaP256SignDerWithHmac
  have h1 : (privBs.length != 32 || !ordScalarValid (ecdsaBeToNat privBs)) = false := by
    simp [hprivL, hdValid]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  cases ent? with
  | none => rfl
  | some eb =>
    have heb := hentL eb rfl
    simp only [heb, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rfl

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_sign_p256_sha256`. -/
public theorem bssl_ecdsa_sign_p256_sha256_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hSVal : Γ.Has "p256_scalar_valid" p256ScalarValidSpec)
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hSha : Γ.Has "ecdsa_sha256_one_shot" ecdsaSha256OneShotSpec)
    (hToU64 : Γ.Has "ecdsa_u8_to_u64x4" (ecdsaU8ToU64x4Spec ro))
    (hRed : Γ.Has "ecdsa_ord_reduce_once" (ecdsaOrdReduceOnceSpec ro))
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro))
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHmac : Γ.Has "ecdsa_hmac_sha256_k32" ecdsaHmacSha256K32Spec)
    (hSignF : Γ.Has "bssl_ecdsa_sign_p256_fixed_nonce" (bsslEcdsaSignP256FixedNonceSpec ro))
    (hDerE : Γ.Has "bssl_ecdsa_sig_der_encode" bsslEcdsaSigDerEncodeSpec) :
    ∀ a m Q X, bsslEcdsaSignP256Sha256Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_sign_p256_sha256_body a m Q X := by
  rintro ⟨privPtr, msgPtr, msgLen, entPtr, outDerPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaSignP256Sha256Spec at hspec; dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_sign_p256_sha256_body
  by_cases hol0 : outLenPtr = 0#64
  · rw [ite_eq_left hol0] at hspec; subst hol0
    refine sh_group1 fun J hJ => sh_cmp (sh_jnz
      (fun ht => by dsimp only [Arg.val, CmpOp.evalBits] at ht; exact absurd ht (by decide))
      fun _ => sh_jump (hJ () m (sh_cmp (sh_jnz ?_ ?_))))
    · intro _; exact sh_ret hspec
    · intro _
      refine sh_cmp (sh_jnz (fun _ => sh_ret hspec) fun _ =>
        sh_cmp (sh_jnz (fun _ => sh_ret hspec) fun hf => by
          dsimp only [Arg.val, CmpOp.evalBits] at hf; exact absurd hf (by decide)))
  · rw [ite_eq_right hol0] at hspec
    have holNe : (outLenPtr != (0 : BitVec 64)) = true := bne_iff_ne.mpr hol0
    by_cases hBad : privPtr = 0#64 ∨ outDerPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64)
    · rw [ite_eq_left hBad] at hspec
      obtain ⟨R, hm0, hQ⟩ := hspec
      obtain ⟨vL0, hmL0⟩ := region_to_cell64 hm0
      obtain ⟨hstL, hm1⟩ := store_cell64 0#64 hmL0
      have hQ1 := hQ _ hm1
      refine sh_group1 fun J hJ => sh_cmp (sh_jnz ?_ (fun hf =>
        absurd (holNe.symm.trans hf) (by decide)))
      intro _
      refine sh_store hstL (sh_jump (hJ () _ (sh_cmp (sh_jnz (fun _ => sh_ret hQ1) fun hp => ?_))))
      have hpNe : privPtr ≠ 0#64 := fun h => by subst h; simp [Arg.val, CmpOp.evalBits] at hp
      refine sh_cmp (sh_jnz (fun _ => sh_ret hQ1) fun ho => ?_)
      have hoNe : outDerPtr ≠ 0#64 := fun h => by subst h; simp [Arg.val, CmpOp.evalBits] at ho
      refine sh_cmp (sh_jnz (fun ht => absurd (beq_iff_eq.mp ht) hol0) fun _ => ?_)
      have hmb : msgLen ≠ 0#64 ∧ msgPtr = 0#64 := by
        rcases hBad with h | h | h
        · exact absurd h hpNe
        · exact absurd h hoNe
        · exact h
      have hpos : (0#64 : BitVec 64).ult msgLen = true := by
        simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
        exact Nat.pos_of_ne_zero fun hz => hmb.1 (BitVec.eq_of_toNat_eq hz)
      refine sh_group1 fun _ _ => sh_cmp (sh_jnz (fun _ =>
        sh_cmp (sh_jnz (fun _ => sh_ret hQ1) fun hf => ?_))
        fun hf => ?_)
      · dsimp only [Arg.val, CmpOp.evalBits] at hf; rw [hmb.2] at hf; exact absurd hf (by decide)
      · dsimp only [Arg.val, CmpOp.evalBits] at hf; exact absurd (hpos.symm.trans hf) (by decide)
    · rw [ite_eq_right hBad] at hspec
      obtain ⟨hRo, hdisj, hres, privBs, msgBs, ent?, R, hprivL, hmsgL, hbits,
        hentIff, hentR, hm0, hprivR, hmsgR, hQ⟩ := hspec
      have hpNe : privPtr ≠ 0#64 := fun h => hBad (Or.inl h)
      have hoNe : outDerPtr ≠ 0#64 := fun h => hBad (Or.inr (Or.inl h))
      have hmBad : ¬(msgLen ≠ 0#64 ∧ msgPtr = 0#64) := fun h => hBad (Or.inr (Or.inr h))
      obtain ⟨vL0, hmL0⟩ := region_to_cell64 (by fperm hm0 :
        (region outLenPtr 8 ⋆ (region outDerPtr 72 ⋆ R)) m)
      obtain ⟨hstL, hm1⟩ := store_cell64 0#64 hmL0
      let m1 := storeMem m i64 outLenPtr 0#64
      have hdisj1 : m1.inter ro.mem = ∅ := storeMem_inter_eq_empty_of_disjoint hdisj hstL
      have hres1 : ecdsaNullReserved ro m1 := by
        rcases hres with h0m | h0ro
        · left
          obtain ⟨mR0, hmR0, _⟩ := sep_exists_split (by fperm hmL0 :
            ((region outDerPtr 72 ⋆ R) ⋆ cell64 outLenPtr vL0) m)
          have h1 := store_cell64 0#64 (by fperm hmR0 : (cell64 outLenPtr vL0 ⋆ Eq mR0) m)
          obtain ⟨a1, b1, hua1, _, ha1, hb1⟩ := sep_iff.mp (array64_to_bytes_sep (xs := [vL0])
            (by show 8 * 1 ≤ 2 ^ 64; decide)
            (by simp [array64]; fperm hmR0 : (array64 outLenPtr [vL0] ⋆ Eq mR0) m))
          obtain ⟨a2, b2, hua2, _, ha2, hb2⟩ := sep_iff.mp (array64_to_bytes_sep (xs := [0#64])
            (by show 8 * 1 ≤ 2 ^ 64; decide)
            (by simp [array64]; fperm h1.2 : (array64 outLenPtr [0#64] ⋆ Eq mR0) m1))
          rw [← hua1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at h0m
          rw [← hua2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          rcases h0m with ha | hb
          · left; rw [← ha1] at ha; rw [← ha2]
            obtain ⟨j, hj, hjEq⟩ := (mem_At_iff _ _ _).mp ha
            exact (mem_At_iff _ _ _).mpr ⟨j, by simp [bytes64_length] at hj ⊢; omega, hjEq⟩
          · exact Or.inr (by rw [← hb2, hb1]; exact hb)
        · exact Or.inr h0ro
      refine sh_group1 fun J0 hJ0 =>
        sh_cmp (sh_jnz (fun _ => sh_store hstL (sh_jump (hJ0 () m1 ?_)))
          (fun hf => absurd (holNe.symm.trans hf) (by decide)))
      refine sh_cmp (sh_jnz (fun ht => absurd (beq_iff_eq.mp ht) hpNe) fun _ =>
        sh_cmp (sh_jnz (fun ht => absurd (beq_iff_eq.mp ht) hoNe) fun _ =>
        sh_cmp (sh_jnz (fun ht => absurd (beq_iff_eq.mp ht) hol0) fun _ =>
        sh_group1 fun J_msg hJmsg => ?_)))
      have hAfterMsgCheck : J_msg () m1 := by
        apply hJmsg () m1
        have hread1 : ∀ {p : BitVec 64} {bs : List UInt8},
            (∀ mr, R mr → EcdsaRamReadable mr p bs) → EcdsaRamReadable m1 p bs := by
          intro p bs h
          obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hm1 :
            (R ⋆ (cell64 outLenPtr 0#64 ⋆ region outDerPtr 72)) m1)
          obtain ⟨R0, hR0⟩ := h mR hmRP
          exact ⟨R0 ⋆ _, by have h1 := sep_subst_eq_l hmREq hR0; fperm h1⟩
        refine wpRoInd_sa_z1 32 3 (H := Eq m1) rfl hdisj1 fun pDle m2 hm2 hd2 dDle hdDle => ?_
        let X1 : XPost := fun g cs xs mo => (X g cs xs ⋆ region pDle 32) mo
        obtain ⟨P1, E1, hC1, hP1, hE1⟩ := ecdsa_be32_swap_step (ro := ro) (X := X1) hSwap hprivL
          (hread1 hprivR) (by rw [sep_emp]; exact hm2 : (region pDle 32 ⋆ emp ⋆ Eq m1) m2) hd2
        refine sh_sext (sh_add (sh_call (P := P1) (E := E1)
          (by dsimp only [vals, Arg.val]
              rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
              exact hC1)
          (fun ⟨⟩ m3 hm3' => ?_) hE1))
        obtain ⟨hm3, hd3⟩ := hP1 () m3 hm3'
        rw [sep_emp] at hm3
        obtain ⟨dLs, hdLsL, _, hdLsV, hm3D⟩ := ecdsa_bytes32_to_array64_val (by simp [hprivL]) hm3
        rw [ecdsa_littleEndian_reverse_eq_beToNat] at hdLsV
        let dNat := ecdsaBeToNat privBs
        refine sh_sext (sh_add (sh_call
          (P := fun r m4 => r.1 = (if ordScalarValid dNat then 1#64 else 0#64) ∧ m4 = m3) (E := X1)
          (by dsimp only [vals, Arg.val]
              rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
              exact hSVal _ _ _ _ ⟨dLs, Eq m1, hdLsL, hm3D, by rw [hdLsV]; exact ⟨rfl, rfl⟩⟩)
          (fun ⟨dOk, ⟨⟩⟩ m4 ⟨hdOk, hm4⟩ => ?_) (fun _ _ _ _ hx => hx)))
        subst hdOk; rw [hm4]
        have hm3At := array64_to_bytes_sep (xs := dLs) (by rw [hdLsL]; decide) hm3D
        have hm3Reg := array64_to_region_sep (xs := dLs) (by rw [hdLsL]) (by decide) hm3D
        refine sh_sext (sh_add (sh_call
          (P := fun _ m4 => (Eq ((List.replicate 32 0).At pDle) ⋆ Eq m1) m4 ∧ m4.inter ro.mem = ∅)
          (E := X1)
          (by dsimp only [vals, Arg.val]
              rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
              exact hMz _ _ _ _ ⟨Eq m1, hm3Reg, fun m4 hm4 => by
                rw [show (32 : BitVec 64).toNat = 32 from rfl] at hm4
                exact ⟨hm4, sep_inter_empty_replace (by rw [bytes64_length, hdLsL,
                  List.length_replicate])
                  hd3 hm3At hm4⟩⟩)
          (fun ⟨⟩ m4 ⟨hm4, hd4⟩ => ?_) (fun _ _ _ _ hx => hx)))
        have hm4Reg : (region pDle 32 ⋆ Eq m1) m4 :=
          eq_At_to_region_sep (bs := List.replicate 32 0) (n :=
            32) (by rw [List.length_replicate]) hm4
        refine sh_cmp (sh_jnz ?_ ?_)
        · intro hbadD
          have hdValid : ordScalarValid dNat = false := by
            dsimp only [Arg.val, CmpOp.evalBits] at hbadD
            cases h : ordScalarValid dNat
            · rfl
            · simp [h] at hbadD
          have hnone : ecdsaP256SignSha256 privBs msgBs ent? = none := by
            unfold ecdsaP256SignSha256 ecdsaP256SignDerWithHmac; simp [hprivL, hdValid, dNat]
          rw [hnone] at hQ
          exact sh_jump (hdDle (0#32, ()) m4 (Eq m1) (by fperm hm4Reg) fun m' hm' => by
            subst hm'; exact sh_ret (hQ m1 (by fperm hm1)))
        · intro hgoodD
          have hdValid : ordScalarValid dNat = true := by
            dsimp only [Arg.val, CmpOp.evalBits] at hgoodD
            cases h : ordScalarValid dNat
            · simp [h] at hgoodD
            · rfl
          refine wpRoInd_sa_z1 32 3 hm4Reg hd4 fun pDig m5 hm5 hd5 dDig hdDig => ?_
          refine wpRoInd_sa_z1 32 3 hm5 hd5 fun pH1Le m6 hm6 hd6 dH1Le hdH1Le => ?_
          refine wpRoInd_sa_z1 32 3 hm6 hd6 fun pH1Be m7 hm7 hd7 dH1Be hdH1Be => ?_
          refine wpRoInd_sa_z8 32 3 hm7 hd7 fun pH1_4 m8 hm8 hd8 dH1_4 hdH1_4 => ?_
          have hSaNe0 : ∀ {p : BitVec 64} {n : Nat} {A : Mem 64 → Prop} {mx : Mem 64},
              0 < n → (region p n ⋆ (A ⋆ Eq m1)) mx → mx.inter ro.mem = ∅ → p ≠ 0#64 := by
            intro p n A mx hn hmx hdmx hp0; subst hp0
            obtain ⟨bs, hbsL, hAt⟩ := sep_region_to_bytes hmx
            obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hAt
            have h0l : (0#64 : BitVec 64) ∈ ml := by
              rw [← hml]; exact (mem_At_iff bs 0#64 0#64).mpr ⟨0, by omega, by simp⟩
            rcases hres1 with h0m1 | h0ro
            · obtain ⟨_, _, hu2, _, _, hb2⟩ := sep_iff.mp hmr
              have h0r : (0#64 : BitVec 64) ∈ mr := by
                rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
                exact Or.inr (hb2 ▸ h0m1)
              have hnone : (ml.inter mr)[0#64]? = none := by rw [hd]; simp
              simp [Std.ExtHashMap.getElem?_inter, h0r] at hnone; exact hnone h0l
            · have h0x : (0#64 : BitVec 64) ∈ mx := by
                rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h0l
              have hnone : (mx.inter ro.mem)[0#64]? = none := by rw [hdmx]; simp
              simp [Std.ExtHashMap.getElem?_inter, h0ro] at hnone; exact hnone h0x
          have hpDigNe' : pDig ≠ 0#64 := hSaNe0 (n := 32) (by decide) (by fperm hm8) hd8
          refine sign_sha256_digest_h1 hSwap hSha hToU64 hRed hToU8 hRo hmsgL hbits
            (fun hne => hread1 (hmsgR hne)) (by fperm hm8) hd8 fun h1Ls m14 hh1L hh1V hm14 hd14 =>
              ?_
          let digBs := Sha256.sha256Digest msgBs
          let h1Be := ecdsaNatToBe32 (digestToScalarP256 digBs)
          have hh1BeL : h1Be.length = 32 := ecdsaNatToBe32_length _
          refine wpRoInd_sa_z1 32 3 hm14 hd14 fun pV m15 hm15 hd15 dV hdV => ?_
          refine wpRoInd_sa_z1 32 3 hm15 hd15 fun pK m16 hm16 hd16 dK hdK => ?_
          refine wpRoInd_sa_z1_tail1 15 hm16 hd16 fun pSeed m17 hm17 hd17 dSeed hdSeed => ?_
          refine wpRoInd_sa_z1 64 7 hm17 hd17 fun pRs m18 hm18 hd18 dRs hdRs => ?_
          have hpVNe : pV ≠ 0#64 := hSaNe0 (n := 32) (by decide) (by fperm hm18) hd18
          have hpRsNe : pRs ≠ 0#64 := hSaNe0 (n := 64) (by decide) (by fperm hm18) hd18
          let BaseF : Mem 64 → Prop :=
            Eq (h1Be.At pH1Be) ⋆ Eq ((bytes64 h1Ls).At pH1Le) ⋆ Eq (digBs.At pDig) ⋆
              array64 pH1_4 h1Ls ⋆ region pDle 32 ⋆ Eq m1
          have hprivBase : ∀ mr, BaseF mr → EcdsaRamReadable mr privPtr privBs := fun mr hmr => by
            unfold BaseF at hmr; obtain ⟨Rm, hRm⟩ := hread1 hprivR
            exact ⟨Rm ⋆ _, by have h := sep_subst_eq_l (by fperm hmr : (Eq m1 ⋆ _) mr) hRm; fperm h⟩
          have hh1BeBase : ∀ mr, BaseF mr → EcdsaRamReadable mr pH1Be h1Be := fun mr hmr => by
            unfold BaseF at hmr; exact ⟨_, by fperm hmr⟩
          have hentBase : ∀ eb, ent? = some eb →
              eb.length = 32 ∧ ∀ mr, BaseF mr → EcdsaRamReadable mr entPtr eb := by
            intro eb heb
            rw [heb] at hentR
            exact ⟨hentR.1, fun mr hmr => by
              unfold BaseF at hmr; obtain ⟨Rm, hRm⟩ := hread1 hentR.2
              exact ⟨Rm ⋆ _, by
                have h := sep_subst_eq_l (by fperm hmr : (Eq m1 ⋆ _) mr) hRm
                fperm h⟩⟩
          refine sign_sha256_seed_init hCpy hHmac hprivL hh1BeL hentIff hprivBase hh1BeBase hentBase
            (by unfold BaseF; fperm hm18) hd18 fun mH4 hmH4 hdH4 => ?_
          let entTail : List UInt8 := ent?.getD []
          let v0 := List.replicate 32 (0x01 : UInt8)
          let k0 := List.replicate 32 (0x00 : UInt8)
          let k1 := HmacHkdf.hmacSha256 k0 (v0 ++ [0x00] ++ privBs ++ h1Be ++ entTail)
          let v1 := HmacHkdf.hmacSha256 k1 v0
          let k2 := HmacHkdf.hmacSha256 k1 (v1 ++ [0x01] ++ privBs ++ h1Be ++ entTail)
          let v2 := HmacHkdf.hmacSha256 k2 v1
          have hLoopEq : ecdsaP256SignSha256 privBs msgBs ent? =
              rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs ecdsaMaxSignIters k2 v2 :=
            ecdsaP256SignDerWithHmac_eq Sha256.sha256Digest HmacHkdf.hmacSha256 privBs msgBs ent?
              hprivL hdValid fun eb heb => (hentBase eb heb).1
          rw [hLoopEq] at hQ
          refine sign_sha256_retry_loop hMz hCpy hHmac hSignF hDerE hRo hpNe hoNe hol0
            hpDigNe' hpVNe hpRsNe hprivL rfl hh1BeL hh1L (hmacSha256_length _ _)
            (hmacSha256_length _ _) (by fperm hm1) (hread1 hprivR) hmH4 hdH4
            fun retBv mZ8 hmZ8 => ?_
          obtain ⟨OutP, hOutP⟩ : ∃ P : Mem 64 → Prop, P =
              (match rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs ecdsaMaxSignIters k2 v2
                with
              | some derBs => fun mo => retBv = 1#32 ∧
                (Eq (derBs.At outDerPtr) ⋆
                  region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) mo
              | none => fun mo => retBv = 0#32 ∧
                (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R) mo) := ⟨_, rfl⟩
          rw [← hOutP] at hmZ8
          exact hdRs (retBv, ()) mZ8
            (region pSeed 129 ⋆ region pK 32 ⋆ region pV 32 ⋆ region pH1_4 32 ⋆
              region pH1Be 32 ⋆ region pH1Le 32 ⋆ region pDig 32 ⋆ region pDle 32 ⋆ OutP)
            (by fperm hmZ8) fun mA hmA =>
            sh_jump (hdSeed (retBv, ()) mA
              (region pK 32 ⋆ region pV 32 ⋆ region pH1_4 32 ⋆ region pH1Be 32 ⋆
                region pH1Le 32 ⋆ region pDig 32 ⋆ region pDle 32 ⋆ OutP)
              (by fperm hmA) fun mB hmB =>
              sh_jump (hdK (retBv, ()) mB
                (region pV 32 ⋆ region pH1_4 32 ⋆ region pH1Be 32 ⋆
                  region pH1Le 32 ⋆ region pDig 32 ⋆ region pDle 32 ⋆ OutP)
                (by fperm hmB) fun mC hmC =>
                sh_jump (hdV (retBv, ()) mC
                  (region pH1_4 32 ⋆ region pH1Be 32 ⋆
                    region pH1Le 32 ⋆ region pDig 32 ⋆ region pDle 32 ⋆ OutP)
                  (by fperm hmC) fun mD hmD =>
                  sh_jump (hdH1_4 (retBv, ()) mD
                    (region pH1Be 32 ⋆ region pH1Le 32 ⋆ region pDig 32 ⋆ region pDle 32 ⋆ OutP)
                    (by fperm hmD) fun mE hmE =>
                    sh_jump (hdH1Be (retBv, ()) mE
                      (region pH1Le 32 ⋆ region pDig 32 ⋆ region pDle 32 ⋆ OutP)
                      (by fperm hmE) fun mF hmF =>
                      sh_jump (hdH1Le (retBv, ()) mF
                        (region pDig 32 ⋆ region pDle 32 ⋆ OutP)
                        (by fperm hmF) fun mG hmG =>
                        sh_jump (hdDig (retBv, ()) mG
                          (region pDle 32 ⋆ OutP)
                          (by fperm hmG) fun mH hmH =>
                          sh_jump (hdDle (retBv, ()) mH OutP
                            (by fperm hmH) fun mOut hmOut =>
                            sh_ret (by
                              rw [hOutP] at hmOut
                              cases hr : rfc6979P256SignLoop HmacHkdf.hmacSha256 privBs digBs
                                ecdsaMaxSignIters k2 v2 with
                              | some derBs =>
                                rw [hr] at hmOut hQ; rcases hmOut with ⟨rfl, hmOut⟩
                                exact hQ mOut hmOut
                              | none =>
                                rw [hr] at hmOut hQ; rcases hmOut with ⟨rfl, hmOut⟩
                                exact hQ mOut hmOut)))))))))
      refine sh_cmp (sh_jnz ?_ (fun _ => sh_jump hAfterMsgCheck))
      intro hpos
      have hmlNe : msgLen ≠ 0#64 := fun h => by subst h; simp [Arg.val, CmpOp.evalBits] at hpos
      have hmpNe : msgPtr ≠ 0#64 := fun h => hmBad ⟨hmlNe, h⟩
      exact sh_cmp (sh_jnz (fun ht => absurd (beq_iff_eq.mp ht) hmpNe) (fun _ =>
        sh_jump hAfterMsgCheck))

#assert_std3 bssl_ecdsa_sign_p256_sha256_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
