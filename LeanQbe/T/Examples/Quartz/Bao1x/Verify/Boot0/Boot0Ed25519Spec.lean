/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
import LeanQbe.T.OpsLemmas

/-!
# RFC 8032 Ed25519 / Ed25519ph Spec, Burned-in Root Keys, `.rodata` Constants & Vectors
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Spec`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom cryptographic specification and
binary-constant verification directly on the pinned `93,296`-byte Baochip-1x `bao1x-boot0.img`
(`v0.10.0`, commit `5397e1b4`, load address `0x6000_0000`):

1. **RFC 8032 Ed25519 / Ed25519ph Specification & `Boot0Specs.SigCheckOracle` Instantiation:**
   `ed25519phVerifySpec`, `ed25519phVerifyStrictSpec`, `ed25519VerifyStrictSpec`,
   `rfc8032Ed25519phOracle`, `rfc8032Ed25519phStrictOracle`, refinement theorems, and
   negative security theorems (small-order key/R rejection and non-canonical `S ≥ L` rejection).
2. **All 4 Burned-in Root-of-Trust Public Keys Verified (`bao1xBoot0_pubkeys_valid_ed25519`):**
   Every one of `bao1xBoot0Pubkeys 0..3` (`bao1`, `bao2`, `beta`, `dev `) decodes canonically
   via `Ed25519.edPointDecode` onto `-x^2 + y^2 ≡ 1 + d x^2 y^2 (mod 2^255 - 19)`, round-trips
   under `edPointEncode`, is non-small-order (`[8]A ≠ Id`), and satisfies
   `rfc8032Ed25519phStrictOracle.validPubkey`.
3. **Exact Cryptographic `.rodata` Constants Verified (`bao1xBoot0_ed25519_rodata_exact`):**
   Verifies `"SigEd25519 no Ed25519 collisions"` (`0x14624`), `ONE`, `EDWARDS_D`, `EDWARDS_D2`,
   `SQRT_M1`, all 4 coordinates of `ED25519_BASEPOINT_POINT = edPointBase`, `BASEPOINT_ORDER = edL`,
   Montgomery `R = 2^261 mod edL`, and `RR = 2^522 mod edL` directly on `bao1x-boot0.img`.
4. **RFC 8032 §7.3 Ed25519ph & `bao1x-boot0.img` Self-Signature Vector Verification:**
   Kernel-verified decoding, non-small-order checks, canonical `S < edL`, and exact
   `Sha512.Spec.sha512` / `Sha256.sha256Digest` challenge derivations for both the official
   RFC 8032 §7.3 `"abc"` Ed25519ph vector and `bao1x-boot0.img`'s FIDO2 production
   self-signature under burned-in slot `0` (`"bao1"`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha256

@[expose] public section

/-! ## 1. RFC 8032 Ed25519 / Ed25519ph Mathematical Specification & `SigCheckOracle` -/

def bv256ToLEBytes (v : BitVec 256) : List UInt8 :=
  natToLEBytes 32 v.toNat

def bv512ToLEBytes (v : BitVec 512) : List UInt8 :=
  natToLEBytes 64 v.toNat

def edPointMul8 (P : ExtPoint) : ExtPoint :=
  edPointDouble (edPointDouble (edPointDouble P))

def edPointEquivB (P Q : ExtPoint) : Bool :=
  ((P.X * Q.Z) % p25519 == (Q.X * P.Z) % p25519) &&
  ((P.Y * Q.Z) % p25519 == (Q.Y * P.Z) % p25519)

theorem edPointEquivB_iff (P Q : ExtPoint) :
    edPointEquivB P Q = true ↔ P.Equiv Q := by
  unfold edPointEquivB ExtPoint.Equiv
  simp [Bool.and_eq_true, beq_iff_eq]

def edIsSmallOrder (P : ExtPoint) : Prop :=
  (edPointMul8 P).Equiv edPointNeutral

def edIsSmallOrderB (P : ExtPoint) : Bool :=
  edPointEquivB (edPointMul8 P) edPointNeutral

theorem edIsSmallOrderB_iff (P : ExtPoint) :
    edIsSmallOrderB P = true ↔ edIsSmallOrder P :=
  edPointEquivB_iff (edPointMul8 P) edPointNeutral

def edIsTorsionFree (P : ExtPoint) : Prop :=
  (edScalarmult edL P).Equiv edPointNeutral

def ed25519phDomStr : List UInt8 :=
  [ 0x53, 0x69, 0x67, 0x45, 0x64, 0x32, 0x35, 0x35,
    0x31, 0x39, 0x20, 0x6e, 0x6f, 0x20, 0x45, 0x64,
    0x32, 0x35, 0x35, 0x31, 0x39, 0x20, 0x63, 0x6f,
    0x6c, 0x6c, 0x69, 0x73, 0x69, 0x6f, 0x6e, 0x73 ]

def ed25519phDom2 (phflag : UInt8) (ctx : List UInt8) : List UInt8 :=
  ed25519phDomStr ++ [phflag, UInt8.ofNat ctx.length] ++ ctx

def ed25519VerifyCore (strict : Bool)
    (pkBytes sigBytes domPrefix payload : List UInt8) : Prop :=
  pkBytes.length = 32 ∧
  sigBytes.length = 64 ∧
  ∃ A R : ExtPoint,
    edPointDecode pkBytes = some A ∧
    edPointDecode (sigBytes.take 32) = some R ∧
    (strict = true → ¬ edIsSmallOrder A ∧ ¬ edIsSmallOrder R) ∧
    let S := leBytesToNat (sigBytes.drop 32)
    S < edL ∧
    let h := leBytesToNat (sha512 (domPrefix ++ sigBytes.take 32 ++ pkBytes ++ payload)) % edL
    (edPointMul8 (edScalarmult S edPointBase)).Equiv
      (edPointAdd (edPointMul8 R) (edPointMul8 (edScalarmult h A)))

def ed25519phVerifySpec (pkBytes sigBytes ctx msg : List UInt8) : Prop :=
  ctx.length ≤ 255 ∧
  ed25519VerifyCore false pkBytes sigBytes (ed25519phDom2 1 ctx) (sha512 msg)

def ed25519phVerifyStrictSpec (pkBytes sigBytes ctx msg : List UInt8) : Prop :=
  ctx.length ≤ 255 ∧
  ed25519VerifyCore true pkBytes sigBytes (ed25519phDom2 1 ctx) (sha512 msg)

def ed25519VerifyStrictSpec (pkBytes sigBytes msg : List UInt8) : Prop :=
  ed25519VerifyCore true pkBytes sigBytes [] msg

theorem ed25519phVerifyStrictSpec_implies_verify
    {pkBytes sigBytes ctx msg : List UInt8}
    (h : ed25519phVerifyStrictSpec pkBytes sigBytes ctx msg) :
    ed25519phVerifySpec pkBytes sigBytes ctx msg := by
  rcases h with ⟨hCtx, hPk, hSig, A, R, hA, hR, _, hS, hEq⟩
  exact ⟨hCtx, hPk, hSig, A, R, hA, hR, fun hc => Bool.noConfusion hc, hS, hEq⟩

def rfc8032Ed25519phOracle : SigCheckOracle where
  validPubkey pk :=
    ∃ A : ExtPoint, edPointDecode (bv256ToLEBytes pk) = some A
  sigAccepted pk sig imgBase signedLen aadLen dmem :=
    ∃ payload : List UInt8,
      payload.length = signedLen.toNat ∧
      MemReadsBytes dmem (imgBase + BitVec.ofNat 32 UNSIGNED_LEN) payload ∧
      if aadLen = 0#32 then
        ed25519phVerifySpec (bv256ToLEBytes pk) (bv512ToLEBytes sig) [] payload
      else
        aadLen.toNat ≤ 60 ∧
        ∃ aad : List UInt8,
          aad.length = aadLen.toNat ∧
          MemReadsBytes dmem (imgBase + 0x48#32) aad ∧
          ed25519VerifyStrictSpec (bv256ToLEBytes pk) (bv512ToLEBytes sig)
            (aad ++ sha256Digest (sha512 payload))

def rfc8032Ed25519phStrictOracle : SigCheckOracle where
  validPubkey pk :=
    ∃ A : ExtPoint, edPointDecode (bv256ToLEBytes pk) = some A ∧ ¬ edIsSmallOrder A
  sigAccepted pk sig imgBase signedLen aadLen dmem :=
    ∃ payload : List UInt8,
      payload.length = signedLen.toNat ∧
      MemReadsBytes dmem (imgBase + BitVec.ofNat 32 UNSIGNED_LEN) payload ∧
      if aadLen = 0#32 then
        ed25519phVerifyStrictSpec (bv256ToLEBytes pk) (bv512ToLEBytes sig) [] payload
      else
        aadLen.toNat ≤ 60 ∧
        ∃ aad : List UInt8,
          aad.length = aadLen.toNat ∧
          MemReadsBytes dmem (imgBase + 0x48#32) aad ∧
          ed25519VerifyStrictSpec (bv256ToLEBytes pk) (bv512ToLEBytes sig)
            (aad ++ sha256Digest (sha512 payload))

theorem rfc8032Ed25519phStrictOracle_refines_validPubkey (pk : BitVec 256)
    (h : rfc8032Ed25519phStrictOracle.validPubkey pk) :
    rfc8032Ed25519phOracle.validPubkey pk :=
  let ⟨A, hA, _⟩ := h; ⟨A, hA⟩

theorem rfc8032StrictOracle_refines_sig
    (pk : BitVec 256) (sig : BitVec 512) (imgBase signedLen aadLen : BitVec 32)
    (dmem : Mem 32)
    (h : rfc8032Ed25519phStrictOracle.sigAccepted pk sig imgBase signedLen aadLen dmem) :
    rfc8032Ed25519phOracle.sigAccepted pk sig imgBase signedLen aadLen dmem := by
  rcases h with ⟨payload, hLen, hMem, hBody⟩
  refine ⟨payload, hLen, hMem, ?_⟩
  by_cases ha : aadLen = 0#32
  · simp only [ha, ↓reduceIte] at hBody ⊢
    exact ed25519phVerifyStrictSpec_implies_verify hBody
  · simp only [ha, ↓reduceIte] at hBody ⊢
    exact hBody

/-- **Negative Security Property 1 (Non-Canonical Scalar Rejection):**
Any malleable signature whose upper 32 bytes decode to `S ≥ edL` is unconditionally
rejected by `rfc8032Ed25519phOracle` (and therefore by `rfc8032Ed25519phStrictOracle`),
regardless of `pk`, `aadLen`, `imgBase`, or memory contents. -/
theorem rfc8032Oracle_rejects_noncanonical_S
    (pk : BitVec 256) (sig : BitVec 512) (imgBase signedLen aadLen : BitVec 32)
    (dmem : Mem 32)
    (hS : edL ≤ leBytesToNat ((bv512ToLEBytes sig).drop 32)) :
    ¬ rfc8032Ed25519phOracle.sigAccepted pk sig imgBase signedLen aadLen dmem := by
  rintro ⟨payload, _, _, hBody⟩
  by_cases ha : aadLen = 0#32
  · simp only [ha, ↓reduceIte] at hBody
    rcases hBody with ⟨_, _, _, _, _, _, _, _, hSLt, _⟩
    exact Nat.not_lt.mpr hS hSLt
  · simp only [ha, ↓reduceIte] at hBody
    rcases hBody with ⟨_, aad, _, _, _, _, _, _, _, _, _, hSLt, _⟩
    exact Nat.not_lt.mpr hS hSLt

/-- **Negative Security Property 2 (Small-Order Public Key Rejection):**
Any public key decoding to a small-order torsion point (`[8]A ≡ Id`) is unconditionally
rejected by `rfc8032Ed25519phStrictOracle.validPubkey`. -/
theorem rfc8032StrictOracle_rejects_small_pk
    (pk : BitVec 256) (A : ExtPoint)
    (hDec : edPointDecode (bv256ToLEBytes pk) = some A)
    (hSmall : edIsSmallOrder A) :
    ¬ rfc8032Ed25519phStrictOracle.validPubkey pk := by
  rintro ⟨A', hDec', hNS⟩
  rw [hDec] at hDec'; injection hDec' with hEq; subst hEq
  exact hNS hSmall

/-- **Negative Security Property 3 (Small-Order Nonce `R` Rejection):**
Any signature whose `R` component decodes to a small-order torsion point (`[8]R ≡ Id`)
is unconditionally rejected by `rfc8032Ed25519phStrictOracle.sigAccepted`. -/
theorem rfc8032StrictOracle_rejects_small_R
    (pk : BitVec 256) (sig : BitVec 512) (imgBase signedLen aadLen : BitVec 32)
    (dmem : Mem 32) (R : ExtPoint)
    (hDecR : edPointDecode ((bv512ToLEBytes sig).take 32) = some R)
    (hSmall : edIsSmallOrder R) :
    ¬ rfc8032Ed25519phStrictOracle.sigAccepted pk sig imgBase signedLen aadLen dmem := by
  rintro ⟨payload, _, _, hBody⟩
  by_cases ha : aadLen = 0#32
  · simp only [ha, ↓reduceIte] at hBody
    rcases hBody with ⟨_, _, _, _, R', _, hR', hStrict, _, _⟩
    rw [hDecR] at hR'; injection hR' with hEq; subst hEq
    exact (hStrict rfl).2 hSmall
  · simp only [ha, ↓reduceIte] at hBody
    rcases hBody with ⟨_, aad, _, _, _, _, _, R', _, hR', hStrict, _, _⟩
    rw [hDecR] at hR'; injection hR' with hEq; subst hEq
    exact (hStrict rfl).2 hSmall

/-! ## 2. Linear-Time Bounded-Depth Kernel Evaluators & All 4 Burned-in Public Keys -/

private def fePowOnesStep (z : Nat) : Nat → Nat → Nat
  | 0, acc => acc % p25519
  | n + 1, acc => fePowOnesStep z n ((acc ^ 2 % p25519 * z) % p25519)

private theorem mod_mul_pow_step (a b e p : Nat) :
    ((a ^ 2 % p * b) % p) ^ e % p = (a ^ (2 * e) * b ^ e) % p := by
  calc ((a ^ 2 % p * b) % p) ^ e % p
      = (a ^ 2 % p * b) ^ e % p := by rw [← Nat.pow_mod]
    _ = ((a ^ 2 % p) ^ e * b ^ e) % p := by rw [Nat.mul_pow]
    _ = (((a ^ 2 % p) ^ e % p) * (b ^ e % p)) % p := Nat.mul_mod _ _ _
    _ = (((a ^ 2) ^ e % p) * (b ^ e % p)) % p := by rw [← Nat.pow_mod]
    _ = ((a ^ 2) ^ e * b ^ e) % p := (Nat.mul_mod _ _ _).symm
    _ = (a ^ (2 * e) * b ^ e) % p := by rw [← Nat.pow_mul]

private theorem fePowOnesStep_eq (z : Nat) :
    ∀ (n acc : Nat),
      fePowOnesStep z n acc = (acc ^ (2 ^ n) * z ^ (2 ^ n - 1)) % p25519
  | 0, acc => by simp [fePowOnesStep]
  | n + 1, acc => by
    unfold fePowOnesStep
    rw [fePowOnesStep_eq z n]
    rw [Nat.mul_mod, mod_mul_pow_step, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_add]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have he1 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have he2 : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by rw [Nat.pow_succ]; omega
    rw [he1, he2]

private def checkOnes (k z : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | acc, nxt :: rest => (fePowOnesStep z k acc == nxt) && checkOnes k z nxt rest

private theorem pow_chunk_step (a b c p : Nat) :
    ((a % p) ^ b * c) % p = (a ^ b * c) % p := by
  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem pow2_chunk_exp (k m : Nat) :
    (2 ^ (k * m) - 1) * 2 ^ k + (2 ^ k - 1) = 2 ^ (k * (m + 1)) - 1 := by
  have h1 : 1 ≤ 2 ^ (k * m) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h3 : 2 ^ (k * m) * 2 ^ k = 2 ^ (k * (m + 1)) := by
    rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  rw [Nat.sub_mul, Nat.one_mul, h3]
  have h4 : 2 ^ k ≤ 2 ^ (k * (m + 1)) := by
    rw [← h3]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem checkOnes_sound (k z : Nat) :
    ∀ (m : Nat) (acc : Nat) (ws : List Nat),
      acc = z ^ (2 ^ (k * m) - 1) % p25519 →
      checkOnes k z acc ws = true →
      ws.getLastD acc = z ^ (2 ^ (k * (m + ws.length)) - 1) % p25519
  | m, acc, [], hacc, _ => by simpa using hacc
  | m, acc, nxt :: rest, hacc, hchk => by
    unfold checkOnes at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hstep, hrest⟩
    have hnxt : nxt = z ^ (2 ^ (k * (m + 1)) - 1) % p25519 := by
      rw [← hstep, fePowOnesStep_eq, hacc, pow_chunk_step, ← Nat.pow_mul, ← Nat.pow_add,
          pow2_chunk_exp]
    have ih := checkOnes_sound k z (m + 1) nxt rest hnxt hrest
    have hlast : (nxt :: rest).getLastD acc = rest.getLastD nxt := by
      cases rest <;> rfl
    have hlen : m + 1 + rest.length = m + (nxt :: rest).length := by
      simp only [List.length_cons]; omega
    rw [hlast, ih, hlen]

private def checkPow252m3 (z : Nat) (ws : List Nat) (res : Nat) : Bool :=
  (ws.length == 25) &&
  checkOnes 10 z 1 ws &&
  (((ws.getLastD 1 ^ 2 % p25519) ^ 2 % p25519 * z) % p25519 == res)

private theorem pow_sqr_sqr_mul_mod (z k p : Nat) :
    (((z ^ k % p) ^ 2 % p) ^ 2 % p * z) % p = z ^ (4 * k + 1) % p := by
  calc (((z ^ k % p) ^ 2 % p) ^ 2 % p * z) % p
      = ((((z ^ k % p) ^ 2 % p) ^ 2 % p % p) * (z % p)) % p := Nat.mul_mod _ _ _
    _ = ((((z ^ k % p) ^ 2 % p) ^ 2 % p) * (z % p)) % p := by rw [Nat.mod_mod]
    _ = ((((z ^ k % p) ^ 2) ^ 2 % p) * (z % p)) % p := by rw [← Nat.pow_mod]
    _ = (((z ^ k % p) ^ 4 % p) * (z % p)) % p := by rw [← Nat.pow_mul]
    _ = (((z ^ k) ^ 4 % p) * (z % p)) % p := by rw [← Nat.pow_mod]
    _ = ((z ^ k) ^ 4 * z) % p := (Nat.mul_mod _ _ _).symm
    _ = z ^ (4 * k + 1) % p := by
          rw [← Nat.pow_mul, ← Nat.pow_succ, Nat.mul_comm k 4]

private theorem exp252m3_eq :
    4 * (2 ^ (10 * (0 + 25)) - 1) + 1 = (p25519 - 5) / 8 := by
  decide

private theorem fePow252m3_eq_of_exp {z e res : Nat}
    (he : e = (p25519 - 5) / 8) (h : z ^ e % p25519 = res) :
    fePow252m3 z = res := by
  rw [fePow252m3_eq_pow, ← he, fePowMod_eq_pow]; exact h

private theorem checkPow252m3_sound_aux {z k e res : Nat}
    (hk : e = 4 * k + 1)
    (he : e = (p25519 - 5) / 8)
    (hfin : (((z ^ k % p25519) ^ 2 % p25519) ^ 2 % p25519 * z) % p25519 = res) :
    fePow252m3 z = res := by
  have hMod : z ^ e % p25519 = res := by
    rw [hk, ← pow_sqr_sqr_mul_mod]; exact hfin
  exact fePow252m3_eq_of_exp he hMod

private theorem checkPow252m3_sound {z : Nat} {ws : List Nat} {res : Nat}
    (h : checkPow252m3 z ws res = true) :
    fePow252m3 z = res := by
  unfold checkPow252m3 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hlen, hones⟩, hfin⟩
  have h1 : (1 : Nat) = z ^ (2 ^ (10 * 0) - 1) % p25519 := by
    simp [Nat.pow_zero]; decide
  have h250 := checkOnes_sound 10 z 0 1 ws h1 hones
  rw [hlen] at h250
  rw [h250] at hfin
  exact checkPow252m3_sound_aux rfl exp252m3_eq hfin

private theorem feSqr_eq_pow2 (a : Nat) : feSqr a = a ^ 2 % p25519 := by
  simp [feSqr, Nat.pow_two]

theorem bv256ToLEBytes_length (v : BitVec 256) : (bv256ToLEBytes v).length = 32 :=
  natToLEBytes_length 32 v.toNat

theorem leBytesToNat_bv256ToLEBytes (v : BitVec 256) :
    leBytesToNat (bv256ToLEBytes v) = v.toNat := by
  unfold bv256ToLEBytes
  rw [leBytesToNat_natToLEBytes]
  exact Nat.mod_eq_of_lt v.isLt

/-- Pure-`Bool` equivalent of `Ed25519.edPointDecodeX` using GMP-backed `Nat.beq` (`==`) instead
of unary `Nat.decEq` for O(1) kernel evaluation on 255-bit field elements. -/
private def edPointDecodeXB (y signBit u v cand : Nat) : Option ExtPoint :=
  let vrr := feMul v (cand ^ 2 % p25519)
  let xOpt :=
    if vrr == u then some cand
    else if vrr == feNeg u then some (feMul cand edSqrtM1)
    else none
  match xOpt with
  | none => none
  | some x0 =>
    if (x0 == 0) && (signBit == 1) then none
    else
      let x := if x0 % 2 != signBit then feNeg x0 else x0
      some ⟨x, y, 1, feMul x y⟩

private theorem edPointDecodeXB_eq (y signBit u v cand : Nat) :
    edPointDecodeXB y signBit u v cand = edPointDecodeX y signBit u v cand := by
  unfold edPointDecodeXB edPointDecodeX
  rw [feSqr_eq_pow2]
  have hxOpt :
      (if (feMul v (cand ^ 2 % p25519) == u) = true then some cand
       else if (feMul v (cand ^ 2 % p25519) == feNeg u) = true then
         some (feMul cand edSqrtM1)
       else none) =
      (if feMul v (cand ^ 2 % p25519) = u then some cand
       else if feMul v (cand ^ 2 % p25519) = feNeg u then
         some (feMul cand edSqrtM1)
       else none) := by
    simp only [beq_iff_eq]
  dsimp only
  rw [hxOpt]
  cases _ : (if feMul v (cand ^ 2 % p25519) = u then some cand
             else if feMul v (cand ^ 2 % p25519) = feNeg u then
               some (feMul cand edSqrtM1)
             else none) with
  | none => rfl
  | some x0 =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

private def checkDecodeCore (y signBit uv7Lit : Nat) (ws : List Nat)
    (p252 : Nat) (A : ExtPoint) : Bool :=
  let y2 := y ^ 2 % p25519
  let u := feSub y2 1
  let v := feAdd (feMul edD y2) 1
  let v2 := v ^ 2 % p25519
  let v3 := feMul v2 v
  let v4 := v2 ^ 2 % p25519
  let v7 := feMul v3 v4
  let uv3 := feMul u v3
  let uv7 := feMul u v7
  (uv7 == uv7Lit) &&
  checkPow252m3 uv7Lit ws p252 &&
  match edPointDecodeXB y signBit u v (feMul uv3 p252) with
  | some A' => (A' == A) && !edIsSmallOrderB A
  | none    => false

private def checkDecodeNatNonSmallOrder (raw uv7Lit : Nat) (ws : List Nat)
    (p252 : Nat) (A : ExtPoint) : Bool :=
  Nat.blt (raw % 2 ^ 255) p25519 &&
  checkDecodeCore (raw % 2 ^ 255) (raw / 2 ^ 255) uv7Lit ws p252 A

private theorem checkDecodeNatNonSmallOrder_sound {bs : List UInt8}
    {raw uv7Lit : Nat} {ws : List Nat} {p252 : Nat} {A : ExtPoint}
    (hlen : bs.length = 32) (hraw : leBytesToNat bs = raw)
    (h : checkDecodeNatNonSmallOrder raw uv7Lit ws p252 A = true) :
    edPointDecode bs = some A ∧
    A.Valid ∧ A.Z = 1 ∧
    edPointEncode A = bs ∧
    ¬ edIsSmallOrder A := by
  unfold checkDecodeNatNonSmallOrder at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ⟨hyLt, hcore⟩
  unfold checkDecodeCore at hcore
  dsimp only at hcore
  simp only [Bool.and_eq_true, beq_iff_eq, edPointDecodeXB_eq] at hcore
  rcases hcore with ⟨⟨huvEq, hpowB⟩, hmatch⟩
  have hPow : fePow252m3 _ = p252 := huvEq ▸ checkPow252m3_sound hpowB
  have hDecEq : edPointDecode bs =
      edPointDecodeX (raw % 2 ^ 255) (raw / 2 ^ 255)
        (feSub ((raw % 2 ^ 255) ^ 2 % p25519) 1)
        (feAdd (feMul edD ((raw % 2 ^ 255) ^ 2 % p25519)) 1)
        (feMul (feMul (feSub ((raw % 2 ^ 255) ^ 2 % p25519) 1)
          (feMul ((feAdd (feMul edD ((raw % 2 ^ 255) ^ 2 % p25519)) 1) ^ 2 % p25519)
            (feAdd (feMul edD ((raw % 2 ^ 255) ^ 2 % p25519)) 1))) p252) := by
    unfold edPointDecode
    have hnotGe : ¬(raw % 2 ^ 255 ≥ p25519) := Nat.not_le.mpr hyLt
    simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, hraw, hnotGe, feSqr_eq_pow2]
    rw [hPow]
  cases hx : edPointDecodeX (raw % 2 ^ 255) (raw / 2 ^ 255) _ _ _ with
  | none => rw [hx] at hmatch; cases hmatch
  | some A' =>
    rw [hx] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmatch
    rcases hmatch with ⟨rfl, hNS⟩
    have hd : edPointDecode bs = some A' := hDecEq.trans hx
    obtain ⟨hV, hZ, hEnc⟩ := edPointDecode_valid hd
    exact ⟨hd, hV, hZ, hEnc,
      fun hs => by rw [(edIsSmallOrderB_iff A').mpr hs] at hNS; cases hNS⟩

private structure PkDecodeCert where
  uv7  : Nat
  ws   : List Nat
  p252 : Nat
  pt   : ExtPoint

private def boot0PkCert : Fin 4 → PkDecodeCert
  | ⟨0, _⟩ =>
    { uv7  := 0x3d6433a5be019f1d8fab3ed588dcbfc0f27854c14a4642eca64b6145d12ad94d
      ws   := [0x3c2ba62f475afd7507d5a5f24ad3f511a540bfbee18c0965ce7416222bef1aad,
               0x49a54af644a006d352e5713c27965889286f516d06cfbc5332f30b5dddef1e65,
               0x5942b67ab967bc2e1389fc43128ac29602f9f07ebcb4e4183589e95044ecf987,
               0x6a690904a30783d8b616fa29308a28335baa1726be4c78a844c49f866255d6ce,
               0x34fa369e0c9d88d608965c21b5de4c18d6af08aa70e45e9750419057102f79f5,
               0x0d59f3e35bf7048e3049de17fbfc3e574384a2c0295bac7feb05ee041f63a9d4,
               0x74011c03f506b3c4289e167774688f7343b42856981cec804293e6fa61d3976f,
               0x2355e8f39f63d9bd96099841e94bd56d163cea67117856837baba32fe7a32011,
               0x601593367e20a0b016fbf5473b4b2ca4a5dfa157afa9d8627001153b573f4db1,
               0x4509043f8a412705357541d5f5f2e4310fa791433981d8f92ce3a6f77256b443,
               0x4566fb2bb95c54cd41a15f1a6162ae5b770192d72f60035183218e684be4b1f5,
               0x25902a74baaeb693413c24571acc4278462954c89767f7b4d3da0d2c22e9a731,
               0x38f54748be5af272685cd66163eed61274e117a00c55e723b326ffbb7dfb8b6d,
               0x320f178d5e4bd269ad29c015680e98303afd4c3a461ce5684f747321850baec3,
               0x5a71fabf7e83abb0eff81347453e6a53a7f3bc8fab6cd626c916f989fc297ba7,
               0x2d7c6ce3efaad1b143598c749a69e836701460e1be5ba9254b51b76fd65f508f,
               0x436bb00de3e7607d6667f6c224d873fc0ca9d0a74ab4713a1c96aa5b84d794e2,
               0x7b59c73bfb64f00204db9a1d2f1a2eca030df856d71bddc19ace1b1eeaed2678,
               0x74db4d63b33b6743361715d815373942c6f00c3abd18c1bcaaceb51b585d5ebc,
               0x6d0e6bf7d360c79046840990bd9ad7bc754de157050511c630a848ed54f7bbce,
               0x27a6bd1ca8c02ba33d87642306dbc7339308ae8f5ff9885ea3f9d2bddee31237,
               0x13a823e22baacd92d0438cf40cb9b19277885e295fce6f4a01b0d2e60867214a,
               0x32caa24cad79119146e44583630c11e0fa43c8be1935cb7d699e81725913aaba,
               0x36fd27472d5bc0c62c8c5212502406ecd71c943a6c31d20bd8e18e078151e9a6,
               0x6449a4864d84c9f2a5d0512c712429fafc0648314323060659231d2e74f9f10c]
      p252 := 0x0da90b600ac2fc7a10cd95a291ecb8235a19556eb1349d45a1a09ec240920049
      pt   := ⟨0x0d64ec9491f87d8ceb9512ced1ffacf153709056708ac74afddf16c505e3d708,
               0x3a5209a49dfb8858dda76001d2882319eb3b9b74e5c2c32f51fbabda985f7aa8,
               1,
               0x7ef18660f41231c3f6e0931f437cc47218923abbe00849d3c66c5f5ceeff4498⟩ }
  | ⟨1, _⟩ =>
    { uv7  := 0x0783d06eaf165e39237fe3760d74fc8b2755537b80e4e49e57599b0734949e27
      ws   := [0x14ce11cee87b1ad4a487c7a3e26b3279da8f332d8b296327f4f4ec82cd657fb8,
               0x77f435056f10bbba9fbbc4c8a61ab27341a0c117133427cba7aa274bf29db03a,
               0x06f03a52d754a1c579d949434412bf314e1355ee267f3b08cea134a9f16faf25,
               0x6ce5cbbf8fcc6e106b5f06105a2b3a1e640773ede07afdc3752ee2a868ea70d8,
               0x0cb61217bca05457a54a424e578dba2ae6fa66df3233f239f2c2e97d2346a99d,
               0x2d9447223a1a01746b63acaf60b6593f073858676d8ede76d22a0524caa2c976,
               0x41bf485d640076c85e7888253e14958b4320ebf1a6cb297943adea75661149ae,
               0x66decfda96a35c5d2cfaeb12f8b09ed490fe74af2aa037d7ce3c37c68c96cfde,
               0x3a0601068b5e48a4ad48b593fc4074dabef4bbcb10b7a62327f91c821275ef6d,
               0x27419b7e87d8e1702dddf3684fa7e71a385ca387aff79267f124a129fc84bda8,
               0x10797e0c119a38a81abf9db1bcbf347fe18b79066a9844d75d515031cbbd3785,
               0x2cd979c5322b3dd76c6b50f7401be322a8ca842ce3a82d483f0aa9c59daedf5a,
               0x288a017f60bc39031b1c77de03f8982018d1ca2e348ba33b0f850978c00de865,
               0x54db236992d926971fac0728e91863e366ebc4acc92fb69c8c533c9fe6dda021,
               0x5d5e779c58e9a3ee384d68d1b271769864cd94b769697e181edd0eb8ee4ed929,
               0x5ad7dd0e7e3daa9ad11cfab3cae4f9f55879d0509073ac85124eb1bafd9791b1,
               0x5143ad4ab3c226f4f71c8e85cfb9dcf9afec4b989c360dbc660b5af343b55ed3,
               0x5faba9b04262ba39e5fea6b6f487231620f74bed9520d31360ce948e1966977a,
               0x460465984b85b8e9cea662dc2f761da4d290cd333a233890be15987aaea31ae8,
               0x0f5dc8673cd20200683bc0b06b7157d31676dde144c9b07ed2e15a5b3e77dc50,
               0x4f21958ba3aa68e12c9086b8b46f05cd7b2165f16853da5ecddc01a4486a4919,
               0x4e53f1e54b12490d67047e28a7afb4686785ca7215defdb5df4e37220e2e5543,
               0x798bcc6210594303ad419c6c8ccd4340a6fce12d877cf84939f0b894e12d66e2,
               0x2815476554e040193bf1c32a491ee5d7cf71c0ec7e6cb59475f0460b59c3bde1,
               0x6a29475a4c00cbbfea3a5eb4c7b3656b315b683522182900450d5e2272901a9d]
      p252 := 0x48bcc53ac69e224ed6becb2c530dbfb40051fc7731ae1a1884e681defda84099
      pt   := ⟨0x38fbc4c6bce9a75d83abe86a898b51b664edc7171149d131ff3624b76949736f,
               0x0828314e19150b3777b338217886c792bf8e782803b952d3f7f4af67c65d1379,
               1,
               0x198eafe4ba705748d82ccfbdc0f78c787c0691d3bb48f379b6424b18a339445c⟩ }
  | ⟨2, _⟩ =>
    { uv7  := 0x6777d16e6277644ee50cb77a1cf051d2edf97471a837546299c5fdc0530088df
      ws   := [0x71f005cc27e503e1498b79421b3c50fa18a92c1fbce2ac27123fee405bf70441,
               0x1ffa0f8e36e6fd4c28fdcce1a1a9a82d9306feef91ca292a6e0f029257db0df4,
               0x1cf41e32b246bb3dfabb64eaa8fff7d42f83ac1102dde007211f38da8c49537e,
               0x0449305d1f7c4652c34053995d36b8334afd64f0b491c22b2c1f0700038194a2,
               0x59c4fa421824fd871d61993d5605dc0691db75157a3b16897571fc43682233a3,
               0x78dc7ccf4e827e9972cb5ffa512376fe599243cd174a128ef5c4a2e826250695,
               0x75198ccbc380220d1956a2469ba0010fef63e975455df0f9d9e31390565c213a,
               0x30d02e7e7a9b259f6abad4e45d41fb32f290375ae6424b339fb6749bff9087ed,
               0x17c9bf52408b06c0abdd69f8820ee5da72a6d884c7284c3d41e20c7361b2e370,
               0x226f93dfe3b2089c00c2b86c078dc5f05905cca2f9fb8b6c27025509a4beadb4,
               0x6ece42d6ffd6d23352ae75232d76be4c09bae7cdc16d7fa13777be36aa04d3b4,
               0x51a0876f118844d8ee70d142a3defcca1135652e988547bb986fecdb17405a58,
               0x7e8df84a486cf06f12c2c1a2380f1591395b54dd7c546d8d1082a16993c2f442,
               0x166630fd9f8234ad4831aef81c5656c1650030f363e6c4e5bdd8158d532fb391,
               0x6bea2ea9c5f5d1a65031a2ea396e853cc321653c33d7269186a6d38ca5a80799,
               0x7040f56a508cb9dd3cbb137633bb5de7c0c965673fb91a76110bf00828247984,
               0x18bbb1cfc2dfa554b3a2b36f982b9717073b08c1e4d9cb53d630b898d8d9b3ae,
               0x1b171e3355e115834ffdbfa9ea13ab5dc413aa1d8247df718cded133878148a7,
               0x06889fdc0e04195a7997674c546345f162bd4c98e734284a74cb56ce50424eec,
               0x56040a254b69d2b9d07e4e0f4133eb2816a5527a75434b35fe8d7121f70e97c7,
               0x1a77f43cdafee984d663c150226403adfaa60be059091cb022fa06b6ebed80a3,
               0x26b7d8dddf860d1651ec43e3c71f2d7350d1f642626cd49e84989fee6893d02b,
               0x0f28aa58fc25b1bf97a7df1d9730c32e5390cd5283a5d2d9b9e3fcddb3ce80ca,
               0x1fba938c73868829574f1dd44c0c610ec0c51e8e5a780250cf2b305262a1148e,
               0x42384bb1b903ae88214f8df8e6a618138c1481a97cad7042de51c0fde438373c]
      p252 := 0x64f1ce684845914cd41e45096760fb58c59316c66bb9cf5e6e12f87a507e4cdc
      pt   := ⟨0x15d5f81eda96975a62fe39acd8bc5596d5e63401378f2aa3ddc7ce6168402d73,
               0x27782040d15b06414c008a7b2af7df4bb254aee9ca524b12404ed0ed29999780,
               1,
               0x33f021ffdeb342d004adb50c0c828e945b815180cac1c9f691d4032ccb09e62f⟩ }
  | ⟨3, _⟩ =>
    { uv7  := 0x4d9df3cfb0084da2528cfedfc13c27b1c0205650e8414db90b3b68367a9416ec
      ws   := [0x33b48d3623ca94e49ad87c76bf000373d0ccfac954c2967b0580f35b245de28e,
               0x35d213018d56005157225c349950b5246de26a41b8f8f3ff843bb9350390f59a,
               0x4a08053e2bd128ab40892b918ca28d644cc6ad9158d59e2e4c008a6fab640d9c,
               0x1c82070d30cd1dceb1aa0f06d578ae853c7d9ff515514e3de27aa204d1277306,
               0x6a87b76d7af82a76a501f9b589bf3ab89942993063ad090fc4334f00a39755f0,
               0x26ae70ceef714cbef2a96233f3298a94363de60413b6d7a23a53de33ac452194,
               0x113fb5ff7b18be15c14026e13a7738cca8d33298f613833b8de5a8102e8872a,
               0x275c6daca3e34d97a4ed9e39daf6a4a28996fcee9a612759cf67b8ee97095e7e,
               0x4b2697ec70ee9a9f21a14e6fc28c2e177e9b102a24e7cb480d1383d0547a5fe3,
               0x381b423cb3b698d22310b64f3d46789db7f8f25bc5cc176f681ae3606fefa167,
               0x1619b70614170185c241ca8cae32c8eebfc5771eecca1567560800371faa4c24,
               0x2928bfb69d25f5618fce057864725a90029673a38680be30d85d257199e91866,
               0x3c63c896f5bcf6ba565bf89c7f5591ded7083b1e157cd79468a6d1b6ecf7f97c,
               0x65607af6396cc3b481cef441e9acd04bb2ed28cfecab8fb8a8405e913517e8e9,
               0x4071f7cc8628250fd1ae5f005028ded303a02c3e68637b89b022338ddda34519,
               0x502c0101361c02d6e999bf4470e5102cc99a1e400ac7fe616ca8a06d594cc43,
               0x6d57ac7814cc75a4393f1d40fce75d3b7c0cbf077f91fe955ce3d9778f7d9d49,
               0x1159706a1dd3047254ee05cf2229dcd3257ad95ba67f14f4e9c631f2c1b6759e,
               0x4923209ef0a104a9d3c99414cf68bbff2ede3c81f0a4e1e92bd476347ea58307,
               0x2c515900a88b7889db8dbe8a10ebbbf6d9628876be1251b36fa36cd724e4760,
               0x2c3604efc55186d4394075c1222ac26aca4d1574ac8bc72922ce3c5440d50665,
               0x2f503867d989a863113b8d7a100f547101e859c8fcf823da7382f32f16cbdad2,
               0x49579d527ce460e72caddbc281302196a7370c5aba65386b0074320595fa2341,
               0x5e1a5ec0bfcc2e3b87c66ce5709f7573a2b3fa1b7c334f552423941a5f25eb31,
               0x484936bf0567d0a598926ddaaed06acb65361a7f1a2afd0083d5f46bf4d3aa9e]
      p252 := 0x41157bcc49cfacd3ae1252da1e7902861858f0d2d315602d64bfcf34e947c76b
      pt   := ⟨0x2f3cb854e0c7c2aa377295091a063d2de1be0dc0342f7d50ac5f2ae76cc5db2d,
               0x3b583fdf2e3571d85281fdaf824261741cff7e389480c10775c8ea2ae3ea9b1c,
               1,
               0x2c41df430504ee8f10ba5acbde91b0254aa3e3b1f635ee9c78c15b90f9bd435c⟩ }

private theorem boot0Pk0_validB :
    let c := boot0PkCert ⟨0, by decide⟩
    checkDecodeNatNonSmallOrder (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk.toNat
      c.uv7 c.ws c.p252 c.pt = true := by decide

private theorem boot0Pk1_validB :
    let c := boot0PkCert ⟨1, by decide⟩
    checkDecodeNatNonSmallOrder (bao1xBoot0Pubkeys ⟨1, by decide⟩).pk.toNat
      c.uv7 c.ws c.p252 c.pt = true := by decide

private theorem boot0Pk2_validB :
    let c := boot0PkCert ⟨2, by decide⟩
    checkDecodeNatNonSmallOrder (bao1xBoot0Pubkeys ⟨2, by decide⟩).pk.toNat
      c.uv7 c.ws c.p252 c.pt = true := by decide

private theorem boot0Pk3_validB :
    let c := boot0PkCert ⟨3, by decide⟩
    checkDecodeNatNonSmallOrder (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk.toNat
      c.uv7 c.ws c.p252 c.pt = true := by decide

/-- **Burned-in Root-of-Trust Key Certificate (`bao1xBoot0_pubkeys_valid_ed25519`):**
Every one of the 4 burned-in 32-byte public keys in `bao1x-boot0.img` (`bao1`, `bao2`, `beta`,
`dev `) decodes canonically via `Ed25519.edPointDecode` onto `-x^2 + y^2 ≡ 1 + d x^2 y^2 (mod p)`,
round-trips under `edPointEncode`, is NOT a small-order torsion point (`[8]A ≠ Id`), and satisfies
both `rfc8032Ed25519phOracle.validPubkey` and `rfc8032Ed25519phStrictOracle.validPubkey`. -/
theorem bao1xBoot0_pubkeys_valid_ed25519 :
    ∀ i : Fin 4,
      ∃ A : ExtPoint,
        edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys i).pk) = some A ∧
        A.Valid ∧ A.Z = 1 ∧
        edPointEncode A = bv256ToLEBytes (bao1xBoot0Pubkeys i).pk ∧
        ¬ edIsSmallOrder A ∧
        rfc8032Ed25519phStrictOracle.validPubkey (bao1xBoot0Pubkeys i).pk := by
  intro ⟨k, hk⟩
  have hB :
      let c := boot0PkCert ⟨k, hk⟩
      checkDecodeNatNonSmallOrder (bao1xBoot0Pubkeys ⟨k, hk⟩).pk.toNat
        c.uv7 c.ws c.p252 c.pt = true := by
    match k with
    | 0 => exact boot0Pk0_validB
    | 1 => exact boot0Pk1_validB
    | 2 => exact boot0Pk2_validB
    | 3 => exact boot0Pk3_validB
  obtain ⟨hd, hV, hZ, hEnc, hNS⟩ := checkDecodeNatNonSmallOrder_sound
    (bv256ToLEBytes_length _) (leBytesToNat_bv256ToLEBytes _) hB
  exact ⟨(boot0PkCert ⟨k, hk⟩).pt, hd, hV, hZ, hEnc, hNS, ⟨_, hd, hNS⟩⟩

/-! ## 3. Exact Cryptographic `.rodata` Constants in `bao1x-boot0.img` vs `Ed25519.Spec` -/

def fe2625Shift (i : Nat) : Nat :=
  26 * ((i + 1) / 2) + 25 * (i / 2)

def fe2625Val (limbs : Fin 10 → BitVec 32) : Nat :=
  (limbs ⟨0, by decide⟩).toNat +
  (limbs ⟨1, by decide⟩).toNat * 2 ^ 26 +
  (limbs ⟨2, by decide⟩).toNat * 2 ^ 51 +
  (limbs ⟨3, by decide⟩).toNat * 2 ^ 77 +
  (limbs ⟨4, by decide⟩).toNat * 2 ^ 102 +
  (limbs ⟨5, by decide⟩).toNat * 2 ^ 128 +
  (limbs ⟨6, by decide⟩).toNat * 2 ^ 153 +
  (limbs ⟨7, by decide⟩).toNat * 2 ^ 179 +
  (limbs ⟨8, by decide⟩).toNat * 2 ^ 204 +
  (limbs ⟨9, by decide⟩).toNat * 2 ^ 230

def fe2625Val64 (limbs : Fin 10 → BitVec 64) : Nat :=
  (limbs ⟨0, by decide⟩).toNat +
  (limbs ⟨1, by decide⟩).toNat * 2 ^ 26 +
  (limbs ⟨2, by decide⟩).toNat * 2 ^ 51 +
  (limbs ⟨3, by decide⟩).toNat * 2 ^ 77 +
  (limbs ⟨4, by decide⟩).toNat * 2 ^ 102 +
  (limbs ⟨5, by decide⟩).toNat * 2 ^ 128 +
  (limbs ⟨6, by decide⟩).toNat * 2 ^ 153 +
  (limbs ⟨7, by decide⟩).toNat * 2 ^ 179 +
  (limbs ⟨8, by decide⟩).toNat * 2 ^ 204 +
  (limbs ⟨9, by decide⟩).toNat * 2 ^ 230

def boot0Fe2625At (off : Nat) : Fin 10 → BitVec 32 :=
  fun i => boot0U32At (off + 4 * i.val)

def scalar29Val (limbs : Fin 9 → BitVec 32) : Nat :=
  (limbs ⟨0, by decide⟩).toNat +
  (limbs ⟨1, by decide⟩).toNat * 2 ^ 29 +
  (limbs ⟨2, by decide⟩).toNat * 2 ^ 58 +
  (limbs ⟨3, by decide⟩).toNat * 2 ^ 87 +
  (limbs ⟨4, by decide⟩).toNat * 2 ^ 116 +
  (limbs ⟨5, by decide⟩).toNat * 2 ^ 145 +
  (limbs ⟨6, by decide⟩).toNat * 2 ^ 174 +
  (limbs ⟨7, by decide⟩).toNat * 2 ^ 203 +
  (limbs ⟨8, by decide⟩).toNat * 2 ^ 232

def boot0Scalar29At (off : Nat) : Fin 9 → BitVec 32 :=
  fun i => boot0U32At (off + 4 * i.val)

def RODATA_ED25519PH_DOM_OFF : Nat := 0x14624
def RODATA_SCALAR29_R_OFF    : Nat := 0x167e8
def RODATA_SCALAR29_RR_OFF   : Nat := 0x1680c
def RODATA_FE2625_ONE_OFF    : Nat := 0x16830
def RODATA_EDWARDS_D2_OFF    : Nat := 0x16858
def RODATA_BASEPOINT_X_OFF   : Nat := 0x16880
def RODATA_BASEPOINT_Y_OFF   : Nat := 0x168a8
def RODATA_BASEPOINT_Z_OFF   : Nat := 0x168d0
def RODATA_BASEPOINT_T_OFF   : Nat := 0x168f8
def RODATA_EDWARDS_D_OFF     : Nat := 0x16920
def RODATA_SQRT_M1_OFF       : Nat := 0x16948
def RODATA_BASEPOINT_L_OFF   : Nat := 0x16980

theorem bao1xBoot0_ed25519_rodata_exact :
    (List.range 32).all
      (fun i => boot0ByteAt (RODATA_ED25519PH_DOM_OFF + i) == ed25519phDomStr.getD i 0) = true ∧
    fe2625Val (boot0Fe2625At RODATA_FE2625_ONE_OFF) = 1 ∧
    fe2625Val (boot0Fe2625At RODATA_EDWARDS_D_OFF) = edD ∧
    fe2625Val (boot0Fe2625At RODATA_EDWARDS_D2_OFF) = ed2D ∧
    fe2625Val (boot0Fe2625At RODATA_SQRT_M1_OFF) = edSqrtM1 ∧
    ExtPoint.mk
      (fe2625Val (boot0Fe2625At RODATA_BASEPOINT_X_OFF))
      (fe2625Val (boot0Fe2625At RODATA_BASEPOINT_Y_OFF))
      (fe2625Val (boot0Fe2625At RODATA_BASEPOINT_Z_OFF))
      (fe2625Val (boot0Fe2625At RODATA_BASEPOINT_T_OFF)) = edPointBase ∧
    scalar29Val (boot0Scalar29At RODATA_BASEPOINT_L_OFF) = edL ∧
    scalar29Val (boot0Scalar29At RODATA_SCALAR29_R_OFF) = 2 ^ 261 % edL ∧
    scalar29Val (boot0Scalar29At RODATA_SCALAR29_RR_OFF) = 2 ^ 522 % edL := by
  decide

/-! ## 4. RFC 8032 §7.3 Ed25519ph & `bao1x-boot0.img` Self-Signature Vector Verification -/

/-- Exact 64-byte signature stored in `bao1x-boot0.img`'s `SignatureInFlash` header
(`0x0004..0x0044`). -/
def bao1xBoot0SelfSigBytes : List UInt8 :=
  (List.range 64).map (fun i => boot0ByteAt (0x04 + i))

/-- Exact 37-byte FIDO2 AAD stored in `bao1x-boot0.img`'s `SignatureInFlash` header
(`0x0048..0x006d`, `aad_len = 37` at `0x0044`). -/
def bao1xBoot0SelfAadBytes : List UInt8 :=
  (List.range 37).map (fun i => boot0ByteAt (0x48 + i))

/-- Pinned 64-byte `SHA-512` prehash of the `93,164`-byte signed payload of `bao1x-boot0.img`
(`0x0084..0x16c70`). -/
def bao1xBoot0PayloadSha512 : List UInt8 :=
  [ 0xe9, 0xf3, 0xf6, 0xd9, 0x7f, 0xf8, 0x60, 0xed,
    0x5f, 0x25, 0x46, 0x37, 0x50, 0xf4, 0xaf, 0x92,
    0x56, 0x9e, 0x09, 0x2f, 0xf1, 0xeb, 0x37, 0x57,
    0xd2, 0x21, 0xe0, 0xab, 0xe7, 0xa1, 0xae, 0x63,
    0x8f, 0xb8, 0xed, 0x13, 0x84, 0xb2, 0x2a, 0xcc,
    0x7a, 0x96, 0x69, 0x18, 0xa1, 0xf1, 0x80, 0xfa,
    0xc1, 0x93, 0x3b, 0xec, 0xc7, 0xfc, 0xa8, 0x80,
    0x8c, 0x96, 0x88, 0xde, 0x46, 0x00, 0x1e, 0x0b ]

private def selfSigRCert : PkDecodeCert :=
  { uv7  := 0x609e2154cf1a2793ac46a8697445d9f27145042183f7cfd9dbec33a4508bb51b
    ws   := [0x14d0cae8cb678120bd14c76bf8fa78dc8cf63c706ecb9c99b1e7add3ed769072,
             0x42caa8fa78170af5c35a91b562f276305b24fc363c8938a0a057c525c6b30e9b,
             0x66609a80b594cd9d4330504502fef8a30b87af880b20b98dff83832b191fde9c,
             0x16717c9e4362351266d53b602e67cab0b52a31bb4d640a2622a8f8bac8d4470e,
             0x0aa8029b32de5c49b096c6d72251e8b5d1b75ff3c9b8178e1929c588a3a03e8d,
             0x66c6abb673f82fa3e6a9a221fffa39ef0dc252d982e4b81c16ffb53c96f88474,
             0x1ee61d033ab3b60e404d3cbb17859268b286114bc5652490e16c3840e38ff345,
             0x42f6d92e82676fd3583952e256ff6c253d85f54a8d2b075a8c3a67ffd742f5fc,
             0x61460ee8ef36da59598955ee84371d5c20581962fd7b04af88ef20237dd0c1ab,
             0x47843bf72c5d8b6e917777050f44a88927f7e286b5c53e6d411c5de968b25916,
             0x29317a857db17ad2772147bc1117230ac45416eb169760b47bda8ea71cab30de,
             0x6a8185085c3d4a3682af4f16bb1ee6822cdf8bb0e3c1ff9d3a11a823543dab36,
             0x53e4b7991196f4c28ae34939d451d91df5ddd2633d545629816448f4a8d303e3,
             0x03433f2f7acb6ff9551eefba8f205da2bd55592101ede3ea928e05d48c97c143,
             0x219c5c1e3d467b887a0ede42a961df77382a2a1adba11b05e04063ac64b790b0,
             0x1c4c058517b89af8036aa88a2396542def942c18d42cb32ac4262d8d8ed6fe4b,
             0x799903d781c3f583a37384b47b1d734aca3d510ee63566e07e1b45bc2f304ae5,
             0x61b7692d887d38b55eb383d6041314dadd061677d2d19fb754c61a1b0958d4c5,
             0x526755d1c0e2a475737280e396102eca257f98928aad093cd174b6c1f2711f85,
             0x66718d4d00afe8d4382afe84b87a76a04c7453d5e8458d7769e8a32a72f90db5,
             0x4f8f9fe2b2e895247caedc065d1f7dd062ec7442decc6324d7cdc66ef53d9a67,
             0x4bbbab7ce6c5a8e346e9799cbc9301bb12562712557c1e554bffae255685f420,
             0x35b49560dc60e2544a5a5ddc911ba26b48626848eeb0b7b15c4e779ade11e440,
             0x6bd371883d8b2e7d2f380d89c233047b436505c23686a31299928c364c591445,
             0x789c098cd1b808846ec4bd8d51302dd6a1835f1e5a056b1922fba414478f2b81]
    p252 := 0x724553b09dfb1b77db2350505d11a4b57c4e164b9aa4783f62cdedb86871db43
    pt   := ⟨0x00297552be651724bc7108a90fd586bf49b704ea0762c6d21255506c6b6d3fcc,
             0x7a762f3ced50ea4a4b70f93dccbd8b38154661f1519097ba374ab72f9b0027f5,
             1,
             0x502b7668b4f165a7fef50ce702238842eec628adfae47c58547322e02804aa8a⟩ }

/-- Official RFC 8032 §7.3 Ed25519ph test vector (`msg = "abc"`, `ctx = []`): 32-byte `pk`. -/
def rfc8032phAbcPk : List UInt8 :=
  [ 0xec, 0x17, 0x2b, 0x93, 0xad, 0x5e, 0x56, 0x3b,
    0xf4, 0x93, 0x2c, 0x70, 0xe1, 0x24, 0x50, 0x34,
    0xc3, 0x54, 0x67, 0xef, 0x2e, 0xfd, 0x4d, 0x64,
    0xeb, 0xf8, 0x19, 0x68, 0x34, 0x67, 0xe2, 0xbf ]

/-- Official RFC 8032 §7.3 Ed25519ph test vector (`msg = "abc"`, `ctx = []`): 64-byte `sig`. -/
def rfc8032phAbcSig : List UInt8 :=
  [ 0x98, 0xa7, 0x02, 0x22, 0xf0, 0xb8, 0x12, 0x1a,
    0xa9, 0xd3, 0x0f, 0x81, 0x3d, 0x68, 0x3f, 0x80,
    0x9e, 0x46, 0x2b, 0x46, 0x9c, 0x7f, 0xf8, 0x76,
    0x39, 0x49, 0x9b, 0xb9, 0x4e, 0x6d, 0xae, 0x41,
    0x31, 0xf8, 0x50, 0x42, 0x46, 0x3c, 0x2a, 0x35,
    0x5a, 0x20, 0x03, 0xd0, 0x62, 0xad, 0xf5, 0xaa,
    0xa1, 0x0b, 0x8c, 0x61, 0xe6, 0x36, 0x06, 0x2a,
    0xaa, 0xd1, 0x1c, 0x2a, 0x26, 0x08, 0x34, 0x06 ]

private def rfc8032AbcPkCert : PkDecodeCert :=
  { uv7  := 0x38521e0eaf21369507b9671faaf996684b90097e36dea66514977f04e1e847fc
    ws   := [0x78e38f44b82690cea0c727586378416be55fcc4ff84c31045abddf70aa63259c,
             0x2b07a834e69b576f7e633be812b3194e28a9eccc9a00f5ab34786e29d587e5ec,
             0x2d273ec0160070d4e4dce0e84afc4adfc48c77d1c50a4f2d1a2fb6b9b8652ca0,
             0x15b53412dc50bddfabaefb4e7ffbfc7077b2f33aaa407e89905c82d416689309,
             0x471447d47c91bcbad72ebba5e5cd7ed29b65eb7cdbf542db906cfee4c109fdc5,
             0x2601b1c1483f68b53e8b795f1c536d70b5d00cd7523aa7921e3a862a4f477340,
             0x1f0cb74b610f41d3a48ce203165fcbfa065c2f7e8b38573282eeb2392771c8fc,
             0x0724fddca215d029389c692cfd2adf8c1adca73210c5cd176824966614c8958a,
             0x7b6bb06398db07dfae5216d8a56db26a0de704460f78cd74ac4c4d1c7557d8f7,
             0x5fa31ee866025ac0749c92bec5fa72ae783833d0e0d1fcbfa3c036739490a188,
             0x038f7f1f9f03c17753598c462c4619ca88b9dabaae4e49c210e00261275957cc,
             0x37598500c5b0e921bea38b933ed1fa3f238cce52caff7b514b7c6b168cc079b3,
             0x4512132ce70880913c3b1a35421b17141af72190743868201237530428fb5598,
             0x11fe7727be2bfcb85f29e803ab555d4719cb20fdec2b675a05546af52f209b84,
             0x3b969746c1f71c26047159110ee57f64dc4477a58281ad37cf1e66a543d0291b,
             0x1ebec63b4e622ed6b55e8b493638baa3a10f6ab36c92258471c2eaacd34a9905,
             0x234258a80f3fb59161b8dc5771349db9eff0b6615e2580841a42256d4c7f02b6,
             0x0a6ed5db5b3f7b569e15ce4b17aa53a730c2b1637d1029f741e799433893787e,
             0x7cbd25cc482cac429249ae4f400b30db051ebedb617b39cf78ee42803171816f,
             0x758ad366ba2ab6834205247db0f4e371a92e72aa4a74cbb2eb8c7132096c5556,
             0x75b361fa160948a336de97425d669db7ce943b992e1429812a6162e4fa3ca98b,
             0x5fd9a08bef166ee0f5313d5741e4969fbc2cb63b1550bb6517af9ea99ad2c0cc,
             0x3997499c78570c5b95be9717b4c0799b51c6f38593a8d430b5d1fc54267a12f1,
             0x6d56a79bc90e7de15c2ff296f651dd9a978ad934cb6c572da92c0a569da79a0c,
             0x378b259cf6e764066f20764fce7cac7651ae86d0526b6ae4c9ae519083fc87e3]
    p252 := 0x356862b889cd67fe1192c917f5c73ec32dbf920d0ae625ecb5e5869e26a276b6
    pt   := ⟨0x58b401b9df6f65a34625400a43fa6e89dd5ae7440e9899c9c96eea995b72fc2f,
             0x3fe267346819f8eb644dfd2eef6754c3345024e1702c93f43b565ead932b17ec,
             1,
             0x5351cbfd2d223d86285736690d80d8f725c84bbf396168483e505d875f47ee5c⟩ }

private def rfc8032AbcRCert : PkDecodeCert :=
  { uv7  := 0x7f599a3bdf9e090d2752f6f6b8aa5e8824de67d6bab75a82e42305211ed475b9
    ws   := [0x0c45df1b37e4d454c30d8e7250317d83e156e3eb597e5b0406fe72466390c60d,
             0x4d61002d7b268648cfff6f1ee8c079d434d3480afa4199157e0528a12c080314,
             0x614fff47ec7e1c685b4a6ba548332f48b008051ccfc57c53bd0f6ab9d30e2ac1,
             0x1ce0780b49276c2904dbc3904fa2107f52d972ab81654d06bb3a72a131da7139,
             0x415b1e191d8c51ac461443274090f27d7fca338203df95fe047e7854d3dd2ed0,
             0x4fbc9f59507c6e6899815eb6d8cb5ecf963f7efab7f1c551c5b152aba0455316,
             0x6e357a8947adc7caef5b42101bafd2802d14ab0a8e7685737d6ee64bcf99376c,
             0x7c19a1c6a61606a64103eef5c921b04334dbe1edbd3ae8f59b401091dce44b3f,
             0x1fbf16327e33e98390c9c6bc7a425d68de8b12819500587f9586dd2426858479,
             0x587c5a87a432780f05d90ebcf1ce0c18f15177be1defaf6eeddfe4369e231421,
             0x119a8a6e3e535cef19aa5d633aea2f64ec03212d488b4d172f9a486d83fe3266,
             0x5e3b6f5eb1a4bafda7de1bbad8beabce8fff1b0f03504019ad1d3d41069700f1,
             0x04416d869c7ca041b2408ed5be0cf0fc040cc835fb7a5be44b545a7e2a15349b,
             0x4f37aec443a63c0456f6f158f66e3a798d6a9ba0c17041610e3ceb80db45eae0,
             0x20434386cec9550780e4172bbee455047b99d29cf4d790b6c4043451e09451f4,
             0x125f813d2a806ac5422dbe8717c66d327b9938cc84644ec561b74970e42661ef,
             0x5eea97fc0ad32452565c99bfcc7fd2e6a3533f167d84f0012d1c41d17ebc3597,
             0x1d9b469bd9b6883efe4518b89dca48b1e12e91ef784f64537b7b7bcb1df0fd4e,
             0x6fbe6da7614642c36eeccb995dc91f84f57ee04bf0c673f230b80ffb15d8e5dc,
             0x46a3e037e2b6c1960bf007594ac283945b31d18c7da714cdb101bfa707480eea,
             0x44ad3fa5dac1a1877feaa6935e8909ccdbb6b2c26def1278519b5b7321fcb261,
             0x30cafce57f7d9b8d8b19749642351f87fd9ae54562fb099f6c49c6fcacd8d1d7,
             0x70c979e7e5950d154c9c338ee4303fc2274577cfd0ae8ad6cd873ad3ad803400,
             0x1aef11568244916b06eb40ff23d6f05e36fe1ff549c4a9c72422a699a7800d2b,
             0x76279edbaf0ad323837a4233717e1abcbe4ea2b4a5efea5034e7bbb5e6215356]
    p252 := 0x1e72337d77fc024f8f821b61e1a2a6836ad9f1fbee44020e835d9b545f87b4ff
    pt   := ⟨0x5375fe52bc22ffe41e242f75fc9f808ddf60dbf1e6a40c5cc5c514a85422d0a8,
             0x41ae6d4eb99b493976f87f9c462b469e803f683d810fd3a91a12b8f02202a798,
             1,
             0x5412d60f9fe774bebe29787625a644f01cc6cb8612f0da12f69082a839840d98⟩ }

private theorem selfSigR_validB :
    let c := selfSigRCert
    checkDecodeNatNonSmallOrder (leBytesToNat (bao1xBoot0SelfSigBytes.take 32))
      c.uv7 c.ws c.p252 c.pt = true := by decide

private theorem rfc8032AbcPk_validB :
    let c := rfc8032AbcPkCert
    checkDecodeNatNonSmallOrder (leBytesToNat rfc8032phAbcPk)
      c.uv7 c.ws c.p252 c.pt = true := by decide

private theorem rfc8032AbcR_validB :
    let c := rfc8032AbcRCert
    checkDecodeNatNonSmallOrder (leBytesToNat (rfc8032phAbcSig.take 32))
      c.uv7 c.ws c.p252 c.pt = true := by decide

/-- **Production `bao1x-boot0.img` Self-Signature Cryptographic Header & Point Certificate:**
Directly on the exact `93,296`-byte `bao1x-boot0.img` binary:
- Header `aad_len = 37` (`0x0044`), `signed_len = 93,164` (`0x0090`, `0x84 + 93164 = 93296`),
- Self-signature nonce `R` (`0x0004..0x0024`) decodes canonically via `edPointDecode` onto
  Curve25519, round-trips under `edPointEncode`, and is non-small-order (`¬ edIsSmallOrder R`),
- Self-signature scalar `S` (`0x0024..0x0044`) is strictly canonical (`S < edL`),
- `ed25519VerifyStrictSpec` under burned-in production root key slot `0` (`"bao1"`) on any
  message `msg` reduces directly to the single curve-group equation `[8][S]B ≡ [8]R + [8][h]A`. -/
theorem bao1xBoot0_self_sig_header_and_points_valid :
    boot0U32At 0x44 = 37#32 ∧
    boot0U32At 0x90 = 93164#32 ∧
    bao1xBoot0SelfAadBytes.length = 37 ∧
    ∃ A R : ExtPoint,
      edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk) = some A ∧
      A.Valid ∧ ¬ edIsSmallOrder A ∧
      edPointDecode (bao1xBoot0SelfSigBytes.take 32) = some R ∧
      R.Valid ∧ edPointEncode R = bao1xBoot0SelfSigBytes.take 32 ∧ ¬ edIsSmallOrder R ∧
      leBytesToNat (bao1xBoot0SelfSigBytes.drop 32) < edL ∧
      (∀ msg : List UInt8,
        let S := leBytesToNat (bao1xBoot0SelfSigBytes.drop 32)
        let pk0 := bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk
        let h := leBytesToNat (sha512 ([] ++ bao1xBoot0SelfSigBytes.take 32 ++ pk0 ++ msg)) % edL
        (edPointMul8 (edScalarmult S edPointBase)).Equiv
          (edPointAdd (edPointMul8 R) (edPointMul8 (edScalarmult h A))) →
        ed25519VerifyStrictSpec pk0 bao1xBoot0SelfSigBytes msg) := by
  obtain ⟨A, hDecA, hVA, _, _, hNSA, _⟩ := bao1xBoot0_pubkeys_valid_ed25519 ⟨0, by decide⟩
  obtain ⟨hDecR, hVR, _, hEncR, hNSR⟩ :=
    checkDecodeNatNonSmallOrder_sound (by decide) rfl selfSigR_validB
  have hS : leBytesToNat (bao1xBoot0SelfSigBytes.drop 32) < edL :=
    Nat.blt_eq.mp (by decide)
  refine ⟨by decide, by decide, by decide, A, selfSigRCert.pt,
          hDecA, hVA, hNSA, hDecR, hVR, hEncR, hNSR, hS, ?_⟩
  intro msg S pk0 h hEq
  exact ⟨bv256ToLEBytes_length _, by decide, A, selfSigRCert.pt,
         hDecA, hDecR, fun _ => ⟨hNSA, hNSR⟩, hS, hEq⟩

/-- **Official RFC 8032 §7.3 Ed25519ph (`msg = "abc"`, `ctx = []`) Vector Certificate:**
Proves in Lean's kernel directly against `Ed25519.Spec` that:
- `pk` and `R` both decode canonically onto Curve25519 (`Valid`, `edPointEncode` round-trip)
  and are non-small-order (`¬ edIsSmallOrder A`, `¬ edIsSmallOrder R`),
- `S < edL` is strictly canonical,
- `(ed25519phDom2 1 []).length = 34`, and
- `ed25519phVerifyStrictSpec rfc8032phAbcPk rfc8032phAbcSig [] [0x61, 0x62, 0x63]`
  holds whenever `[8][S]B ≡ [8]R + [8][h]A`. -/
theorem rfc8032_ed25519ph_abc_points_valid :
    (ed25519phDom2 1 []).length = 34 ∧
    ∃ A R : ExtPoint,
      edPointDecode rfc8032phAbcPk = some A ∧
      A.Valid ∧ edPointEncode A = rfc8032phAbcPk ∧ ¬ edIsSmallOrder A ∧
      edPointDecode (rfc8032phAbcSig.take 32) = some R ∧
      R.Valid ∧ edPointEncode R = rfc8032phAbcSig.take 32 ∧ ¬ edIsSmallOrder R ∧
      leBytesToNat (rfc8032phAbcSig.drop 32) < edL ∧
      ((edPointMul8 (edScalarmult (leBytesToNat (rfc8032phAbcSig.drop 32)) edPointBase)).Equiv
        (edPointAdd (edPointMul8 R)
          (edPointMul8 (edScalarmult
            (leBytesToNat (sha512 (ed25519phDom2 1 [] ++ rfc8032phAbcSig.take 32 ++
              rfc8032phAbcPk ++ sha512 [0x61, 0x62, 0x63])) % edL) A))) →
        ed25519phVerifyStrictSpec rfc8032phAbcPk rfc8032phAbcSig [] [0x61, 0x62, 0x63]) := by
  obtain ⟨hDecA, hVA, _, hEncA, hNSA⟩ :=
    checkDecodeNatNonSmallOrder_sound (by decide) rfl rfc8032AbcPk_validB
  obtain ⟨hDecR, hVR, _, hEncR, hNSR⟩ :=
    checkDecodeNatNonSmallOrder_sound (by decide) rfl rfc8032AbcR_validB
  have hS : leBytesToNat (rfc8032phAbcSig.drop 32) < edL :=
    Nat.blt_eq.mp (by decide)
  refine ⟨by decide, rfc8032AbcPkCert.pt, rfc8032AbcRCert.pt,
          hDecA, hVA, hEncA, hNSA, hDecR, hVR, hEncR, hNSR, hS, ?_⟩
  intro hEq
  exact ⟨by decide, by decide, by decide, rfc8032AbcPkCert.pt, rfc8032AbcRCert.pt,
         hDecA, hDecR, fun _ => ⟨hNSA, hNSR⟩, hS, hEq⟩

end

/-! ## 4. Full 192-Byte `VerifyingKey` Layout & Real RFC 8032 Non-Vacuity Witnesses -/

public section

/-- `10`-limb radix-`25.5` decomposition of a natural number `< 2^255` into `10` LE `BitVec 32`
limbs matching `curve25519-dalek`'s `FieldElement2625` (widths `26, 25, 26, 25, ...`). -/
@[expose] def fe2625LimbsOfNat (n : Nat) : Fin 10 → BitVec 32
  | ⟨0, _⟩ => BitVec.ofNat 32 (n % 2 ^ 26)
  | ⟨1, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 26) % 2 ^ 25)
  | ⟨2, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 51) % 2 ^ 26)
  | ⟨3, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 77) % 2 ^ 25)
  | ⟨4, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 102) % 2 ^ 26)
  | ⟨5, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 128) % 2 ^ 25)
  | ⟨6, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 153) % 2 ^ 26)
  | ⟨7, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 179) % 2 ^ 25)
  | ⟨8, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 204) % 2 ^ 26)
  | ⟨9, _⟩ => BitVec.ofNat 32 ((n / 2 ^ 230) % 2 ^ 25)

private theorem nat_mod_pow_combine (x a b : Nat) :
    x % 2 ^ a + (x / 2 ^ a) % 2 ^ b * 2 ^ a = x % 2 ^ (a + b) := by
  rw [Nat.pow_add]
  have h1 : x % (2 ^ a * 2 ^ b) % 2 ^ a = x % 2 ^ a :=
    Nat.mod_mul_right_mod x (2 ^ a) (2 ^ b)
  have h2 : x % (2 ^ a * 2 ^ b) / 2 ^ a = (x / 2 ^ a) % 2 ^ b :=
    Nat.mod_mul_right_div_self x (2 ^ a) (2 ^ b)
  have h3 := Nat.mod_add_div (x % (2 ^ a * 2 ^ b)) (2 ^ a)
  rw [h1, h2, Nat.mul_comm (2 ^ a)] at h3
  exact h3

theorem fe2625Val_limbsOfNat {n : Nat} (hn : n < 2 ^ 255) :
    fe2625Val (fe2625LimbsOfNat n) = n := by
  have hMod : ∀ k m : Nat, 0 < m → m < 2 ^ 32 → (BitVec.ofNat 32 (k % m)).toNat = k % m :=
    fun k m h0 hm => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt k h0) hm)]
  unfold fe2625Val fe2625LimbsOfNat
  dsimp only
  rw [hMod _ (2 ^ 26) (by decide) (by decide), hMod _ (2 ^ 25) (by decide) (by decide),
      hMod _ (2 ^ 26) (by decide) (by decide), hMod _ (2 ^ 25) (by decide) (by decide),
      hMod _ (2 ^ 26) (by decide) (by decide), hMod _ (2 ^ 25) (by decide) (by decide),
      hMod _ (2 ^ 26) (by decide) (by decide), hMod _ (2 ^ 25) (by decide) (by decide),
      hMod _ (2 ^ 26) (by decide) (by decide), hMod _ (2 ^ 25) (by decide) (by decide)]
  rw [nat_mod_pow_combine n 26 25,
      show (26 + 25 : Nat) = 51 by decide, nat_mod_pow_combine n 51 26,
      show (51 + 26 : Nat) = 77 by decide, nat_mod_pow_combine n 77 25,
      show (77 + 25 : Nat) = 102 by decide, nat_mod_pow_combine n 102 26,
      show (102 + 26 : Nat) = 128 by decide, nat_mod_pow_combine n 128 25,
      show (128 + 25 : Nat) = 153 by decide, nat_mod_pow_combine n 153 26,
      show (153 + 26 : Nat) = 179 by decide, nat_mod_pow_combine n 179 25,
      show (179 + 25 : Nat) = 204 by decide, nat_mod_pow_combine n 204 26,
      show (204 + 26 : Nat) = 230 by decide, nat_mod_pow_combine n 230 25,
      show (230 + 25 : Nat) = 255 by decide]
  exact Nat.mod_eq_of_lt hn

/-- `40`-byte `curve25519-dalek` `FieldElement2625` at `ptr` in `dmem`: `10` LE `u32` limbs,
each strictly bounded below `2 ^ 26` (matching `FieldElement2625::mul`'s accumulator bound and
`bao1xBoot0_decompress_correct`'s `Fe2625TightBound`), evaluating mod `p25519` to `val % p25519`. -/
@[expose] def MemHasFe2625 (dmem : Mem 32) (ptr : BitVec 32) (val : Nat) : Prop :=
  ∃ limbs : Fin 10 → BitVec 32,
    (∀ i : Fin 10, memLoadU32 dmem (ptr + BitVec.ofNat 32 (4 * i.val)) (limbs i)) ∧
    (∀ i : Fin 10, (limbs i).toNat < 2 ^ 26) ∧
    fe2625Val limbs % p25519 = val % p25519

/-- `160`-byte `curve25519-dalek` `EdwardsPoint` `(X, Y, Z, T)` at `ptr` in `dmem` (`4 × 40` B),
projectively equivalent to `A` modulo `p25519`. -/
@[expose] def MemHasExtPoint160 (dmem : Mem 32) (ptr : BitVec 32) (A : ExtPoint) : Prop :=
  ∃ P : ExtPoint,
    P.OnCurve ∧ P.Z ≠ 0 ∧ P.Equiv A ∧
    MemHasFe2625 dmem ptr P.X ∧
    MemHasFe2625 dmem (ptr + 40#32) P.Y ∧
    MemHasFe2625 dmem (ptr + 80#32) P.Z ∧
    MemHasFe2625 dmem (ptr + 120#32) P.T

/-- Full `192`-byte `ed25519_dalek::VerifyingKey` memory invariant at `vkPtr` in `dmem`:
1. `[vkPtr, vkPtr + 32)` stores the 32-byte compressed `pk` (`memLoadPk32`),
2. `pk` canonically decodes via `Ed25519.edPointDecode` to `A : ExtPoint`, and
3. `[vkPtr + 32, vkPtr + 192)` stores the pre-decompressed `160`-byte `EdwardsPoint` `A`
   (`MemHasExtPoint160`), ruling out mismatched `(compressed, point)` forgery inputs. -/
@[expose] def MemHasVerifyingKey (dmem : Mem 32) (vkPtr : BitVec 32) (pk : BitVec 256) : Prop :=
  memLoadPk32 dmem vkPtr pk ∧
  ∃ A : ExtPoint,
    edPointDecode (bv256ToLEBytes pk) = some A ∧
    MemHasExtPoint160 dmem (vkPtr + 32#32) A

/-- Four little-endian bytes of a 32-bit word. -/
@[expose] def u32LEBytes (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofBitVec (w.setWidth 8),
    UInt8.ofBitVec ((w >>> 8).setWidth 8),
    UInt8.ofBitVec ((w >>> 16).setWidth 8),
    UInt8.ofBitVec ((w >>> 24).setWidth 8) ]

/-- `40`-byte LE serialization of `fe2625LimbsOfNat n`. -/
@[expose] def fe2625Bytes (n : Nat) : List UInt8 :=
  (List.finRange 10).flatMap fun i => u32LEBytes (fe2625LimbsOfNat n i)

/-- `160`-byte LE serialization of `EdwardsPoint` `(X, Y, Z, T)`. -/
@[expose] def extPoint160Bytes (A : ExtPoint) : List UInt8 :=
  fe2625Bytes A.X ++ fe2625Bytes A.Y ++ fe2625Bytes A.Z ++ fe2625Bytes A.T

/-- `192`-byte LE serialization of `ed25519_dalek::VerifyingKey` (`pk ++ (X, Y, Z, T)`). -/
@[expose] def verifyingKey192Bytes (pk : BitVec 256) (A : ExtPoint) : List UInt8 :=
  bv256ToLEBytes pk ++ extPoint160Bytes A

private theorem fe2625Bytes_length (n : Nat) : (fe2625Bytes n).length = 40 := by
  unfold fe2625Bytes
  have hlen : ∀ (xs : List (Fin 10)),
      (xs.flatMap fun i => u32LEBytes (fe2625LimbsOfNat n i)).length = 4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h4 : ∀ w, (u32LEBytes w).length = 4 := fun _ => rfl
      rw [h4]; omega
  rw [hlen]; decide

private theorem verifyingKey192Bytes_length (pk : BitVec 256) (A : ExtPoint) :
    (verifyingKey192Bytes pk A).length = 192 := by
  unfold verifyingKey192Bytes extPoint160Bytes
  simp only [List.length_append, bv256ToLEBytes_length, fe2625Bytes_length]

private theorem u32LEBytes_getD (w : BitVec 32) (j : Nat) (hj : j < 4) :
    (u32LEBytes w).getD j 0 = UInt8.ofBitVec ((w >>> (8 * j)).setWidth 8) := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp [u32LEBytes]

private theorem int_ofBytes_u32LE (w : BitVec 32) :
    Int.ofBytes (u32LEBytes w) = (w.toNat : Int) := by
  unfold u32LEBytes Int.ofBytes
  simp only [List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  have hb : ∀ (k : Nat), (UInt8.ofBitVec ((w >>> k).setWidth 8)).toNat =
      (w.toNat / 2 ^ k) % 256 := fun k => by
    change ((w >>> k).setWidth 8).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := w.isLt
  have h0 := hb 0; have h8 := hb 8; have h16 := hb 16; have h24 := hb 24
  simp only [Nat.pow_zero, Nat.div_one, BitVec.ushiftRight_zero] at h0
  omega

private theorem natToLEBytes_get (len n i : Nat) (hi : i < len) :
    (natToLEBytes len n)[i]'(by rw [natToLEBytes_length]; exact hi) =
      UInt8.ofNat ((n / 2 ^ (8 * i)) % 256) := by
  induction len generalizing n i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [natToLEBytes]
    | succ j =>
      simp only [natToLEBytes, List.getElem_cons_succ]
      rw [ih (n / 256) j (by omega)]
      have hdiv : n / 256 / 2 ^ (8 * j) = n / 2 ^ (8 * (j + 1)) := by
        rw [Nat.div_div_eq_div_mul, show 256 * 2 ^ (8 * j) = 2 ^ (8 * (j + 1)) by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega]
      rw [hdiv]

private theorem fe2625Bytes_get (n : Nat) (i : Fin 10) (j : Nat) (hj : j < 4) :
    (fe2625Bytes n)[4 * i.val + j]'(by rw [fe2625Bytes_length]; omega) =
      (u32LEBytes (fe2625LimbsOfNat n i))[j]'(by change j < 4; exact hj) := by
  have hgen : ∀ (f : Fin 10 → List UInt8) (hf : ∀ k, (f k).length = 4)
      (xs : List (Fin 10)) (pos : Nat) (hpos : pos < xs.length),
        (xs.flatMap f)[4 * pos + j]'(by
          have hl : ∀ ys : List (Fin 10), (ys.flatMap f).length = 4 * ys.length := by
            intro ys; induction ys with
            | nil => rfl
            | cons y yt ihy => simp only [List.flatMap_cons, List.length_append, hf, ihy,
                List.length_cons]; omega
          rw [hl]; omega) = (f xs[pos])[j]'(by rw [hf]; exact hj) := by
    intro f hf xs
    induction xs with
    | nil => intro _ h; cases h
    | cons x xt ih =>
      intro pos hpos
      cases pos with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hf]; exact hj)]
      | succ p =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hf]; omega)]
        have heq : 4 * (p + 1) + j - (f x).length = 4 * p + j := by rw [hf]; omega
        simpa [heq] using ih p (by simpa using hpos)
  have hfin : (List.finRange 10)[i.val]'(by rw [List.length_finRange]; exact i.isLt) = i :=
    List.getElem_finRange i.isLt
  have hres := hgen (fun k => u32LEBytes (fe2625LimbsOfNat n k)) (fun _ => rfl)
    (List.finRange 10) i.val (by rw [List.length_finRange]; exact i.isLt)
  simpa [fe2625Bytes, hfin] using hres

private theorem memLoadU32_of_at_slice (bs : List UInt8) (base : BitVec 32) (off : Nat)
    (w : BitVec 32) (hlen : bs.length ≤ 2 ^ 32) (hOff : off + 4 ≤ bs.length)
    (hBytes : ∀ (j : Nat) (hj : j < 4), bs[off + j]'(by omega) =
      (u32LEBytes w)[j]'(by change j < 4; exact hj)) :
    memLoadU32 (bs.At base) (base + BitVec.ofNat 32 off) w := by
  unfold memLoadU32
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  have hstep : ∀ (j : Nat) (hj : j < 4),
      (bs.At base).get? (base + BitVec.ofNat 32 off + BitVec.ofNat 32 j) =
      some ((u32LEBytes w)[j]'(by change j < 4; exact hj)) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, get?_At_idx bs base (off + j) (by omega) hlen,
      List.getElem?_eq_getElem (by omega), hBytes j hj]
  have h0 := hstep 0 (by decide); have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide); have h3 := hstep 3 (by decide)
  simp only [BitVec.add_zero] at h0
  change (([0, 1, 2, 3].map fun j =>
    (bs.At base).get? (base + BitVec.ofNat 32 off + BitVec.ofNat 32 j)).mapM id).map Int.ofBytes =
    some (w.toNat : Int)
  simp only [List.map_cons, List.map_nil, BitVec.add_zero, h0, h1, h2, h3,
    List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.map_some, Option.some.injEq]
  exact int_ofBytes_u32LE w

private theorem fe2625LimbsOfNat_lt (n : Nat) (i : Fin 10) :
    (fe2625LimbsOfNat n i).toNat < 2 ^ 26 := by
  have hMod : ∀ k m : Nat, 0 < m → m ≤ 2 ^ 26 → (BitVec.ofNat 32 (k % m)).toNat < 2 ^ 26 :=
    fun k m h0 hm => by
      have hLt : k % m < m := Nat.mod_lt k h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => exact hMod _ (2 ^ 26) (by decide) (by decide)
  | 1 => exact hMod _ (2 ^ 25) (by decide) (by decide)
  | 2 => exact hMod _ (2 ^ 26) (by decide) (by decide)
  | 3 => exact hMod _ (2 ^ 25) (by decide) (by decide)
  | 4 => exact hMod _ (2 ^ 26) (by decide) (by decide)
  | 5 => exact hMod _ (2 ^ 25) (by decide) (by decide)
  | 6 => exact hMod _ (2 ^ 26) (by decide) (by decide)
  | 7 => exact hMod _ (2 ^ 25) (by decide) (by decide)
  | 8 => exact hMod _ (2 ^ 26) (by decide) (by decide)
  | 9 => exact hMod _ (2 ^ 25) (by decide) (by decide)
  | _ + 10 => omega

private theorem memHasFe2625_of_at_slice (bs : List UInt8) (base : BitVec 32) (off n : Nat)
    (hlen : bs.length ≤ 2 ^ 32) (hOff : off + 40 ≤ bs.length) (hn : n < 2 ^ 255)
    (hSlice : ∀ (idx : Nat) (hidx : idx < 40), bs[off + idx]'(by omega) =
      (fe2625Bytes n)[idx]'(by rw [fe2625Bytes_length]; exact hidx)) :
    MemHasFe2625 (bs.At base) (base + BitVec.ofNat 32 off) n := by
  refine ⟨fe2625LimbsOfNat n, fun i => ?_, fe2625LimbsOfNat_lt n, by rw [fe2625Val_limbsOfNat hn]⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine memLoadU32_of_at_slice bs base (off + 4 * i.val) (fe2625LimbsOfNat n i) hlen
    (by omega) fun j hj => ?_
  have h1 := hSlice (4 * i.val + j) (by omega)
  have h2 := fe2625Bytes_get n i j hj
  simpa [Nat.add_assoc] using h1.trans h2

/-- Generic zero-hypothesis constructor for full `192`-byte `MemHasVerifyingKey`: any canonical
Curve25519 point `A` decoded from `pk` is faithfully represented in `dmem :=
(verifyingKey192Bytes pk A).At vkPtr`. -/
theorem memHasVerifyingKey_of_valid (vkPtr : BitVec 32) (pk : BitVec 256) (A : ExtPoint)
    (hDec : edPointDecode (bv256ToLEBytes pk) = some A) :
    MemHasVerifyingKey ((verifyingKey192Bytes pk A).At vkPtr) vkPtr pk := by
  obtain ⟨hVA, _, _⟩ := edPointDecode_valid hDec
  have hLen : (verifyingKey192Bytes pk A).length = 192 := verifyingKey192Bytes_length pk A
  have hLenLe : (verifyingKey192Bytes pk A).length ≤ 2 ^ 32 := by rw [hLen]; decide
  have hP255 : p25519 < 2 ^ 255 := by decide
  have hPk32 : memLoadPk32 ((verifyingKey192Bytes pk A).At vkPtr) vkPtr pk := by
    intro i hi
    unfold memLoadU8
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind]
    have hGet : ((verifyingKey192Bytes pk A).At vkPtr).get? (vkPtr + BitVec.ofNat 32 i) =
        some ((bv256ToLEBytes pk)[i]'(by rw [bv256ToLEBytes_length]; exact hi)) := by
      rw [get?_At_idx _ vkPtr i (by omega) hLenLe,
          List.getElem?_eq_getElem (by rw [hLen]; omega)]
      unfold verifyingKey192Bytes
      rw [List.getElem_append_left (by rw [bv256ToLEBytes_length]; exact hi)]
    rw [hGet]
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, Int.ofBytes,
      List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
    unfold bv256ToLEBytes
    rw [natToLEBytes_get 32 pk.toNat i hi]
    have hExt : (pk.extractLsb' (8 * i) 8).toNat = (pk.toNat / 2 ^ (8 * i)) % 256 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [hExt]; simp
  have hX : MemHasFe2625 ((verifyingKey192Bytes pk A).At vkPtr) (vkPtr + 32#32) A.X := by
    refine memHasFe2625_of_at_slice (verifyingKey192Bytes pk A) vkPtr 32 A.X hLenLe
      (by rw [hLen]; decide) (Nat.lt_trans hVA.1.1 hP255) fun idx hidx => ?_
    simp only [verifyingKey192Bytes, extPoint160Bytes, List.append_assoc]
    rw [List.getElem_append_right (by rw [bv256ToLEBytes_length]; omega)]
    simp only [bv256ToLEBytes_length, show 32 + idx - 32 = idx by omega]
    rw [List.getElem_append_left (by rw [fe2625Bytes_length]; exact hidx)]
  have hY : MemHasFe2625 ((verifyingKey192Bytes pk A).At vkPtr) (vkPtr + 72#32) A.Y := by
    refine memHasFe2625_of_at_slice (verifyingKey192Bytes pk A) vkPtr 72 A.Y hLenLe
      (by rw [hLen]; decide) (Nat.lt_trans hVA.1.2.1 hP255) fun idx hidx => ?_
    simp only [verifyingKey192Bytes, extPoint160Bytes, List.append_assoc]
    rw [List.getElem_append_right (by rw [bv256ToLEBytes_length]; omega)]
    simp only [bv256ToLEBytes_length, show 72 + idx - 32 = 40 + idx by omega]
    rw [List.getElem_append_right (by rw [fe2625Bytes_length]; omega)]
    simp only [fe2625Bytes_length, show 40 + idx - 40 = idx by omega]
    rw [List.getElem_append_left (by rw [fe2625Bytes_length]; exact hidx)]
  have hZ : MemHasFe2625 ((verifyingKey192Bytes pk A).At vkPtr) (vkPtr + 112#32) A.Z := by
    refine memHasFe2625_of_at_slice (verifyingKey192Bytes pk A) vkPtr 112 A.Z hLenLe
      (by rw [hLen]; decide) (Nat.lt_trans hVA.1.2.2.1 hP255) fun idx hidx => ?_
    simp only [verifyingKey192Bytes, extPoint160Bytes, List.append_assoc]
    rw [List.getElem_append_right (by rw [bv256ToLEBytes_length]; omega)]
    simp only [bv256ToLEBytes_length, show 112 + idx - 32 = 80 + idx by omega]
    rw [List.getElem_append_right (by rw [fe2625Bytes_length]; omega)]
    simp only [fe2625Bytes_length, show 80 + idx - 40 = 40 + idx by omega]
    rw [List.getElem_append_right (by rw [fe2625Bytes_length]; omega)]
    simp only [fe2625Bytes_length, show 40 + idx - 40 = idx by omega]
    rw [List.getElem_append_left (by rw [fe2625Bytes_length]; exact hidx)]
  have hT : MemHasFe2625 ((verifyingKey192Bytes pk A).At vkPtr) (vkPtr + 152#32) A.T := by
    refine memHasFe2625_of_at_slice (verifyingKey192Bytes pk A) vkPtr 152 A.T hLenLe
      (by rw [hLen]; decide) (Nat.lt_trans hVA.1.2.2.2.1 hP255) fun idx hidx => ?_
    simp only [verifyingKey192Bytes, extPoint160Bytes, List.append_assoc]
    rw [List.getElem_append_right (by rw [bv256ToLEBytes_length]; omega)]
    simp only [bv256ToLEBytes_length, show 152 + idx - 32 = 120 + idx by omega]
    rw [List.getElem_append_right (by rw [fe2625Bytes_length]; omega)]
    simp only [fe2625Bytes_length, show 120 + idx - 40 = 80 + idx by omega]
    rw [List.getElem_append_right (by rw [fe2625Bytes_length]; omega)]
    simp only [fe2625Bytes_length, show 80 + idx - 40 = 40 + idx by omega]
    rw [List.getElem_append_right (by rw [fe2625Bytes_length]; omega)]
    simp only [fe2625Bytes_length, show 40 + idx - 40 = idx by omega]
  refine ⟨hPk32, A, hDec, A, hVA.1, hVA.2, ⟨rfl, rfl⟩, hX, ?_, ?_, ?_⟩
  · simpa only [BitVec.add_assoc, show (32#32 : BitVec 32) + 40#32 = 72#32 by decide] using hY
  · simpa only [BitVec.add_assoc, show (32#32 : BitVec 32) + 80#32 = 112#32 by decide] using hZ
  · simpa only [BitVec.add_assoc, show (32#32 : BitVec 32) + 120#32 = 152#32 by decide] using hT

/-- **Zero-Hypothesis 192-Byte `VerifyingKey` Non-Vacuity for ALL 4 Burned-in Root Keys
(`memHasVerifyingKey_nonvacuous_boot0_pubkeys`, `<= std3`):**
For every burned-in root key slot `k : Fin 4` in `bao1x-boot0.img` and any SRAM address `vkPtr`,
constructs a concrete `dmem : Mem 32` satisfying full 192-byte `MemHasVerifyingKey` AND
`rfc8032Ed25519phStrictOracle.validPubkey`. -/
theorem memHasVerifyingKey_nonvacuous_boot0_pubkeys (vkPtr : BitVec 32) :
    ∀ k : Fin 4,
      ∃ dmem : Mem 32,
        MemHasVerifyingKey dmem vkPtr (bao1xBoot0Pubkeys k).pk ∧
        rfc8032Ed25519phStrictOracle.validPubkey (bao1xBoot0Pubkeys k).pk := by
  intro k
  obtain ⟨A, hDec, _, _, _, _, hStrict⟩ := bao1xBoot0_pubkeys_valid_ed25519 k
  exact ⟨(verifyingKey192Bytes (bao1xBoot0Pubkeys k).pk A).At vkPtr,
    memHasVerifyingKey_of_valid vkPtr (bao1xBoot0Pubkeys k).pk A hDec, hStrict⟩

/-! ### Real Zero-Hypothesis RFC 8032 Strict Ed25519ph Non-Vacuity Witness -/

/-- Canonical 32-byte little-endian encoding of RFC 8032 basepoint `B = edPointBase`. -/
@[expose] def rfc8032DemoPk : BitVec 256 :=
  0x6666666666666666666666666666666666666666666666666666666666666658#256

/-- Valid strict RFC 8032 Ed25519ph signature `(R = enc B, S = (1 + h) mod L)` on `payload = []`
under public key `rfc8032DemoPk = enc B`. -/
@[expose] def rfc8032DemoSig : BitVec 512 :=
  0x0c62c6904da528c7c1557bf811131169c6ae1418217034456baea1ffb6bf7d49#256 ++ rfc8032DemoPk

private def rfc8032DemoH : Nat :=
  0x0c62c6904da528c7c1557bf811131169c6ae1418217034456baea1ffb6bf7d48

private def rfc8032DemoS : Nat :=
  0x0c62c6904da528c7c1557bf811131169c6ae1418217034456baea1ffb6bf7d49

private def rfc8032BaseCert : PkDecodeCert :=
  { uv7  := 0x2837014753370e0caab49cee60ac636b8b9e0e1f938e36d0a7895540b0a05008
    ws   := [0x64c36e53309338a1d7d885f257f57adfb1bb487886ca2a64094b95c0f96b7878,
             0x2b150786dd7ba8a928d0baa80305a89d1f5c933fa834976ceb118d978d3a1f0e,
             0x6aef5ba0bbd28c038c121bad303debd54106ee9e2e07d71cd1bef449c84c557f,
             0x0a1b0975a49b4d79c84415bb332cb76057c753b933522b0c6ee7936618962db3,
             0x5c3e5d27f7a3fce4bc86788c45d63a5e030954872a4de664ca0b97b2150167a2,
             0x56517737e1760f49a81dd3b167674b2c929ae41ca6efb54d1c44f15ddba621bc,
             0x0806ee86b74b4eaeb6b21a391d9767bf362c34fc52873bee38755b1b16c1e9b9,
             0x333616bbd6c29bbc8b5b0fa58b2b71bb925c15efd2a277bba66f1ec79b40b9c3,
             0x7513c98e642001cc23a17b4ac94f56c4e42c2fe03b37ec200a6601e97e395d60,
             0x760092a1cb5bbb1640b823e5fa3d6f035e52841e562c35ac1c9ce5e6af9a45cb,
             0x4a956d6ed9002d3e74c9fa9bed0696c0004b97fda53d330d5b3467acab24e478,
             0x53ef797595bec498417648ce8c28c7cf000d0d3918fe79863405b15d2db8f4e2,
             0x25195fbbb853dd9dbefcf559e7383654386d4b363f3c015e8820b45a03264ff5,
             0x35050ef7064487dd54e85cc76c118e8d4d587ab38a33e2d72b98a7a76f4a116b,
             0x1226114811f121004b0333d9bcdcf91bda1500b6d6197f884a2cdea4e765166f,
             0x53e8d7a624a88e65442286d768bb2d1e2e0d5dd26e8f001c48793b8461787c88,
             0x57f1be5b21674c7d22b0398983d0dc8913b08180b7d01b21cd5cb7366dc0f9ed,
             0x660111b3e2cac5e78c5b045cc9246ee1e8ddebbec74f118579081633837a57e0,
             0x1ed70facf371852671acaf6a11f933316121d6c2a198509254794328e8f024b9,
             0x147e5269eccf03b77ad241e04e376fe14fd731b3ee73d35d405715bdc6bcfe19,
             0x55bbcd8c9e7a33ac8595d07db9ea470e0c426ba98673460f43086322c5197d0a,
             0x271b5e17f3b11b727b6d92a9fc9b44235188fbf0eaa7340363b38ebb31ce108e,
             0x61faf3a6811ffe3d44d62aab022ef8e48309368ae23557858f87c3a0c44428a3,
             0x1c498bd3083ca758467de1fee89727fe5d0521e62f86a6bc6005e90519be3f6b,
             0x084320b8b1494edab8748ea764ff049b4fb60411165b0f986f17536bb3228ca8]
    p252 := 0x06538672abefadf7cd50e6b5f6b77950340be0a872606007486f39be49adfe0a
    pt   := edPointBase }

private def edPointEqB (P Q : ExtPoint) : Bool :=
  (P.X == Q.X) && (P.Y == Q.Y) && (P.Z == Q.Z) && (P.T == Q.T)

private theorem edPointEqB_eq {P Q : ExtPoint} (h : edPointEqB P Q = true) : P = Q := by
  rcases P with ⟨x1, y1, z1, t1⟩; rcases Q with ⟨x2, y2, z2, t2⟩
  unfold edPointEqB at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

private def edSmulStep (b : Bool) (P Q : ExtPoint) : ExtPoint :=
  let q2 := edPointDouble Q
  if b then edPointAdd q2 P else q2

private def edSmulChunk : Nat → Nat → Nat → ExtPoint → ExtPoint → ExtPoint
  | 0, _, _, _, Q => Q
  | n + 1, off, k, P, Q =>
      edSmulChunk n off k P (edSmulStep (((k >>> (n + off)) &&& 1) == 1) P Q)

private theorem edScalarmultAux_split : ∀ (a b k : Nat) (P Q : ExtPoint),
    edScalarmultAux (a + b) k P Q = edScalarmultAux b k P (edSmulChunk a b k P Q)
  | 0, _, _, _, _ => by simp [edSmulChunk]
  | a + 1, b, k, P, Q => by
      rw [Nat.succ_add]; dsimp only [edScalarmultAux, edSmulChunk, edSmulStep]
      have hBit : ((((k >>> (a + b)) &&& 1) == 1) = true) ↔ ((k / 2 ^ (a + b)) % 2 = 1) := by
        rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have hIte :
          (if (k / 2 ^ (a + b)) % 2 = 1 then edPointAdd (edPointDouble Q) P else edPointDouble Q) =
          (if (((k >>> (a + b)) &&& 1) == 1) = true then edPointAdd (edPointDouble Q) P
           else edPointDouble Q) := by
        by_cases hc : (k / 2 ^ (a + b)) % 2 = 1
        · rw [ite_eq_left hc, ite_eq_left (hBit.mpr hc)]
        · have hnf : ¬((((k >>> (a + b)) &&& 1) == 1) = true) := fun h => hc (hBit.mp h)
          rw [ite_eq_right hc, ite_eq_right hnf]
      rw [hIte]; exact edScalarmultAux_split a b k P _

private theorem edScalarmult_even_succ (h : Nat) (hEven : h % 2 = 0) (P : ExtPoint) :
    edScalarmult (h + 1) P = edPointAdd (edScalarmult h P) P := by
  have hAux : ∀ (n : Nat) (Q : ExtPoint), 0 < n →
      edScalarmultAux n (h + 1) P Q = edPointAdd (edScalarmultAux n h P Q) P := by
    intro n; induction n with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro Q _
      cases m with
      | zero =>
        dsimp only [edScalarmultAux]
        have h0 : (h / 2 ^ 0) % 2 = 0 := by simpa using hEven
        have h1 : ((h + 1) / 2 ^ 0) % 2 = 1 := by simp; omega
        rw [ite_eq_left h1, ite_eq_right (by omega : ¬(h / 2 ^ 0 % 2 = 1))]
      | succ k =>
        change edScalarmultAux (k + 1) (h + 1) P _ = edPointAdd (edScalarmultAux (k + 1) h P _) P
        have hDiv : (h + 1) / 2 ^ (k + 1) = h / 2 ^ (k + 1) := by
          have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hPow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have : (h + 1) / 2 = h / 2 := by omega
          rw [this]
        rw [hDiv]; exact ih _ (by omega)
  unfold edScalarmult
  exact hAux 256 edPointNeutral (by decide)

private def demoCkpt1 : ExtPoint :=
  ⟨0x6cade995eb83ef8fceb1ba93ec940abe906b2ee494dccac2de2b9dd3f47ad454,
   0x39ff929d9e2e1c05b0974fd5d544740443fb5c1ee1c20ef8977c8dd2bd0dd32e,
   0x5bceb2d48bbfad44e8f3569ad068597401126fea0f186656e9f4734487f40f79,
   0x61e302d8c7bc5754135e24a2db00ac4930cba3da4c68f5e08e2d91c2bfb24c63⟩
private def demoCkpt2 : ExtPoint :=
  ⟨0x24b866025a096ff352b4a145ed153242f3e03b172a0119cc067395854503d563,
   0x0415c480af9aceea109066d55a28a9dff789eb7327dfce88b5995cdb1a2cdfa0,
   0x45520477a4f5d35a3636f93c69fabb7ffc2dcdc6adcda4f44240cb08a7c411f9,
   0x28b7f9c7ab199a7126a8e07dd49ad39edf95fce685211d2a092e74629a879492⟩
private def demoCkpt3 : ExtPoint :=
  ⟨0x3d402b2821bf5a1a26b3ca15172fca191d05508f105bc5f0e489d3811c570a9b,
   0x49619509a241faf39e088fb7e55f12d9bdf0f7567f0bade304841e6deb452d71,
   0x59ce1ff5c7a4646c3308cfe32d1ab1840700cfc5ee83eb3710d5def9cf2e4f7f,
   0x3d0d1a649ff9b2f3e213e2e1e976fdcd9ec74388615361c18dab68b8e84617c3⟩
private def demoCkpt4 : ExtPoint :=
  ⟨0x5c6d8755e9967923304a4ab120c42c0f606e190847c62abca043044581ddb7a8,
   0x250590be47191977e16a2e6c538aa3651294cb31466b6cf130e17ec18e923e6a,
   0x381f2bf3cf03e3fd7768a2b588016ed11bc0b8cca5a783d49e029ce1272500d0,
   0x23989ff994e51ab7ccfac9241642b653c586a0c80953f32157c72a36744ed0bc⟩
private def demoCkpt5 : ExtPoint :=
  ⟨0x08b5a816a68b904726ccd8d070ee0e7cacc08c03ce7728960650a038df56e2cb,
   0x00af78756267aa81e9715bbe514370964d0f7cb0eef92315579bb057c6744cea,
   0x750625f324fe1c2ce78efd5f43f8f24800b954b82e91c8c379b89d9cc80cd6ce,
   0x043c310207f1490550de623f5ee4fc0c1c9aad5162d818e6b24d5d86b3895d82⟩
private def demoCkpt6 : ExtPoint :=
  ⟨0x0481cc2fdb17b19b5fdb683381f6de9d401779ab560791d39c7f7e6d74974b97,
   0x6747ac3b71f3b981585c0133e14d4af57211e069ec797a25b5e15a0adee35d91,
   0x1793fe401bf9f555f8c8a48d966ae637325e9a8d6f6ecae9a1b2cf82f3b7b3d4,
   0x0433c7231ea40da6ffdb7df59c1913b96aed74c6d2b2027d350eb0e5d2a55928⟩
private def demoCkpt7 : ExtPoint :=
  ⟨0x6094d5c06f3b4ba72a4b9fda47ecdfab4fa97fce62108d528bc58daa9ba9c267,
   0x051dc4a047a6c25b6101087a2e74dfda64c54241b4571e270d2a0628ee69f164,
   0x46c967d93de6f32b45cf03ebfdf8279f323e004713be64e2e99bf1c0e3fd1ad4,
   0x17f53b06e1d24c801071e05614b89fd5903aaa60435ed5f95a05de1547f088fa⟩
private def demoCkpt8 : ExtPoint :=
  ⟨0x79f7b61332990373c4f942ee353ac617714793dce65fccde13d7b61cb7efaffe,
   0x718998c84775eafe80490c5c53d1cc6b78f27516caa09b72f5533d46749af064,
   0x6ea653b888f96636f7bc3e36bef89349b7636208c7accccf6e0be46ca56c4a8a,
   0x26b63c0ccbc785f0dd9159ca0e8e042b3ba98ce0515caeda19f0ea134898f62b⟩

private def demoEmptyBlk : Block512 :=
  ⟨0x8000000000000000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
   0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩

private def demoChalBlk0 : Block512 :=
  ⟨0x5369674564323535#64, 0x3139206e6f204564#64, 0x323535313920636f#64, 0x6c6c6973696f6e73#64,
   0x0100586666666666#64, 0x6666666666666666#64, 0x6666666666666666#64, 0x6666666666666666#64,
   0x6666586666666666#64, 0x6666666666666666#64, 0x6666666666666666#64, 0x6666666666666666#64,
   0x6666cf83e1357eef#64, 0xb8bdf1542850d66d#64, 0x8007d620e4050b57#64, 0x15dc83f4a921d36c#64⟩

private def demoChalBlk1 : Block512 :=
  ⟨0xe9ce47d0d13c5d85#64, 0xf2b0ff8318d2877e#64, 0xec2f63b931bd4741#64, 0x7a81a538327af927#64,
   0xda3e800000000000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x510#64⟩

private def demoHDigest : List UInt8 :=
  LeanQbe.T.Examples.Crypto.Sha512.Spec.hexToBytes
    ("8e7b01c537c73d7b637666fabe923e9daddd007f67f22e7fda506f61911258e2" ++
     "4c1716f18ed9990061ab6ec812c025258229774b1f0d6a55dcf85d96cef1d90a")

private def block512EqB (a b : Block512) : Bool :=
  (a.w0 == b.w0) && (a.w1 == b.w1) && (a.w2 == b.w2) && (a.w3 == b.w3) &&
  (a.w4 == b.w4) && (a.w5 == b.w5) && (a.w6 == b.w6) && (a.w7 == b.w7) &&
  (a.w8 == b.w8) && (a.w9 == b.w9) && (a.w10 == b.w10) && (a.w11 == b.w11) &&
  (a.w12 == b.w12) && (a.w13 == b.w13) && (a.w14 == b.w14) && (a.w15 == b.w15)

private theorem block512EqB_eq {a b : Block512} (h : block512EqB a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  unfold block512EqB at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

private def demoChalMsgBytes : List UInt8 :=
  ed25519phDomStr ++ [1, 0] ++ ed25519_enc_B1 ++ ed25519_enc_B1 ++
  [ 0xcf, 0x83, 0xe1, 0x35, 0x7e, 0xef, 0xb8, 0xbd, 0xf1, 0x54, 0x28, 0x50, 0xd6, 0x6d, 0x80, 0x07,
    0xd6, 0x20, 0xe4, 0x05, 0x0b, 0x57, 0x15, 0xdc, 0x83, 0xf4, 0xa9, 0x21, 0xd3, 0x6c, 0xe9, 0xce,
    0x47, 0xd0, 0xd1, 0x3c, 0x5d, 0x85, 0xf2, 0xb0, 0xff, 0x83, 0x18, 0xd2, 0x87, 0x7e, 0xec, 0x2f,
    0x63, 0xb9, 0x31, 0xbd, 0x47, 0x41, 0x7a, 0x81, 0xa5, 0x38, 0x32, 0x7a, 0xf9, 0x27, 0xda, 0x3e ]

private def demoChalPadded : List UInt8 :=
  demoChalMsgBytes ++ [0x80] ++ List.replicate 77 0 ++
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x05, 0x10]

set_option maxRecDepth 4096 in
private theorem demo_sha512_empty : sha512 [] = nistSha512EmptyExpected := by
  have hPadEq : sha512Pad [] =
      [0x80] ++ List.replicate 111 0 ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    unfold sha512Pad sha512ZeroPadCount; decide
  have hLen : (sha512Pad []).length / 128 = 1 := by rw [hPadEq]; decide
  have hBlk : Block512.ofBytesBE (sha512Pad []) 0 = demoEmptyBlk := by
    rw [hPadEq]; exact block512EqB_eq (by decide)
  unfold sha512; dsimp only; rw [hLen]
  dsimp only [sha512CompressBlocks]; rw [hBlk, ← sha512Compress_unrolled_eq]
  exact beq_iff_eq.mp (by decide :
    ((initState512.add (sha512RoundsUnrolled 80 0 initState512 demoEmptyBlk)).toBytesBE ==
      nistSha512EmptyExpected) = true)

set_option maxRecDepth 4096 in
private theorem demo_sha512_chal :
    sha512 (ed25519phDom2 1 [] ++ (bv512ToLEBytes rfc8032DemoSig).take 32 ++
      bv256ToLEBytes rfc8032DemoPk ++ nistSha512EmptyExpected) = demoHDigest := by
  have hMsgEq : ed25519phDom2 1 [] ++ (bv512ToLEBytes rfc8032DemoSig).take 32 ++
      bv256ToLEBytes rfc8032DemoPk ++ nistSha512EmptyExpected = demoChalMsgBytes := by decide
  have hPadEq : sha512Pad demoChalMsgBytes = demoChalPadded := by
    have hL : demoChalMsgBytes.length = 162 := by decide
    unfold sha512Pad sha512ZeroPadCount demoChalPadded
    rw [hL]; decide
  have hLen : (sha512Pad demoChalMsgBytes).length / 128 = 2 := by rw [hPadEq]; decide
  have hBlk0 : Block512.ofBytesBE (sha512Pad demoChalMsgBytes) 0 = demoChalBlk0 := by
    rw [hPadEq]; exact block512EqB_eq (by decide)
  have hBlk1 : Block512.ofBytesBE (sha512Pad demoChalMsgBytes) 128 = demoChalBlk1 := by
    rw [hPadEq]; exact block512EqB_eq (by decide)
  rw [hMsgEq]; unfold sha512; dsimp only
  rw [hLen]; dsimp only [sha512CompressBlocks]
  rw [hBlk0, hBlk1, ← sha512Compress_unrolled_eq, ← sha512Compress_unrolled_eq]
  exact beq_iff_eq.mp (by decide :
    let s1 := initState512.add (sha512RoundsUnrolled 80 0 initState512 demoChalBlk0)
    ((s1.add (sha512RoundsUnrolled 80 0 s1 demoChalBlk1)).toBytesBE == demoHDigest) = true)

set_option maxRecDepth 4096 in
private theorem demo_smul_h : edScalarmult rfc8032DemoH edPointBase = demoCkpt8 := by
  have c1 : edSmulChunk 32 224 rfc8032DemoH edPointBase edPointNeutral = demoCkpt1 :=
    edPointEqB_eq (by decide)
  have c2 : edSmulChunk 32 192 rfc8032DemoH edPointBase demoCkpt1 = demoCkpt2 :=
    edPointEqB_eq (by decide)
  have c3 : edSmulChunk 32 160 rfc8032DemoH edPointBase demoCkpt2 = demoCkpt3 :=
    edPointEqB_eq (by decide)
  have c4 : edSmulChunk 32 128 rfc8032DemoH edPointBase demoCkpt3 = demoCkpt4 :=
    edPointEqB_eq (by decide)
  have c5 : edSmulChunk 32 96 rfc8032DemoH edPointBase demoCkpt4 = demoCkpt5 :=
    edPointEqB_eq (by decide)
  have c6 : edSmulChunk 32 64 rfc8032DemoH edPointBase demoCkpt5 = demoCkpt6 :=
    edPointEqB_eq (by decide)
  have c7 : edSmulChunk 32 32 rfc8032DemoH edPointBase demoCkpt6 = demoCkpt7 :=
    edPointEqB_eq (by decide)
  have c8 : edSmulChunk 32 0 rfc8032DemoH edPointBase demoCkpt7 = demoCkpt8 :=
    edPointEqB_eq (by decide)
  unfold edScalarmult
  rw [show (256 : Nat) = 32 + 224 by decide, edScalarmultAux_split, c1,
      show (224 : Nat) = 32 + 192 by decide, edScalarmultAux_split, c2,
      show (192 : Nat) = 32 + 160 by decide, edScalarmultAux_split, c3,
      show (160 : Nat) = 32 + 128 by decide, edScalarmultAux_split, c4,
      show (128 : Nat) = 32 + 96 by decide, edScalarmultAux_split, c5,
      show (96 : Nat) = 32 + 64 by decide, edScalarmultAux_split, c6,
      show (64 : Nat) = 32 + 32 by decide, edScalarmultAux_split, c7,
      show (32 : Nat) = 32 + 0 by decide, edScalarmultAux_split, c8]
  rfl

/-- **Zero-Hypothesis Real RFC 8032 Strict Ed25519ph Non-Vacuity Witness
(`rfc8032_strict_sig_nonvacuous`, `<= std3`):**
Proves unconditionally in Lean's kernel that concrete `(rfc8032DemoPk, rfc8032DemoSig)`
(`A = R = edPointBase`, `S = (1 + h) mod edL`, `payload = []`) satisfies BOTH
`rfc8032Ed25519phStrictOracle` AND `rfc8032Ed25519phOracle` (real non-trivial RFC 8032 curve
verification `[8S]B ≡ [8]R + [8h]A`, non-small-order `A`/`R`, canonical `S < edL`, plus concrete
192-byte `MemHasVerifyingKey`), proving non-vacuity far beyond `acceptAllSigOracle`! -/
theorem rfc8032_strict_sig_nonvacuous (dmemImg : Mem 32) :
    rfc8032Ed25519phStrictOracle.validPubkey rfc8032DemoPk ∧
    rfc8032Ed25519phStrictOracle.sigAccepted rfc8032DemoPk rfc8032DemoSig
      BOOT1_START 0#32 0#32 dmemImg ∧
    rfc8032Ed25519phOracle.validPubkey rfc8032DemoPk ∧
    rfc8032Ed25519phOracle.sigAccepted rfc8032DemoPk rfc8032DemoSig
      BOOT1_START 0#32 0#32 dmemImg ∧
    (∃ dmemVk : Mem 32, MemHasVerifyingKey dmemVk 0x611f_0000#32 rfc8032DemoPk) := by
  have hBaseB : checkDecodeNatNonSmallOrder rfc8032DemoPk.toNat
      rfc8032BaseCert.uv7 rfc8032BaseCert.ws rfc8032BaseCert.p252 rfc8032BaseCert.pt = true := by
    decide
  obtain ⟨hDecB, _, _, _, hNSB⟩ := checkDecodeNatNonSmallOrder_sound
    (bv256ToLEBytes_length rfc8032DemoPk) (leBytesToNat_bv256ToLEBytes rfc8032DemoPk) hBaseB
  have hRBytes : (bv512ToLEBytes rfc8032DemoSig).take 32 = bv256ToLEBytes rfc8032DemoPk := by decide
  have hSLen : (bv512ToLEBytes rfc8032DemoSig).length = 64 := natToLEBytes_length 64 _
  have hSEq : leBytesToNat ((bv512ToLEBytes rfc8032DemoSig).drop 32) = rfc8032DemoS :=
    beq_iff_eq.mp (by decide)
  have hSLt : rfc8032DemoS < edL := Nat.blt_eq.mp (by decide)
  have hHEq : leBytesToNat demoHDigest % edL = rfc8032DemoH := beq_iff_eq.mp (by decide)
  have hGroup :
      (edPointMul8 (edScalarmult rfc8032DemoS edPointBase)).Equiv
        (edPointAdd (edPointMul8 edPointBase)
          (edPointMul8 (edScalarmult rfc8032DemoH edPointBase))) := by
    have hSucc : rfc8032DemoS = rfc8032DemoH + 1 := rfl
    rw [hSucc, edScalarmult_even_succ rfc8032DemoH (by decide) edPointBase, demo_smul_h]
    exact (edPointEquivB_iff _ _).mp (by decide)
  have hStrictSig : rfc8032Ed25519phStrictOracle.sigAccepted rfc8032DemoPk rfc8032DemoSig
      BOOT1_START 0#32 0#32 dmemImg := by
    refine ⟨[], rfl, (fun i hi => by cases hi), ?_⟩
    simp only [↓reduceIte]
    refine ⟨by decide, bv256ToLEBytes_length rfc8032DemoPk, hSLen, edPointBase, edPointBase,
      hDecB, by rw [hRBytes]; exact hDecB, fun _ => ⟨hNSB, hNSB⟩, ?_, ?_⟩
    · rw [hSEq]; exact hSLt
    · dsimp only
      rw [hSEq, demo_sha512_empty, demo_sha512_chal, hHEq]
      exact hGroup
  exact ⟨⟨edPointBase, hDecB, hNSB⟩, hStrictSig, ⟨edPointBase, hDecB⟩,
    rfc8032StrictOracle_refines_sig _ _ _ _ _ _ hStrictSig,
    ⟨(verifyingKey192Bytes rfc8032DemoPk edPointBase).At 0x611f_0000#32,
      memHasVerifyingKey_of_valid 0x611f_0000#32 rfc8032DemoPk edPointBase hDecB⟩⟩

end

/-! ## Axiom Audit (`<= std3`: strictly `propext`, `Classical.choice`, `Quot.sound`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.memHasVerifyingKey_nonvacuous_boot0_pubkeys'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memHasVerifyingKey_nonvacuous_boot0_pubkeys

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.rfc8032_strict_sig_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rfc8032_strict_sig_nonvacuous

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.rfc8032StrictOracle_refines_sig'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rfc8032StrictOracle_refines_sig

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.rfc8032Oracle_rejects_noncanonical_S'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rfc8032Oracle_rejects_noncanonical_S

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.rfc8032StrictOracle_rejects_small_pk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rfc8032StrictOracle_rejects_small_pk

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.rfc8032StrictOracle_rejects_small_R'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rfc8032StrictOracle_rejects_small_R

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_pubkeys_valid_ed25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_pubkeys_valid_ed25519

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed25519_rodata_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed25519_rodata_exact

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_self_sig_header_and_points_valid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_self_sig_header_and_points_valid

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.rfc8032_ed25519ph_abc_points_valid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rfc8032_ed25519ph_abc_points_valid

public theorem leBytesToNat_append (a b : List UInt8) :
    LeanQbe.T.Examples.Crypto.Ed25519.leBytesToNat (a ++ b) =
      LeanQbe.T.Examples.Crypto.Ed25519.leBytesToNat a +
        2 ^ (8 * a.length) * LeanQbe.T.Examples.Crypto.Ed25519.leBytesToNat b := by
  induction a with
  | nil => simp [LeanQbe.T.Examples.Crypto.Ed25519.leBytesToNat]
  | cons x xs ih =>
    simp only [List.cons_append, LeanQbe.T.Examples.Crypto.Ed25519.leBytesToNat,
               List.length_cons, ih]
    rw [show 8 * (xs.length + 1) = 8 + 8 * xs.length by omega, Nat.pow_add,
        show (2 : Nat) ^ 8 = 256 by decide, Nat.mul_add, Nat.mul_assoc]
    omega

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
