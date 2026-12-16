/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Ed25519Sig
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519OuterWrappers

/-!
# Real-Trace Ed25519 Acceptance & Rejection Certificates (`FiveCoreBoot0CryptoCerts`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) cryptographic decision certificates
for the complete real `v0.10.0` `bao1x-boot0.img` boot trace:
1. `sc1_boot0_self_check_accept`: `boot0`'s own FIDO2 self-check signature under burned-in slot 0
   (`"bao1"`) satisfies `VerifyRawRCalcSpec false ... rCalc → rCalc = sc1RBytes` (so
   `VERIFY_STRICT` returns `a0 = 0#32`).
2. `vexStage1_slot0_reject`, `vexStage1_slot1_reject`, `vexStage1_slot2_reject`: `vexStage1Bytes`'s
   `dev.key` signature is cryptographically rejected under burned-in slots `0, 1, 2`
   (`VerifyRawRCalcSpec true ... rCalc → rCalc ≠ vexRBytes`, so `VERIFY_PH` returns `a0 = 1#32`
   on slots `0, 1, 2` before accepting on slot `3`!).
3. `vexStage1_slot3_accept`: `vexStage1Bytes`'s `dev.key` signature is accepted under slot `3`
   (`VerifyRawRCalcSpec true ... rCalc → rCalc = vexRBytes`, so `VERIFY_PH` returns `a0 = 0#32`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Public Constants: Self-Check & Key-Slot Challenge Digests (`@[expose] public`) -/

@[expose] public section

def sc1RBytes : List UInt8 :=
  [
    0xf5, 0x27, 0x00, 0x9b, 0x2f, 0xb7, 0x4a, 0x37, 0xba, 0x97, 0x90, 0x51,
    0xf1, 0x61, 0x46, 0x15, 0x38, 0x8b, 0xbd, 0xcc, 0x3d, 0xf9, 0x70, 0x4b,
    0x4a, 0xea, 0x50, 0xed, 0x3c, 0x2f, 0x76, 0x7a ]
def sc1SBytes : List UInt8 :=
  [
    0x00, 0xd8, 0x5d, 0x35, 0x13, 0xe5, 0x45, 0x35, 0x75, 0xb4, 0x97, 0xdd,
    0x4e, 0x10, 0x24, 0x39, 0x88, 0xb4, 0xa6, 0xc4, 0x43, 0xf2, 0x56, 0x9b,
    0x09, 0x0e, 0xf9, 0x10, 0xf0, 0x99, 0xed, 0x07 ]
def sc1MsgBytes : List UInt8 :=
  [
    0xe3, 0x06, 0x10, 0xe8, 0xa1, 0x62, 0x11, 0x59, 0x60, 0xfe, 0x1e, 0xc2,
    0x23, 0xe6, 0x52, 0x9c, 0x9f, 0x4b, 0x6e, 0x80, 0x20, 0x0d, 0xcb, 0x5e,
    0x5c, 0x32, 0x1c, 0x8a, 0xf1, 0xe2, 0xb1, 0xbf, 0x05, 0x00, 0x00, 0x01,
    0x07, 0xa4, 0xb8, 0x54, 0xfe, 0x82, 0x7d, 0x74, 0xcf, 0x57, 0x82, 0x48,
    0x59, 0xdb, 0x3b, 0xee, 0x4a, 0x5b, 0x4b, 0x77, 0x78, 0x8e, 0x88, 0x24,
    0x30, 0xfa, 0x0a, 0x3b, 0xb5, 0x27, 0x94, 0xc6, 0x41 ]
def sc1HDigest : List UInt8 :=
  [
    0x0f, 0xfd, 0x11, 0xd7, 0xb3, 0x1e, 0xd8, 0xc6, 0x76, 0x94, 0xa8, 0x10,
    0x5a, 0x1a, 0x12, 0xac, 0xe7, 0x4f, 0xab, 0xb4, 0x48, 0x3f, 0x5d, 0x6b,
    0xd0, 0xe9, 0x2f, 0xd6, 0x77, 0xca, 0x07, 0xf9, 0x64, 0x87, 0x4e, 0x43,
    0xa9, 0x85, 0xf5, 0x9c, 0xd7, 0x0f, 0xbf, 0xdd, 0x0d, 0xa4, 0x30, 0xfe,
    0x86, 0x85, 0x10, 0xea, 0x58, 0x85, 0xef, 0x55, 0x6c, 0x6a, 0x66, 0xa8,
    0x50, 0xae, 0x90, 0xac ]
def vexRBytes : List UInt8 :=
  [
    0xd7, 0xea, 0x8d, 0x36, 0xf7, 0x6e, 0x22, 0x6d, 0x10, 0x0d, 0xba, 0x27,
    0x7d, 0x3a, 0x11, 0xec, 0xe4, 0x5e, 0x71, 0x11, 0x5d, 0x00, 0x2c, 0xf9,
    0x6d, 0xaa, 0x5e, 0xd7, 0xaf, 0xeb, 0x00, 0xba ]
def vexSBytes : List UInt8 :=
  [
    0xbd, 0x3a, 0x38, 0xb9, 0x3d, 0xf1, 0x32, 0xbb, 0x39, 0x0a, 0x38, 0x75,
    0x46, 0x4f, 0x4f, 0xab, 0xe4, 0x72, 0x08, 0xfd, 0xaa, 0xb8, 0xc9, 0xa6,
    0x7e, 0x1b, 0x83, 0xd1, 0xb2, 0xde, 0xb5, 0x0e ]
def vexSlot0HDigest : List UInt8 :=
  [
    0x88, 0xb5, 0x6f, 0x84, 0xf6, 0x7e, 0x40, 0x3c, 0x57, 0xda, 0xa1, 0xdc,
    0xfd, 0xc8, 0x53, 0x61, 0x37, 0xe4, 0xb9, 0x82, 0x4d, 0x4a, 0x93, 0x8c,
    0xe9, 0xd3, 0x6a, 0xd4, 0x2c, 0x74, 0xfb, 0x4f, 0x9a, 0x92, 0x93, 0x49,
    0xd4, 0x03, 0x2f, 0xe6, 0x1b, 0x54, 0x8e, 0x7c, 0xb2, 0x18, 0x24, 0xd1,
    0x6c, 0xf5, 0x1d, 0x9d, 0x49, 0xa5, 0x06, 0x68, 0x08, 0x2d, 0x8b, 0x96,
    0x49, 0xe1, 0xea, 0xd9 ]
def vexSlot1HDigest : List UInt8 :=
  [
    0x29, 0x79, 0x26, 0x39, 0x91, 0xa4, 0xed, 0x20, 0x36, 0xd4, 0x70, 0xd2,
    0x8a, 0x6d, 0x4c, 0x93, 0x09, 0xb3, 0xe0, 0xc4, 0x70, 0x10, 0xa8, 0x43,
    0x2e, 0x9a, 0xa4, 0x0c, 0x75, 0x4d, 0x69, 0x1e, 0x70, 0xb5, 0xdc, 0x5f,
    0xdd, 0x74, 0xdb, 0x29, 0xfc, 0x51, 0xcc, 0xdc, 0xdd, 0x2a, 0x8a, 0xab,
    0xa3, 0xea, 0xcc, 0x1e, 0x40, 0x6e, 0x73, 0x20, 0x2c, 0xc5, 0x31, 0x99,
    0xc1, 0x6c, 0xe0, 0x7a ]
def vexSlot2HDigest : List UInt8 :=
  [
    0xfd, 0x98, 0x12, 0x6f, 0x71, 0x3e, 0xd9, 0x55, 0x88, 0xc8, 0xb5, 0x5a,
    0xa1, 0xa6, 0x1c, 0x67, 0x66, 0xbf, 0x33, 0x75, 0xfe, 0x1a, 0xc8, 0xaf,
    0xb2, 0xb2, 0x00, 0xf1, 0x85, 0x09, 0x72, 0x29, 0x79, 0x61, 0xb2, 0x35,
    0x75, 0x7c, 0x7a, 0xe9, 0x00, 0x4f, 0x74, 0xe7, 0x8e, 0x65, 0x66, 0xef,
    0x5e, 0x95, 0xb2, 0x6c, 0x5f, 0x50, 0x3b, 0xaa, 0xa7, 0x00, 0x76, 0x9d,
    0xa1, 0x6f, 0x3a, 0xae ]

end -- @[expose] public section

/-! ## 2. Private Reusable SHA-512, Decode, & Straus-Bridge Helpers -/

private def fePowOnesStepC (z : Nat) : Nat → Nat → Nat
  | 0, acc => acc % p25519
  | n + 1, acc => fePowOnesStepC z n ((acc ^ 2 % p25519 * z) % p25519)

private theorem mod_mul_pow_step_c (a b e p : Nat) :
    ((a ^ 2 % p * b) % p) ^ e % p = (a ^ (2 * e) * b ^ e) % p := by
  calc ((a ^ 2 % p * b) % p) ^ e % p
      = (a ^ 2 % p * b) ^ e % p := by rw [← Nat.pow_mod]
    _ = ((a ^ 2 % p) ^ e * b ^ e) % p := by rw [Nat.mul_pow]
    _ = (((a ^ 2 % p) ^ e % p) * (b ^ e % p)) % p := Nat.mul_mod _ _ _
    _ = (((a ^ 2) ^ e % p) * (b ^ e % p)) % p := by rw [← Nat.pow_mod]
    _ = ((a ^ 2) ^ e * b ^ e) % p := (Nat.mul_mod _ _ _).symm
    _ = (a ^ (2 * e) * b ^ e) % p := by rw [← Nat.pow_mul]

private theorem fePowOnesStepC_eq (z : Nat) :
    ∀ (n acc : Nat), fePowOnesStepC z n acc = (acc ^ (2 ^ n) * z ^ (2 ^ n - 1)) % p25519
  | 0, acc => by simp [fePowOnesStepC]
  | n + 1, acc => by
    unfold fePowOnesStepC
    rw [fePowOnesStepC_eq z n, Nat.mul_mod, mod_mul_pow_step_c, ← Nat.mul_mod, Nat.mul_assoc,
        ← Nat.pow_add]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have he1 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have he2 : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by rw [Nat.pow_succ]; omega
    rw [he1, he2]

private def checkOnesC (k z : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | acc, nxt :: rest => (fePowOnesStepC z k acc == nxt) && checkOnesC k z nxt rest

private theorem pow2_chunk_exp_c (k m : Nat) :
    (2 ^ (k * m) - 1) * 2 ^ k + (2 ^ k - 1) = 2 ^ (k * (m + 1)) - 1 := by
  have h1 : 1 ≤ 2 ^ (k * m) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h3 : 2 ^ (k * m) * 2 ^ k = 2 ^ (k * (m + 1)) := by
    rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  rw [Nat.sub_mul, Nat.one_mul, h3]
  have h4 : 2 ^ k ≤ 2 ^ (k * (m + 1)) := by
    rw [← h3]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem checkOnesC_sound (k z : Nat) :
    ∀ (m acc : Nat) (ws : List Nat),
      acc = z ^ (2 ^ (k * m) - 1) % p25519 → checkOnesC k z acc ws = true →
      ws.getLastD acc = z ^ (2 ^ (k * (m + ws.length)) - 1) % p25519
  | m, acc, [], hacc, _ => by simpa using hacc
  | m, acc, nxt :: rest, hacc, hchk => by
    unfold checkOnesC at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hstep, hrest⟩
    have hnxt : nxt = z ^ (2 ^ (k * (m + 1)) - 1) % p25519 := by
      rw [← hstep, fePowOnesStepC_eq, hacc, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod,
          ← Nat.pow_mul, ← Nat.pow_add, pow2_chunk_exp_c]
    have ih := checkOnesC_sound k z (m + 1) nxt rest hnxt hrest
    have hlast : (nxt :: rest).getLastD acc = rest.getLastD nxt := by cases rest <;> rfl
    have hlen : m + 1 + rest.length = m + (nxt :: rest).length := by simp; omega
    rw [hlast, ih, hlen]

private def checkPow252m3C (z : Nat) (ws : List Nat) (res : Nat) : Bool :=
  (ws.length == 25) && checkOnesC 10 z 1 ws &&
  (((ws.getLastD 1 ^ 2 % p25519) ^ 2 % p25519 * z) % p25519 == res)

private theorem pow_sqr_sqr_mul_mod_c (z k p : Nat) :
    (((z ^ k % p) ^ 2 % p) ^ 2 % p * z) % p = z ^ (4 * k + 1) % p := by
  calc (((z ^ k % p) ^ 2 % p) ^ 2 % p * z) % p
      = (((z ^ k % p) ^ 2 % p) ^ 2 % p * (z % p)) % p := by rw [Nat.mul_mod, Nat.mod_mod]
    _ = (((z ^ k % p) ^ 2) ^ 2 % p * (z % p)) % p := by rw [← Nat.pow_mod]
    _ = (((z ^ k % p) ^ 4 % p) * (z % p)) % p := by rw [← Nat.pow_mul]
    _ = (((z ^ k) ^ 4 % p) * (z % p)) % p := by rw [← Nat.pow_mod]
    _ = ((z ^ k) ^ 4 * z) % p := (Nat.mul_mod _ _ _).symm
    _ = z ^ (4 * k + 1) % p := by rw [← Nat.pow_mul, ← Nat.pow_succ, Nat.mul_comm k 4]

private theorem checkPow252m3C_sound_aux {z k e res : Nat}
    (hk : e = 4 * k + 1) (he : e = (p25519 - 5) / 8)
    (hfin : (((z ^ k % p25519) ^ 2 % p25519) ^ 2 % p25519 * z) % p25519 = res) :
    fePow252m3 z = res := by
  rw [fePow252m3_eq_pow, ← he, fePowMod_eq_pow, hk, ← pow_sqr_sqr_mul_mod_c]; exact hfin

private theorem checkPow252m3C_sound {z : Nat} {ws : List Nat} {res : Nat}
    (h : checkPow252m3C z ws res = true) : fePow252m3 z = res := by
  unfold checkPow252m3C at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hlen, hones⟩, hfin⟩
  have h1 : (1 : Nat) = z ^ (2 ^ (10 * 0) - 1) % p25519 := by simp [Nat.pow_zero]; decide
  have h250 := checkOnesC_sound 10 z 0 1 ws h1 hones
  rw [hlen] at h250; rw [h250] at hfin
  exact checkPow252m3C_sound_aux rfl (by decide) hfin

private def edPointDecodeXBC (y signBit u v cand : Nat) : Option ExtPoint :=
  let vrr := feMul v (cand ^ 2 % p25519)
  let xOpt := if vrr == u then some cand
    else if vrr == feNeg u then some (feMul cand edSqrtM1) else none
  match xOpt with
  | none => none
  | some x0 =>
    if (x0 == 0) && (signBit == 1) then none
    else let x := if x0 % 2 != signBit then feNeg x0 else x0; some ⟨x, y, 1, feMul x y⟩

private theorem edPointDecodeXBC_eq (y signBit u v cand : Nat) :
    edPointDecodeXBC y signBit u v cand = edPointDecodeX y signBit u v cand := by
  unfold edPointDecodeXBC edPointDecodeX
  rw [show feSqr cand = cand ^ 2 % p25519 by simp [feSqr, Nat.pow_two]]
  have hx :
      (if (feMul v (cand ^ 2 % p25519) == u) = true then some cand
       else if (feMul v (cand ^ 2 % p25519) == feNeg u) = true then some (feMul cand edSqrtM1)
       else none) =
      (if feMul v (cand ^ 2 % p25519) = u then some cand
       else if feMul v (cand ^ 2 % p25519) = feNeg u then some (feMul cand edSqrtM1)
       else none) := by simp only [beq_iff_eq]
  dsimp only; rw [hx]
  cases _ : (if feMul v (cand ^ 2 % p25519) = u then some cand
             else if feMul v (cand ^ 2 % p25519) = feNeg u then some (feMul cand edSqrtM1)
             else none) with
  | none => rfl
  | some x0 => simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

private def checkDecodeC (raw uv7Lit : Nat) (ws : List Nat) (p252 : Nat) (A : ExtPoint) : Bool :=
  let y := raw % 2 ^ 255; let signBit := raw / 2 ^ 255
  let y2 := y ^ 2 % p25519; let u := feSub y2 1; let v := feAdd (feMul edD y2) 1
  let v2 := v ^ 2 % p25519; let v3 := feMul v2 v; let v4 := v2 ^ 2 % p25519
  let v7 := feMul v3 v4; let uv3 := feMul u v3; let uv7 := feMul u v7
  Nat.blt y p25519 && (uv7 == uv7Lit) && checkPow252m3C uv7Lit ws p252 &&
  match edPointDecodeXBC y signBit u v (feMul uv3 p252) with
  | some A' => A' == A
  | none => false

private theorem checkDecodeC_sound {bs : List UInt8} {raw uv7Lit : Nat} {ws : List Nat}
    {p252 : Nat} {A : ExtPoint}
    (hlen : bs.length = 32) (hraw : leBytesToNat bs = raw)
    (h : checkDecodeC raw uv7Lit ws p252 A = true) :
    edPointDecode bs = some A := by
  unfold checkDecodeC at h; dsimp only at h
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, edPointDecodeXBC_eq] at h
  rcases h with ⟨⟨⟨hyLt, huvEq⟩, hpowB⟩, hmatch⟩
  have hPow : fePow252m3 _ = p252 := huvEq ▸ checkPow252m3C_sound hpowB
  have hDecEq : edPointDecode bs =
      edPointDecodeX (raw % 2 ^ 255) (raw / 2 ^ 255)
        (feSub ((raw % 2 ^ 255) ^ 2 % p25519) 1)
        (feAdd (feMul edD ((raw % 2 ^ 255) ^ 2 % p25519)) 1)
        (feMul (feMul (feSub ((raw % 2 ^ 255) ^ 2 % p25519) 1)
          (feMul ((feAdd (feMul edD ((raw % 2 ^ 255) ^ 2 % p25519)) 1) ^ 2 % p25519)
            (feAdd (feMul edD ((raw % 2 ^ 255) ^ 2 % p25519)) 1))) p252) := by
    unfold edPointDecode
    have hnotGe : ¬(raw % 2 ^ 255 ≥ p25519) := Nat.not_le.mpr hyLt
    simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, hraw, hnotGe,
      show ∀ a, feSqr a = a ^ 2 % p25519 from fun a => by simp [feSqr, Nat.pow_two]]
    rw [hPow]
  cases hx : edPointDecodeX (raw % 2 ^ 255) (raw / 2 ^ 255) _ _ _ with
  | none => rw [hx] at hmatch; cases hmatch
  | some A' =>
    rw [hx] at hmatch; simp only [beq_iff_eq] at hmatch
    rw [← hmatch]; exact hDecEq.trans hx

private def edPointEqBC (P Q : ExtPoint) : Bool :=
  (P.X == Q.X) && (P.Y == Q.Y) && (P.Z == Q.Z) && (P.T == Q.T)

private theorem edPointEqBC_eq {P Q : ExtPoint} (h : edPointEqBC P Q = true) : P = Q := by
  rcases P with ⟨x1, y1, z1, t1⟩; rcases Q with ⟨x2, y2, z2, t2⟩
  unfold edPointEqBC at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

private def edSmulStepC (b : Bool) (P Q : ExtPoint) : ExtPoint :=
  let q2 := edPointDouble Q; if b then edPointAdd q2 P else q2

private def edSmulChunkC : Nat → Nat → Nat → ExtPoint → ExtPoint → ExtPoint
  | 0, _, _, _, Q => Q
  | n + 1, off, k, P, Q =>
      edSmulChunkC n off k P (edSmulStepC (((k >>> (n + off)) &&& 1) == 1) P Q)

private theorem edScalarmultAux_splitC : ∀ (a b k : Nat) (P Q : ExtPoint),
    edScalarmultAux (a + b) k P Q = edScalarmultAux b k P (edSmulChunkC a b k P Q)
  | 0, _, _, _, _ => by simp [edSmulChunkC]
  | a + 1, b, k, P, Q => by
      rw [Nat.succ_add]; dsimp only [edScalarmultAux, edSmulChunkC, edSmulStepC]
      have hBit : ((((k >>> (a + b)) &&& 1) == 1) = true) ↔ ((k / 2 ^ (a + b)) % 2 = 1) := by
        rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have hIte :
          (if (k / 2 ^ (a + b)) % 2 = 1 then edPointAdd (edPointDouble Q) P else edPointDouble Q) =
          (if (((k >>> (a + b)) &&& 1) == 1) = true then edPointAdd (edPointDouble Q) P
           else edPointDouble Q) := by
        by_cases hc : (k / 2 ^ (a + b)) % 2 = 1
        · rw [ite_eq_left hc, ite_eq_left (hBit.mpr hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hBit.mp h))]
      rw [hIte]; exact edScalarmultAux_splitC a b k P _

private def block512EqBC (a b : Block512) : Bool :=
  (a.w0 == b.w0) && (a.w1 == b.w1) && (a.w2 == b.w2) && (a.w3 == b.w3) &&
  (a.w4 == b.w4) && (a.w5 == b.w5) && (a.w6 == b.w6) && (a.w7 == b.w7) &&
  (a.w8 == b.w8) && (a.w9 == b.w9) && (a.w10 == b.w10) && (a.w11 == b.w11) &&
  (a.w12 == b.w12) && (a.w13 == b.w13) && (a.w14 == b.w14) && (a.w15 == b.w15)

private theorem block512EqBC_eq {a b : Block512} (h : block512EqBC a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  unfold block512EqBC at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

private def state512EqBC (a b : State512) : Bool :=
  (a.h0 == b.h0) && (a.h1 == b.h1) && (a.h2 == b.h2) && (a.h3 == b.h3) &&
  (a.h4 == b.h4) && (a.h5 == b.h5) && (a.h6 == b.h6) && (a.h7 == b.h7)

private theorem state512EqBC_eq {a b : State512} (h : state512EqBC a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  unfold state512EqBC at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

private theorem sha512_2blk_eq (msg : List UInt8) (b0 b1 : Block512) (s1 s2 : State512)
    (dig : List UInt8)
    (hPadLen : (sha512Pad msg).length = 256)
    (hB0 : block512EqBC (Block512.ofBytesBE (sha512Pad msg) 0) b0 = true)
    (hB1 : block512EqBC (Block512.ofBytesBE (sha512Pad msg) 128) b1 = true)
    (hS1 : sha512Compress initState512 b0 = s1)
    (hS2 : sha512Compress s1 b1 = s2)
    (hDig : (s2.toBytesBE == dig) = true) : sha512 msg = dig := by
  have hDiv : (sha512Pad msg).length / 128 = 2 := by rw [hPadLen]
  have hB0' := block512EqBC_eq hB0
  have hB1' := block512EqBC_eq hB1
  unfold sha512; dsimp only; rw [hDiv]
  dsimp only [sha512CompressBlocks]; rw [hB0', hS1, hB1', hS2]
  exact beq_iff_eq.mp hDig

private theorem verifyRawRCalcSpec_equiv
    {prehashed : Bool} {pkBytes rBytes sBytes msg rCalc : List UInt8} {A : ExtPoint}
    (hAV : A.Valid) (hSLt : leBytesToNat sBytes < edL)
    (hSpec : VerifyRawRCalcSpec prehashed pkBytes rBytes sBytes msg A rCalc) :
    let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
    let S := leBytesToNat sBytes
    let h := leBytesToNat (sha512 (domPrefix ++ rBytes ++ pkBytes ++ msg)) % edL
    ∃ R' : ExtPoint,
      R'.Valid ∧
      edPointEncode R' = rCalc ∧
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))) := by
  intro domPrefix S h
  rcases hSpec with ⟨hNaf, sNaf, i0, hI0, hDh, hSumH, hDs, hSumS, hTails, hEnc⟩
  have hNegAV : (edPointNeg A).Valid := edPointNeg_valid hAV
  have hTailH : ∀ j, i0 < j → j < 256 → i8Val (hNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).1]; rfl
  have hTailS : ∀ j, i0 < j → j < 256 → i8Val (sNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).2]; rfl
  obtain ⟨hPV, hPEqT, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegAV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  let R' := projAsExt (strausLoopSpec hNaf sNaf (edPointNeg A) edPointBase i0 edPointNeutral)
  have hS256 : S < 2 ^ 256 := Nat.lt_trans hSLt (by decide +kernel)
  have hH256 : h < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ edL_pos) (by decide +kernel)
  have hZ1 : edZMul (nafSum hNaf) (edPointNeg A) = edNMul h (edPointNeg A) := by rw [hSumH]; rfl
  have hZ2 : edZMul (nafSum sNaf) edPointBase = edNMul S edPointBase := by rw [hSumS]; rfl
  rw [hZ1, hZ2] at hPEqT
  have hAddComm : (edPointAdd (edNMul h (edPointNeg A)) (edNMul S edPointBase)).Equiv
      (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))) :=
    extPointEquiv_trans (edPointAdd_valid (edNMul_valid edPointBase_valid S)
        (edNMul_valid hNegAV h))
      (edPointAdd_comm _ _)
      (edPointAdd_congr (edNMul_valid edPointBase_valid S)
        (edScalarmult_valid edPointBase_valid S)
        (edNMul_valid hNegAV h) (edScalarmult_valid hNegAV h)
        (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hS256))
        (extPointEquiv_symm (edScalarmult_equiv_edNMul hNegAV hH256)))
  exact ⟨R', hPV, hEnc.symm,
    extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid hNegAV h) (edNMul_valid edPointBase_valid S))
      hPEqT hAddComm⟩

private theorem verifyRawRCalcSpec_eq_of_straus
    {prehashed : Bool} {pkBytes rBytes sBytes msg rCalc : List UInt8} {A R : ExtPoint}
    (hAV : A.Valid) (hDecR : edPointDecode rBytes = some R)
    (hSLt : leBytesToNat sBytes < edL)
    (hStraus : (edPointAdd (edScalarmult (leBytesToNat sBytes) edPointBase)
        (edScalarmult (leBytesToNat (sha512
          ((if prehashed then ed25519phDom2 1 [] else []) ++ rBytes ++ pkBytes ++ msg)) % edL)
          (edPointNeg A))).Equiv R)
    (hSpec : VerifyRawRCalcSpec prehashed pkBytes rBytes sBytes msg A rCalc) :
    rCalc = rBytes := by
  obtain ⟨R', hR'V, hEnc', hEq'⟩ := verifyRawRCalcSpec_equiv hAV hSLt hSpec
  obtain ⟨hRV, _, hEncR⟩ := edPointDecode_valid hDecR
  have hTV := edPointAdd_valid
    (edScalarmult_valid edPointBase_valid (leBytesToNat sBytes))
    (edScalarmult_valid (edPointNeg_valid hAV)
      (leBytesToNat (sha512
        ((if prehashed then ed25519phDom2 1 [] else []) ++ rBytes ++ pkBytes ++ msg)) % edL))
  have hR'R : R'.Equiv R := extPointEquiv_trans hTV hEq' hStraus
  rw [← hEnc', edPointEncode_congr hR'V hRV hR'R, hEncR]

private theorem verifyRawRCalcSpec_ne_of_straus
    {prehashed : Bool} {pkBytes rBytes sBytes msg rCalc : List UInt8} {A R : ExtPoint}
    (hAV : A.Valid) (hDecR : edPointDecode rBytes = some R)
    (hSLt : leBytesToNat sBytes < edL)
    (hNotStraus : ¬ (edPointAdd (edScalarmult (leBytesToNat sBytes) edPointBase)
        (edScalarmult (leBytesToNat (sha512
          ((if prehashed then ed25519phDom2 1 [] else []) ++ rBytes ++ pkBytes ++ msg)) % edL)
          (edPointNeg A))).Equiv R)
    (hSpec : VerifyRawRCalcSpec prehashed pkBytes rBytes sBytes msg A rCalc) :
    rCalc ≠ rBytes := by
  intro hEq; subst hEq
  obtain ⟨R', hR'V, hEnc', hEq'⟩ := verifyRawRCalcSpec_equiv hAV hSLt hSpec
  obtain ⟨hRV, _, hEncR⟩ := edPointDecode_valid hDecR
  have hR'R : R'.Equiv R := edPointEncode_inj hR'V hRV (hEnc'.trans hEncR.symm)
  exact hNotStraus (extPointEquiv_trans hR'V (extPointEquiv_symm hEq') hR'R)

private def edEquivBC (P Q : ExtPoint) : Bool :=
  (P.X * Q.Z % p25519 == Q.X * P.Z % p25519) && (P.Y * Q.Z % p25519 == Q.Y * P.Z % p25519)

private theorem edEquivBC_iff (P Q : ExtPoint) : edEquivBC P Q = true ↔ P.Equiv Q := by
  unfold edEquivBC ExtPoint.Equiv; simp only [Bool.and_eq_true, beq_iff_eq]

/-! ## 3. Decoded Burned-in Pubkeys `k = 0, 1, 2, 3` & Signature `R` Points -/

private def pkPt0 : ExtPoint :=
  ⟨0x0d64ec9491f87d8ceb9512ced1ffacf153709056708ac74afddf16c505e3d708,
   0x3a5209a49dfb8858dda76001d2882319eb3b9b74e5c2c32f51fbabda985f7aa8,
   0x0000000000000000000000000000000000000000000000000000000000000001,
   0x7ef18660f41231c3f6e0931f437cc47218923abbe00849d3c66c5f5ceeff4498⟩
private def pkWs0 : List Nat :=
  [
    0x3c2ba62f475afd7507d5a5f24ad3f511a540bfbee18c0965ce7416222bef1aad,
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
    0x6449a4864d84c9f2a5d0512c712429fafc0648314323060659231d2e74f9f10c ]
private theorem pkPt0_decode :
    edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk) =
      some pkPt0 := by
  have hB : checkDecodeC (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk.toNat
      0x3d6433a5be019f1d8fab3ed588dcbfc0f27854c14a4642eca64b6145d12ad94d pkWs0
      0x0da90b600ac2fc7a10cd95a291ecb8235a19556eb1349d45a1a09ec240920049 pkPt0 = true := by decide
  exact checkDecodeC_sound (bv256ToLEBytes_length _) (leBytesToNat_bv256ToLEBytes _) hB

private def pkPt1 : ExtPoint :=
  ⟨0x38fbc4c6bce9a75d83abe86a898b51b664edc7171149d131ff3624b76949736f,
   0x0828314e19150b3777b338217886c792bf8e782803b952d3f7f4af67c65d1379,
   0x0000000000000000000000000000000000000000000000000000000000000001,
   0x198eafe4ba705748d82ccfbdc0f78c787c0691d3bb48f379b6424b18a339445c⟩
private def pkWs1 : List Nat :=
  [
    0x14ce11cee87b1ad4a487c7a3e26b3279da8f332d8b296327f4f4ec82cd657fb8,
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
    0x6a29475a4c00cbbfea3a5eb4c7b3656b315b683522182900450d5e2272901a9d ]
private theorem pkPt1_decode :
    edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨1, by decide⟩).pk) =
      some pkPt1 := by
  have hB : checkDecodeC (bao1xBoot0Pubkeys ⟨1, by decide⟩).pk.toNat
      0x0783d06eaf165e39237fe3760d74fc8b2755537b80e4e49e57599b0734949e27 pkWs1
      0x48bcc53ac69e224ed6becb2c530dbfb40051fc7731ae1a1884e681defda84099 pkPt1 = true := by decide
  exact checkDecodeC_sound (bv256ToLEBytes_length _) (leBytesToNat_bv256ToLEBytes _) hB

private def pkPt2 : ExtPoint :=
  ⟨0x15d5f81eda96975a62fe39acd8bc5596d5e63401378f2aa3ddc7ce6168402d73,
   0x27782040d15b06414c008a7b2af7df4bb254aee9ca524b12404ed0ed29999780,
   0x0000000000000000000000000000000000000000000000000000000000000001,
   0x33f021ffdeb342d004adb50c0c828e945b815180cac1c9f691d4032ccb09e62f⟩
private def pkWs2 : List Nat :=
  [
    0x71f005cc27e503e1498b79421b3c50fa18a92c1fbce2ac27123fee405bf70441,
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
    0x42384bb1b903ae88214f8df8e6a618138c1481a97cad7042de51c0fde438373c ]
private theorem pkPt2_decode :
    edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨2, by decide⟩).pk) =
      some pkPt2 := by
  have hB : checkDecodeC (bao1xBoot0Pubkeys ⟨2, by decide⟩).pk.toNat
      0x6777d16e6277644ee50cb77a1cf051d2edf97471a837546299c5fdc0530088df pkWs2
      0x64f1ce684845914cd41e45096760fb58c59316c66bb9cf5e6e12f87a507e4cdc pkPt2 = true := by decide
  exact checkDecodeC_sound (bv256ToLEBytes_length _) (leBytesToNat_bv256ToLEBytes _) hB

private def pkPt3 : ExtPoint :=
  ⟨0x2f3cb854e0c7c2aa377295091a063d2de1be0dc0342f7d50ac5f2ae76cc5db2d,
   0x3b583fdf2e3571d85281fdaf824261741cff7e389480c10775c8ea2ae3ea9b1c,
   0x0000000000000000000000000000000000000000000000000000000000000001,
   0x2c41df430504ee8f10ba5acbde91b0254aa3e3b1f635ee9c78c15b90f9bd435c⟩
private def pkWs3 : List Nat :=
  [
    0x33b48d3623ca94e49ad87c76bf000373d0ccfac954c2967b0580f35b245de28e,
    0x35d213018d56005157225c349950b5246de26a41b8f8f3ff843bb9350390f59a,
    0x4a08053e2bd128ab40892b918ca28d644cc6ad9158d59e2e4c008a6fab640d9c,
    0x1c82070d30cd1dceb1aa0f06d578ae853c7d9ff515514e3de27aa204d1277306,
    0x6a87b76d7af82a76a501f9b589bf3ab89942993063ad090fc4334f00a39755f0,
    0x26ae70ceef714cbef2a96233f3298a94363de60413b6d7a23a53de33ac452194,
    0x0113fb5ff7b18be15c14026e13a7738cca8d33298f613833b8de5a8102e8872a,
    0x275c6daca3e34d97a4ed9e39daf6a4a28996fcee9a612759cf67b8ee97095e7e,
    0x4b2697ec70ee9a9f21a14e6fc28c2e177e9b102a24e7cb480d1383d0547a5fe3,
    0x381b423cb3b698d22310b64f3d46789db7f8f25bc5cc176f681ae3606fefa167,
    0x1619b70614170185c241ca8cae32c8eebfc5771eecca1567560800371faa4c24,
    0x2928bfb69d25f5618fce057864725a90029673a38680be30d85d257199e91866,
    0x3c63c896f5bcf6ba565bf89c7f5591ded7083b1e157cd79468a6d1b6ecf7f97c,
    0x65607af6396cc3b481cef441e9acd04bb2ed28cfecab8fb8a8405e913517e8e9,
    0x4071f7cc8628250fd1ae5f005028ded303a02c3e68637b89b022338ddda34519,
    0x0502c0101361c02d6e999bf4470e5102cc99a1e400ac7fe616ca8a06d594cc43,
    0x6d57ac7814cc75a4393f1d40fce75d3b7c0cbf077f91fe955ce3d9778f7d9d49,
    0x1159706a1dd3047254ee05cf2229dcd3257ad95ba67f14f4e9c631f2c1b6759e,
    0x4923209ef0a104a9d3c99414cf68bbff2ede3c81f0a4e1e92bd476347ea58307,
    0x02c515900a88b7889db8dbe8a10ebbbf6d9628876be1251b36fa36cd724e4760,
    0x2c3604efc55186d4394075c1222ac26aca4d1574ac8bc72922ce3c5440d50665,
    0x2f503867d989a863113b8d7a100f547101e859c8fcf823da7382f32f16cbdad2,
    0x49579d527ce460e72caddbc281302196a7370c5aba65386b0074320595fa2341,
    0x5e1a5ec0bfcc2e3b87c66ce5709f7573a2b3fa1b7c334f552423941a5f25eb31,
    0x484936bf0567d0a598926ddaaed06acb65361a7f1a2afd0083d5f46bf4d3aa9e ]
private theorem pkPt3_decode :
    edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk) =
      some pkPt3 := by
  have hB : checkDecodeC (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk.toNat
      0x4d9df3cfb0084da2528cfedfc13c27b1c0205650e8414db90b3b68367a9416ec pkWs3
      0x41157bcc49cfacd3ae1252da1e7902861858f0d2d315602d64bfcf34e947c76b pkPt3 = true := by decide
  exact checkDecodeC_sound (bv256ToLEBytes_length _) (leBytesToNat_bv256ToLEBytes _) hB

private def sc1RPt : ExtPoint :=
  ⟨0x00297552be651724bc7108a90fd586bf49b704ea0762c6d21255506c6b6d3fcc,
   0x7a762f3ced50ea4a4b70f93dccbd8b38154661f1519097ba374ab72f9b0027f5,
   0x0000000000000000000000000000000000000000000000000000000000000001,
   0x502b7668b4f165a7fef50ce702238842eec628adfae47c58547322e02804aa8a⟩
private def sc1RWs : List Nat :=
  [
    0x14d0cae8cb678120bd14c76bf8fa78dc8cf63c706ecb9c99b1e7add3ed769072,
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
    0x789c098cd1b808846ec4bd8d51302dd6a1835f1e5a056b1922fba414478f2b81 ]
private theorem sc1RPt_decode : edPointDecode sc1RBytes = some sc1RPt := by
  have hB : checkDecodeC 0x7a762f3ced50ea4a4b70f93dccbd8b38154661f1519097ba374ab72f9b0027f5
      0x609e2154cf1a2793ac46a8697445d9f27145042183f7cfd9dbec33a4508bb51b sc1RWs
      0x724553b09dfb1b77db2350505d11a4b57c4e164b9aa4783f62cdedb86871db43 sc1RPt = true := by decide
  exact checkDecodeC_sound (by decide) (by decide) hB

private def vexRPt : ExtPoint :=
  ⟨0x784e8171279d0b2a4939b6d1f51d6a2a17ec2dbf2d834728109dd9752501206d,
   0x3a00ebafd75eaa6df92c005d11715ee4ec113a7d27ba0d106d226ef7368dead7,
   0x0000000000000000000000000000000000000000000000000000000000000001,
   0x06742194d3323c12ed4d9de689d0e312797a93614e816aafaf58be47ece89d12⟩
private def vexRWs : List Nat :=
  [
    0x2375868d36f472a53d2e156a13816eeffea4e96249521661397467484b8bfff5,
    0x42b140ef061bc3dd83f211a013e3f743335302c2acbe853e2abd25e80152ea93,
    0x7b6063ed50595a34ef5d150f2c3e2e7779532de470071b7667628ae97763c88a,
    0x66ea6cd24a33b776b0cd00ca44a8ae026d94418831183299e29ec7287e70c3ef,
    0x19f46e362880b90733e4d5bbb4afd10e924ca2fcb68548ea7901fe32bfd0057f,
    0x7967d00a394f151f2d0aff2ee62e8f73cc51c306957c2dbe153723392026341f,
    0x585413d68d36338a6f95c5163f9a1420a5ea31e45ba59446ba12746b785c6bf1,
    0x2c85a48a8fb545fc62e9dc4b3ccbeb7ea6e39f7930d91b01fb1382eb05a49cae,
    0x2a4fec0990e8ee9e5b4e95f0bb09dd020d64827cfd49f3afa12c0ab089ad7547,
    0x677891f9a1023331e0f69cafb56d55906401b4add00ecdadf1cc6113f342c3c3,
    0x61af649cf869b42bf2f49e8cca59b4677dc2ea4ad5c1ad5ad4c82a011f997ddc,
    0x2078c2f43c432c6c7bccdce7c25234cd4c45d40f13533817edf0cc6880a56b48,
    0x5294570592d885b4c63a24c8ae6084585b6f6de620c04657fb6346f771756313,
    0x595bc8d864ef7eaa7505d5e26409490e1a47f5491e28f3a8b10b432c412d1ef5,
    0x65afa5e991806607899d890c36ed7c59e95e6b1def0fac1356b227a801f9291b,
    0x3913fbc5677a41045158e7b3ebb8caef2a6c04b316da663bbeee36588936bfb2,
    0x053491b073ecabe24ade66f657dbd8364ff55d2d08c5ae224634b1f0842a81af,
    0x75de29f32a46e7cdd3095431ab7e7271be4912492c366497f70d4fdbcc375eac,
    0x1d5b582cb5e6b0d74f8e2146da15fc7b5e6ac0e3425fb3386ed3657e54993acd,
    0x44c133d210607baf9bc57b12fdebfac8ff2f10d9d410cbfd5bcc2e10103fca06,
    0x5ca433edf0e35eadefc9d4887f6a4894d2b6a5d8ce99796be79fdfd1723332e1,
    0x4f040e3e8da7df047287064a8fcf993c820911b0d53da33341f111c2fb01856e,
    0x62797b4da5dd5fccd1cbe6eeb6c0619c4dca4a75230d52cd931dbe96dcf7788c,
    0x389d242ce2fecf050a10812ba259277a98dde9b3da6b0349b53b3a0fa3ec1449,
    0x1109599ab26f223a535a5f7cb480686b195e76d8240908390f7808ff0b7ed4f3 ]
private theorem vexRPt_decode : edPointDecode vexRBytes = some vexRPt := by
  have hB : checkDecodeC 0xba00ebafd75eaa6df92c005d11715ee4ec113a7d27ba0d106d226ef7368dead7
      0x1f2e4ae5c117f98342a7f8814ce6d2dfcffea732a84c803d4ab109f7cb5925f6 vexRWs
      0x5896bff99f60beb2ac94dbf622368a7d3ce467f44e9e6163ac96e66472da67b7 vexRPt = true := by decide
  exact checkDecodeC_sound (by decide) (by decide) hB

/-! ## 4. `sc1` (`boot0` Self-Check, Slot `0`, `VERIFY_STRICT`) Certificate -/

private def sc1ChalBlk0 : Block512 :=
  ⟨0xf527009b2fb74a37#64, 0xba979051f1614615#64, 0x388bbdcc3df9704b#64, 0x4aea50ed3c2f767a#64,
   0xa87a5f98daabfb51#64, 0x2fc3c2e5749b3beb#64, 0x192388d20160a7dd#64, 0x5888fb9da409523a#64,
   0xe30610e8a1621159#64, 0x60fe1ec223e6529c#64, 0x9f4b6e80200dcb5e#64, 0x5c321c8af1e2b1bf#64,
   0x0500000107a4b854#64, 0xfe827d74cf578248#64, 0x59db3bee4a5b4b77#64, 0x788e882430fa0a3b#64⟩
private def sc1ChalBlk1 : Block512 :=
  ⟨0xb52794c641800000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000428#64⟩
private def sc1ChalSt1 : State512 :=
  ⟨0x8c65c7c33078eb41#64, 0x42fe0ae8b819f97a#64, 0x0a08632a8ba83f7e#64, 0x3090fb61c51498ab#64,
   0xaaa06148b2640e41#64, 0xffe4d6e2d8665975#64, 0x6fd74ec4f6af60d6#64, 0x31e96cde539f4e1a#64⟩
private def sc1ChalSt2 : State512 :=
  ⟨0x0ffd11d7b31ed8c6#64, 0x7694a8105a1a12ac#64, 0xe74fabb4483f5d6b#64, 0xd0e92fd677ca07f9#64,
   0x64874e43a985f59c#64, 0xd70fbfdd0da430fe#64, 0x868510ea5885ef55#64, 0x6c6a66a850ae90ac#64⟩
set_option maxRecDepth 8192 in
private theorem sc1_sha512_chal :
    sha512 (sc1RBytes ++ bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk ++ sc1MsgBytes) =
      sc1HDigest :=
  sha512_2blk_eq _ sc1ChalBlk0 sc1ChalBlk1 sc1ChalSt1 sc1ChalSt2 sc1HDigest
    (by decide) (by decide) (by decide)
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by decide)

private def sc1S_nat : Nat := 0x07ed99f010f90e099b56f243c4a6b4883924104edd97b4753545e513355dd800
private def sc1H_nat : Nat := 0x05b61b7ec484ca91d804a420dc5f86c313aa54177a7aa22ec7e6ded8932bb481

private def sc1SB_cp1 : ExtPoint :=
  ⟨0x0bfeae5ad8ec2831d2d9e44cf3989cf6f29a0c27eac8725cb3b6efa3eeb5d9ee,
   0x591a92c435fb472a5111bde401105b63842d67343b853057706138967fc3f994,
   0x39f5ec6b3d48526705af8baa235c540f8ad688b0d9c72f838ab2f7c36e25c98e,
   0x06766f37dc199672397acb40d82b9dc2b428128f4bc1c53a8b840d67bfbb598a⟩
private def sc1SB_cp2 : ExtPoint :=
  ⟨0x088cdd80caea538a7481547c273126ebff10c0d3242e5aeaba3a1c751856cb9d,
   0x3e9f76a4d5f528dcc4afde640b5efba1ee51cd84c101c0f591706ecb62434394,
   0x427eb9c72f28feb15584c389c0d4be00cd716a84ac9ba6e94937816da20c8be3,
   0x3c1133c1993dde550030faf4b3bcec5950473ad2a24109d197788c6161876dd4⟩
private def sc1SB_cp3 : ExtPoint :=
  ⟨0x6c14af7854a4323e979814d2388d8656f86ed37fec8fe880541790f7458cbe2d,
   0x4df329d1d49657020724916f6be84e7636b9d161d88cc6bd7af3e1bf5837ac70,
   0x24b760e89c1304dcafb46cb5e6c92bab2dd305641608f12f0438c44076b74c94,
   0x6fecb9b96b7abf089dc3e44457b4297104cd95e62590ad4a5d120f59b6928eb7⟩
private def sc1SB_cp4 : ExtPoint :=
  ⟨0x021b3b2b1cb1b544640cce59bd2d7e0533b3509dcd5047833159ff2e819c7198,
   0x1df8e674e891cc3cffc017fe6f5bbb56d070e88d968c5ac40fa06a1e0dd38442,
   0x5bbbcfc71b841be6706dd09752f802ba70294454f29d524cce69927e45abf8da,
   0x2cc691318fb7ad66e20a19a5b0a53088c6a760201e96d5160ddf1573b6209edf⟩
private def sc1SB_cp5 : ExtPoint :=
  ⟨0x6de588ee700b01943bf3efc5dea0a82660cbc901701a55b2acfb538d02d627b1,
   0x6396b0020e9ab169c3a3b7517c429c4a192ccbd45d6ccd4b9fc410f6b2a25191,
   0x749986915a4a29c8d775867b341c2137af40cbe37eaf5baadcb0c6ce8866a2d3,
   0x382bc1445ebddac831b8f3c881bab75d6515beaf80b8765fe5e168e3fb3321f9⟩
private def sc1SB_cp6 : ExtPoint :=
  ⟨0x45555ac31beeaab6a545ba1e4a9a5ba542949e0f776df9fe1ca4a644138c4aba,
   0x78787b8000597b58ba1df8a3c2124f0201406b0db52bb22c2610248beb36953e,
   0x0f9bfef658bf5f12fb2a3d0375a9b3fe98de305b24bb8fa567dcc80109e26ec7,
   0x29cd1f8177e6d5aacb254beb79985d3899ab2b1e5c65dfc9dd7b2b4fa5c368c0⟩
private def sc1SB_cp7 : ExtPoint :=
  ⟨0x585c2b7129a4585c21de24f59b04603447b44084715595139ab45439667d67ad,
   0x19e9dd556b16bb42e43cd28284c10e73a80da3890baf7c8a86d2ef0b7857be49,
   0x0a91bf9ba784b9acc4916dcf070a286f9cdc7a4cc9c27a916f24da64331bb127,
   0x411afb4feb4864abaf0c60b942a5a83dd0de80e50231b6037db2fa9596b83fea⟩
private def sc1SB_cp8 : ExtPoint :=
  ⟨0x65d3de945427ce79db7fe17cc03f9ace59aa319cc54450c4f901d5ed13b4bf5b,
   0x5221ff353046e6acd617b472c9c54928d0387c1ecf454dd2597260e5942fea82,
   0x60a1890ff3ed57bfd1d9e282a6cb547ba7c0db8001cc808d2c70f9b7ab918dc5,
   0x2ed24ab883ce803cd80511a6517e428398af4e5c6d79f4a7f77bce3969fdc9fc⟩
set_option maxRecDepth 4096 in
private theorem sc1SB_eq :
    edScalarmult sc1S_nat edPointBase = sc1SB_cp8 := by
  have c1 : edSmulChunkC 32 224 sc1S_nat edPointBase edPointNeutral =
      sc1SB_cp1 := edPointEqBC_eq (by decide)
  have c2 : edSmulChunkC 32 192 sc1S_nat edPointBase sc1SB_cp1 =
      sc1SB_cp2 := edPointEqBC_eq (by decide)
  have c3 : edSmulChunkC 32 160 sc1S_nat edPointBase sc1SB_cp2 =
      sc1SB_cp3 := edPointEqBC_eq (by decide)
  have c4 : edSmulChunkC 32 128 sc1S_nat edPointBase sc1SB_cp3 =
      sc1SB_cp4 := edPointEqBC_eq (by decide)
  have c5 : edSmulChunkC 32 96 sc1S_nat edPointBase sc1SB_cp4 =
      sc1SB_cp5 := edPointEqBC_eq (by decide)
  have c6 : edSmulChunkC 32 64 sc1S_nat edPointBase sc1SB_cp5 =
      sc1SB_cp6 := edPointEqBC_eq (by decide)
  have c7 : edSmulChunkC 32 32 sc1S_nat edPointBase sc1SB_cp6 =
      sc1SB_cp7 := edPointEqBC_eq (by decide)
  have c8 : edSmulChunkC 32 0 sc1S_nat edPointBase sc1SB_cp7 =
      sc1SB_cp8 := edPointEqBC_eq (by decide)
  unfold edScalarmult
  rw [show (256 : Nat) = 32 + 224 by decide, edScalarmultAux_splitC, c1,
      show (224 : Nat) = 32 + 192 by decide, edScalarmultAux_splitC, c2,
      show (192 : Nat) = 32 + 160 by decide, edScalarmultAux_splitC, c3,
      show (160 : Nat) = 32 + 128 by decide, edScalarmultAux_splitC, c4,
      show (128 : Nat) = 32 + 96 by decide, edScalarmultAux_splitC, c5,
      show (96 : Nat) = 32 + 64 by decide, edScalarmultAux_splitC, c6,
      show (64 : Nat) = 32 + 32 by decide, edScalarmultAux_splitC, c7,
      show (32 : Nat) = 32 + 0 by decide, edScalarmultAux_splitC, c8]
  rfl

private def sc1HNegA_cp1 : ExtPoint :=
  ⟨0x4a86ba4fd9700b3afc844d21084d71090de358da825c2dfc33c904a2083505dc,
   0x1ddf2f59ae1268ea9a7dde4b89ee4e9e1d99c2711eaaf05add586ac1b73e71c3,
   0x6ec6fc1b792f227aaaa700bd6bfba3a07bf9c20d7b3484d89e98693068d2245a,
   0x0c07dfc856efdac80f3b182df06c38bd59087d662952c258310c60d0731b78d4⟩
private def sc1HNegA_cp2 : ExtPoint :=
  ⟨0x7fe1cdbdd5b548c587b5c99cbf3ebb80fca3b4a018e2f224b39f4f9638f03e1c,
   0x4d6bba18ef108316928679bae62665945ebcbcbb576aa0037feee18adcf8604b,
   0x4ab289a33a03a22a1beecd7fc299aef768bbdd45ac6a9971719b258b003b4f31,
   0x1056e8592edc60467d69343b615ab812ce3b4a9c539a4c6ad628a2a73e57084a⟩
private def sc1HNegA_cp3 : ExtPoint :=
  ⟨0x00fc653ec66ac0ecce96cb3986f98719b0752125e9e7311dbd7b9249575123b4,
   0x6dcebba16fdb61177c9d1a51e841a75fe4a3f6b4558b064e966e1a73b8c1b2fe,
   0x435f25609f488296a0767d1eb7ad81ae258d4454cb397d263ea4c1d797864e2d,
   0x4bf57d47912edbf2e6920d4373f3703488f42ae43004740cd1029038399a3895⟩
private def sc1HNegA_cp4 : ExtPoint :=
  ⟨0x2d596ff227a631eca5d845b3722631b1cb674bf3079a19806e58527cf71f7038,
   0x1d7a5ddfabf9904e58020ec4bc10b7442e44fdd292666b53ba36a70a1396ed33,
   0x1bc134226323f0cefb9ea56bf608ba7d38c370494f91989b34abfbf4b4c28676,
   0x738f9e1d2330cbe8e2b3c386b4dcb1574450023f4ad9dd8f92f93fc5875b8194⟩
private def sc1HNegA_cp5 : ExtPoint :=
  ⟨0x480d24bf6af022455e01c510170203eea26b66f5b9a031531eb44d35b05dacf5,
   0x18d927b11ca062d0fb4d7999740e42777bd32e56c6a2b1b40cdb9b81d1905444,
   0x20c4a1e2d358906c1dd05ce2413b604fd31279dae43619e1f552340daeb571b1,
   0x28f6f837d79e266253aa7a0dd7f5a06c6b6593a6ca1af53c002ce5825a276ad2⟩
private def sc1HNegA_cp6 : ExtPoint :=
  ⟨0x62087949b4b857d3159e951a9a4342898763bcf70cf666784c07e3da3a72558a,
   0x540260435ff62c4c7f2b0cd54e5940193db6e46eb1f3a3fff5c1ee1546f8ff25,
   0x64df6c6532b83a4e45b38ae214a6668a37264b6228c851655771e499aae770dd,
   0x749b6a27e2b7eef48193d25965a65b65a29e4b6364a1f2b4a6a51af42099c24e⟩
private def sc1HNegA_cp7 : ExtPoint :=
  ⟨0x6062a644ea1bdc65cde89377c71edacb77dc530d5ce301e432b3d10496e72032,
   0x17c5b3e117544c58a999453fc7803454bd2f470e477e43877845c0bed18288b3,
   0x3576b617db729365468a8d0b67989210f0cc1bb433690ee94ebe55a118bdcbe9,
   0x2d717275560f60f1d173095a4080139a46fd2d1f4ad239c32e3f12b4a133584e⟩
private def sc1HNegA_cp8 : ExtPoint :=
  ⟨0x4340628226235b9f238179e209d30b5d857119edc268127426a546cb6f41dc5e,
   0x3f1b75c39bdc69c1e3b5e9113e778522dd17f20f135c9c434352b0aeb8cb1a3e,
   0x13fadc8d99e5fd792d8f0ef26422d795ab784fdbea90cf6db9214d6cfebf23f2,
   0x22c7550a536bdfa5b517f7e28219a097a84c842ebf7e0f116bbb8d276fb039c5⟩
set_option maxRecDepth 4096 in
private theorem sc1HNegA_eq :
    edScalarmult sc1H_nat (edPointNeg pkPt0) = sc1HNegA_cp8 := by
  have c1 : edSmulChunkC 32 224 sc1H_nat (edPointNeg pkPt0) edPointNeutral =
      sc1HNegA_cp1 := edPointEqBC_eq (by decide)
  have c2 : edSmulChunkC 32 192 sc1H_nat (edPointNeg pkPt0) sc1HNegA_cp1 =
      sc1HNegA_cp2 := edPointEqBC_eq (by decide)
  have c3 : edSmulChunkC 32 160 sc1H_nat (edPointNeg pkPt0) sc1HNegA_cp2 =
      sc1HNegA_cp3 := edPointEqBC_eq (by decide)
  have c4 : edSmulChunkC 32 128 sc1H_nat (edPointNeg pkPt0) sc1HNegA_cp3 =
      sc1HNegA_cp4 := edPointEqBC_eq (by decide)
  have c5 : edSmulChunkC 32 96 sc1H_nat (edPointNeg pkPt0) sc1HNegA_cp4 =
      sc1HNegA_cp5 := edPointEqBC_eq (by decide)
  have c6 : edSmulChunkC 32 64 sc1H_nat (edPointNeg pkPt0) sc1HNegA_cp5 =
      sc1HNegA_cp6 := edPointEqBC_eq (by decide)
  have c7 : edSmulChunkC 32 32 sc1H_nat (edPointNeg pkPt0) sc1HNegA_cp6 =
      sc1HNegA_cp7 := edPointEqBC_eq (by decide)
  have c8 : edSmulChunkC 32 0 sc1H_nat (edPointNeg pkPt0) sc1HNegA_cp7 =
      sc1HNegA_cp8 := edPointEqBC_eq (by decide)
  unfold edScalarmult
  rw [show (256 : Nat) = 32 + 224 by decide, edScalarmultAux_splitC, c1,
      show (224 : Nat) = 32 + 192 by decide, edScalarmultAux_splitC, c2,
      show (192 : Nat) = 32 + 160 by decide, edScalarmultAux_splitC, c3,
      show (160 : Nat) = 32 + 128 by decide, edScalarmultAux_splitC, c4,
      show (128 : Nat) = 32 + 96 by decide, edScalarmultAux_splitC, c5,
      show (96 : Nat) = 32 + 64 by decide, edScalarmultAux_splitC, c6,
      show (64 : Nat) = 32 + 32 by decide, edScalarmultAux_splitC, c7,
      show (32 : Nat) = 32 + 0 by decide, edScalarmultAux_splitC, c8]
  rfl

/-! ## 5. `vexStage1Bytes` Slot `0, 1, 2` Rejection & Slot `3` Acceptance Certs -/

private def vexS_nat_c : Nat := 0x0eb5deb2d1831b7ea6c9b8aafd0872e4ab4f4f4675380a39bb32f13db9383abd

private def vexSBc_cp1 : ExtPoint :=
  ⟨0x54d0c08542aa2c23fcb009ebd8cd8a6d044e0f89f88a4fe0c53fb741a33b091a,
   0x3ca8c9caea071a81bf461670f748b23e64d0a1cb956910e2d2207da68413fd07,
   0x30bf482bfadd855cf2a6ff26a328d6d9bfa7bd2af0f92e19cd746086cb418d02,
   0x08c4730c9130ead9392a3bb8ef9bb3aa567f68207aa041ee4e0f23e8b3181a64⟩
private def vexSBc_cp2 : ExtPoint :=
  ⟨0x588d4de49b834efb3b9cc0ac07df95f097d2e17653973e36af2c6930e6d47e5b,
   0x43f1621a76d3ba8920f65d321983e89305c099094c59b2474349d9a156f1a50c,
   0x3255be94c446b46ba9667080941a6d2c5eb76430efca5e2aa1dffc52b4d249af,
   0x7017353721ef1a38266912cc5af377c8cb4c53f7ec7b3858413ad07188d55d93⟩
private def vexSBc_cp3 : ExtPoint :=
  ⟨0x480c41c6ae8175720d784acb3467a1118a4af153258c7d174b13c9c7bf662222,
   0x5635fec3dc13e27ffb817bfdd8bbb0e39f9a1cec85d628bd972f06119246c966,
   0x387e4aea5dcb69574f99825575d6530087442254291f1abcc8ced2afaccae90c,
   0x49ebd6b1cbd4ad146db43bb739f75dc04eed2197e52c50fc004958696c5c32e2⟩
private def vexSBc_cp4 : ExtPoint :=
  ⟨0x532c8882ef77f3fb5da92174414056499ede08b29ce0ecf362ee48bb9b6cbdcc,
   0x1055168d0f5e81bc22f6a09831e0de25b8e264a066a906fe99f7eb7cd51c1e34,
   0x5db9caea6ec87cc5be4fe13760580f7586f4aa1717442cfe1ed291a0d39138fa,
   0x51dc2316afab2a31f6deafe35a27cd929eb8893cff29ee213d3cea60092fbba3⟩
private def vexSBc_cp5 : ExtPoint :=
  ⟨0x2539f34c997be29574fe9fa80ddcf43f9d10d6a59441615f27ff730ff5f96df6,
   0x786f5f4628d1bf61e98488408755fc41cf1c30ee5351b545d90896d3d7eadcc6,
   0x1af4bf339cc473d1dc4ee453dde6e584c2d8f26e6aeb53ba8539bd08ce534937,
   0x7605572f3ded6bcf6848820469d9adfcdc3d52d354de1fad1b46824603512cbc⟩
private def vexSBc_cp6 : ExtPoint :=
  ⟨0x3a220a957b9ffc55d225345a252dfeff210da5afac7751558eed95a7b5f2cbd0,
   0x50b71cc5509d36cda8a74c63ebd88f21dd7f7dd11748b1971a011398249ec8df,
   0x62826beb3c172e52686d2095cc8851cafc229ce4cf34b64eb06ba6e2528e3e02,
   0x25c982b973863def0dce9f208a62c63ee559f99ffee81619a53af0e850356e9e⟩
private def vexSBc_cp7 : ExtPoint :=
  ⟨0x619a44d08a641a148a6aafe956075be25ea737d9be723ccf01fe5cfa3dfa13fd,
   0x66c4e169f0372fe63b88d1cece77571047b595bd284ab049bc20cc395b6c08c2,
   0x4652b69b5ba744175202540263975c3b8fe2f7d9b6f87dbfe9c4a6e0a67d2a37,
   0x6bca4404d4d955de50902e2dd4193ac5dffc2e15e6b72c1661a5f4bdf3f3aa0a⟩
private def vexSBc_cp8 : ExtPoint :=
  ⟨0x54079bc18e210f520e7c4e84e2f749750a179863995f5e3241fcbf30d5210646,
   0x40e075a3ec92d8013c62816fc6ef483ade2f0625e59621f9f6ba7797afe1765d,
   0x500b874d26b34f2aeb7a9df8bd33787bfbee9c5e4b971326d6192514ae0547c9,
   0x6533aed7e0dfd862cc7bf2f33af62561abae2069ff151fe0ad3f306027a99e35⟩
set_option maxRecDepth 4096 in
private theorem vexSBc_eq :
    edScalarmult vexS_nat_c edPointBase = vexSBc_cp8 := by
  have c1 : edSmulChunkC 32 224 vexS_nat_c edPointBase edPointNeutral =
      vexSBc_cp1 := edPointEqBC_eq (by decide)
  have c2 : edSmulChunkC 32 192 vexS_nat_c edPointBase vexSBc_cp1 =
      vexSBc_cp2 := edPointEqBC_eq (by decide)
  have c3 : edSmulChunkC 32 160 vexS_nat_c edPointBase vexSBc_cp2 =
      vexSBc_cp3 := edPointEqBC_eq (by decide)
  have c4 : edSmulChunkC 32 128 vexS_nat_c edPointBase vexSBc_cp3 =
      vexSBc_cp4 := edPointEqBC_eq (by decide)
  have c5 : edSmulChunkC 32 96 vexS_nat_c edPointBase vexSBc_cp4 =
      vexSBc_cp5 := edPointEqBC_eq (by decide)
  have c6 : edSmulChunkC 32 64 vexS_nat_c edPointBase vexSBc_cp5 =
      vexSBc_cp6 := edPointEqBC_eq (by decide)
  have c7 : edSmulChunkC 32 32 vexS_nat_c edPointBase vexSBc_cp6 =
      vexSBc_cp7 := edPointEqBC_eq (by decide)
  have c8 : edSmulChunkC 32 0 vexS_nat_c edPointBase vexSBc_cp7 =
      vexSBc_cp8 := edPointEqBC_eq (by decide)
  unfold edScalarmult
  rw [show (256 : Nat) = 32 + 224 by decide, edScalarmultAux_splitC, c1,
      show (224 : Nat) = 32 + 192 by decide, edScalarmultAux_splitC, c2,
      show (192 : Nat) = 32 + 160 by decide, edScalarmultAux_splitC, c3,
      show (160 : Nat) = 32 + 128 by decide, edScalarmultAux_splitC, c4,
      show (128 : Nat) = 32 + 96 by decide, edScalarmultAux_splitC, c5,
      show (96 : Nat) = 32 + 64 by decide, edScalarmultAux_splitC, c6,
      show (64 : Nat) = 32 + 32 by decide, edScalarmultAux_splitC, c7,
      show (32 : Nat) = 32 + 0 by decide, edScalarmultAux_splitC, c8]
  rfl

private def slot0Blk0 : Block512 :=
  ⟨0x5369674564323535#64, 0x3139206e6f204564#64, 0x323535313920636f#64, 0x6c6c6973696f6e73#64,
   0x0100d7ea8d36f76e#64, 0x226d100dba277d3a#64, 0x11ece45e71115d00#64, 0x2cf96daa5ed7afeb#64,
   0x00baa87a5f98daab#64, 0xfb512fc3c2e5749b#64, 0x3beb192388d20160#64, 0xa7dd5888fb9da409#64,
   0x523a5b2aba4e3841#64, 0xb6c8748ff6cedfce#64, 0x0c70034dfdd35272#64, 0xdeb9a16123cb6bf5#64⟩
private def slot0Blk1 : Block512 :=
  ⟨0xfffa3f963dd093d6#64, 0x5a7b0b3cb5ea6646#64, 0x1b7c2a563659e890#64, 0x1a3de342c7aa1721#64,
   0x7bbc800000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000510#64⟩
private def slot0St1 : State512 :=
  ⟨0xcbccce1566fe147d#64, 0x5e83a3ba625f160e#64, 0xba4ca4d5a8ef3152#64, 0x8d027bce50aa719f#64,
   0x6639c139a971c753#64, 0xd5db932e59408660#64, 0xc5543066e8533198#64, 0x84966a71ff36689f#64⟩
private def slot0St2 : State512 :=
  ⟨0x88b56f84f67e403c#64, 0x57daa1dcfdc85361#64, 0x37e4b9824d4a938c#64, 0xe9d36ad42c74fb4f#64,
   0x9a929349d4032fe6#64, 0x1b548e7cb21824d1#64, 0x6cf51d9d49a50668#64, 0x082d8b9649e1ead9#64⟩
set_option maxRecDepth 8192 in
private theorem slot0_sha512_chal :
    sha512 (ed25519phDom2 1 [] ++ vexRBytes ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk ++ vexStage1PhDigest) =
      vexSlot0HDigest :=
  sha512_2blk_eq _ slot0Blk0 slot0Blk1 slot0St1 slot0St2 vexSlot0HDigest
    (by decide) (by decide) (by decide)
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by decide)

private def slot0H_nat : Nat := 0x07c54e53edbe2481fa641e4316fdbfe578dc5209f54747fcce07f0960acb43e1

private def slot0HNegA_cp1 : ExtPoint :=
  ⟨0x3b0ef8887a83cc94bb15cfe485535ba7de0fd2c4b8412ee5a6c22ac43dbf9b9a,
   0x7f1a6231af588b8b17620d52f612c2815599b39ef10e4a7d2da7f47433269ae8,
   0x484671f8f490eca074b58e5adf1721a875692ad2456f414461df8cce42683c10,
   0x69f5a2d2bf65602d733c0a7b574e28e26c3d7ec839ebdbbae3db55b62b594a66⟩
private def slot0HNegA_cp2 : ExtPoint :=
  ⟨0x44108339ca76e19210c5592e08339d5165c60710a3e0e2ddab2b1c578b49507d,
   0x2be35abe4bbe440a3bd4fa8756388653ee89706736c03fb9c1bbbb4f1387f771,
   0x2b498d12e07a8792370238b166bf7be715d7d5dad728de039e91ebd313d5de05,
   0x22cfe399b537deb6c82b3b5309d4848dad0a0e3f08a4552635b968fd897df8fd⟩
private def slot0HNegA_cp3 : ExtPoint :=
  ⟨0x156802011c18a046d84a67e5b10c750e8a551254d1848639dd6f3014307da71e,
   0x06e96f0084c1e76537d33ee828c63e069e67b769e908948098a7402cda0ac4f6,
   0x60d1cd3697ab867d35183d06112f3e382f7c4a0abfa27541ad23f9c52c5225e6,
   0x1a87b9172cac545678559392484be23e840633c098416d77c2935d0d69f543af⟩
private def slot0HNegA_cp4 : ExtPoint :=
  ⟨0x089975036a4a9aded91b1e15cfa6981b8416ec7c9dfa95e8f98e46d91462ad4c,
   0x5e0898583a3e201f2ba3a7635357b429e3ca41e67142d081cb808b0d543cf7e2,
   0x043f1cc512b2af30838aca919df05af02b8081409d5bb25cfbc4f49e6c6e2e10,
   0x186c033e5e2cbada999e4aed11c3951dbad91fa8e34e779b5361ef776af4cf2a⟩
private def slot0HNegA_cp5 : ExtPoint :=
  ⟨0x5468758035fb3d72fe01ffaa733aab14052646cce1263035f71c50f4405dfb12,
   0x193b27f1c1a34980164f9eaf2eb8541427f90740533b2de3aa153c092c69d1cb,
   0x6adcdae7a8d4e585219df0cc9989cbf86591fad5411e0024ca96a298b5fe1b12,
   0x2dd62067b9888e29c971f5f2c2b29b19e5bac607d18897a0b65caa8931cad676⟩
private def slot0HNegA_cp6 : ExtPoint :=
  ⟨0x6f226ab82d540d3480ba9d55ed43659557fe2c52697ca02f54409d28979cf5c8,
   0x2ef87b96b12b4c135c992914a31b0948bfcd6508b8f3801b1529e64142f99b69,
   0x5a491973acf595dd7055606a750ab4b1dadaeb4c4853d220fdb1f229f255d13f,
   0x0617a92c5e3aa6ce726a8e5a17012a9d4c7ed5d5991656d4a0f685e5d38957ad⟩
private def slot0HNegA_cp7 : ExtPoint :=
  ⟨0x58d88145e09e19a40a7d83dfbab428d327d30b97c99cc9f229c07f150b6cbe90,
   0x5834758ad71547b8402cf904248e9090742b25694fffe12f3cc799ba51390b86,
   0x31333095e1dd2544900ce19e00076fdb4b4bb89839b308311799f64e6508ea14,
   0x7e61ab971bf79c483ffac1a8c5cea9419a81a437fb15b9d0b63b30aa1a08dad4⟩
private def slot0HNegA_cp8 : ExtPoint :=
  ⟨0x0aae81e34f307642a29cb3af196da73772715008483920b505f26dbab5ca9189,
   0x7bf5598c42fda2acf4722fb98642155f07f19092b10fd714defbe6e2eba511b1,
   0x388811b9bc199d6f6336188ad939d15dd4912eadbb73ec9e5c2e8801ee288159,
   0x28768a1472e0aaa25afbef091ead9dab4cc1a405f8276dc0e930796c8742feb7⟩
set_option maxRecDepth 4096 in
private theorem slot0HNegA_eq :
    edScalarmult slot0H_nat (edPointNeg pkPt0) = slot0HNegA_cp8 := by
  have c1 : edSmulChunkC 32 224 slot0H_nat (edPointNeg pkPt0) edPointNeutral =
      slot0HNegA_cp1 := edPointEqBC_eq (by decide)
  have c2 : edSmulChunkC 32 192 slot0H_nat (edPointNeg pkPt0) slot0HNegA_cp1 =
      slot0HNegA_cp2 := edPointEqBC_eq (by decide)
  have c3 : edSmulChunkC 32 160 slot0H_nat (edPointNeg pkPt0) slot0HNegA_cp2 =
      slot0HNegA_cp3 := edPointEqBC_eq (by decide)
  have c4 : edSmulChunkC 32 128 slot0H_nat (edPointNeg pkPt0) slot0HNegA_cp3 =
      slot0HNegA_cp4 := edPointEqBC_eq (by decide)
  have c5 : edSmulChunkC 32 96 slot0H_nat (edPointNeg pkPt0) slot0HNegA_cp4 =
      slot0HNegA_cp5 := edPointEqBC_eq (by decide)
  have c6 : edSmulChunkC 32 64 slot0H_nat (edPointNeg pkPt0) slot0HNegA_cp5 =
      slot0HNegA_cp6 := edPointEqBC_eq (by decide)
  have c7 : edSmulChunkC 32 32 slot0H_nat (edPointNeg pkPt0) slot0HNegA_cp6 =
      slot0HNegA_cp7 := edPointEqBC_eq (by decide)
  have c8 : edSmulChunkC 32 0 slot0H_nat (edPointNeg pkPt0) slot0HNegA_cp7 =
      slot0HNegA_cp8 := edPointEqBC_eq (by decide)
  unfold edScalarmult
  rw [show (256 : Nat) = 32 + 224 by decide, edScalarmultAux_splitC, c1,
      show (224 : Nat) = 32 + 192 by decide, edScalarmultAux_splitC, c2,
      show (192 : Nat) = 32 + 160 by decide, edScalarmultAux_splitC, c3,
      show (160 : Nat) = 32 + 128 by decide, edScalarmultAux_splitC, c4,
      show (128 : Nat) = 32 + 96 by decide, edScalarmultAux_splitC, c5,
      show (96 : Nat) = 32 + 64 by decide, edScalarmultAux_splitC, c6,
      show (64 : Nat) = 32 + 32 by decide, edScalarmultAux_splitC, c7,
      show (32 : Nat) = 32 + 0 by decide, edScalarmultAux_splitC, c8]
  rfl

private def slot1Blk0 : Block512 :=
  ⟨0x5369674564323535#64, 0x3139206e6f204564#64, 0x323535313920636f#64, 0x6c6c6973696f6e73#64,
   0x0100d7ea8d36f76e#64, 0x226d100dba277d3a#64, 0x11ece45e71115d00#64, 0x2cf96daa5ed7afeb#64,
   0x00ba79135dc667af#64, 0xf4f7d352b9032878#64, 0x8ebf92c786782138#64, 0xb377370b15194e31#64,
   0x28885b2aba4e3841#64, 0xb6c8748ff6cedfce#64, 0x0c70034dfdd35272#64, 0xdeb9a16123cb6bf5#64⟩
private def slot1Blk1 : Block512 :=
  ⟨0xfffa3f963dd093d6#64, 0x5a7b0b3cb5ea6646#64, 0x1b7c2a563659e890#64, 0x1a3de342c7aa1721#64,
   0x7bbc800000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000510#64⟩
private def slot1St1 : State512 :=
  ⟨0x1581f7d0646fdb60#64, 0x055a9f0ad51edd06#64, 0x735efd4b0934ecc3#64, 0xa7ece26928ece135#64,
   0x1bad0ed7ce064da3#64, 0x5c7836fc0bc790c0#64, 0x4da5281fe448edb6#64, 0x731771fa60024f79#64⟩
private def slot1St2 : State512 :=
  ⟨0x2979263991a4ed20#64, 0x36d470d28a6d4c93#64, 0x09b3e0c47010a843#64, 0x2e9aa40c754d691e#64,
   0x70b5dc5fdd74db29#64, 0xfc51ccdcdd2a8aab#64, 0xa3eacc1e406e7320#64, 0x2cc53199c16ce07a#64⟩
set_option maxRecDepth 8192 in
private theorem slot1_sha512_chal :
    sha512 (ed25519phDom2 1 [] ++ vexRBytes ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨1, by decide⟩).pk ++ vexStage1PhDigest) =
      vexSlot1HDigest :=
  sha512_2blk_eq _ slot1Blk0 slot1Blk1 slot1St1 slot1St2 vexSlot1HDigest
    (by decide) (by decide) (by decide)
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by decide)

private def slot1H_nat : Nat := 0x05f3cced5308f8af20a6ad97bea8a3508719e2603513b142b182e23ff1343f89

private def slot1HNegA_cp1 : ExtPoint :=
  ⟨0x12057421e7e0ce54e4eafeeb79db2c55d14de65a3384649d57f0482ae790316f,
   0x1d305087fb3610e9cc76b7d028342fbeb80af4056aca6aa040138d3b81aa63f9,
   0x73bcb4ce33ee4fcf858244fb1da0ea710fb4626ce3321dc9cc8966ade4ed7bf0,
   0x27d523c43fcc2fe7c04b68039ad77c62a1ac31479294f4c73384cda4c4cb0a97⟩
private def slot1HNegA_cp2 : ExtPoint :=
  ⟨0x6fbc0614bb7133d7bf5524897edc17c04ecdb53eed3431d0b0189cc11b260dc1,
   0x432c6230f86cebe01e04fa1616e7bbedceca277c42fb02626acdad8715c0c48a,
   0x36697e5c6c24c81755aa7f85917cb1b1e9ed36144c6cb7e1771b925981fd86ed,
   0x47f9e4073889dadf180a3ebed19f5680a2218cd611d49875dde07770938088b9⟩
private def slot1HNegA_cp3 : ExtPoint :=
  ⟨0x73e2facd5058dd240a688c00c81e8f91397c2bd587edbb150e9f84d757a0c11d,
   0x5231fa9769bcd70b2c5994a40f2f394aab22aaa617e5f79dcca1a3e45a18e0d8,
   0x380d96610a03e2971ca148be342f94eb904d0235e4e6ecff5528bed5b4aa2533,
   0x77ef38d9d5c328b6ac145e3b7efda976021212899c7b2278d6a6881127b6a193⟩
private def slot1HNegA_cp4 : ExtPoint :=
  ⟨0x3712d39fd34141298d6c2aa29b4cfa9f3524b6ad3ef0816c379f550a18bc800d,
   0x23d55659da3dde69f76e8ba43a1cc2f5a6b879c4c0f0d02b16bbc13151c57ff1,
   0x3ab66da464b106b6a4a3238d359a6144050cadf30c850e014904f54b396e32f1,
   0x1c9b3d4fdef0b1df98d2f89d251daa7ee6857e4a6ddc6dce94afbc89bf131daa⟩
private def slot1HNegA_cp5 : ExtPoint :=
  ⟨0x004752f4f2e2bc5e5a88c2cc7e70fd660f1fa82860b5111b504d4a5ecd80040e,
   0x04f0e0c8da06bc63507f0513fe48b5e4aae046a03da3ead54b40117569c0c406,
   0x2992b272943c81416e300abaeb88037b5fd682bc4909b06762be9314052654e6,
   0x65aa149a1fdcebc2b7b49ce2a7c1c27a86f164a64a663fe0494b3cd5a19ad752⟩
private def slot1HNegA_cp6 : ExtPoint :=
  ⟨0x7b7ed992501423a48ef3d641c51868501ef5043e4eb77f243c67908d288991f9,
   0x3e901d949639aa4871ff3fedf0914431cb2755042d6160b4419a3a2235bcd0bc,
   0x2e258477758c0f9a9c0b1c773a4eb63b6e2c024d0db29dba2617921216f7d0f6,
   0x52155e6aa3332247f07e958244b612c703e562a8a191dfa6e3651501c9ab3a41⟩
private def slot1HNegA_cp7 : ExtPoint :=
  ⟨0x5d634538c24f1190a9f59881a27da98becab28e150fd5f110d24178aaf18b757,
   0x6b9835687d37f949d8c78185f81678f35ea1dbe32646b4efe75406213d3399ca,
   0x7493a562392c08cdb08cf23121466f061caa964fabb66f5e7d34a548e80f641f,
   0x423328ec9ce686036fd4fcf974192293206f8c91754ba38047bdb86d39c6a228⟩
private def slot1HNegA_cp8 : ExtPoint :=
  ⟨0x62c25b67ceb2d39b2bef447c4dd5c422bad3b4e0db14105771eaf579dd45bdd5,
   0x70d3bcdcc32a0967f6d55b6b449d2308db37472835ab503256691abe9415c451,
   0x2f5929b1f17863aaaa19206c225c4e797ffb45d7ba671bb85a5807f830e5a8c9,
   0x3e8afa6c88583e2ea8a88b265f91b1eb491d0135f1127d11c53dba5b68abef7d⟩
set_option maxRecDepth 4096 in
private theorem slot1HNegA_eq :
    edScalarmult slot1H_nat (edPointNeg pkPt1) = slot1HNegA_cp8 := by
  have c1 : edSmulChunkC 32 224 slot1H_nat (edPointNeg pkPt1) edPointNeutral =
      slot1HNegA_cp1 := edPointEqBC_eq (by decide)
  have c2 : edSmulChunkC 32 192 slot1H_nat (edPointNeg pkPt1) slot1HNegA_cp1 =
      slot1HNegA_cp2 := edPointEqBC_eq (by decide)
  have c3 : edSmulChunkC 32 160 slot1H_nat (edPointNeg pkPt1) slot1HNegA_cp2 =
      slot1HNegA_cp3 := edPointEqBC_eq (by decide)
  have c4 : edSmulChunkC 32 128 slot1H_nat (edPointNeg pkPt1) slot1HNegA_cp3 =
      slot1HNegA_cp4 := edPointEqBC_eq (by decide)
  have c5 : edSmulChunkC 32 96 slot1H_nat (edPointNeg pkPt1) slot1HNegA_cp4 =
      slot1HNegA_cp5 := edPointEqBC_eq (by decide)
  have c6 : edSmulChunkC 32 64 slot1H_nat (edPointNeg pkPt1) slot1HNegA_cp5 =
      slot1HNegA_cp6 := edPointEqBC_eq (by decide)
  have c7 : edSmulChunkC 32 32 slot1H_nat (edPointNeg pkPt1) slot1HNegA_cp6 =
      slot1HNegA_cp7 := edPointEqBC_eq (by decide)
  have c8 : edSmulChunkC 32 0 slot1H_nat (edPointNeg pkPt1) slot1HNegA_cp7 =
      slot1HNegA_cp8 := edPointEqBC_eq (by decide)
  unfold edScalarmult
  rw [show (256 : Nat) = 32 + 224 by decide, edScalarmultAux_splitC, c1,
      show (224 : Nat) = 32 + 192 by decide, edScalarmultAux_splitC, c2,
      show (192 : Nat) = 32 + 160 by decide, edScalarmultAux_splitC, c3,
      show (160 : Nat) = 32 + 128 by decide, edScalarmultAux_splitC, c4,
      show (128 : Nat) = 32 + 96 by decide, edScalarmultAux_splitC, c5,
      show (96 : Nat) = 32 + 64 by decide, edScalarmultAux_splitC, c6,
      show (64 : Nat) = 32 + 32 by decide, edScalarmultAux_splitC, c7,
      show (32 : Nat) = 32 + 0 by decide, edScalarmultAux_splitC, c8]
  rfl

private def slot2Blk0 : Block512 :=
  ⟨0x5369674564323535#64, 0x3139206e6f204564#64, 0x323535313920636f#64, 0x6c6c6973696f6e73#64,
   0x0100d7ea8d36f76e#64, 0x226d100dba277d3a#64, 0x11ece45e71115d00#64, 0x2cf96daa5ed7afeb#64,
   0x00ba80979929edd0#64, 0x4e40124b52cae9ae#64, 0x54b24bdff72a7b8a#64, 0x004c41065bd14020#64,
   0x78a75b2aba4e3841#64, 0xb6c8748ff6cedfce#64, 0x0c70034dfdd35272#64, 0xdeb9a16123cb6bf5#64⟩
private def slot2Blk1 : Block512 :=
  ⟨0xfffa3f963dd093d6#64, 0x5a7b0b3cb5ea6646#64, 0x1b7c2a563659e890#64, 0x1a3de342c7aa1721#64,
   0x7bbc800000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000510#64⟩
private def slot2St1 : State512 :=
  ⟨0x7e82a8c5db76775a#64, 0x08a1f3f053d3de05#64, 0x6f5eefe0880b1420#64, 0xb9d252120947e2c2#64,
   0x693dcc0d10f665c1#64, 0xf2665b8c621b187c#64, 0x79bb5dd2436b47ba#64, 0x7e89b0110ca13cc3#64⟩
private def slot2St2 : State512 :=
  ⟨0xfd98126f713ed955#64, 0x88c8b55aa1a61c67#64, 0x66bf3375fe1ac8af#64, 0xb2b200f185097229#64,
   0x7961b235757c7ae9#64, 0x004f74e78e6566ef#64, 0x5e95b26c5f503baa#64, 0xa700769da16f3aae#64⟩
set_option maxRecDepth 8192 in
private theorem slot2_sha512_chal :
    sha512 (ed25519phDom2 1 [] ++ vexRBytes ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨2, by decide⟩).pk ++ vexStage1PhDigest) =
      vexSlot2HDigest :=
  sha512_2blk_eq _ slot2Blk0 slot2Blk1 slot2St1 slot2St2 vexSlot2HDigest
    (by decide) (by decide) (by decide)
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by decide)

private def slot2H_nat : Nat := 0x09cdc2d328c69f282a9e82bff574decb12269d1e48edd12749aa23c08f44e3ae

private def slot2HNegA_cp1 : ExtPoint :=
  ⟨0x50a2b8c08640db743bd2d88b2fbf59006b2f4148b8a6244158dc51cad7ecfb7d,
   0x6e19f3b3765877e7348891bbcceb71d0c76b6b424db47f4253813904cb5b821d,
   0x03cb83975d977c09094b2438c53d1e6d29d56713b0d1d4b4e236125e6ddb5153,
   0x5da71991b942853d090342c730b0d0c016390c132e20cb88c5407d0d1e0a428d⟩
private def slot2HNegA_cp2 : ExtPoint :=
  ⟨0x1102f9ed4912bc135de2c0de9373a94f02c547f4bc9ed4322c080f8230ee677d,
   0x0f21eb227339c8b07e7f2f9140407f22bd80779c347a5de5db3116506d46b87f,
   0x2aca854e7b973d3e495bceb40de4bc3dccf4288ade299bd1549af2c26d60f71c,
   0x2823c2d59430b1f96a52472f224c24bbff81b0fa36c093a83e620cd4f7f4395b⟩
private def slot2HNegA_cp3 : ExtPoint :=
  ⟨0x1b9bc5e5aae37262ff24d1db76f59bfcd8a001dd955d7500d70772d796039261,
   0x138103b3d46f93a85167fc0188c47233bc910ff4fb641c28c76dc38d62b1232c,
   0x5eb0dc1a1529b0a5b93db30f0c4b0923c284310911ab9f57481c0922aa24206b,
   0x4aad39e152d98fd0808cdeb4f4b43957c27efbfb22449e38638dd6e8e6ff40fd⟩
private def slot2HNegA_cp4 : ExtPoint :=
  ⟨0x7327e116a1689404a7e2409a7b22cea06bf951f904d06e8282733178ef4154f6,
   0x6fbb57d21037a960455a91fe8687bc1620418da7f111c4e20d4e4a4f826fddef,
   0x64437ea175de78b7e38ffd1e6831b030665ec909cedfad070be78393fa17f119,
   0x4ec5a349c13408da7b8431c44a931648214a56c4d1692674f3e4870cb32945b7⟩
private def slot2HNegA_cp5 : ExtPoint :=
  ⟨0x0684c16cb18305e9564359b67a1515c08242166c739f7068fc772ae1e8f65eb5,
   0x088f10813ca0eda1d78256d6c99046384553922cc5d15385d55c5c1efd254c21,
   0x55b2f543dcb850793717e287d67b543a6ecf8f9ce3079af49f636b6f6579d776,
   0x4b11e0a8e61e17b889e25f4ab7136e4137b7def9f63830725ebb7a3e6c38b39b⟩
private def slot2HNegA_cp6 : ExtPoint :=
  ⟨0x366a01b48b9f8974cc98ade0c1e4a44490b8780c914380d4870b34f9bf73a227,
   0x625fab20c3218f5646524277966f91e506d47fa5e89ab8aef4aa6cc477fe6e09,
   0x59175e606a983e02946783d0bad9f0d3e3ae313126e237f3b9b1e0a4a13c93e8,
   0x17c6097254bbc225d10bee87ee9fbe428356b670ee5aaf6f4080127ac7f26b48⟩
private def slot2HNegA_cp7 : ExtPoint :=
  ⟨0x6abd3ab60637f50f6cfb7932fc8e9b3d9227e1093ac085867ed2af613111b5e2,
   0x754568e5b4d1398f52737cacd5e318a67f550bfdeb814066888d9a363fcfd505,
   0x10b2ef3b0474363dafe44b6a802d39b038796a4ea9fb44a3a754590a7625bc67,
   0x355fea5fc3078a085c64b661e4a17d2c3c7534fb692921f857730bfe0861ed3f⟩
private def slot2HNegA_cp8 : ExtPoint :=
  ⟨0x2617b5a3f7f53a79ef90766869ed79bfb8c279c49e65132231feac837770a719,
   0x60fa3b1f4ca5018b0418a71a7f9eff5051877dd5a07b05290474014c19afbb23,
   0x3d2185ea548dce82c9ad0b1b9bb148d877d78c8f5982ee80d2380fea4babfcb8,
   0x1a886cc7df45bcad33861c4b1015c9cc68b64dca68a6d304a2c9aabf009d4ab5⟩
set_option maxRecDepth 4096 in
private theorem slot2HNegA_eq :
    edScalarmult slot2H_nat (edPointNeg pkPt2) = slot2HNegA_cp8 := by
  have c1 : edSmulChunkC 32 224 slot2H_nat (edPointNeg pkPt2) edPointNeutral =
      slot2HNegA_cp1 := edPointEqBC_eq (by decide)
  have c2 : edSmulChunkC 32 192 slot2H_nat (edPointNeg pkPt2) slot2HNegA_cp1 =
      slot2HNegA_cp2 := edPointEqBC_eq (by decide)
  have c3 : edSmulChunkC 32 160 slot2H_nat (edPointNeg pkPt2) slot2HNegA_cp2 =
      slot2HNegA_cp3 := edPointEqBC_eq (by decide)
  have c4 : edSmulChunkC 32 128 slot2H_nat (edPointNeg pkPt2) slot2HNegA_cp3 =
      slot2HNegA_cp4 := edPointEqBC_eq (by decide)
  have c5 : edSmulChunkC 32 96 slot2H_nat (edPointNeg pkPt2) slot2HNegA_cp4 =
      slot2HNegA_cp5 := edPointEqBC_eq (by decide)
  have c6 : edSmulChunkC 32 64 slot2H_nat (edPointNeg pkPt2) slot2HNegA_cp5 =
      slot2HNegA_cp6 := edPointEqBC_eq (by decide)
  have c7 : edSmulChunkC 32 32 slot2H_nat (edPointNeg pkPt2) slot2HNegA_cp6 =
      slot2HNegA_cp7 := edPointEqBC_eq (by decide)
  have c8 : edSmulChunkC 32 0 slot2H_nat (edPointNeg pkPt2) slot2HNegA_cp7 =
      slot2HNegA_cp8 := edPointEqBC_eq (by decide)
  unfold edScalarmult
  rw [show (256 : Nat) = 32 + 224 by decide, edScalarmultAux_splitC, c1,
      show (224 : Nat) = 32 + 192 by decide, edScalarmultAux_splitC, c2,
      show (192 : Nat) = 32 + 160 by decide, edScalarmultAux_splitC, c3,
      show (160 : Nat) = 32 + 128 by decide, edScalarmultAux_splitC, c4,
      show (128 : Nat) = 32 + 96 by decide, edScalarmultAux_splitC, c5,
      show (96 : Nat) = 32 + 64 by decide, edScalarmultAux_splitC, c6,
      show (64 : Nat) = 32 + 32 by decide, edScalarmultAux_splitC, c7,
      show (32 : Nat) = 32 + 0 by decide, edScalarmultAux_splitC, c8]
  rfl

private def slot3Blk0 : Block512 :=
  ⟨0x5369674564323535#64, 0x3139206e6f204564#64, 0x323535313920636f#64, 0x6c6c6973696f6e73#64,
   0x0100d7ea8d36f76e#64, 0x226d100dba277d3a#64, 0x11ece45e71115d00#64, 0x2cf96daa5ed7afeb#64,
   0x00ba1c9beae32aea#64, 0xc87507c18094387e#64, 0xff1c74614282affd#64, 0x8152d871352edf3f#64,
   0x58bb5b2aba4e3841#64, 0xb6c8748ff6cedfce#64, 0x0c70034dfdd35272#64, 0xdeb9a16123cb6bf5#64⟩
private def slot3Blk1 : Block512 :=
  ⟨0xfffa3f963dd093d6#64, 0x5a7b0b3cb5ea6646#64, 0x1b7c2a563659e890#64, 0x1a3de342c7aa1721#64,
   0x7bbc800000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000510#64⟩
private def slot3St1 : State512 :=
  ⟨0x721a077792c4951e#64, 0xd32837fe0ef281af#64, 0xc950f6b53470aece#64, 0x1e38df27eb938cad#64,
   0xa95640b418efc6da#64, 0x708994c37084508f#64, 0x18f86c2f53cc659c#64, 0x37410dec5799d47e#64⟩
private def slot3St2 : State512 :=
  ⟨0x78f37fcbce26d3cb#64, 0x9b4b38d10f39e41e#64, 0x1fcca6b2236e277e#64, 0xe88998190a5423cc#64,
   0xb11eaaaa762d7861#64, 0xb52ff5c2d69b155f#64, 0x3a7360283c592a6a#64, 0x2a0454b93dce2c7e#64⟩
set_option maxRecDepth 8192 in
private theorem slot3_sha512_chal :
    sha512 (ed25519phDom2 1 [] ++ vexRBytes ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk ++ vexStage1PhDigest) =
      vexStage1HDigest :=
  sha512_2blk_eq _ slot3Blk0 slot3Blk1 slot3St1 slot3St2 vexStage1HDigest
    (by decide) (by decide) (by decide)
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by rw [← sha512Compress_unrolled_eq]; exact state512EqBC_eq (by decide))
    (by decide)

private def slot3H_nat : Nat := 0x04702427fabad6a9627465feff2af91a9ff062a3517c0579ab82e147d2a03bb7

private def slot3HNegA_cp1 : ExtPoint :=
  ⟨0x11818b7a2dae6e5f71823edebb8d118cceda104dad601910cbceb5da847f46de,
   0x5c73d2e20745efebc6d783dc8bafbfaf15a21a79b2f3a9e3f6babbf8863ebe25,
   0x1d1e294b5d77a70e79f020c6caf6d6c663d0ab1bf8755abf875d8a8a3cffa1e0,
   0x7c6acfd078f8c6488956412515fdf3358a7dd79b7fae79ce9de93fa2a3da741e⟩
private def slot3HNegA_cp2 : ExtPoint :=
  ⟨0x18ae07ae1a6fd0c10eb5da26338fa1fc4dff17da83b331c20b682f5f5b12f38f,
   0x0b608e2110e92642dfe04745f4742a6dcfcca88a03dfc9a8dacef32ade746b7b,
   0x3010f1ecd5e6bf4ee41eb35924f2e6dbe0766d5cb8372c495118fb53373afbf7,
   0x14ab480170c41841c5971ba00763326857abd6c17dce2223fbaec13449a5174e⟩
private def slot3HNegA_cp3 : ExtPoint :=
  ⟨0x2d1d445b8ef40c30427d42197448daee854e65dcd5e47a07fe62b3dc51aca961,
   0x28f3cf6e5283021eb2395dc8355666d8818df19c1d0486ca3f96e01b65c85a05,
   0x3b1b88aac43d6a43b2ab9f3382bdb08f363263e26e58a1f7d6452b0c2a667e8e,
   0x4dd9147816a500b9139eccfbcf55b1afadf139e880c54412078c76906cf918a7⟩
private def slot3HNegA_cp4 : ExtPoint :=
  ⟨0x5dd07c528b56c2480da36e427e13fa617d39887dd394340c76cc77c0a41a9c25,
   0x0533713796bb9a72a3506466b37414479b2acf579ddc8a1b3619e4287f445e81,
   0x606ce3f436dd04de7228d1aa181cc15844ea217451c55ad57a1fe73266d6e8d1,
   0x6d8fc2bd573ef2ebd3e7dbe2fdb144111e09d713917259fa224cfb12645996fc⟩
private def slot3HNegA_cp5 : ExtPoint :=
  ⟨0x005a586230dd7db368c246d32afb61d6808d05d78b9fccd9b67157caa9abdbe4,
   0x068b85fb496e780649b3241399c3685b8cd905e0b7bdd66c9300a3ec5340be13,
   0x6ade391b209af61243108e530b45db2fdd65441b5bc13d5498529dc7bb90d7d8,
   0x5bb061057157954eaf984f2ce5fd2b9b7293b6a03271a86d681f1430510414a2⟩
private def slot3HNegA_cp6 : ExtPoint :=
  ⟨0x1d52a37263f898f0f7b1b00cad007c6b9be2968b516ad8c53889646837b5283d,
   0x43f053a819c4c06ed7ae74fd3b6ba159becf3ca3b846eb3a463740a064e209f1,
   0x12dcc5afb2b51207896a41c4b9da887875e6f9e585fea0a4af96e1ccf32c3a01,
   0x4c6fa34bc989ba5cbbea68944894d4536707628e4fad26b72327210b764bfb32⟩
private def slot3HNegA_cp7 : ExtPoint :=
  ⟨0x438b4e986b25038b8ce5a705caa16cff38074bcab77e230b733021634177d8b0,
   0x792927308522874015d50326e0779e0f6a4f4eded8e3ebdf0b57b1fe1221f593,
   0x78b15b9079866aaf768c9f3cf79f2cf295561eb4c584fc9a8e7ba65f2d9150c4,
   0x32a680deec0ef80ce86b1865b95d76ff1199010ec02c89c15719af4b2a4fd048⟩
private def slot3HNegA_cp8 : ExtPoint :=
  ⟨0x4bcec89a069808cf5bfba3905f6bafe395ac6c0cf26bac5304b030dbe6a24cdd,
   0x2b07873cfda1206548ce109df6ae899bf48a19d791bd6d63e396c3160b762344,
   0x03c9e7327770bedc20e2088e938ba26c45b721e35059848ad77f6f8886ef5810,
   0x077c23004dec09461589d6b4f80bd013a77a2d04d85e8bbe912e76e3fdccb57b⟩
set_option maxRecDepth 4096 in
private theorem slot3HNegA_eq :
    edScalarmult slot3H_nat (edPointNeg pkPt3) = slot3HNegA_cp8 := by
  have c1 : edSmulChunkC 32 224 slot3H_nat (edPointNeg pkPt3) edPointNeutral =
      slot3HNegA_cp1 := edPointEqBC_eq (by decide)
  have c2 : edSmulChunkC 32 192 slot3H_nat (edPointNeg pkPt3) slot3HNegA_cp1 =
      slot3HNegA_cp2 := edPointEqBC_eq (by decide)
  have c3 : edSmulChunkC 32 160 slot3H_nat (edPointNeg pkPt3) slot3HNegA_cp2 =
      slot3HNegA_cp3 := edPointEqBC_eq (by decide)
  have c4 : edSmulChunkC 32 128 slot3H_nat (edPointNeg pkPt3) slot3HNegA_cp3 =
      slot3HNegA_cp4 := edPointEqBC_eq (by decide)
  have c5 : edSmulChunkC 32 96 slot3H_nat (edPointNeg pkPt3) slot3HNegA_cp4 =
      slot3HNegA_cp5 := edPointEqBC_eq (by decide)
  have c6 : edSmulChunkC 32 64 slot3H_nat (edPointNeg pkPt3) slot3HNegA_cp5 =
      slot3HNegA_cp6 := edPointEqBC_eq (by decide)
  have c7 : edSmulChunkC 32 32 slot3H_nat (edPointNeg pkPt3) slot3HNegA_cp6 =
      slot3HNegA_cp7 := edPointEqBC_eq (by decide)
  have c8 : edSmulChunkC 32 0 slot3H_nat (edPointNeg pkPt3) slot3HNegA_cp7 =
      slot3HNegA_cp8 := edPointEqBC_eq (by decide)
  unfold edScalarmult
  rw [show (256 : Nat) = 32 + 224 by decide, edScalarmultAux_splitC, c1,
      show (224 : Nat) = 32 + 192 by decide, edScalarmultAux_splitC, c2,
      show (192 : Nat) = 32 + 160 by decide, edScalarmultAux_splitC, c3,
      show (160 : Nat) = 32 + 128 by decide, edScalarmultAux_splitC, c4,
      show (128 : Nat) = 32 + 96 by decide, edScalarmultAux_splitC, c5,
      show (96 : Nat) = 32 + 64 by decide, edScalarmultAux_splitC, c6,
      show (64 : Nat) = 32 + 32 by decide, edScalarmultAux_splitC, c7,
      show (32 : Nat) = 32 + 0 by decide, edScalarmultAux_splitC, c8]
  rfl

/-! ## 6. Public Headline Decision Certificates (`<= std3`) -/

public section

/-- `sc1` (`boot0` own self-check under slot 0 `"bao1"`): `VERIFY_STRICT`'s `VerifyRawRCalcSpec`
forces `rCalc = sc1RBytes` (hence `memcmp == 0` and `a0 = 0#32`). -/
theorem sc1_boot0_self_check_accept {A : ExtPoint} {rCalc : List UInt8}
    (hDecA : edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk) = some A)
    (hSpec : VerifyRawRCalcSpec false (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk)
      sc1RBytes sc1SBytes sc1MsgBytes A rCalc) :
    rCalc = sc1RBytes := by
  have hAeq : A = pkPt0 := Option.some.inj (hDecA.symm.trans pkPt0_decode)
  subst hAeq
  have hAV : pkPt0.Valid := (edPointDecode_valid pkPt0_decode).1
  have hSEq : leBytesToNat sc1SBytes = sc1S_nat := by decide
  have hSLt : leBytesToNat sc1SBytes < edL := by rw [hSEq]; exact Nat.blt_eq.mp (by decide)
  have hHEq : leBytesToNat sc1HDigest % edL = sc1H_nat := beq_iff_eq.mp (by decide)
  have hStraus : (edPointAdd (edScalarmult (leBytesToNat sc1SBytes) edPointBase)
      (edScalarmult (leBytesToNat (sha512
        ((if false then ed25519phDom2 1 [] else []) ++ sc1RBytes ++
          bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk ++ sc1MsgBytes)) % edL)
        (edPointNeg pkPt0))).Equiv sc1RPt := by
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [hSEq, sc1_sha512_chal, hHEq, sc1SB_eq, sc1HNegA_eq]
    exact (edEquivBC_iff _ _).mp (by decide)
  exact verifyRawRCalcSpec_eq_of_straus hAV sc1RPt_decode hSLt hStraus hSpec

/-- `vexStage1Bytes` under burned-in slot `0`: `VERIFY_PH`'s `VerifyRawRCalcSpec` forces
`rCalc ≠ vexRBytes` (hence `memcmp ≠ 0` and `a0 = 1#32`). -/
theorem vexStage1_slot0_reject {A : ExtPoint} {rCalc : List UInt8}
    (hDecA : edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk) = some A)
    (hSpec : VerifyRawRCalcSpec true (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk)
      vexRBytes vexSBytes vexStage1PhDigest A rCalc) :
    rCalc ≠ vexRBytes := by
  have hAeq : A = pkPt0 := Option.some.inj (hDecA.symm.trans pkPt0_decode)
  subst hAeq
  have hAV : pkPt0.Valid := (edPointDecode_valid pkPt0_decode).1
  have hSEq : leBytesToNat vexSBytes = vexS_nat_c := by decide
  have hSLt : leBytesToNat vexSBytes < edL := by rw [hSEq]; exact Nat.blt_eq.mp (by decide)
  have hHEq : leBytesToNat vexSlot0HDigest % edL = slot0H_nat := beq_iff_eq.mp (by decide)
  have hNotStraus : ¬ (edPointAdd (edScalarmult (leBytesToNat vexSBytes) edPointBase)
      (edScalarmult (leBytesToNat (sha512
        ((if true then ed25519phDom2 1 [] else []) ++ vexRBytes ++
          bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk ++ vexStage1PhDigest)) % edL)
        (edPointNeg pkPt0))).Equiv vexRPt := by
    simp only [↓reduceIte]
    rw [hSEq, slot0_sha512_chal, hHEq, vexSBc_eq, slot0HNegA_eq, ← edEquivBC_iff]
    decide
  exact verifyRawRCalcSpec_ne_of_straus hAV vexRPt_decode hSLt hNotStraus hSpec

/-- `vexStage1Bytes` under burned-in slot `1`: `VERIFY_PH`'s `VerifyRawRCalcSpec` forces
`rCalc ≠ vexRBytes` (hence `memcmp ≠ 0` and `a0 = 1#32`). -/
theorem vexStage1_slot1_reject {A : ExtPoint} {rCalc : List UInt8}
    (hDecA : edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨1, by decide⟩).pk) = some A)
    (hSpec : VerifyRawRCalcSpec true (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨1, by decide⟩).pk)
      vexRBytes vexSBytes vexStage1PhDigest A rCalc) :
    rCalc ≠ vexRBytes := by
  have hAeq : A = pkPt1 := Option.some.inj (hDecA.symm.trans pkPt1_decode)
  subst hAeq
  have hAV : pkPt1.Valid := (edPointDecode_valid pkPt1_decode).1
  have hSEq : leBytesToNat vexSBytes = vexS_nat_c := by decide
  have hSLt : leBytesToNat vexSBytes < edL := by rw [hSEq]; exact Nat.blt_eq.mp (by decide)
  have hHEq : leBytesToNat vexSlot1HDigest % edL = slot1H_nat := beq_iff_eq.mp (by decide)
  have hNotStraus : ¬ (edPointAdd (edScalarmult (leBytesToNat vexSBytes) edPointBase)
      (edScalarmult (leBytesToNat (sha512
        ((if true then ed25519phDom2 1 [] else []) ++ vexRBytes ++
          bv256ToLEBytes (bao1xBoot0Pubkeys ⟨1, by decide⟩).pk ++ vexStage1PhDigest)) % edL)
        (edPointNeg pkPt1))).Equiv vexRPt := by
    simp only [↓reduceIte]
    rw [hSEq, slot1_sha512_chal, hHEq, vexSBc_eq, slot1HNegA_eq, ← edEquivBC_iff]
    decide
  exact verifyRawRCalcSpec_ne_of_straus hAV vexRPt_decode hSLt hNotStraus hSpec

/-- `vexStage1Bytes` under burned-in slot `2`: `VERIFY_PH`'s `VerifyRawRCalcSpec` forces
`rCalc ≠ vexRBytes` (hence `memcmp ≠ 0` and `a0 = 1#32`). -/
theorem vexStage1_slot2_reject {A : ExtPoint} {rCalc : List UInt8}
    (hDecA : edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨2, by decide⟩).pk) = some A)
    (hSpec : VerifyRawRCalcSpec true (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨2, by decide⟩).pk)
      vexRBytes vexSBytes vexStage1PhDigest A rCalc) :
    rCalc ≠ vexRBytes := by
  have hAeq : A = pkPt2 := Option.some.inj (hDecA.symm.trans pkPt2_decode)
  subst hAeq
  have hAV : pkPt2.Valid := (edPointDecode_valid pkPt2_decode).1
  have hSEq : leBytesToNat vexSBytes = vexS_nat_c := by decide
  have hSLt : leBytesToNat vexSBytes < edL := by rw [hSEq]; exact Nat.blt_eq.mp (by decide)
  have hHEq : leBytesToNat vexSlot2HDigest % edL = slot2H_nat := beq_iff_eq.mp (by decide)
  have hNotStraus : ¬ (edPointAdd (edScalarmult (leBytesToNat vexSBytes) edPointBase)
      (edScalarmult (leBytesToNat (sha512
        ((if true then ed25519phDom2 1 [] else []) ++ vexRBytes ++
          bv256ToLEBytes (bao1xBoot0Pubkeys ⟨2, by decide⟩).pk ++ vexStage1PhDigest)) % edL)
        (edPointNeg pkPt2))).Equiv vexRPt := by
    simp only [↓reduceIte]
    rw [hSEq, slot2_sha512_chal, hHEq, vexSBc_eq, slot2HNegA_eq, ← edEquivBC_iff]
    decide
  exact verifyRawRCalcSpec_ne_of_straus hAV vexRPt_decode hSLt hNotStraus hSpec

/-- `vexStage1Bytes` under burned-in slot `3` (`"dev "`): `VERIFY_PH`'s `VerifyRawRCalcSpec`
forces `rCalc = vexRBytes` (hence `memcmp == 0` and `a0 = 0#32`). -/
theorem vexStage1_slot3_accept {A : ExtPoint} {rCalc : List UInt8}
    (hDecA : edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk) = some A)
    (hSpec : VerifyRawRCalcSpec true (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk)
      vexRBytes vexSBytes vexStage1PhDigest A rCalc) :
    rCalc = vexRBytes := by
  have hAeq : A = pkPt3 := Option.some.inj (hDecA.symm.trans pkPt3_decode)
  subst hAeq
  have hAV : pkPt3.Valid := (edPointDecode_valid pkPt3_decode).1
  have hSEq : leBytesToNat vexSBytes = vexS_nat_c := by decide
  have hSLt : leBytesToNat vexSBytes < edL := by rw [hSEq]; exact Nat.blt_eq.mp (by decide)
  have hHEq : leBytesToNat vexStage1HDigest % edL = slot3H_nat := beq_iff_eq.mp (by decide)
  have hStraus : (edPointAdd (edScalarmult (leBytesToNat vexSBytes) edPointBase)
      (edScalarmult (leBytesToNat (sha512
        ((if true then ed25519phDom2 1 [] else []) ++ vexRBytes ++
          bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk ++ vexStage1PhDigest)) % edL)
        (edPointNeg pkPt3))).Equiv vexRPt := by
    simp only [↓reduceIte]
    rw [hSEq, slot3_sha512_chal, hHEq, vexSBc_eq, slot3HNegA_eq]
    exact (edEquivBC_iff _ _).mp (by decide)
  exact verifyRawRCalcSpec_eq_of_straus hAV vexRPt_decode hSLt hStraus hSpec

/-- Exact `sha512` challenge digest lemmas exposed for `FiveCoreBoot0EarlyTrace`/`RealTrace`. -/
theorem sc1_chal_sha512_exact :
    sha512 (sc1RBytes ++ bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk ++ sc1MsgBytes) =
      sc1HDigest := sc1_sha512_chal

theorem vexSlot0_chal_sha512_exact :
    sha512 (ed25519phDom2 1 [] ++ vexRBytes ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk ++ vexStage1PhDigest) =
      vexSlot0HDigest := slot0_sha512_chal

theorem vexSlot1_chal_sha512_exact :
    sha512 (ed25519phDom2 1 [] ++ vexRBytes ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨1, by decide⟩).pk ++ vexStage1PhDigest) =
      vexSlot1HDigest := slot1_sha512_chal

theorem vexSlot2_chal_sha512_exact :
    sha512 (ed25519phDom2 1 [] ++ vexRBytes ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨2, by decide⟩).pk ++ vexStage1PhDigest) =
      vexSlot2HDigest := slot2_sha512_chal

theorem vexSlot3_chal_sha512_exact :
    sha512 (ed25519phDom2 1 [] ++ vexRBytes ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk ++ vexStage1PhDigest) =
      vexStage1HDigest := slot3_sha512_chal

theorem bao1xBoot0Pubkey_decode_exists (k : Fin 4) :
    ∃ A : ExtPoint, edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys k).pk) = some A := by
  rcases k with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨pkPt0, pkPt0_decode⟩
  | 1, _ => exact ⟨pkPt1, pkPt1_decode⟩
  | 2, _ => exact ⟨pkPt2, pkPt2_decode⟩
  | 3, _ => exact ⟨pkPt3, pkPt3_decode⟩

theorem pkPt0_not_smallOrder_of_decode {A : ExtPoint}
    (hDec : edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk) = some A) :
    ¬edIsSmallOrder A := by
  have hEq : A = pkPt0 := Option.some.inj (hDec.symm.trans pkPt0_decode)
  subst hEq
  intro hSm
  have hNe : (edPointMul8 pkPt0).X % p25519 ≠ 0 := by decide
  exact hNe hSm.1

theorem sc1R_decode_and_not_smallOrder :
    ∃ R : ExtPoint, edPointDecode sc1RBytes = some R ∧ ¬edIsSmallOrder R := by
  refine ⟨sc1RPt, sc1RPt_decode, fun hSm => ?_⟩
  have hNe : (edPointMul8 sc1RPt).X % p25519 ≠ 0 := by decide
  exact hNe hSm.1

theorem sc1SBytes_lt_edL : leBytesToNat sc1SBytes < edL := by
  have hSEq : leBytesToNat sc1SBytes = sc1S_nat := by decide
  rw [hSEq]; exact Nat.blt_eq.mp (by decide)

theorem vexSBytes_lt_edL : leBytesToNat vexSBytes < edL := by
  have hSEq : leBytesToNat vexSBytes = vexS_nat_c := by decide
  rw [hSEq]; exact Nat.blt_eq.mp (by decide)

end -- public section

public theorem vexStage1_prehash_sha512_exact :
    sha512 vexStage1SignedPayloadBytes = vexStage1PhDigest :=
  vexStage1_sha512_payload

/-! ## 7. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.sc1_boot0_self_check_accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sc1_boot0_self_check_accept

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_slot0_reject'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vexStage1_slot0_reject

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_slot1_reject'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vexStage1_slot1_reject

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_slot2_reject'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vexStage1_slot2_reject

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_slot3_accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vexStage1_slot3_accept

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
