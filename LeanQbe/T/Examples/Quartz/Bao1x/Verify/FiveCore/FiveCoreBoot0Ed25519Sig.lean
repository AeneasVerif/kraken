/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Spec
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Kernel-Checked RFC 8032 Ed25519ph Signature Certificate for `vexStage1Bytes`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Ed25519Sig`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) cryptographic proof that the real 64-byte
`dev.key` Ed25519ph signature embedded in `vexStage1Bytes[0x04..0x43]` (`vexStage1SigHeader`)
satisfies BOTH `Boot0.rfc8032Ed25519phStrictOracle` AND `Boot0.rfc8032Ed25519phOracle` under
burned-in slot `3` (`TAG_DEV = "dev "` in `bao1x-boot0.img`) for EVERY `dmem` satisfying
`FiveCoreMemLayout dmem x`:

1. `memLoadU8_of_loadU32`: extracts exact little-endian byte loads from any 4-byte `Mem.loadInt`.
2. `vexStage1_signedPayload_memReadsBytes`: links `FiveCoreMemLayout dmem x` directly to
   `MemReadsBytes dmem (BOOT1_START + BitVec.ofNat 32 UNSIGNED_LEN) vexStage1SignedPayloadBytes`.
3. `vexStage1_sha512_payload` & `vexStage1_sha512_chal`: exact FIPS 180-4 SHA-512 prehash (`924` B,
   `8` blocks) and RFC 8032 Ed25519ph challenge digest (`162` B, `2` blocks).
4. `vexStage1_rfc8032_ed25519ph_valid`: proves canonical non-small-order `A` & `R`, canonical
   `S < edL`, exact twisted-Edwards verification `[8S]B ≡ [8]R + [8h]A`, and therefore BOTH
   `rfc8032Ed25519phStrictOracle.sigAccepted` and `ImageAcceptedUnderKey rfc8032Ed25519phOracle`!
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (mod_mul_pow_step pow2_chunk_exp
  pow_sqr_sqr_mul_mod)

/-! ## 1. Little-Endian Word-to-Byte Helpers & Payload Byte Representation -/

@[expose] public section

/-- Expand a list of 32-bit words into its little-endian byte list. -/
def wordListToBytesLE : List (BitVec 32) → List UInt8
  | [] => []
  | w :: ws =>
    [ UInt8.ofBitVec (w.extractLsb' 0 8),
      UInt8.ofBitVec (w.extractLsb' 8 8),
      UInt8.ofBitVec (w.extractLsb' 16 8),
      UInt8.ofBitVec (w.extractLsb' 24 8) ] ++ wordListToBytesLE ws

/-- Exact `924`-byte signed payload `vexStage1Bytes[0x84..0x420]`. -/
def vexStage1SignedPayloadBytes : List UInt8 :=
  wordListToBytesLE vexStage1SignedWords

/-- Exact 64-byte FIPS 180-4 SHA-512 prehash `PH(vexStage1Bytes[0x84..0x420])`. -/
def vexStage1PhDigest : List UInt8 :=
  [ 0x5b, 0x2a, 0xba, 0x4e, 0x38, 0x41, 0xb6, 0xc8, 0x74, 0x8f, 0xf6, 0xce,
    0xdf, 0xce, 0x0c, 0x70, 0x03, 0x4d, 0xfd, 0xd3, 0x52, 0x72, 0xde, 0xb9,
    0xa1, 0x61, 0x23, 0xcb, 0x6b, 0xf5, 0xff, 0xfa, 0x3f, 0x96, 0x3d, 0xd0,
    0x93, 0xd6, 0x5a, 0x7b, 0x0b, 0x3c, 0xb5, 0xea, 0x66, 0x46, 0x1b, 0x7c,
    0x2a, 0x56, 0x36, 0x59, 0xe8, 0x90, 0x1a, 0x3d, 0xe3, 0x42, 0xc7, 0xaa,
    0x17, 0x21, 0x7b, 0xbc ]

/-- Exact 64-byte RFC 8032 Ed25519ph challenge digest `SHA-512(dom2(1,"") || R || pk || PH(M))`. -/
def vexStage1HDigest : List UInt8 :=
  [ 0x78, 0xf3, 0x7f, 0xcb, 0xce, 0x26, 0xd3, 0xcb, 0x9b, 0x4b, 0x38, 0xd1,
    0x0f, 0x39, 0xe4, 0x1e, 0x1f, 0xcc, 0xa6, 0xb2, 0x23, 0x6e, 0x27, 0x7e,
    0xe8, 0x89, 0x98, 0x19, 0x0a, 0x54, 0x23, 0xcc, 0xb1, 0x1e, 0xaa, 0xaa,
    0x76, 0x2d, 0x78, 0x61, 0xb5, 0x2f, 0xf5, 0xc2, 0xd6, 0x9b, 0x15, 0x5f,
    0x3a, 0x73, 0x60, 0x28, 0x3c, 0x59, 0x2a, 0x6a, 0x2a, 0x04, 0x54, 0xb9,
    0x3d, 0xce, 0x2c, 0x7e ]

end -- @[expose] public section

private theorem wordListToBytesLE_length (ws : List (BitVec 32)) :
    (wordListToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ rest ih =>
    simp only [wordListToBytesLE, List.length_append, List.length_cons, List.length_nil, ih]
    rw [Nat.mul_add, Nat.add_comm 4]

private theorem wordListToBytesLE_getD (ws : List (BitVec 32)) (i : Nat) (hi : i < 4 * ws.length) :
    (wordListToBytesLE ws).getD i 0 =
      UInt8.ofBitVec ((ws[i / 4]'(Nat.div_lt_of_lt_mul hi)).extractLsb' (8 * (i % 4)) 8) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [wordListToBytesLE]
    have hLen4 : ([UInt8.ofBitVec (w.extractLsb' 0 8), UInt8.ofBitVec (w.extractLsb' 8 8),
      UInt8.ofBitVec (w.extractLsb' 16 8), UInt8.ofBitVec (w.extractLsb' 24 8)] :
      List UInt8).length = 4 := rfl
    by_cases hlt : i < 4
    · have hd0 : i / 4 = 0 := Nat.div_eq_of_lt hlt
      have hm : i % 4 = i := Nat.mod_eq_of_lt hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hLen4 ▸ hlt)]
      simp only [hd0, hm, List.getElem_cons_zero]
      match i, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · have hge : 4 ≤ i := Nat.le_of_not_lt hlt
      have hi' : i - 4 < 4 * rest.length := by
        simp only [List.length_cons, Nat.mul_add] at hi
        exact Nat.sub_lt_left_of_lt_add hge (by rwa [Nat.add_comm])
      have hSub : i / 4 = (i - 4) / 4 + 1 := Nat.div_eq_sub_div (by decide) hge
      have hMod : i % 4 = (i - 4) % 4 := Nat.mod_eq_sub_mod hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (hLen4 ▸ hge), hLen4]
      rw [← List.getD_eq_getElem?_getD, ih (i - 4) hi']
      simp only [hSub, hMod, List.getElem_cons_succ]

private theorem u8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; exact congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq h)

private theorem ed_div256_pack {b r : Nat} (hb : b < 256) : (b + 256 * r) / 256 = r := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem ed_mod256_pack {b r : Nat} (hb : b < 256) : (b + 256 * r) % 256 = b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Extract exact byte `k < 4` (`memLoadU8`) from any 4-byte little-endian `Mem.loadInt`. -/
public theorem memLoadU8_of_loadU32 {dmem : Mem 32} {addr w : BitVec 32}
    (h : Mem.loadInt dmem addr 4 = some (w.toNat : Int)) (k : Nat) (hk : k < 4) :
    memLoadU8 dmem (addr + BitVec.ofNat 32 k) (w.extractLsb' (8 * k) 8) := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.mapM_append, List.mapM_cons, List.mapM_nil,
    id_eq, Option.pure_def, Option.bind_eq_bind] at h
  cases h0 : dmem.get? (addr + BitVec.ofNat 32 0) with
  | none => rw [h0] at h; simp at h
  | some b0 =>
    cases h1 : dmem.get? (addr + BitVec.ofNat 32 1) with
    | none => rw [h0, h1] at h; simp at h
    | some b1 =>
      cases h2 : dmem.get? (addr + BitVec.ofNat 32 2) with
      | none => rw [h0, h1, h2] at h; simp at h
      | some b2 =>
        cases h3 : dmem.get? (addr + BitVec.ofNat 32 3) with
        | none => rw [h0, h1, h2, h3] at h; simp at h
        | some b3 =>
          rw [h0, h1, h2, h3] at h
          simp only [Option.bind_some, Option.map_some, Option.some.injEq,
            List.cons_append, List.nil_append, Int.ofBytes, List.foldr_cons, List.foldr_nil,
            Int.zero_mul, Int.zero_add] at h
          have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
          have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
          have hW : w.toNat =
              b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) :=
            Int.ofNat.inj (by
              simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul,
                show ((256 : Nat) : Int) = 256 from rfl, Int.add_comm, Int.mul_comm] using h.symm)
          have hGet : dmem.get? (addr + BitVec.ofNat 32 k) =
              some (UInt8.ofBitVec (w.extractLsb' (8 * k) 8)) := by
            have hEx : (w.extractLsb' (8 * k) 8).toNat = (w.toNat / 2 ^ (8 * k)) % 256 := by
              rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
            match k, hk with
            | 0, _ => rw [h0]; exact congrArg some (u8_eq_of_toNat_eq (by
                change b0.toNat = (w.extractLsb' 0 8).toNat
                rw [hEx, hW, Nat.pow_zero, Nat.div_one, ed_mod256_pack hb0]))
            | 1, _ => rw [h1]; exact congrArg some (u8_eq_of_toNat_eq (by
                change b1.toNat = (w.extractLsb' 8 8).toNat
                rw [hEx, hW, show 2 ^ (8 * 1) = 256 from rfl, ed_div256_pack hb0,
                    ed_mod256_pack hb1]))
            | 2, _ => rw [h2]; exact congrArg some (u8_eq_of_toNat_eq (by
                change b2.toNat = (w.extractLsb' 16 8).toNat
                rw [hEx, hW, show 2 ^ (8 * 2) = 256 * 256 from rfl, ← Nat.div_div_eq_div_mul,
                    ed_div256_pack hb0, ed_div256_pack hb1, ed_mod256_pack hb2]))
            | 3, _ => rw [h3]; exact congrArg some (u8_eq_of_toNat_eq (by
                change b3.toNat = (w.extractLsb' 24 8).toNat
                rw [hEx, hW, show 2 ^ (8 * 3) = 256 * 256 * 256 from rfl, ← Nat.div_div_eq_div_mul,
                    ← Nat.div_div_eq_div_mul, ed_div256_pack hb0, ed_div256_pack hb1,
                    ed_div256_pack hb2, Nat.mod_eq_of_lt hb3]))
          unfold memLoadU8
          rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
          simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
            hGet, List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
          rfl

public theorem vexStage1SignedPayloadBytes_length : vexStage1SignedPayloadBytes.length = 924 := by
  unfold vexStage1SignedPayloadBytes
  rw [wordListToBytesLE_length, vexStage1SignedWords_length]

/-- Every memory satisfying `FiveCoreMemLayout dmem x` maps the exact `924`-byte signed payload
`vexStage1SignedPayloadBytes` at `BOOT1_START + UNSIGNED_LEN` (`0x6002_0084`). -/
public theorem vexStage1_signedPayload_memReadsBytes {dmem : Mem 32} {x : BitVec 32}
    (hL : FiveCoreMemLayout dmem x) :
    MemReadsBytes dmem (BOOT1_START + BitVec.ofNat 32 UNSIGNED_LEN)
      vexStage1SignedPayloadBytes := by
  intro i hi
  rw [vexStage1SignedPayloadBytes_length] at hi
  have hSz : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
  have hU : UNSIGNED_LEN = 132 := rfl
  have hQ : i / 4 < 231 := Nat.div_lt_of_lt_mul hi
  have hOffLe : UNSIGNED_LEN + 4 * (i / 4) + 4 ≤ vexStage1Bytes.size := by
    rw [hSz, hU]
    exact Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hQ)) 132) 4
  have hWord := hL.2.1 (UNSIGNED_LEN + 4 * (i / 4)) hOffLe
  rw [vexStage1Bytes_signedWord_eq (i / 4) hQ] at hWord
  have hByte := memLoadU8_of_loadU32 hWord (i % 4) (Nat.mod_lt i (by decide))
  have hAddrEq : BOOT1_START + BitVec.ofNat 32 UNSIGNED_LEN + BitVec.ofNat 32 i =
      BOOT1_START + BitVec.ofNat 32 (UNSIGNED_LEN + 4 * (i / 4)) + BitVec.ofNat 32 (i % 4) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        Nat.add_assoc, Nat.div_add_mod]
  rw [hAddrEq]
  have hGetD := wordListToBytesLE_getD vexStage1SignedWords i
    (by rw [vexStage1SignedWords_length]; exact hi)
  change dmem.loadInt _ 1 = some ((vexStage1SignedPayloadBytes.getD i 0).toNat : Int)
  unfold vexStage1SignedPayloadBytes
  rw [hGetD]
  exact hByte

/-! ## 2. Private Curve-Decode & Chunked Scalar-Multiplication Helpers -/

private def fePowOnesStep (z : Nat) : Nat → Nat → Nat
  | 0, acc => acc % p25519
  | n + 1, acc => fePowOnesStep z n ((acc ^ 2 % p25519 * z) % p25519)

private theorem fePowOnesStep_eq (z : Nat) :
    ∀ (n acc : Nat), fePowOnesStep z n acc = (acc ^ (2 ^ n) * z ^ (2 ^ n - 1)) % p25519
  | 0, acc => by simp [fePowOnesStep]
  | n + 1, acc => by
    unfold fePowOnesStep
    rw [fePowOnesStep_eq z n, Nat.mul_mod, mod_mul_pow_step, ← Nat.mul_mod, Nat.mul_assoc,
        ← Nat.pow_add]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have he1 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have he2 : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_sub_assoc h1]
    rw [he1, he2]

private def checkOnes (k z : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | acc, nxt :: rest => (fePowOnesStep z k acc == nxt) && checkOnes k z nxt rest

private theorem checkOnes_sound (k z : Nat) :
    ∀ (m acc : Nat) (ws : List Nat),
      acc = z ^ (2 ^ (k * m) - 1) % p25519 → checkOnes k z acc ws = true →
      ws.getLastD acc = z ^ (2 ^ (k * (m + ws.length)) - 1) % p25519
  | m, acc, [], hacc, _ => by simpa using hacc
  | m, acc, nxt :: rest, hacc, hchk => by
    unfold checkOnes at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hstep, hrest⟩
    have hnxt : nxt = z ^ (2 ^ (k * (m + 1)) - 1) % p25519 := by
      rw [← hstep, fePowOnesStep_eq, hacc, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod,
          ← Nat.pow_mul, ← Nat.pow_add, pow2_chunk_exp]
    have ih := checkOnes_sound k z (m + 1) nxt rest hnxt hrest
    have hlast : (nxt :: rest).getLastD acc = rest.getLastD nxt := by cases rest <;> rfl
    have hlen : m + 1 + rest.length = m + (nxt :: rest).length := by
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    rw [hlast, ih, hlen]

private def checkPow252m3 (z : Nat) (ws : List Nat) (res : Nat) : Bool :=
  (ws.length == 25) && checkOnes 10 z 1 ws &&
  (((ws.getLastD 1 ^ 2 % p25519) ^ 2 % p25519 * z) % p25519 == res)

private theorem checkPow252m3_sound_aux {z k e res : Nat}
    (hk : e = 4 * k + 1) (he : e = (p25519 - 5) / 8)
    (hfin : (((z ^ k % p25519) ^ 2 % p25519) ^ 2 % p25519 * z) % p25519 = res) :
    fePow252m3 z = res := by
  rw [fePow252m3_eq_pow, ← he, fePowMod_eq_pow, hk, ← pow_sqr_sqr_mul_mod]; exact hfin

private theorem checkPow252m3_sound {z : Nat} {ws : List Nat} {res : Nat}
    (h : checkPow252m3 z ws res = true) : fePow252m3 z = res := by
  unfold checkPow252m3 at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hlen, hones⟩, hfin⟩
  have h1 : (1 : Nat) = z ^ (2 ^ (10 * 0) - 1) % p25519 := by simp [Nat.pow_zero]; decide
  have h250 := checkOnes_sound 10 z 0 1 ws h1 hones
  rw [hlen] at h250; rw [h250] at hfin
  exact checkPow252m3_sound_aux rfl (by decide) hfin

private def edPointDecodeXB (y signBit u v cand : Nat) : Option ExtPoint :=
  let vrr := feMul v (cand ^ 2 % p25519)
  let xOpt := if vrr == u then some cand
    else if vrr == feNeg u then some (feMul cand edSqrtM1) else none
  match xOpt with
  | none => none
  | some x0 =>
    if (x0 == 0) && (signBit == 1) then none
    else let x := if x0 % 2 != signBit then feNeg x0 else x0; some ⟨x, y, 1, feMul x y⟩

private theorem edPointDecodeXB_eq (y signBit u v cand : Nat) :
    edPointDecodeXB y signBit u v cand = edPointDecodeX y signBit u v cand := by
  unfold edPointDecodeXB edPointDecodeX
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

private def checkDecodeNatNonSmallOrder (raw uv7Lit : Nat) (ws : List Nat)
    (p252 : Nat) (A : ExtPoint) : Bool :=
  let y := raw % 2 ^ 255; let signBit := raw / 2 ^ 255
  let y2 := y ^ 2 % p25519; let u := feSub y2 1; let v := feAdd (feMul edD y2) 1
  let v2 := v ^ 2 % p25519; let v3 := feMul v2 v; let v4 := v2 ^ 2 % p25519
  let v7 := feMul v3 v4; let uv3 := feMul u v3; let uv7 := feMul u v7
  Nat.blt y p25519 && (uv7 == uv7Lit) && checkPow252m3 uv7Lit ws p252 &&
  match edPointDecodeXB y signBit u v (feMul uv3 p252) with
  | some A' => (A' == A) && !edIsSmallOrderB A
  | none    => false

private theorem checkDecodeNatNonSmallOrder_sound {bs : List UInt8}
    {raw uv7Lit : Nat} {ws : List Nat} {p252 : Nat} {A : ExtPoint}
    (hlen : bs.length = 32) (hraw : leBytesToNat bs = raw)
    (h : checkDecodeNatNonSmallOrder raw uv7Lit ws p252 A = true) :
    edPointDecode bs = some A ∧ ¬ edIsSmallOrder A := by
  unfold checkDecodeNatNonSmallOrder at h; dsimp only at h
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, edPointDecodeXB_eq] at h
  rcases h with ⟨⟨⟨hyLt, huvEq⟩, hpowB⟩, hmatch⟩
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
    simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, hraw, hnotGe,
      show ∀ a, feSqr a = a ^ 2 % p25519 from fun a => by simp [feSqr, Nat.pow_two]]
    rw [hPow]
  cases hx : edPointDecodeX (raw % 2 ^ 255) (raw / 2 ^ 255) _ _ _ with
  | none => rw [hx] at hmatch; cases hmatch
  | some A' =>
    rw [hx] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmatch
    rcases hmatch with ⟨rfl, hNS⟩
    exact ⟨hDecEq.trans hx, fun hs => by rw [(edIsSmallOrderB_iff A').mpr hs] at hNS; cases hNS⟩

private def edPointEqB (P Q : ExtPoint) : Bool :=
  (P.X == Q.X) && (P.Y == Q.Y) && (P.Z == Q.Z) && (P.T == Q.T)

private theorem edPointEqB_eq {P Q : ExtPoint} (h : edPointEqB P Q = true) : P = Q := by
  rcases P with ⟨x1, y1, z1, t1⟩; rcases Q with ⟨x2, y2, z2, t2⟩
  unfold edPointEqB at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

private def edSmulStep (b : Bool) (P Q : ExtPoint) : ExtPoint :=
  let q2 := edPointDouble Q; if b then edPointAdd q2 P else q2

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
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hBit.mp h))]
      rw [hIte]; exact edScalarmultAux_split a b k P _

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

private def state512EqB (a b : State512) : Bool :=
  (a.h0 == b.h0) && (a.h1 == b.h1) && (a.h2 == b.h2) && (a.h3 == b.h3) &&
  (a.h4 == b.h4) && (a.h5 == b.h5) && (a.h6 == b.h6) && (a.h7 == b.h7)

private theorem state512EqB_eq {a b : State512} (h : state512EqB a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  unfold state512EqB at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

/-! ## 3. Exact SHA-512 Blocks, `R` Decode Certificate, & Curve Checkpoints -/

private def vexPayBlk0 : Block512 :=
  ⟨0x00010000796d7579#64, 0x336f61429c030000#64, 0x0200000001000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0xa87a5f98daabfb51#64,
   0x2fc3c2e5749b3beb#64, 0x192388d20160a7dd#64, 0x5888fb9da409523a#64, 0x62616f3179135dc6#64,
   0x67aff4f7d352b903#64, 0x28788ebf92c78678#64, 0x2138b377370b1519#64, 0x4e31288862616f32#64⟩
private def vexPayBlk1 : Block512 :=
  ⟨0x80979929edd04e40#64, 0x124b52cae9ae54b2#64, 0x4bdff72a7b8a004c#64, 0x41065bd1402078a7#64,
   0x626574611c9beae3#64, 0x2aeac87507c18094#64, 0x387eff1c74614282#64, 0xaffd8152d871352e#64,
   0xdf3f58bb64657620#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64⟩
private def vexPayBlk2 : Block512 :=
  ⟨0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64⟩
private def vexPayBlk3 : Block512 :=
  ⟨0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64⟩
private def vexPayBlk4 : Block512 :=
  ⟨0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000037441250#64⟩
private def vexPayBlk5 : Block512 :=
  ⟨0x2320040083220404#64, 0x93f23200e39c02fe#64, 0xb70502609385c53b#64, 0x3755125013067000#64,
   0xef00400637651250#64, 0x13064000ef008005#64, 0x3775125013066000#64, 0xef00c00437851250#64,
   0x13068000ef000004#64, 0x9302f00f23205400#64, 0x8322040493f22200#64, 0xe38c02feb7040161#64,
   0x3703026083220350#64, 0x2328540083220404#64, 0x93f21200e38c02fe#64, 0x0325040223a2a400#64⟩
private def vexPayBlk6 : Block512 :=
  ⟨0x6300000003a30500#64, 0x8322050083220500#64, 0x638a620023206500#64, 0x8322050083220500#64,
   0xe39c62fe93854500#64, 0x130545001306f6ff#64, 0xe31a06fc67800000#64, 0x130e200013050800#64,
   0x930530003305b502#64, 0x1305150093080500#64, 0x6300000013850800#64, 0x1345a50413090500#64,
   0x6300000013050900#64, 0x930550003305b502#64, 0x1305750093090500#64, 0x6300000013850900#64⟩
private def vexPayBlk7 : Block512 :=
  ⟨0x93d5ff0093d5f500#64, 0x3305b50013080500#64, 0x130e1000130b1000#64, 0x6300000080000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000001ce0#64⟩
private def vexPaySt1 : State512 :=
  ⟨0x3b649df8a3932e9f#64, 0xfb1b77475cec693f#64, 0xc89cf3a465da03c3#64, 0x29cfbf1b910a3bb1#64,
   0xc219965509c1d991#64, 0x17cb3c41e86f1ffe#64, 0xcf3fc50dc6855140#64, 0x1076914b39e43924#64⟩
private def vexPaySt2 : State512 :=
  ⟨0xd0600878836d56ae#64, 0xbc4fe0c8bae74a35#64, 0x1d359d113fe84272#64, 0x2c3df1b2c6e10314#64,
   0xe5b1d3df0d751185#64, 0xea71299bc5b2c634#64, 0x34009272cea1fff7#64, 0xa4a83beaa294ba0c#64⟩
private def vexPaySt3 : State512 :=
  ⟨0x7c53665b0844166a#64, 0xb470047ac4ee4147#64, 0x1247d433f00f2a7d#64, 0xffed348abc6d6d90#64,
   0x01bf56512514eb77#64, 0xc4806ab36c20e831#64, 0xd6659be5bd5f7c70#64, 0xa3285a595d92edba#64⟩
private def vexPaySt4 : State512 :=
  ⟨0x791c36f33aed13fb#64, 0x2c48a81567db14dd#64, 0xc2fe0879af31a865#64, 0x7f2c33f389f428cf#64,
   0xe92613fd4399fac0#64, 0xdc29c834d6ebfef9#64, 0x489651a6b1ed1941#64, 0x5af4707f593ce71c#64⟩
private def vexPaySt5 : State512 :=
  ⟨0xbaab0ae7cdac9be4#64, 0xe45fe57a9e4f4a48#64, 0x731b53d9ab6b0fc0#64, 0xe7fa81633d58add5#64,
   0x6a0e64d81ec8b128#64, 0x069da2adc5eb1eaf#64, 0xd88c7addd4e8767f#64, 0xe37009f599d15382#64⟩
private def vexPaySt6 : State512 :=
  ⟨0xd3fad429903058f6#64, 0xa62480766dc1f8e2#64, 0x37a252169c104cc4#64, 0x1eb50e8063602325#64,
   0x412acab9a18b8e25#64, 0x696575db3e47d30a#64, 0x497ebd9540be6ced#64, 0xc335b7d6e3aee1a6#64⟩
private def vexPaySt7 : State512 :=
  ⟨0x78cacd7b7804e7c0#64, 0x5efc3e5326007a3f#64, 0x64b2d72b48e069f1#64, 0x9c5aefe1ccf321d7#64,
   0x892f2813c741ce05#64, 0x6c3bf1fd8a2ad599#64, 0x25f83b1ef42e70bb#64, 0xe78062929393b6c3#64⟩
private def vexPaySt8 : State512 :=
  ⟨0x5b2aba4e3841b6c8#64, 0x748ff6cedfce0c70#64, 0x034dfdd35272deb9#64, 0xa16123cb6bf5fffa#64,
   0x3f963dd093d65a7b#64, 0x0b3cb5ea66461b7c#64, 0x2a563659e8901a3d#64, 0xe342c7aa17217bbc#64⟩
private def vexChalBlk0 : Block512 :=
  ⟨0x5369674564323535#64, 0x3139206e6f204564#64, 0x323535313920636f#64, 0x6c6c6973696f6e73#64,
   0x0100d7ea8d36f76e#64, 0x226d100dba277d3a#64, 0x11ece45e71115d00#64, 0x2cf96daa5ed7afeb#64,
   0x00ba1c9beae32aea#64, 0xc87507c18094387e#64, 0xff1c74614282affd#64, 0x8152d871352edf3f#64,
   0x58bb5b2aba4e3841#64, 0xb6c8748ff6cedfce#64, 0x0c70034dfdd35272#64, 0xdeb9a16123cb6bf5#64⟩
private def vexChalBlk1 : Block512 :=
  ⟨0xfffa3f963dd093d6#64, 0x5a7b0b3cb5ea6646#64, 0x1b7c2a563659e890#64, 0x1a3de342c7aa1721#64,
   0x7bbc800000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
   0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000510#64⟩
private def vexChalSt1 : State512 :=
  ⟨0x721a077792c4951e#64, 0xd32837fe0ef281af#64, 0xc950f6b53470aece#64, 0x1e38df27eb938cad#64,
   0xa95640b418efc6da#64, 0x708994c37084508f#64, 0x18f86c2f53cc659c#64, 0x37410dec5799d47e#64⟩
private def vexChalSt2 : State512 :=
  ⟨0x78f37fcbce26d3cb#64, 0x9b4b38d10f39e41e#64, 0x1fcca6b2236e277e#64, 0xe88998190a5423cc#64,
   0xb11eaaaa762d7861#64, 0xb52ff5c2d69b155f#64, 0x3a7360283c592a6a#64, 0x2a0454b93dce2c7e#64⟩

private def vexR_uv7 : Nat := 0x1f2e4ae5c117f98342a7f8814ce6d2dfcffea732a84c803d4ab109f7cb5925f6
private def vexR_ws : List Nat :=
  [ 0x2375868d36f472a53d2e156a13816eeffea4e96249521661397467484b8bfff5,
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
private def vexR_p252 : Nat := 0x5896bff99f60beb2ac94dbf622368a7d3ce467f44e9e6163ac96e66472da67b7
private def vexR_pt : ExtPoint :=
  ⟨0x784e8171279d0b2a4939b6d1f51d6a2a17ec2dbf2d834728109dd9752501206d,
   0x3a00ebafd75eaa6df92c005d11715ee4ec113a7d27ba0d106d226ef7368dead7,
   0x0000000000000000000000000000000000000000000000000000000000000001,
   0x06742194d3323c12ed4d9de689d0e312797a93614e816aafaf58be47ece89d12⟩
private def vexDevA_pt : ExtPoint :=
  ⟨0x2f3cb854e0c7c2aa377295091a063d2de1be0dc0342f7d50ac5f2ae76cc5db2d,
   0x3b583fdf2e3571d85281fdaf824261741cff7e389480c10775c8ea2ae3ea9b1c,
   0x0000000000000000000000000000000000000000000000000000000000000001,
   0x2c41df430504ee8f10ba5acbde91b0254aa3e3b1f635ee9c78c15b90f9bd435c⟩

private def vexS_nat : Nat := 0x0eb5deb2d1831b7ea6c9b8aafd0872e4ab4f4f4675380a39bb32f13db9383abd
private def vexH_nat : Nat := 0x04702427fabad6a9627465feff2af91a9ff062a3517c0579ab82e147d2a03bb7

private def vexSCkpt1 : ExtPoint :=
  ⟨0x54d0c08542aa2c23fcb009ebd8cd8a6d044e0f89f88a4fe0c53fb741a33b091a,
   0x3ca8c9caea071a81bf461670f748b23e64d0a1cb956910e2d2207da68413fd07,
   0x30bf482bfadd855cf2a6ff26a328d6d9bfa7bd2af0f92e19cd746086cb418d02,
   0x08c4730c9130ead9392a3bb8ef9bb3aa567f68207aa041ee4e0f23e8b3181a64⟩
private def vexSCkpt2 : ExtPoint :=
  ⟨0x588d4de49b834efb3b9cc0ac07df95f097d2e17653973e36af2c6930e6d47e5b,
   0x43f1621a76d3ba8920f65d321983e89305c099094c59b2474349d9a156f1a50c,
   0x3255be94c446b46ba9667080941a6d2c5eb76430efca5e2aa1dffc52b4d249af,
   0x7017353721ef1a38266912cc5af377c8cb4c53f7ec7b3858413ad07188d55d93⟩
private def vexSCkpt3 : ExtPoint :=
  ⟨0x480c41c6ae8175720d784acb3467a1118a4af153258c7d174b13c9c7bf662222,
   0x5635fec3dc13e27ffb817bfdd8bbb0e39f9a1cec85d628bd972f06119246c966,
   0x387e4aea5dcb69574f99825575d6530087442254291f1abcc8ced2afaccae90c,
   0x49ebd6b1cbd4ad146db43bb739f75dc04eed2197e52c50fc004958696c5c32e2⟩
private def vexSCkpt4 : ExtPoint :=
  ⟨0x532c8882ef77f3fb5da92174414056499ede08b29ce0ecf362ee48bb9b6cbdcc,
   0x1055168d0f5e81bc22f6a09831e0de25b8e264a066a906fe99f7eb7cd51c1e34,
   0x5db9caea6ec87cc5be4fe13760580f7586f4aa1717442cfe1ed291a0d39138fa,
   0x51dc2316afab2a31f6deafe35a27cd929eb8893cff29ee213d3cea60092fbba3⟩
private def vexSCkpt5 : ExtPoint :=
  ⟨0x2539f34c997be29574fe9fa80ddcf43f9d10d6a59441615f27ff730ff5f96df6,
   0x786f5f4628d1bf61e98488408755fc41cf1c30ee5351b545d90896d3d7eadcc6,
   0x1af4bf339cc473d1dc4ee453dde6e584c2d8f26e6aeb53ba8539bd08ce534937,
   0x7605572f3ded6bcf6848820469d9adfcdc3d52d354de1fad1b46824603512cbc⟩
private def vexSCkpt6 : ExtPoint :=
  ⟨0x3a220a957b9ffc55d225345a252dfeff210da5afac7751558eed95a7b5f2cbd0,
   0x50b71cc5509d36cda8a74c63ebd88f21dd7f7dd11748b1971a011398249ec8df,
   0x62826beb3c172e52686d2095cc8851cafc229ce4cf34b64eb06ba6e2528e3e02,
   0x25c982b973863def0dce9f208a62c63ee559f99ffee81619a53af0e850356e9e⟩
private def vexSCkpt7 : ExtPoint :=
  ⟨0x619a44d08a641a148a6aafe956075be25ea737d9be723ccf01fe5cfa3dfa13fd,
   0x66c4e169f0372fe63b88d1cece77571047b595bd284ab049bc20cc395b6c08c2,
   0x4652b69b5ba744175202540263975c3b8fe2f7d9b6f87dbfe9c4a6e0a67d2a37,
   0x6bca4404d4d955de50902e2dd4193ac5dffc2e15e6b72c1661a5f4bdf3f3aa0a⟩
private def vexSCkpt8 : ExtPoint :=
  ⟨0x54079bc18e210f520e7c4e84e2f749750a179863995f5e3241fcbf30d5210646,
   0x40e075a3ec92d8013c62816fc6ef483ade2f0625e59621f9f6ba7797afe1765d,
   0x500b874d26b34f2aeb7a9df8bd33787bfbee9c5e4b971326d6192514ae0547c9,
   0x6533aed7e0dfd862cc7bf2f33af62561abae2069ff151fe0ad3f306027a99e35⟩
private def vexHCkpt1 : ExtPoint :=
  ⟨0x6e7e7485d25191a08e7dc1214472ee733125efb2529fe6ef34314a257b80b90f,
   0x5c73d2e20745efebc6d783dc8bafbfaf15a21a79b2f3a9e3f6babbf8863ebe25,
   0x1d1e294b5d77a70e79f020c6caf6d6c663d0ab1bf8755abf875d8a8a3cffa1e0,
   0x0395302f870739b776a9bedaea020cca75822864805186316216c05d5c258bcf⟩
private def vexHCkpt2 : ExtPoint :=
  ⟨0x6751f851e5902f3ef14a25d9cc705e03b200e8257c4cce3df497d0a0a4ed0c5e,
   0x0b608e2110e92642dfe04745f4742a6dcfcca88a03dfc9a8dacef32ade746b7b,
   0x3010f1ecd5e6bf4ee41eb35924f2e6dbe0766d5cb8372c495118fb53373afbf7,
   0x6b54b7fe8f3be7be3a68e45ff89ccd97a854293e8231dddc04513ecbb65ae89f⟩
private def vexHCkpt3 : ExtPoint :=
  ⟨0x52e2bba4710bf3cfbd82bde68bb725117ab19a232a1b85f8019d4c23ae53568c,
   0x28f3cf6e5283021eb2395dc8355666d8818df19c1d0486ca3f96e01b65c85a05,
   0x3b1b88aac43d6a43b2ab9f3382bdb08f363263e26e58a1f7d6452b0c2a667e8e,
   0x3226eb87e95aff46ec61330430aa4e50520ec6177f3abbedf873896f9306e746⟩
private def vexHCkpt4 : ExtPoint :=
  ⟨0x222f83ad74a93db7f25c91bd81ec059e82c677822c6bcbf38933883f5be563c8,
   0x0533713796bb9a72a3506466b37414479b2acf579ddc8a1b3619e4287f445e81,
   0x606ce3f436dd04de7228d1aa181cc15844ea217451c55ad57a1fe73266d6e8d1,
   0x12703d42a8c10d142c18241d024ebbeee1f628ec6e8da605ddb304ed9ba668f1⟩
private def vexHCkpt5 : ExtPoint :=
  ⟨0x7fa5a79dcf22824c973db92cd5049e297f72fa2874603326498ea83556542409,
   0x068b85fb496e780649b3241399c3685b8cd905e0b7bdd66c9300a3ec5340be13,
   0x6ade391b209af61243108e530b45db2fdd65441b5bc13d5498529dc7bb90d7d8,
   0x244f9efa8ea86ab15067b0d31a02d4648d6c495fcd8e579297e0ebcfaefbeb4b⟩
private def vexHCkpt6 : ExtPoint :=
  ⟨0x62ad5c8d9c07670f084e4ff352ff8394641d6974ae95273ac7769b97c84ad7b0,
   0x43f053a819c4c06ed7ae74fd3b6ba159becf3ca3b846eb3a463740a064e209f1,
   0x12dcc5afb2b51207896a41c4b9da887875e6f9e585fea0a4af96e1ccf32c3a01,
   0x33905cb4367645a34415976bb76b2bac98f89d71b052d948dcd8def489b404bb⟩
private def vexHCkpt7 : ExtPoint :=
  ⟨0x3c74b16794dafc74731a58fa355e9300c7f8b4354881dcf48ccfde9cbe88273d,
   0x792927308522874015d50326e0779e0f6a4f4eded8e3ebdf0b57b1fe1221f593,
   0x78b15b9079866aaf768c9f3cf79f2cf295561eb4c584fc9a8e7ba65f2d9150c4,
   0x4d597f2113f107f31794e79a46a28900ee66fef13fd3763ea8e650b4d5b02fa5⟩
private def vexHCkpt8 : ExtPoint :=
  ⟨0x34313765f967f730a4045c6fa094501c6a5393f30d9453acfb4fcf24195db310,
   0x2b07873cfda1206548ce109df6ae899bf48a19d791bd6d63e396c3160b762344,
   0x03c9e7327770bedc20e2088e938ba26c45b721e35059848ad77f6f8886ef5810,
   0x7883dcffb213f6b9ea76294b07f42fec5885d2fb27a174416ed1891c02334a72⟩

/-! ## 4. Kernel-Checked SHA-512, Point-Decode, Scalar-Mult & RFC 8032 Validity Proofs -/

private theorem vexPayBlk_lo :
    Block512.ofBytesBE (sha512Pad vexStage1SignedPayloadBytes) 0 = vexPayBlk0 ∧
    Block512.ofBytesBE (sha512Pad vexStage1SignedPayloadBytes) 128 = vexPayBlk1 ∧
    Block512.ofBytesBE (sha512Pad vexStage1SignedPayloadBytes) 256 = vexPayBlk2 ∧
    Block512.ofBytesBE (sha512Pad vexStage1SignedPayloadBytes) 384 = vexPayBlk3 :=
  ⟨block512EqB_eq (by decide +kernel), block512EqB_eq (by decide +kernel),
   block512EqB_eq (by decide +kernel), block512EqB_eq (by decide +kernel)⟩

private theorem vexPayBlk4_eq :
    Block512.ofBytesBE (sha512Pad vexStage1SignedPayloadBytes) 512 = vexPayBlk4 :=
  block512EqB_eq (by decide +kernel)

private theorem vexPayBlk5_eq :
    Block512.ofBytesBE (sha512Pad vexStage1SignedPayloadBytes) 640 = vexPayBlk5 :=
  block512EqB_eq (by decide +kernel)

private theorem vexPayBlk6_eq :
    Block512.ofBytesBE (sha512Pad vexStage1SignedPayloadBytes) 768 = vexPayBlk6 :=
  block512EqB_eq (by decide +kernel)

private theorem vexPayBlk7_eq :
    Block512.ofBytesBE (sha512Pad vexStage1SignedPayloadBytes) 896 = vexPayBlk7 :=
  block512EqB_eq (by decide +kernel)

public theorem vexStage1_sha512_payload :
    sha512 vexStage1SignedPayloadBytes = vexStage1PhDigest := by
  have hPadLen : (sha512Pad vexStage1SignedPayloadBytes).length = 1024 := by
    unfold sha512Pad sha512ZeroPadCount
    simp only [List.length_append, vexStage1SignedPayloadBytes_length, List.length_cons,
      List.length_nil, List.length_replicate]
    decide
  have hDiv : (sha512Pad vexStage1SignedPayloadBytes).length / 128 = 8 := by rw [hPadLen]
  have ⟨hB0, hB1, hB2, hB3⟩ := vexPayBlk_lo
  have hB4 := vexPayBlk4_eq; have hB5 := vexPayBlk5_eq
  have hB6 := vexPayBlk6_eq; have hB7 := vexPayBlk7_eq
  have hS1 : sha512Compress initState512 vexPayBlk0 = vexPaySt1 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  have hS2 : sha512Compress vexPaySt1 vexPayBlk1 = vexPaySt2 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  have hS3 : sha512Compress vexPaySt2 vexPayBlk2 = vexPaySt3 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  have hS4 : sha512Compress vexPaySt3 vexPayBlk3 = vexPaySt4 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  have hS5 : sha512Compress vexPaySt4 vexPayBlk4 = vexPaySt5 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  have hS6 : sha512Compress vexPaySt5 vexPayBlk5 = vexPaySt6 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  have hS7 : sha512Compress vexPaySt6 vexPayBlk6 = vexPaySt7 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  have hS8 : sha512Compress vexPaySt7 vexPayBlk7 = vexPaySt8 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  unfold sha512; dsimp only; rw [hDiv]
  dsimp only [sha512CompressBlocks]
  rw [hB0, hS1, hB1, hS2, hB2, hS3, hB3, hS4, hB4, hS5, hB5, hS6, hB6, hS7, hB7, hS8]
  exact beq_iff_eq.mp (by decide +kernel)

private theorem vexStage1_sig_take32 :
    (bv512ToLEBytes vexStage1SigHeader.signature).take 32 = bv256ToLEBytes vexStage1SigLo256 := by
  unfold bv512ToLEBytes bv256ToLEBytes vexStage1SigHeader
  apply List.ext_getElem (by simp [natToLEBytes_length])
  intro i hi _
  have h32 : i < 32 := by simp [natToLEBytes_length] at hi; exact hi
  revert i h32; decide +kernel

private theorem vexStage1_sig_drop32 :
    (bv512ToLEBytes vexStage1SigHeader.signature).drop 32 = bv256ToLEBytes vexStage1SigHi256 := by
  unfold bv512ToLEBytes bv256ToLEBytes vexStage1SigHeader
  apply List.ext_getElem (by simp [natToLEBytes_length])
  intro i hi _
  have h32 : i < 32 := by simp [natToLEBytes_length] at hi; exact hi
  revert i h32; decide +kernel

private theorem vexStage1_sha512_chal :
    sha512 (ed25519phDom2 1 [] ++ (bv512ToLEBytes vexStage1SigHeader.signature).take 32 ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk ++ vexStage1PhDigest) =
      vexStage1HDigest := by
  rw [vexStage1_sig_take32]
  let msg := ed25519phDom2 1 [] ++ bv256ToLEBytes vexStage1SigLo256 ++
    bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk ++ vexStage1PhDigest
  change sha512 msg = vexStage1HDigest
  have hPadLen : (sha512Pad msg).length = 256 := by decide +kernel
  have hDiv : (sha512Pad msg).length / 128 = 2 := by rw [hPadLen]
  have hB0 : Block512.ofBytesBE (sha512Pad msg) 0 = vexChalBlk0 :=
    block512EqB_eq (by decide +kernel)
  have hB1 : Block512.ofBytesBE (sha512Pad msg) 128 = vexChalBlk1 :=
    block512EqB_eq (by decide +kernel)
  have hS1 : sha512Compress initState512 vexChalBlk0 = vexChalSt1 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  have hS2 : sha512Compress vexChalSt1 vexChalBlk1 = vexChalSt2 := by
    rw [← sha512Compress_unrolled_eq]; exact state512EqB_eq (by decide +kernel)
  unfold sha512; dsimp only; rw [hDiv]
  dsimp only [sha512CompressBlocks]; rw [hB0, hS1, hB1, hS2]
  exact beq_iff_eq.mp (by decide +kernel)

private theorem vexStage1_smul_S : edScalarmult vexS_nat edPointBase = vexSCkpt8 := by
  have c1 : edSmulChunk 32 224 vexS_nat edPointBase edPointNeutral = vexSCkpt1 :=
    edPointEqB_eq (by decide +kernel)
  have c2 : edSmulChunk 32 192 vexS_nat edPointBase vexSCkpt1 = vexSCkpt2 :=
    edPointEqB_eq (by decide +kernel)
  have c3 : edSmulChunk 32 160 vexS_nat edPointBase vexSCkpt2 = vexSCkpt3 :=
    edPointEqB_eq (by decide +kernel)
  have c4 : edSmulChunk 32 128 vexS_nat edPointBase vexSCkpt3 = vexSCkpt4 :=
    edPointEqB_eq (by decide +kernel)
  have c5 : edSmulChunk 32 96 vexS_nat edPointBase vexSCkpt4 = vexSCkpt5 :=
    edPointEqB_eq (by decide +kernel)
  have c6 : edSmulChunk 32 64 vexS_nat edPointBase vexSCkpt5 = vexSCkpt6 :=
    edPointEqB_eq (by decide +kernel)
  have c7 : edSmulChunk 32 32 vexS_nat edPointBase vexSCkpt6 = vexSCkpt7 :=
    edPointEqB_eq (by decide +kernel)
  have c8 : edSmulChunk 32 0 vexS_nat edPointBase vexSCkpt7 = vexSCkpt8 :=
    edPointEqB_eq (by decide +kernel)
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

private theorem vexStage1_smul_h : edScalarmult vexH_nat vexDevA_pt = vexHCkpt8 := by
  have c1 : edSmulChunk 32 224 vexH_nat vexDevA_pt edPointNeutral = vexHCkpt1 :=
    edPointEqB_eq (by decide +kernel)
  have c2 : edSmulChunk 32 192 vexH_nat vexDevA_pt vexHCkpt1 = vexHCkpt2 :=
    edPointEqB_eq (by decide +kernel)
  have c3 : edSmulChunk 32 160 vexH_nat vexDevA_pt vexHCkpt2 = vexHCkpt3 :=
    edPointEqB_eq (by decide +kernel)
  have c4 : edSmulChunk 32 128 vexH_nat vexDevA_pt vexHCkpt3 = vexHCkpt4 :=
    edPointEqB_eq (by decide +kernel)
  have c5 : edSmulChunk 32 96 vexH_nat vexDevA_pt vexHCkpt4 = vexHCkpt5 :=
    edPointEqB_eq (by decide +kernel)
  have c6 : edSmulChunk 32 64 vexH_nat vexDevA_pt vexHCkpt5 = vexHCkpt6 :=
    edPointEqB_eq (by decide +kernel)
  have c7 : edSmulChunk 32 32 vexH_nat vexDevA_pt vexHCkpt6 = vexHCkpt7 :=
    edPointEqB_eq (by decide +kernel)
  have c8 : edSmulChunk 32 0 vexH_nat vexDevA_pt vexHCkpt7 = vexHCkpt8 :=
    edPointEqB_eq (by decide +kernel)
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

private theorem vexDevA_decode :
    edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk) = some vexDevA_pt ∧
    ¬ edIsSmallOrder vexDevA_pt := by
  obtain ⟨A, hDec, _, _, _, hNS, _⟩ := bao1xBoot0_pubkeys_valid_ed25519 ⟨3, by decide⟩
  have hEq : A = vexDevA_pt := by
    have hV : edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk) =
        some vexDevA_pt := by
      have hB : checkDecodeNatNonSmallOrder (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk.toNat
          0x4d9df3cfb0084da2528cfedfc13c27b1c0205650e8414db90b3b68367a9416ec
          [0x33b48d3623ca94e49ad87c76bf000373d0ccfac954c2967b0580f35b245de28e,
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
          0x41157bcc49cfacd3ae1252da1e7902861858f0d2d315602d64bfcf34e947c76b
          vexDevA_pt = true := by decide
      exact (checkDecodeNatNonSmallOrder_sound
        (bv256ToLEBytes_length _) (leBytesToNat_bv256ToLEBytes _) hB).1
    rw [hDec] at hV; exact Option.some.inj hV
  subst hEq; exact ⟨hDec, hNS⟩

private theorem vexR_decode :
    edPointDecode ((bv512ToLEBytes vexStage1SigHeader.signature).take 32) = some vexR_pt ∧
    ¬ edIsSmallOrder vexR_pt := by
  rw [vexStage1_sig_take32]
  have hB : checkDecodeNatNonSmallOrder vexStage1SigLo256.toNat
      vexR_uv7 vexR_ws vexR_p252 vexR_pt = true := by decide
  exact checkDecodeNatNonSmallOrder_sound
    (bv256ToLEBytes_length _) (leBytesToNat_bv256ToLEBytes _) hB

public section

/-- **HEADLINE REAL RFC 8032 Ed25519ph SIGNATURE CERTIFICATE FOR `vexStage1Bytes`
(`vexStage1_rfc8032_ed25519ph_valid`, `<= std3`):**
For EVERY memory `dmem` satisfying `FiveCoreMemLayout dmem x`, proves directly in Lean's kernel
with **zero permissive signature oracle** that the real 64-byte `dev.key` Ed25519ph signature
embedded in `vexStage1Bytes[0x04..0x43]` (`vexStage1SigHeader`) satisfies BOTH:
1. `rfc8032Ed25519phStrictOracle.validPubkey` AND `rfc8032Ed25519phStrictOracle.sigAccepted`
   under burned-in slot `3` (`TAG_DEV = "dev "`),
2. `rfc8032Ed25519phOracle.validPubkey` AND `rfc8032Ed25519phOracle.sigAccepted`, AND
3. Whenever slot `3` is unrevoked (`KeyNotRevoked dmem ⟨3, by decide⟩`), BOTH
   `ImageAcceptedUnderKey rfc8032Ed25519phStrictOracle` and
   `ImageAcceptedUnderKey rfc8032Ed25519phOracle` hold for `BOOT1_START` and `vexStage1SigHeader`!
-/
theorem vexStage1_rfc8032_ed25519ph_valid {dmem : Mem 32} {x : BitVec 32}
    (hL : FiveCoreMemLayout dmem x) :
    let pk3 := (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk
    rfc8032Ed25519phStrictOracle.validPubkey pk3 ∧
    rfc8032Ed25519phStrictOracle.sigAccepted pk3 vexStage1SigHeader.signature
      BOOT1_START vexStage1SigHeader.signedLen vexStage1SigHeader.aadLen dmem ∧
    rfc8032Ed25519phOracle.validPubkey pk3 ∧
    rfc8032Ed25519phOracle.sigAccepted pk3 vexStage1SigHeader.signature
      BOOT1_START vexStage1SigHeader.signedLen vexStage1SigHeader.aadLen dmem ∧
    (KeyNotRevoked dmem ⟨3, by decide⟩ →
      ImageAcceptedUnderKey rfc8032Ed25519phStrictOracle dmem BOOT1_START
        vexStage1SigHeader ⟨3, by decide⟩ ∧
      ImageAcceptedUnderKey rfc8032Ed25519phOracle dmem BOOT1_START
        vexStage1SigHeader ⟨3, by decide⟩) := by
  intro pk3
  have ⟨hDecA, hNSA⟩ := vexDevA_decode
  have ⟨hDecR, hNSR⟩ := vexR_decode
  have hSEq : leBytesToNat ((bv512ToLEBytes vexStage1SigHeader.signature).drop 32) = vexS_nat := by
    rw [vexStage1_sig_drop32, leBytesToNat_bv256ToLEBytes]; rfl
  have hSLt : vexS_nat < edL := Nat.blt_eq.mp (by decide)
  have hHEq : leBytesToNat vexStage1HDigest % edL = vexH_nat := beq_iff_eq.mp (by decide)
  have hGroup :
      (edPointMul8 (edScalarmult vexS_nat edPointBase)).Equiv
        (edPointAdd (edPointMul8 vexR_pt) (edPointMul8 (edScalarmult vexH_nat vexDevA_pt))) := by
    rw [vexStage1_smul_S, vexStage1_smul_h]
    exact (edPointEquivB_iff _ _).mp (by decide)
  have hStrictPk : rfc8032Ed25519phStrictOracle.validPubkey pk3 := ⟨vexDevA_pt, hDecA, hNSA⟩
  have hStrictSig : rfc8032Ed25519phStrictOracle.sigAccepted pk3 vexStage1SigHeader.signature
      BOOT1_START vexStage1SigHeader.signedLen vexStage1SigHeader.aadLen dmem := by
    refine ⟨vexStage1SignedPayloadBytes,
      vexStage1SignedPayloadBytes_length, vexStage1_signedPayload_memReadsBytes hL, ?_⟩
    have hAad0 : vexStage1SigHeader.aadLen = 0#32 := rfl
    simp only [hAad0, ↓reduceIte]
    refine ⟨by decide, bv256ToLEBytes_length pk3, natToLEBytes_length 64 _,
      vexDevA_pt, vexR_pt, hDecA, hDecR, fun _ => ⟨hNSA, hNSR⟩, ?_, ?_⟩
    · rw [hSEq]; exact hSLt
    · dsimp only
      rw [hSEq, vexStage1_sha512_payload, vexStage1_sha512_chal, hHEq]
      exact hGroup
  have hOraclePk := rfc8032Ed25519phStrictOracle_refines_validPubkey pk3 hStrictPk
  have hOracleSig := rfc8032StrictOracle_refines_sig _ _ _ _ _ _ hStrictSig
  refine ⟨hStrictPk, hStrictSig, hOraclePk, hOracleSig, fun hNoRev => ?_⟩
  have hV := vexStage1_sigHeader_valid
  have hTagNz := bao1xBoot0_header_and_pubkeys_exact.2.2.2.2.2.2.2.2.2.1 ⟨3, by decide⟩
  exact ⟨⟨hV.2.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.1,
          hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTagNz, hNoRev, hStrictPk, hStrictSig⟩,
         ⟨hV.2.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.1,
          hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTagNz, hNoRev, hOraclePk, hOracleSig⟩⟩

end -- public section

/-! ## 5. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_signedPayload_memReadsBytes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vexStage1_signedPayload_memReadsBytes

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_rfc8032_ed25519ph_valid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vexStage1_rfc8032_ed25519ph_valid

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
