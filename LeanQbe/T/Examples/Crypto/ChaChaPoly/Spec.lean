/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# RFC 8439 Pure Mathematical Specification (`LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec`)

Pure, architecture-free, IR-free (`0` compiler/ISA imports, `<= std3`) RFC 8439 reference model:
1. **RFC 8439 §2.5 Poly1305 MAC (`poly1305_mac`)** over $\mathbb{Z}/(2^{130}-5)\mathbb{Z}$:
   128-bit key clamping, variable-tail `2^(8 * blk.length)` sentinel padding, modular polynomial
   evaluation modulo $p_{1305} = 2^{130} - 5$, and mod-$2^{128}$ final tag serialization.
2. **RFC 8439 §2.1–2.4 ChaCha20 Block & Stream Cipher (`chacha20BlockBytes`, `chacha20_xor`)**:
   quarter round, 10 double rounds (`20` rounds), feedforward addition, and arbitrary-length
   little-endian keystream XOR with proved involutivity (`chacha20_xor_involutive`).
3. **RFC 8439 §2.8 ChaCha20-Poly1305 AEAD (`aead_chacha20_poly1305_seal` / `open`)**:
   one-time Poly1305 key generation at `counter = 0`, payload encryption at `counter = 1`,
   16-byte-padded `AAD || pad16(AAD) || CT || pad16(CT) || le64(|AAD|) || le64(|CT|)` MAC input,
   branch-free constant-time 16-byte tag verification (`ctEq16`), round-trip decryption theorem
   (`aead_open_seal_roundtrip`), tamper-rejection theorem (`aead_open_tamper_reject`), and
   `decide`-verified official RFC 8439 §2.5.2 and §2.8.2 test vectors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

/-! ## 1. Little-Endian Byte & Word Serialization -/

/-- Pure kernel-reducible ASCII string-to-bytes conversion (avoids `@[extern]` `String.toUTF8`). -/
@[expose] public def asciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- Little-endian natural number value of a byte list (`b₀ + 256 * b₁ + ...`). -/
@[expose] public def leBytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesToNat bs

/-- Encode `n` as `len` little-endian bytes (`n mod 2^(8 * len)`). -/
@[expose] public def natToLEBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | len + 1, n => UInt8.ofNat (n % 256) :: natToLEBytes len (n / 256)

/-- Serialize a 32-bit word into 4 little-endian bytes. -/
@[expose] public def u32ToLE (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256)
  , UInt8.ofNat ((w.toNat >>> 8) % 256)
  , UInt8.ofNat ((w.toNat >>> 16) % 256)
  , UInt8.ofNat ((w.toNat >>> 24) % 256) ]

public theorem u32ToLE_eq_natToLEBytes (w : BitVec 32) :
    u32ToLE w = natToLEBytes 4 w.toNat := by
  simp only [u32ToLE, natToLEBytes, Nat.shiftRight_eq_div_pow]
  have d1 : w.toNat / 2 ^ 8 = w.toNat / 256 := rfl
  have d2 : w.toNat / 2 ^ 16 = w.toNat / 256 / 256 := by rw [Nat.div_div_eq_div_mul]
  have d3 : w.toNat / 2 ^ 24 = w.toNat / 256 / 256 / 256 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [d1, d2, d3]

/-- Deserialize up to 4 little-endian bytes into a 32-bit word. -/
@[expose] public def u32FromLE (bs : List UInt8) : BitVec 32 :=
  BitVec.ofNat 32 (leBytesToNat (bs.take 4))

/-- Serialize a 64-bit word into 8 little-endian bytes. -/
@[expose] public def u64ToLE (w : BitVec 64) : List UInt8 :=
  natToLEBytes 8 w.toNat

/-- Deserialize up to 8 little-endian bytes into a 64-bit word. -/
@[expose] public def u64FromLE (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (leBytesToNat (bs.take 8))

/-- Byte-wise XOR truncated to the shorter list (used with `ks.length = 64 ≥ chunk.length`). -/
@[expose] public def xorBytes : List UInt8 → List UInt8 → List UInt8
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x ^^^ y) :: xorBytes xs ys

public theorem natToLEBytes_length (len n : Nat) : (natToLEBytes len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ k ih => simp [natToLEBytes, ih]

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Nat) (· * ·) := ⟨Nat.mul_assoc⟩
private local instance : Std.Commutative (α := Nat) (· * ·) := ⟨Nat.mul_comm⟩

public theorem leBytesToNat_lt (bs : List UInt8) : leBytesToNat bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [leBytesToNat]
  | cons b rest ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    simp only [leBytesToNat, List.length_cons, hpow]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hb _)
      (by rw [Nat.add_comm 256, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 ih)

public theorem leBytesToNat_append (xs ys : List UInt8) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + 2 ^ (8 * xs.length) * leBytesToNat ys := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons b rest ih =>
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    simp only [List.cons_append, leBytesToNat, List.length_cons, hpow, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

public theorem leBytesToNat_replicate_zero (k : Nat) :
    leBytesToNat (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change (0 : UInt8).toNat + 256 * leBytesToNat (List.replicate n 0) = 0
    rw [ih]
    rfl

public theorem leBytesToNat_natToLEBytes (len n : Nat) :
    leBytesToNat (natToLEBytes len n) = n % 2 ^ (8 * len) := by
  induction len generalizing n with
  | zero => simp [natToLEBytes, leBytesToNat, Nat.mod_one]
  | succ k ih =>
    let M := 2 ^ (8 * k)
    have hMpos : 0 < M := Nat.two_pow_pos _
    have hpow : 2 ^ (8 * (k + 1)) = 256 * M := by
      dsimp only [M]; rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    simp only [natToLEBytes, leBytesToNat, UInt8.toNat_ofNat', ih, hpow]
    have hlt1 : n % 256 < 256 := Nat.mod_lt _ (by decide)
    have h256 : n % 256 % 2 ^ 8 = n % 256 := Nat.mod_eq_of_lt hlt1
    rw [h256]
    change n % 256 + 256 * ((n / 256) % M) = n % (256 * M)
    have hlt2 : (n / 256) % M < M := Nat.mod_lt _ hMpos
    have hbound : n % 256 + 256 * ((n / 256) % M) < 256 * M := by
      have hm : 256 * ((n / 256) % M + 1) ≤ 256 * M := Nat.mul_le_mul_left 256 hlt2
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt1 _)
        (by rw [Nat.add_comm 256, ← Nat.mul_succ]; exact hm)
    have hsplit : n = (n % 256 + 256 * ((n / 256) % M)) + (256 * M) * ((n / 256) / M) := by
      have hd1 := (Nat.mod_add_div n 256).symm
      have hd2 := (Nat.mod_add_div (n / 256) M).symm
      calc n = n % 256 + 256 * (n / 256) := hd1
        _ = n % 256 + 256 * ((n / 256) % M + M * ((n / 256) / M)) := by rw [← hd2]
        _ = (n % 256 + 256 * ((n / 256) % M)) + (256 * M) * ((n / 256) / M) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
    conv => rhs; rw [hsplit]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

public theorem natToLEBytes_leBytesToNat (bs : List UInt8) :
    natToLEBytes bs.length (leBytesToNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, natToLEBytes, leBytesToNat]
    have hmod : (b.toNat + 256 * leBytesToNat rest) % 256 = b.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b.toNat + 256 * leBytesToNat rest) / 256 = leBytesToNat rest := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hmod, hdiv, UInt8.ofNat_toNat, ih]

public theorem xorBytes_length_left :
    ∀ (xs ys : List UInt8), xs.length ≤ ys.length → (xorBytes xs ys).length = xs.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | _ :: xs, _ :: ys, h => by
    simp only [xorBytes, List.length_cons] at h ⊢
    rw [xorBytes_length_left xs ys (Nat.le_of_succ_le_succ h)]

public theorem xorBytes_cancel_right :
    ∀ (xs ks : List UInt8), xs.length ≤ ks.length → xorBytes (xorBytes xs ks) ks = xs
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, k :: ks, h => by
    simp only [List.length_cons] at h
    simp only [xorBytes, xorBytes_cancel_right xs ks (Nat.le_of_succ_le_succ h), List.cons.injEq,
      and_true]
    apply UInt8.eq_of_toBitVec_eq
    change (x.toBitVec ^^^ k.toBitVec) ^^^ k.toBitVec = x.toBitVec
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ## 2. RFC 8439 §2.5 Poly1305 MAC over $\mathbb{Z}/(2^{130}-5)\mathbb{Z}$ -/

/-- The Poly1305 prime $p_{1305} = 2^{130} - 5$. -/
@[expose] public def p1305 : Nat := 2 ^ 130 - 5

/-- RFC 8439 §2.5 128-bit `r`-clamp mask (`0x0ffffffc0ffffffc0ffffffc0fffffff`). -/
@[expose] public def poly1305ClampMask : Nat := 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- Low 64-bit limb of `poly1305ClampMask`. -/
@[expose] public def poly1305ClampMask0 : BitVec 64 := 0x0ffffffc0fffffff#64

/-- High 64-bit limb of `poly1305ClampMask`. -/
@[expose] public def poly1305ClampMask1 : BitVec 64 := 0x0ffffffc0ffffffc#64

/-- Clamp a 128-bit raw `r` integer per RFC 8439 §2.5. -/
@[expose] public def poly1305Clamp (rRaw : Nat) : Nat :=
  rRaw &&& poly1305ClampMask

/-- RFC 8439 §2.5.1 padded block integer value: little-endian value plus `2^(8 * blk.length)`. -/
@[expose] public def poly1305BlockVal (blk : List UInt8) : Nat :=
  leBytesToNat blk + 2 ^ (8 * blk.length)

/-- Structural fuel helper for `poly1305Blocks` (`0` `WellFounded.fix` for fast kernel `decide`). -/
@[expose] public def poly1305BlocksAux : Nat → Nat → Nat → List UInt8 → Nat
  | 0, _, acc, _ => acc
  | _ + 1, _, acc, [] => acc
  | fuel + 1, r, acc, b :: rest =>
    let msg := b :: rest
    poly1305BlocksAux fuel r (((acc + poly1305BlockVal (msg.take 16)) * r) % p1305) (msg.drop 16)

/-- Evaluate the Poly1305 polynomial across 16-byte chunks of `msg` from accumulator `acc`. -/
@[expose] public def poly1305Blocks (r acc : Nat) (msg : List UInt8) : Nat :=
  poly1305BlocksAux msg.length r acc msg

/-- **RFC 8439 §2.5 `poly1305_mac(key32, msg)`**: returns the 16-byte authentication tag. -/
@[expose] public def poly1305_mac (key32 msg : List UInt8) : List UInt8 :=
  let r := poly1305Clamp (leBytesToNat (key32.take 16))
  let s := leBytesToNat ((key32.drop 16).take 16)
  let a := poly1305Blocks r 0 msg
  natToLEBytes 16 ((a + s) % 2 ^ 128)

public theorem poly1305_mac_length (key32 msg : List UInt8) :
    (poly1305_mac key32 msg).length = 16 :=
  natToLEBytes_length 16 _

private theorem poly1305BlocksAux_stable (r : Nat) :
    ∀ (f₁ f₂ : Nat) (msg : List UInt8) (acc : Nat),
      msg.length ≤ f₁ → msg.length ≤ f₂ →
      poly1305BlocksAux f₁ r acc msg = poly1305BlocksAux f₂ r acc msg
  | 0, 0, _, acc, _, _ => rfl
  | 0, _ + 1, msg, _, h1, _ => by
    cases msg with
    | nil => rfl
    | cons _ _ => simp at h1
  | _ + 1, 0, msg, _, _, h2 => by
    cases msg with
    | nil => rfl
    | cons _ _ => simp at h2
  | f₁ + 1, f₂ + 1, [], _, _, _ => rfl
  | f₁ + 1, f₂ + 1, b :: rest, acc, h1, h2 => by
    simp only [poly1305BlocksAux]
    apply poly1305BlocksAux_stable
    · simp only [List.length_drop, List.length_cons] at h1 ⊢
      exact Nat.le_trans (Nat.sub_le_sub_left (by decide : 1 ≤ 16) _) (Nat.le_of_succ_le_succ h1)
    · simp only [List.length_drop, List.length_cons] at h2 ⊢
      exact Nat.le_trans (Nat.sub_le_sub_left (by decide : 1 ≤ 16) _) (Nat.le_of_succ_le_succ h2)

public theorem poly1305Blocks_nil (r acc : Nat) :
    poly1305Blocks r acc [] = acc := rfl

public theorem poly1305Blocks_chunk (r acc : Nat) (msg : List UInt8) (hne : msg ≠ []) :
    poly1305Blocks r acc msg =
      poly1305Blocks r (((acc + poly1305BlockVal (msg.take 16)) * r) % p1305) (msg.drop 16) := by
  cases msg with
  | nil => exact absurd rfl hne
  | cons b rest =>
    simp only [poly1305Blocks, List.length_cons, poly1305BlocksAux]
    apply poly1305BlocksAux_stable
    · simp only [List.length_drop, List.length_cons]
      exact Nat.sub_le_sub_left (by decide : 1 ≤ 16) _
    · exact Nat.le_refl _

public theorem poly1305Blocks_append (r : Nat) :
    ∀ (xs ys : List UInt8) (acc : Nat),
      xs.length % 16 = 0 →
      poly1305Blocks r acc (xs ++ ys) = poly1305Blocks r (poly1305Blocks r acc xs) ys
  | [], _, _, _ => rfl
  | b :: rest, ys, acc, hmod => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hneApp : (b :: rest) ++ ys ≠ [] := by simp
    have h16 : 16 ≤ (b :: rest).length := by
      have hpos : 0 < (b :: rest).length := Nat.succ_pos _
      by_cases hlt : (b :: rest).length < 16
      · rw [Nat.mod_eq_of_lt hlt] at hmod; exact absurd hmod (Nat.ne_of_gt hpos)
      · exact Nat.le_of_not_lt hlt
    have htake : ((b :: rest) ++ ys).take 16 = (b :: rest).take 16 :=
      List.take_append_of_le_length h16
    have hdrop : ((b :: rest) ++ ys).drop 16 = (b :: rest).drop 16 ++ ys :=
      List.drop_append_of_le_length h16
    have hmod' : ((b :: rest).drop 16).length % 16 = 0 := by
      rw [List.length_drop, ← Nat.mod_eq_sub_mod h16, hmod]
    have hlt : ((b :: rest).drop 16).length < (b :: rest).length := by
      simp only [List.length_drop, List.length_cons]
      exact Nat.sub_lt (Nat.succ_pos _) (by decide)
    rw [poly1305Blocks_chunk r acc ((b :: rest) ++ ys) hneApp,
      poly1305Blocks_chunk r acc (b :: rest) hne, htake, hdrop]
    exact poly1305Blocks_append r ((b :: rest).drop 16) ys _ hmod'
termination_by xs => xs.length

/-! ## 3. RFC 8439 §2.1–2.4 ChaCha20 Block & Stream XOR -/

/-- 16-word (512-bit) ChaCha20 state matrix in row-major order `s0..s15`. -/
public structure ChaChaWords where
  s0  : BitVec 32
  s1  : BitVec 32
  s2  : BitVec 32
  s3  : BitVec 32
  s4  : BitVec 32
  s5  : BitVec 32
  s6  : BitVec 32
  s7  : BitVec 32
  s8  : BitVec 32
  s9  : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32
  s12 : BitVec 32
  s13 : BitVec 32
  s14 : BitVec 32
  s15 : BitVec 32
  deriving DecidableEq, Repr

/-- RFC 8439 §2.1 ChaCha20 quarter round on four 32-bit words. -/
@[expose] public def chachaQuarterRound (a b c d : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b; let d := (d ^^^ a).rotateLeft 16
  let c := c + d; let b := (b ^^^ c).rotateLeft 12
  let a := a + b; let d := (d ^^^ a).rotateLeft 8
  let c := c + d; let b := (b ^^^ c).rotateLeft 7
  (a, b, c, d)

/-- RFC 8439 §2.3 ChaCha20 column round on `(0,4,8,12)..(3,7,11,15)`. -/
@[expose] public def chachaColumnRound (st : ChaChaWords) : ChaChaWords :=
  let (s0, s4, s8,  s12) := chachaQuarterRound st.s0 st.s4 st.s8  st.s12
  let (s1, s5, s9,  s13) := chachaQuarterRound st.s1 st.s5 st.s9  st.s13
  let (s2, s6, s10, s14) := chachaQuarterRound st.s2 st.s6 st.s10 st.s14
  let (s3, s7, s11, s15) := chachaQuarterRound st.s3 st.s7 st.s11 st.s15
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩

/-- RFC 8439 §2.3 ChaCha20 diagonal round on `(0,5,10,15)..(3,4,9,14)`. -/
@[expose] public def chachaDiagonalRound (st : ChaChaWords) : ChaChaWords :=
  let (s0, s5, s10, s15) := chachaQuarterRound st.s0 st.s5 st.s10 st.s15
  let (s1, s6, s11, s12) := chachaQuarterRound st.s1 st.s6 st.s11 st.s12
  let (s2, s7, s8,  s13) := chachaQuarterRound st.s2 st.s7 st.s8  st.s13
  let (s3, s4, s9,  s14) := chachaQuarterRound st.s3 st.s4 st.s9  st.s14
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩

/-- RFC 8439 §2.3 `inner_block` (one column round + one diagonal round). -/
@[expose] public def chachaDoubleRound (st : ChaChaWords) : ChaChaWords :=
  chachaDiagonalRound (chachaColumnRound st)

/-- Iterate `chachaDoubleRound` `n` times. -/
@[expose] public def chachaRounds : Nat → ChaChaWords → ChaChaWords
  | 0, st => st
  | n + 1, st => chachaRounds n (chachaDoubleRound st)

/-- Word-wise `BitVec 32` addition of two 16-word ChaCha20 states. -/
@[expose] public def ChaChaWords.add (a b : ChaChaWords) : ChaChaWords :=
  ⟨ a.s0 + b.s0,   a.s1 + b.s1,   a.s2 + b.s2,   a.s3 + b.s3
  , a.s4 + b.s4,   a.s5 + b.s5,   a.s6 + b.s6,   a.s7 + b.s7
  , a.s8 + b.s8,   a.s9 + b.s9,   a.s10 + b.s10, a.s11 + b.s11
  , a.s12 + b.s12, a.s13 + b.s13, a.s14 + b.s14, a.s15 + b.s15 ⟩

/-- Serialize a 16-word ChaCha20 state into 64 little-endian bytes. -/
@[expose] public def ChaChaWords.toBytes (st : ChaChaWords) : List UInt8 :=
  [ st.s0, st.s1, st.s2, st.s3, st.s4, st.s5, st.s6, st.s7
  , st.s8, st.s9, st.s10, st.s11, st.s12, st.s13, st.s14, st.s15 ].flatMap u32ToLE

public theorem ChaChaWords.toBytes_length (st : ChaChaWords) : st.toBytes.length = 64 := by
  simp [ChaChaWords.toBytes, u32ToLE]

/-- RFC 8439 §2.3 ChaCha20 initial state from 32-byte key, 32-bit counter, and 12-byte nonce. -/
@[expose] public def chacha20Init (key32 : List UInt8) (counter : BitVec 32)
    (nonce12 : List UInt8) : ChaChaWords where
  s0  := 0x61707865#32
  s1  := 0x3320646e#32
  s2  := 0x79622d32#32
  s3  := 0x6b206574#32
  s4  := u32FromLE (key32.drop 0)
  s5  := u32FromLE (key32.drop 4)
  s6  := u32FromLE (key32.drop 8)
  s7  := u32FromLE (key32.drop 12)
  s8  := u32FromLE (key32.drop 16)
  s9  := u32FromLE (key32.drop 20)
  s10 := u32FromLE (key32.drop 24)
  s11 := u32FromLE (key32.drop 28)
  s12 := counter
  s13 := u32FromLE (nonce12.drop 0)
  s14 := u32FromLE (nonce12.drop 4)
  s15 := u32FromLE (nonce12.drop 8)

/-- RFC 8439 §2.3 ChaCha20 core permutation (10 double rounds + feedforward addition). -/
@[expose] public def chacha20Core (init : ChaChaWords) : ChaChaWords :=
  (chachaRounds 10 init).add init

/-- RFC 8439 §2.3 `chacha20_block(key32, counter, nonce12)` returning 64 keystream bytes. -/
@[expose] public def chacha20BlockBytes (key32 : List UInt8) (counter : BitVec 32)
    (nonce12 : List UInt8) : List UInt8 :=
  (chacha20Core (chacha20Init key32 counter nonce12)).toBytes

public theorem chacha20BlockBytes_length (key32 : List UInt8) (counter : BitVec 32)
    (nonce12 : List UInt8) : (chacha20BlockBytes key32 counter nonce12).length = 64 :=
  ChaChaWords.toBytes_length _

/-- Structural fuel helper for `chacha20_xor` (`0` `WellFounded.fix` for fast kernel `decide`). -/
@[expose] public def chacha20XorAux :
    Nat → List UInt8 → BitVec 32 → List UInt8 → List UInt8 → List UInt8
  | 0, _, _, _, _ => []
  | _ + 1, _, _, _, [] => []
  | fuel + 1, key32, counter, nonce12, b :: rest =>
    let msg := b :: rest
    xorBytes (msg.take 64) (chacha20BlockBytes key32 counter nonce12) ++
      chacha20XorAux fuel key32 (counter + 1#32) nonce12 (msg.drop 64)

/-- **RFC 8439 §2.4 `chacha20_xor(key32, counter, nonce12, msg)`**: encrypts/decrypts `msg`
by XORing 64-byte chunks against `chacha20BlockBytes` at `counter, counter + 1, ...`. -/
@[expose] public def chacha20_xor (key32 : List UInt8) (counter : BitVec 32)
    (nonce12 msg : List UInt8) : List UInt8 :=
  chacha20XorAux msg.length key32 counter nonce12 msg

private theorem chacha20XorAux_stable (key32 nonce12 : List UInt8) :
    ∀ (f₁ f₂ : Nat) (msg : List UInt8) (counter : BitVec 32),
      msg.length ≤ f₁ → msg.length ≤ f₂ →
      chacha20XorAux f₁ key32 counter nonce12 msg =
        chacha20XorAux f₂ key32 counter nonce12 msg
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, msg, _, h1, _ => by
    cases msg with
    | nil => rfl
    | cons _ _ => simp at h1
  | _ + 1, 0, msg, _, _, h2 => by
    cases msg with
    | nil => rfl
    | cons _ _ => simp at h2
  | _ + 1, _ + 1, [], _, _, _ => rfl
  | f₁ + 1, f₂ + 1, b :: rest, counter, h1, h2 => by
    simp only [chacha20XorAux]
    congr 1
    apply chacha20XorAux_stable
    · simp only [List.length_drop, List.length_cons] at h1 ⊢
      exact Nat.le_trans (Nat.sub_le_sub_left (by decide : 1 ≤ 64) _) (Nat.le_of_succ_le_succ h1)
    · simp only [List.length_drop, List.length_cons] at h2 ⊢
      exact Nat.le_trans (Nat.sub_le_sub_left (by decide : 1 ≤ 64) _) (Nat.le_of_succ_le_succ h2)

public theorem chacha20_xor_nil (key32 : List UInt8) (counter : BitVec 32)
    (nonce12 : List UInt8) : chacha20_xor key32 counter nonce12 [] = [] := rfl

public theorem chacha20_xor_chunk (key32 : List UInt8) (counter : BitVec 32)
    (nonce12 msg : List UInt8) (hne : msg ≠ []) :
    chacha20_xor key32 counter nonce12 msg =
      xorBytes (msg.take 64) (chacha20BlockBytes key32 counter nonce12) ++
        chacha20_xor key32 (counter + 1#32) nonce12 (msg.drop 64) := by
  cases msg with
  | nil => exact absurd rfl hne
  | cons b rest =>
    simp only [chacha20_xor, List.length_cons, chacha20XorAux]
    congr 1
    apply chacha20XorAux_stable
    · simp only [List.length_drop, List.length_cons]
      exact Nat.sub_le_sub_left (by decide : 1 ≤ 64) _
    · exact Nat.le_refl _

public theorem chacha20_xor_length (key32 : List UInt8) (nonce12 : List UInt8) :
    ∀ (msg : List UInt8) (counter : BitVec 32),
      (chacha20_xor key32 counter nonce12 msg).length = msg.length
  | [], _ => rfl
  | b :: rest, counter => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hle : ((b :: rest).take 64).length ≤
        (chacha20BlockBytes key32 counter nonce12).length := by
      rw [chacha20BlockBytes_length]
      exact List.length_take_le 64 (b :: rest)
    have hlt : ((b :: rest).drop 64).length < (b :: rest).length := by
      simp only [List.length_drop, List.length_cons]
      exact Nat.sub_lt (Nat.succ_pos _) (by decide)
    rw [chacha20_xor_chunk key32 counter nonce12 (b :: rest) hne,
      List.length_append, xorBytes_length_left _ _ hle,
      chacha20_xor_length key32 nonce12 ((b :: rest).drop 64) (counter + 1#32),
      List.length_take, List.length_drop]
    by_cases h64 : 64 ≤ (b :: rest).length
    · rw [Nat.min_eq_left h64, Nat.add_sub_of_le h64]
    · rw [Nat.min_eq_right (Nat.le_of_not_lt (fun h => h64 (Nat.le_of_lt h))),
        Nat.sub_eq_zero_of_le (Nat.le_of_not_le h64), Nat.add_zero]
termination_by msg => msg.length

public theorem chacha20_xor_involutive (key32 nonce12 : List UInt8) :
    ∀ (msg : List UInt8) (counter : BitVec 32),
      chacha20_xor key32 counter nonce12 (chacha20_xor key32 counter nonce12 msg) = msg
  | [], _ => rfl
  | b :: rest, counter => by
    let msg := b :: rest
    let ks := chacha20BlockBytes key32 counter nonce12
    let c0 := xorBytes (msg.take 64) ks
    let cRest := chacha20_xor key32 (counter + 1#32) nonce12 (msg.drop 64)
    have hne : msg ≠ [] := List.cons_ne_nil b rest
    have hksLen : ks.length = 64 := chacha20BlockBytes_length key32 counter nonce12
    have htakeLe : (msg.take 64).length ≤ ks.length := by
      rw [hksLen]; exact List.length_take_le 64 msg
    have hc0Len : c0.length = (msg.take 64).length := xorBytes_length_left _ _ htakeLe
    have hneOut : c0 ++ cRest ≠ [] := by
      intro hnil
      have h0 : (c0 ++ cRest).length = 0 := by rw [hnil]; rfl
      rw [List.length_append, hc0Len] at h0
      simp [msg] at h0
    have hlt : (msg.drop 64).length < msg.length := by
      simp only [msg, List.length_drop, List.length_cons]
      exact Nat.sub_lt (Nat.succ_pos _) (by decide)
    rw [show b :: rest = msg from rfl, chacha20_xor_chunk key32 counter nonce12 msg hne]
    change chacha20_xor key32 counter nonce12 (c0 ++ cRest) = msg
    rw [chacha20_xor_chunk key32 counter nonce12 (c0 ++ cRest) hneOut]
    by_cases h64 : 64 ≤ msg.length
    · have hc0Eq64 : c0.length = 64 := by
        rw [hc0Len, List.length_take_of_le h64]
      have htakeOut : (c0 ++ cRest).take 64 = c0 := by
        rw [← hc0Eq64, List.take_left]
      have hdropOut : (c0 ++ cRest).drop 64 = cRest := by
        rw [← hc0Eq64, List.drop_left]
      rw [htakeOut, hdropOut]
      change xorBytes c0 ks ++ chacha20_xor key32 (counter + 1#32) nonce12 cRest = msg
      rw [xorBytes_cancel_right (msg.take 64) ks htakeLe,
        chacha20_xor_involutive key32 nonce12 (msg.drop 64) (counter + 1#32),
        List.take_append_drop]
    · have hmsgLe : msg.length ≤ 64 := Nat.le_of_not_le h64
      have hdropNil : msg.drop 64 = [] := List.drop_eq_nil_of_le hmsgLe
      have hcRestNil : cRest = [] := by dsimp only [cRest]; rw [hdropNil, chacha20_xor_nil]
      have hc0Le64 : c0.length ≤ 64 := by rw [hc0Len]; exact List.length_take_le 64 msg
      rw [hcRestNil, List.append_nil, List.take_of_length_le hc0Le64,
        List.drop_eq_nil_of_le hc0Le64, chacha20_xor_nil, List.append_nil]
      change xorBytes c0 ks = msg
      rw [xorBytes_cancel_right (msg.take 64) ks htakeLe,
        List.take_of_length_le hmsgLe]
termination_by msg => msg.length

/-! ## 4. Constant-Time Tag Compare & RFC 8439 §2.8 ChaCha20-Poly1305 AEAD -/

/-- Branchless bitwise-OR accumulator of XOR differences across two equal-length byte lists. -/
@[expose] public def ctDiffBytes : List UInt8 → List UInt8 → UInt8
  | [], [] => 0
  | x :: xs, y :: ys => (x ^^^ y) ||| ctDiffBytes xs ys
  | _, _ => 0xff

/-- **Constant-time 16-byte tag verification (`ctEq16`)**: checks 16-byte lengths and tests
that the accumulated XOR-OR difference byte equals `0`. -/
@[expose] public def ctEq16 (a b : List UInt8) : Bool :=
  (a.length == 16) && (b.length == 16) && (ctDiffBytes a b == 0)

private theorem uint8_or_eq_zero_iff (x y : UInt8) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hbv : x.toBitVec ||| y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
    constructor
    · apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hbit := congrArg (fun v => v[i]) hbv
      simp at hbit
      simp [hbit.1]
    · apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hbit := congrArg (fun v => v[i]) hbv
      simp at hbit
      simp [hbit.2]
  · rintro ⟨rfl, rfl⟩; rfl

private theorem uint8_xor_eq_zero_iff (x y : UInt8) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq
    have hbv : x.toBitVec ^^^ y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
    have h2 := congrArg (· ^^^ y.toBitVec) hbv
    simpa [BitVec.xor_assoc] using h2
  · rintro rfl
    apply UInt8.eq_of_toBitVec_eq
    exact BitVec.xor_self

public theorem ctDiffBytes_eq_zero_iff :
    ∀ (a b : List UInt8), a.length = b.length → (ctDiffBytes a b = 0 ↔ a = b)
  | [], [], _ => by simp [ctDiffBytes]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    simp only [ctDiffBytes, uint8_or_eq_zero_iff, uint8_xor_eq_zero_iff,
      ctDiffBytes_eq_zero_iff xs ys (Nat.succ.inj h), List.cons.injEq]

public theorem ctEq16_iff_eq {a b : List UInt8} (ha : a.length = 16) (hb : b.length = 16) :
    ctEq16 a b = true ↔ a = b := by
  simp only [ctEq16, ha, hb, beq_self_eq_true, Bool.true_and, beq_iff_eq]
  exact ctDiffBytes_eq_zero_iff a b (ha.trans hb.symm)

/-- RFC 8439 §2.8 zero padding to the next 16-byte boundary (`0..15` zero bytes). -/
@[expose] public def pad16 (bs : List UInt8) : List UInt8 :=
  List.replicate ((16 - bs.length % 16) % 16) 0

public theorem append_pad16_mod16 (bs : List UInt8) : (bs ++ pad16 bs).length % 16 = 0 := by
  simp only [pad16, List.length_append, List.length_replicate]
  by_cases h0 : bs.length % 16 = 0
  · rw [h0]; simp [h0]
  · have hpos : 0 < bs.length % 16 := Nat.pos_of_ne_zero h0
    have hlt : bs.length % 16 < 16 := Nat.mod_lt _ (by decide)
    have hsub : 16 - bs.length % 16 < 16 := Nat.sub_lt (by decide) hpos
    rw [Nat.mod_eq_of_lt hsub, Nat.add_mod, Nat.mod_eq_of_lt hsub,
      Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_self]

/-- RFC 8439 §2.8 AEAD Poly1305 input construction:
`aad || pad16(aad) || ct || pad16(ct) || le64(aad.length) || le64(ct.length)`. -/
@[expose] public def aeadMacData (aad ct : List UInt8) : List UInt8 :=
  (aad ++ pad16 aad) ++ (ct ++ pad16 ct) ++ natToLEBytes 8 aad.length ++ natToLEBytes 8 ct.length

/-- RFC 8439 §2.6 / §2.8 32-byte one-time Poly1305 key (`counter = 0`). -/
@[expose] public def aeadPoly1305Key (key32 nonce12 : List UInt8) : List UInt8 :=
  (chacha20BlockBytes key32 0#32 nonce12).take 32

/-- Maximum AEAD plaintext/ciphertext length permitted by RFC 8439 §2.8 (`(2^32 - 1) * 64 =
274877906880` bytes): ensures the 32-bit ChaCha20 block counter starting at `1` never wraps around
to `0#32` (reserved for Poly1305 one-time key block `0`). -/
@[expose] public def aeadMaxPtLen : Nat := (2 ^ 32 - 1) * 64

/-- Counter wraparound / Poly1305 OTK-reuse safety: any 0-based payload block index `blockIdx <
2^32 - 1` produces a nonzero 32-bit ChaCha20 block counter `1 + blockIdx ≠ 0#32`. -/
public theorem no_counter_wrap (blockIdx : Nat) (hlt : blockIdx < 2 ^ 32 - 1) :
    1#32 + BitVec.ofNat 32 blockIdx ≠ 0#32 := by
  intro h
  have hnat := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hnat
  have hmod : blockIdx % 2 ^ 32 = blockIdx :=
    Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))
  have hsum : (1 + blockIdx) % 2 ^ 32 = 1 + blockIdx :=
    Nat.mod_eq_of_lt (by rw [Nat.add_comm]; exact Nat.add_lt_of_lt_sub hlt)
  rw [hmod] at hnat
  change (1 + blockIdx) % 2 ^ 32 = 0 at hnat
  rw [hsum, Nat.add_comm] at hnat
  exact Nat.succ_ne_zero blockIdx hnat

/-- Byte-offset corollary of `no_counter_wrap`: under `ptLen ≤ aeadMaxPtLen`, every byte position
`pos < ptLen` uses block counter `1 + pos / 64 ≠ 0#32`. -/
public theorem aead_pos_counter_no_wrap (ptLen pos : Nat)
    (hle : ptLen ≤ aeadMaxPtLen) (hpos : pos < ptLen) :
    1#32 + BitVec.ofNat 32 (pos / 64) ≠ 0#32 := by
  apply no_counter_wrap
  dsimp [aeadMaxPtLen] at hle
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hpos hle)

/-- **RFC 8439 §2.8 `aead_chacha20_poly1305_seal(key32, nonce12, aad, pt)`**:
enforces `pt.length ≤ aeadMaxPtLen` to prevent 32-bit block counter wraparound onto Poly1305 OTK
block `0`, returning `some (ciphertext, tag16)` when valid and `none` on overflow. -/
@[expose] public def aead_chacha20_poly1305_seal (key32 nonce12 aad pt : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  if decide (pt.length ≤ aeadMaxPtLen) then
    let otk := aeadPoly1305Key key32 nonce12
    let ct := chacha20_xor key32 1#32 nonce12 pt
    let tag := poly1305_mac otk (aeadMacData aad ct)
    some (ct, tag)
  else
    none

/-- Combined `ciphertext ++ tag16` output of `aead_chacha20_poly1305_seal` for valid lengths
(`pt.length ≤ aeadMaxPtLen`). -/
@[expose] public def aeadSealCombined (key32 nonce12 aad pt : List UInt8) : List UInt8 :=
  let otk := aeadPoly1305Key key32 nonce12
  let ct := chacha20_xor key32 1#32 nonce12 pt
  let tag := poly1305_mac otk (aeadMacData aad ct)
  ct ++ tag

/-- **RFC 8439 §2.8 `aead_chacha20_poly1305_open(key32, nonce12, aad, ct, tag16)`**:
enforces `ct.length ≤ aeadMaxPtLen`, verifies `tag16` with constant-time `ctEq16`, and returns
`some plaintext` iff both the length guard and tag check succeed. -/
@[expose] public def aead_chacha20_poly1305_open (key32 nonce12 aad ct tag16 : List UInt8) :
    Option (List UInt8) :=
  if decide (ct.length ≤ aeadMaxPtLen) then
    let otk := aeadPoly1305Key key32 nonce12
    let expectedTag := poly1305_mac otk (aeadMacData aad ct)
    if ctEq16 tag16 expectedTag then
      some (chacha20_xor key32 1#32 nonce12 ct)
    else
      none
  else
    none

/-- Branch-free constant-time output model of `aead_open`: returns `(true, plaintext)` when
`ct.length ≤ aeadMaxPtLen` and `ctEq16` succeeds, and `(false, List.replicate ct.length 0)`
(zeroized output buffer) on authentication failure or counter-overflow rejection. -/
@[expose] public def aeadOpenCT (key32 nonce12 aad ct tag16 : List UInt8) :
    Bool × List UInt8 :=
  if decide (ct.length ≤ aeadMaxPtLen) then
    let otk := aeadPoly1305Key key32 nonce12
    let expectedTag := poly1305_mac otk (aeadMacData aad ct)
    let ok := ctEq16 tag16 expectedTag
    if ok then
      (true, chacha20_xor key32 1#32 nonce12 ct)
    else
      (false, List.replicate ct.length 0)
  else
    (false, List.replicate ct.length 0)

public theorem aead_seal_reject_overflow (key32 nonce12 aad pt : List UInt8)
    (hovf : pt.length > aeadMaxPtLen) :
    aead_chacha20_poly1305_seal key32 nonce12 aad pt = none := by
  have hgt : ¬ pt.length ≤ aeadMaxPtLen := Nat.not_le_of_gt hovf
  simp [aead_chacha20_poly1305_seal, hgt]

public theorem aead_open_reject_overflow (key32 nonce12 aad ct tag16 : List UInt8)
    (hovf : ct.length > aeadMaxPtLen) :
    aead_chacha20_poly1305_open key32 nonce12 aad ct tag16 = none ∧
    aeadOpenCT key32 nonce12 aad ct tag16 = (false, List.replicate ct.length 0) := by
  have hgt : ¬ ct.length ≤ aeadMaxPtLen := Nat.not_le_of_gt hovf
  simp [aead_chacha20_poly1305_open, aeadOpenCT, hgt]

public theorem aeadSealCombined_eq_of_seal {key32 nonce12 aad pt ct tag : List UInt8}
    (h : aead_chacha20_poly1305_seal key32 nonce12 aad pt = some (ct, tag)) :
    pt.length ≤ aeadMaxPtLen ∧ aeadSealCombined key32 nonce12 aad pt = ct ++ tag := by
  dsimp only [aead_chacha20_poly1305_seal] at h
  split at h
  · rename_i hle
    have hle' : pt.length ≤ aeadMaxPtLen := decide_eq_true_eq.mp hle
    cases h
    exact ⟨hle', rfl⟩
  · cases h

public theorem aead_seal_lengths {key32 nonce12 aad pt ct tag : List UInt8}
    (h : aead_chacha20_poly1305_seal key32 nonce12 aad pt = some (ct, tag)) :
    pt.length ≤ aeadMaxPtLen ∧ ct.length = pt.length ∧ tag.length = 16 := by
  dsimp only [aead_chacha20_poly1305_seal] at h
  split at h
  · rename_i hle
    have hle' : pt.length ≤ aeadMaxPtLen := decide_eq_true_eq.mp hle
    cases h
    exact ⟨hle', chacha20_xor_length key32 nonce12 pt 1#32, poly1305_mac_length _ _⟩
  · cases h

public theorem aeadSealCombined_length (key32 nonce12 aad pt : List UInt8) :
    (aeadSealCombined key32 nonce12 aad pt).length = pt.length + 16 := by
  dsimp only [aeadSealCombined]
  rw [List.length_append, chacha20_xor_length, poly1305_mac_length]

public theorem aead_open_seal_roundtrip {key32 nonce12 aad pt ct tag : List UInt8}
    (h : aead_chacha20_poly1305_seal key32 nonce12 aad pt = some (ct, tag)) :
    aead_chacha20_poly1305_open key32 nonce12 aad ct tag = some pt := by
  have ⟨hle, _⟩ := aead_seal_lengths h
  dsimp only [aead_chacha20_poly1305_seal] at h
  have hdec : decide (pt.length ≤ aeadMaxPtLen) = true := decide_eq_true hle
  rw [hdec] at h
  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  dsimp only [aead_chacha20_poly1305_open]
  have hdecCt : decide ((chacha20_xor key32 1#32 nonce12 pt).length ≤ aeadMaxPtLen) = true := by
    rw [chacha20_xor_length]; exact hdec
  have hlen : (poly1305_mac (aeadPoly1305Key key32 nonce12)
      (aeadMacData aad (chacha20_xor key32 1#32 nonce12 pt))).length = 16 :=
    poly1305_mac_length _ _
  have heq : ctEq16
      (poly1305_mac (aeadPoly1305Key key32 nonce12)
        (aeadMacData aad (chacha20_xor key32 1#32 nonce12 pt)))
      (poly1305_mac (aeadPoly1305Key key32 nonce12)
        (aeadMacData aad (chacha20_xor key32 1#32 nonce12 pt))) = true :=
    (ctEq16_iff_eq hlen hlen).mpr rfl
  simp [hdecCt, heq, chacha20_xor_involutive]

public theorem aead_open_tamper_reject (key32 nonce12 aad ct tag16 : List UInt8)
    (hne : tag16 ≠ poly1305_mac (aeadPoly1305Key key32 nonce12) (aeadMacData aad ct)) :
    aead_chacha20_poly1305_open key32 nonce12 aad ct tag16 = none := by
  dsimp only [aead_chacha20_poly1305_open]
  by_cases hbound : ct.length ≤ aeadMaxPtLen
  · have hdec : decide (ct.length ≤ aeadMaxPtLen) = true := decide_eq_true hbound
    simp only [hdec, ↓reduceIte]
    by_cases hlen : tag16.length = 16
    · have hfalse : ctEq16 tag16
          (poly1305_mac (aeadPoly1305Key key32 nonce12) (aeadMacData aad ct)) = false := by
        cases h : ctEq16 tag16
            (poly1305_mac (aeadPoly1305Key key32 nonce12) (aeadMacData aad ct)) with
        | false => rfl
        | true =>
          exact False.elim (hne ((ctEq16_iff_eq hlen (poly1305_mac_length _ _)).mp h))
      rw [hfalse]
      rfl
    · have hfalse : ctEq16 tag16
          (poly1305_mac (aeadPoly1305Key key32 nonce12) (aeadMacData aad ct)) = false := by
        simp [ctEq16, hlen]
      rw [hfalse]
      rfl
  · have hdec : decide (ct.length ≤ aeadMaxPtLen) = false := decide_eq_false hbound
    rw [hdec]
    rfl

public theorem aeadOpenCT_spec (key32 nonce12 aad ct tag16 : List UInt8) :
    (aeadOpenCT key32 nonce12 aad ct tag16).2.length = ct.length ∧
    (((aeadOpenCT key32 nonce12 aad ct tag16).1 = true →
      aead_chacha20_poly1305_open key32 nonce12 aad ct tag16 =
        some (aeadOpenCT key32 nonce12 aad ct tag16).2) ∧
     ((aeadOpenCT key32 nonce12 aad ct tag16).1 = false →
      aead_chacha20_poly1305_open key32 nonce12 aad ct tag16 = none ∧
      (aeadOpenCT key32 nonce12 aad ct tag16).2 = List.replicate ct.length 0)) := by
  dsimp only [aeadOpenCT, aead_chacha20_poly1305_open]
  by_cases hbound : ct.length ≤ aeadMaxPtLen
  · have hdec : decide (ct.length ≤ aeadMaxPtLen) = true := decide_eq_true hbound
    simp only [hdec]
    cases ctEq16 tag16 (poly1305_mac (aeadPoly1305Key key32 nonce12) (aeadMacData aad ct))
    · simp
    · simp [chacha20_xor_length]
  · have hdec : decide (ct.length ≤ aeadMaxPtLen) = false := decide_eq_false hbound
    simp [hdec]

/-! ## 5. Official RFC 8439 §2.5.2 & §2.8.2 Test Vectors (Kernel-Checked by `decide`) -/

/-- RFC 8439 §2.5.2 Poly1305 test key (32 bytes). -/
@[expose] public def rfc8439_poly1305_key : List UInt8 :=
  [ 0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33
  , 0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8
  , 0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd
  , 0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b ]

/-- RFC 8439 §2.5.2 Poly1305 test message `"Cryptographic Forum Research Group"` (34 bytes). -/
@[expose] public def rfc8439_poly1305_msg : List UInt8 :=
  asciiBytes "Cryptographic Forum Research Group"

/-- RFC 8439 §2.5.2 expected 16-byte Poly1305 tag. -/
@[expose] public def rfc8439_poly1305_expected_tag : List UInt8 :=
  [ 0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6
  , 0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9 ]

/-- Official RFC 8439 §2.5.2 Poly1305 MAC vector check. -/
public theorem rfc8439_sec2_5_2_poly1305_vector :
    poly1305_mac rfc8439_poly1305_key rfc8439_poly1305_msg =
      rfc8439_poly1305_expected_tag := by
  decide

/-- RFC 8439 §2.8.2 AEAD 32-byte key (`0x80..0x9f`). -/
@[expose] public def rfc8439_aead_key : List UInt8 :=
  [ 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87
  , 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f
  , 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97
  , 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f ]

/-- RFC 8439 §2.8.2 AEAD 12-byte nonce (`07:00:00:00` || `40:41:42:43:44:45:46:47`). -/
@[expose] public def rfc8439_aead_nonce : List UInt8 :=
  [ 0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47 ]

/-- RFC 8439 §2.8.2 AEAD 12-byte AAD. -/
@[expose] public def rfc8439_aead_aad : List UInt8 :=
  [ 0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7 ]

/-- RFC 8439 §2.8.2 Sunscreen plaintext (114 bytes). -/
@[expose] public def rfc8439_aead_plaintext : List UInt8 :=
  asciiBytes ("Ladies and Gentlemen of the class of '99: " ++
    "If I could offer you only one tip for the future, sunscreen would be it.")

/-- RFC 8439 §2.8.2 expected 114-byte ciphertext. -/
@[expose] public def rfc8439_aead_expected_ct : List UInt8 :=
  [ 0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2
  , 0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe, 0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee, 0x62, 0xd6
  , 0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12, 0x82, 0xfa, 0xfb, 0x69, 0xda, 0x92, 0x72, 0x8b
  , 0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29, 0x05, 0xd6, 0xa5, 0xb6, 0x7e, 0xcd, 0x3b, 0x36
  , 0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c, 0x98, 0x03, 0xae, 0xe3, 0x28, 0x09, 0x1b, 0x58
  , 0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94, 0x55, 0x85, 0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc
  , 0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d, 0xe5, 0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b
  , 0x61, 0x16 ]

/-- RFC 8439 §2.8.2 expected 16-byte authentication tag. -/
@[expose] public def rfc8439_aead_expected_tag : List UInt8 :=
  [ 0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a
  , 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91 ]

section Rfc8439Vectors
set_option maxRecDepth 16384

/-- Official RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD `seal` test vector. -/
public theorem rfc8439_sec2_8_2_aead_seal_vector :
    aead_chacha20_poly1305_seal rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad rfc8439_aead_plaintext =
      some (rfc8439_aead_expected_ct, rfc8439_aead_expected_tag) := by
  decide

/-- Official RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD `open` test vector. -/
public theorem rfc8439_sec2_8_2_aead_open_vector :
    aead_chacha20_poly1305_open rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad rfc8439_aead_expected_ct rfc8439_aead_expected_tag =
      some rfc8439_aead_plaintext := by
  decide

/-- Negative test: flipping 1 bit of the tag is rejected (`none`) and zeroizes output. -/
public theorem rfc8439_sec2_8_2_tamper_tag_reject :
    let badTag := rfc8439_aead_expected_tag.set 0 (0x1a ^^^ 0x01)
    aead_chacha20_poly1305_open rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad rfc8439_aead_expected_ct badTag = none ∧
    aeadOpenCT rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad rfc8439_aead_expected_ct badTag = (false, List.replicate 114 0) := by
  decide

/-- Negative test: flipping 1 bit of the ciphertext is rejected (`none`) and zeroizes output. -/
public theorem rfc8439_sec2_8_2_tamper_ct_reject :
    let badCt := rfc8439_aead_expected_ct.set 42 (rfc8439_aead_expected_ct[42]! ^^^ 0x80)
    aead_chacha20_poly1305_open rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad badCt rfc8439_aead_expected_tag = none ∧
    aeadOpenCT rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad badCt rfc8439_aead_expected_tag = (false, List.replicate 114 0) := by
  decide

/-- Negative test: flipping 1 bit of the AAD is rejected (`none`) and zeroizes output. -/
public theorem rfc8439_sec2_8_2_tamper_aad_reject :
    let badAad := rfc8439_aead_aad.set 3 (0x53 ^^^ 0x01)
    aead_chacha20_poly1305_open rfc8439_aead_key rfc8439_aead_nonce
      badAad rfc8439_aead_expected_ct rfc8439_aead_expected_tag = none ∧
    aeadOpenCT rfc8439_aead_key rfc8439_aead_nonce
      badAad rfc8439_aead_expected_ct rfc8439_aead_expected_tag =
      (false, List.replicate 114 0) := by
  decide

end Rfc8439Vectors


/-! ## 2. Poly1305 Algebraic Lemmas over $\mathbb{Z}/(2^{130}-5)\mathbb{Z}$ -/

public theorem poly1305Clamp_bounds (r0_raw r1_raw : BitVec 64) :
    let r0 := r0_raw &&& poly1305ClampMask0
    let r1 := r1_raw &&& poly1305ClampMask1
    r0.toNat < 2 ^ 60 ∧ r1.toNat < 2 ^ 60 ∧ r1.toNat % 4 = 0 ∧
      r0.toNat + 2 ^ 64 * r1.toNat =
        poly1305Clamp (r0_raw.toNat + 2 ^ 64 * r1_raw.toNat) := by
  dsimp only
  let r0 := r0_raw &&& poly1305ClampMask0
  let r1 := r1_raw &&& poly1305ClampMask1
  have hr0_lt : r0.toNat < 2 ^ 60 := by
    have hm : poly1305ClampMask0.toNat < 2 ^ 60 := by
      rw [show poly1305ClampMask0.toNat = 0x0ffffffc0fffffff from rfl]
      exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos 60) rfl
    exact Nat.and_lt_two_pow r0_raw.toNat hm
  have hr1_lt : r1.toNat < 2 ^ 60 := by
    have hm : poly1305ClampMask1.toNat < 2 ^ 60 := by
      rw [show poly1305ClampMask1.toNat = 0x0ffffffc0ffffffc from rfl]
      exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos 60) rfl
    exact Nat.and_lt_two_pow r1_raw.toNat hm
  have hr1_mod4 : r1.toNat % 4 = 0 := by
    have ha : r1 &&& 3#64 = 0#64 := by
      change (r1_raw &&& poly1305ClampMask1) &&& 3#64 = 0#64
      rw [BitVec.and_assoc, show poly1305ClampMask1 &&& 3#64 = 0#64 by decide, BitVec.and_zero]
    have ht : (r1 &&& 3#64).toNat = 0 := by rw [ha]; rfl
    change (r1.toNat &&& (2 ^ 2 - 1)) = 0 at ht
    rwa [Nat.and_two_pow_sub_one_eq_mod] at ht
  refine ⟨hr0_lt, hr1_lt, hr1_mod4, ?_⟩
  have hand_mod : ∀ u v : Nat, (u &&& v) % 2 ^ 64 = (u % 2 ^ 64) &&& (v % 2 ^ 64) := by
    intro u v
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < 64 <;> simp [hj]
  have hand_div : ∀ u v : Nat, (u &&& v) / 2 ^ 64 = (u / 2 ^ 64) &&& (v / 2 ^ 64) := by
    intro u v
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
    exact Nat.shiftRight_and_distrib
  let X := r0.toNat + 2 ^ 64 * r1.toNat
  let Y := poly1305Clamp (r0_raw.toNat + 2 ^ 64 * r1_raw.toNat)
  have hm0 : poly1305ClampMask % 2 ^ 64 = poly1305ClampMask0.toNat := rfl
  have hm1 : poly1305ClampMask / 2 ^ 64 = poly1305ClampMask1.toNat := rfl
  have hmod_add_mul : ∀ (a b : Nat), a < 2 ^ 64 → (a + 2 ^ 64 * b) % 2 ^ 64 = a := by
    intro a b ha
    rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hdiv_add_mul : ∀ (a b : Nat), a < 2 ^ 64 → (a + 2 ^ 64 * b) / 2 ^ 64 = b := by
    intro a b ha
    rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64),
      Nat.div_eq_zero_iff.mpr (Or.inr ha), Nat.zero_add]
  have hraw_mod : (r0_raw.toNat + 2 ^ 64 * r1_raw.toNat) % 2 ^ 64 = r0_raw.toNat :=
    hmod_add_mul _ _ r0_raw.isLt
  have hraw_div : (r0_raw.toNat + 2 ^ 64 * r1_raw.toNat) / 2 ^ 64 = r1_raw.toNat :=
    hdiv_add_mul _ _ r0_raw.isLt
  have hX_mod : X % 2 ^ 64 = r0.toNat := hmod_add_mul _ _ r0.isLt
  have hX_div : X / 2 ^ 64 = r1.toNat := hdiv_add_mul _ _ r0.isLt
  have hY_mod : Y % 2 ^ 64 = r0.toNat := by
    dsimp [Y, poly1305Clamp]
    rw [hand_mod, hraw_mod, hm0]; rfl
  have hY_div : Y / 2 ^ 64 = r1.toNat := by
    dsimp [Y, poly1305Clamp]
    rw [hand_div, hraw_div, hm1]; rfl
  have hXd := (Nat.mod_add_div X (2 ^ 64)).symm
  have hYd := (Nat.mod_add_div Y (2 ^ 64)).symm
  show X = Y
  rw [hXd, hYd, hX_mod, hX_div, hY_mod, hY_div]

private theorem carry2_sum {B c0 c1 lo hi x0 x1 : Nat}
    (h0 : c0 * B + lo = x0) (h1 : c1 * B + hi = x1 + c0) :
    c1 * (B * B) + (hi * B + lo) = x1 * B + x0 := by
  have h1' := congrArg (· * B) h1
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc c1 B B] at h1'
  have h2 := congrArg (· + lo) h1'
  rw [Nat.add_assoc (c1 * (B * B)), Nat.add_assoc (x1 * B), h0] at h2
  exact h2

private theorem carry3_sum {B c0 c1 a0 a1 a2 x0 x1 x2 : Nat}
    (h0 : c0 * B + a0 = x0) (h1 : c1 * B + a1 = x1 + c0) (h2 : a2 = x2 + c1) :
    a0 + B * a1 + B * B * a2 = x0 + B * x1 + B * B * x2 := by
  have hc := carry2_sum h0 h1
  have h2' := congrArg (B * B * ·) h2
  rw [Nat.mul_add] at h2'
  have h3 : (c1 * (B * B) + (a1 * B + a0)) + B * B * x2 = (x1 * B + x0) + B * B * x2 :=
    congrArg (· + B * B * x2) hc
  have h4 : a0 + B * a1 + B * B * a2 = c1 * (B * B) + (a1 * B + a0) + B * B * x2 := by
    rw [h2']; ac_rfl
  rw [h4, h3]; ac_rfl

private theorem poly1305_ring_id
    (B P a0 a1 a2 r0 r1 s1 k1 d0_lo d0_hi d1_lo d1_hi d2 q rem nh0 nh1 nh2 : Nat)
    (hr1 : r1 = 4 * k1) (hs1 : s1 = 5 * k1)
    (hD0 : d0_lo + B * d0_hi = a0 * r0 + a1 * s1)
    (hD1 : d1_lo + B * d1_hi = a0 * r1 + a1 * r0 + a2 * s1 + d0_hi)
    (hd2 : d2 = a2 * r0 + d1_hi)
    (hsplit : d2 = 4 * q + rem)
    (hP : 4 * (B * B) = P + 5)
    (hnh : nh0 + B * nh1 + (B * B) * nh2 = d0_lo + 5 * q + B * d1_lo + (B * B) * rem) :
    (a0 + B * a1 + (B * B) * a2) * (r0 + B * r1) =
      (nh0 + B * nh1 + (B * B) * nh2) + P * (k1 * (a1 + B * a2) + q) := by
  have step1 : (a0 + B * a1 + (B * B) * a2) * (r0 + B * r1) =
      (a0 * r0) + B * (a0 * r1 + a1 * r0) + (B * B) * (a2 * r0) +
        (4 * (B * B)) * (k1 * (a1 + B * a2)) := by
    subst hr1
    simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  rw [step1, hP]
  have step2 : (a0 * r0) + B * (a0 * r1 + a1 * r0) + (B * B) * (a2 * r0) +
      (P + 5) * (k1 * (a1 + B * a2)) =
      (a0 * r0 + a1 * s1) + B * (a0 * r1 + a1 * r0 + a2 * s1) + (B * B) * (a2 * r0) +
        P * (k1 * (a1 + B * a2)) := by
    subst hs1
    simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  rw [step2, ← hD0]
  have step3 : (d0_lo + B * d0_hi) + B * (a0 * r1 + a1 * r0 + a2 * s1) + (B * B) * (a2 * r0) =
      d0_lo + B * (a0 * r1 + a1 * r0 + a2 * s1 + d0_hi) + (B * B) * (a2 * r0) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [step3, ← hD1]
  have step4 : d0_lo + B * (d1_lo + B * d1_hi) + (B * B) * (a2 * r0) =
      d0_lo + B * d1_lo + (B * B) * (a2 * r0 + d1_hi) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [step4, ← hd2, hsplit]
  have step5 : d0_lo + B * d1_lo + (B * B) * (4 * q + rem) =
      d0_lo + B * d1_lo + (4 * (B * B)) * q + (B * B) * rem := by
    simp only [Nat.mul_add]; ac_rfl
  rw [step5, hP, hnh]
  simp only [Nat.add_mul, Nat.mul_add]; ac_rfl

public theorem poly1305Step_arith
    {r0 r1 s1 h0 h1 h2 m0 m1 m2 a0 a1 a2 d0_lo d0_hi v_lo v_hi w_lo w_hi d1_lo d1_hi
     nh0 nh1 nh2 : BitVec 64}
    {t0_lo t0_hi t1_lo t1_hi u0_lo u0_hi u1_lo u1_hi : Nat}
    {c0 c1 c2 cd0 cd0_hi cv0 cv1 cw0 cw1 cd1 cd1_hi cf0 cf1 cf2 : Bool}
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (hr1_4 : r1.toNat % 4 = 0)
    (hs1 : s1.toNat = r1.toNat + r1.toNat / 4)
    (hh2 : h2.toNat ≤ 4) (hm2 : m2.toNat ≤ 1)
    (ha0 : c0.toNat * 2 ^ 64 + a0.toNat = h0.toNat + m0.toNat)
    (ha1 : c1.toNat * 2 ^ 64 + a1.toNat = h1.toNat + m1.toNat + c0.toNat)
    (ha2 : c2.toNat * 2 ^ 64 + a2.toNat = h2.toNat + m2.toNat + c1.toNat)
    (ht0 : t0_hi * 2 ^ 64 + t0_lo = a0.toNat * r0.toNat)
    (ht1 : t1_hi * 2 ^ 64 + t1_lo = a1.toNat * s1.toNat)
    (hd0_lo : cd0.toNat * 2 ^ 64 + d0_lo.toNat = t0_lo + t1_lo)
    (hd0_hi : cd0_hi.toNat * 2 ^ 64 + d0_hi.toNat = t0_hi + t1_hi + cd0.toNat)
    (hu0 : u0_hi * 2 ^ 64 + u0_lo = a0.toNat * r1.toNat)
    (hu1 : u1_hi * 2 ^ 64 + u1_lo = a1.toNat * r0.toNat)
    (hv_lo : cv0.toNat * 2 ^ 64 + v_lo.toNat = u0_lo + u1_lo)
    (hv_hi : cv1.toNat * 2 ^ 64 + v_hi.toNat = u0_hi + u1_hi + cv0.toNat)
    (hw_lo : cw0.toNat * 2 ^ 64 + w_lo.toNat = v_lo.toNat + (a2 * s1).toNat)
    (hw_hi : cw1.toNat * 2 ^ 64 + w_hi.toNat = v_hi.toNat + cw0.toNat)
    (hd1_lo : cd1.toNat * 2 ^ 64 + d1_lo.toNat = w_lo.toNat + d0_hi.toNat)
    (hd1_hi : cd1_hi.toNat * 2 ^ 64 + d1_hi.toNat = w_hi.toNat + cd1.toNat)
    (hnh0 : cf0.toNat * 2 ^ 64 + nh0.toNat =
      d0_lo.toNat + ((let d2 := a2 * r0 + d1_hi; (d2 >>> 2) + ((d2 >>> 2) <<< 2))).toNat)
    (hnh1 : cf1.toNat * 2 ^ 64 + nh1.toNat = d1_lo.toNat + cf0.toNat)
    (hnh2 : cf2.toNat * 2 ^ 64 + nh2.toNat = ((a2 * r0 + d1_hi) &&& 3#64).toNat + cf1.toNat) :
    nh2.toNat ≤ 4 ∧
      (nh0.toNat + 2 ^ 64 * nh1.toNat + 2 ^ 128 * nh2.toNat) % p1305 =
        (((h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat) % p1305 +
          (m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 * m2.toNat)) *
          (r0.toNat + 2 ^ 64 * r1.toNat)) % p1305 := by
  let B : Nat := 2 ^ 64
  have hc1_le : c1.toNat ≤ 1 := by cases c1 <;> decide
  have hc0_le : c0.toNat ≤ 1 := by cases c0 <;> decide
  have hlt_small64 : ∀ k : Nat, k < 2 ^ 4 → k < 2 ^ 64 := fun k hk =>
    Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 4 ≤ 64))
  have hc2_0 : c2.toNat = 0 := by
    cases c2
    · rfl
    · have hsum_le : h2.toNat + m2.toNat + c1.toNat ≤ 6 :=
        Nat.add_le_add (Nat.add_le_add hh2 hm2) hc1_le
      have hge : 2 ^ 64 ≤ true.toNat * 2 ^ 64 + a2.toNat := by
        simp only [Bool.toNat_true, Nat.one_mul]; exact Nat.le_add_right _ _
      exact False.elim (Nat.not_le_of_lt (Nat.lt_of_le_of_lt hsum_le (hlt_small64 6 (by decide)))
        (ha2 ▸ hge))
  have ha2_le : a2.toNat ≤ 6 := by
    rw [hc2_0, Nat.zero_mul, Nat.zero_add] at ha2
    exact ha2 ▸ Nat.add_le_add (Nat.add_le_add hh2 hm2) hc1_le
  have hA_eq : a0.toNat + B * a1.toNat + B * B * a2.toNat =
      (h0.toNat + B * h1.toNat + B * B * h2.toNat) +
      (m0.toNat + B * m1.toNat + B * B * m2.toNat) := by
    rw [hc2_0] at ha2
    have h := carry3_sum (B := B) ha0 ha1 (by simpa using ha2)
    rw [h]; simp only [Nat.mul_add]; ac_rfl
  have hs1_lt : s1.toNat < 5 * 2 ^ 58 := by
    have hq : r1.toNat / 4 < 2 ^ 58 := by
      apply Nat.div_lt_of_lt_mul
      simpa [show 4 * 2 ^ 58 = 2 ^ 60 from rfl] using hr1
    have h1 : r1.toNat + r1.toNat / 4 < 2 ^ 60 + 2 ^ 58 := Nat.add_lt_add hr1 hq
    rwa [← hs1, show 2 ^ 60 + 2 ^ 58 = 5 * 2 ^ 58 from rfl] at h1
  have ha2_s1_lt : a2.toNat * s1.toNat < 2 ^ 64 := by
    have h1 : a2.toNat * s1.toNat ≤ 6 * (5 * 2 ^ 58) :=
      Nat.mul_le_mul ha2_le (Nat.le_of_lt hs1_lt)
    have h2 : 30 * 2 ^ 58 < 64 * 2 ^ 58 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 30 < 64) (Nat.two_pow_pos 58)
    rw [show 6 * (5 * 2 ^ 58) = 30 * 2 ^ 58 from rfl] at h1
    rw [show 64 * 2 ^ 58 = 2 ^ 64 from rfl] at h2
    exact Nat.lt_of_le_of_lt h1 h2
  have ha2_s1_val : (a2 * s1).toNat = a2.toNat * s1.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt ha2_s1_lt]
  have ha0_lt := a0.isLt
  have ha1_lt := a1.isLt
  have ht0_lt : a0.toNat * r0.toNat < 2 ^ 64 * 2 ^ 60 :=
    Nat.mul_lt_mul_of_lt_of_lt ha0_lt hr0
  have ht1_lt : a1.toNat * s1.toNat < 2 ^ 64 * (5 * 2 ^ 58) :=
    Nat.mul_lt_mul_of_lt_of_lt ha1_lt hs1_lt
  have hd0_sum : cd0_hi.toNat * (B * B) + (d0_hi.toNat * B + d0_lo.toNat) =
      a0.toNat * r0.toNat + a1.toNat * s1.toNat := by
    rw [carry2_sum (B := B) hd0_lo hd0_hi, ← ht0, ← ht1, Nat.add_mul]; ac_rfl
  have hBB_pos : 0 < B := Nat.two_pow_pos 64
  have hrhs_lt_BB : ∀ x : Nat, x < B * B → ∀ (b : Bool) (y : Nat),
      b.toNat * (B * B) + y = x → b.toNat = 0 := by
    intro x hx b y heq
    cases b
    · rfl
    · simp only [Bool.toNat_true, Nat.one_mul] at heq
      exact False.elim (Nat.not_le_of_lt hx (heq ▸ Nat.le_add_right _ _))
  have hd0_lt2 : a0.toNat * r0.toNat + a1.toNat * s1.toNat < B * 2 ^ 62 := by
    have h1 := Nat.add_lt_add ht0_lt ht1_lt
    have p60 : (2 : Nat) ^ 60 = 2 ^ 58 * 4 := by
      rw [show (60 : Nat) = 58 + 2 from rfl, Nat.pow_add]
    have p62 : (2 : Nat) ^ 62 = 2 ^ 58 * 16 := by
      rw [show (62 : Nat) = 58 + 4 from rfl, Nat.pow_add]
    have h2 : B * 2 ^ 60 + B * (5 * 2 ^ 58) ≤ B * 2 ^ 62 := by
      rw [p60, p62, Nat.mul_comm 5 (2 ^ 58), ← Nat.mul_assoc B, ← Nat.mul_assoc B,
        ← Nat.mul_assoc B, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by decide : 4 + 5 ≤ 16)
    exact Nat.lt_of_lt_of_le h1 h2
  have h62_le_B : 2 ^ 62 ≤ B :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 62 ≤ 64)
  have h61_le_B : 2 ^ 61 ≤ B :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 61 ≤ 64)
  have h61p1_le_B : 2 ^ 61 + 1 ≤ B := by
    have hb : B = 8 * 2 ^ 61 := by
      show 2 ^ 64 = 8 * 2 ^ 61
      rw [show (64 : Nat) = 3 + 61 from rfl, Nat.pow_add]
    have hpos := Nat.two_pow_pos 61
    rw [hb, show (8 : Nat) = 1 + 7 from rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_trans hpos (Nat.le_mul_of_pos_left _ (by decide))) _
  have hd0_bound : a0.toNat * r0.toNat + a1.toNat * s1.toNat < B * B :=
    Nat.lt_of_lt_of_le hd0_lt2 (Nat.mul_le_mul_left B h62_le_B)
  have hcd0_hi_0 : cd0_hi.toNat = 0 := hrhs_lt_BB _ hd0_bound cd0_hi _ hd0_sum
  have hD0_eq : d0_lo.toNat + B * d0_hi.toNat = a0.toNat * r0.toNat + a1.toNat * s1.toNat := by
    rw [hcd0_hi_0, Nat.zero_mul, Nat.zero_add, Nat.mul_comm d0_hi.toNat B, Nat.add_comm] at hd0_sum
    exact hd0_sum
  have hd0_hi_lt : d0_hi.toNat < 2 ^ 62 := by
    have hle : B * d0_hi.toNat ≤ a0.toNat * r0.toNat + a1.toNat * s1.toNat := by
      rw [← hD0_eq]; exact Nat.le_add_left _ _
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hle hd0_lt2)
  have hu0_lt : a0.toNat * r1.toNat < 2 ^ 64 * 2 ^ 60 :=
    Nat.mul_lt_mul_of_lt_of_lt ha0_lt hr1
  have hu1_lt : a1.toNat * r0.toNat < 2 ^ 64 * 2 ^ 60 :=
    Nat.mul_lt_mul_of_lt_of_lt ha1_lt hr0
  have hv_sum : cv1.toNat * (B * B) + (v_hi.toNat * B + v_lo.toNat) =
      a0.toNat * r1.toNat + a1.toNat * r0.toNat := by
    rw [carry2_sum (B := B) hv_lo hv_hi, ← hu0, ← hu1, Nat.add_mul]; ac_rfl
  have hv_lt2 : a0.toNat * r1.toNat + a1.toNat * r0.toNat < B * 2 ^ 61 := by
    have h1 := Nat.add_lt_add hu0_lt hu1_lt
    have hp : B * 2 ^ 60 + B * 2 ^ 60 = B * 2 ^ 61 := by
      rw [← Nat.mul_add, ← Nat.mul_two, ← Nat.pow_succ]
    rwa [hp] at h1
  have hv_bound : a0.toNat * r1.toNat + a1.toNat * r0.toNat < B * B :=
    Nat.lt_of_lt_of_le hv_lt2 (Nat.mul_le_mul_left B h61_le_B)
  have hcv1_0 : cv1.toNat = 0 := hrhs_lt_BB _ hv_bound cv1 _ hv_sum
  have hv_eq : v_hi.toNat * B + v_lo.toNat = a0.toNat * r1.toNat + a1.toNat * r0.toNat := by
    rw [hcv1_0] at hv_sum; simpa using hv_sum
  rw [ha2_s1_val] at hw_lo
  have hw_sum : cw1.toNat * (B * B) + (w_hi.toNat * B + w_lo.toNat) =
      a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat := by
    rw [carry2_sum (B := B) hw_lo hw_hi, ← hv_eq]; ac_rfl
  have hw_lt2 : a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat <
      B * (2 ^ 61 + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add hv_lt2 (show a2.toNat * s1.toNat < B from ha2_s1_lt)
  have hw_bound : a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat < B * B :=
    Nat.lt_of_lt_of_le hw_lt2 (Nat.mul_le_mul_left B h61p1_le_B)
  have hcw1_0 : cw1.toNat = 0 := hrhs_lt_BB _ hw_bound cw1 _ hw_sum
  have hw_eq : w_hi.toNat * B + w_lo.toNat =
      a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat := by
    rw [hcw1_0] at hw_sum; simpa using hw_sum
  have hd1_sum : cd1_hi.toNat * (B * B) + (d1_hi.toNat * B + d1_lo.toNat) =
      a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat + d0_hi.toNat := by
    rw [carry2_sum (B := B) hd1_lo hd1_hi, ← hw_eq]; ac_rfl
  have hd1_lt2 :
      a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat + d0_hi.toNat <
        B * 2 ^ 62 := by
    have hd0_B : d0_hi.toNat < B :=
      Nat.lt_of_lt_of_le hd0_hi_lt h62_le_B
    have h1 := Nat.add_lt_add hw_lt2 hd0_B
    have h2 : B * (2 ^ 61 + 1) + B ≤ B * 2 ^ 62 := by
      have hp : (2 : Nat) ^ 62 = 2 * 2 ^ 61 := by
        rw [show (62 : Nat) = 1 + 61 from rfl, Nat.pow_add, Nat.pow_one]
      have h2le : 2 ≤ (2 : Nat) ^ 61 :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 61))
      rw [hp, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have hmul : B * (2 * 2 ^ 61) = B * 2 ^ 61 + B * 2 ^ 61 := by rw [Nat.two_mul, Nat.mul_add]
      rw [hmul]
      refine Nat.add_le_add_left ?_ _
      rw [show B + B = B * 2 from (Nat.mul_two B).symm]
      exact Nat.mul_le_mul_left B h2le
    exact Nat.lt_of_lt_of_le h1 h2
  have hd1_bound :
      a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat + d0_hi.toNat < B * B :=
    Nat.lt_of_lt_of_le hd1_lt2 (Nat.mul_le_mul_left B h62_le_B)
  have hcd1_hi_0 : cd1_hi.toNat = 0 := hrhs_lt_BB _ hd1_bound cd1_hi _ hd1_sum
  have hD1_eq : d1_lo.toNat + B * d1_hi.toNat =
      a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat + d0_hi.toNat := by
    rw [hcd1_hi_0, Nat.zero_mul, Nat.zero_add, Nat.mul_comm d1_hi.toNat B, Nat.add_comm] at hd1_sum
    exact hd1_sum
  have hd1_hi_lt : d1_hi.toNat < 2 ^ 62 := by
    have hle : B * d1_hi.toNat ≤
        a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat + d0_hi.toNat := by
      rw [← hD1_eq]; exact Nat.le_add_left _ _
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hle hd1_lt2)
  have ha2_r0_lt : a2.toNat * r0.toNat ≤ 6 * 2 ^ 60 :=
    Nat.mul_le_mul ha2_le (Nat.le_of_lt hr0)
  have ha2_r0_lt64 : a2.toNat * r0.toNat < 2 ^ 64 := by
    have h2 : 6 * 2 ^ 60 < 16 * 2 ^ 60 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 6 < 16) (Nat.two_pow_pos 60)
    rw [show 16 * 2 ^ 60 = 2 ^ 64 from rfl] at h2
    exact Nat.lt_of_le_of_lt ha2_r0_lt h2
  have ha2_r0_val : (a2 * r0).toNat = a2.toNat * r0.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt ha2_r0_lt64]
  let d2 := a2 * r0 + d1_hi
  have hd2_lt : a2.toNat * r0.toNat + d1_hi.toNat < 10 * 2 ^ 60 := by
    have h1 : a2.toNat * r0.toNat + d1_hi.toNat < 6 * 2 ^ 60 + 2 ^ 62 :=
      Nat.add_lt_add_of_le_of_lt ha2_r0_lt hd1_hi_lt
    rwa [show 6 * 2 ^ 60 + 2 ^ 62 = 10 * 2 ^ 60 from rfl] at h1
  have hd2_lt64 : a2.toNat * r0.toNat + d1_hi.toNat < 2 ^ 64 := by
    have h2 : 10 * 2 ^ 60 < 16 * 2 ^ 60 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 10 < 16) (Nat.two_pow_pos 60)
    rw [show 16 * 2 ^ 60 = 2 ^ 64 by
      rw [show (64 : Nat) = 4 + 60 from rfl, Nat.pow_add]] at h2
    exact Nat.lt_trans hd2_lt h2
  have hd2_val : d2.toNat = a2.toNat * r0.toNat + d1_hi.toNat := by
    change ((a2 * r0).toNat + d1_hi.toNat) % 2 ^ 64 = a2.toNat * r0.toNat + d1_hi.toNat
    rw [ha2_r0_val, Nat.mod_eq_of_lt hd2_lt64]
  let q := d2.toNat / 4
  let rem := d2.toNat % 4
  have hq_lt : q < 10 * 2 ^ 58 := by
    dsimp [q]; apply Nat.div_lt_of_lt_mul
    have hp : 4 * (10 * 2 ^ 58) = 10 * 2 ^ 60 := by
      rw [show (60 : Nat) = 2 + 58 from rfl, Nat.pow_add,
        show 2 ^ 2 = 4 from rfl, Nat.mul_left_comm]
    rw [hd2_val, hp]
    exact hd2_lt
  have h4q_lt64 : 4 * q < 2 ^ 64 := by
    have h1 : 4 * q < 4 * (10 * 2 ^ 58) := Nat.mul_lt_mul_of_pos_left hq_lt (by decide)
    have h2 : 40 * 2 ^ 58 < 64 * 2 ^ 58 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 40 < 64) (Nat.two_pow_pos 58)
    rw [show 4 * (10 * 2 ^ 58) = 40 * 2 ^ 58 by rw [← Nat.mul_assoc]] at h1
    rw [show 64 * 2 ^ 58 = 2 ^ 64 by
      rw [show (64 : Nat) = 6 + 58 from rfl, Nat.pow_add]] at h2
    exact Nat.lt_trans h1 h2
  have h5q_lt64 : q + 4 * q < 2 ^ 64 := by
    have h1 : q + 4 * q < 10 * 2 ^ 58 + 4 * (10 * 2 ^ 58) :=
      Nat.add_lt_add hq_lt (Nat.mul_lt_mul_of_pos_left hq_lt (by decide))
    have h2 : 50 * 2 ^ 58 < 64 * 2 ^ 58 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 50 < 64) (Nat.two_pow_pos 58)
    rw [show 10 * 2 ^ 58 + 4 * (10 * 2 ^ 58) = 50 * 2 ^ 58 by
      rw [← Nat.mul_assoc, ← Nat.add_mul]] at h1
    rw [show 64 * 2 ^ 58 = 2 ^ 64 by
      rw [show (64 : Nat) = 6 + 58 from rfl, Nat.pow_add]] at h2
    exact Nat.lt_trans h1 h2
  have hq_val : (d2 >>> 2).toNat = q := by
    dsimp [q]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hq4_val : ((d2 >>> 2) <<< 2).toNat = 4 * q := by
    rw [BitVec.toNat_shiftLeft, hq_val, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h4q_lt64]
  have hfold_val : ((d2 >>> 2) + ((d2 >>> 2) <<< 2)).toNat = 5 * q := by
    change ((d2 >>> 2).toNat + ((d2 >>> 2) <<< 2).toNat) % 2 ^ 64 = 5 * q
    rw [hq_val, hq4_val, Nat.mod_eq_of_lt h5q_lt64, show (5 : Nat) = 1 + 4 from rfl,
      Nat.add_mul, Nat.one_mul]
  have hrem_val : (d2 &&& 3#64).toNat = rem := by
    change d2.toNat &&& (2 ^ 2 - 1) = d2.toNat % 4
    exact Nat.and_two_pow_sub_one_eq_mod d2.toNat 2
  change cf0.toNat * 2 ^ 64 + nh0.toNat = d0_lo.toNat + ((d2 >>> 2) + ((d2 >>> 2) <<< 2)).toNat
    at hnh0
  change cf2.toNat * 2 ^ 64 + nh2.toNat = (d2 &&& 3#64).toNat + cf1.toNat at hnh2
  rw [hfold_val] at hnh0
  rw [hrem_val] at hnh2
  have hcf1_le : cf1.toNat ≤ 1 := by cases cf1 <;> decide
  have hrem_le : rem ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hcf2_0 : cf2.toNat = 0 := by
    cases cf2
    · rfl
    · have hle4 : rem + cf1.toNat ≤ 4 := Nat.add_le_add hrem_le hcf1_le
      have hge : 2 ^ 64 ≤ true.toNat * 2 ^ 64 + nh2.toNat := by
        simp only [Bool.toNat_true, Nat.one_mul]; exact Nat.le_add_right _ _
      exact False.elim (Nat.not_le_of_lt (Nat.lt_of_le_of_lt hle4 (hlt_small64 4 (by decide)))
        (hnh2 ▸ hge))
  have hnh2_le : nh2.toNat ≤ 4 := by
    rw [hcf2_0, Nat.zero_mul, Nat.zero_add] at hnh2
    exact hnh2 ▸ Nat.add_le_add hrem_le hcf1_le
  refine ⟨hnh2_le, ?_⟩
  let k1 := r1.toNat / 4
  have hr1_eq : r1.toNat = 4 * k1 := by
    have hd := (Nat.mod_add_div r1.toNat 4).symm
    rw [hr1_4, Nat.zero_add] at hd; exact hd
  have hs1_eq : s1.toNat = 5 * k1 := by
    have hk : r1.toNat / 4 = k1 := rfl
    rw [hs1, hk, hr1_eq, show (5 : Nat) = 4 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  have hd2_split : d2.toNat = 4 * q + rem := by
    have hd := (Nat.mod_add_div d2.toNat 4).symm
    dsimp [q, rem]; rw [Nat.add_comm] at hd; exact hd
  have hBB : B * B = 2 ^ 128 := (Nat.pow_add 2 64 64).symm
  have hP : 4 * (B * B) = p1305 + 5 := by
    have h130 : 4 * (B * B) = 2 ^ 130 :=
      (congrArg (4 * ·) hBB).trans (Nat.pow_add 2 2 128).symm
    rw [h130]
    exact (Nat.sub_add_cancel (Nat.le_trans (by decide : 5 ≤ 2 ^ 3)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 3 ≤ 130)))).symm
  have hnh_sum : nh0.toNat + B * nh1.toNat + (B * B) * nh2.toNat =
      d0_lo.toNat + 5 * q + B * d1_lo.toNat + (B * B) * rem := by
    rw [hcf2_0] at hnh2
    exact carry3_sum (B := B) hnh0 hnh1 (by simpa using hnh2)
  have hAr_eq := poly1305_ring_id B p1305 a0.toNat a1.toNat a2.toNat r0.toNat r1.toNat s1.toNat
    k1 d0_lo.toNat d0_hi.toNat d1_lo.toNat d1_hi.toNat d2.toNat q rem
    nh0.toNat nh1.toNat nh2.toNat hr1_eq hs1_eq hD0_eq hD1_eq hd2_val hd2_split hP hnh_sum
  rw [← hBB]
  have hmod1 :
      ((a0.toNat + B * a1.toNat + (B * B) * a2.toNat) * (r0.toNat + B * r1.toNat)) % p1305 =
        (nh0.toNat + B * nh1.toNat + (B * B) * nh2.toNat) % p1305 := by
    rw [hAr_eq, Nat.add_mul_mod_self_left]
  rw [← hmod1, hA_eq]
  conv => rhs; rw [Nat.mul_mod, Nat.add_mod (a := _ % p1305), Nat.mod_mod, ← Nat.add_mod,
    ← Nat.mul_mod]

public theorem poly1305Finish_arith
    {h0 h1 h2 g0 g1 g2 s0 s1_pad t0 t1 : BitVec 64} {gc0 gc1 gc2 tc0 tc1 : Bool}
    (hh2 : h2.toNat ≤ 4)
    (hg0 : gc0.toNat * 2 ^ 64 + g0.toNat = h0.toNat + 5)
    (hg1 : gc1.toNat * 2 ^ 64 + g1.toNat = h1.toNat + gc0.toNat)
    (hg2 : gc2.toNat * 2 ^ 64 + g2.toNat = h2.toNat + gc1.toNat)
    (ht0 : tc0.toNat * 2 ^ 64 + t0.toNat =
      (if 4 ≤ g2.toNat then g0.toNat else h0.toNat) + s0.toNat)
    (ht1 : tc1.toNat * 2 ^ 64 + t1.toNat =
      (if 4 ≤ g2.toNat then g1.toNat else h1.toNat) + s1_pad.toNat + tc0.toNat) :
    u64ToLE t0 ++ u64ToLE t1 =
      natToLEBytes 16
        ((((h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat) % p1305) +
          (s0.toNat + 2 ^ 64 * s1_pad.toNat)) % 2 ^ 128) := by
  let B : Nat := 2 ^ 64
  have hgc1_le : gc1.toNat ≤ 1 := by cases gc1 <;> decide
  have hgc0_le : gc0.toNat ≤ 1 := by cases gc0 <;> decide
  have hgc2_0 : gc2.toNat = 0 := by
    cases gc2
    · rfl
    · have hle5 : h2.toNat + gc1.toNat ≤ 5 := Nat.add_le_add hh2 hgc1_le
      have hge : 2 ^ 64 ≤ true.toNat * 2 ^ 64 + g2.toNat := by
        simp only [Bool.toNat_true, Nat.one_mul]; exact Nat.le_add_right _ _
      have h5_64 : 5 < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by decide : 5 < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 3 ≤ 64))
      exact False.elim (Nat.not_le_of_lt (Nat.lt_of_le_of_lt hle5 h5_64) (hg2 ▸ hge))
  have hg2_le : g2.toNat ≤ 5 := by
    rw [hgc2_0, Nat.zero_mul, Nat.zero_add] at hg2
    exact hg2 ▸ Nat.add_le_add hh2 hgc1_le
  have hBB : B * B = 2 ^ 128 := (Nat.pow_add 2 64 64).symm
  let H := h0.toNat + B * h1.toNat + 2 ^ 128 * h2.toNat
  let G := g0.toNat + B * g1.toNat + 2 ^ 128 * g2.toNat
  have hG_eq : G = H + 5 := by
    rw [hgc2_0] at hg2
    show g0.toNat + B * g1.toNat + 2 ^ 128 * g2.toNat =
      h0.toNat + B * h1.toNat + 2 ^ 128 * h2.toNat + 5
    rw [← hBB, carry3_sum (B := B) hg0 hg1 (by simpa using hg2)]; ac_rfl
  have hg01_lt : g0.toNat + B * g1.toNat < 2 ^ 128 := by
    rw [← hBB]
    have ha : g0.toNat + B * g1.toNat < B + B * g1.toNat :=
      Nat.add_lt_add_right g0.isLt _
    have hb : B + B * g1.toNat ≤ B * B := by
      rw [show B + B * g1.toNat = B * (g1.toNat + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
      exact Nat.mul_le_mul_left B g1.isLt
    exact Nat.lt_of_lt_of_le ha hb
  have hh01_lt : h0.toNat + B * h1.toNat < 2 ^ 128 := by
    rw [← hBB]
    have ha : h0.toNat + B * h1.toNat < B + B * h1.toNat :=
      Nat.add_lt_add_right h0.isLt _
    have hb : B + B * h1.toNat ≤ B * B := by
      rw [show B + B * h1.toNat = B * (h1.toNat + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
      exact Nat.mul_le_mul_left B h1.isLt
    exact Nat.lt_of_lt_of_le ha hb
  have hp_def : p1305 + 5 = 4 * 2 ^ 128 := by
    have h130 : 4 * 2 ^ 128 = 2 ^ 130 := (Nat.pow_add 2 2 128).symm
    rw [h130]
    exact Nat.sub_add_cancel (Nat.le_trans (by decide : 5 ≤ 2 ^ 3)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 3 ≤ 130)))
  have h10_128 : 10 ≤ (2 : Nat) ^ 128 :=
    Nat.le_trans (by decide : 10 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 128))
  have hH_lt_2p : H < 2 * p1305 := by
    have hH5 : H < 2 ^ 128 + 2 ^ 128 * h2.toNat := Nat.add_lt_add_right hh01_lt _
    have hle4 : 2 ^ 128 * h2.toNat ≤ 2 ^ 128 * 4 := Nat.mul_le_mul_left _ hh2
    have h5M : H < 5 * 2 ^ 128 := by
      have h := Nat.lt_of_lt_of_le hH5 (Nat.add_le_add_left hle4 _)
      rwa [show 2 ^ 128 + 2 ^ 128 * 4 = 5 * 2 ^ 128 by
        rw [Nat.mul_comm (2 ^ 128) 4, show (5 : Nat) = 1 + 4 from rfl, Nat.add_mul,
          Nat.one_mul]] at h
    have h2p : 5 * 2 ^ 128 + 10 ≤ 2 * p1305 + 10 := by
      have h8 : 2 * p1305 + 10 = 8 * 2 ^ 128 := by
        have := congrArg (2 * ·) hp_def
        rw [Nat.mul_add] at this
        rwa [← Nat.mul_assoc] at this
      rw [h8, show (8 : Nat) = 5 + 3 from rfl, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_trans h10_128 (Nat.le_mul_of_pos_left _ (by decide))) _
    exact Nat.lt_of_lt_of_le h5M (Nat.le_of_add_le_add_right h2p)
  have hf_mod :
      (if 4 ≤ g2.toNat then g0.toNat + B * g1.toNat else h0.toNat + B * h1.toNat) =
        (H % p1305) % 2 ^ 128 := by
    by_cases hge : 4 ≤ g2.toNat
    · simp only [hge, ↓reduceIte]
      have hH_ge : p1305 ≤ H := by
        have hG4 : 4 * 2 ^ 128 ≤ G := by
          rw [Nat.mul_comm 4]
          exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ 128) hge) (Nat.le_add_left _ _)
        rw [← hp_def, hG_eq] at hG4
        exact Nat.le_of_add_le_add_right hG4
      have hmodP : H % p1305 = H - p1305 := by
        rw [Nat.mod_eq_sub_mod hH_ge,
          Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hH_ge (by rwa [← Nat.two_mul]))]
      have hsub : H - p1305 = (g0.toNat + B * g1.toNat) + 2 ^ 128 * (g2.toNat - 4) := by
        have hG_def : G = (g0.toNat + B * g1.toNat) + 2 ^ 128 * g2.toNat := rfl
        have hmul_sub : 2 ^ 128 * g2.toNat = 4 * 2 ^ 128 + 2 ^ 128 * (g2.toNat - 4) := by
          rw [Nat.mul_comm 4, ← Nat.mul_add, Nat.add_sub_of_le hge]
        have h5 : H + 5 = p1305 + 5 + ((g0.toNat + B * g1.toNat) + 2 ^ 128 * (g2.toNat - 4)) := by
          rw [← hG_eq, hG_def, hmul_sub, hp_def]; ac_rfl
        have h5' : H = p1305 + ((g0.toNat + B * g1.toNat) + 2 ^ 128 * (g2.toNat - 4)) :=
          Nat.add_right_cancel (by rw [h5]; ac_rfl)
        exact Nat.sub_eq_of_eq_add' h5'
      rw [hmodP, hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg01_lt]
    · simp only [hge, ↓reduceIte]
      have hg2_lt4 : g2.toNat ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_le hge)
      have hG_lt : G < 4 * 2 ^ 128 := by
        have ha : G < 2 ^ 128 + 2 ^ 128 * g2.toNat := Nat.add_lt_add_right hg01_lt _
        have hb : 2 ^ 128 * g2.toNat ≤ 2 ^ 128 * 3 := Nat.mul_le_mul_left (2 ^ 128) hg2_lt4
        have h4 : 2 ^ 128 + 2 ^ 128 * 3 = 4 * 2 ^ 128 := by
          rw [Nat.mul_comm (2 ^ 128) 3, show (4 : Nat) = 1 + 3 from rfl, Nat.add_mul, Nat.one_mul]
        exact h4 ▸ Nat.lt_of_lt_of_le ha (Nat.add_le_add_left hb _)
      have hH_lt : H < p1305 := by
        rw [hG_eq, ← hp_def] at hG_lt
        exact Nat.lt_of_add_lt_add_right hG_lt
      rw [Nat.mod_eq_of_lt hH_lt]
      dsimp [H]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh01_lt]
  have hf_split :
      (if 4 ≤ g2.toNat then g0.toNat else h0.toNat) +
        B * (if 4 ≤ g2.toNat then g1.toNat else h1.toNat) =
      (if 4 ≤ g2.toNat then g0.toNat + B * g1.toNat else h0.toNat + B * h1.toNat) := by
    by_cases hge : 4 ≤ g2.toNat <;> simp [hge]
  have ht01_lt : t0.toNat + B * t1.toNat < 2 ^ 128 := by
    rw [← hBB]
    have ha : t0.toNat + B * t1.toNat < B + B * t1.toNat :=
      Nat.add_lt_add_right t0.isLt _
    have hb : B + B * t1.toNat ≤ B * B := by
      rw [show B + B * t1.toNat = B * (t1.toNat + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
      exact Nat.mul_le_mul_left B t1.isLt
    exact Nat.lt_of_lt_of_le ha hb
  have htc0_le : tc0.toNat ≤ 1 := by cases tc0 <;> decide
  have ht_eq :
      tc1.toNat * 2 ^ 128 + (t0.toNat + B * t1.toNat) =
        (H % p1305) % 2 ^ 128 + (s0.toNat + B * s1_pad.toNat) := by
    rw [← hf_mod, ← hf_split, ← hBB]
    have hc := carry2_sum (B := B) ht0 ht1
    have hL : tc1.toNat * (B * B) + (t0.toNat + B * t1.toNat) =
        tc1.toNat * (B * B) + (t1.toNat * B + t0.toNat) := by ac_rfl
    rw [hL, hc, Nat.add_mul]; ac_rfl
  have hmod128 :
      (t0.toNat + B * t1.toNat) =
        ((H % p1305) + (s0.toNat + B * s1_pad.toNat)) % 2 ^ 128 := by
    have h1 : ((H % p1305) + (s0.toNat + B * s1_pad.toNat)) % 2 ^ 128 =
        ((H % p1305) % 2 ^ 128 + (s0.toNat + B * s1_pad.toNat)) % 2 ^ 128 := by
      conv => lhs; rw [Nat.add_mod]
      conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
    rw [h1, ← ht_eq, Nat.mul_comm tc1.toNat, Nat.mul_add_mod, Nat.mod_eq_of_lt ht01_lt]
  have h16 : (u64ToLE t0 ++ u64ToLE t1).length = 16 := by
    simp [u64ToLE, natToLEBytes_length]
  have hle : leBytesToNat (u64ToLE t0 ++ u64ToLE t1) = t0.toNat + B * t1.toNat := by
    rw [leBytesToNat_append]
    simp only [u64ToLE, natToLEBytes_length, leBytesToNat_natToLEBytes,
      Nat.mod_eq_of_lt t0.isLt, Nat.mod_eq_of_lt t1.isLt]
    rfl
  rw [← hmod128, ← hle, ← h16, natToLEBytes_leBytesToNat]

public theorem horner_step_arith {acc0 acc1 : BitVec 64} {b8 : BitVec 8}
    (hacc1 : acc1.toNat < 2 ^ 56) :
    let b64 : BitVec 64 := b8.setWidth 64
    let nacc1 : BitVec 64 := (acc1 <<< 8) ||| (acc0 >>> 56)
    let nacc0 : BitVec 64 := (acc0 <<< 8) ||| b64
    nacc0.toNat + 2 ^ 64 * nacc1.toNat =
      b8.toNat + 256 * (acc0.toNat + 2 ^ 64 * acc1.toNat) := by
  dsimp only
  have hor_add : ∀ (x y : BitVec 64),
      x &&& y = 0#64 → x.toNat + y.toNat < 2 ^ 64 → (x ||| y).toNat = x.toNat + y.toNat := by
    intro x y hand hlt
    rw [← BitVec.add_eq_or_of_and_eq_zero x y hand, BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  have hd0 : ((acc0 <<< 8) &&& b8.setWidth 64) = 0#64 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getElem_zero]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, BitVec.getLsbD_of_ge b8 i (Nat.le_of_not_lt h8)]
  have hd1 : ((acc1 <<< 8) &&& (acc0 >>> 56)) = 0#64 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
      BitVec.getElem_zero]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, BitVec.getLsbD_of_ge acc0 (56 + i) (Nat.add_le_add_left (Nat.le_of_not_lt h8) 56)]
  have hsh0 : (acc0 <<< 8).toNat = 256 * (acc0.toNat % 2 ^ 56) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hsplit := (Nat.mod_add_div acc0.toNat (2 ^ 56)).symm
    have hmul :
        acc0.toNat * 256 = (acc0.toNat % 2 ^ 56) * 256 + 2 ^ 64 * (acc0.toNat / 2 ^ 56) := by
      calc acc0.toNat * 256 = (acc0.toNat % 2 ^ 56 + 2 ^ 56 * (acc0.toNat / 2 ^ 56)) * 256 := by
            conv => lhs; rw [hsplit]
        _ = (acc0.toNat % 2 ^ 56) * 256 + 2 ^ 64 * (acc0.toNat / 2 ^ 56) := by
            rw [Nat.add_mul, Nat.mul_right_comm (2 ^ 56),
              show 2 ^ 56 * 256 = 2 ^ 64 from rfl]
    have hlt56 : (acc0.toNat % 2 ^ 56) * 256 < 2 ^ 64 := by
      have hm : acc0.toNat % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (Nat.two_pow_pos 56)
      have h1 := Nat.mul_lt_mul_of_pos_right hm (by decide : 0 < 256)
      rwa [show 2 ^ 56 * 256 = 2 ^ 64 from rfl] at h1
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt56, Nat.mul_comm]
  have hsh1 : (acc1 <<< 8).toNat = 256 * acc1.toNat := by
    have hlt1 : acc1.toNat * 256 < 2 ^ 64 := by
      have h1 := Nat.mul_lt_mul_of_pos_right hacc1 (by decide : 0 < 256)
      rwa [show 2 ^ 56 * 256 = 2 ^ 64 from rfl] at h1
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt1, Nat.mul_comm]
  have hb64 : (b8.setWidth 64).toNat = b8.toNat := by
    have h8_64 : b8.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le b8.isLt (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 64))
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h8_64]
  have htop0 : (acc0 >>> 56).toNat = acc0.toNat / 2 ^ 56 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have htop0_lt : acc0.toNat / 2 ^ 56 < 256 := by
    apply Nat.div_lt_of_lt_mul
    simpa [show 2 ^ 56 * 256 = 2 ^ 64 from rfl] using acc0.isLt
  have hmod56_lt : acc0.toNat % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (Nat.two_pow_pos 56)
  have hsum0_lt : 256 * (acc0.toNat % 2 ^ 56) + b8.toNat < 2 ^ 64 := by
    have h1 : 256 * (acc0.toNat % 2 ^ 56) + b8.toNat < 256 * (acc0.toNat % 2 ^ 56) + 256 :=
      Nat.add_lt_add_left b8.isLt _
    have h2 : 256 * (acc0.toNat % 2 ^ 56 + 1) ≤ 256 * 2 ^ 56 :=
      Nat.mul_le_mul_left 256 hmod56_lt
    rw [Nat.mul_add, Nat.mul_one, show 256 * 2 ^ 56 = 2 ^ 64 from rfl] at h2
    exact Nat.lt_of_lt_of_le h1 h2
  have hsum1_lt : 256 * acc1.toNat + acc0.toNat / 2 ^ 56 < 2 ^ 64 := by
    have h1 : 256 * acc1.toNat + acc0.toNat / 2 ^ 56 < 256 * acc1.toNat + 256 :=
      Nat.add_lt_add_left htop0_lt _
    have h2 : 256 * (acc1.toNat + 1) ≤ 256 * 2 ^ 56 :=
      Nat.mul_le_mul_left 256 hacc1
    rw [Nat.mul_add, Nat.mul_one, show 256 * 2 ^ 56 = 2 ^ 64 from rfl] at h2
    exact Nat.lt_of_lt_of_le h1 h2
  rw [hor_add _ _ hd0 (by rwa [hsh0, hb64]),
    hor_add _ _ hd1 (by rwa [hsh1, htop0]),
    hsh0, hsh1, hb64, htop0]
  have hacc0_split := (Nat.mod_add_div acc0.toNat (2 ^ 56)).symm
  have h264 : (2 : Nat) ^ 64 = 256 * 2 ^ 56 := rfl
  rw [h264]
  generalize (2 : Nat) ^ 56 = M at hacc0_split ⊢
  conv => rhs; rw [hacc0_split]
  simp only [Nat.mul_add]; ac_rfl


end LeanQbe.T.Examples.Crypto.ChaChaPoly
