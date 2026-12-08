/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure FIPS 180-4 SHA-256 Specification (`LeanQbe.T.Examples.Crypto.Sha256.Spec`)

Zero compiler, IR, or architecture imports (`<= std3`):
- FIPS 180-4 §4.1.2 functions (`Ch`, `Maj`, `Sigma0`, `Sigma1`, `sigma0`, `sigma1`) and proved
  algebraic identities (`Ch_eq_opt`, `Maj_eq_opt`).
- FIPS 180-4 §4.2.2 round constants `K[0..63]` and §5.3.3 initial hash `H0`.
- FIPS 180-4 §6.2.2 message schedule `W[0..63]`, 64-round compression function `compress` /
  `compressBytes`, and `roundsRange` equivalence.
- FIPS 180-4 §5.1.1 padding (`padMessage`) and full `sha256` / `sha256Digest`.
- Kernel-verified (`decide`) official NIST FIPS 180-4 test vectors:
  1. `""` (empty message, 1 block)
  2. `"abc"` (24-bit message, 1 block)
  3. `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"` (448-bit message, 2 blocks)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.Sha256

/-- 32-bit SHA-256 word. -/
abbrev Word := BitVec 32

/-- 8-word (256-bit) SHA-256 hash state / working variables `(a, b, c, d, e, f, g, h)`. -/
structure State where
  h0 : Word
  h1 : Word
  h2 : Word
  h3 : Word
  h4 : Word
  h5 : Word
  h6 : Word
  h7 : Word
  deriving DecidableEq, Repr

/-- Export the 8 state words in order `[h0, ..., h7]`. -/
def State.toWords (s : State) : List Word :=
  [s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7]

/-- Construct a `State` from the first 8 words of a list (defaulting to `0`). -/
def State.ofWords (ws : List Word) : State :=
  ⟨ws.getD 0 0#32, ws.getD 1 0#32, ws.getD 2 0#32, ws.getD 3 0#32,
   ws.getD 4 0#32, ws.getD 5 0#32, ws.getD 6 0#32, ws.getD 7 0#32⟩

/-- Component-wise 32-bit modular addition for FIPS 180-4 feedforward. -/
def State.add (a b : State) : State :=
  ⟨a.h0 + b.h0, a.h1 + b.h1, a.h2 + b.h2, a.h3 + b.h3,
   a.h4 + b.h4, a.h5 + b.h5, a.h6 + b.h6, a.h7 + b.h7⟩

/-! ## Byte Serialization (Big-Endian FIPS 180-4 & Little-Endian Host `u32`) -/

/-- Big-endian 4-byte encoding of a 32-bit word (FIPS 180-4 digest & message-block order). -/
def wordToBEBytes (w : Word) : List UInt8 :=
  [ UInt8.ofNat ((w.toNat / 16777216) % 256)
  , UInt8.ofNat ((w.toNat / 65536) % 256)
  , UInt8.ofNat ((w.toNat / 256) % 256)
  , UInt8.ofNat (w.toNat % 256) ]

/-- Little-endian 4-byte encoding of a 32-bit word (host `uint32_t` memory layout). -/
def wordToLEBytes (w : Word) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256)
  , UInt8.ofNat ((w.toNat / 256) % 256)
  , UInt8.ofNat ((w.toNat / 65536) % 256)
  , UInt8.ofNat ((w.toNat / 16777216) % 256) ]

/-- Decode 4 big-endian bytes into a 32-bit word. -/
def beBytesToWord (b0 b1 b2 b3 : UInt8) : Word :=
  BitVec.ofNat 32 (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)

/-- Decode 4 little-endian bytes into a 32-bit word. -/
def leBytesToWord (b0 b1 b2 b3 : UInt8) : Word :=
  BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

/-- Pure 32-bit byte-swap reversing the 4 octets of a `Word`. -/
def bswap32 (w : Word) : Word :=
  beBytesToWord
    (UInt8.ofNat (w.toNat % 256))
    (UInt8.ofNat ((w.toNat / 256) % 256))
    (UInt8.ofNat ((w.toNat / 65536) % 256))
    (UInt8.ofNat ((w.toNat / 16777216) % 256))

/-- Decode a byte list into big-endian 32-bit words (4 bytes per word). -/
def beBytesToWords : List UInt8 → List Word
  | b0 :: b1 :: b2 :: b3 :: rest => beBytesToWord b0 b1 b2 b3 :: beBytesToWords rest
  | _ => []

/-- Decode a byte list into little-endian 32-bit words (4 bytes per word). -/
def leBytesToWords : List UInt8 → List Word
  | b0 :: b1 :: b2 :: b3 :: rest => leBytesToWord b0 b1 b2 b3 :: leBytesToWords rest
  | _ => []

/-- Encode an 8-word state as 32 big-endian bytes (FIPS 180-4 digest format). -/
def State.toBEBytes (s : State) : List UInt8 :=
  s.toWords.flatMap wordToBEBytes

/-- Encode an 8-word state as 32 little-endian bytes (`uint32_t[8]` host buffer). -/
def State.toLEBytes (s : State) : List UInt8 :=
  s.toWords.flatMap wordToLEBytes

/-- Decode 32 little-endian bytes into a `State`. -/
def State.ofLEBytes (bs : List UInt8) : State :=
  State.ofWords (leBytesToWords bs)

theorem bswap32_le_eq_be (b0 b1 b2 b3 : UInt8) :
    bswap32 (leBytesToWord b0 b1 b2 b3) = beBytesToWord b0 b1 b2 b3 := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  let n := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
  have hlt1 : n < 2 ^ 32 := by omega
  have hlt2 : b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat < 2 ^ 32 := by
    omega
  have e0 : n % 256 = b0.toNat := by omega
  have d1 : n / 256 = b1.toNat + b2.toNat * 256 + b3.toNat * 65536 := by omega
  have e1 : n / 256 % 256 = b1.toNat := by rw [d1]; omega
  have d2 : n / 65536 = b2.toNat + b3.toNat * 256 := by omega
  have e2 : n / 65536 % 256 = b2.toNat := by rw [d2]; omega
  have d3 : n / 16777216 = b3.toNat := by omega
  have e3 : n / 16777216 % 256 = b3.toNat := by rw [d3]; omega
  apply BitVec.eq_of_toNat_eq
  simp only [bswap32, leBytesToWord, beBytesToWord, BitVec.toNat_ofNat]
  change ((UInt8.ofNat (n % 2 ^ 32 % 256)).toNat * 16777216 +
      (UInt8.ofNat (n % 2 ^ 32 / 256 % 256)).toNat * 65536 +
      (UInt8.ofNat (n % 2 ^ 32 / 65536 % 256)).toNat * 256 +
      (UInt8.ofNat (n % 2 ^ 32 / 16777216 % 256)).toNat) % 2 ^ 32 = _
  rw [Nat.mod_eq_of_lt hlt1, e0, e1, e2, e3,
      show (UInt8.ofNat b0.toNat).toNat = b0.toNat from by
        change b0.toNat % 256 = b0.toNat; exact Nat.mod_eq_of_lt h0,
      show (UInt8.ofNat b1.toNat).toNat = b1.toNat from by
        change b1.toNat % 256 = b1.toNat; exact Nat.mod_eq_of_lt h1,
      show (UInt8.ofNat b2.toNat).toNat = b2.toNat from by
        change b2.toNat % 256 = b2.toNat; exact Nat.mod_eq_of_lt h2,
      show (UInt8.ofNat b3.toNat).toNat = b3.toNat from by
        change b3.toNat % 256 = b3.toNat; exact Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt hlt2]

theorem beBytesToWords_eq_map_bswap32 (bs : List UInt8) :
    beBytesToWords bs = (leBytesToWords bs).map bswap32 := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest =>
    simp only [beBytesToWords, leBytesToWords, List.map_cons, bswap32_le_eq_be]
    exact congrArg _ (beBytesToWords_eq_map_bswap32 rest)
  | [] | [_] | [_, _] | [_, _, _] => rfl

theorem leBytesToWords_length {bs : List UInt8} {k : Nat} (h : bs.length = 4 * k) :
    (leBytesToWords bs).length = k := by
  induction k generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | succ m ih =>
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp at h
    · omega
    · omega
    · omega
    · simp only [leBytesToWords, List.length_cons]
      exact congrArg Nat.succ (ih (by omega))

theorem beBytesToWords_length {bs : List UInt8} {k : Nat} (h : bs.length = 4 * k) :
    (beBytesToWords bs).length = k := by
  rw [beBytesToWords_eq_map_bswap32, List.length_map]
  exact leBytesToWords_length h

theorem State.toLEBytes_length (s : State) : s.toLEBytes.length = 32 := rfl

theorem State.toBEBytes_length (s : State) : s.toBEBytes.length = 32 := rfl

/-! ## FIPS 180-4 §5.3.3 Initial Hash Value `H0` & §4.2.2 Constants `K[0..63]` -/

/-- FIPS 180-4 §5.3.3 SHA-256 initial hash value `H^(0)`. -/
def H0 : State :=
  ⟨0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32,
   0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32⟩

/-- FIPS 180-4 §4.2.2 SHA-256 64 round constants `K_0 .. K_63`. -/
def KList : List Word :=
  [ 0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32
  , 0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32
  , 0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32
  , 0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32
  , 0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32
  , 0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32
  , 0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32
  , 0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32
  , 0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32
  , 0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32
  , 0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32
  , 0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32
  , 0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32
  , 0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32
  , 0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32
  , 0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32 ]

/-- `t`-th SHA-256 round constant `K[t]` (`0` for `t ≥ 64`). -/
def K (t : Nat) : Word :=
  KList.getD t 0#32

theorem KList_length : KList.length = 64 := rfl

/-! ## FIPS 180-4 §4.1.2 Bitwise Functions & Optimized Algebraic Identities -/

/-- FIPS 180-4 §4.1.2 `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`. -/
def Ch (x y z : Word) : Word :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- FIPS 180-4 §4.1.2 `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`. -/
def Maj (x y z : Word) : Word :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- FIPS 180-4 §4.1.2 `Σ_0^{256}(x) = ROTR^2(x) ⊕ ROTR^{13}(x) ⊕ ROTR^{22}(x)`. -/
def Sigma0 (x : Word) : Word :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- FIPS 180-4 §4.1.2 `Σ_1^{256}(x) = ROTR^6(x) ⊕ ROTR^{11}(x) ⊕ ROTR^{25}(x)`. -/
def Sigma1 (x : Word) : Word :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- FIPS 180-4 §4.1.2 `σ_0^{256}(x) = ROTR^7(x) ⊕ ROTR^{18}(x) ⊕ SHR^3(x)`. -/
def sigma0 (x : Word) : Word :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

/-- FIPS 180-4 §4.1.2 `σ_1^{256}(x) = ROTR^{17}(x) ⊕ ROTR^{19}(x) ⊕ SHR^{10}(x)`. -/
def sigma1 (x : Word) : Word :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- 3-op branchless identity for `Ch`: `z ⊕ (x ∧ (y ⊕ z)) = Ch(x, y, z)`. -/
theorem Ch_eq_opt (x y z : Word) : z ^^^ (x &&& (y ^^^ z)) = Ch x y z := by
  ext i
  simp only [Ch, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

/-- 4-op branchless identity for `Maj`: `(x ∧ (y ∨ z)) ∨ (y ∧ z) = Maj(x, y, z)`. -/
theorem Maj_eq_opt (x y z : Word) : (x &&& (y ||| z)) ||| (y &&& z) = Maj x y z := by
  ext i
  simp only [Maj, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_xor]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

/-! ## FIPS 180-4 §6.2.2 Message Schedule `W[0..63]` & Compression Function -/

/-- FIPS 180-4 §6.2.2 recurrence step: `σ1(W_{t-2}) + W_{t-7} + σ0(W_{t-15}) + W_{t-16}`. -/
def schedStep (w16 w15 w7 w2 : Word) : Word :=
  sigma1 w2 + w7 + sigma0 w15 + w16

/-- Associative/commutative rearrangement matching the IR addition tree. -/
theorem schedStep_eq_pair (w16 w15 w7 w2 : Word) :
    (w16 + w7) + (sigma0 w15 + sigma1 w2) = schedStep w16 w15 w7 w2 := by
  simp only [schedStep]
  ac_rfl

/-- Compute `W[t]` directly from a 16-word message block `M`. -/
def msgWord (M : List Word) (t : Nat) : Word :=
  if t < 16 then
    M.getD t 0#32
  else
    schedStep (msgWord M (t - 16)) (msgWord M (t - 15)) (msgWord M (t - 7)) (msgWord M (t - 2))

/-- Append `n` expanded schedule words onto a reversed accumulator `revAcc` (O(1) per step). -/
def expandRev : Nat → List Word → List Word
  | 0, revAcc => revAcc.reverse
  | n + 1, revAcc =>
    let w := schedStep (revAcc.getD 15 0#32) (revAcc.getD 14 0#32)
      (revAcc.getD 6 0#32) (revAcc.getD 1 0#32)
    expandRev n (w :: revAcc)

/-- FIPS 180-4 §6.2.2 64-word message schedule `W[0..63]` from 16 message words `M`. -/
def msgSchedule (M : List Word) : List Word :=
  expandRev 48 (M.take 16).reverse

theorem expandRev_length (n : Nat) (revAcc : List Word) :
    (expandRev n revAcc).length = revAcc.length + n := by
  induction n generalizing revAcc with
  | zero => simp [expandRev]
  | succ k ih =>
    simp only [expandRev, ih, List.length_cons]
    omega

theorem msgSchedule_length {M : List Word} (hM : M.length = 16) :
    (msgSchedule M).length = 64 := by
  simp [msgSchedule, expandRev_length, hM]

private theorem getD_reverse {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.reverse.getD i d = xs.getD (xs.length - 1 - i) d := by
  have hi' : i < xs.reverse.length := by simpa using hi
  have hj : xs.length - 1 - i < xs.length := by omega
  simp only [List.getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj,
    Option.getD_some, List.getElem_reverse]

theorem msgSchedule_getD_eq_msgWord {M : List Word} (hM : M.length = 16) :
    ∀ t < 64, (msgSchedule M).getD t 0#32 = msgWord M t := by
  have haux : ∀ (n : Nat) (revAcc : List Word),
      revAcc.length ≥ 16 →
      (∀ i < revAcc.length, revAcc.getD (revAcc.length - 1 - i) 0#32 = msgWord M i) →
      ∀ t < revAcc.length + n, (expandRev n revAcc).getD t 0#32 = msgWord M t := by
    intro n
    induction n with
    | zero =>
      intro revAcc _ hacc t ht
      simp only [expandRev]
      rw [getD_reverse revAcc t 0#32 (by omega)]
      exact hacc t (by omega)
    | succ k ih =>
      intro revAcc hlen hacc t ht
      simp only [expandRev]
      refine ih (_ :: revAcc) (by simp; omega) ?_ t (by simp; omega)
      intro i hi
      simp only [List.length_cons] at hi ⊢
      by_cases hilt : i < revAcc.length
      · have hidx : revAcc.length + 1 - 1 - i = (revAcc.length - 1 - i) + 1 := by omega
        rw [hidx]
        simpa [List.getD] using hacc i hilt
      · have hieq : i = revAcc.length := by omega
        subst hieq
        have hidx : revAcc.length + 1 - 1 - revAcc.length = 0 := by omega
        rw [hidx]
        have hge : ¬ revAcc.length < 16 := by omega
        rw [msgWord]
        simp only [hge, ↓reduceIte]
        have h16 := hacc (revAcc.length - 16) (by omega)
        have h15 := hacc (revAcc.length - 15) (by omega)
        have h7 := hacc (revAcc.length - 7) (by omega)
        have h2 := hacc (revAcc.length - 2) (by omega)
        rw [show revAcc.length - 1 - (revAcc.length - 16) = 15 by omega] at h16
        rw [show revAcc.length - 1 - (revAcc.length - 15) = 14 by omega] at h15
        rw [show revAcc.length - 1 - (revAcc.length - 7) = 6 by omega] at h7
        rw [show revAcc.length - 1 - (revAcc.length - 2) = 1 by omega] at h2
        change schedStep (revAcc.getD 15 0#32) (revAcc.getD 14 0#32)
            (revAcc.getD 6 0#32) (revAcc.getD 1 0#32) = _
        rw [h16, h15, h7, h2]
  intro t ht
  have htake : M.take 16 = M := List.take_of_length_le (by omega)
  simp only [msgSchedule, htake]
  refine haux 48 M.reverse (by simp [hM]) (fun i hi => ?_) t (by simp [hM]; omega)
  simp only [List.length_reverse] at hi ⊢
  rw [getD_reverse M (M.length - 1 - i) 0#32 (by omega)]
  have hinv : M.length - 1 - (M.length - 1 - i) = i := by omega
  have hilt : i < 16 := by omega
  rw [hinv, msgWord]
  simp only [hilt, ↓reduceIte]

/-- One FIPS 180-4 §6.2.2 compression round. -/
def round (st : State) (kt wt : Word) : State :=
  let t1 := st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + wt
  let t2 := Sigma0 st.h0 + Maj st.h0 st.h1 st.h2
  ⟨t1 + t2, st.h0, st.h1, st.h2, st.h3 + t1, st.h4, st.h5, st.h6⟩

/-- Execute `n` SHA-256 rounds starting at index `t` with schedule `msgWord M`. -/
def roundsRange (M : List Word) : Nat → Nat → State → State
  | _, 0, st => st
  | t, n + 1, st => roundsRange M (t + 1) n (round st (K t) (msgWord M t))

/-- Execute rounds over a precomputed schedule list `ws` starting at round index `t`. -/
def roundsList : Nat → List Word → State → State
  | _, [], st => st
  | t, w :: ws, st => roundsList (t + 1) ws (round st (K t) w)

theorem roundsList_eq_roundsRange {M : List Word} (ws : List Word) (t : Nat) (st : State)
    (hws : ∀ i < ws.length, ws.getD i 0#32 = msgWord M (t + i)) :
    roundsList t ws st = roundsRange M t ws.length st := by
  induction ws generalizing t st with
  | nil => rfl
  | cons w rest ih =>
    simp only [roundsList, roundsRange, List.length_cons]
    have hw : w = msgWord M t := by
      have h0 := hws 0 (Nat.zero_lt_succ _)
      simpa [List.getD] using h0
    rw [hw]
    refine ih (t + 1) (round st (K t) (msgWord M t)) fun i hi => ?_
    have hi' := hws (i + 1) (Nat.succ_lt_succ hi)
    simpa [List.getD, Nat.add_assoc, Nat.add_comm 1 i] using hi'

theorem roundsRange_add (M : List Word) (t n1 n2 : Nat) (st : State) :
    roundsRange M t (n1 + n2) st = roundsRange M (t + n1) n2 (roundsRange M t n1 st) := by
  induction n1 generalizing t st with
  | zero => simp [roundsRange]
  | succ k ih =>
    have hsucc : (k + 1) + n2 = (k + n2) + 1 := by omega
    rw [hsucc, roundsRange, roundsRange, ih (t + 1) (round st (K t) (msgWord M t))]
    have ht : t + 1 + k = t + (k + 1) := by omega
    rw [ht]

/-- FIPS 180-4 §6.2.2 SHA-256 compression function over 16 big-endian 32-bit block words. -/
def compress (st : State) (M : List Word) : State :=
  (roundsList 0 (msgSchedule M) st).add st

theorem compress_eq_roundsRange (st : State) {M : List Word} (hM : M.length = 16) :
    compress st M = (roundsRange M 0 64 st).add st := by
  unfold compress
  rw [roundsList_eq_roundsRange (M := M) (msgSchedule M) 0 st (fun i hi => by
    rw [msgSchedule_length hM] at hi
    simpa using msgSchedule_getD_eq_msgWord hM i hi), msgSchedule_length hM]

/-- FIPS 180-4 SHA-256 compression over a 64-byte big-endian message block. -/
def compressBytes (st : State) (blk : List UInt8) : State :=
  compress st (beBytesToWords blk)

/-! ## FIPS 180-4 §5.1.1 Padding & Full Multi-Block SHA-256 Hash -/

/-- Big-endian 8-byte encoding of a 64-bit unsigned integer (for FIPS 180-4 bit length). -/
def u64ToBEBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat ((n / 2 ^ 56) % 256)
  , UInt8.ofNat ((n / 2 ^ 48) % 256)
  , UInt8.ofNat ((n / 2 ^ 40) % 256)
  , UInt8.ofNat ((n / 2 ^ 32) % 256)
  , UInt8.ofNat ((n / 2 ^ 24) % 256)
  , UInt8.ofNat ((n / 2 ^ 16) % 256)
  , UInt8.ofNat ((n / 2 ^ 8) % 256)
  , UInt8.ofNat (n % 256) ]

/-- FIPS 180-4 §5.1.1 SHA-256 message padding (multiple of 64 bytes). -/
def padMessage (msg : List UInt8) : List UInt8 :=
  let bitLen := msg.length * 8
  let rem := (msg.length + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ [0x80] ++ List.replicate zeroCount 0 ++ u64ToBEBytes bitLen

/-- Split a byte list into 64-byte blocks. -/
def chunkBlocks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | fuel + 1, bs =>
    if bs.length < 64 then []
    else bs.take 64 :: chunkBlocks fuel (bs.drop 64)

/-- Full FIPS 180-4 SHA-256 hash returning the final 8-word `State`. -/
def sha256 (msg : List UInt8) : State :=
  let padded := padMessage msg
  let blocks := chunkBlocks (padded.length / 64) padded
  blocks.foldl compressBytes H0

/-- Full FIPS 180-4 SHA-256 hash returning the 32-byte big-endian digest. -/
def sha256Digest (msg : List UInt8) : List UInt8 :=
  (sha256 msg).toBEBytes

/-! ## Official NIST FIPS 180-4 Test Vectors (Kernel-Verified by `decide`) -/

/-- NIST vector 1: `""` (empty string, 0 bytes). -/
def vecEmptyMsg : List UInt8 := []

def vecEmptyExpected : List UInt8 :=
  [ 0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14
  , 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24
  , 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c
  , 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55 ]

/-- NIST vector 2: `"abc"` (FIPS 180-4 Appendix B.1, 1 block). -/
def vecAbcMsg : List UInt8 := [0x61, 0x62, 0x63]

def vecAbcExpected : List UInt8 :=
  [ 0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea
  , 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23
  , 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c
  , 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad ]

/-- NIST vector 3: `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"` (2 blocks). -/
def vec448Msg : List UInt8 :=
  [ 0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65
  , 0x63, 0x64, 0x65, 0x66, 0x64, 0x65, 0x66, 0x67
  , 0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69
  , 0x67, 0x68, 0x69, 0x6a, 0x68, 0x69, 0x6a, 0x6b
  , 0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d
  , 0x6b, 0x6c, 0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f
  , 0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71 ]

def vec448Expected : List UInt8 :=
  [ 0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8
  , 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39
  , 0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67
  , 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1 ]

/-- Padded 64-byte block for NIST vector 1 (`""`). -/
def vecEmptyBlock0 : List UInt8 := padMessage vecEmptyMsg

/-- Padded 64-byte block for NIST vector 2 (`"abc"`). -/
def vecAbcBlock0 : List UInt8 := padMessage vecAbcMsg

/-- First 64-byte block of NIST vector 3 (448-bit 2-block message). -/
def vec448Block0 : List UInt8 := (padMessage vec448Msg).take 64

/-- Second 64-byte block of NIST vector 3 (448-bit 2-block message). -/
def vec448Block1 : List UInt8 := (padMessage vec448Msg).drop 64

private theorem roundsList_append (t : Nat) (ws1 ws2 : List Word) (st : State) :
    roundsList t (ws1 ++ ws2) st =
      roundsList (t + ws1.length) ws2 (roundsList t ws1 st) := by
  induction ws1 generalizing t st with
  | nil => simp [roundsList]
  | cons w rest ih =>
    simp only [List.cons_append, roundsList, List.length_cons, ih]
    rw [show t + 1 + rest.length = t + (rest.length + 1) by omega]

private theorem roundsList_chunk16 {t : Nat} {ws : List Word} {st s1 s2 s3 s4 : State}
    (hlen : ws.length = 64)
    (h1 : roundsList t (ws.take 16) st = s1)
    (h2 : roundsList (t + 16) ((ws.drop 16).take 16) s1 = s2)
    (h3 : roundsList (t + 32) ((ws.drop 32).take 16) s2 = s3)
    (h4 : roundsList (t + 48) (ws.drop 48) s3 = s4) :
    roundsList t ws st = s4 := by
  have hlen1 : (ws.take 16).length = 16 := List.length_take_of_le (by omega)
  have hlen2 : ((ws.drop 16).take 16).length = 16 := by simp [hlen]
  have hlen3 : ((ws.drop 32).take 16).length = 16 := by simp [hlen]
  rw [← List.take_append_drop 16 ws, roundsList_append, hlen1, h1]
  rw [← List.take_append_drop 16 (ws.drop 16), roundsList_append, hlen2,
    show t + 16 + 16 = t + 32 by omega, List.drop_drop, show 16 + 16 = 32 by rfl, h2]
  rw [← List.take_append_drop 16 (ws.drop 32), roundsList_append, hlen3,
    show t + 32 + 16 = t + 48 by omega, List.drop_drop, show 32 + 16 = 48 by rfl, h3, h4]

private theorem compressBytes_eq_of_chunks {st out s1 s2 s3 s4 : State} {blk : List UInt8}
    {ws : List Word}
    (hws : msgSchedule (beBytesToWords blk) = ws) (hlen : ws.length = 64)
    (h1 : roundsList 0 (ws.take 16) st = s1)
    (h2 : roundsList 16 ((ws.drop 16).take 16) s1 = s2)
    (h3 : roundsList 32 ((ws.drop 32).take 16) s2 = s3)
    (h4 : roundsList 48 (ws.drop 48) s3 = s4)
    (hadd : s4.add st = out) :
    compressBytes st blk = out := by
  unfold compressBytes compress
  rw [hws, roundsList_chunk16 hlen h1 h2 h3 h4, hadd]

private theorem vecEmpty_compress_state :
    compressBytes H0 vecEmptyBlock0 =
      ⟨0xe3b0c442#32, 0x98fc1c14#32, 0x9afbf4c8#32, 0x996fb924#32,
       0x27ae41e4#32, 0x649b934c#32, 0xa495991b#32, 0x7852b855#32⟩ := by
  have hws : msgSchedule (beBytesToWords vecEmptyBlock0) =
      [0x80000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x80000000#32, 0x00000000#32, 0x00205000#32, 0x00000000#32,
       0x22000800#32, 0x00000000#32, 0x05089542#32, 0x80000000#32,
       0x58080000#32, 0x0040a000#32, 0x00162505#32, 0x66001800#32,
       0xd6222580#32, 0x14225508#32, 0xd645f95c#32, 0xc9282000#32,
       0xc3f10094#32, 0x284ca766#32, 0x06886dc6#32, 0xa37bf116#32,
       0x717cbe96#32, 0xfec2d74a#32, 0xa7b67f00#32, 0x811596a2#32,
       0x98a6e768#32, 0x03b20c82#32, 0x5d1da7c9#32, 0xb156b935#32,
       0xc3ddca11#32, 0x249c107f#32, 0xc48d24ef#32, 0x5de54c30#32,
       0xdefece65#32, 0x2ca1480d#32, 0x3c15332c#32, 0x01cec9ad#32,
       0x160cccd0#32, 0x0bacda98#32, 0x361b8fe0#32, 0xd2320ba6#32,
       0x029b7007#32, 0x7546587c#32, 0x07f54f39#32, 0xf808ddc3#32,
       0xdcca7608#32, 0x5e427188#32, 0x44bcec5d#32, 0x3b5ec49b#32] := by decide
  exact compressBytes_eq_of_chunks hws rfl
    (s1 := ⟨0xb40085b5#32, 0xb88afddb#32, 0x45c013a7#32, 0x2102d2cd#32,
            0x5cb8e863#32, 0x1ccfac39#32, 0x2b427296#32, 0xcdfdfe52#32⟩)
    (s2 := ⟨0x11e7025f#32, 0xa0bb0cdf#32, 0x72d3a00d#32, 0x64bc9e1c#32,
            0xbbd7846c#32, 0x564a6626#32, 0xb04ab22d#32, 0x95696b75#32⟩)
    (s3 := ⟨0x365a34cd#32, 0x54982d6c#32, 0x32fa442b#32, 0xa40972d4#32,
            0xcbb3f8eb#32, 0x8a6a82b2#32, 0xd285c679#32, 0xaa2c1810#32⟩)
    (s4 := ⟨0x79a6dddb#32, 0xdd946d8f#32, 0x5e8d0156#32, 0xf41fc3ea#32,
            0xd69fef65#32, 0xc9962ac0#32, 0x8511bf70#32, 0x1c71eb3c#32⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nist_vector_empty_compress :
    (compressBytes H0 vecEmptyBlock0).toBEBytes = vecEmptyExpected := by
  rw [vecEmpty_compress_state]; decide

theorem nist_vector_empty : sha256Digest vecEmptyMsg = vecEmptyExpected := by
  have hblk : chunkBlocks ((padMessage vecEmptyMsg).length / 64) (padMessage vecEmptyMsg) =
      [vecEmptyBlock0] := by decide
  simp only [sha256Digest, sha256, hblk, List.foldl_cons, List.foldl_nil]
  exact nist_vector_empty_compress

private theorem vecAbc_compress_state :
    compressBytes H0 vecAbcBlock0 =
      ⟨0xba7816bf#32, 0x8f01cfea#32, 0x414140de#32, 0x5dae2223#32,
       0xb00361a3#32, 0x96177a9c#32, 0xb410ff61#32, 0xf20015ad#32⟩ := by
  have hws : msgSchedule (beBytesToWords vecAbcBlock0) =
      [0x61626380#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000018#32,
       0x61626380#32, 0x000f0000#32, 0x7da86405#32, 0x600003c6#32,
       0x3e9d7b78#32, 0x0183fc00#32, 0x12dcbfdb#32, 0xe2e2c38e#32,
       0xc8215c1a#32, 0xb73679a2#32, 0xe5bc3909#32, 0x32663c5b#32,
       0x9d209d67#32, 0xec8726cb#32, 0x702138a4#32, 0xd3b7973b#32,
       0x93f5997f#32, 0x3b68ba73#32, 0xaff4ffc1#32, 0xf10a5c62#32,
       0x0a8b3996#32, 0x72af830a#32, 0x9409e33e#32, 0x24641522#32,
       0x9f47bf94#32, 0xf0a64f5a#32, 0x3e246a79#32, 0x27333ba3#32,
       0x0c4763f2#32, 0x840abf27#32, 0x7a290d5d#32, 0x065c43da#32,
       0xfb3e89cb#32, 0xcc7617db#32, 0xb9e66c34#32, 0xa9993667#32,
       0x84badedd#32, 0xc21462bc#32, 0x1487472c#32, 0xb20f7a99#32,
       0xef57b9cd#32, 0xebe6b238#32, 0x9fe3095e#32, 0x78bc8d4b#32,
       0xa43fcf15#32, 0x668b2ff8#32, 0xeeaba2cc#32, 0x12b1edeb#32] := by decide
  exact compressBytes_eq_of_chunks hws rfl
    (s1 := ⟨0xb0fa238e#32, 0xc0645fde#32, 0xd932eb16#32, 0x87912990#32,
            0x07590dcd#32, 0x0b92f20c#32, 0x745a48de#32, 0x1e578218#32⟩)
    (s2 := ⟨0x73b33bf5#32, 0xea992a22#32, 0xa0060b30#32, 0x363482c9#32,
            0xba591112#32, 0x0109ab3a#32, 0xade79437#32, 0x6112a3b7#32⟩)
    (s3 := ⟨0x4172328d#32, 0xa14c14b0#32, 0x72ab4b91#32, 0x26628815#32,
            0xfecf0bc6#32, 0xd57b94a9#32, 0xb7755da1#32, 0xa80f11f0#32⟩)
    (s4 := ⟨0x506e3058#32, 0xd39a2165#32, 0x04d24d6c#32, 0xb85e2ce9#32,
            0x5ef50f24#32, 0xfb121210#32, 0x948d25b6#32, 0x961f4894#32⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nist_vector_abc_compress :
    (compressBytes H0 vecAbcBlock0).toBEBytes = vecAbcExpected := by
  rw [vecAbc_compress_state]; decide

theorem nist_vector_abc : sha256Digest vecAbcMsg = vecAbcExpected := by
  have hblk : chunkBlocks ((padMessage vecAbcMsg).length / 64) (padMessage vecAbcMsg) =
      [vecAbcBlock0] := by decide
  simp only [sha256Digest, sha256, hblk, List.foldl_cons, List.foldl_nil]
  exact nist_vector_abc_compress

private theorem vec448_block0_state :
    compressBytes H0 vec448Block0 =
      ⟨0x85e655d6#32, 0x417a1795#32, 0x3363376a#32, 0x624cde5c#32,
       0x76e09589#32, 0xcac5f811#32, 0xcc4b32c1#32, 0xf20e533a#32⟩ := by
  have hws : msgSchedule (beBytesToWords vec448Block0) =
      [0x61626364#32, 0x62636465#32, 0x63646566#32, 0x64656667#32,
       0x65666768#32, 0x66676869#32, 0x6768696a#32, 0x68696a6b#32,
       0x696a6b6c#32, 0x6a6b6c6d#32, 0x6b6c6d6e#32, 0x6c6d6e6f#32,
       0x6d6e6f70#32, 0x6e6f7071#32, 0x80000000#32, 0x00000000#32,
       0xeb8012ad#32, 0xa7c3ae92#32, 0x76e93ba2#32, 0xba42e743#32,
       0x92a92204#32, 0xd847e75e#32, 0x9e160036#32, 0xb280a7cb#32,
       0xddeb1516#32, 0xf36586f4#32, 0x969cd048#32, 0xe959d99d#32,
       0x6accc0ec#32, 0xf54cb098#32, 0x2af1b2da#32, 0xee59c4c9#32,
       0xa835e16a#32, 0x1dff4429#32, 0xd6e15959#32, 0xc397cd6e#32,
       0x6f1801ca#32, 0x21574205#32, 0x35ff7a84#32, 0x9743ee78#32,
       0xe44183e7#32, 0x0d09f00d#32, 0x9c89af54#32, 0x042d5bef#32,
       0x71f134d0#32, 0x0f94f463#32, 0x7e49dc63#32, 0x6f65c997#32,
       0x0b706583#32, 0x179312ca#32, 0x503054e9#32, 0xba125c39#32,
       0x7e9392c9#32, 0xd5cbaa1e#32, 0x78e0585d#32, 0xf6e7611c#32,
       0x8ac830ce#32, 0x8b47a303#32, 0xfd6e627f#32, 0x8c6e2c6a#32,
       0x4001adf1#32, 0x1a3dd097#32, 0xa9df6f62#32, 0x6aa60a39#32] := by decide
  exact compressBytes_eq_of_chunks hws rfl
    (s1 := ⟨0xc3486194#32, 0xdd16cbb3#32, 0xd68e6457#32, 0x101a4861#32,
            0x1496a54f#32, 0x9162aded#32, 0x9243f8af#32, 0x839a0fc9#32⟩)
    (s2 := ⟨0x5581ab07#32, 0xeb43f3ed#32, 0xdf7151a0#32, 0x74bcf468#32,
            0xdf980085#32, 0x0635d880#32, 0x7629c961#32, 0x72abaecd#32⟩)
    (s3 := ⟨0x13d82741#32, 0x165be9cd#32, 0x18f0d19d#32, 0xde71e2f2#32,
            0xa7802a4d#32, 0xa483f080#32, 0x6b88472c#32, 0xff61c636#32⟩)
    (s4 := ⟨0x1bdc6f6f#32, 0x86126910#32, 0xf6f443f8#32, 0xbcfce922#32,
            0x25d2430a#32, 0x2fc08f85#32, 0xacc75916#32, 0x962d8621#32⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem vec448_block1_state :
    compressBytes (compressBytes H0 vec448Block0) vec448Block1 =
      ⟨0x248d6a61#32, 0xd20638b8#32, 0xe5c02693#32, 0x0c3e6039#32,
       0xa33ce459#32, 0x64ff2167#32, 0xf6ecedd4#32, 0x19db06c1#32⟩ := by
  rw [vec448_block0_state]
  have hws : msgSchedule (beBytesToWords vec448Block1) =
      [0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x000001c0#32,
       0x00000000#32, 0x00d80000#32, 0x00000000#32, 0x00003677#32,
       0x00000000#32, 0x1df5600d#32, 0x000001c0#32, 0x1c00501c#32,
       0x01b00000#32, 0x220a8d94#32, 0x0000a365#32, 0x177017e7#32,
       0x63d38035#32, 0x090ab713#32, 0x4c7539ca#32, 0x0f19a8c9#32,
       0x5df4b0c4#32, 0xe257036a#32, 0xc97bb6f1#32, 0xc5b46f4d#32,
       0xf8253c4e#32, 0xa558d189#32, 0x78696285#32, 0xed07117f#32,
       0x107358f6#32, 0x390ae496#32, 0x565010a2#32, 0xc51d7d44#32,
       0x9e74c972#32, 0x6614b561#32, 0x30fc129d#32, 0x9ac684a8#32,
       0x2b658dbd#32, 0xe290f793#32, 0x9eebb24c#32, 0x9713b5de#32,
       0x41061ab7#32, 0xe022e23b#32, 0x0772079e#32, 0x7de22d9c#32,
       0xc8b83778#32, 0x75a79849#32, 0xd93dbddb#32, 0x0a036c9d#32,
       0xcb4f6ac6#32, 0x823f97e2#32, 0xea2f2a7a#32, 0xb9018b52#32] := by decide
  exact compressBytes_eq_of_chunks hws rfl
    (s1 := ⟨0x16a8cc79#32, 0x0cea5cbc#32, 0xd74080fa#32, 0x35ee996d#32,
            0x0fcb1f6f#32, 0x60356548#32, 0x68aa893f#32, 0x5c24e2a2#32⟩)
    (s2 := ⟨0xb0eab1c5#32, 0x02ef3a5f#32, 0x1cfa5eb0#32, 0xd958b529#32,
            0xf6d93952#32, 0x5da10665#32, 0x6c49db9f#32, 0xc2fa99b1#32⟩)
    (s3 := ⟨0xd7354d5b#32, 0x0b3303a7#32, 0x104a7db4#32, 0x0f154e11#32,
            0xaad55b6b#32, 0xbbe1c39a#32, 0x5348e8f6#32, 0x6f9517cb#32⟩)
    (s4 := ⟨0x9ea7148b#32, 0x908c2123#32, 0xb25cef29#32, 0xa9f181dd#32,
            0x2c5c4ed0#32, 0x9a392956#32, 0x2aa1bb13#32, 0x27ccb387#32⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nist_vector_448_compress :
    (compressBytes (compressBytes H0 vec448Block0) vec448Block1).toBEBytes =
      vec448Expected := by
  rw [vec448_block1_state]; decide

theorem nist_vector_448 : sha256Digest vec448Msg = vec448Expected := by
  have hlen : (padMessage vec448Msg).length = 128 := by simp [padMessage, u64ToBEBytes, vec448Msg]
  have hlen1 : ((padMessage vec448Msg).drop 64).length = 64 := by simp [hlen]
  have hblk : chunkBlocks ((padMessage vec448Msg).length / 64) (padMessage vec448Msg) =
      [vec448Block0, vec448Block1] := by
    rw [hlen]
    simp only [show 128 / 64 = 2 from rfl, chunkBlocks, hlen, show ¬ (128 < 64) by decide,
      ↓reduceIte, hlen1, show ¬ (64 < 64) by decide]
    exact congrArg (vec448Block0 :: ·) (congrArg (· :: []) (List.take_of_length_le (by omega)))
  simp only [sha256Digest, sha256, hblk, List.foldl_cons, List.foldl_nil]
  exact nist_vector_448_compress

end LeanQbe.T.Examples.Crypto.Sha256
