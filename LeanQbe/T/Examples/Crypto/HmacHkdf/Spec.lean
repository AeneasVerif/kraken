/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha256.Spec
meta import LeanQbe.T.Examples.Crypto.Sha256.Spec

/-!
# Pure Mathematical Specification: FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256, & RFC 5869 HKDF

Self-contained (`Init`-only, `0` IR/compiler/ISA imports, `<= std3`) reference specifications,
streaming equivalence theorems, and official RFC 4231 / RFC 5869 test vectors:
- FIPS 180-4 SHA-256 (`compress`, `compressBytes`, `padMessage`, `sha256`, `sha256Digest`),
  optimized `Ch`/`Maj` identities, 16-word rolling-ring schedule equivalence, and arbitrary-chunk
  streaming state/tail decomposition (`sha256Chain`, `sha256Tail`).
- RFC 2104 HMAC-SHA256 (`hmacNormalizeKey`, `xorPad`, `hmacSha256`, `hmacSha256Verify`).
- RFC 5869 HKDF-SHA256 Extract (`hkdfExtract`, `hkdfExtract_eq_hmacSha256`), Expand
  (`hkdfExpandBlocks`, `hkdfExpand`, forward loop decomposition), and one-shot `hkdfSha256`.
- Kernel-verified (`decide`) canonical RFC 4231 (`TC1`, `TC6`) and RFC 5869 (`Case 1`, `Case 3`)
  vector theorems (complementing the kernel-verified NIST FIPS 180-4 SHA-256 vectors in
  `Sha256.Spec`), plus `#guard` regression checks across NIST FIPS 180-4, RFC 4231
  (`TC2..TC5`, `TC7`), and RFC 5869 (`Case 2`) vectors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.HmacHkdf

@[expose] public section

export LeanQbe.T.Examples.Crypto.Sha256 (
  Word State State.mk State.h0 State.h1 State.h2 State.h3 State.h4 State.h5 State.h6 State.h7
  State.toWords State.ofWords State.add
  wordToBEBytes wordToLEBytes beBytesToWord leBytesToWord bswap32
  beBytesToWords leBytesToWords State.toBEBytes State.toLEBytes State.ofLEBytes
  bswap32_le_eq_be beBytesToWords_eq_map_bswap32 leBytesToWords_length beBytesToWords_length
  State.toLEBytes_length State.toBEBytes_length
  H0 KList K KList_length
  Ch Maj Sigma0 Sigma1 sigma0 sigma1 Ch_eq_opt Maj_eq_opt
  schedStep msgWord expandRev msgSchedule expandRev_length msgSchedule_length
  msgSchedule_getD_eq_msgWord
  round roundsRange roundsList roundsList_eq_roundsRange roundsRange_add
  compress compress_eq_roundsRange compressBytes
  u64ToBEBytes padMessage chunkBlocks sha256 sha256Digest
)

/-! ## 1. Constants, Endian Byte Lemmas, & Streaming SHA-256 Decomposition -/

/-- SHA-256 block size in bytes (`B = 64`). -/
def sha256BlockBytes : Nat := 64

/-- SHA-256 digest size in bytes (`HashLen = 32`). -/
def sha256DigestBytes : Nat := 32

/-- RFC 5869 §2.3 maximum HKDF-SHA256 output keying material length (`255 * 32 = 8160` bytes). -/
def hkdfMaxOkmBytes : Nat := 255 * 32

/-- Upper bound on single-call byte slice lengths (`2^60` B, guaranteeing `8 * total < 2^64`). -/
def maxMsgBytes : Nat := 2 ^ 60

theorem wordToLEBytes_bswap32 (w : Word) :
    wordToLEBytes (bswap32 w) = wordToBEBytes w := by
  have h256 : (0 : Nat) < 256 := by decide
  let b0 := w.toNat % 256
  let q1 := w.toNat / 256
  let b1 := q1 % 256
  let q2 := w.toNat / 65536
  let b2 := q2 % 256
  let b3 := (w.toNat / 16777216) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ h256
  have hb1 : b1 < 256 := Nat.mod_lt _ h256
  have hb2 : b2 < 256 := Nat.mod_lt _ h256
  have hb3 : b3 < 256 := Nat.mod_lt _ h256
  let m := b0 * 16777216 + b1 * 65536 + b2 * 256 + b3
  have hba : ∀ x y : Nat, x < 256 → y < 256 → x * 256 + y < 65536 := fun x y hx hy =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hy _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 256 hx)
  have hm1 : b0 * 256 + b1 < 65536 := hba b0 b1 hb0 hb1
  have hm2 : b2 * 256 + b3 < 65536 := hba b2 b3 hb2 hb3
  have hm : m < 2 ^ 32 := by
    have heq : m = (b0 * 256 + b1) * 65536 + (b2 * 256 + b3) := by
      dsimp only [m]
      rw [Nat.add_mul, Nat.mul_assoc b0 256 65536, Nat.add_assoc]
    rw [heq]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm2 _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 65536 hm1)
  have md1 : m / 256 = b0 * 65536 + b1 * 256 + b2 := by
    have heq : m = b3 + 256 * (b0 * 65536 + b1 * 256 + b2) := by
      dsimp only [m]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm 256 (b0 * 65536), Nat.mul_assoc b0 65536 256,
        Nat.mul_comm 256 (b1 * 256), Nat.mul_assoc b1 256 256, Nat.mul_comm 256 b2, Nat.add_comm]
    rw [heq, Nat.add_mul_div_left _ _ h256, Nat.div_eq_of_lt hb3, Nat.zero_add]
  have md2 : m / 65536 = b0 * 256 + b1 := by
    have heq : m = (b2 * 256 + b3) + 65536 * (b0 * 256 + b1) := by
      dsimp only [m]
      rw [Nat.mul_comm 65536, Nat.add_mul, Nat.mul_assoc b0 256 65536,
        show (256 : Nat) * 65536 = 16777216 from rfl, Nat.add_assoc (b0 * 16777216 + _),
        Nat.add_comm]
    rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 65536), Nat.div_eq_of_lt hm2, Nat.zero_add]
  have hm3 : b1 * 65536 + b2 * 256 + b3 < 16777216 := by
    rw [Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm2 _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 65536 hb1)
  have md3 : m / 16777216 = b0 := by
    have heq : m = (b1 * 65536 + b2 * 256 + b3) + 16777216 * b0 := by
      dsimp only [m]
      rw [Nat.mul_comm 16777216 b0, Nat.add_assoc (b0 * _), Nat.add_assoc (b0 * _), Nat.add_comm]
    rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 16777216),
      Nat.div_eq_of_lt hm3, Nat.zero_add]
  dsimp only [wordToLEBytes, wordToBEBytes, bswap32, beBytesToWord]
  rw [BitVec.toNat_ofNat,
      show (UInt8.ofNat b0).toNat = b0 from Nat.mod_eq_of_lt hb0,
      show (UInt8.ofNat b1).toNat = b1 from Nat.mod_eq_of_lt hb1,
      show (UInt8.ofNat b2).toNat = b2 from Nat.mod_eq_of_lt hb2,
      show (UInt8.ofNat b3).toNat = b3 from Nat.mod_eq_of_lt hb3]
  change [UInt8.ofNat (m % 2 ^ 32 % 256), UInt8.ofNat (m % 2 ^ 32 / 256 % 256),
          UInt8.ofNat (m % 2 ^ 32 / 65536 % 256), UInt8.ofNat (m % 2 ^ 32 / 16777216 % 256)] =
         [UInt8.ofNat b3, UInt8.ofNat b2, UInt8.ofNat b1, UInt8.ofNat b0]
  rw [Nat.mod_eq_of_lt hm]
  simp only [List.cons.injEq, and_true]
  refine ⟨congrArg UInt8.ofNat (by
      have heq : m = b3 + 256 * (b0 * 65536 + b1 * 256 + b2) := by
        dsimp only [m]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm 256 (b0 * 65536), Nat.mul_assoc b0 65536 256,
          Nat.mul_comm 256 (b1 * 256), Nat.mul_assoc b1 256 256, Nat.mul_comm 256 b2, Nat.add_comm]
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb3]),
    congrArg UInt8.ofNat (by
      rw [md1]
      have heq : b0 * 65536 + b1 * 256 + b2 = b2 + 256 * (b0 * 256 + b1) := by
        rw [Nat.mul_add, Nat.mul_comm 256 (b0 * 256), Nat.mul_assoc b0 256 256,
          Nat.mul_comm 256 b1, Nat.add_comm]
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb2]),
    congrArg UInt8.ofNat (by
      rw [md2, Nat.add_comm, Nat.mul_comm b0 256, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]),
    congrArg UInt8.ofNat (by rw [md3, Nat.mod_eq_of_lt hb0])⟩

theorem state_map_bswap32_toLEBytes (s : State) :
    (s.toWords.map bswap32).flatMap wordToLEBytes = s.toBEBytes := by
  rcases s with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp only [State.toBEBytes, State.toWords, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, wordToLEBytes_bswap32]

theorem State.toWords_length (s : State) : s.toWords.length = 8 := rfl

theorem u64ToBEBytes_length (n : Nat) : (u64ToBEBytes n).length = 8 := rfl

theorem sha256Digest_length (msg : List UInt8) : (sha256Digest msg).length = 32 :=
  State.toBEBytes_length _

/-- Stream `n` contiguous 64-byte blocks from `bs` starting at chaining state `st`. -/
def compressBlocks : Nat → State → List UInt8 → State
  | 0, st, _ => st
  | n + 1, st, bs => compressBlocks n (compressBytes st (bs.take 64)) (bs.drop 64)

theorem chunkBlocks_foldl_eq (n : Nat) (st : State) (bs : List UInt8)
    (hlen : 64 * n ≤ bs.length) :
    (chunkBlocks n bs).foldl compressBytes st = compressBlocks n st bs := by
  induction n generalizing st bs with
  | zero => rfl
  | succ k ih =>
    have h64 : 64 ≤ bs.length :=
      Nat.le_trans (Nat.le_mul_of_pos_right 64 (Nat.succ_pos k)) hlen
    have hlt : ¬ bs.length < 64 := Nat.not_lt_of_ge h64
    simp only [chunkBlocks, hlt, ↓reduceIte, List.foldl_cons, compressBlocks]
    exact ih _ (bs.drop 64) (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.mul_succ 64 k ▸ hlen))

theorem compressBlocks_take_prefix (n : Nat) (st : State) (bs : List UInt8)
    (hlen : 64 * n ≤ bs.length) :
    compressBlocks n st (bs.take (64 * n)) = compressBlocks n st bs := by
  induction n generalizing st bs with
  | zero => rfl
  | succ k ih =>
    simp only [compressBlocks]
    have htake64 : (bs.take (64 * (k + 1))).take 64 = bs.take 64 := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_mul_of_pos_right 64 (Nat.succ_pos k))]
    have hdrop64 : (bs.take (64 * (k + 1))).drop 64 = (bs.drop 64).take (64 * k) := by
      rw [List.drop_take, show 64 * (k + 1) - 64 = 64 * k by
        rw [Nat.mul_succ, Nat.add_sub_cancel]]
    rw [htake64, hdrop64]
    exact ih _ (bs.drop 64) (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.mul_succ 64 k ▸ hlen))

theorem compressBlocks_append (m n : Nat) (st : State) (xs ys : List UInt8)
    (hxs : xs.length = 64 * m) :
    compressBlocks (m + n) st (xs ++ ys) =
      compressBlocks n (compressBlocks m st xs) ys := by
  induction m generalizing st xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hxs
    subst hnil; simp [compressBlocks]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [compressBlocks]
    have h64 : 64 ≤ xs.length :=
      hxs ▸ Nat.le_mul_of_pos_right 64 (Nat.succ_pos k)
    have htk : (xs ++ ys).take 64 = xs.take 64 := by
      rw [List.take_append_of_le_length h64]
    have hdp : (xs ++ ys).drop 64 = xs.drop 64 ++ ys := by
      rw [List.drop_append_of_le_length h64]
    rw [htk, hdp]
    exact ih _ (xs.drop 64) (by rw [List.length_drop, hxs, Nat.mul_succ, Nat.add_sub_cancel])

/-- Chaining state of `acc` after compressing all `acc.length / 64` full blocks. -/
def sha256Chain (acc : List UInt8) : State :=
  compressBlocks (acc.length / 64) H0 acc

/-- Buffered `< 64`-byte tail of `acc`. -/
def sha256Tail (acc : List UInt8) : List UInt8 :=
  acc.drop (64 * (acc.length / 64))

theorem sha256Tail_length (acc : List UInt8) :
    (sha256Tail acc).length = acc.length % 64 := by
  dsimp only [sha256Tail]; rw [List.length_drop]
  exact Nat.sub_eq_of_eq_add' (Nat.div_add_mod acc.length 64).symm

theorem sha256_split_chain_tail (acc : List UInt8) :
    acc.take (64 * (acc.length / 64)) ++ sha256Tail acc = acc :=
  List.take_append_drop _ _

/-- Streaming update when `acc` is block-aligned (`acc.length % 64 = 0`): appending `bs`
compresses `bs.length / 64` full blocks from `bs` and buffers `bs.drop (64 * (bs.length / 64))`. -/
theorem sha256Chain_append_aligned (acc bs : List UInt8) (hal : acc.length % 64 = 0) :
    sha256Chain (acc ++ bs) = compressBlocks (bs.length / 64) (sha256Chain acc) bs ∧
    sha256Tail (acc ++ bs) = bs.drop (64 * (bs.length / 64)) := by
  let p := acc.length / 64
  let q := bs.length / 64
  have hp : acc.length = 64 * p := by
    have h := Nat.div_add_mod acc.length 64; rw [hal, Nat.add_zero] at h; exact h.symm
  have hdiv : (acc ++ bs).length / 64 = p + q := by
    rw [List.length_append, hp, Nat.mul_add_div (by decide : 0 < 64)]
  refine ⟨?_, ?_⟩
  · dsimp only [sha256Chain]
    rw [hdiv, compressBlocks_append p q H0 acc bs hp]
  · dsimp only [sha256Tail]
    rw [hdiv, show 64 * (p + q) = acc.length + 64 * q by rw [Nat.mul_add, hp],
      List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left]

/-- Streaming update when `r + bs.length < 64` (`r = acc.length % 64`): chaining state is
unchanged and `bs` is appended directly onto `sha256Tail acc`. -/
theorem sha256Chain_append_short (acc bs : List UInt8)
    (hshort : acc.length % 64 + bs.length < 64) :
    sha256Chain (acc ++ bs) = sha256Chain acc ∧
    sha256Tail (acc ++ bs) = sha256Tail acc ++ bs := by
  let p := acc.length / 64
  have hdiv : (acc ++ bs).length / 64 = p := by
    rw [List.length_append, ← Nat.div_add_mod acc.length 64, Nat.add_assoc,
      Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt hshort, Nat.add_zero]
  have hle : 64 * p ≤ acc.length := Nat.mul_div_le _ 64
  refine ⟨?_, ?_⟩
  · dsimp only [sha256Chain]
    rw [hdiv, ← compressBlocks_take_prefix p H0 (acc ++ bs)
        (by rw [List.length_append]; exact Nat.le_trans hle (Nat.le_add_right _ _)),
      List.take_append_of_le_length hle, compressBlocks_take_prefix p H0 acc hle]
  · dsimp only [sha256Tail]
    rw [hdiv, List.drop_append_of_le_length hle]

/-- Completing a partial buffer (`r = acc.length % 64`, `need = 64 - r ≤ bs.length`)
produces a block-aligned accumulator `acc ++ bs.take need` with empty tail. -/
theorem sha256Chain_fill_partial (acc bs : List UInt8)
    (hge : 64 - acc.length % 64 ≤ bs.length) :
    let need := 64 - acc.length % 64
    let acc1 := acc ++ bs.take need
    acc1.length % 64 = 0 ∧
    sha256Chain acc1 = compressBytes (sha256Chain acc) (sha256Tail acc ++ bs.take need) ∧
    acc ++ bs = acc1 ++ bs.drop need := by
  intro need acc1
  let p := acc.length / 64
  have hrLe : acc.length % 64 ≤ 64 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  have htkLen : (bs.take need).length = need := List.length_take_of_le hge
  have hacc1Len : acc1.length = 64 * (p + 1) := by
    dsimp only [acc1, need]
    rw [List.length_append, htkLen, ← Nat.div_add_mod acc.length 64, Nat.add_assoc,
      Nat.add_sub_of_le hrLe, ← Nat.mul_succ]
  have hdiv1 : acc1.length / 64 = p + 1 := by
    rw [hacc1Len, Nat.mul_div_cancel_left _ (by decide)]
  have hsplit : acc1 = acc.take (64 * p) ++ (sha256Tail acc ++ bs.take need) := by
    dsimp only [acc1, sha256Tail]
    rw [← List.append_assoc, List.take_append_drop]
  have hpfxLen : (acc.take (64 * p)).length = 64 * p :=
    List.length_take_of_le (Nat.mul_div_le _ 64)
  have hblkLen : (sha256Tail acc ++ bs.take need).length = 64 := by
    rw [List.length_append, sha256Tail_length, htkLen]; exact Nat.add_sub_of_le hrLe
  refine ⟨by rw [hacc1Len, Nat.mul_mod_right], ?_, ?_⟩
  · dsimp only [sha256Chain]
    rw [hdiv1, hsplit, compressBlocks_append p 1 H0 _ _ hpfxLen,
      compressBlocks_take_prefix p H0 acc (Nat.mul_div_le _ 64)]
    dsimp only [compressBlocks]
    rw [List.take_of_length_le (by rw [hblkLen]; exact Nat.le_refl 64)]
  · dsimp only [acc1]
    rw [List.append_assoc, List.take_append_drop]

theorem rep_add_u8 (a b : Nat) (x : UInt8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Padding zero-byte count identity across `< 56` (1-block) and `56 ≤ r < 64` (2-block) cases. -/
theorem padMessage_zeroCount (msg : List UInt8) :
    let r := msg.length % 64
    let rem := (msg.length + 1) % 64
    (if rem ≤ 56 then 56 - rem else 120 - rem) =
      if r < 56 then 55 - r else (63 - r) + 56 := by
  intro r rem
  have hr64 : r < 64 := Nat.mod_lt _ (by decide)
  by_cases h56 : r < 56
  · have hrem : rem = r + 1 := by
      dsimp only [r, rem]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by decide : 1 < 64),
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ h56) (by decide))]
    simp only [h56, ↓reduceIte, hrem, show r + 1 ≤ 56 from h56]
    rw [show (56 : Nat) = 55 + 1 from rfl, Nat.add_sub_add_right]
  · by_cases h63 : r < 63
    · have hrem : rem = r + 1 := by
        dsimp only [r, rem]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by decide : 1 < 64),
          Nat.mod_eq_of_lt (Nat.succ_lt_succ h63)]
      have hgt : ¬ (r + 1 ≤ 56) := Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt h56))
      simp only [h56, ↓reduceIte, hrem, hgt]
      rw [show (120 : Nat) = 56 + 64 from rfl,
        Nat.add_sub_assoc (Nat.le_of_lt (Nat.succ_lt_succ h63)),
        show 64 - (r + 1) = 63 - r from Nat.add_sub_add_right 63 1 r, Nat.add_comm]
    · have hr63 : r = 63 := Nat.le_antisymm (Nat.le_of_lt_succ hr64) (Nat.le_of_not_lt h63)
      have hrem0 : rem = 0 := by
        dsimp only [rem]; rw [Nat.add_mod]; change (r + 1 % 64) % 64 = 0; rw [hr63]
      simp [hr63, hrem0]

/-- Fundamental streaming finalization theorem: `sha256 acc` equals 1 or 2 final block compressions
from `(sha256Chain acc, sha256Tail acc, acc.length)`. -/
theorem sha256_eq_stream_final (acc : List UInt8) :
    let tail := sha256Tail acc
    let r := tail.length
    let lenBytes := u64ToBEBytes (acc.length * 8)
    sha256 acc =
      if r < 56 then
        compressBytes (sha256Chain acc) (tail ++ [0x80] ++ List.replicate (55 - r) 0 ++ lenBytes)
      else
        let st1 := compressBytes (sha256Chain acc) (tail ++ [0x80] ++ List.replicate (63 - r) 0)
        compressBytes st1 (List.replicate 56 0 ++ lenBytes) := by
  intro tail r lenBytes
  let p := acc.length / 64
  let pfx := acc.take (64 * p)
  have hpfxLen : pfx.length = 64 * p := List.length_take_of_le (Nat.mul_div_le _ 64)
  have hrEq : r = acc.length % 64 := sha256Tail_length acc
  have haccSplit : acc = pfx ++ tail := (List.take_append_drop (64 * p) acc).symm
  have hzc := padMessage_zeroCount acc
  dsimp only at hzc
  rw [← hrEq] at hzc
  have hpad0 : padMessage acc = acc ++ [0x80] ++
      List.replicate (if r < 56 then 55 - r else (63 - r) + 56) 0 ++ lenBytes := by
    dsimp only [padMessage, lenBytes]; rw [hzc]
  have hpad : padMessage acc = pfx ++ (tail ++ [0x80] ++
      List.replicate (if r < 56 then 55 - r else (63 - r) + 56) 0 ++ lenBytes) := by
    rw [hpad0, haccSplit]; simp only [List.append_assoc]
  have hchain : compressBlocks p H0 pfx = sha256Chain acc := by
    dsimp only [sha256Chain]
    exact compressBlocks_take_prefix p H0 acc (Nat.mul_div_le _ 64)
  dsimp only [sha256]
  by_cases h56 : r < 56
  · simp only [h56, ↓reduceIte] at hpad ⊢
    let finBlk := tail ++ [0x80] ++ List.replicate (55 - r) 0 ++ lenBytes
    have hfinLen : finBlk.length = 64 := by
      simp only [finBlk, lenBytes, List.length_append, List.length_singleton, List.length_replicate,
        u64ToBEBytes_length]
      change r + 1 + (55 - r) + 8 = 64
      rw [Nat.add_right_comm r 1 (55 - r), Nat.add_sub_of_le (Nat.le_of_lt_succ h56)]
    have hpadLen : (padMessage acc).length = 64 * (p + 1) := by
      rw [hpad, List.length_append, hpfxLen]; change 64 * p + finBlk.length = _
      rw [hfinLen, ← Nat.mul_succ]
    have hdiv : (padMessage acc).length / 64 = p + 1 := by
      rw [hpadLen, Nat.mul_div_cancel_left _ (by decide)]
    rw [chunkBlocks_foldl_eq _ H0 _ (Nat.mul_div_le _ 64), hdiv, hpad]
    change compressBlocks (p + 1) H0 (pfx ++ finBlk) = _
    rw [compressBlocks_append p 1 H0 pfx finBlk hpfxLen, hchain]
    dsimp only [compressBlocks]
    rw [List.take_of_length_le (by rw [hfinLen]; exact Nat.le_refl 64)]
  · simp only [h56, ↓reduceIte] at hpad ⊢
    let blk1 := tail ++ [0x80] ++ List.replicate (63 - r) 0
    let blk2 := List.replicate 56 0 ++ lenBytes
    have hrepSplit : List.replicate ((63 - r) + 56) (0 : UInt8) =
        List.replicate (63 - r) 0 ++ List.replicate 56 0 := rep_add_u8 _ _ _
    have hblk1Len : blk1.length = 64 := by
      simp only [blk1, List.length_append, List.length_singleton, List.length_replicate]
      change r + 1 + (63 - r) = 64
      rw [Nat.add_right_comm r 1 (63 - r),
        Nat.add_sub_of_le (Nat.le_of_lt_succ (hrEq ▸ Nat.mod_lt _ (by decide)))]
    have hblk2Len : blk2.length = 64 := by simp [blk2, lenBytes, u64ToBEBytes_length]
    have hpadEq : padMessage acc = pfx ++ (blk1 ++ blk2) := by
      rw [hpad, hrepSplit]; simp only [blk1, blk2, List.append_assoc]
    have hpadLen : (padMessage acc).length = 64 * (p + 2) := by
      rw [hpadEq, List.length_append, List.length_append, hpfxLen, hblk1Len, hblk2Len,
        Nat.mul_add]
    have hdiv : (padMessage acc).length / 64 = p + 2 := by
      rw [hpadLen, Nat.mul_div_cancel_left _ (by decide)]
    rw [chunkBlocks_foldl_eq _ H0 _ (Nat.mul_div_le _ 64), hdiv, hpadEq,
      compressBlocks_append p 2 H0 pfx (blk1 ++ blk2) hpfxLen, hchain,
      show (2 : Nat) = 1 + 1 from rfl,
      compressBlocks_append 1 1 _ blk1 blk2 hblk1Len]
    dsimp only [compressBlocks]
    rw [List.take_of_length_le (by rw [hblk1Len]; exact Nat.le_refl 64),
        List.take_of_length_le (by rw [hblk2Len]; exact Nat.le_refl 64)]

/-! ## 4. RFC 2104 HMAC-SHA256 & Constant-Time Tag Verification -/

/-- RFC 2104 key normalization to `B = 64` bytes: hash with SHA-256 if `> 64` bytes, then
zero-pad on the right to `64` bytes. -/
def hmacNormalizeKey (key : List UInt8) : List UInt8 :=
  let k' := if 64 < key.length then sha256Digest key else key
  k' ++ List.replicate (64 - k'.length) 0

theorem hmacNormalizeKey_length (key : List UInt8) :
    (hmacNormalizeKey key).length = 64 := by
  dsimp only [hmacNormalizeKey]
  split
  · simp [sha256Digest_length]
  · rename_i h
    rw [List.length_append, List.length_replicate, Nat.add_sub_of_le (Nat.le_of_not_lt h)]

/-- Pointwise XOR of every byte in `bs` with `padByte` (`0x36` for `ipad`, `0x5c` for `opad`). -/
def xorPad (bs : List UInt8) (padByte : UInt8) : List UInt8 :=
  bs.map (· ^^^ padByte)

theorem xorPad_length (bs : List UInt8) (padByte : UInt8) :
    (xorPad bs padByte).length = bs.length := List.length_map _

/-- RFC 2104 `HMAC-SHA256(key, msg)` returning the 32-byte authentication tag. -/
def hmacSha256 (key msg : List UInt8) : List UInt8 :=
  let k0 := hmacNormalizeKey key
  let ipad := xorPad k0 0x36
  let opad := xorPad k0 0x5c
  sha256Digest (opad ++ sha256Digest (ipad ++ msg))

theorem hmacSha256_length (key msg : List UInt8) :
    (hmacSha256 key msg).length = 32 := sha256Digest_length _

/-- RFC 2104 32-byte HMAC-SHA256 authentication check. -/
def hmacSha256Verify (tag key msg : List UInt8) : Bool :=
  decide (tag = hmacSha256 key msg)

/-! ## 5. RFC 5869 HKDF-SHA256 (`Extract` + `Expand` + One-Shot `HKDF`) -/

/-- RFC 5869 §2.2 `HKDF-Extract(salt, IKM) -> PRK` (32 bytes). When `salt` is empty (`[]`),
RFC 5869 §2.2 defaults `salt` to `HashLen = 32` zero octets. -/
def hkdfExtract (salt ikm : List UInt8) : List UInt8 :=
  let effSalt := if salt.isEmpty then List.replicate 32 0 else salt
  hmacSha256 effSalt ikm

/-- Empty salt (`[]` zero-padded to 64 B) and `0^32` salt (`0^32` zero-padded to 64 B) normalize to
the exact same 64-byte HMAC key `0^64`, so `hkdfExtract salt ikm = hmacSha256 salt ikm`. -/
theorem hkdfExtract_eq_hmacSha256 (salt ikm : List UInt8) :
    hkdfExtract salt ikm = hmacSha256 salt ikm := by
  unfold hkdfExtract
  cases salt with
  | nil =>
    have hnorm : hmacNormalizeKey (List.replicate 32 0) = hmacNormalizeKey [] := by
      simp [hmacNormalizeKey]
    simp only [List.isEmpty, ↓reduceIte, hmacSha256, hnorm]
  | cons _ _ => rfl

theorem hkdfExtract_empty_eq_zeros32 (ikm : List UInt8) :
    hkdfExtract [] ikm = hkdfExtract (List.replicate 32 0) ikm := rfl

theorem hkdfExtract_length (salt ikm : List UInt8) :
    (hkdfExtract salt ikm).length = 32 := by
  rw [hkdfExtract_eq_hmacSha256]; exact hmacSha256_length _ _

/-- RFC 5869 §2.3 recursive block generator for `HKDF-Expand`: produces `rem` 32-byte blocks
starting at counter `ctr` (`1..N`) from `prevT` (`[]` for `T(0)`, `T(i-1)` for `i ≥ 2`). -/
def hkdfExpandBlocks (prk info : List UInt8) : Nat → Nat → List UInt8 → List UInt8
  | 0, _, _ => []
  | rem + 1, ctr, prevT =>
    let ti := hmacSha256 prk (prevT ++ info ++ [UInt8.ofNat ctr])
    ti ++ hkdfExpandBlocks prk info rem (ctr + 1) ti

theorem hkdfExpandBlocks_length (prk info : List UInt8) (rem ctr : Nat) (prevT : List UInt8) :
    (hkdfExpandBlocks prk info rem ctr prevT).length = 32 * rem := by
  induction rem generalizing ctr prevT with
  | zero => rfl
  | succ k ih =>
    simp only [hkdfExpandBlocks, List.length_append, hmacSha256_length, ih]
    rw [Nat.mul_succ, Nat.add_comm]

/-- RFC 5869 §2.3 `HKDF-Expand(PRK, info, okmLen) -> OKM` (`okmLen ≤ 255 * 32 = 8160`). -/
def hkdfExpand (prk info : List UInt8) (okmLen : Nat) : List UInt8 :=
  let nBlocks := (okmLen + 31) / 32
  (hkdfExpandBlocks prk info nBlocks 1 []).take okmLen

theorem hkdfExpand_length (prk info : List UInt8) (okmLen : Nat) :
    (hkdfExpand prk info okmLen).length = okmLen := by
  dsimp only [hkdfExpand]
  rw [List.length_take_of_le]
  rw [hkdfExpandBlocks_length]
  have h1 := Nat.div_add_mod (okmLen + 31) 32
  have hm : (okmLen + 31) % 32 ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  exact Nat.le_of_add_le_add_right (b := 31) (by
    conv => lhs; rw [← h1]
    exact Nat.add_le_add_left hm _)

theorem hkdfExpand_zero (prk info : List UInt8) :
    hkdfExpand prk info 0 = [] := rfl

/-- `idx`-th HKDF-Expand state `(writtenPrefix, prevT)` after `idx` loop iterations (`0 ≤ idx`). -/
def hkdfExpandLoopState (prk info : List UInt8) (okmLen : Nat) :
    Nat → List UInt8 × List UInt8
  | 0 => ([], [])
  | idx + 1 =>
    let (acc, prevT) := hkdfExpandLoopState prk info okmLen idx
    let ti := hmacSha256 prk (prevT ++ info ++ [UInt8.ofNat (idx + 1)])
    let takeLen := min 32 (okmLen - 32 * idx)
    (acc ++ ti.take takeLen, ti)

theorem hkdfExpandLoopState_snd_length (prk info : List UInt8) (okmLen : Nat) :
    ∀ idx, (hkdfExpandLoopState prk info okmLen idx).2.length = if idx = 0 then 0 else 32
  | 0 => rfl
  | _ + 1 => hmacSha256_length _ _

theorem hkdfExpandLoopState_fst_length (prk info : List UInt8) (okmLen : Nat) :
    ∀ idx, idx ≤ (okmLen + 31) / 32 →
      (hkdfExpandLoopState prk info okmLen idx).1.length = min (32 * idx) okmLen
  | 0, _ => by simp [hkdfExpandLoopState]
  | idx + 1, hle => by
    have ih := hkdfExpandLoopState_fst_length prk info okmLen idx (Nat.le_of_succ_le hle)
    dsimp only [hkdfExpandLoopState]
    rw [List.length_append, ih, List.length_take, hmacSha256_length]
    by_cases h1 : 32 * idx ≤ okmLen
    · rw [Nat.min_eq_left h1]
      by_cases h2 : 32 ≤ okmLen - 32 * idx
      · rw [Nat.min_eq_left h2, Nat.min_eq_left (by decide : 32 ≤ 32),
          Nat.min_eq_left (by
            rw [Nat.mul_succ]
            exact Nat.le_trans (Nat.add_le_add_left h2 _)
              (by rw [Nat.add_sub_of_le h1]; exact Nat.le_refl _)),
          Nat.mul_succ]
      · have hlt := Nat.le_of_not_le h2
        rw [Nat.min_eq_right hlt, Nat.min_eq_left hlt, Nat.add_sub_of_le h1,
          Nat.min_eq_right (by
            rw [Nat.mul_succ]
            exact Nat.le_trans (by rw [Nat.add_sub_of_le h1]; exact Nat.le_refl _)
              (Nat.add_le_add_left hlt _))]
    · have hgt := Nat.le_of_not_le h1
      rw [Nat.min_eq_right hgt, Nat.sub_eq_zero_of_le hgt, Nat.min_eq_right (Nat.zero_le _),
        Nat.min_eq_left (Nat.zero_le _), Nat.add_zero,
        Nat.min_eq_right (Nat.le_trans hgt (Nat.mul_le_mul_left 32 (Nat.le_succ idx)))]

private theorem hkdfExpandBlocks_split (prk info : List UInt8) :
    ∀ (idx rem : Nat) (okmLen : Nat),
      idx + rem = (okmLen + 31) / 32 →
      let st := hkdfExpandLoopState prk info okmLen idx
      (hkdfExpandBlocks prk info (idx + rem) 1 []).take okmLen =
        st.1 ++ (hkdfExpandBlocks prk info rem (idx + 1) st.2).take (okmLen - 32 * idx)
  | 0, rem, okmLen, _ => by simp [hkdfExpandLoopState]
  | idx + 1, rem, okmLen, hsum => by
    have hsum' : idx + (rem + 1) = (okmLen + 31) / 32 := by
      rw [← Nat.add_assoc, Nat.add_right_comm]; exact hsum
    have ih := hkdfExpandBlocks_split prk info idx (rem + 1) okmLen hsum'
    dsimp only at ih ⊢
    rw [show idx + 1 + rem = idx + (rem + 1) by rw [Nat.add_assoc, Nat.add_comm 1 rem], ih]
    let st := hkdfExpandLoopState prk info okmLen idx
    let ti := hmacSha256 prk (st.2 ++ info ++ [UInt8.ofNat (idx + 1)])
    have htiLen : ti.length = 32 := hmacSha256_length _ _
    change st.1 ++ (ti ++ hkdfExpandBlocks prk info rem (idx + 1 + 1) ti).take (okmLen - 32 * idx) =
      (st.1 ++ ti.take (min 32 (okmLen - 32 * idx))) ++
        (hkdfExpandBlocks prk info rem (idx + 1 + 1) ti).take (okmLen - 32 * (idx + 1))
    rw [List.append_assoc]
    congr 1
    rw [List.take_append, htiLen, show okmLen - 32 * idx - 32 = okmLen - 32 * (idx + 1) by
      rw [Nat.sub_sub, Nat.mul_succ]]
    by_cases hle32 : okmLen - 32 * idx ≤ 32
    · rw [Nat.min_eq_right hle32]
    · have hge32 := Nat.le_of_not_le hle32
      rw [Nat.min_eq_left hge32]
      congr 1
      rw [List.take_of_length_le (htiLen ▸ hge32), List.take_of_length_le (htiLen ▸ Nat.le_refl 32)]

/-- Forward loop equivalence: after `nBlocks = (okmLen + 31) / 32` iterations,
`(hkdfExpandLoopState prk info okmLen nBlocks).1` equals `hkdfExpand prk info okmLen`. -/
theorem hkdfExpandLoopState_eq_hkdfExpand (prk info : List UInt8) (okmLen : Nat) :
    (hkdfExpandLoopState prk info okmLen ((okmLen + 31) / 32)).1 =
      hkdfExpand prk info okmLen := by
  let nBlocks := (okmLen + 31) / 32
  have h := hkdfExpandBlocks_split prk info nBlocks 0 okmLen (Nat.add_zero nBlocks)
  dsimp only [hkdfExpand]
  rw [Nat.add_zero] at h
  simpa [hkdfExpandBlocks] using h.symm

/-- RFC 5869 one-shot `HKDF-SHA256(salt, IKM, info, okmLen) -> OKM`. -/
def hkdfSha256 (salt ikm info : List UInt8) (okmLen : Nat) : List UInt8 :=
  hkdfExpand (hkdfExtract salt ikm) info okmLen

theorem hkdfSha256_length (salt ikm info : List UInt8) (okmLen : Nat) :
    (hkdfSha256 salt ikm info okmLen).length = okmLen :=
  hkdfExpand_length _ _ _

/-! ## 6. Official NIST FIPS 180-4, RFC 4231 (TC1..TC7), & RFC 5869 (Case 1..3) Vectors -/

/-- Pure kernel-reducible ASCII string-to-bytes conversion (avoids `@[extern]` `String.toUTF8`). -/
def asciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- Hex nibble decoder (`0..15`). -/
def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Helper decoding pairs of hex characters into `List UInt8`. -/
def hexToBytesAux : List Char → List UInt8
  | c1 :: c2 :: rest => UInt8.ofNat (16 * hexVal c1 + hexVal c2) :: hexToBytesAux rest
  | _ => []

/-- Decode an even-length hex string into `List UInt8`. -/
def hexToBytes (s : String) : List UInt8 :=
  hexToBytesAux s.toList

-- NIST FIPS 180-4 SHA-256 official vectors
def nistEmptyExpected : List UInt8 :=
  hexToBytes "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

def nistAbcMsg : List UInt8 := asciiBytes "abc"
def nistAbcExpected : List UInt8 :=
  hexToBytes "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

def nist448Msg : List UInt8 :=
  asciiBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
def nist448Expected : List UInt8 :=
  hexToBytes "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

-- RFC 4231 §4.2..§4.8 HMAC-SHA256 official test vectors (Test Cases 1..7)
def rfc4231Tc1Key : List UInt8 := List.replicate 20 0x0b
def rfc4231Tc1Msg : List UInt8 := asciiBytes "Hi There"
def rfc4231Tc1Expected : List UInt8 :=
  hexToBytes "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"

def rfc4231Tc2Key : List UInt8 := asciiBytes "Jefe"
def rfc4231Tc2Msg : List UInt8 := asciiBytes "what do ya want for nothing?"
def rfc4231Tc2Expected : List UInt8 :=
  hexToBytes "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"

def rfc4231Tc3Key : List UInt8 := List.replicate 20 0xaa
def rfc4231Tc3Msg : List UInt8 := List.replicate 50 0xdd
def rfc4231Tc3Expected : List UInt8 :=
  hexToBytes "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"

def rfc4231Tc4Key : List UInt8 := (List.range 25).map fun i => UInt8.ofNat (i + 1)
def rfc4231Tc4Msg : List UInt8 := List.replicate 50 0xcd
def rfc4231Tc4Expected : List UInt8 :=
  hexToBytes "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"

def rfc4231Tc5Key : List UInt8 := List.replicate 20 0x0c
def rfc4231Tc5Msg : List UInt8 := asciiBytes "Test With Truncation"
def rfc4231Tc5FullExpected : List UInt8 :=
  hexToBytes "a3b6167473100ee06e0c796c2955552bfa6f7c0a6a8aef8b93f860aab0cd20c5"
def rfc4231Tc5Trunc16Expected : List UInt8 :=
  hexToBytes "a3b6167473100ee06e0c796c2955552b"

def rfc4231Tc6Key : List UInt8 := List.replicate 131 0xaa
def rfc4231Tc6Msg : List UInt8 :=
  asciiBytes "Test Using Larger Than Block-Size Key - Hash Key First"
def rfc4231Tc6Expected : List UInt8 :=
  hexToBytes "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"

def rfc4231Tc7Key : List UInt8 := List.replicate 131 0xaa
def rfc4231Tc7Msg : List UInt8 :=
  asciiBytes
    ("This is a test using a larger than block-size key and a larger " ++
     "than block-size data. The key needs to be hashed before being " ++
     "used by the HMAC algorithm.")
def rfc4231Tc7Expected : List UInt8 :=
  hexToBytes "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"

-- RFC 5869 Appendix A.1..A.3 HKDF-SHA256 official test vectors (Cases 1, 2, 3)
def rfc5869Tc1Ikm : List UInt8 := List.replicate 22 0x0b
def rfc5869Tc1Salt : List UInt8 := (List.range 13).map UInt8.ofNat
def rfc5869Tc1Info : List UInt8 := (List.range 10).map fun i => UInt8.ofNat (0xf0 + i)
def rfc5869Tc1Len : Nat := 42
def rfc5869Tc1PrkExpected : List UInt8 :=
  hexToBytes "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
def rfc5869Tc1OkmExpected : List UInt8 :=
  hexToBytes
    "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"

def rfc5869Tc2Ikm : List UInt8 := (List.range 80).map UInt8.ofNat
def rfc5869Tc2Salt : List UInt8 := (List.range 80).map fun i => UInt8.ofNat (0x60 + i)
def rfc5869Tc2Info : List UInt8 := (List.range 80).map fun i => UInt8.ofNat (0xb0 + i)
def rfc5869Tc2Len : Nat := 82
def rfc5869Tc2PrkExpected : List UInt8 :=
  hexToBytes "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"
def rfc5869Tc2OkmExpected : List UInt8 :=
  hexToBytes
    ("b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c" ++
     "59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71" ++
     "cc30c58179ec3e87c14c01d5c1f3434f1d87")

def rfc5869Tc3Ikm : List UInt8 := List.replicate 22 0x0b
def rfc5869Tc3Salt : List UInt8 := []
def rfc5869Tc3Info : List UInt8 := []
def rfc5869Tc3Len : Nat := 42
def rfc5869Tc3PrkExpected : List UInt8 :=
  hexToBytes "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
def rfc5869Tc3OkmExpected : List UInt8 :=
  hexToBytes
    "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8"

section RfcVectors
set_option maxRecDepth 16384

/-- Kernel-verified (`decide`) RFC 4231 Test Case 1 HMAC-SHA256 vector. -/
theorem rfc4231_tc1_hmacSha256 :
    hmacSha256 rfc4231Tc1Key rfc4231Tc1Msg = rfc4231Tc1Expected := by
  decide

/-- Kernel-verified (`decide`) RFC 4231 Test Case 6 HMAC-SHA256 vector (`|K| = 131 > 64`). -/
theorem rfc4231_tc6_hmacSha256 :
    hmacSha256 rfc4231Tc6Key rfc4231Tc6Msg = rfc4231Tc6Expected := by
  decide

/-- Kernel-verified (`decide`) RFC 5869 Appendix A.1 (`Case 1`) HKDF-Extract vector. -/
theorem rfc5869_tc1_hkdfExtract :
    hkdfExtract rfc5869Tc1Salt rfc5869Tc1Ikm = rfc5869Tc1PrkExpected := by
  decide

/-- Kernel-verified (`decide`) RFC 5869 Appendix A.1 (`Case 1`) HKDF-Expand vector. -/
theorem rfc5869_tc1_hkdfExpand :
    hkdfExpand rfc5869Tc1PrkExpected rfc5869Tc1Info rfc5869Tc1Len = rfc5869Tc1OkmExpected := by
  decide

/-- Kernel-verified RFC 5869 Appendix A.1 (`Case 1`) one-shot HKDF-SHA256 vector. -/
theorem rfc5869_tc1_hkdfSha256 :
    hkdfSha256 rfc5869Tc1Salt rfc5869Tc1Ikm rfc5869Tc1Info rfc5869Tc1Len =
      rfc5869Tc1OkmExpected := by
  rw [hkdfSha256, rfc5869_tc1_hkdfExtract, rfc5869_tc1_hkdfExpand]

/-- Kernel-verified (`decide`) RFC 5869 Appendix A.3 (`Case 3`, empty salt/info)
HKDF-Extract vector. -/
theorem rfc5869_tc3_hkdfExtract :
    hkdfExtract rfc5869Tc3Salt rfc5869Tc3Ikm = rfc5869Tc3PrkExpected := by
  decide

/-- Kernel-verified (`decide`) RFC 5869 Appendix A.3 (`Case 3`, empty salt/info)
HKDF-Expand vector. -/
theorem rfc5869_tc3_hkdfExpand :
    hkdfExpand rfc5869Tc3PrkExpected rfc5869Tc3Info rfc5869Tc3Len = rfc5869Tc3OkmExpected := by
  decide

/-- Kernel-verified RFC 5869 Appendix A.3 (`Case 3`, empty salt/info) one-shot
HKDF-SHA256 vector. -/
theorem rfc5869_tc3_hkdfSha256 :
    hkdfSha256 rfc5869Tc3Salt rfc5869Tc3Ikm rfc5869Tc3Info rfc5869Tc3Len =
      rfc5869Tc3OkmExpected := by
  rw [hkdfSha256, rfc5869_tc3_hkdfExtract, rfc5869_tc3_hkdfExpand]

end RfcVectors

end

#guard sha256Digest [] == nistEmptyExpected
#guard sha256Digest nistAbcMsg == nistAbcExpected
#guard sha256Digest nist448Msg == nist448Expected

#guard hmacSha256 rfc4231Tc2Key rfc4231Tc2Msg == rfc4231Tc2Expected
#guard hmacSha256 rfc4231Tc3Key rfc4231Tc3Msg == rfc4231Tc3Expected
#guard hmacSha256 rfc4231Tc4Key rfc4231Tc4Msg == rfc4231Tc4Expected
#guard hmacSha256 rfc4231Tc5Key rfc4231Tc5Msg == rfc4231Tc5FullExpected
#guard (hmacSha256 rfc4231Tc5Key rfc4231Tc5Msg).take 16 == rfc4231Tc5Trunc16Expected
#guard hmacSha256 rfc4231Tc7Key rfc4231Tc7Msg == rfc4231Tc7Expected

#guard hkdfExtract rfc5869Tc2Salt rfc5869Tc2Ikm == rfc5869Tc2PrkExpected
#guard hkdfExpand rfc5869Tc2PrkExpected rfc5869Tc2Info rfc5869Tc2Len == rfc5869Tc2OkmExpected
#guard hkdfSha256 rfc5869Tc2Salt rfc5869Tc2Ikm rfc5869Tc2Info rfc5869Tc2Len ==
  rfc5869Tc2OkmExpected

@[expose] public section

/-! ## 7. Workspace Constants, 64-Bit SWAR Pad-XOR, & Pure `BitVec 64` Arithmetic Lemmas -/
/-- `8` repeated `0x36` ipad bytes packed as `BitVec 64`. -/
def ipadWord64 : BitVec 64 := 0x3636363636363636#64

/-- `8` repeated `0x5c` opad bytes packed as `BitVec 64`. -/
def opadWord64 : BitVec 64 := 0x5c5c5c5c5c5c5c5c#64

/-- Streaming SHA-256 context bytes (`st[32] + buf[64] + wptr[64] = 160`). -/
def sha256CtxBytes : Nat := 160

/-- Standalone `sha256_hash` workspace bytes (`kptr[256] + ctx[160] = 416`). -/
def sha256WorkBytes : Nat := 416

/-- Standalone `hmac_sha256` / `hkdf_extract_sha256` workspace bytes
(`kptr[256] + ctx[160] + kblk[64] + pad[64] + idig[32] = 576`). -/
def hmacWorkBytes : Nat := 576

/-- Standalone `hmac_sha256_verify` workspace bytes (`calcTag[32] + hmacWork[576] = 608`). -/
def hmacVerifyWorkBytes : Nat := 608

/-- Trailing workspace bytes in `hkdf_expand_sha256`
(`kptr[256] + ctx[160] + kblk[64] + ipad[64] + opad[64] + idig[32] + tbuf[32] + ctr[8] = 680`). -/
def hkdfExpandWorkBytes : Nat := 680

/-- Minimum output+scratch region for 32-byte `FastInterp` modes `0, 1, 2` (`32 + 576 = 608`). -/
def fiDigestMinOutBytes : Nat := 608

/-- Direct pattern-matched FIPS 180-4 SHA-256 round constants `K[0..63]` (O(1) kernel reduction). -/
def k256Imm : Nat → Word
  | 0  => 0x428a2f98#32 | 1  => 0x71374491#32 | 2  => 0xb5c0fbcf#32 | 3  => 0xe9b5dba5#32
  | 4  => 0x3956c25b#32 | 5  => 0x59f111f1#32 | 6  => 0x923f82a4#32 | 7  => 0xab1c5ed5#32
  | 8  => 0xd807aa98#32 | 9  => 0x12835b01#32 | 10 => 0x243185be#32 | 11 => 0x550c7dc3#32
  | 12 => 0x72be5d74#32 | 13 => 0x80deb1fe#32 | 14 => 0x9bdc06a7#32 | 15 => 0xc19bf174#32
  | 16 => 0xe49b69c1#32 | 17 => 0xefbe4786#32 | 18 => 0x0fc19dc6#32 | 19 => 0x240ca1cc#32
  | 20 => 0x2de92c6f#32 | 21 => 0x4a7484aa#32 | 22 => 0x5cb0a9dc#32 | 23 => 0x76f988da#32
  | 24 => 0x983e5152#32 | 25 => 0xa831c66d#32 | 26 => 0xb00327c8#32 | 27 => 0xbf597fc7#32
  | 28 => 0xc6e00bf3#32 | 29 => 0xd5a79147#32 | 30 => 0x06ca6351#32 | 31 => 0x14292967#32
  | 32 => 0x27b70a85#32 | 33 => 0x2e1b2138#32 | 34 => 0x4d2c6dfc#32 | 35 => 0x53380d13#32
  | 36 => 0x650a7354#32 | 37 => 0x766a0abb#32 | 38 => 0x81c2c92e#32 | 39 => 0x92722c85#32
  | 40 => 0xa2bfe8a1#32 | 41 => 0xa81a664b#32 | 42 => 0xc24b8b70#32 | 43 => 0xc76c51a3#32
  | 44 => 0xd192e819#32 | 45 => 0xd6990624#32 | 46 => 0xf40e3585#32 | 47 => 0x106aa070#32
  | 48 => 0x19a4c116#32 | 49 => 0x1e376c08#32 | 50 => 0x2748774c#32 | 51 => 0x34b0bcb5#32
  | 52 => 0x391c0cb3#32 | 53 => 0x4ed8aa4a#32 | 54 => 0x5b9cca4f#32 | 55 => 0x682e6ff3#32
  | 56 => 0x748f82ee#32 | 57 => 0x78a5636f#32 | 58 => 0x84c87814#32 | 59 => 0x8cc70208#32
  | 60 => 0x90befffa#32 | 61 => 0xa4506ceb#32 | 62 => 0xbef9a3f7#32 | 63 => 0xc67178f2#32
  | _  => 0#32

def repByteWord64 (pad : UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (pad.toNat * 0x0101010101010101)
theorem ipadWord64_eq_rep : ipadWord64 = repByteWord64 0x36 := rfl
theorem opadWord64_eq_rep : opadWord64 = repByteWord64 0x5c := rfl
theorem u8_ofNat_div_mod_xor_rep (v : BitVec 64) (pad : UInt8) (k : Nat) (hk : k < 8) :
    UInt8.ofNat (((v ^^^ repByteWord64 pad).toNat / 2 ^ (8 * k)) % 256) =
      UInt8.ofNat ((v.toNat / 2 ^ (8 * k)) % 256) ^^^ pad := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hrepBit : ∀ i < 64, (repByteWord64 pad).getLsbD i = pad.toBitVec.getLsbD (i % 8) := by
    have hdec : ∀ (p : BitVec 8) (idx : Fin 64),
        (BitVec.ofNat 64 (p.toNat * 0x0101010101010101)).getLsbD idx.1 =
          p.getLsbD (idx.1 % 8) := by decide
    exact fun i hi => hdec pad.toBitVec ⟨i, hi⟩
  have hdivBit : ∀ (x : BitVec 64),
      (UInt8.ofNat ((x.toNat / 2 ^ (8 * k)) % 256)).toBitVec.getLsbD j =
        x.getLsbD (8 * k + j) := fun x => by
    change (BitVec.ofNat 8 ((x.toNat / 2 ^ (8 * k)) % 256)).getLsbD j = x.getLsbD (8 * k + j)
    simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
    rw [BitVec.getLsbD, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
      decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor, hdivBit, hdivBit, BitVec.getLsbD_xor,
    hrepBit (8 * k + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hk)),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
theorem bv_add_ofNat_add (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]
theorem k256Imm_eq_K (t : Nat) (ht : t < 64) : k256Imm t = K t := by
  match t with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9  | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
  | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
  | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 => rfl
  | _ + 64 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 64 _))
theorem rep0_set_step (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (List.replicate i 0 ++ bs.drop i).set i 0 = List.replicate (i + 1) 0 ++ bs.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.set_append_right _ _ (by simp), List.length_replicate,
    Nat.sub_self, List.set_cons_zero, List.replicate_succ', List.append_assoc,
    List.singleton_append]
theorem copy_set_step (dbs sbs : List UInt8) (i : Nat)
    (his : i < sbs.length) (hid : i < dbs.length) :
    (sbs.take i ++ dbs.drop i).set i sbs[i] = sbs.take (i + 1) ++ dbs.drop (i + 1) := by
  have htkL : (sbs.take i).length = i := List.length_take_of_le (Nat.le_of_lt his)
  rw [List.drop_eq_getElem_cons hid, List.set_append_right _ _ (by rw [htkL]; exact Nat.le_refl i),
    htkL, Nat.sub_self, List.set_cons_zero, List.take_succ_eq_append_getElem his,
    List.append_assoc, List.singleton_append]
theorem shl2_u64_nat (n : Nat) (_hn : n < 256) :
    (BitVec.ofNat 64 n) <<< (2 : Nat) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm, Nat.mul_mod_mod]
theorem add_u64_nat (a : Nat) {c : Nat} (cv : BitVec 64) (h : a + c < 2 ^ 64)
    (hc : cv.toNat = c := by decide) : BitVec.ofNat 64 a + cv = BitVec.ofNat 64 (a + c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right a c) h), Nat.mod_eq_of_lt h]
theorem bv64_ult_const_decide (a : Nat) {k : Nat} (kv : BitVec 64)
    (ha : a < 2 ^ 64) (hk : kv.toNat = k) : (BitVec.ofNat 64 a).ult kv = decide (a < k) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hk]
theorem compressBlocks_step_left (k i : Nat) (st : State) (bs : List UInt8) :
    compressBlocks (i + k) st bs =
      compressBlocks k (compressBlocks i st (bs.take (64 * i))) (bs.drop (64 * i)) := by
  induction i generalizing st bs with
  | zero => simp [compressBlocks]
  | succ j ih =>
    rw [Nat.succ_add]; dsimp only [compressBlocks]
    rw [show (bs.take (64 * (j + 1))).take 64 = bs.take 64 by
          rw [List.take_take, Nat.min_eq_left (Nat.le_mul_of_pos_right 64 (Nat.succ_pos j))],
        show (bs.take (64 * (j + 1))).drop 64 = (bs.drop 64).take (64 * j) by
          rw [List.drop_take, show 64 * (j + 1) - 64 = 64 * j by
            rw [Nat.mul_succ, Nat.add_sub_cancel]],
        ih (compressBytes st (bs.take 64)) (bs.drop 64), List.drop_drop,
        show 64 + 64 * j = 64 * (j + 1) by rw [Nat.mul_succ, Nat.add_comm]]

theorem bv64_and63_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) &&& (63 : BitVec 64) = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_toNat_eq; have h63 : (63 : BitVec 64).toNat = 2 ^ 6 - 1 := rfl
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, h63,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n (by decide)) (by decide))]
theorem bv64_lshr6_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> (6 : Nat) = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 6 = 64 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
theorem bv64_shl6_nat (q : Nat) (hq : 64 * q < 2 ^ 64) :
    (BitVec.ofNat 64 q) <<< (6 : Nat) = BitVec.ofNat 64 (64 * q) := by
  apply BitVec.eq_of_toNat_eq
  have hq64 : q < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left q (by decide)) hq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64,
    Nat.shiftLeft_eq,
    show q * 2 ^ 6 = 64 * q by rw [show (2 : Nat) ^ 6 = 64 from rfl, Nat.mul_comm],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
theorem bv64_ule_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem bv64_sub_nat (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hba ha
  have hle : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]; exact hba
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

theorem bv64_lshr5_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> (5 : Nat) = BitVec.ofNat 64 (n / 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 5 = 32 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv64_shl5_nat (i : Nat) (hi : 32 * i < 2 ^ 64) :
    (BitVec.ofNat 64 i) <<< (5 : Nat) = BitVec.ofNat 64 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  have hi64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left i (by decide)) hi
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
    Nat.shiftLeft_eq,
    show i * 2 ^ 5 = 32 * i by rw [show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

def hkdfExpandValid (okm_len prk_len info_len : BitVec 64) : Prop :=
  okm_len.toNat ≤ hkdfMaxOkmBytes ∧ 32 ≤ prk_len.toNat ∧
    prk_len.toNat < maxMsgBytes ∧ info_len.toNat < maxMsgBytes

instance (a b c : BitVec 64) : Decidable (hkdfExpandValid a b c) := by
  unfold hkdfExpandValid; infer_instance

/-- Output bytes selected by `FiHdr` `(mode, param)`:
`0` = SHA-256 (`32` B), `1` = HMAC-SHA256 (`32` B), `2` = HKDF-Extract (`32` B),
`3` = HKDF-Expand (`param.toNat` B). -/
def fiModeOut (mode param : BitVec 64) (in1 in2 : List UInt8) : List UInt8 :=
  if mode = 0#64 then sha256Digest in1
  else if mode = 1#64 then hmacSha256 in1 in2
  else if mode = 2#64 then hkdfExtract in1 in2
  else hkdfExpand in1 in2 param.toNat

/-- Valid `(mode, param, in1Len, in2Len, outCap)` configuration for `hmac_hkdf_fi_exec`. -/
def fiModeValid (mode param : BitVec 64) (in1Len in2Len outCap : Nat) : Prop :=
  in1Len < maxMsgBytes ∧ in2Len < maxMsgBytes ∧
  ((mode = 0#64 ∧ fiDigestMinOutBytes ≤ outCap) ∨
   (mode = 1#64 ∧ fiDigestMinOutBytes ≤ outCap) ∨
   (mode = 2#64 ∧ fiDigestMinOutBytes ≤ outCap) ∨
   (mode = 3#64 ∧ param.toNat ≤ hkdfMaxOkmBytes ∧ 32 ≤ in1Len ∧
     param.toNat + hkdfExpandWorkBytes ≤ outCap))

theorem bv64_ofNat_add1 (i : Nat) (hi : i + 1 < 2 ^ 64) :
    BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self i) hi), Nat.mod_eq_of_lt hi]
theorem bv64_shl2_eq (i : Nat) :
    (BitVec.ofNat 64 i) <<< ((2#64).toNat % 64) = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem bv64_ring32_mod16 (i k : Nat) (hi : i + k < 2 ^ 64) :
    ((BitVec.ofNat 64 i + BitVec.ofNat 64 k) &&& 15#64) <<<
      ((2#64).toNat % 64) = BitVec.ofNat 64 (4 * ((i + k) % 16)) := by
  have hmod : (BitVec.ofNat 64 i + BitVec.ofNat 64 k) &&& 15#64 =
      BitVec.ofNat 64 ((i + k) % 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [← BitVec.ofNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
      BitVec.toNat_ofNat]
    change (i + k) &&& (2 ^ 4 - 1) = ((i + k) % 16) % 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm
  rw [hmod]; exact bv64_shl2_eq ((i + k) % 16)
theorem bv64_mod64_split (x : BitVec 64) :
    (x >>> (6 : Nat)).toNat = x.toNat / 64 ∧ (x &&& 63#64).toNat = x.toNat % 64 ∧
    ((x >>> (6 : Nat)) <<< (6 : Nat)) = BitVec.ofNat 64 (64 * (x.toNat / 64)) := by
  have h1 : (x >>> (6 : Nat)).toNat = x.toNat / 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (x &&& 63#64).toNat = x.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 6
  refine ⟨h1, h2, BitVec.eq_of_toNat_eq ?_⟩
  have hlt : 64 * (x.toNat / 64) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) x.isLt
  simp [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.mul_comm, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt]
theorem list_sum1_le {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    (xs[0]'(Nat.lt_of_lt_of_le (by decide) h)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _⟩ <;> simp at h ⊢
theorem list_sum2_le {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    (xs[0]'(Nat.lt_of_lt_of_le (by decide) h)).length +
      (xs[1]'(Nat.lt_of_lt_of_le (by decide) h)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _⟩⟩ <;> simp at h ⊢
theorem list_sum3_le {xs : List (List UInt8)} (h : 3 ≤ xs.length) :
    (xs[0]'(Nat.lt_of_lt_of_le (by decide) h)).length +
      (xs[1]'(Nat.lt_of_lt_of_le (by decide) h)).length +
      (xs[2]'(Nat.lt_of_lt_of_le (by decide) h)).length ≤
      (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

end

end LeanQbe.T.Examples.Crypto.HmacHkdf
