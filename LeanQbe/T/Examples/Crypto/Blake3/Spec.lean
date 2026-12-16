module

/-!
# Official BLAKE3 Compression Specification (`LeanQbe.T.Examples.Crypto.Blake3.Spec`)

Pure, arch-free, compiler-free Lean 4 specification of the official BLAKE3 compression function
(`blake3.pdf` §2.2, `IV`, `MSG_PERMUTATION`, quarter-round `g` with `rotr 16/12/8/7`, 7 rounds,
16-word XOF finalization), little-endian byte marshaling, and `decide`-verified official BLAKE3
test vectors:
- Empty input `""` (`CHUNK_START | CHUNK_END | ROOT`, 32B hash & 64B XOF)
- 1-byte input `[0x00]` (`CHUNK_START | CHUNK_END | ROOT`)
- `"abc"` (`CHUNK_START | CHUNK_END | ROOT`, 32B hash & 64B XOF)
- 64-byte block `[0, 1, ..., 63]` (`CHUNK_START | CHUNK_END | ROOT`, 32B hash & 64B XOF)
- 2-block 65-byte chunk `[0, 1, ..., 64]` (`CHUNK_START` chained into `CHUNK_END | ROOT`)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.Blake3.Spec

/-- 32-bit BLAKE3 state / message word. -/
abbrev Word := BitVec 32

/-! ## 1. Official BLAKE3 Constants & Flags -/

def iv0 : Word := 0x6A09E667#32
def iv1 : Word := 0xBB67AE85#32
def iv2 : Word := 0x3C6EF372#32
def iv3 : Word := 0xA54FF53A#32
def iv4 : Word := 0x510E527F#32
def iv5 : Word := 0x9B05688C#32
def iv6 : Word := 0x1F83D9AB#32
def iv7 : Word := 0x5BE0CD19#32

def IV : List Word := [iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7]

def CHUNK_START         : Word := 1#32
def CHUNK_END           : Word := 2#32
def PARENT              : Word := 4#32
def ROOT                : Word := 8#32
def KEYED_HASH          : Word := 16#32
def DERIVE_KEY_CONTEXT  : Word := 32#32
def DERIVE_KEY_MATERIAL : Word := 64#32

/-- Official BLAKE3 message-word permutation applied between rounds. -/
def MSG_PERMUTATION : List Nat :=
  [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-! ## 2. Chaining Value, Block, Meta, and 16-Word State -/

/-- 8-word (32-byte) chaining value. -/
structure CV where
  c0 : Word
  c1 : Word
  c2 : Word
  c3 : Word
  c4 : Word
  c5 : Word
  c6 : Word
  c7 : Word
  deriving DecidableEq, Repr

def ivCV : CV := ⟨iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7⟩

def CV.toList (c : CV) : List Word :=
  [c.c0, c.c1, c.c2, c.c3, c.c4, c.c5, c.c6, c.c7]

/-- 16-word (64-byte) message block. -/
structure Block where
  m0  : Word
  m1  : Word
  m2  : Word
  m3  : Word
  m4  : Word
  m5  : Word
  m6  : Word
  m7  : Word
  m8  : Word
  m9  : Word
  m10 : Word
  m11 : Word
  m12 : Word
  m13 : Word
  m14 : Word
  m15 : Word
  deriving DecidableEq, Repr

def Block.toList (b : Block) : List Word :=
  [ b.m0,  b.m1,  b.m2,  b.m3
  , b.m4,  b.m5,  b.m6,  b.m7
  , b.m8,  b.m9,  b.m10, b.m11
  , b.m12, b.m13, b.m14, b.m15 ]

def Block.get (b : Block) : Nat → Word
  | 0  => b.m0  | 1  => b.m1  | 2  => b.m2  | 3  => b.m3
  | 4  => b.m4  | 5  => b.m5  | 6  => b.m6  | 7  => b.m7
  | 8  => b.m8  | 9  => b.m9  | 10 => b.m10 | 11 => b.m11
  | 12 => b.m12 | 13 => b.m13 | 14 => b.m14 | 15 => b.m15
  | _  => 0#32

/-- 4-word (16-byte) compression metadata `(counterLo, counterHi, blockLen, flags)`. -/
structure Meta where
  counterLo : Word
  counterHi : Word
  blockLen  : Word
  flags     : Word
  deriving DecidableEq, Repr

def Meta.ofU64 (counter : BitVec 64) (blockLen flags : Word) : Meta :=
  ⟨counter.truncate 32, (counter >>> 32).truncate 32, blockLen, flags⟩

def Meta.toList (mt : Meta) : List Word :=
  [mt.counterLo, mt.counterHi, mt.blockLen, mt.flags]

/-- 16-word (64-byte) BLAKE3 internal / output state. -/
structure State where
  v0  : Word
  v1  : Word
  v2  : Word
  v3  : Word
  v4  : Word
  v5  : Word
  v6  : Word
  v7  : Word
  v8  : Word
  v9  : Word
  v10 : Word
  v11 : Word
  v12 : Word
  v13 : Word
  v14 : Word
  v15 : Word
  deriving DecidableEq, Repr

def State.toList (s : State) : List Word :=
  [ s.v0,  s.v1,  s.v2,  s.v3
  , s.v4,  s.v5,  s.v6,  s.v7
  , s.v8,  s.v9,  s.v10, s.v11
  , s.v12, s.v13, s.v14, s.v15 ]

def State.first8 (s : State) : CV :=
  ⟨s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7⟩

/-! ## 3. Quarter-Round `g`, Message Permutation, 7 Rounds, and `compress` -/

/-- Official BLAKE3 quarter-round mixing function `g` with rotations `16, 12, 8, 7`. -/
def g (a b c d mx my : Word) : Word × Word × Word × Word :=
  let a := a + b + mx
  let d := (d ^^^ a).rotateRight 16
  let c := c + d
  let b := (b ^^^ c).rotateRight 12
  let a := a + b + my
  let d := (d ^^^ a).rotateRight 8
  let c := c + d
  let b := (b ^^^ c).rotateRight 7
  (a, b, c, d)

/-- Permute a 16-word message block according to `MSG_PERMUTATION`. -/
def permute (m : Block) : Block :=
  ⟨ m.m2,  m.m6,  m.m3,  m.m10
  , m.m7,  m.m0,  m.m4,  m.m13
  , m.m1,  m.m11, m.m12, m.m5
  , m.m9,  m.m14, m.m15, m.m8 ⟩

/-- Permute a 16-element index list according to `MSG_PERMUTATION`. -/
def permuteIdx (xs : List Nat) : List Nat :=
  MSG_PERMUTATION.map fun i => xs.getD i 0

/-- Static message schedule index permutation after `r` applications of `MSG_PERMUTATION`. -/
def msgSched : Nat → List Nat
  | 0 => List.range 16
  | r + 1 => permuteIdx (msgSched r)

/-- Apply one BLAKE3 round (4 column `g`s followed by 4 diagonal `g`s). -/
def round (s : State) (m : Block) : State :=
  let (v0,  v4,  v8,  v12) := g s.v0 s.v4 s.v8  s.v12 m.m0  m.m1
  let (v1,  v5,  v9,  v13) := g s.v1 s.v5 s.v9  s.v13 m.m2  m.m3
  let (v2,  v6,  v10, v14) := g s.v2 s.v6 s.v10 s.v14 m.m4  m.m5
  let (v3,  v7,  v11, v15) := g s.v3 s.v7 s.v11 s.v15 m.m6  m.m7
  let (v0,  v5,  v10, v15) := g v0   v5   v10   v15   m.m8  m.m9
  let (v1,  v6,  v11, v12) := g v1   v6   v11   v12   m.m10 m.m11
  let (v2,  v7,  v8,  v13) := g v2   v7   v8    v13   m.m12 m.m13
  let (v3,  v4,  v9,  v14) := g v3   v4   v9    v14   m.m14 m.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- Initial 16-word state for `compress`. -/
def initState (cv : CV) (mt : Meta) : State :=
  ⟨ cv.c0, cv.c1, cv.c2, cv.c3
  , cv.c4, cv.c5, cv.c6, cv.c7
  , iv0,   iv1,   iv2,   iv3
  , mt.counterLo, mt.counterHi, mt.blockLen, mt.flags ⟩

/-- Final feedforward XOR producing the full 16-word XOF output state. -/
def finalize (cv : CV) (s : State) : State :=
  ⟨ s.v0 ^^^ s.v8,  s.v1 ^^^ s.v9,  s.v2 ^^^ s.v10, s.v3 ^^^ s.v11
  , s.v4 ^^^ s.v12, s.v5 ^^^ s.v13, s.v6 ^^^ s.v14, s.v7 ^^^ s.v15
  , s.v8 ^^^ cv.c0, s.v9 ^^^ cv.c1, s.v10 ^^^ cv.c2, s.v11 ^^^ cv.c3
  , s.v12 ^^^ cv.c4, s.v13 ^^^ cv.c5, s.v14 ^^^ cv.c6, s.v15 ^^^ cv.c7 ⟩

/-- Iterate `n` BLAKE3 rounds, permuting `m` between consecutive rounds. -/
def rounds : Nat → State → Block → State :=
  Nat.rec (fun s _ => s) fun n ih s m =>
    Nat.casesOn n (round s m) fun _ => ih (round s m) (permute m)

/-- Official BLAKE3 7-round compression function returning all 16 output words (XOF block). -/
def compress (cv : CV) (m : Block) (mt : Meta) : State :=
  finalize cv (rounds 7 (initState cv mt) m)

/-- `compress` taking a 64-bit counter directly. -/
def compressU64 (cv : CV) (m : Block) (counter : BitVec 64) (blockLen flags : Word) : State :=
  compress cv m (Meta.ofU64 counter blockLen flags)

/-- Permuted message block at round `r` via direct index lookup. -/
def blockOfIdx (b : Block)
    (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 : Nat) : Block :=
  ⟨ b.get i0,  b.get i1,  b.get i2,  b.get i3
  , b.get i4,  b.get i5,  b.get i6,  b.get i7
  , b.get i8,  b.get i9,  b.get i10, b.get i11
  , b.get i12, b.get i13, b.get i14, b.get i15 ⟩

theorem compress_unrolled (cv : CV) (m : Block) (mt : Meta) :
    compress cv m mt =
      let s0 := initState cv mt
      let s1 := round s0 (blockOfIdx m 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15)
      let s2 := round s1 (blockOfIdx m 2 6 3 10 7 0 4 13 1 11 12 5 9 14 15 8)
      let s3 := round s2 (blockOfIdx m 3 4 10 12 13 2 7 14 6 5 9 0 11 15 8 1)
      let s4 := round s3 (blockOfIdx m 10 7 12 9 14 3 13 15 4 0 11 2 5 8 1 6)
      let s5 := round s4 (blockOfIdx m 12 13 9 11 15 10 14 8 7 2 5 3 0 1 6 4)
      let s6 := round s5 (blockOfIdx m 9 14 11 5 8 12 15 1 13 3 0 10 2 6 4 7)
      let s7 := round s6 (blockOfIdx m 11 15 5 0 1 9 8 6 14 10 2 12 3 4 7 13)
      finalize cv s7 := by
  rfl

theorem msgSched_rounds_ok :
    msgSched 0 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ∧
    msgSched 1 = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8] ∧
    msgSched 2 = [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1] ∧
    msgSched 3 = [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6] ∧
    msgSched 4 = [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4] ∧
    msgSched 5 = [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7] ∧
    msgSched 6 = [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13] := by
  decide

/-! ## 4. Little-Endian Byte Serialization & Deserialization -/

def wordToLEBytes (w : Word) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256)
  , UInt8.ofNat ((w.toNat / 256) % 256)
  , UInt8.ofNat ((w.toNat / 65536) % 256)
  , UInt8.ofNat ((w.toNat / 16777216) % 256) ]

def wordsToLEBytes (ws : List Word) : List UInt8 :=
  ws.flatMap wordToLEBytes

def leBytesToWord (bs : List UInt8) : Word :=
  let b0 := (bs.getD 0 0).toNat
  let b1 := (bs.getD 1 0).toNat
  let b2 := (bs.getD 2 0).toNat
  let b3 := (bs.getD 3 0).toNat
  BitVec.ofNat 32 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)

def leBytesToWords : Nat → List UInt8 → List Word
  | 0, _ => []
  | n + 1, bs => leBytesToWord bs :: leBytesToWords n (bs.drop 4)

def wordsToCV (ws : List Word) : CV :=
  ⟨ ws.getD 0 0#32, ws.getD 1 0#32, ws.getD 2 0#32, ws.getD 3 0#32
  , ws.getD 4 0#32, ws.getD 5 0#32, ws.getD 6 0#32, ws.getD 7 0#32 ⟩

def wordsToBlock (ws : List Word) : Block :=
  ⟨ ws.getD 0  0#32, ws.getD 1  0#32, ws.getD 2  0#32, ws.getD 3  0#32
  , ws.getD 4  0#32, ws.getD 5  0#32, ws.getD 6  0#32, ws.getD 7  0#32
  , ws.getD 8  0#32, ws.getD 9  0#32, ws.getD 10 0#32, ws.getD 11 0#32
  , ws.getD 12 0#32, ws.getD 13 0#32, ws.getD 14 0#32, ws.getD 15 0#32 ⟩

def wordsToMeta (ws : List Word) : Meta :=
  ⟨ws.getD 0 0#32, ws.getD 1 0#32, ws.getD 2 0#32, ws.getD 3 0#32⟩

def bytesToCV (bs : List UInt8) : CV :=
  wordsToCV (leBytesToWords 8 bs)

def bytesToBlock (bs : List UInt8) : Block :=
  wordsToBlock (leBytesToWords 16 bs)

def bytesToMeta (bs : List UInt8) : Meta :=
  wordsToMeta (leBytesToWords 4 bs)

/-- Byte-level `compress`: 32B `cv` + 64B `block` + 16B `meta` -> 64B XOF output. -/
def compressBytes (cvB blockB metaB : List UInt8) : List UInt8 :=
  wordsToLEBytes (compress (bytesToCV cvB) (bytesToBlock blockB) (bytesToMeta metaB)).toList

/-- Zero-pad a `≤ 64`-byte message into a 64-byte BLAKE3 block. -/
def padBlock (msg : List UInt8) : List UInt8 :=
  msg ++ List.replicate (64 - msg.length) 0

/-- Single-block (`≤ 64`-byte) BLAKE3 XOF output (`64` bytes; first `32` bytes = 256-bit hash). -/
def hashSingleBlock64 (msg : List UInt8) : List UInt8 :=
  let flags := CHUNK_START ||| CHUNK_END ||| ROOT
  let mt := Meta.ofU64 0#64 (BitVec.ofNat 32 msg.length) flags
  wordsToLEBytes (compress ivCV (bytesToBlock (padBlock msg)) mt).toList

/-- Single-block (`≤ 64`-byte) standard 32-byte BLAKE3 digest. -/
def hashSingleBlock32 (msg : List UInt8) : List UInt8 :=
  (hashSingleBlock64 msg).take 32

/-! ## 5. Official BLAKE3 Test Vectors (Verified by `decide`) -/

/-- Empty input `""` official 64-byte XOF output (first 32 bytes = official empty BLAKE3 hash). -/
def blake3_empty_expected64 : List UInt8 :=
  [ 0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6
  , 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49
  , 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7
  , 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62
  , 0xe0, 0x0f, 0x03, 0xe7, 0xb6, 0x9a, 0xf2, 0x6b
  , 0x7f, 0xaa, 0xf0, 0x9f, 0xcd, 0x33, 0x30, 0x50
  , 0x33, 0x8d, 0xdf, 0xe0, 0x85, 0xb8, 0xcc, 0x86
  , 0x9c, 0xa9, 0x8b, 0x20, 0x6c, 0x08, 0x24, 0x3a ]

/-- 1-byte `[0x00]` official 32-byte BLAKE3 digest (`test_vectors.json`, `input_len = 1`). -/
def blake3_len1_expected32 : List UInt8 :=
  [ 0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1
  , 0x4c, 0x88, 0x6e, 0x35, 0xaf, 0xa0, 0x36, 0x73
  , 0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1
  , 0x51, 0x02, 0x25, 0xd0, 0xf5, 0x92, 0xe2, 0x13 ]

/-- `"abc"` official 64-byte XOF output (first 32 bytes = official `"abc"` BLAKE3 hash). -/
def blake3_abc_expected64 : List UInt8 :=
  [ 0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33
  , 0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5
  , 0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03
  , 0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85
  , 0x1f, 0xb2, 0x50, 0xae, 0x73, 0x93, 0xf5, 0xd0
  , 0x28, 0x13, 0xb6, 0x5d, 0x52, 0x1a, 0x0d, 0x49
  , 0x2d, 0x9b, 0xa0, 0x9c, 0xf7, 0xce, 0x7f, 0x4c
  , 0xff, 0xd9, 0x00, 0xf2, 0x33, 0x74, 0xbf, 0x0b ]

/-- 64-byte `[0, 1, ..., 63]` official 64-byte XOF output (`test_vectors.json`, `len = 64`). -/
def blake3_len64_expected64 : List UInt8 :=
  [ 0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4
  , 0xb7, 0x88, 0x60, 0x6b, 0xd2, 0x3f, 0x46, 0xe2
  , 0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d
  , 0x1f, 0x4c, 0x6d, 0xc7, 0xf2, 0x51, 0x1b, 0x98
  , 0xfc, 0x9c, 0xc5, 0x6c, 0xb8, 0x31, 0xff, 0xe3
  , 0x3e, 0xa8, 0xe7, 0xe1, 0xd1, 0xdf, 0x09, 0xb2
  , 0x6e, 0xfd, 0x27, 0x67, 0x67, 0x00, 0x66, 0xaa
  , 0x82, 0xd0, 0x23, 0xb1, 0xdf, 0xe8, 0xab, 0x1b ]

/-- 65-byte `[0, 1, ..., 64]` official 32-byte digest (`test_vectors.json`, `input_len = 65`),
exercising 2-block chaining (`CHUNK_START` -> `CHUNK_END | ROOT`). -/
def blake3_len65_expected32 : List UInt8 :=
  [ 0xde, 0x1e, 0x5f, 0xa0, 0xbe, 0x70, 0xdf, 0x6d
  , 0x2b, 0xe8, 0xff, 0xfd, 0x0e, 0x99, 0xce, 0xaa
  , 0x8e, 0xb6, 0xe8, 0xc9, 0x3a, 0x63, 0xf2, 0xd8
  , 0xd1, 0xc3, 0x0e, 0xcb, 0x6b, 0x26, 0x3d, 0xee ]

def blockSeq64 : List UInt8 :=
  (List.range 64).map UInt8.ofNat

def abcBytes : List UInt8 := [0x61, 0x62, 0x63]

theorem blake3_empty_vector_ok :
    hashSingleBlock64 [] = blake3_empty_expected64 := by
  decide +kernel

theorem blake3_len1_vector_ok :
    hashSingleBlock32 [0] = blake3_len1_expected32 := by
  decide +kernel

theorem blake3_abc_vector_ok :
    hashSingleBlock64 abcBytes = blake3_abc_expected64 := by
  decide +kernel

theorem blake3_len64_vector_ok :
    hashSingleBlock64 blockSeq64 = blake3_len64_expected64 := by
  decide +kernel

theorem blake3_len65_chained_vector_ok :
    let cv0 := wordsToLEBytes ivCV.toList
    let mt0 := wordsToLEBytes (Meta.ofU64 0#64 64#32 CHUNK_START).toList
    let out0 := compressBytes cv0 blockSeq64 mt0
    let cv1 := out0.take 32
    let blk1 := padBlock [64]
    let mt1 := wordsToLEBytes (Meta.ofU64 0#64 1#32 (CHUNK_END ||| ROOT)).toList
    (compressBytes cv1 blk1 mt1).take 32 = blake3_len65_expected32 := by
  decide +kernel

end LeanQbe.T.Examples.Crypto.Blake3.Spec
