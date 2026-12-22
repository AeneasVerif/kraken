module

public import JasminRISCV.Decl

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Jasmin-lang Word and AES Operations (`word.v`, `waes.v`)

Faithful Lean 4 translation of the word-level operations from `proofs/lang/word.v` and
`proofs/lang/waes.v` used by `riscv_instr_decl.v` and `riscv.v`.

Important: Upstream Jasmin targets Rocq 9.0/9.3 (`default.nix:24-41`), where `Stdlib.ZArith`
defines:
- `Z.modulo a 0 = a` (`Z.mod_0_r`, used by `wmod` / `riscv_remu_semi`)
- `Z.rem a 0 = a` (used by `wmodi` / `riscv_rem_semi`)
- `Z.div a 0 = 0`, `Z.quot a 0 = 0`, floor vs truncated-toward-zero division for `q ≠ 0`.
We preserve these exact Rocq 9.x semantics (verified by `JasminRISCV/rocq/Equiv.v`).
-/

@[expose] public section

namespace JasminRISCV

namespace Word

/-- Unsigned integer value of a word (`wunsigned` in `word.v`). -/
@[simp] def wunsigned {ws : WSize} (w : BitVec ws.bits) : Int :=
  (w.toNat : Int)

/-- Signed integer value of a word (`wsigned` in `word.v`). -/
@[simp] def wsigned {ws : WSize} (w : BitVec ws.bits) : Int :=
  w.toInt

/-- Word representation of an integer modulo `2^ws.bits` (`wrepr` in `word.v`). -/
@[simp] def wrepr (ws : WSize) (z : Int) : BitVec ws.bits :=
  BitVec.ofInt ws.bits z

/-- Word less-than (`wlt` in `word.v`). -/
@[simp] def wlt {ws : WSize} (sg : Signedness) (x y : BitVec ws.bits) : Bool :=
  match sg with
  | .unsigned => decide (wunsigned x < wunsigned y)
  | .signed   => decide (wsigned x < wsigned y)

/-- Word less-than-or-equal (`wle` in `word.v`). -/
@[simp] def wle {ws : WSize} (sg : Signedness) (x y : BitVec ws.bits) : Bool :=
  match sg with
  | .unsigned => decide (wunsigned x ≤ wunsigned y)
  | .signed   => decide (wsigned x ≤ wsigned y)

/-- Bitwise complement (`wnot` in `word.v`). -/
@[simp] def wnot {ws : WSize} (w : BitVec ws.bits) : BitVec ws.bits :=
  w ^^^ BitVec.allOnes ws.bits

/-- Zero extension (`zero_extend` in `word.v`). -/
@[simp] def zeroExtend (ws : WSize) {ws' : WSize} (w : BitVec ws'.bits) : BitVec ws.bits :=
  wrepr ws (wunsigned w)

/-- Sign extension (`sign_extend` in `word.v`). -/
@[simp] def signExtend (ws : WSize) {ws' : WSize} (w : BitVec ws'.bits) : BitVec ws.bits :=
  wrepr ws (wsigned w)

/-- Logical shift right (`wshr` in `word.v`, using `Z.shiftr` on `wunsigned`). -/
def wshr {ws : WSize} (x : BitVec ws.bits) (n : Int) : BitVec ws.bits :=
  let m := min (ws.bits : Int) n
  if m ≤ 0 then x
  else wrepr ws (wunsigned x / (2 : Int) ^ m.toNat)

/-- Logical shift left (`wshl` in `word.v`, using `Z.shiftl` on `wunsigned`). -/
def wshl {ws : WSize} (x : BitVec ws.bits) (n : Int) : BitVec ws.bits :=
  let m := min (ws.bits : Int) n
  if m ≤ 0 then x
  else wrepr ws (wunsigned x * (2 : Int) ^ m.toNat)

/-- Arithmetic shift right (`wsar` in `word.v`, using `Z.shiftr` on `wsigned`).
In Coq, `Z.shiftr z n` for `n ≥ 0` is floor division `z / 2^n` (`Int.fdiv`). -/
def wsar {ws : WSize} (x : BitVec ws.bits) (n : Int) : BitVec ws.bits :=
  let m := min (ws.bits : Int) n
  if m ≤ 0 then x
  else wrepr ws (Int.fdiv (wsigned x) ((2 : Int) ^ m.toNat))

/-- High word of `2w`-bit product (`high_bits` in `word.v`). -/
def highBits (ws : WSize) (n : Int) : BitVec ws.bits :=
  wrepr ws (Int.fdiv n ((2 : Int) ^ ws.bits))

/-- Unsigned high multiply (`wmulhu` in `word.v`). -/
def wmulhu {ws : WSize} (x y : BitVec ws.bits) : BitVec ws.bits :=
  highBits ws (wunsigned x * wunsigned y)

/-- Signed high multiply (`wmulhs` in `word.v`). -/
def wmulhs {ws : WSize} (x y : BitVec ws.bits) : BitVec ws.bits :=
  highBits ws (wsigned x * wsigned y)

/-- Signed-unsigned high multiply (`wmulhsu` in `word.v`). -/
def wmulhsu {ws : WSize} (x y : BitVec ws.bits) : BitVec ws.bits :=
  highBits ws (wsigned x * wunsigned y)

/-- Coq's `Z.div` (`p / 0 = 0`; floor division `Int.fdiv` for `q ≠ 0`). -/
@[simp] def zDiv (p q : Int) : Int :=
  if q = 0 then 0 else Int.fdiv p q

/-- Rocq 9.x `Z.modulo` (`p mod 0 = p`, matching `Stdlib.ZArith.Z.mod_0_r` as used by
upstream Jasmin on Rocq 9.0/9.3; floor modulo `Int.fmod` for `q ≠ 0`). -/
@[simp] def zModulo (p q : Int) : Int :=
  if q = 0 then p else Int.fmod p q

/-- Coq's `Z.quot` (`Z.quot p 0 = 0`; truncated-toward-zero `Int.tdiv`). -/
@[simp] def zQuot (p q : Int) : Int :=
  if q = 0 then 0 else Int.tdiv p q

/-- Coq's `Z.rem` (`Z.rem p 0 = p`; truncated-toward-zero `Int.tmod`). -/
@[simp] def zRem (p q : Int) : Int :=
  if q = 0 then p else Int.tmod p q

/-- Unsigned word division (`wdiv` in `word.v`). -/
def wdiv {ws : WSize} (p q : BitVec ws.bits) : BitVec ws.bits :=
  wrepr ws (zDiv (wunsigned p) (wunsigned q))

/-- Signed word division (`wdivi` in `word.v`). -/
def wdivi {ws : WSize} (p q : BitVec ws.bits) : BitVec ws.bits :=
  wrepr ws (zQuot (wsigned p) (wsigned q))

/-- Unsigned word modulo (`wmod` in `word.v`).
Note: `wmod p 0 = p` under Rocq 9.x `Stdlib.ZArith.Z.mod_0_r`. -/
def wmod {ws : WSize} (p q : BitVec ws.bits) : BitVec ws.bits :=
  wrepr ws (zModulo (wunsigned p) (wunsigned q))

/-- Signed word remainder (`wmodi` in `word.v`).
Note: `wmodi p 0 = p` because Coq's `Z.rem p 0 = p`! -/
def wmodi {ws : WSize} (p q : BitVec ws.bits) : BitVec ws.bits :=
  wrepr ws (zRem (wsigned p) (wsigned q))

/-- Extract `ve.bits`-wide chunk at index `i` (`subword (i * ve) ve w` in `word.v`). -/
def subword {ws : WSize} (bitOff : Nat) (ve : WSize) (w : BitVec ws.bits) : BitVec ve.bits :=
  wrepr ve ((wunsigned w) / (2 : Int) ^ bitOff)

/-- Split word into `ve`-sized lanes, LSB first (`split_vec` in `word.v`). -/
def splitVec (ws ve : WSize) (w : BitVec ws.bits) : List (BitVec ve.bits) :=
  let count := ws.bits / ve.bits + ws.bits % ve.bits
  (List.range count).map fun i => subword (i * ve.bits) ve w

/-- Concatenate little-endian list of `ve`-sized lanes into `ws'` (`make_vec` in `word.v`). -/
def wcatR (ve : WSize) (xs : List (BitVec ve.bits)) : Int :=
  xs.foldr (fun x acc => acc * (2 : Int) ^ ve.bits + wunsigned x) 0

/-- Pack lanes into a `ws'`-bit word (`make_vec` in `word.v`). -/
def makeVec (ve ws' : WSize) (xs : List (BitVec ve.bits)) : BitVec ws'.bits :=
  wrepr ws' (wcatR ve xs)

/-- Little-endian byte encoding (`LE.encode` in `memory_model.v`). -/
def leEncode {ws : WSize} (w : BitVec ws.bits) : List (BitVec 8) :=
  splitVec ws .u8 w

/-- Little-endian byte decoding (`LE.decode` in `memory_model.v`). -/
def leDecode (ws : WSize) (bs : List (BitVec 8)) : BitVec ws.bits :=
  makeVec .u8 ws bs

/-! ## AES Primitives (`proofs/lang/waes.v`) -/

namespace Waes

def sboxTable : Array Nat :=
  #[ 99, 124, 119, 123, 242, 107, 111, 197,  48,   1, 103,  43, 254, 215, 171, 118,
    202, 130, 201, 125, 250,  89,  71, 240, 173, 212, 162, 175, 156, 164, 114, 192,
    183, 253, 147,  38,  54,  63, 247, 204,  52, 165, 229, 241, 113, 216,  49,  21,
      4, 199,  35, 195,  24, 150,   5, 154,   7,  18, 128, 226, 235,  39, 178, 117,
      9, 131,  44,  26,  27, 110,  90, 160,  82,  59, 214, 179,  41, 227,  47, 132,
     83, 209,   0, 237,  32, 252, 177,  91, 106, 203, 190,  57,  74,  76,  88, 207,
    208, 239, 170, 251,  67,  77,  51, 133,  69, 249,   2, 127,  80,  60, 159, 168,
     81, 163,  64, 143, 146, 157,  56, 245, 188, 182, 218,  33,  16, 255, 243, 210,
    205,  12,  19, 236,  95, 151,  68,  23, 196, 167, 126,  61, 100,  93,  25, 115,
     96, 129,  79, 220,  34,  42, 144, 136,  70, 238, 184,  20, 222,  94,  11, 219,
    224,  50,  58,  10,  73,   6,  36,  92, 194, 211, 172,  98, 145, 149, 228, 121,
    231, 200,  55, 109, 141, 213,  78, 169, 108,  86, 244, 234, 101, 122, 174,   8,
    186, 120,  37,  46,  28, 166, 180, 198, 232, 221, 116,  31,  75, 189, 139, 138,
    112,  62, 181, 102,  72,   3, 246,  14,  97,  53,  87, 185, 134, 193,  29, 158,
    225, 248, 152,  17, 105, 217, 142, 148, 155,  30, 135, 233, 206,  85,  40, 223,
    140, 161, 137,  13, 191, 230,  66, 104,  65, 153,  45,  15, 176,  84, 187,  22 ]

def invSboxTable : Array Nat :=
  #[ 82,   9, 106, 213,  48,  54, 165,  56, 191,  64, 163, 158, 129, 243, 215, 251,
    124, 227,  57, 130, 155,  47, 255, 135,  52, 142,  67,  68, 196, 222, 233, 203,
     84, 123, 148,  50, 166, 194,  35,  61, 238,  76, 149,  11,  66, 250, 195,  78,
      8,  46, 161, 102,  40, 217,  36, 178, 118,  91, 162,  73, 109, 139, 209,  37,
    114, 248, 246, 100, 134, 104, 152,  22, 212, 164,  92, 204,  93, 101, 182, 146,
    108, 112,  72,  80, 253, 237, 185, 218,  94,  21,  70,  87, 167, 141, 157, 132,
    144, 216, 171,   0, 140, 188, 211,  10, 247, 228,  88,   5, 184, 179,  69,   6,
    208,  44,  30, 143, 202,  63,  15,   2, 193, 175, 189,   3,   1,  19, 138, 107,
     58, 145,  17,  65,  79, 103, 220, 234, 151, 242, 207, 206, 240, 180, 230, 115,
    150, 172, 116,  34, 231, 173,  53, 133, 226, 249,  55, 232,  28, 117, 223, 110,
     71, 241,  26, 113,  29,  41, 197, 137, 111, 183,  98,  14, 170,  24, 190,  27,
    252,  86,  62,  75, 198, 210, 121,  32, 154, 219, 192, 254, 120, 205,  90, 244,
     31, 221, 168,  51, 136,   7, 199,  49, 177,  18,  16,  89,  39, 128, 236,  95,
     96,  81, 127, 169,  25, 181,  74,  13,  45, 229, 122, 159, 147, 201, 156, 239,
    160, 224,  59,  77, 174,  42, 245, 176, 200, 235, 187,  60, 131,  83, 153,  97,
     23,  43,   4, 126, 186, 119, 214,  38, 225, 105,  20,  99,  85,  33,  12, 125 ]

/-- Forward AES S-box (`waes.Sbox`). -/
def sbox (v : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (sboxTable.getD v.toNat 0)

/-- Inverse AES S-box (`waes.InvSbox`). -/
def invSbox (v : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (invSboxTable.getD v.toNat 0)

/-- `GF(2^8)` multiply by `x` (`xt2` in `waes.v`). -/
def xt2 (x : BitVec 8) : BitVec 8 :=
  (x <<< 1) ^^^ (if x.msb then 0x1b#8 else 0#8)

/-- `GF(2^8)` multiply by `x + 1` (`xt3` in `waes.v`). -/
def xt3 (x : BitVec 8) : BitVec 8 :=
  x ^^^ xt2 x

/-- `GF(2^8)` multiply by little-endian bit sequence (`gfmul` in `waes.v`). -/
def gfmul (x : BitVec 8) (y : List Bool) : BitVec 8 :=
  (y.foldl (fun (r, acc) b => (if b then r ^^^ acc else r, xt2 acc)) (0#8, x)).1

def gfmul9 (x : BitVec 8) : BitVec 8 := gfmul x [true, false, false, true]
def gfmulB (x : BitVec 8) : BitVec 8 := gfmul x [true, true, false, true]
def gfmulD (x : BitVec 8) : BitVec 8 := gfmul x [true, false, true, true]
def gfmulE (x : BitVec 8) : BitVec 8 := gfmul x [false, true, true, true]

/-- Forward AES MixColumn on 32-bit word (`mix_column_fwd` in `waes.v`). -/
def mixColumnFwd (x : BitVec 32) : BitVec 32 :=
  match splitVec .u32 .u8 x with
  | [a, b, c, d] =>
    makeVec .u8 .u32
      [ xt2 a ^^^ xt3 b ^^^ c ^^^ d,
        a ^^^ xt2 b ^^^ xt3 c ^^^ d,
        a ^^^ b ^^^ xt2 c ^^^ xt3 d,
        xt3 a ^^^ b ^^^ c ^^^ xt2 d ]
  | _ => 0#32

/-- Inverse AES MixColumn on 32-bit word (`mix_column_inv` in `waes.v`). -/
def mixColumnInv (x : BitVec 32) : BitVec 32 :=
  match splitVec .u32 .u8 x with
  | [a, b, c, d] =>
    makeVec .u8 .u32
      [ gfmulE a ^^^ gfmulB b ^^^ gfmulD c ^^^ gfmul9 d,
        gfmul9 a ^^^ gfmulE b ^^^ gfmulB c ^^^ gfmulD d,
        gfmulD a ^^^ gfmul9 b ^^^ gfmulE c ^^^ gfmulB d,
        gfmulB a ^^^ gfmulD b ^^^ gfmul9 c ^^^ gfmulE d ]
  | _ => 0#32

end Waes

end Word

end JasminRISCV
