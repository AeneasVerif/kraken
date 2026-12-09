module

@[expose] public section

/-- The four dwords of an xmm register's value, from the lowest up. -/
def BitVec.toBitVec32x4 (x : BitVec 128) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  (x.extractLsb' 0 32, x.extractLsb' 32 32, x.extractLsb' 64 32, x.extractLsb' 96 32)

/-- The xmm register's value with the given four dwords, from the lowest up. -/
def BitVec.ofBitVec32x4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 → BitVec 128
  | (x0, x1, x2, x3) => x3 ++ x2 ++ x1 ++ x0

/-- The dword of `x` that the two-bit `selector` picks. -/
def BitVec.selectDword (x : BitVec 128) (selector : BitVec 2) : BitVec 32 :=
  let (x0, x1, x2, x3) := x.toBitVec32x4
  match selector.toNat with
  | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

-- TODO: consider adding a `split` helper to switch representations between
-- u128, 4xu32, etc.
def BitVec.packedBinOp {w : Nat} (c : Nat) (op : BitVec c → BitVec c → BitVec c) (a b : BitVec w) : BitVec w :=
  if _ : c = 0 ∨ w < c then
    a -- Fallback/Base case (w = 0 or invalid chunk size)
  else
    -- Extract the lowest chunk
    let a_low := a.extractLsb' 0 c
    let b_low := b.extractLsb' 0 c
    let res_low := op a_low b_low

    -- Recursively process the remaining high bits
    let a_high := a.extractLsb' c (w - c)
    let b_high := b.extractLsb' c (w - c)
    let res_high := BitVec.packedBinOp c op a_high b_high

    -- Recombine: res_high is the high part, res_low is the low part
    (BitVec.append res_high res_low).setWidth _
termination_by w
decreasing_by omega

/-- Lane `i` of `v`, cut into lanes of `c` bits from the least significant end. -/
def BitVec.lane {w : Nat} (c i : Nat) (v : BitVec w) : BitVec c :=
  v.extractLsb' (c * i) c

/-- The vector of width `w` whose lane `i` of `c` bits is `f i`. -/
def BitVec.ofLanes (w c : Nat) (f : Nat → BitVec c) : BitVec w :=
  (List.range (w / c)).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w

/-- Bytes of `a` picked by the bytes of `m`, within each 16-byte block.

An index byte with its top bit set picks zero; otherwise its low four bits pick a byte. -/
def BitVec.shuffleBytes {w : Nat} (a m : BitVec w) : BitVec w :=
  BitVec.ofLanes w 8 fun i =>
    let index := m.lane 8 i
    if index.msb then 0#8 else a.lane 8 (16 * (i / 16) + index.toNat % 16)

/-- Dwords of `a` picked by `imm`, within each 16-byte block: dword `i` takes bits `2i` and `2i + 1`. -/
def BitVec.shuffleDwords {w : Nat} (a : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLanes w 32 fun i => a.lane 32 (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4)

/-- Within each 16-byte block, `hi` above `lo`, shifted right by `imm` bytes, keeping the low 16. -/
def BitVec.alignBytes {w : Nat} (hi lo : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLanes w 8 fun i =>
    let j := i % 16 + imm.toNat
    if j < 16 then lo.lane 8 (16 * (i / 16) + j)
    else if j < 32 then hi.lane 8 (16 * (i / 16) + j - 16)
    else 0#8

/-- Words from `b` where bit `i mod 8` of `imm` is set, and from `a` elsewhere. -/
def BitVec.blendWords {w : Nat} (a b : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLanes w 16 fun i => if imm.getLsbD (i % 8) then b.lane 16 i else a.lane 16 i

/-- Each lane of `c` bits of `a`, mapped by `f`. -/
def BitVec.mapLanes {w : Nat} (c : Nat) (f : BitVec c → BitVec c) (a : BitVec w) : BitVec w :=
  BitVec.ofLanes w c fun i => f (a.lane c i)

/-- Any bitwise function of three vectors, given by its truth table.

Bit `4x + 2y + z` of `imm` is the output for input bits `x` of `a`, `y` of `b`, and `z` of `c`. -/
def BitVec.ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) : BitVec w :=
  let pick (bit : Bool) (v : BitVec w) := if bit then v else ~~~v
  (List.range 8).foldl (fun acc k =>
    if imm.getLsbD k then
      acc ||| (pick (k / 4 % 2 == 1) a &&& pick (k / 2 % 2 == 1) b &&& pick (k % 2 == 1) c)
    else acc) 0#w

/-- Within each 16-byte block: two dwords of `a`, then two of `b`, each picked by two bits of `imm`. -/
def BitVec.shuffleDwordPairs {w : Nat} (a b : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLanes w 128 fun block =>
    let a := a.lane 128 block
    let b := b.lane 128 block
    .ofBitVec32x4 (a.selectDword (imm.extractLsb' 0 2), a.selectDword (imm.extractLsb' 2 2),
                 b.selectDword (imm.extractLsb' 4 2), b.selectDword (imm.extractLsb' 6 2))

/-- Lanes of `c` bits picked from two tables by the lanes of `idx`.

The number of lanes per vector must be a power of two. An index's low bits pick a lane, and the
next bit up picks `b` over `a`. -/
def BitVec.permute2 {w : Nat} (c : Nat) (idx a b : BitVec w) : BitVec w :=
  let laneCount := w / c
  let laneMask := laneCount - 1
  let tableBit := laneCount
  BitVec.ofLanes w c fun j =>
    let index := (idx.lane c j).toNat
    let table := if index &&& tableBit == 0 then a else b
    table.lane c (index &&& laneMask)
