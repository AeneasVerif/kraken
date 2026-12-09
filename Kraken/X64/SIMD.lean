module

@[expose] public section

/-- The four dwords of an xmm register's value, from the lowest up. -/
def BitVec.toUInt32x4 (x : BitVec 128) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  (x.extractLsb' 0 32, x.extractLsb' 32 32, x.extractLsb' 64 32, x.extractLsb' 96 32)

/-- The xmm register's value with the given four dwords, from the lowest up. -/
def BitVec.ofUInt32x4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 → BitVec 128
  | (x0, x1, x2, x3) => x3 ++ x2 ++ x1 ++ x0

/-- The dword of `x` that the two-bit `selector` picks. -/
def BitVec.selectDword (x : BitVec 128) (selector : BitVec 2) : BitVec 32 :=
  let (x0, x1, x2, x3) := x.toUInt32x4
  match selector.toNat with
  | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
