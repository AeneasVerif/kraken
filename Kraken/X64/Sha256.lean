module

@[expose] public section

/-- The four dwords of an xmm register's value, from the lowest up. -/
def BitVec.toUInt32x4 (x : BitVec 128) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  (x.extractLsb' 0 32, x.extractLsb' 32 32, x.extractLsb' 64 32, x.extractLsb' 96 32)

/-- The xmm register's value with the given four dwords, from the lowest up. -/
def BitVec.ofUInt32x4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 → BitVec 128
  | (x0, x1, x2, x3) => x3 ++ x2 ++ x1 ++ x0

namespace Sha256

/-- The round mixing of the first working word. -/
def Sigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- The round mixing of the fifth working word. -/
def Sigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- The message-schedule mixing of the word fifteen places back. -/
def sigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3

/-- The message-schedule mixing of the word two places back. -/
def sigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

scoped notation "Σ₀" => Sigma0
scoped notation "Σ₁" => Sigma1
scoped notation "σ₀" => sigma0
scoped notation "σ₁" => sigma1

/-- Bit by bit, `y` where `x` is set and `z` elsewhere. -/
def ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)

/-- Bit by bit, the value at least two of the three words agree on. -/
def maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The eight working words. -/
@[ext] structure WorkingVars where
  (a b c d e f g h : BitVec 32)
  deriving DecidableEq, Repr

/-- One round, with round constant `kt` and message word `wt`. -/
def WorkingVars.iteration (kt wt : BitVec 32) (v : WorkingVars) : WorkingVars :=
  let T1 := v.h + Σ₁ v.e + ch v.e v.f v.g + kt + wt
  let T2 := Σ₀ v.a + maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1,
    d := v.c, c := v.b, b := v.a, a := T1 + T2 }

/-- Two rounds, the state split as `sha256rnds2` holds it.

The source holds A, B, E, F and the destination C, D, G, H, from the top dword down.
The two low dwords of `wk` hold the message words already added to their round constants.
The result holds the new A, the previous A, the new E, and the previous E, from the top down. -/
def rounds2 (cdgh abef wk : BitVec 128) : BitVec 128 :=
  let (f, e, b, a) := abef.toUInt32x4
  let (h, g, d, c) := cdgh.toUInt32x4
  let (wk0, wk1, _, _) := wk.toUInt32x4
  let v : WorkingVars := { a, b, c, d, e, f, g, h }
  let v := (v.iteration 0 wk0).iteration 0 wk1
  .ofUInt32x4 (v.f, v.e, v.b, v.a)

/-- The first half of four schedule steps: each word plus the mixing of the next one.

The destination holds words 0 to 3, and the source's low dword holds word 4. -/
def msg1 (w0123 w4 : BitVec 128) : BitVec 128 :=
  let (w0, w1, w2, w3) := w0123.toUInt32x4
  let (w4, _, _, _) := w4.toUInt32x4
  .ofUInt32x4 (w0 + σ₀ w1, w1 + σ₀ w2, w2 + σ₀ w3, w3 + σ₀ w4)

/-- The second half of four schedule steps.

The destination holds the partial sums, and the source's two top dwords hold words 14 and 15.
Each new word feeds the one two places later. -/
def msg2 (sums w : BitVec 128) : BitVec 128 :=
  let (s0, s1, s2, s3) := sums.toUInt32x4
  let (_, _, w14, w15) := w.toUInt32x4
  let w16 := s0 + σ₁ w14
  let w17 := s1 + σ₁ w15
  let w18 := s2 + σ₁ w16
  let w19 := s3 + σ₁ w17
  .ofUInt32x4 (w16, w17, w18, w19)

end Sha256
