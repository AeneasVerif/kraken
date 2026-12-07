/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Wire
public import LeanQbe.T.Native.NatBytes

/-!
# `LIA1` Problem & Certificate Encoder + Benchmark Problem Generators
(`GrindCheckers.Cutsat.CertGen`)

Pure Lean encoders for `LIA1` problems (`encodeProb`) and `LIAC` certificates (`encodeCertFast`,
`encodeCertBn`), plus generators for all scaling benchmark families:
1. Weighted LIA cycles (`genWeightedCycle n`): `n ∈ {6, 12, 20, 35, 50}`
2. Exponential-weight BigNum LIA cycles (`genExpWeightCycle n`): exercises `LcnfC0BigNum` Mode 1
   with multi-limb weights (`> 2^64`)!
3. Divisibility chains (`genDvdChain n d`): `n ∈ {10, 25, 50}` exercising `OP_DVD_COMB`
4. Cooper thin-band splits (`genCooperThinBand`, `genCooperSplitTree`): exercising `OP_CEIL_DIV`,
   `OP_DVD_COMB`, `OP_DVD_TIGHT`, and iterative `OP_BRANCH` stack splits!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open LeanQbe.T.Native

/-! ## 1. Low-Level Little-Endian `u64` / `i64` / `BigInt` Encoding -/

/-- Append a `UInt64` in little-endian order to a `ByteArray`. -/
@[expose] public def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  let b0 : UInt8 := (v &&& 0xff).toUInt8
  let b1 : UInt8 := ((v >>> 8) &&& 0xff).toUInt8
  let b2 : UInt8 := ((v >>> 16) &&& 0xff).toUInt8
  let b3 : UInt8 := ((v >>> 24) &&& 0xff).toUInt8
  let b4 : UInt8 := ((v >>> 32) &&& 0xff).toUInt8
  let b5 : UInt8 := ((v >>> 40) &&& 0xff).toUInt8
  let b6 : UInt8 := ((v >>> 48) &&& 0xff).toUInt8
  let b7 : UInt8 := ((v >>> 56) &&& 0xff).toUInt8
  (((((((ba.push b0).push b1).push b2).push b3).push b4).push b5).push b6).push b7

/-- Encode a signed `Int` (fitting in `i64`) as a two's-complement `UInt64`. -/
@[expose] public def intToU64 (x : Int) : UInt64 :=
  UInt64.ofBitVec (BitVec.ofInt 64 x)

/-- Encode a `List UInt64` as a `ByteArray`. -/
@[expose] public def wordsToByteArray (ws : List UInt64) : ByteArray :=
  ws.foldl pushU64LE (ByteArray.emptyWithCapacity (8 * ws.length))

/-- Convert a `Nat` to base-`2^64` little-endian `UInt64` limbs. -/
@[expose] public def natToLimbsAux : Nat → Nat → List UInt64
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else UInt64.ofNat (n % 2 ^ 64) :: natToLimbsAux fuel (n / 2 ^ 64)

/-- Base-`2^64` little-endian limb list of `n : Nat`. -/
@[expose] public def natToLimbs (n : Nat) : List UInt64 :=
  natToLimbsAux (n.log2 / 64 + 2) n

/-- Encode an arbitrary `Int` in `LIAC` Mode 1 wire format: `(neg | (nlimbs << 1)) :: limbs`. -/
@[expose] public def encodeSbn (x : Int) : List UInt64 :=
  if x == 0 then [0]
  else
    let neg : UInt64 := if x < 0 then 1 else 0
    let limbs := natToLimbs x.natAbs
    let hdr : UInt64 := neg ||| (UInt64.ofNat limbs.length <<< 1)
    hdr :: limbs

/-! ## 2. `LIA1` Problem Encoder -/

/-- Encode a `LIA1` problem `(nVars, hyps)` as `u64` words. -/
@[expose] public def encodeProbWords (nVars : Nat) (hyps : List LiaHyp) : List UInt64 :=
  let w0 : UInt64 := UInt64.ofNat LIA_PROB_MAGIC ||| (UInt64.ofNat nVars <<< 32)
  let w1 : UInt64 := UInt64.ofNat hyps.length
  let body := hyps.foldl (fun acc h =>
    let hw0 : UInt64 := UInt64.ofNat (h.kind % 256) ||| (UInt64.ofNat h.terms.length <<< 8)
    let hw1 : UInt64 := intToU64 h.const
    let hw2 : UInt64 := UInt64.ofNat h.div
    let twords := h.terms.foldl (fun tacc (v, c) =>
      tacc.push (UInt64.ofNat v) |>.push (intToU64 c)) #[]
    (((acc.push hw0).push hw1).push hw2) ++ twords) #[w0, w1]
  body.toList

/-- Encode a `LIA1` problem `(nVars, hyps)` as a `ByteArray`. -/
@[expose] public def encodeProb (nVars : Nat) (hyps : List LiaHyp) : ByteArray :=
  wordsToByteArray (encodeProbWords nVars hyps)

/-! ## 3. `LIAC` Certificate Encoders (Mode 0 Fast & Mode 1 BigNum) -/

/-- Abstract certificate step for both Mode 0 and Mode 1. -/
public inductive LiaStep where
  | farkas (outKind : Nat) (entries : List (Nat × Int))
  | ceilDiv (srcId : Nat) (d : Nat)
  | dvdComb (dNew : Nat) (reduce : Bool) (entries : List (Nat × Int × Nat))
  | dvdTight (idDvd idLe : Nat) (t : Int) (g : Nat)
  | branch (const : Int) (terms : List (Nat × Int))
  | unsat (id : Nat)
  deriving Repr

/-- Encode a single `LiaStep` in Mode 0 (`i64`) word format. -/
@[expose] public def encodeStepFast : LiaStep → List UInt64
  | .farkas ok es =>
    let head := [UInt64.ofNat OP_FARKAS, UInt64.ofNat ok, UInt64.ofNat es.length]
    head ++ es.flatMap (fun (id, w) => [UInt64.ofNat id, intToU64 w])
  | .ceilDiv sid d =>
    [UInt64.ofNat OP_CEIL_DIV, UInt64.ofNat sid, UInt64.ofNat d]
  | .dvdComb dNew red es =>
    let head := [UInt64.ofNat OP_DVD_COMB, UInt64.ofNat dNew, if red then 1 else 0,
      UInt64.ofNat es.length]
    head ++ es.flatMap (fun (id, w, q) => [UInt64.ofNat id, intToU64 w, UInt64.ofNat q])
  | .dvdTight idD idL t g =>
    [UInt64.ofNat OP_DVD_TIGHT, UInt64.ofNat idD, UInt64.ofNat idL, intToU64 t, UInt64.ofNat g]
  | .branch c ts =>
    let head := [UInt64.ofNat OP_BRANCH, intToU64 c, UInt64.ofNat ts.length]
    head ++ ts.flatMap (fun (v, cf) => [UInt64.ofNat v, intToU64 cf])
  | .unsat id =>
    [UInt64.ofNat OP_UNSAT, UInt64.ofNat id]

/-- Encode a complete Mode 0 (`i64`/`i128` fast path) `LIAC` certificate. -/
@[expose] public def encodeCertFast (maxFacts maxDepth : Nat) (steps : List LiaStep) : ByteArray :=
  let hdr := [UInt64.ofNat LIA_CERT_MAGIC, 0, UInt64.ofNat maxFacts, UInt64.ofNat maxDepth]
  wordsToByteArray (hdr ++ steps.flatMap encodeStepFast)

/-- Encode a single `LiaStep` in Mode 1 (`LcnfC0BigNum`) word format. -/
@[expose] public def encodeStepBn : LiaStep → List UInt64
  | .farkas ok es =>
    let head := [UInt64.ofNat OP_FARKAS, UInt64.ofNat ok, UInt64.ofNat es.length]
    head ++ es.flatMap (fun (id, w) => UInt64.ofNat id :: encodeSbn w)
  | .ceilDiv sid d =>
    [UInt64.ofNat OP_CEIL_DIV, UInt64.ofNat sid] ++ encodeSbn (Int.ofNat d)
  | .dvdComb dNew red es =>
    [UInt64.ofNat OP_DVD_COMB] ++ encodeSbn (Int.ofNat dNew) ++
      [if red then 1 else 0, UInt64.ofNat es.length] ++
      es.flatMap (fun (id, w, q) =>
        (UInt64.ofNat id :: encodeSbn w) ++ encodeSbn (Int.ofNat q))
  | .dvdTight idD idL t g =>
    [UInt64.ofNat OP_DVD_TIGHT, UInt64.ofNat idD, UInt64.ofNat idL] ++
      encodeSbn t ++ encodeSbn (Int.ofNat g)
  | .branch c ts =>
    ([UInt64.ofNat OP_BRANCH] ++ encodeSbn c ++ [UInt64.ofNat ts.length]) ++
      ts.flatMap (fun (v, cf) => UInt64.ofNat v :: encodeSbn cf)
  | .unsat id =>
    [UInt64.ofNat OP_UNSAT, UInt64.ofNat id]

/-- Encode a complete Mode 1 (`LcnfC0BigNum`) `LIAC` certificate. -/
@[expose] public def encodeCertBn (maxFacts maxLimbs maxDepth : Nat)
    (steps : List LiaStep) : ByteArray :=
  let param : UInt64 := UInt64.ofNat maxLimbs ||| (UInt64.ofNat maxDepth <<< 32)
  let hdr := [UInt64.ofNat LIA_CERT_MAGIC, 1, UInt64.ofNat maxFacts, param]
  wordsToByteArray (hdr ++ steps.flatMap encodeStepBn)

/-! ## 4. Benchmark & Test Problem Generators -/

/-- Weighted LIA cycle (`n ≥ 3`), matching `bench_grind_kernel2.lean`:
- `h_i` (`i < n - 1`): `3 * x_i - 2 * x_{i+1} - x_{(i+2)%n} - 1 ≤ 0`
- `h_{n-1}`: `3 * x_{n-1} - 2 * x_0 - x_1 + (n + 5) ≤ 0`
Sum with all weights `1` gives `6 ≤ 0` (`OP_FARKAS` + `OP_UNSAT`). -/
@[expose] public def genWeightedCycle (n : Nat) : Nat × List LiaHyp × List LiaStep :=
  let hyps := (List.range n).map fun i =>
    let j := (i + 1) % n
    let k := (i + 2) % n
    let c : Int := if i + 1 < n then -1 else Int.ofNat (n + 5)
    ⟨KIND_LE, 0, c, [(i, 3), (j, -2), (k, -1)]⟩
  let entries := (List.range n).map fun i => (i, (1 : Int))
  let steps := [.farkas KIND_LE entries, .unsat n]
  (n, hyps, steps)

/-- Exponential-weight LIA cycle (`n ≥ 2`) whose Farkas weights grow as `2^{n-1-i} * 3^i`:
- `h_i` (`i < n - 1`): `3 * x_i - 2 * x_{i+1} ≤ 0`
- `h_{n-1}`: `2 * x_{n-1} - 3 * x_0 + 1 ≤ 0` (wait: `3^{n-1} * x_0 ≤ 2^{n-1} * x_{n-1}`!)
Even cleaner:
- `h_i` (`i < n - 1`): `2 * x_i - 3 * x_{i+1} ≤ 0` (multiply by `2^{n-1-i} * 3^i` → `2^n x_0 -
3^{n-1} * 2 x_{n-1}`? Wait:
  weight `w_i = 2^{n - 1 - i} * 3^i`:
  - coeff of `x_0`: `2 * w_0 = 2^n`
  - coeff of `x_i` (`0 < i < n - 1`): `-3 * w_{i-1} + 2 * w_i = -3 * 2^{n-i} * 3^{i-1} + 2 *
  2^{n-1-i} * 3^i = 0`!
  - coeff of `x_{n-1}`: `-3 * w_{n-2} = -3 * 2 * 3^{n-2} = -2 * 3^{n-1}`!
  Wait: to keep `h_{n-1}`'s input coefficients small `i64` (so `probBA` is tiny!), use a
  2-stage chain of `m` steps of `2 * x_i - 3 * x_{i+1} ≤ 0`, plus `3 * y_i - 2 * y_{i+1} ≤ 0`
  returning from `x_m` back to `x_0`!
  Check THAT:
  - `h_i` (`0 ≤ i < m`): `2 * x_i - 3 * x_{i+1} ≤ 0` with weight `w_i = 3^{m - 1 - i} * 2^i`?
    Check telescoping:
    - `i = 0`: `+2 * 3^{m-1} * x_0 - 3^m * x_1`
    - `i = 1`: `+2 * 3^{m-2} * 2 * x_1 - ...` — wait! For `x_{i+1}` to cancel:
      `-3 * w_i + 2 * w_{i+1} = 0` → `w_{i+1} / w_i = 3 / 2`, so `w_i = 2^{m - 1 - i} * 3^i`!
      Then sum of `h_0 .. h_{m-1}` is:
      `2^m * x_0 - 3^m * x_m ≤ 0`!
  - Return half (`m ≤ i < 2m`): `3 * x_i - 2 * x_{(i+1) % 2m} + (if i = 2m - 1 then 1 else 0) ≤ 0`
    with weight `u_j = 3^{m - 1 - j} * 2^j` (`j = i - m`)!
    Check telescoping of return half:
    - `j = 0` (`i = m`): `+3 * 3^{m-1} * x_m - 2 * 3^{m-1} * x_{m+1}`
    - `-2 * u_j + 3 * u_{j+1} = -2 * 3^{m-1-j} * 2^j + 3 * 3^{m-2-j} * 2^{j+1} = 0`!
    - Last term (`j = m - 1`): `-2 * 2^{m-1} * x_0 + 2^{m-1} * 1 = -2^m * x_0 + 2^{m-1}`!
  - **TOTAL SUM OF ALL `2m` INEQUALITIES:**
    `(2^m x_0 - 3^m x_m) + (3^m x_m - 2^m x_0 + 2^{m-1}) = 2^{m-1} ≤ 0`!!
  - ALL input coefficients are in `{-3, -2, 2, 3}`, constants in `{0, 1}`, YET at `m = 45`
    (`n = 90` vars), the Farkas weights reach `3^{44} ≈ 9.8 × 10^{20} > 2^{69}` (2 limbs),
    forcing Mode 1 (`LcnfC0BigNum`)!! -/
@[expose] public def genExpWeightCycle (halfN : Nat) : Nat × List LiaHyp × List LiaStep :=
  let n := 2 * halfN
  let fwdHyps := (List.range halfN).map fun i =>
    ⟨KIND_LE, 0, 0, [(i, 2), (i + 1, -3)]⟩
  let bwdHyps := (List.range halfN).map fun j =>
    let i := halfN + j
    let nxt := (i + 1) % n
    let c : Int := if j + 1 < halfN then 0 else 1
    ⟨KIND_LE, 0, c, [(i, 3), (nxt, -2)]⟩
  let fwdEntries := (List.range halfN).map fun i =>
    (i, Int.ofNat (2 ^ (halfN - 1 - i) * 3 ^ i))
  let bwdEntries := (List.range halfN).map fun j =>
    (halfN + j, Int.ofNat (3 ^ (halfN - 1 - j) * 2 ^ j))
  let steps := [.farkas KIND_LE (fwdEntries ++ bwdEntries), .unsat n]
  (n, fwdHyps ++ bwdHyps, steps)

/-- Divisibility chain (`n ≥ 2`, `d ≥ 2`):
- `h_i` (`i < n - 1`): `d ∣ (x_i - x_{i+1})`
- `h_{n-1}`: `d ∣ (x_{n-1} - x_0 + 1)`
One batched `OP_DVD_COMB` with weights `1` derives `d ∣ 1` → `OP_UNSAT`! -/
@[expose] public def genDvdChain (n d : Nat) : Nat × List LiaHyp × List LiaStep :=
  let hyps := (List.range n).map fun i =>
    let nxt := (i + 1) % n
    let c : Int := if i + 1 < n then 0 else 1
    ⟨KIND_DVD, d, c, [(i, 1), (nxt, -1)]⟩
  let entries := (List.range n).map fun i => (i, (1 : Int), 1)
  let steps := [.dvdComb d true entries, .unsat n]
  (n, hyps, steps)

/-- Cooper thin-band split benchmark (`k ≥ 2` splits, `d ≥ 3` modulus):
Variables `x, y` (`nVars = 2`):
- `h_0`: `d ∣ (x - 1)`  (so `x ≡ 1 (mod d)`)
- `h_1`: `d * y - x + 2 ≤ 0`  (so `x ≥ d * y + 2`)
- `h_2`: `x - d * y - d ≤ 0`  (so `x ≤ d * y + d`)
Wait: `d * y + 2 ≤ x ≤ d * y + d`, so `x - d * y ∈ [2, d]`!
None of `{2, ..., d}` is `≡ 1 (mod d)`!
Proof using `OP_DVD_TIGHT` + `OP_FARKAS` + `OP_UNSAT` (0 branches!):
- `h_0`: `d ∣ (x - 1)`, `h_2`: `x - d*y - d ≤ 0`.
  Wait: `h_2 - 1 * h_0 = -d*y - (d - 1)` has variable coeffs divisible by `d`, constant `-(d-1) ≡ 1
  (mod d)`!
  So `OP_DVD_TIGHT(h_0, h_2, t = 1, g = d)` tightens `h_2` by `delta = d - 1`:
  `x - d*y - d + (d - 1) = x - d*y - 1 ≤ 0` (i.e. `x ≤ d*y + 1`)!
- Then `OP_FARKAS(h_1 + tight)` gives `(d*y - x + 2) + (x - d*y - 1) = 1 ≤ 0` → `OP_UNSAT`! -/
@[expose] public def genCooperTight (d : Nat) : Nat × List LiaHyp × List LiaStep :=
  let h0 : LiaHyp := ⟨KIND_DVD, d, -1, [(0, 1)]⟩
  let h1 : LiaHyp := ⟨KIND_LE, 0, 2, [(1, Int.ofNat d), (0, -1)]⟩
  let h2 : LiaHyp := ⟨KIND_LE, 0, -(Int.ofNat d), [(0, 1), (1, -(Int.ofNat d))]⟩
  let steps : List LiaStep := [
    .dvdTight 0 2 1 d,          -- id 3: x - d*y - 1 ≤ 0
    .farkas KIND_LE [(1, 1), (3, 1)],  -- id 4: 1 ≤ 0
    .unsat 4
  ]
  (2, [h0, h1, h2], steps)

/-- Multi-case Cooper / Branch-and-Bound split tree (`k ≥ 1` cases on `z = x - 2*y`):
Variables `x, y, w` (`nVars = 3`):
- `h_0`: `-x ≤ 0` (`x ≥ 0`)
- `h_1`: `x - (k - 1) ≤ 0` (`x ≤ k - 1`)
- `h_2`: `2 * y - 2 * w + 1 ≤ 0` (wait: make each case `x = r` infeasible via `OP_CEIL_DIV`!)
Even better — genuine Cooper thin-band where EVERY split `x = 0, 1, ..., k-1` hits a parity
contradiction requiring `OP_CEIL_DIV`!
Look at:
- `h_0`: `-x ≤ 0` (`x ≥ 0`)
- `h_1`: `x - (k - 1) ≤ 0` (`x ≤ k - 1`)
- `h_2`: `2 * y - x ≤ 0` (`2y ≤ x`, wait: if `x` is odd, `2y ≤ x` & `2y ≥ x` is infeasible!)
Better: `x ∈ [0, k - 1]` and `2 * y - (2 * x + 1) ≤ 0` and `(2 * x + 1) - 2 * y ≤ 0` — wait,
that doesn't even need splitting on `x` (`OP_CEIL_DIV` solves it directly!).
To genuinely REQUIRE splitting on `x ∈ [0, k - 1]` (classic Cooper thin-band!):
- `h_0`: `-x ≤ 0` (`0 ≤ x`)
- `h_1`: `x - (k - 1) ≤ 0` (`x ≤ k - 1`)
- `h_2`: `k * y - (k + 1) * x + 1 ≤ 0`  (i.e. `k * y + 1 ≤ (k + 1) * x`, so `y < x + x/k`, hence `y
≤ x` for `x < k`!)
- `h_3`: `(k + 1) * x - k * y - (k - 1) ≤ 0` — wait: for `x = 0`: `k*y ≤ -1` & `-k*y ≤ k-1` (`-1 < y
< 0`, NO int!).
  For `x = r ∈ [0, k - 1]`:
  `(k + 1) * r - (k - 1) ≤ k * y ≤ (k + 1) * r - 1`
  Check! `(k + 1) * r - (k - 1) = k * r + (r - k + 1)` and `(k + 1) * r - 1 = k * r + (r - 1)`.
  When `r = 0`: `-(k-1) ≤ k*y ≤ -1` → NO multiple of `k`!
  When `r = 1`: `2 - k ≤ k*y ≤ 0` → `y = 0` IS a solution!
  WAIT — want NO multiple of `k` for ANY `r ∈ [0, k - 1]`!
  Easy! Use `h_2`: `k * y - k * x - (k - 1) ≤ 0`? No, that's `k(y - x) ≤ k - 1`, independent of `x`.
  Use `2` variables with slopes `k` and `k+1` in a **narrow band**:
  - `h_0`: `-x + 1 ≤ 0` (`1 ≤ x`)
  - `h_1`: `x - (k - 1) ≤ 0` (`x ≤ k - 1`)
  - `h_2`: `k * y - (k + 1) * x + 1 ≤ 0` (`k * y ≤ (k + 1) * x - 1`)
  - `h_3`: `(k + 1) * x - k * y - 1 ≤ 0` (`(k + 1) * x - 1 ≤ k * y`) — wait, that's `k*y = (k+1)*x -
  1` which has `x = k-1, y = k`? Check: `(k+1)(k-1) - 1 = k^2 - 2`, not div by `k`!
  - CHECK `(k + 1) * x - 1 ≡ x - 1 (mod k)`!
    For `x = 1`: `x - 1 = 0` (has sol `y = 1`).
    So shift by `+1`!
    - `h_0`: `-x + 1 ≤ 0` (`1 ≤ x`)
    - `h_1`: `x - (k - 1) ≤ 0` (`x ≤ k - 1`)
    - `h_2`: `k * y - (k + 1) * x ≤ 0` (`k * y ≤ (k + 1) * x`)
    - `h_3`: `(k + 1) * x - k * y ≤ 0` — wait, `x ∈ [1, k - 1]` means `(k + 1) * x ≡ x ≢ 0 (mod k)`!
    Let's make it an **inequality band** (NOT equality, so `OP_DVD` alone can't close it without
    `OP_BRANCH` + `OP_CEIL_DIV`!):
    - `h_0`: `-x + 1 ≤ 0` (`1 ≤ x`)
    - `h_1`: `x - (k - 2) ≤ 0` (`x ≤ k - 2`, for `k ≥ 3`)
    - `h_2`: `k * y - (k + 1) * x + 1 ≤ 0`  (`k * y ≤ (k + 1) * x - 1`, wait at `x=1`: `k*y ≤ k`,
    `y=1` works!)
    - Better: `h_2`: `k * y - (k + 1) * x ≤ 0` (`k * y ≤ k*x + x`), `h_3`: `(k + 1) * x - k * y - 1
    ≤ 0` (`k*x + x - 1 ≤ k*y`)?
      At `x = 1`: `k ≤ k*y ≤ k+1` (`y = 1` works).
      Shift x-range to `2 ≤ x ≤ k - 1` (`k ≥ 3`)!
      At any `x ∈ [2, k - 1]`:
      `k * x + 1 ≤ k * x + x - 1 ≤ k * y ≤ k * x + x ≤ k * x + k - 1`!!
      THERE IS **NO** MULTIPLE OF `k` IN `[k*x + 1, k*x + k - 1]`!!
      CHECK THAT!!
      - Lower bound: `k * x + x - 1 ≥ k * x + 1` (since `x ≥ 2`)
      - Upper bound: `k * x + x ≤ k * x + k - 1` (since `x ≤ k - 1`)
      - Therefore for EVERY integer `x ∈ [2, k - 1]`, `k*y` is strictly between `k*x` and `k*(x +
      1)` — **NO INTEGER `y` EXISTS!**
      - Yet **rationally** (`x, y ∈ ℚ`) it IS feasible (e.g., `x = 2, y = 2 + 2/k`), so pure LP /
      Farkas CANNOT refute it — it **genuinely requires Cooper/branch-and-bound + Chvátal-Gomory
      `OP_CEIL_DIV`**!!
      - Look at the exact `LIA1` certificate for `k ≥ 3`:
        Split `x ≤ r ∨ x ≥ r + 1` for `r = 2, 3, ..., k - 2` (`k - 3` `OP_BRANCH` splits, `k - 2`
        leaves!):
        At leaf `x = r` (we have active `x - r ≤ 0` and `-x + r ≤ 0`):
        1. `OP_FARKAS`: `h_2 + (k + 1) * (x - r ≤ 0)` → `k * y - (k + 1) * r ≤ 0`
        2. `OP_CEIL_DIV` by `k`: `y + ceil(-(k + 1) * r / k) = y - r ≤ 0` (since `-(k*r + r) / k`
        rounds up to `-r` because `1 ≤ r < k`!)
        3. `OP_FARKAS`: `h_3 + (k + 1) * (-x + r ≤ 0)` → `-k * y + (k + 1) * r - 1 ≤ 0`
        4. `OP_CEIL_DIV` by `k`: `-y + ceil((k*r + r - 1) / k) = -y + (r + 1) ≤ 0` (since `1 ≤ r - 1
        < k`!)
        5. `OP_FARKAS`: `(y - r ≤ 0) + (-y + r + 1 ≤ 0)` → `1 ≤ 0` → `OP_UNSAT`!!
      - **WHAT A GORGEOUS BENCHMARK!!** Exercises `OP_BRANCH`, `OP_FARKAS`, `OP_CEIL_DIV`, AND
      `OP_UNSAT` all in one genuine thin-band Cooper problem! -/
@[expose] public def genCooperThinBand (k : Nat) : Nat × List LiaHyp × List LiaStep :=
  let h0 : LiaHyp := ⟨KIND_LE, 0, 2, [(0, -1)]⟩                        -- id 0: -x + 2 ≤ 0 (x ≥ 2)
  let h1 : LiaHyp := ⟨KIND_LE, 0, -(Int.ofNat (k - 1)), [(0, 1)]⟩      -- id 1: x - (k-1) ≤ 0
  let h2 : LiaHyp := ⟨KIND_LE, 0, 0, [(1, Int.ofNat k), (0, -(Int.ofNat (k + 1)))]⟩
  let h3 : LiaHyp := ⟨KIND_LE, 0, -1, [(0, Int.ofNat (k + 1)), (1, -(Int.ofNat k))]⟩
  -- Recursive builder emitting DFS branch-and-bound + ceil-div refutation for x ∈ [lo, hi]
  -- given active fact ids `geId` (`-x + lo ≤ 0`) and `leId` (`x - hi ≤ 0`), next fact id `nf`.
  let rec build (lo hi geId leId nf : Nat) : List LiaStep :=
    if lo >= hi then
      -- Leaf: x = lo (geId: -x + lo ≤ 0, leId: x - lo ≤ 0)
      let s0 := LiaStep.farkas KIND_LE [(2, 1), (leId, Int.ofNat (k + 1))] -- nf: k*y - (k+1)*lo ≤ 0
      let s1 := LiaStep.ceilDiv nf k                                        -- nf+1: y - lo ≤ 0
      -- nf+2: -k*y + (k+1)*lo - 1 ≤ 0
      let s2 := LiaStep.farkas KIND_LE [(3, 1), (geId, Int.ofNat (k + 1))]
      let s3 := LiaStep.ceilDiv (nf + 2) k                                  -- nf+3: -y + lo + 1 ≤ 0
      let s4 := LiaStep.farkas KIND_LE [(nf + 1, 1), (nf + 3, 1)]           -- nf+4: 1 ≤ 0
      let s5 := LiaStep.unsat (nf + 4)
      [s0, s1, s2, s3, s4, s5]
    else
      -- Split: x - lo ≤ 0  ∨  -x + (lo + 1) ≤ 0
      let br := LiaStep.branch (-(Int.ofNat lo)) [(0, 1)]
      -- Left branch gets id `nf`: x - lo ≤ 0; after left closes, right branch gets id `nf`: -x + lo
      -- + 1 ≤ 0
      let leftSteps := build lo lo geId nf (nf + 1)
      let rightSteps := build (lo + 1) hi nf leId (nf + 1)
      br :: (leftSteps ++ rightSteps)
  termination_by hi - lo
  let steps := build 2 (k - 1) 0 1 4
  (2, [h0, h1, h2, h3], steps)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
