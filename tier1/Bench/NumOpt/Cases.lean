/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `Bench.NumOpt.Cases`: Deterministic BWEN / Elitist / Group / SGL Benchmark Cases & Wire Codecs

Self-contained (`Init`-only) deterministic dataset generator, exact `BWN1` wire-format /
certificate / aux encoders, 64-byte output header decoder, and closed-form work-buffer sizing
formulas matching `bwen_checker.h`, `bwen_solver.h`, and `bench_bwen.cpp`:
- Exact SplitMix64 + Box-Muller RNG and 4-way unrolled `fastDotCol` (`max_xty`)
- All 14 benchmark cases: 2 small `InterpVM`-tractable cases (`20x40`, `50x200`) plus all 12
  `bench_bwen.cpp` Tier-1 (LASSO, ElasticNet, Box-LASSO) and Tier-2 (Elitist, Group, SGL)
  problems including Anderson `m=5` vs Monotone `m=0` ablations.
-/

set_option autoImplicit false

namespace Bench.NumOpt.Cases

@[expose] public section

/-! ## 1. Wire Constants & Closed-Form Buffer Sizing -/

def bwenWireMagic : UInt64 := 0x314E5742
def bwenWireVersion : UInt64 := 1
def bwenWireHdrBytes : Nat := 64
def bwenOutHdrBytes : Nat := 64
def bwenMaxDim : Nat := 1048576

def bwenKindBwen : UInt32 := 0
def bwenKindElitist : UInt32 := 1
def bwenKindGroupSgl : UInt32 := 2

def bwenErrOk : UInt64 := 0
def bwenErrBadProb : UInt64 := 1
def bwenErrPrimalInfeas : UInt64 := 2
def bwenErrGapAboveTol : UInt64 := 6

def bwenAaMaxM : Nat := 5
def bwenAaMaxWs : Nat := 1024
def bwenCovMaxCap : Nat := 192
def bwenFlagNoScreen : UInt64 := 0x100
def bwenFlagProposalOnly : UInt64 := 0x200
def bwenFlagScaleTol : UInt64 := 0x400

def f64PosInf : Float := Float.ofBits 0x7FF0000000000000
def f64NegInf : Float := Float.ofBits 0xFFF0000000000000
def f64QNaN : Float := Float.ofBits 0x7FF8000000000000

def align8 (x : Nat) : Nat := ((x + 7) / 8) * 8

/-- Exact `BWN1` wire payload size in bytes (`0` on invalid dimensions), matching
`bwen_prob_bytes_size` in `bwen_checker.h`. -/
def bwenProbBytesSize (n p nGroups : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || nGroups > p then
    0
  else
    let base := bwenWireHdrBytes + (n * p + n + 5 * p) * 8
    if nGroups == 0 then
      base
    else
      base + align8 ((nGroups + 1) * 4) + align8 (nGroups * 4) + nGroups * 8

/-- Exact minimum scratch bytes for `bwen_check_bytes`, matching `bwen_check_work_bytes` in
`bwen_checker.h` (`64 + sizeof(BwenProb)=104 + sizeof(BwenCertOut)=72 + 24*n`). -/
def bwenCheckWorkBytes (n : Nat) : Nat :=
  240 + 24 * n

/-- Exact minimum scratch bytes for `bwen_csc_check_bytes`, matching `bwen_csc_check_work_bytes` in
`bwen_csc_checker.h` (`64 + sizeof(BwenCscProb)=128 + sizeof(BwenCscCertOut)=72 + 24*n`). -/
def bwenCscCheckWorkBytes (n : Nat) : Nat :=
  264 + 24 * n

/-- Exact minimum scratch bytes for `bwen_solve_and_check_bytes`, matching
`bwen_solver_work_bytes` in `bwen_solver.h`
(`64 + 104 + 32 + 264 = 464` fixed header + structs + aligned workspaces). -/
def bwenSolverWorkBytes (n p nGroups andersonM : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || nGroups > p then
    0
  else
    let ng := if nGroups == 0 then 1 else nGroups
    let mm := min andersonM bwenAaMaxM
    let core := 464 + (5 * p + 5 * n + 2 * ng) * 8 + 2 * align8 p + align8 ng
    if mm == 0 then
      core
    else
      let stdExtra := (2 * (mm + 1) * p + mm * mm + 2 * mm) * 8
      if n > p then
        let capD := min p bwenAaMaxWs
        let cc := min bwenCovMaxCap (min p (n / 2))
        let covBytes := (cc * cc + 3 * cc + p) * 8 + align8 (p * 4)
        let aaWords := (2 * (mm + 1) + 2) * capD
        let nExtra := (3 * p + 35 + 7 * n + aaWords) * 8 + covBytes
        core + max stdExtra nExtra
      else
        core + stdExtra

/-- Exact minimum scratch bytes for `bwen_vsolv_solve_and_check_bytes`, matching
`bwen_vsolv_work_bytes` in `bwen_verified_solver.h`
(`64 + 104 + 32 + 168 = 368` fixed header + structs + aligned workspaces). -/
def bwenVsolvWorkBytes (n p nGroups : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || nGroups > p then
    0
  else
    let ng := if nGroups == 0 then 1 else nGroups
    368 + (5 * p + 5 * n + ng) * 8 + align8 p

/-! ## 2. Little-Endian ByteArray Codecs & Hex Formatting -/

def pushU32LE (ba : ByteArray) (v : UInt32) : ByteArray :=
  let ba := ba.push (v &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 8) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 16) &&& 0xFF).toUInt8
  ba.push ((v >>> 24) &&& 0xFF).toUInt8

def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  let ba := ba.push (v &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 8) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 16) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 24) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 32) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 40) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 48) &&& 0xFF).toUInt8
  ba.push ((v >>> 56) &&& 0xFF).toUInt8

def pushF64LE (ba : ByteArray) (x : Float) : ByteArray :=
  pushU64LE ba x.toBits

def pushZeros (ba : ByteArray) (count : Nat) : ByteArray := Id.run do
  let mut out := ba
  for _ in [0 : count] do
    out := out.push 0
  return out

def pushF64ArrayLE (ba : ByteArray) (xs : Array Float) : ByteArray := Id.run do
  let mut out := ba
  for x in xs do
    out := pushF64LE out x
  return out

def pushU32ArrayLE (ba : ByteArray) (xs : Array UInt32) : ByteArray := Id.run do
  let mut out := ba
  for x in xs do
    out := pushU32LE out x
  return out

def readU64LE (ba : ByteArray) (off : Nat) : UInt64 :=
  let b0 := (ba.get! off).toUInt64
  let b1 := (ba.get! (off + 1)).toUInt64
  let b2 := (ba.get! (off + 2)).toUInt64
  let b3 := (ba.get! (off + 3)).toUInt64
  let b4 := (ba.get! (off + 4)).toUInt64
  let b5 := (ba.get! (off + 5)).toUInt64
  let b6 := (ba.get! (off + 6)).toUInt64
  let b7 := (ba.get! (off + 7)).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
    (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

def readF64LE (ba : ByteArray) (off : Nat) : Float :=
  Float.ofBits (readU64LE ba off)

def hexDigit (nib : UInt64) : Char :=
  let n := nib.toNat
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

/-- Format a `UInt64` as 16 lowercase hexadecimal characters (`%016llx`). -/
def u64ToHex16 (v : UInt64) : String := Id.run do
  let mut cs : List Char := []
  for i in [0 : 16] do
    let shift : UInt64 := UInt64.ofNat (i * 4)
    cs := hexDigit ((v >>> shift) &&& 0xF) :: cs
  return String.ofList cs

/-- Parse a hexadecimal `UInt64` string (with optional `0x` / `0X` prefix). -/
def parseHexU64? (raw : String) : Option UInt64 := Id.run do
  let s := raw.trimAscii.toString
  let body :=
    if s.startsWith "0x" || s.startsWith "0X" then (s.drop 2).toString else s
  if body.isEmpty || body.length > 16 then
    return none
  let mut acc : UInt64 := 0
  for c in body.toList do
    let d : Option Nat :=
      if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
      else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    match d with
    | none => return none
    | some v => acc := (acc <<< 4) ||| UInt64.ofNat v
  return some acc

/-! ## 3. Exact SplitMix64 + Box-Muller RNG & Synthetic Problem Generator -/

structure SplitMix64 where
  state : UInt64
  deriving Repr, BEq, Inhabited

def SplitMix64.nextU64 (rng : SplitMix64) : UInt64 × SplitMix64 :=
  let s := rng.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), { state := s })

def SplitMix64.uniform01 (rng : SplitMix64) : Float × SplitMix64 :=
  let (w, rng') := rng.nextU64
  ((w >>> 11).toFloat * (1.0 / 9007199254740992.0), rng')

def SplitMix64.normal (rng : SplitMix64) : Float × SplitMix64 :=
  let (u1Raw, rng1) := rng.uniform01
  let (u2, rng2) := rng1.uniform01
  let u1 := if u1Raw < 1e-15 then 1e-15 else u1Raw
  let z := Float.sqrt (-2.0 * Float.log u1) * Float.cos (6.28318530717958647692 * u2)
  (z, rng2)

/-- 4-way unrolled dot product of column `X[colOff .. colOff+n)` with `y[0 .. n)`, matching
`bwen_fast_dot` in `bwen_solver.h` and `BenchProb::max_xty` in `bench_bwen.cpp`. -/
def fastDotCol (X : Array Float) (colOff : Nat) (y : Array Float) (n : Nat) : Float := Id.run do
  let mut s0 : Float := 0.0
  let mut s1 : Float := 0.0
  let mut s2 : Float := 0.0
  let mut s3 : Float := 0.0
  let n4 := (n / 4) * 4
  let mut i : Nat := 0
  while i < n4 do
    s0 := s0 + X[colOff + i]! * y[i]!
    s1 := s1 + X[colOff + i + 1]! * y[i + 1]!
    s2 := s2 + X[colOff + i + 2]! * y[i + 2]!
    s3 := s3 + X[colOff + i + 3]! * y[i + 3]!
    i := i + 4
  let mut s : Float := (s0 + s1) + (s2 + s3)
  while i < n do
    s := s + X[colOff + i]! * y[i]!
    i := i + 1
  return s

structure BwenProbData where
  n : Nat
  p : Nat
  nGroups : Nat := 0
  X : Array Float
  y : Array Float
  lamPos : Array Float
  lamNeg : Array Float
  rho : Array Float
  lo : Array Float
  hi : Array Float
  groupPtr : Array UInt32 := #[]
  groupKind : Array UInt32 := #[]
  groupW : Array Float := #[]
  deriving Inhabited

/-- Compute `max_j |<X[:, j], y>|` matching `BenchProb::max_xty` in `bench_bwen.cpp`. -/
def BwenProbData.maxXty (bp : BwenProbData) : Float := Id.run do
  let mut m : Float := 0.0
  for j in [0 : bp.p] do
    let v := Float.abs (fastDotCol bp.X (j * bp.n) bp.y bp.n)
    if v > m then m := v
  return m

/-- Build a synthetic correlated/iid regression problem matching `BenchProb::build` in
`bench_bwen.cpp`. -/
def BwenProbData.build (n p : Nat) (seed : UInt64) (corr : Float) (nnzTrue : Nat) :
    BwenProbData := Id.run do
  let mut X := Array.replicate (n * p) 0.0
  let mut y := Array.replicate n 0.0
  let mut rng : SplitMix64 := { state := seed }
  let invSn := 1.0 / Float.sqrt (UInt64.ofNat n).toFloat
  if corr == 0.0 then
    for j in [0 : p] do
      let base := j * n
      for i in [0 : n] do
        let (z, rng') := rng.normal
        rng := rng'
        X := X.set! (base + i) (z * invSn)
  else
    let s := Float.sqrt (1.0 - corr * corr)
    for i in [0 : n] do
      let (z0, rng0) := rng.normal
      rng := rng0
      let mut prev := z0
      X := X.set! i (prev * invSn)
      for j in [1 : p] do
        let (zj, rngj) := rng.normal
        rng := rngj
        prev := corr * prev + s * zj
        X := X.set! (j * n + i) (prev * invSn)
  let k := min nnzTrue p
  for j in [0 : k] do
    let sign := if j % 2 == 0 then 1.5 else -1.2
    let c := sign * (1.0 + 0.25 * (UInt64.ofNat (j % 4)).toFloat)
    let base := j * n
    for i in [0 : n] do
      y := y.set! i (y[i]! + X[base + i]! * c)
  for i in [0 : n] do
    let (zn, rng') := rng.normal
    rng := rng'
    y := y.set! i (y[i]! + 0.1 * zn * invSn)
  return {
    n, p, nGroups := 0
    X, y
    lamPos := Array.replicate p 0.0
    lamNeg := Array.replicate p 0.0
    rho := Array.replicate p 0.0
    lo := Array.replicate p f64NegInf
    hi := Array.replicate p f64PosInf
  }

/-! ## 4. `BWN1` Problem, Certificate, Aux Encoders & Output Header Decoder -/

/-- Pack `BwenProbData` into an exact 8-byte-aligned `BWN1` wire buffer. -/
def encodeBwenProbBytes (bp : BwenProbData) : ByteArray := Id.run do
  let total := bwenProbBytesSize bp.n bp.p bp.nGroups
  let mut buf := ByteArray.emptyWithCapacity total
  buf := pushU64LE buf bwenWireMagic
  buf := pushU64LE buf bwenWireVersion
  buf := pushU64LE buf (UInt64.ofNat bp.n)
  buf := pushU64LE buf (UInt64.ofNat bp.p)
  buf := pushU64LE buf (UInt64.ofNat bp.nGroups)
  buf := pushU64LE buf 0
  buf := pushU64LE buf 0
  buf := pushU64LE buf (UInt64.ofNat total)
  buf := pushF64ArrayLE buf bp.X
  buf := pushF64ArrayLE buf bp.y
  buf := pushF64ArrayLE buf bp.lamPos
  buf := pushF64ArrayLE buf bp.lamNeg
  buf := pushF64ArrayLE buf bp.rho
  buf := pushF64ArrayLE buf bp.lo
  buf := pushF64ArrayLE buf bp.hi
  if bp.nGroups > 0 then
    let ptrRaw := (bp.nGroups + 1) * 4
    let kindRaw := bp.nGroups * 4
    buf := pushU32ArrayLE buf bp.groupPtr
    buf := pushZeros buf (align8 ptrRaw - ptrRaw)
    buf := pushU32ArrayLE buf bp.groupKind
    buf := pushZeros buf (align8 kindRaw - kindRaw)
    buf := pushF64ArrayLE buf bp.groupW
  return buf

/-- Encode `bwen_check_bytes` certificate buffer `[tol, flags, beta, (optional theta)]`. -/
def encodeBwenCertBytes (tol : Float) (beta : Array Float)
    (theta? : Option (Array Float)) : ByteArray := Id.run do
  let extra := match theta? with | some th => th.size * 8 | none => 0
  let total := 16 + beta.size * 8 + extra
  let mut buf := ByteArray.emptyWithCapacity total
  buf := pushF64LE buf tol
  buf := pushU64LE buf (if theta?.isSome then 1 else 0)
  buf := pushF64ArrayLE buf beta
  if let some th := theta? then
    buf := pushF64ArrayLE buf th
  return buf

/-- Pack an explicit-`theta` certificate directly from a solver `work` slice
(`hdr64 ++ beta[p] ++ theta[n]`), avoiding any float re-encoding. -/
def encodeBwenCertFromWork (tol : Float) (n p : Nat) (solverWork : ByteArray) : ByteArray :=
  let payloadLen := (p + n) * 8
  let hdr := pushU64LE (pushF64LE (ByteArray.emptyWithCapacity (16 + payloadLen)) tol) 1
  hdr ++ solverWork.extract bwenOutHdrBytes (bwenOutHdrBytes + payloadLen)

/-- Pack a primal-only (`flags = 0`, auto-derived dual `theta`) certificate directly from a
solver `work` slice (`hdr64 ++ beta[p]`). -/
def encodeBwenCertPrimalOnlyFromWork (tol : Float) (p : Nat) (solverWork : ByteArray) :
    ByteArray :=
  let payloadLen := p * 8
  let hdr := pushU64LE (pushF64LE (ByteArray.emptyWithCapacity (16 + payloadLen)) tol) 0
  hdr ++ solverWork.extract bwenOutHdrBytes (bwenOutHdrBytes + payloadLen)

/-- Pack an explicit-dual (`flags = 1`) certificate (`tol || 1 || beta[p] || theta[n]`) directly
from a Stage-1 solver `work` slice (`hdr64 ++ beta[p] ++ theta[n]`). -/
def encodeBwenCertExplicitFromWork (tol : Float) (n p : Nat) (solverWork : ByteArray) :
    ByteArray :=
  let payloadLen := (p + n) * 8
  let hdr := pushU64LE (pushF64LE (ByteArray.emptyWithCapacity (16 + payloadLen)) tol) 1
  hdr ++ solverWork.extract bwenOutHdrBytes (bwenOutHdrBytes + payloadLen)

/-- Pack a primal-only (`flags = 0`) certificate from raw little-endian `f64` `beta` bytes
(e.g., exported by an external primal-only solver such as `glmnet`). -/
def encodeBwenCertPrimalOnlyFromBetaBytes (tol : Float) (betaBytes : ByteArray) : ByteArray :=
  let hdr := pushU64LE (pushF64LE (ByteArray.emptyWithCapacity (16 + betaBytes.size)) tol) 0
  hdr ++ betaBytes

/-- Encode `bwen_solve_and_check_bytes` auxiliary config/warm-start buffer.
Matches `bwen_solver.h`: `[0..8) tol`, `[8..16) max_iters`, `[16..24) flags_and_m`,
optional `[24..24+8*p) warm_beta`. -/
def encodeBwenAuxBytes (tol : Float) (maxIters : UInt64 := 5000) (andersonM : UInt32 := 5)
    (enableScreen : Bool := true) (checkFreq : UInt32 := 0)
    (warmBeta? : Option (Array Float) := none) (proposalOnly : Bool := false)
    (scaleTol : Bool := false) :
    ByteArray := Id.run do
  let extra := match warmBeta? with | some wb => wb.size * 8 | none => 0
  let mut buf := ByteArray.emptyWithCapacity (24 + extra)
  let mField : UInt64 := andersonM.toUInt64 &&& 0xFF
  let screenBit : UInt64 := if enableScreen then 0 else bwenFlagNoScreen
  let propBit : UInt64 := if proposalOnly then bwenFlagProposalOnly else 0
  let scaleBit : UInt64 := if scaleTol then bwenFlagScaleTol else 0
  let freqField : UInt64 := (checkFreq.toUInt64 &&& 0xFFFF) <<< 16
  buf := pushF64LE buf tol
  buf := pushU64LE buf maxIters
  buf := pushU64LE buf (mField ||| screenBit ||| propBit ||| scaleBit ||| freqField)
  if let some wb := warmBeta? then
    buf := pushF64ArrayLE buf wb
  return buf

/-- Encode `bwen_vsolv_solve_and_check_bytes` auxiliary config/warm-start buffer.
Matches `bwen_verified_solver.h`: `[0..8) tol`, `[8..16) max_iters`, `[16..24) flags`,
optional `[24..24+8*p) beta_prop` (`warm_start = 1u`), optional `[24+8*p..+8*n) theta_prop`
(`warm_start = 2u`). -/
def encodeBwenVsolvAuxBytes (tol : Float) (maxIters : UInt64 := 5000)
    (enableScreen : Bool := true) (checkFreq : UInt32 := 10)
    (warmBeta? : Option (Array Float) := none)
    (warmTheta? : Option (Array Float) := none) : ByteArray := Id.run do
  let extraB := match warmBeta? with | some wb => wb.size * 8 | none => 0
  let extraT := match warmTheta? with | some wt => wt.size * 8 | none => 0
  let mut buf := ByteArray.emptyWithCapacity (24 + extraB + extraT)
  let screenBit : UInt64 := if enableScreen then 0 else 0x100
  let freqField : UInt64 := (checkFreq.toUInt64 &&& 0xFFFF) <<< 16
  buf := pushF64LE buf tol
  buf := pushU64LE buf maxIters
  buf := pushU64LE buf (screenBit ||| freqField)
  if let some wb := warmBeta? then
    buf := pushF64ArrayLE buf wb
    if let some wt := warmTheta? then
      buf := pushF64ArrayLE buf wt
  return buf

/-- Pack a `warm_start == 2u` (`beta_prop ++ theta_prop`) Stage-2 `aux` buffer directly from a
Stage-1 solver `work` slice (`hdr64 ++ beta[p] ++ theta[n]`), zero float re-encoding. -/
def encodeBwenVsolvAuxFromWork (tol : Float) (maxIters : UInt64) (n p : Nat)
    (solverWork : ByteArray) (enableScreen : Bool := true) (checkFreq : UInt32 := 10) :
    ByteArray :=
  let payloadLen := (p + n) * 8
  let hdr := encodeBwenVsolvAuxBytes tol maxIters enableScreen checkFreq
  hdr ++ solverWork.extract bwenOutHdrBytes (bwenOutHdrBytes + payloadLen)

/-- Overwrite 8 little-endian bytes at byte offset `off` with IEEE-754 `f64` value `x`. -/
def writeF64At (ba : ByteArray) (off : Nat) (x : Float) : ByteArray := Id.run do
  let bits := x.toBits
  let mut out := ba
  for k in [0 : 8] do
    let b := ((bits >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8
    out := out.set! (off + k) b
  return out

/-- Decoded 64-byte output header shared by `bwen_check_bytes` and
`bwen_solve_and_check_bytes`. -/
structure BwenOutHeader where
  status : UInt64
  dLoBits : UInt64
  pHiBits : UInt64
  gapHiBits : UInt64
  itersOrErr : UInt64
  screened : UInt64
  n : UInt64
  p : UInt64
  deriving Repr, BEq, Inhabited

def BwenOutHeader.dLo (h : BwenOutHeader) : Float := Float.ofBits h.dLoBits
def BwenOutHeader.pHi (h : BwenOutHeader) : Float := Float.ofBits h.pHiBits
def BwenOutHeader.gapHi (h : BwenOutHeader) : Float := Float.ofBits h.gapHiBits

/-- Decode the 64-byte output header from `work[0..64)`. -/
def decodeBwenOutHeader (hdr : ByteArray) : Option BwenOutHeader :=
  if hdr.size < bwenOutHdrBytes then
    none
  else
    some {
      status := readU64LE hdr 0
      dLoBits := readU64LE hdr 8
      pHiBits := readU64LE hdr 16
      gapHiBits := readU64LE hdr 24
      itersOrErr := readU64LE hdr 32
      screened := readU64LE hdr 40
      n := readU64LE hdr 48
      p := readU64LE hdr 56
    }

/-! ## 5. All 14 Canonical Benchmark Cases (2 InterpVM + 12 `bench_bwen.cpp`) -/

structure BwenBenchCase where
  id : String
  label : String
  n : Nat
  p : Nat
  nGroups : Nat := 0
  seed : UInt64
  corr : Float
  nnzTrue : Nat
  lamScale : Float := 0.0
  rhoVal : Float := 0.0
  loVal : Float := f64NegInf
  hiVal : Float := f64PosInf
  groupKind : UInt32 := bwenKindBwen
  groupSize : Nat := 0
  groupW : Float := 0.0
  groupWScale : Float := 0.0
  tol : Float := 1e-10
  maxIters : UInt64 := 5000
  andersonM : UInt32 := 5
  checkReps : Nat := 5
  checkIters : Nat := 10
  solveReps : Nat := 3
  runInterpCheck : Bool := false
  runInterpSolve : Bool := false
  deriving Repr, Inhabited

def BwenBenchCase.probBytesSize (c : BwenBenchCase) : Nat :=
  bwenProbBytesSize c.n c.p c.nGroups

def BwenBenchCase.checkWorkBytes (c : BwenBenchCase) : Nat :=
  bwenCheckWorkBytes c.n

def BwenBenchCase.solverWorkBytes (c : BwenBenchCase) : Nat :=
  bwenSolverWorkBytes c.n c.p c.nGroups c.andersonM.toNat

def BwenBenchCase.vsolvWorkBytes (c : BwenBenchCase) : Nat :=
  bwenVsolvWorkBytes c.n c.p c.nGroups

def BwenBenchCase.solverOutSliceBytes (c : BwenBenchCase) : Nat :=
  bwenOutHdrBytes + (c.p + c.n) * 8

/-- Construct the concrete `BwenProbData` for a benchmark case (bit-exact with
`bench_bwen.cpp` / `bench_bwen_checker.cpp`). -/
def BwenBenchCase.buildProb (c : BwenBenchCase) : BwenProbData := Id.run do
  let base := BwenProbData.build c.n c.p c.seed c.corr c.nnzTrue
  let needLmax := c.lamScale > 0.0 || c.groupWScale > 0.0
  let lmax := if needLmax then base.maxXty else 0.0
  let lam := if c.lamScale > 0.0 then c.lamScale * lmax else 0.0
  let lamArr := Array.replicate c.p lam
  let rhoArr := Array.replicate c.p c.rhoVal
  let loArr := Array.replicate c.p c.loVal
  let hiArr := Array.replicate c.p c.hiVal
  let mut gPtr : Array UInt32 := #[]
  let mut gKind : Array UInt32 := #[]
  let mut gW : Array Float := #[]
  if c.nGroups > 0 then
    gPtr := Array.emptyWithCapacity (c.nGroups + 1)
    for g in [0 : c.nGroups + 1] do
      gPtr := gPtr.push (UInt32.ofNat (g * c.groupSize))
    gKind := Array.replicate c.nGroups c.groupKind
    let w := if c.groupWScale > 0.0 then c.groupWScale * lmax else c.groupW
    gW := Array.replicate c.nGroups w
  return {
    base with
    nGroups := c.nGroups
    lamPos := lamArr
    lamNeg := lamArr
    rho := rhoArr
    lo := loArr
    hi := hiArr
    groupPtr := gPtr
    groupKind := gKind
    groupW := gW
  }

/-- All 14 benchmark cases:
- 2 small `InterpVM`-tractable LASSO problems (`20x40`, `50x200`)
- All 12 `bench_bwen.cpp` Tier-1 (LASSO / ElasticNet / Box-LASSO) and Tier-2
  (Elitist L12 / Group LASSO / Sparse-Group LASSO) cases, including Anderson `m=5` vs
  Monotone `m=0` ablations. -/
def allBenchCases : Array BwenBenchCase := #[
  -- 1-2. Small & Medium InterpVM-tractable cases
  { id := "lasso_20x40"
    label := "Small LASSO (20x40)"
    n := 20, p := 40, seed := 1, corr := 0.0, nnzTrue := 4
    lamScale := 0.20, andersonM := 5
    checkReps := 5, checkIters := 100, solveReps := 5
    runInterpCheck := true, runInterpSolve := true },
  { id := "lasso_50x200"
    label := "Med LASSO corr=0.5 (50x200)"
    n := 50, p := 200, seed := 2, corr := 0.50, nnzTrue := 10
    lamScale := 0.20, andersonM := 5
    checkReps := 5, checkIters := 40, solveReps := 5
    runInterpCheck := true, runInterpSolve := false },
  -- 3. bench_bwen #1: LASSO iid (100x500)
  { id := "lasso_iid_100x500"
    label := "LASSO iid (100x500)"
    n := 100, p := 500, seed := 11, corr := 0.0, nnzTrue := 20
    lamScale := 0.15, andersonM := 5
    checkReps := 5, checkIters := 20, solveReps := 3
    runInterpCheck := false, runInterpSolve := false },
  -- 4. bench_bwen #2: LASSO iid (200x2000)
  { id := "lasso_iid_200x2000"
    label := "LASSO iid (200x2000)"
    n := 200, p := 2000, seed := 22, corr := 0.0, nnzTrue := 25
    lamScale := 0.20, andersonM := 5
    checkReps := 5, checkIters := 5, solveReps := 3 },
  -- 5-6. bench_bwen #3: LASSO corr=0.80 (200x2000) AA m=5 vs Monotone m=0
  { id := "lasso_c80_aa"
    label := "LASSO corr=0.80 (AA m=5)"
    n := 200, p := 2000, seed := 33, corr := 0.80, nnzTrue := 25
    lamScale := 0.20, andersonM := 5
    checkReps := 5, checkIters := 5, solveReps := 3 },
  { id := "lasso_c80_mono"
    label := "LASSO corr=0.80 (Mono m=0)"
    n := 200, p := 2000, seed := 33, corr := 0.80, nnzTrue := 25
    lamScale := 0.20, andersonM := 0
    checkReps := 5, checkIters := 5, solveReps := 3 },
  -- 7-8. bench_bwen #4: LASSO corr=0.70 (500x500) AA m=5 vs Monotone m=0
  { id := "lasso_c70_aa"
    label := "LASSO corr=0.70 (AA m=5)"
    n := 500, p := 500, seed := 44, corr := 0.70, nnzTrue := 40
    lamScale := 0.15, andersonM := 5
    checkReps := 5, checkIters := 10, solveReps := 3 },
  { id := "lasso_c70_mono"
    label := "LASSO corr=0.70 (Mono m=0)"
    n := 500, p := 500, seed := 44, corr := 0.70, nnzTrue := 40
    lamScale := 0.15, andersonM := 0
    checkReps := 5, checkIters := 10, solveReps := 3 },
  -- 9-10. bench_bwen #5: ElasticNet corr=0.60 (200x2000) & (500x500)
  { id := "enet_200x2000"
    label := "ElasticNet corr=0.60 (200x2000)"
    n := 200, p := 2000, seed := 55, corr := 0.60, nnzTrue := 30
    lamScale := 0.15, rhoVal := 0.10, andersonM := 5
    checkReps := 5, checkIters := 5, solveReps := 3 },
  { id := "enet_500x500"
    label := "ElasticNet corr=0.60 (500x500)"
    n := 500, p := 500, seed := 56, corr := 0.60, nnzTrue := 40
    lamScale := 0.10, rhoVal := 0.10, andersonM := 5
    checkReps := 5, checkIters := 10, solveReps := 3 },
  -- 11. bench_bwen #6: Box-LASSO [-0.5, 0.5] (200x2000)
  { id := "box_lasso_200x2000"
    label := "Box-LASSO [-0.5, 0.5]"
    n := 200, p := 2000, seed := 66, corr := 0.40, nnzTrue := 30
    lamScale := 0.12, loVal := -0.5, hiVal := 0.5, andersonM := 5
    checkReps := 5, checkIters := 5, solveReps := 3 },
  -- 12. bench_bwen #7: Tier-2 Elitist L12 (200x1000, 100 groups x 10)
  { id := "elitist_100x10"
    label := "Elitist L12 (100x10)"
    n := 200, p := 1000, nGroups := 100, seed := 77, corr := 0.30, nnzTrue := 30
    groupKind := bwenKindElitist, groupSize := 10, groupW := 0.25, andersonM := 5
    checkReps := 5, checkIters := 10, solveReps := 3 },
  -- 13. bench_bwen #8: Tier-2 Group LASSO (200x2000, 400 groups x 5)
  { id := "group_400x5"
    label := "Group LASSO (400x5)"
    n := 200, p := 2000, nGroups := 400, seed := 88, corr := 0.30, nnzTrue := 25
    groupKind := bwenKindGroupSgl, groupSize := 5, groupWScale := 0.35, andersonM := 5
    checkReps := 5, checkIters := 5, solveReps := 3 },
  -- 14. bench_bwen #9: Tier-2 Sparse-Group LASSO (200x2000, 400 groups x 5)
  { id := "sgl_400x5"
    label := "Sparse-Group LASSO (400x5)"
    n := 200, p := 2000, nGroups := 400, seed := 99, corr := 0.30, nnzTrue := 25
    lamScale := 0.12, groupKind := bwenKindGroupSgl, groupSize := 5, groupWScale := 0.20
    andersonM := 5, checkReps := 5, checkIters := 5, solveReps := 3 }
]

/-- Scratch buffer size in bytes for sparse CSC `bwen2_solve_and_check_bytes` (8-byte aligned,
strictly `>= bwen2_solver_work_bytes(n, p, ng)`). -/
public def bwen2SolverWorkBytes (n p ng : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p then
    0
  else
    let align8 (k : Nat) := (k + 7) / 8 * 8
    let ccap := min (min n p) 96
    64 + 2048 + (12 * p + 11 * n + ccap * ccap + 3 * ccap) * 8 + 2 * align8 p

/-- Convert a dense `BWN1` wire buffer into a sparse CSC `BWN2` wire buffer (`nnz` exact). -/
public def bwn1ToBwn2 (bwn1 : ByteArray) : Except String (ByteArray × Nat) := do
  if bwn1.size < 64 then
    throw "bwn1ToBwn2: buffer < 64 bytes"
  let magic := readU64LE bwn1 0
  if magic == 0x324E5742 then
    let nnz := (readU64LE bwn1 40).toNat
    return (bwn1, nnz)
  if magic != 0x314E5742 then
    throw s!"bwn1ToBwn2: unexpected magic 0x{String.ofList (Nat.toDigits 16 magic.toNat)}"
  let ver := readU64LE bwn1 8
  if ver != 1 then
    throw s!"bwn1ToBwn2: unexpected version {ver}"
  let n := (readU64LE bwn1 16).toNat
  let p := (readU64LE bwn1 24).toNat
  let ng := (readU64LE bwn1 32).toNat
  let flags := readU64LE bwn1 40
  let totalHdr := (readU64LE bwn1 56).toNat
  if flags != 0 then
    throw s!"bwn1ToBwn2: unexpected flags {flags}"
  let expSz := bwenProbBytesSize n p ng
  if expSz == 0 || totalHdr != expSz || bwn1.size != expSz then
    throw s!"bwn1ToBwn2: invalid BWN1 dims/size (got {bwn1.size}, hdr={totalHdr}, exp={expSz})"
  let xBytes := n * p * 8
  let mut colPtr : Array UInt64 := Array.emptyWithCapacity (p + 1)
  let mut rowIdx : Array UInt32 := #[]
  let mut vals : Array UInt64 := #[]
  colPtr := colPtr.push 0
  for j in [:p] do
    let colBase := 64 + j * n * 8
    for i in [:n] do
      let bits := readU64LE bwn1 (colBase + i * 8)
      -- Treat +0.0 (0) and -0.0 (sign bit only) as structural zero
      if (bits &&& 0x7FFFFFFFFFFFFFFF) != 0 then
        rowIdx := rowIdx.push (UInt32.ofNat i)
        vals := vals.push bits
    colPtr := colPtr.push (UInt64.ofNat vals.size)
  let nnz := vals.size
  let align8 (k : Nat) := (k + 7) / 8 * 8
  let tailStart := 64 + xBytes
  let tailLen := bwn1.size - tailStart
  let totalBytes := 64 + (p + 1) * 8 + align8 (nnz * 4) + nnz * 8 + tailLen
  let mut out := ByteArray.emptyWithCapacity totalBytes
  let pushU64 (ba : ByteArray) (v : UInt64) : ByteArray :=
    let ba := ba.push (UInt8.ofNat (v &&& 0xFF).toNat)
    let ba := ba.push (UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat)
    let ba := ba.push (UInt8.ofNat ((v >>> 16) &&& 0xFF).toNat)
    let ba := ba.push (UInt8.ofNat ((v >>> 24) &&& 0xFF).toNat)
    let ba := ba.push (UInt8.ofNat ((v >>> 32) &&& 0xFF).toNat)
    let ba := ba.push (UInt8.ofNat ((v >>> 40) &&& 0xFF).toNat)
    let ba := ba.push (UInt8.ofNat ((v >>> 48) &&& 0xFF).toNat)
    ba.push (UInt8.ofNat ((v >>> 56) &&& 0xFF).toNat)
  let pushU32 (ba : ByteArray) (v : UInt32) : ByteArray :=
    let ba := ba.push (UInt8.ofNat (v &&& 0xFF).toNat)
    let ba := ba.push (UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat)
    let ba := ba.push (UInt8.ofNat ((v >>> 16) &&& 0xFF).toNat)
    ba.push (UInt8.ofNat ((v >>> 24) &&& 0xFF).toNat)
  out := pushU64 out 0x324E5742
  out := pushU64 out 2
  out := pushU64 out (UInt64.ofNat n)
  out := pushU64 out (UInt64.ofNat p)
  out := pushU64 out (UInt64.ofNat ng)
  out := pushU64 out (UInt64.ofNat nnz)
  out := pushU64 out 0
  out := pushU64 out (UInt64.ofNat totalBytes)
  for cp in colPtr do
    out := pushU64 out cp
  for r in rowIdx do
    out := pushU32 out r
  let padBytes := align8 (nnz * 4) - nnz * 4
  for _ in [:padBytes] do
    out := out.push 0
  for v in vals do
    out := pushU64 out v
  out := out.append (bwn1.extract tailStart bwn1.size)
  return (out, nnz)

/-! ## 5. Verified 1-Pass Fused & Multi-Core `bwenDualShardImg` Codecs + Density Probe -/

def bwenDsFixedWorkBytes : Nat := 400
def bwenDsFlagColMode : UInt64 := 1
def bwenDsFlagScreen : UInt64 := 2

def bwenDualShardWorkerWorkBytes (sliceLen : Nat) (flags : UInt64 := 0) : Nat :=
  bwenDsFixedWorkBytes + if (flags &&& bwenDsFlagScreen) != 0 then align8 sliceLen else 0

def bwenDualShardReduceWorkBytes (n : Nat) : Nat :=
  bwenDsFixedWorkBytes + 16 * n

def bwenDualShardSingleWorkBytes (n p : Nat) (flags : UInt64 := 1) : Nat :=
  bwenDsFixedWorkBytes + 16 * n +
    if (flags &&& bwenDsFlagScreen) != 0 then 24 * p + align8 p else 0

/-- Build `bwen_dual_shard_check_single_bytes` cert buffer (`flags = 1` or `3` with screening)
from raw `beta[p] ++ theta[n]` bytes. -/
def encodeBwenDualShardCert (tol : Float) (enableScreen : Bool) (betaThetaBA : ByteArray) :
    ByteArray :=
  let flags : UInt64 := if enableScreen then 3 else 1
  let hdr := pushU64LE (pushF64LE (ByteArray.emptyWithCapacity (16 + betaThetaBA.size)) tol) flags
  hdr ++ betaThetaBA

/-- Build `bwen_dual_shard_worker_bytes` request `[s_start, s_end, flags, rad_hi, beta, theta]`. -/
def encodeBwenDualShardReq (sStart sEnd flags : UInt64) (radHi : Float)
    (betaThetaBA : ByteArray) : ByteArray :=
  let hdr := ByteArray.emptyWithCapacity (32 + betaThetaBA.size)
  let hdr := pushU64LE hdr sStart
  let hdr := pushU64LE hdr sEnd
  let hdr := pushU64LE hdr flags
  let hdr := pushF64LE hdr radHi
  hdr ++ betaThetaBA

/-- Build `bwen_dual_shard_reduce_bytes` buf `[tol, n_shards, mode_flag, hdrs..., beta, theta]`. -/
def encodeBwenDualShardReduce (tol : Float) (modeFlag : UInt64)
    (shardHdrs : Array ByteArray) (betaThetaBA : ByteArray) : ByteArray := Id.run do
  let total := 24 + shardHdrs.size * 64 + betaThetaBA.size
  let mut buf := ByteArray.emptyWithCapacity total
  buf := pushF64LE buf tol
  buf := pushU64LE buf (UInt64.ofNat shardHdrs.size)
  buf := pushU64LE buf modeFlag
  for h in shardHdrs do
    buf := buf ++ h.extract 0 64
  buf := buf ++ betaThetaBA
  return buf

/-- Compute contiguous balanced shard ranges `[s_start, s_end)` partitioning `[0, targetN)` into
`min reqShards targetN` non-empty shards (4-aligned in pure-BWEN col mode when possible). -/
def dualShardRanges (targetN reqShards : Nat) (colMode : Bool) : Array (Nat × Nat) := Id.run do
  let t := max 1 (min reqShards targetN)
  let mut out := Array.emptyWithCapacity t
  let mut cur := 0
  for k in [:t] do
    let remShards := t - k
    let remItems := targetN - cur
    let rawLen := (remItems + remShards - 1) / remShards
    let len :=
      if k + 1 == t then remItems
      else if colMode && rawLen >= 4 then
        let aligned := (rawLen / 4) * 4
        if aligned > 0 && cur + aligned < targetN then aligned else rawLen
      else rawLen
    out := out.push (cur, cur + len)
    cur := cur + len
  return out

/-- Compute `0.5 * ||y||_2^2` from a dense `BWN1` or sparse CSC `BWN2` buffer. -/
def bwn1HalfYNorm2 (buf : ByteArray) : Float := Id.run do
  if buf.size < 64 then return 0.0
  let magic := readU64LE buf 0
  let n := (readU64LE buf 16).toNat
  let p := (readU64LE buf 24).toNat
  let yOff :=
    if magic == bwenWireMagic then
      64 + n * p * 8
    else if magic == 0x324E5742 then
      let nnz := (readU64LE buf 40).toNat
      64 + (p + 1) * 8 + align8 (nnz * 4) + nnz * 8
    else
      buf.size
  if yOff + n * 8 > buf.size then return 0.0
  let mut s : Float := 0.0
  for i in [:n] do
    let yi := readF64LE buf (yOff + i * 8)
    s := s + yi * yi
  return 0.5 * s

/-- Scale-normalized tolerance `tol * max(1.0, 0.5 * ||y||_2^2)` matching `bwen_scale_norm_tol`. -/
def bwn1ScaleNormTol (buf : ByteArray) (tol : Float) : Float :=
  if tol.isNaN || tol.isInf || tol ≤ 0.0 then tol
  else
    let h := bwn1HalfYNorm2 buf
    let scale := if h.isNaN || h.isInf || h ≤ 1.0 then 1.0 else h
    tol * scale

/-- Socket-0 NUMA `WireShard` thread-count policy `T(n*p)` (`C-NUMA`):
- `n*p < 500_000` (`< 4 MB`): `T = 1` (single-call fast path, zero thread overhead)
- `500_000 ≤ n*p < 50_000_000` (`4–400 MB`): `T = 8..16` Socket-0 (L3 sweet spot)
- `n*p ≥ 50_000_000` (`≥ 400 MB`): `T = min(64, sock0Cores)` Socket-0 (DRAM saturation) -/
def wireshardPolicyThreads (n p ng sock0Cores : Nat) (hasPool : Bool := true) : Nat :=
  let units := if ng == 0 then p else ng
  let s0 := max 1 sock0Cores
  let np := n * p
  let req :=
    if np < 500_000 then 1
    else if np < 50_000_000 then
      let tier := if hasPool && np >= 10_000_000 then 16 else 8
      min tier s0
    else
      min 64 s0
  max 1 (min units req)

/-- Exact non-zero density of matrix `X` in a dense `BWN1` buffer (`0.0..1.0`). -/
def bwn1Density (bwn1 : ByteArray) : Float := Id.run do
  if bwn1.size < 64 || readU64LE bwn1 0 != bwenWireMagic then return 1.0
  let n := (readU64LE bwn1 16).toNat
  let p := (readU64LE bwn1 24).toNat
  let total := n * p
  if total == 0 || bwn1.size < 64 + total * 8 then return 1.0
  let mut nnz : Nat := 0
  for idx in [:total] do
    let bits := readU64LE bwn1 (64 + idx * 8)
    if (bits &&& 0x7FFFFFFFFFFFFFFF) != 0 then
      nnz := nnz + 1
  return nnz.toFloat / total.toFloat

/-! ## 6. Stage-1 `f32`-Storage (`BWF1`, `vcvtps2pd`) Wire Codec & Sizing -/

def bwenF32Magic : UInt64 := 0x31465742
def bwenF32Ver : UInt64 := 1
def bwenF32FlagScale : UInt64 := 1

def bwenF32ProbBytesSize (n p ng : Nat) (flags : UInt64 := 0) : Nat :=
  let nPad := ((n + 3) / 4) * 4
  let base := 64 + align8 (nPad * p * 4) + n * 8 + 5 * p * 8 +
    if (flags &&& bwenF32FlagScale) != 0 then p * 8 else 0
  if ng == 0 then base
  else base + align8 ((ng + 1) * 4) + align8 (ng * 4) + ng * 8

def bwenF32SolverWorkBytes (n p ng : Nat) : Nat :=
  let nPad := ((n + 3) / 4) * 4
  let ngE := if ng == 0 then 1 else ng
  let gramM := min p 192
  64 + p * 8 + n * 8 + align8 p +
    align8 128 + align8 200 +
    nPad * 8 + nPad * 8 + 5 * p * 8 + 2 * ngE * 8 +
    6 * nPad * 8 + nPad * 8 + (gramM * gramM + 6 * gramM) * 8 +
    p * 8 + align8 p

/-- Convert dense `f64` `BWN1` to `f32`-storage `BWF1` (`n_pad` 4-aligned cols + optional
exact power-of-2 `col_scale` when `max|X_ij|` falls outside `[2^-60, 2^60]`). -/
def bwn1ToBwf1 (bwn1 : ByteArray) : Except String ByteArray := do
  if bwn1.size < 64 || readU64LE bwn1 0 != bwenWireMagic then
    throw "bwn1ToBwf1: invalid BWN1 header"
  let n := (readU64LE bwn1 16).toNat
  let p := (readU64LE bwn1 24).toNat
  let ng := (readU64LE bwn1 32).toNat
  let nPad := ((n + 3) / 4) * 4
  if bwn1.size < 64 + n * p * 8 + (n + 5 * p) * 8 then
    throw "bwn1ToBwf1: truncated BWN1 payload"
  let mut scales := Array.replicate p 1.0
  let mut needScale := false
  for j in [:p] do
    let mut mx := 0.0
    for i in [:n] do
      let x := Float.ofBits (readU64LE bwn1 (64 + (j * n + i) * 8))
      let ax := Float.abs x
      if ax > mx then mx := ax
    if mx > 0.0 && (mx > 1.152921504606847e18 || mx < 8.673617379884035e-19) then
      let bits := mx.toBits
      let bexp : Int := Int.ofNat ((bits >>> 52) &&& 0x7FF).toNat
      let rawE : Int := if bexp == 0 then -1022 else bexp - 1023
      let e : Int := max (-1022) (min 1022 rawE)
      let sBits : UInt64 := UInt64.ofNat (e + 1023).toNat <<< 52
      scales := scales.set! j (Float.ofBits sBits)
      needScale := true
  let flags : UInt64 := if needScale then bwenF32FlagScale else 0
  let total := bwenF32ProbBytesSize n p ng flags
  let mut out := ByteArray.emptyWithCapacity total
  out := pushU64LE out bwenF32Magic
  out := pushU64LE out bwenF32Ver
  out := pushU64LE out (UInt64.ofNat n)
  out := pushU64LE out (UInt64.ofNat p)
  out := pushU64LE out (UInt64.ofNat ng)
  out := pushU64LE out (UInt64.ofNat nPad)
  out := pushU64LE out flags
  out := pushU64LE out (UInt64.ofNat total)
  for j in [:p] do
    let inv := 1.0 / scales[j]!
    for i in [:n] do
      let x := Float.ofBits (readU64LE bwn1 (64 + (j * n + i) * 8))
      let xf : Float32 := (x * inv).toFloat32
      out := pushU32LE out xf.toBits
    for _ in [n:nPad] do
      out := pushU32LE out 0
  let xBytes := nPad * p * 4
  let xPad := align8 xBytes - xBytes
  for _ in [:xPad] do
    out := out.push 0
  let off64 := 64 + n * p * 8
  let tailBase := (n + 5 * p) * 8
  out := out.append (bwn1.extract off64 (off64 + tailBase))
  if needScale then
    for j in [:p] do
      out := pushF64LE out scales[j]!
  if ng > 0 then
    let gOff := off64 + tailBase
    out := out.append (bwn1.extract gOff bwn1.size)
  return out

/-- Build `warm_buf` (`[tol, max_iters, flags] ++ beta[p]`) for `bwen_f32_polish_f64_bytes`. -/
def encodeBwenF32WarmBuf (tol : Float) (maxIters : UInt64) (betaBytes : ByteArray) : ByteArray :=
  let hdr := pushU64LE (pushU64LE (pushF64LE (ByteArray.emptyWithCapacity (24 + betaBytes.size))
    tol) maxIters) 0
  hdr ++ betaBytes

end

end Bench.NumOpt.Cases
