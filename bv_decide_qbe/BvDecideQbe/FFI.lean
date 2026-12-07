module

public import BvDecideQbe.Config
import BvDecideQbe.FFIUtil
import BvDecideQbe.AriscaFFI
public import BvDecideQbe.CecFFI
public import BvDecideQbe.CecEncode
public import BvDecideQbe.CecHints
public import Lean.Meta.Basic
public import Lean.Elab.DeclarationRange
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

/-!
# Encapsulated Trusted FFI Boundary for `bv_solve_bytes` (`Step 2` / Phase `L2`)

Only module allowed to invoke verified-assembler-linked `bv_solve_bytes` or emit
`_leanqbe.bv_solve.ax` axioms:
- Zero `.c` FFI shim files: invokes `bv_solve_bytes` directly via a header-free
  `@[extern c inline]` stub (`bvSolveBytesCallRaw`) with pure-Lean header, model, timeout,
  and OOM decoding (`decodeBvWorkResult` / `isBvInitOom`).
- `RawSolveResult`, `allocWorkBuf`, `bvSolveBytesCallRaw`, and `solveBVBytesRaw` are strictly
  `private`.
- `UnsatWitness` has a `private mk ::` constructor so no outside module can forge a witness.
- `solveBVProg` / `solveBVProgWithStats` pack `words : List Nat` directly inside this trusted
  boundary, invoke `bv_solve_bytes` with `2x` workspace doubling on `.workTooSmall`, and on `.unsat`
  return a witness whose `addAxiom` continuation emits one per-invocation
  `Lean.addDecl (.axiomDecl ...)` matching `BVProg.unsat_of_bv_solve_words`.
- Probing (e.g. during `+uf` CEGAR) emits zero axioms until `witness.addAxiom` is called on commit.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe

open Lean
open Lean.Meta
open Std.Tactic.BVDecide

private def bvProgWordsToBytesLEName : Name :=
  `LeanQbe.T.Examples.Bitblast.Ref.BVProg.wordsToBytesLE

private def bvProgParseName : Name :=
  `LeanQbe.T.Examples.Bitblast.Ref.BVProg.parse

private def unpackWordsLinearName : Name :=
  `BvDecideQbe.unpackWordsLinear

private def cecFraigStepName : Name :=
  `LeanQbe.T.Examples.Cec.FraigStep

private def cecUnsatOfVerifyBvpFraigName : Name :=
  `LeanQbe.T.Examples.Cec.unsat_of_verifyBvpFraig

private def cecBvpCecAcceptedName : Name :=
  `LeanQbe.T.Examples.Cec.BvpCecAccepted

private def cecUnsatOfBvpCecAcceptedName : Name :=
  `LeanQbe.T.Examples.Cec.unsat_of_bvpCecAccepted

private def cecBvpAriscaMiterAcceptedName : Name :=
  `LeanQbe.T.Examples.Cec.BvpAriscaMiterAccepted

private def cecUnsatOfBvpAriscaMiterAcceptedName : Name :=
  `LeanQbe.T.Examples.Cec.unsat_of_bvpAriscaMiterAccepted

@[expose] def bvProgU32Bound : Nat := 4294967296

/-- Private decoded result from `bv_solve_bytes` header/model inspection. -/
private inductive RawSolveResult where
  | unsat
  | sat (model : ByteArray)
  | unknown
  | workTooSmall
  | timeout
  deriving BEq, Inhabited

private def bvMagic : UInt32 := 0x31505642
private def bvVersion : UInt32 := 1
private def bvHdrBytes : Nat := 128
private def bvTrivialSatMagic : UInt64 := 0x4256545249565341
private def bvDimacsBound : Nat := 268435456
private def m6ExtBytes : Nat := 2304
private def m6HdrTotalBytes : Nat := 3456
private def m6HdrMagic : UInt64 := 0x4D36484452455831
private def bvAlignPad : Nat := 64

@[inline] private def readU16LE (ba : ByteArray) (off : Nat) : Nat :=
  if off + 2 ≤ ba.size then
    (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8)
  else
    0

@[inline] private def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 ≤ ba.size then
    let b0 := (ba.get! off).toUInt32
    let b1 := (ba.get! (off + 1)).toUInt32
    let b2 := (ba.get! (off + 2)).toUInt32
    let b3 := (ba.get! (off + 3)).toUInt32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  else
    0

@[inline] private def readU64LE (ba : ByteArray) (off : Nat) : UInt64 :=
  if off + 8 ≤ ba.size then
    let lo := (readU32LE ba off).toUInt64
    let hi := (readU32LE ba (off + 4)).toUInt64
    lo ||| (hi <<< 32)
  else
    0

/-- Allocate an unzeroed scratch workspace (lazy page commit).
`bvSolveBytesCallRaw` zeroes the 3456 B header (`m6HdrTotalBytes`), and verified
`bv_solve_bytes` / Kissat initialize all live state under `bvSolveBytesSpec`. -/
private abbrev allocWorkBuf (n : UInt64) : ByteArray :=
  BvDecideQbe.FFIUtil.allocWorkBuf n.toUSize

/-- Header-free `@[extern c inline]` call to verified-assembler-linked `bv_solve_bytes` with
64-byte work alignment, CoW exclusivity (`lean_copy_sarray`), pointer alias isolation, and
`hdrZeroBytes` prefix zeroing. Returns `(rc, alignOff, workAddr, work)`. -/
@[extern c inline "({
  extern uint64_t bv_solve_bytes(
      const uint8_t*, uint64_t, uint8_t*, uint64_t, uint64_t);
  lean_object *orig_w = #2;
  lean_object *w = orig_w;
  size_t wl = lean_sarray_size(w);
  size_t hdr_zero = #4;
  lean_object *res;
  if (wl < 64u || hdr_zero > wl - 64u) {
    lean_dec_ref(orig_w);
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"ffi: bv_solve_bytes work buffer too small\")));
  } else {
    int alias = (w == #1);
    if (alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!lean_is_exclusive(w)) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    const uint8_t *ip = lean_sarray_cptr(#1);
    size_t il = lean_sarray_size(#1);
    uintptr_t raw_addr = (uintptr_t)lean_sarray_cptr(w);
    uintptr_t aligned = (raw_addr + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t align_off = (size_t)(aligned - raw_addr);
    size_t work_cap = wl - 64u;
    uint8_t *wp = (uint8_t*)aligned;
    if ((uintptr_t)ip + il < (uintptr_t)ip || aligned + work_cap < aligned) {
      lean_dec_ref(w);
      if (alias) lean_dec_ref(orig_w);
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"ffi: bv_solve_bytes buffer address wraparound\")));
    } else {
      if (hdr_zero != 0) {
        __builtin_memset(wp, 0, hdr_zero);
      }
      uint64_t rc = bv_solve_bytes(ip, (uint64_t)il, wp, (uint64_t)work_cap, #3);
      if (alias) lean_dec_ref(orig_w);
      lean_object *p3 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p3, 0, lean_box_usize((size_t)aligned));
      lean_ctor_set(p3, 1, w);
      lean_object *p2 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p2, 0, lean_box_usize(align_off));
      lean_ctor_set(p2, 1, p3);
      lean_object *p1 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p1, 0, lean_box_uint64(rc));
      lean_ctor_set(p1, 1, p2);
      res = lean_io_result_mk_ok(p1);
    }
  }
  res;
})"]
private opaque bvSolveBytesCallRaw (prog : @& ByteArray) (work : ByteArray)
    (fuel : UInt64) (hdrZeroBytes : USize) : IO (UInt64 × USize × USize × ByteArray)

/-- Replicates `bv_init_workspace` capacity checks in pure Lean to distinguish invalid `BVP1`
(`.unknown`) from insufficient workspace (`.workTooSmall`) when `BVHdr` is uninitialized. -/
private def isBvInitOom (prog : ByteArray) (avail : Nat) : Bool := Id.run do
  let progLen := prog.size
  if progLen < 32 || (progLen &&& 3) != 0 then
    return false
  let magic := readU32LE prog 0
  let ver := readU32LE prog 4
  if magic != bvMagic || ver != bvVersion then
    return false
  let nVars := (readU32LE prog 8).toNat
  let nNodes := (readU32LE prog 12).toNat
  let nCwords := (readU32LE prog 16).toNat
  let root := (readU32LE prog 20).toNat
  if nNodes == 0 || root >= nNodes then
    return false
  let totalWords := 8 + nVars * 2 + nCwords + nNodes * 5
  if totalWords * 4 != progLen then
    return false
  let mut atomEnd : Nat := 1
  for k in [:nVars] do
    let vw := (readU32LE prog ((8 + k * 2 + 1) * 4)).toNat
    if vw >= bvDimacsBound || atomEnd > bvDimacsBound - 1 - vw then
      return false
    atomEnd := atomEnd + vw
  let numAtoms := atomEnd - 1
  let atomBytes := ((nVars * 4 + 7) >>> 3) <<< 3
  let sliceBytes := ((nNodes * 4 + 7) >>> 3) <<< 3
  let fixedBytes := bvHdrBytes + atomBytes + sliceBytes
  if avail <= fixedBytes || avail - fixedBytes < 64 then
    return true
  let rem := avail - fixedBytes
  let mut acap := rem >>> 5
  if acap >= bvDimacsBound then
    acap := bvDimacsBound - 1
  if numAtoms >= acap then
    return true
  let aigBytes := acap * 8
  let htBudget := rem >>> 1
  let mut htSlots : Nat := 1
  while htSlots * 8 <= htBudget && htSlots < 0x40000000 do
    htSlots := htSlots * 2
  let htBytes := htSlots * 4
  return rem < aigBytes + htBytes

/-- Decode `(rc, alignOff, workAddr, work)` produced by `bv_solve_bytes` into `RawSolveResult`
in pure Lean. -/
private def decodeBvWorkResult (prog : ByteArray) (work : ByteArray) (rc : UInt64)
    (alignOff workAddr : Nat) : RawSolveResult := Id.run do
  if work.size < bvAlignPad + m6HdrTotalBytes then
    return .workTooSmall
  let workCap := work.size - bvAlignPad
  if rc == 20 then
    return .unsat
  let ext0 := readU64LE work alignOff
  if rc == 10 then
    if ext0 == bvTrivialSatMagic then
      return .sat ByteArray.empty
    if ext0 != m6HdrMagic then
      return .unknown
    let hdrOff := alignOff + m6ExtBytes
    let mv := (readU64LE work hdrOff).toNat
    let valsPtr := (readU64LE work (hdrOff + 64)).toNat
    let wsLo := workAddr + m6HdrTotalBytes
    let wsHi := workAddr + workCap
    if valsPtr < wsLo || valsPtr > wsHi || mv > (wsHi - valsPtr) / 2 then
      return .unknown
    let valsOff := alignOff + (valsPtr - workAddr)
    if valsOff + mv * 2 > work.size then
      return .unknown
    let mut model := ByteArray.emptyWithCapacity mv
    for i in [:mv] do
      let b := work.get! (valsOff + 2 * i)
      model := model.push (if b > 0 && b < 128 then 1 else 0)
    return .sat model
  if rc == 0 then
    if ext0 == m6HdrMagic then
      let hdrOff := alignOff + m6ExtBytes
      let pOom := readU64LE work (hdrOff + 95 * 8)
      let pFuel := readU64LE work (hdrOff + 21 * 8)
      let pEnd := (readU64LE work (hdrOff + 2 * 8)).toNat
      let pArenaCap := readU64LE work (hdrOff + 4 * 8)
      let pWcap := readU64LE work (hdrOff + 5 * 8)
      let pArenaLen := readU64LE work (hdrOff + 6 * 8)
      let pWlen := readU64LE work (hdrOff + 7 * 8)
      let pTmpLen := readU64LE work (hdrOff + 24 * 8)
      if pOom != 0 then
        return .workTooSmall
      if pFuel == 0 then
        return .timeout
      if pEnd != workAddr + workCap ||
          pArenaLen >= pArenaCap ||
          pTmpLen > pArenaCap - pArenaLen ||
          (pArenaCap - pArenaLen) - pTmpLen <= 16 ||
          pWlen >= pWcap ||
          pWcap - pWlen <= pWlen + 32 then
        return .workTooSmall
      return .unknown
    else
      let hdr32_30 := readU32LE work (alignOff + 30 * 4)
      let hdr32_31 := readU32LE work (alignOff + 31 * 4)
      let ext1 := readU64LE work (alignOff + 8)
      let ext8 := readU64LE work (alignOff + 64)
      if hdr32_31 != 0 || hdr32_30 != 0 ||
          (ext1 != 0 && ext8 != 0) ||
          (ext1 == 0 && isBvInitOom prog workCap) then
        return .workTooSmall
      return .unknown
  return .unknown

private def solveBVBytesRaw (prog : @& ByteArray) (work : ByteArray) (fuel : UInt64) :
    IO (RawSolveResult × ByteArray) := do
  if work.size < bvAlignPad + m6HdrTotalBytes then
    return (.workTooSmall, work)
  if fuel == 0 then
    return (.timeout, work)
  let (rc, alignOff, workAddr, work') ←
    bvSolveBytesCallRaw prog work fuel m6HdrTotalBytes.toUSize
  return (decodeBvWorkResult prog work' rc alignOff.toNat workAddr.toNat, work')

/-- Default initial scratch workspace size (`256 KiB`; auto-doubles on `.workTooSmall`). -/
def defaultInitWorkBytes : UInt64 := 256 * 1024

/-- Default maximum scratch workspace size (`1 GiB`). -/
def defaultMaxWorkBytes : UInt64 := 1024 * 1024 * 1024

/-- Calibrated `KissatFidelity` propagation/search fuel units per second of wall-clock timeout. -/
def fuelPerSecond : UInt64 := 15000000

/-- Convert a wall-clock `timeout` in seconds into a deterministic `KissatFidelity` fuel budget
(`0` yields `0`, triggering an immediate `.timeout`). -/
def fuelOfTimeout (timeoutSec : Nat) : UInt64 :=
  if timeoutSec == 0 then
    0
  else
    let prod := timeoutSec * fuelPerSecond.toNat
    if prod >= UInt64.size then
      UInt64.ofNat (UInt64.size - 1)
    else
      prod.toUInt64

/-- Convert a millisecond probe duration into a deterministic `KissatFidelity` fuel budget
(`0` yields `0`). -/
def fuelOfMillis (timeoutMs : Nat) : UInt64 :=
  if timeoutMs == 0 then
    0
  else
    let prod := timeoutMs * (fuelPerSecond.toNat / 1000)
    if prod >= UInt64.size then
      UInt64.ofNat (UInt64.size - 1)
    else
      prod.toUInt64

/-- Default Kissat fuel budget (`10` seconds). -/
def defaultFuel : UInt64 := fuelOfTimeout 10

/-- Unforgeable UNSAT witness produced only by verified in-process checks (`bv_solve_bytes`,
kernel `verifyBvpFraig`, `cec_check_bytes`, or `T2a` `arisca_check_bytes`).
Constructor `UnsatWitness.mk` is `private` to `BvDecideQbe.FFI`. -/
structure UnsatWitness where
  private mk ::
  wordsArray : Array Nat
  wordCount : Nat
  packed : Nat
  addAxiom : (axiomDeclRange? : Option Syntax := none) → MetaM Name
  addAxiomWithPacked : (axiomDeclRange? : Option Syntax := none) → MetaM (Name × Expr × Expr)
  buildUnsatProof? : Option ((reflectedExpr : Expr) →
    (axiomDeclRange? : Option Syntax) → MetaM (Name × Expr)) := none

/-- Backward-compatible `List Nat` projection of `UnsatWitness.wordsArray`. -/
def UnsatWitness.words (w : UnsatWitness) : List Nat :=
  w.wordsArray.toList

/-- Outcome of an in-process verified `bv_solve_bytes` invocation. -/
inductive VerifiedSolveResult where
  | unsat (witness : UnsatWitness)
  | sat (model : ByteArray)
  | unknown
  | workTooSmall
  | timeout

instance : Inhabited VerifiedSolveResult := ⟨.unknown⟩

/-- Full outcome + resource accounting returned by `solveBVProgWithStats`. -/
structure SolveOutcome where
  result : VerifiedSolveResult
  workBytesUsed : Nat
  attempts : Nat
  deriving Inhabited

private def smallNatLitExprs : Array Expr :=
  (Array.range 64).map mkRawNatLit

@[inline] private def mkCachedNatLit (w : Nat) : Expr :=
  if h : w < smallNatLitExprs.size then
    smallNatLitExprs[w]
  else
    mkRawNatLit w

/-- Build a closed `List Nat` expression directly from `Array Nat` without reversing a `List`. -/
def mkNatListExprArray (ws : Array Nat) : Expr := Id.run do
  let natTy := mkConst ``Nat
  let nil := mkApp (mkConst ``List.nil [0]) natTy
  let cons := mkApp (mkConst ``List.cons [0]) natTy
  let mut acc := nil
  let mut i := ws.size
  while i > 0 do
    i := i - 1
    acc := mkApp2 cons (mkCachedNatLit ws[i]!) acc
  return acc

/-- Build a closed `List Nat` expression using tail-recursive folding and raw `Nat` literals. -/
def mkNatListExpr (ws : List Nat) : Expr :=
  let natTy := mkConst ``Nat
  let nil := mkApp (mkConst ``List.nil [0]) natTy
  let cons := mkApp (mkConst ``List.cons [0]) natTy
  ws.reverse.foldl (fun acc w => mkApp2 cons (mkCachedNatLit w) acc) nil

/-- Build the packed `Prop` matching `LinkedCert` conclusion word-for-word over 2 `Nat` literals:
`∃ e, BVProg.parse (BVProg.wordsToBytesLE (unpackWordsLinear wc pk)) = some e ∧ e.Unsat`. -/
private def mkBvSolvePackedAxiomType (wcExpr pkExpr : Expr) : Expr :=
  let bvLogTy := mkConst ``BVLogicalExpr
  let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
  let wsExpr := mkApp2 (mkConst unpackWordsLinearName) wcExpr pkExpr
  let bytesExpr := mkApp (mkConst bvProgWordsToBytesLEName) wsExpr
  let parsedExpr := mkApp (mkConst bvProgParseName) bytesExpr
  let eqExpr := mkApp3 (mkConst ``Eq [1]) optBvLogTy parsedExpr
    (mkApp2 (mkConst ``Option.some [0]) bvLogTy (mkBVar 0))
  let unsatExpr := mkApp (mkConst ``BVLogicalExpr.Unsat) (mkBVar 0)
  let pred := mkLambda `e .default bvLogTy (mkApp2 (mkConst ``And) eqExpr unsatExpr)
  mkApp2 (mkConst ``Exists [1]) bvLogTy pred

private def getClosedNatLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat [])) (.lit (.natVal n))) _ => some n
  | _ => none

private def getClosedU32NatLit? (e : Expr) : Option Nat := do
  let w ← getClosedNatLit? e
  if w < bvProgU32Bound then some w else none

private partial def isClosedU32NatListExpr (e : Expr) : Bool :=
  match e with
  | .app (.const ``List.nil [0]) (.const ``Nat []) => true
  | .app (.app (.app (.const ``List.cons [0]) (.const ``Nat [])) hd) tl =>
    (getClosedU32NatLit? hd).isSome && isClosedU32NatListExpr tl
  | _ => false

private def isClosedPackedWordsExpr (e : Expr) : Bool :=
  match e with
  | .app (.app (.const fn []) wcExpr) pkExpr =>
    if fn != unpackWordsLinearName then
      false
    else
      match getClosedU32NatLit? wcExpr, getClosedNatLit? pkExpr with
      | some wc, some pk => Nat.beq (Nat.shiftRight pk (32 * wc)) 0
      | _, _ => false
  | _ => false

/-- Structurally validate that `ty` has the exact trusted `bv_solve_bytes` axiom shape:
`∃ e : BVLogicalExpr, BVProg.parse (BVProg.wordsToBytesLE ws) = some e ∧ e.Unsat`
with either a packed `(unpackWordsLinear wc pk)` pair of closed `Nat` literals
(`wc < 2^32`, `pk < 2^(32 * wc)`) or a closed `List Nat` of `< 2^32` literals. -/
def isValidBvSolveAxiomType (ty : Expr) : Bool :=
  match ty with
  | .app (.app (.const ``Exists [1]) (.const ``BVLogicalExpr []))
      (.lam _ (.const ``BVLogicalExpr []) body _) =>
    match body with
    | .app (.app (.const ``And []) eqExpr)
        (.app (.const ``BVLogicalExpr.Unsat []) (.bvar 0)) =>
      match eqExpr with
      | .app (.app (.app (.const ``Eq [1])
          (.app (.const ``Option [0]) (.const ``BVLogicalExpr [])))
          (.app (.const parseNm []) (.app (.const w2bNm []) wsExpr)))
          (.app (.app (.const ``Option.some [0]) (.const ``BVLogicalExpr [])) (.bvar 0)) =>
        parseNm == bvProgParseName && w2bNm == bvProgWordsToBytesLEName &&
          (isClosedPackedWordsExpr wsExpr || isClosedU32NatListExpr wsExpr)
      | _ => false
    | _ => false
  | _ => false

/-- Structurally validate that `ty` has the exact `_leanqbe.cec_check.ax` observation shape
`Cec.BvpCecAccepted ws` over a closed `< 2^32` `List Nat`. -/
def isValidCecCheckAxiomType (ty : Expr) : Bool :=
  match ty with
  | .app (.const nm []) wsExpr =>
    nm == cecBvpCecAcceptedName && isClosedU32NatListExpr wsExpr
  | _ => false

/-- Structurally validate that `ty` has the exact `T2a` `_leanqbe.arisca_check.ax` observation
shape `Cec.BvpAriscaMiterAccepted ws` over a closed `< 2^32` `List Nat`. -/
def isValidAriscaCheckAxiomType (ty : Expr) : Bool :=
  match ty with
  | .app (.const nm []) wsExpr =>
    nm == cecBvpAriscaMiterAcceptedName && isClosedU32NatListExpr wsExpr
  | _ => false

/-- Append one 32-bit `Nat` word in canonical little-endian byte order onto `ba`. -/
@[expose, inline] def pushWordU32LE (ba : ByteArray) (w : Nat) : ByteArray :=
  let u := w.toUInt32
  (((ba.push u.toUInt8).push (u >>> 8).toUInt8).push (u >>> 16).toUInt8).push
    (u >>> 24).toUInt8

/-- Tail-recursive list loop backing `packWordsU32LE`. -/
@[expose] def packWordsU32LEGo : List Nat → ByteArray → Option ByteArray
  | [], ba => some ba
  | w :: ws, ba =>
    if w < bvProgU32Bound then
      packWordsU32LEGo ws (pushWordU32LE ba w)
    else
      none

/-- Pack `words : List Nat` into canonical little-endian 32-bit words inside the trusted boundary
so the solved bytes match `BVProg.wordsToBytesLE words` 1:1. Returns `none` if any word `≥ 2^32`. -/
@[expose] def packWordsU32LE (words : List Nat) : Option ByteArray :=
  packWordsU32LEGo words (ByteArray.emptyWithCapacity (words.length * 4))

/-- Indexed array loop backing `packWordsArrayU32LE`. -/
@[expose] def packWordsArrayU32LEGo (words : Array Nat) (i : Nat) (ba : ByteArray) :
    Option ByteArray :=
  if h : i < words.size then
    if words[i] < bvProgU32Bound then
      packWordsArrayU32LEGo words (i + 1) (pushWordU32LE ba words[i])
    else
      none
  else
    some ba
termination_by words.size - i

/-- Single-pass trusted packer from `Array Nat` into canonical little-endian 32-bit words.
Returns `none` if any word `≥ 2^32`. -/
@[expose] def packWordsArrayU32LE (words : Array Nat) : Option ByteArray :=
  packWordsArrayU32LEGo words 0 (ByteArray.emptyWithCapacity (words.size * 4))

private theorem byteArray_toList_loop_eq (bs : ByteArray) :
    ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro i r
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r hi ih =>
    rw [ih]
    have hltData : i < bs.data.size := by rw [ByteArray.size_data]; exact hi
    have hlt : i < bs.data.toList.length := by rw [Array.length_toList]; exact hltData
    have hget : bs.get! i = bs.data.toList[i]'hlt := by
      cases bs with
      | mk data =>
        simp only [ByteArray.get!, getElem!_pos data i hltData]
        rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
      List.getElem_cons_drop]
  | case2 i r hge =>
    have hle : bs.data.toList.length ≤ i := by
      rw [Array.length_toList, ByteArray.size_data]
      exact Nat.le_of_not_lt hge
    have hdrop : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le hle
    simp [hdrop]

/-- `ByteArray.toList` coincides with `bs.data.toList`. -/
theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq bs 0 []

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem toUInt32_shr_toUInt8 {w k : Nat} (hw : w < bvProgU32Bound) (hk : k < 32) :
    ((w.toUInt32 >>> k.toUInt32).toUInt8) = ((w / 2 ^ k) % 256).toUInt8 := by
  apply uint8_eq_of_toNat_eq
  have hw32 : w < UInt32.size := hw
  have hk32 : k < UInt32.size := Nat.lt_trans hk (by decide)
  simp only [Nat.toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    UInt32.toNat_ofNat_of_lt' hw32, UInt32.toNat_ofNat_of_lt' hk32, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, Nat.toUInt8, UInt8.toNat_ofNat',
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]

/-- Pushing one `< 2^32` word onto `ba` appends its exact 4 little-endian bytes. -/
theorem pushWordU32LE_toList (ba : ByteArray) {w : Nat} (hw : w < bvProgU32Bound) :
    (pushWordU32LE ba w).toList =
      ba.toList ++ [(w % 256).toUInt8, ((w / 256) % 256).toUInt8,
        ((w / 65536) % 256).toUInt8, ((w / 16777216) % 256).toUInt8] := by
  have hb0 : w.toUInt32.toUInt8 = (w % 256).toUInt8 := by
    apply uint8_eq_of_toNat_eq
    have hw32 : w < UInt32.size := hw
    simp only [Nat.toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_ofNat_of_lt' hw32,
      Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have hb1 : (w.toUInt32 >>> 8).toUInt8 = ((w / 256) % 256).toUInt8 :=
    toUInt32_shr_toUInt8 hw (by decide : 8 < 32)
  have hb2 : (w.toUInt32 >>> 16).toUInt8 = ((w / 65536) % 256).toUInt8 :=
    toUInt32_shr_toUInt8 hw (by decide : 16 < 32)
  have hb3 : (w.toUInt32 >>> 24).toUInt8 = ((w / 16777216) % 256).toUInt8 :=
    toUInt32_shr_toUInt8 hw (by decide : 24 < 32)
  simp only [byteArray_toList_eq_data_toList, pushWordU32LE, ByteArray.data_push,
    Array.toList_push, hb0, hb1, hb2, hb3, List.append_assoc, List.cons_append, List.nil_append]

private theorem packWordsArrayU32LEGo_eq (words : Array Nat) :
    ∀ (i : Nat) (ba : ByteArray),
      packWordsArrayU32LEGo words i ba = packWordsU32LEGo (words.toList.drop i) ba := by
  intro i ba
  fun_induction packWordsArrayU32LEGo words i ba with
  | case1 i ba hlt hw ih =>
    have hlt' : i < words.toList.length := by rw [Array.length_toList]; exact hlt
    have hdrop : words.toList.drop i = words[i] :: words.toList.drop (i + 1) := by
      simpa using (List.getElem_cons_drop hlt').symm
    rw [hdrop, packWordsU32LEGo, ih]
    simp [hw]
  | case2 i ba hlt hge =>
    have hlt' : i < words.toList.length := by rw [Array.length_toList]; exact hlt
    have hdrop : words.toList.drop i = words[i] :: words.toList.drop (i + 1) := by
      simpa using (List.getElem_cons_drop hlt').symm
    rw [hdrop, packWordsU32LEGo]
    simp [hge]
  | case3 i ba hge =>
    have hdrop : words.toList.drop i = [] :=
      List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hge)
    rw [hdrop, packWordsU32LEGo]

/-- `packWordsArrayU32LE` is extensionally identical to `packWordsU32LE words.toList`. -/
theorem packWordsArrayU32LE_eq_packWordsU32LE (words : Array Nat) :
    packWordsArrayU32LE words = packWordsU32LE words.toList := by
  unfold packWordsArrayU32LE packWordsU32LE
  have hcap : ByteArray.emptyWithCapacity (words.size * 4) =
      ByteArray.emptyWithCapacity (words.toList.length * 4) := by
    simp
  rw [hcap]
  simpa using packWordsArrayU32LEGo_eq words 0
    (ByteArray.emptyWithCapacity (words.toList.length * 4))

private def emitBvSolvePackedAxiom (wordCount packed : Nat) (axiomDeclRange? : Option Syntax) :
    MetaM (Name × Expr × Expr) := do
  let wcExpr := mkRawNatLit wordCount
  let pkExpr := mkRawNatLit packed
  let axType := mkBvSolvePackedAxiomType wcExpr pkExpr
  let auxAxiomName ← Lean.mkAuxDeclName `_leanqbe.bv_solve.ax
  Lean.addDecl <| .axiomDecl {
    name := auxAxiomName
    levelParams := []
    type := axType
    isUnsafe := false
  }
  if let some ref := axiomDeclRange? then
    Elab.addDeclarationRangesFromSyntax auxAxiomName ref
  return (auxAxiomName, wcExpr, pkExpr)

private def mkUnsatWitnessArray (words : Array Nat) : UnsatWitness :=
  let wc := words.size
  let pk := packU32WordsArray words
  let commit := fun axiomDeclRange? =>
    emitBvSolvePackedAxiom wc pk axiomDeclRange?
  {
    wordsArray := words
    wordCount := wc
    packed := pk
    addAxiom := fun axiomDeclRange? => return (← commit axiomDeclRange?).1
    addAxiomWithPacked := commit
  }

private def mkUnsatWitness (words : List Nat) : UnsatWitness :=
  mkUnsatWitnessArray words.toArray

private def mkFraigStepsExpr (steps : Array FraigProofStep) : Expr := Id.run do
  let natTy := mkConst ``Nat []
  let boolTy := mkConst ``Bool []
  let trueE := mkConst ``Bool.true []
  let falseE := mkConst ``Bool.false []
  let litTy := mkApp2 (mkConst ``Prod [0, 0]) natTy boolTy
  let litNil := mkApp (mkConst ``List.nil [0]) litTy
  let litCons := mkApp (mkConst ``List.cons [0]) litTy
  let clauseTy := mkApp (mkConst ``List [0]) litTy
  let clNil := mkApp (mkConst ``List.nil [0]) clauseTy
  let clCons := mkApp (mkConst ``List.cons [0]) clauseTy
  let mkClauseE := fun (cl : Array (Nat × Bool)) => Id.run do
    let mut acc := litNil
    let mut i := cl.size
    while i > 0 do
      i := i - 1
      let (nd, pol) := cl[i]!
      let le := mkApp4 (mkConst ``Prod.mk [0, 0]) natTy boolTy
        (mkCachedNatLit nd) (if pol then trueE else falseE)
      acc := mkApp2 litCons le acc
    return acc
  let mkRupLemsE := fun (lems : Array (Array (Nat × Bool))) => Id.run do
    let mut acc := clNil
    let mut i := lems.size
    while i > 0 do
      i := i - 1
      acc := mkApp2 clCons (mkClauseE lems[i]!) acc
    return acc
  let mkU32E := fun (u : UInt32) => mkApp (mkConst ``UInt32.ofNat []) (mkCachedNatLit u.toNat)
  let stepTy := mkConst cecFraigStepName []
  let stepNil := mkApp (mkConst ``List.nil [0]) stepTy
  let stepCons := mkApp (mkConst ``List.cons [0]) stepTy
  let mut acc := stepNil
  let mut k := steps.size
  while k > 0 do
    k := k - 1
    let se := match steps[k]! with
      | .strash count hints =>
        mkApp2 (mkConst (cecFraigStepName ++ `strash) [])
          (mkCachedNatLit count) (mkNatListExprArray hints)
      | .equivSat target refLit cone =>
        mkApp3 (mkConst (cecFraigStepName ++ `equivSat) [])
          (mkCachedNatLit target) (mkU32E refLit) (mkNatListExprArray cone)
      | .equivRup target refLit cone rupLems =>
        mkApp4 (mkConst (cecFraigStepName ++ `equivRup) [])
          (mkCachedNatLit target) (mkU32E refLit)
          (mkNatListExprArray cone) (mkRupLemsE rupLems)
      | .outputSat cone =>
        mkApp (mkConst (cecFraigStepName ++ `outputSat) []) (mkNatListExprArray cone)
      | .outputRup cone rupLems =>
        mkApp2 (mkConst (cecFraigStepName ++ `outputRup) [])
          (mkNatListExprArray cone) (mkRupLemsE rupLems)
    acc := mkApp2 stepCons se acc
  return acc

/-- Build a zero-axiom (`<= std3`) `UnsatWitness` closing via kernel `Cec.verifyBvpFraig`. -/
def mkFraigProofWitness (words : Array Nat) (propFuel : Nat)
    (steps : Array FraigProofStep) : UnsatWitness :=
  let buildFn := fun (reflectedExpr : Expr) (_axiomDeclRange? : Option Syntax) => do
    let wsExpr := mkNatListExprArray words
    let stepsExpr := mkFraigStepsExpr steps
    let bvLogTy := mkConst ``BVLogicalExpr []
    let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
    let someExpr := mkApp2 (mkConst ``Option.some [0]) bvLogTy reflectedExpr
    let hparse := mkApp2 (mkConst ``Eq.refl [1]) optBvLogTy someExpr
    let hver := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool []) (mkConst ``Bool.true [])
    let unsatPrf := mkApp6 (mkConst cecUnsatOfVerifyBvpFraigName [])
      (mkCachedNatLit propFuel) wsExpr stepsExpr reflectedExpr hver hparse
    return (.anonymous, unsatPrf)
  {
    wordsArray := words
    wordCount := words.size
    packed := 0
    addAxiom := fun _ => return .anonymous
    addAxiomWithPacked := fun _ => return (.anonymous, mkRawNatLit words.size, mkRawNatLit 0)
    buildUnsatProof? := some buildFn
  }

/-- Wrap an externally kernel-checked UNSAT proof builder (such as `LeanQbe.Attest.runExec`
over `shippedAriscaWasmUnit`) as an `UnsatWitness`. Never mints any `.axiomDecl` here;
`buildFn` must return a kernel-valid proof of `reflectedExpr.Unsat`. -/
def mkAttestedWitness (words : Array Nat)
    (buildFn : (reflectedExpr : Expr) → (axiomDeclRange? : Option Syntax) →
      MetaM (Name × Expr)) :
    UnsatWitness :=
  {
    wordsArray := words
    wordCount := words.size
    packed := packU32WordsArray words
    addAxiom := fun _ => return .anonymous
    addAxiomWithPacked := fun _ => return (.anonymous, mkRawNatLit words.size, mkRawNatLit 0)
    buildUnsatProof? := some buildFn
  }

private def emitObservationAxiom (baseName propConstName : Name) (wsExpr : Expr)
    (axiomDeclRange? : Option Syntax) : MetaM (Name × Expr) := do
  let axType := mkApp (mkConst propConstName []) wsExpr
  let auxAxiomName ← Lean.mkAuxDeclName baseName
  Lean.addDecl <| .axiomDecl {
    name := auxAxiomName
    levelParams := []
    type := axType
    isUnsafe := false
  }
  if let some ref := axiomDeclRange? then
    Elab.addDeclarationRangesFromSyntax auxAxiomName ref
  return (auxAxiomName, wsExpr)

private def mkObsWitnessArray (words : Array Nat)
    (axBaseName propConstName thmConstName : Name) : UnsatWitness :=
  let commit := fun axiomDeclRange? =>
    emitObservationAxiom axBaseName propConstName (mkNatListExprArray words) axiomDeclRange?
  let buildFn := fun (reflectedExpr : Expr) (axiomDeclRange? : Option Syntax) => do
    let (auxAxiomName, wsExpr) ← commit axiomDeclRange?
    let bvLogTy := mkConst ``BVLogicalExpr []
    let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
    let someExpr := mkApp2 (mkConst ``Option.some [0]) bvLogTy reflectedExpr
    let hparse := mkApp2 (mkConst ``Eq.refl [1]) optBvLogTy someExpr
    let unsatPrf := mkApp4 (mkConst thmConstName [])
      wsExpr reflectedExpr (mkConst auxAxiomName []) hparse
    return (auxAxiomName, unsatPrf)
  {
    wordsArray := words
    wordCount := words.size
    packed := 0
    addAxiom := fun axiomDeclRange? => return (← commit axiomDeclRange?).1
    addAxiomWithPacked := fun axiomDeclRange? => do
      let (auxAxiomName, _) ← commit axiomDeclRange?
      return (auxAxiomName, mkRawNatLit words.size, mkRawNatLit 0)
    buildUnsatProof? := some buildFn
  }

private def mkCecCheckWitnessArray (words : Array Nat) : UnsatWitness :=
  mkObsWitnessArray words `_leanqbe.cec_check.ax
    cecBvpCecAcceptedName cecUnsatOfBvpCecAcceptedName

private def mkAriscaCheckWitnessArray (words : Array Nat) : UnsatWitness :=
  mkObsWitnessArray words `_leanqbe.arisca_check.ax
    cecBvpAriscaMiterAcceptedName cecUnsatOfBvpAriscaMiterAcceptedName

/-- Default AIG gate threshold up to which `cec_decide` replays `FraigStep`s in-kernel
with zero custom axioms (`<= std3`); larger miters mint `_leanqbe.cec_check.ax`. -/
def defaultMaxKernelFraigGates : Nat := 256

/-- Outcome of `solveBvpCecWithStats`. -/
inductive CecSolveResult where
  | unsat (witness : UnsatWitness) (zeroAxiom : Bool)
  | sat (cexWords? : Option (Array UInt32))
  | reject
  deriving Inhabited

/-- Detailed metrics + outcome returned by `solveBvpCecWithStats`. -/
structure CecSolveOutcome where
  result : CecSolveResult
  nPi : Nat := 0
  aigGates : Nat := 0
  nOut : Nat := 0
  hintsBytes : Nat := 0
  nMerged : Nat := 0
  nOps : Nat := 0
  bitblastNs : Nat := 0
  hintGenNs : Nat := 0
  cecVerifyNs : Nat := 0
  workBytesUsed : Nat := 0
  attempts : Nat := 0
  deriving Inhabited

/-- Certified `BVP1` CEC v2 solver entrypoint (`P1-01` Gap 5):
1. Bitblasts `words` via `encodeBvpWordsToCec2` (mirroring `Cec.blastWordsToCecProb`).
2. Runs `produceCec2Hints` + verified `CecFFI.checkCecBytesWithStats` (`libcec_qbe`).
3. On `.accept` (`20`): returns a zero-axiom (`<= std3`) `FraigProofStep` witness when
   `prob.gates.size <= maxKernelFraigGates` and `fraigProof?` is available, or mints
   `_leanqbe.cec_check.ax` (`Cec.BvpCecAccepted`) otherwise — never `_leanqbe.bv_solve.ax`. -/
def solveBvpCecWithStats (words : Array Nat)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (maxKernelFraigGates : Nat := defaultMaxKernelFraigGates) :
    IO CecSolveOutcome := do
  let t0 ← IO.monoNanosNow
  let some prob := encodeBvpWordsToCec2 words
    | return { result := .reject }
  let t1 ← IO.monoNanosNow
  let hintOut := produceCec2Hints prob
  let t2 ← IO.monoNanosNow
  let initCecWork :=
    BvDecideQbe.CecFFI.estimateCecWorkBytes prob.nPi prob.gates.size prob.outs.size
  let (status, workUsed, attempts) ←
    BvDecideQbe.CecFFI.checkCecBytesWithStats prob.bytes hintOut.bytes initCecWork maxWorkBytes
  let t3 ← IO.monoNanosNow
  let res : CecSolveResult :=
    match status with
    | .accept =>
      match (if prob.gates.size <= maxKernelFraigGates then hintOut.fraigProof? else none) with
      | some (propFuel, proofSteps) =>
        .unsat (mkFraigProofWitness words propFuel proofSteps) true
      | none =>
        .unsat (mkCecCheckWitnessArray words) false
    | .sat => .sat hintOut.cexWords?
    | .reject => .reject
  return {
    result := res
    nPi := prob.nPi
    aigGates := prob.gates.size
    nOut := prob.outs.size
    hintsBytes := hintOut.bytes.size
    nMerged := hintOut.nMerged
    nOps := hintOut.nOps
    bitblastNs := t1 - t0
    hintGenNs := t2 - t1
    cecVerifyNs := t3 - t2
    workBytesUsed := workUsed
    attempts := attempts
  }

/-- Shared `T2a` `arisca_check_bytes` certification entrypoint: encodes `words` into canonical
binary AIGER via `encodeBvpWordsToAigerMiter`, verifies `(aigBA, art)` directly via
`AriscaFFI.ariscaCheckBytes` (zero Wasm execution!), and on acceptance (`20`) returns an
unforgeable `UnsatWitness` closing via `Cec.unsat_of_bvpAriscaMiterAccepted`. -/
def checkBvpAriscaCertWithStats (words : Array Nat) (art : @& ByteArray)
    (workBytes : UInt64 := 64 * 1024 * 1024) :
    IO (Option (UnsatWitness × Nat × Nat)) := do
  let some aigBA := encodeBvpWordsToAigerMiter words
    | return none
  let clamped := max BvDecideQbe.AriscaFFI.minWorkBytes.toUInt64 workBytes
  let needRaw := clamped.toNat + BvDecideQbe.AriscaFFI.alignPad
  let workBuf := allocWorkBuf needRaw.toUInt64
  let (accepted, _) ← BvDecideQbe.AriscaFFI.ariscaCheckBytes aigBA art workBuf
  if accepted then
    return some (mkAriscaCheckWitnessArray words, clamped.toNat, 1)
  else
    return none

private def solvePackedBVProg (progBA : ByteArray) (mkWitness : Unit → UnsatWitness)
    (initWorkBytes maxWorkBytes fuel : UInt64) : IO SolveOutcome := do
  let clampedMax := min defaultMaxWorkBytes (max 1 maxWorkBytes)
  let clampedInit := min clampedMax (max 1 initWorkBytes)
  go clampedMax 32 clampedInit 1
where
  go (clampedMax : UInt64) : Nat → UInt64 → Nat → IO SolveOutcome
    | 0, curWork, attempts =>
      return { result := .workTooSmall, workBytesUsed := curWork.toNat, attempts := attempts }
    | steps + 1, curWork, attempts => do
      let work := allocWorkBuf curWork
      let (rawRes, _) ← solveBVBytesRaw progBA work fuel
      match rawRes with
      | .unsat =>
        return {
          result := .unsat (mkWitness ())
          workBytesUsed := curWork.toNat
          attempts := attempts
        }
      | .sat model =>
        return {
          result := .sat model
          workBytesUsed := curWork.toNat
          attempts := attempts
        }
      | .unknown =>
        return {
          result := .unknown
          workBytesUsed := curWork.toNat
          attempts := attempts
        }
      | .timeout =>
        return {
          result := .timeout
          workBytesUsed := curWork.toNat
          attempts := attempts
        }
      | .workTooSmall =>
        if curWork < clampedMax then
          let nextWork :=
            if curWork > clampedMax / 2 then clampedMax else curWork * 2
          if nextWork <= curWork then
            return { result := .workTooSmall, workBytesUsed := curWork.toNat, attempts := attempts }
          else
            go clampedMax steps nextWork (attempts + 1)
        else
          return { result := .workTooSmall, workBytesUsed := curWork.toNat, attempts := attempts }

/-- Solve a `BVP1` 32-bit `Array Nat` word stream in-process via verified `bv_solve_bytes`,
with deterministic `2x` workspace retry on `.workTooSmall`. Zero axioms are emitted until
`witness.addAxiom` / `witness.addAxiomWithWsExpr` is explicitly invoked. -/
def solveBVProgArrayWithStats (words : Array Nat)
    (initWorkBytes : UInt64 := defaultInitWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (fuel : UInt64 := defaultFuel) : IO SolveOutcome := do
  let some progBA := packWordsArrayU32LE words
    | return { result := .unknown, workBytesUsed := 0, attempts := 0 }
  solvePackedBVProg progBA (fun () => mkUnsatWitnessArray words)
    initWorkBytes maxWorkBytes fuel

/-- Solve a `BVP1` 32-bit word stream in-process via verified `bv_solve_bytes`, with deterministic
`2x` workspace retry on `.workTooSmall` up to `min 1GiB maxWorkBytes`, returning `SolveOutcome`.
Zero axioms are emitted until `witness.addAxiom` is explicitly invoked. -/
def solveBVProgWithStats (words : List Nat)
    (initWorkBytes : UInt64 := defaultInitWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (fuel : UInt64 := defaultFuel) : IO SolveOutcome := do
  let some progBA := packWordsU32LE words
    | return { result := .unknown, workBytesUsed := 0, attempts := 0 }
  solvePackedBVProg progBA (fun () => mkUnsatWitness words)
    initWorkBytes maxWorkBytes fuel

/-- Solve a `BVP1` 32-bit word stream in-process via verified `bv_solve_bytes`. -/
def solveBVProg (words : List Nat)
    (initWorkBytes : UInt64 := defaultInitWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (fuel : UInt64 := defaultFuel) : IO VerifiedSolveResult := do
  return (← solveBVProgWithStats words initWorkBytes maxWorkBytes fuel).result

/-- Try to certify a `BVP1` miter `Array Nat` word stream in-process via verified bundled
`bv_solve_bytes_arisca` inside the trusted `FFI` boundary. Mints an `UnsatWitness` strictly
iff `bv_solve_bytes_arisca` returns `20` (`AR_ACCEPT`); zero axiom forgery is possible. -/
def solveBVProgArrayAriscaWithStats (words : Array Nat)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes) :
    IO (Option (UnsatWitness × Nat × Nat)) := do
  let some progBA := packWordsArrayU32LE words
    | return none
  let (accepted, workUsed, attempts) ←
    BvDecideQbe.AriscaFFI.solveBVBytesAriscaWithStats progBA maxWorkBytes
  if accepted then
    return some (mkUnsatWitnessArray words, workUsed, attempts)
  else
    return none

/-- Try to certify a `BVP1` miter `List Nat` word stream in-process via verified bundled
`bv_solve_bytes_arisca`. Returns `some witness` iff `bv_solve_bytes_arisca` returns `20`. -/
def solveBVProgArisca (words : List Nat)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes) : IO (Option UnsatWitness) := do
  let some progBA := packWordsU32LE words
    | return none
  let accepted ← BvDecideQbe.AriscaFFI.solveBVBytesArisca progBA maxWorkBytes
  if accepted then
    return some (mkUnsatWitness words)
  else
    return none

/-- Internal FFI self-test verifying CoW exclusivity (`lean_copy_sarray`), dirty-buffer
clearing (`0x00`/`0xA5`/`0xFF`), and pointer-alias isolation (`work == prog`) without
exposing `bv_solve_bytes` or forging any `UnsatWitness`. -/
def selfTestFfiInvariants (words : List Nat) (expectUnsat : Bool)
    (checkFuel1Timeout : Bool := true) : IO Unit := do
  let some progBA := packWordsU32LE words
    | throw (IO.userError "selfTestFfiInvariants: invalid word stream")
  -- 1. CoW exclusivity: shared `work` must remain untouched after `bv_solve_bytes` call.
  let sharedWork : ByteArray := ⟨Array.replicate 262144 (0xA5 : UInt8)⟩
  let (resCow, reusedWork) ← solveBVBytesRaw progBA sharedWork 100000000
  let okCow := if expectUnsat then resCow == .unsat else (resCow matches .sat _)
  if !okCow then
    throw (IO.userError "selfTestFfiInvariants: unexpected CoW solve result")
  for i in [:128] do
    if sharedWork.get! i != 0xA5 then
      throw (IO.userError s!"selfTestFfiInvariants: shared buffer mutated at byte {i}")
  -- 2. Exclusive dirty reuse with fuel=1 (when CDCL-hard) must clear M6Hdr and timeout.
  if checkFuel1Timeout then
    let (resTimeout, _) ← solveBVBytesRaw progBA reusedWork 1
    if resTimeout != .timeout then
      throw (IO.userError "selfTestFfiInvariants: exclusive dirty reuse fuel=1 did not timeout")
  else
    let (resAgain, _) ← solveBVBytesRaw progBA reusedWork 100000000
    if resAgain != resCow then
      throw (IO.userError "selfTestFfiInvariants: exclusive dirty reuse result mismatch")
  -- 3. Dirty fill determinism across 0x00 / 0xA5 / 0xFF.
  let mut refRes? : Option RawSolveResult := none
  for fill in #[0x00, 0xA5, 0xFF] do
    let dirty : ByteArray := ⟨Array.replicate 262144 fill⟩
    let (curRes, _) ← solveBVBytesRaw progBA dirty 100000000
    match refRes? with
    | none => refRes? := some curRes
    | some refRes =>
      if curRes != refRes then
        throw (IO.userError s!"selfTestFfiInvariants: dirty fill {fill} mismatch")
  -- 4. Pointer-alias isolation (`work == prog` padded to >= 4096 bytes) must not corrupt `prog`.
  let padWords := words ++ List.replicate 1024 0
  let some padBA := packWordsU32LE padWords
    | throw (IO.userError "selfTestFfiInvariants: padded pack failed")
  let snap := ByteArray.mk (padBA.data.map id)
  let _ ← solveBVBytesRaw padBA padBA 100000
  if padBA != snap then
    throw (IO.userError "selfTestFfiInvariants: aliased prog==work mutated input")

end BvDecideQbe
