module

public import BvDecideQbe.Config
import BvDecideQbe.JitRaw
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
@[extern c inline "lean_alloc_sarray(1, (size_t)#1, (size_t)#1)"]
private opaque allocWorkBuf (n : UInt64) : ByteArray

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
in pure Lean, matching `JitSolvers.decodeBvWorkResult` 1:1. -/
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

private def readCStr (ba : ByteArray) (secOff secSz strOff : Nat) : Option String := Id.run do
  if strOff >= secSz || secOff + secSz > ba.size then
    return none
  let mut i := secOff + strOff
  let hi := secOff + secSz
  let mut out := ByteArray.empty
  while i < hi do
    let b := ba.get! i
    if b == 0 then
      return String.fromUTF8? out
    out := out.push b
    i := i + 1
  return none

/-- Minimal zero-`LeanQbe`-dep reader for verified relocation-free ELF64 `ET_REL`
`kissat_solver.o`, returning `(archTag, textBytes, bvSolveOffset)`. -/
private def readRelocFreeBvSolveObj (ba : ByteArray) :
    Except String (UInt8 × ByteArray × Nat) := do
  if ba.size < 64 then
    throw "ffi-jit: kissat_solver.o truncated (< 64B)"
  if ba.get! 0 != 0x7f || ba.get! 1 != 0x45 || ba.get! 2 != 0x4c || ba.get! 3 != 0x46 ||
      ba.get! 4 != 2 || ba.get! 5 != 1 then
    throw "ffi-jit: kissat_solver.o is not a 64-bit little-endian ELF"
  if readU16LE ba 16 != 1 then
    throw "ffi-jit: kissat_solver.o is not ET_REL"
  let mach := readU16LE ba 18
  let archTag : UInt8 ←
    if mach == 0x003e then pure 1
    else if mach == 0x00b7 then pure 2
    else throw s!"ffi-jit: unsupported ELF machine {mach}"
  let shoff := (readU64LE ba 40).toNat
  let shentsz := readU16LE ba 58
  let shnum := readU16LE ba 60
  let shstrndx := readU16LE ba 62
  if shentsz < 64 || shnum == 0 || shstrndx >= shnum || shoff + shnum * shentsz > ba.size then
    throw "ffi-jit: malformed ELF64 section header table"
  let shstrHdr := shoff + shstrndx * shentsz
  let shstrOff := (readU64LE ba (shstrHdr + 24)).toNat
  let shstrSz := (readU64LE ba (shstrHdr + 32)).toNat
  if shstrOff + shstrSz > ba.size then
    throw "ffi-jit: malformed .shstrtab bounds"
  let mut textInfo? : Option (Nat × Nat × Nat) := none
  let mut symInfo? : Option (Nat × Nat × Nat × Nat) := none
  for i in [:shnum] do
    let hdr := shoff + i * shentsz
    let nameOff := (readU32LE ba hdr).toNat
    let shType := (readU32LE ba (hdr + 4)).toNat
    let sOff := (readU64LE ba (hdr + 24)).toNat
    let sSz := (readU64LE ba (hdr + 32)).toNat
    let sLink := (readU32LE ba (hdr + 40)).toNat
    let sEntSz := (readU64LE ba (hdr + 56)).toNat
    let name := (readCStr ba shstrOff shstrSz nameOff).getD ""
    if name == ".text" && shType == 1 then
      textInfo? := some (i, sOff, sSz)
    else if name == ".rodata" && sSz != 0 then
      throw "ffi-jit: non-empty .rodata unsupported"
    else if shType == 2 then
      symInfo? := some (sOff, sSz, sEntSz, sLink)
  let some (textIdx, textOff, textSz) := textInfo?
    | throw "ffi-jit: missing .text section"
  if textSz == 0 || textOff + textSz > ba.size then
    throw "ffi-jit: invalid .text section bounds"
  for i in [:shnum] do
    let hdr := shoff + i * shentsz
    let shType := (readU32LE ba (hdr + 4)).toNat
    let sSz := (readU64LE ba (hdr + 32)).toNat
    let sInfo := (readU32LE ba (hdr + 44)).toNat
    if (shType == 4 || shType == 9) && sInfo == textIdx && sSz != 0 then
      throw "ffi-jit: non-empty .text relocations unsupported"
  let some (symOff, symSz, symEntSz, symLink) := symInfo?
    | throw "ffi-jit: missing .symtab section"
  if symEntSz < 24 || symOff + symSz > ba.size || symLink >= shnum then
    throw "ffi-jit: invalid .symtab section"
  let strHdr := shoff + symLink * shentsz
  let strOff := (readU64LE ba (strHdr + 24)).toNat
  let strSz := (readU64LE ba (strHdr + 32)).toNat
  if strOff + strSz > ba.size then
    throw "ffi-jit: invalid .strtab section"
  let nSyms := symSz / symEntSz
  let mut entryOff? : Option Nat := none
  for i in [1:nSyms] do
    let eOff := symOff + i * symEntSz
    let stName := (readU32LE ba eOff).toNat
    let stInfo := ba.get! (eOff + 4)
    let stShndx := readU16LE ba (eOff + 6)
    let stVal := (readU64LE ba (eOff + 8)).toNat
    if stShndx == 0 && stName != 0 then
      throw "ffi-jit: unresolved undefined symbol in kissat_solver.o"
    if stShndx == textIdx && (stInfo >>> 4) == 1 then
      if readCStr ba strOff strSz stName == some "bv_solve_bytes" then
        if stVal >= textSz then
          throw "ffi-jit: bv_solve_bytes entry offset out of bounds"
        entryOff? := some stVal
  let some entryOff := entryOff?
    | throw "ffi-jit: symbol 'bv_solve_bytes' not found in kissat_solver.o"
  return (archTag, ba.extract textOff (textOff + textSz), entryOff)

private def findObjFromProcMaps : IO (Option System.FilePath) := do
  if System.Platform.isOSX || System.Platform.isWindows then
    return none
  let maps ← try IO.FS.readFile "/proc/self/maps" catch _ => pure ""
  for line in maps.splitOn "\n" do
    if (line.splitOn "libkissat_qbe.so").length > 1 then
      let parts := line.splitOn " "
      if let some pStr := parts.getLast? then
        let p : System.FilePath := ⟨pStr.trimAscii.toString⟩
        if let some libDir := p.parent then
          if let some buildDir := libDir.parent then
            let cand := buildDir / "c" / "kissat_solver.o"
            if ← cand.pathExists then
              return some cand
  return none

private def findKissatObjPath : IO System.FilePath := do
  if let some envPath ← IO.getEnv "BVDQ_JIT_OBJ" then
    let p : System.FilePath := ⟨envPath⟩
    if ← p.pathExists then
      return p
  let mut cands : Array System.FilePath := #[
    ⟨".lake/build/c/kissat_solver.o"⟩,
    ⟨"bv_decide_qbe/.lake/build/c/kissat_solver.o"⟩
  ]
  if let some appDir := (← IO.appPath).parent then
    if let some buildDir := appDir.parent then
      cands := cands.push (buildDir / "c" / "kissat_solver.o")
  for c in cands do
    if ← c.pathExists then
      return c
  if let some p ← findObjFromProcMaps then
    return p
  throw (IO.userError
    "ffi-jit: could not locate verified .lake/build/c/kissat_solver.o (set BVDQ_JIT_OBJ)")

private initialize jitBvSolveCacheRef : IO.Ref (Option (USize × USize × USize)) ← IO.mkRef none
private initialize jitBackendCallsRef : IO.Ref Nat ← IO.mkRef 0

/-- Number of `bv_solve_bytes` calls executed through the W^X `.jit` backend in this process. -/
def jitBackendCallCount : IO Nat :=
  jitBackendCallsRef.get

private def getOrLoadJitBvSolveFn : IO USize := do
  if let some (_, _, fn) ← jitBvSolveCacheRef.get then
    return fn
  let objPath ← findKissatObjPath
  let objBytes ← IO.FS.readBinFile objPath
  let (archTag, textBytes, entryOff) ←
    match readRelocFreeBvSolveObj objBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError e)
  let base ← BvDecideQbe.JitRaw.mapRxRaw textBytes BvDecideQbe.JitRaw.hostMapFlags
    BvDecideQbe.JitRaw.hostUseMapJit archTag
  let fn := base + entryOff.toUSize
  jitBvSolveCacheRef.set (some (base, textBytes.size.toUSize, fn))
  return fn

private def solveBVBytesRaw (prog : @& ByteArray) (work : ByteArray) (fuel : UInt64)
    (backend : SolverBackend := .aot) : IO (RawSolveResult × ByteArray) := do
  if work.size < bvAlignPad + m6HdrTotalBytes then
    return (.workTooSmall, work)
  if fuel == 0 then
    return (.timeout, work)
  let (rc, alignOff, workAddr, work') ←
    match backend with
    | .aot => bvSolveBytesCallRaw prog work fuel m6HdrTotalBytes.toUSize
    | .jit => do
      let fn ← getOrLoadJitBvSolveFn
      jitBackendCallsRef.modify (· + 1)
      BvDecideQbe.JitRaw.call5BytesAlignedRaw fn prog work fuel m6HdrTotalBytes.toUSize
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

/-- Default Kissat fuel budget (`10` seconds). -/
def defaultFuel : UInt64 := fuelOfTimeout 10

/-- Unforgeable UNSAT witness produced only when in-process `bv_solve_bytes` returns `20`.
Constructor `UnsatWitness.mk` is `private` to `BvDecideQbe.FFI`. -/
structure UnsatWitness where
  private mk ::
  words : List Nat
  addAxiom : (axiomDeclRange? : Option Syntax := none) → MetaM Name
  addAxiomWithWsExpr : (axiomDeclRange? : Option Syntax := none) → MetaM (Name × Expr)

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

/-- Build the `Prop` matching `LinkedCert` conclusion word-for-word:
`∃ e : BVLogicalExpr, BVProg.parse (BVProg.wordsToBytesLE ws) = some e ∧ e.Unsat`. -/
private def mkBvSolveAxiomType (wsExpr : Expr) : Expr :=
  let bvLogTy := mkConst ``BVLogicalExpr
  let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
  let bytesExpr := mkApp (mkConst bvProgWordsToBytesLEName) wsExpr
  let parsedExpr := mkApp (mkConst bvProgParseName) bytesExpr
  let eqExpr := mkApp3 (mkConst ``Eq [1]) optBvLogTy parsedExpr
    (mkApp2 (mkConst ``Option.some [0]) bvLogTy (mkBVar 0))
  let unsatExpr := mkApp (mkConst ``BVLogicalExpr.Unsat) (mkBVar 0)
  let pred := mkLambda `e .default bvLogTy (mkApp2 (mkConst ``And) eqExpr unsatExpr)
  mkApp2 (mkConst ``Exists [1]) bvLogTy pred

private def getClosedU32NatLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal w) => if w < bvProgU32Bound then some w else none
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat [])) (.lit (.natVal w))) _ =>
    if w < bvProgU32Bound then some w else none
  | _ => none

private partial def isClosedU32NatListExpr (e : Expr) : Bool :=
  match e with
  | .app (.const ``List.nil [0]) (.const ``Nat []) => true
  | .app (.app (.app (.const ``List.cons [0]) (.const ``Nat [])) hd) tl =>
    (getClosedU32NatLit? hd).isSome && isClosedU32NatListExpr tl
  | _ => false

/-- Structurally validate that `ty` has the exact trusted `bv_solve_bytes` axiom shape:
`∃ e : BVLogicalExpr, BVProg.parse (BVProg.wordsToBytesLE ws) = some e ∧ e.Unsat`
with a closed `List Nat` of `< 2^32` literals. Defends axiom audits against prefix spoofing. -/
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
          isClosedU32NatListExpr wsExpr
      | _ => false
    | _ => false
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

private def emitBvSolveAxiom (wsExpr : Expr) (axiomDeclRange? : Option Syntax) :
    MetaM (Name × Expr) := do
  let axType := mkBvSolveAxiomType wsExpr
  let auxAxiomName ← Lean.mkAuxDeclName `_leanqbe.bv_solve.ax
  Lean.addDecl <| .axiomDecl {
    name := auxAxiomName
    levelParams := []
    type := axType
    isUnsafe := false
  }
  if let some ref := axiomDeclRange? then
    Elab.addDeclarationRangesFromSyntax auxAxiomName ref
  return (auxAxiomName, wsExpr)

private def mkUnsatWitness (words : List Nat) : UnsatWitness :=
  let commit := fun axiomDeclRange? =>
    emitBvSolveAxiom (mkNatListExpr words) axiomDeclRange?
  {
    words := words
    addAxiom := fun axiomDeclRange? => return (← commit axiomDeclRange?).1
    addAxiomWithWsExpr := commit
  }

private def mkUnsatWitnessArray (words : Array Nat) : UnsatWitness :=
  let commit := fun axiomDeclRange? =>
    emitBvSolveAxiom (mkNatListExprArray words) axiomDeclRange?
  {
    words := words.toList
    addAxiom := fun axiomDeclRange? => return (← commit axiomDeclRange?).1
    addAxiomWithWsExpr := commit
  }

private def solvePackedBVProg (progBA : ByteArray) (mkWitness : Unit → UnsatWitness)
    (initWorkBytes maxWorkBytes fuel : UInt64)
    (backend : SolverBackend := .aot) : IO SolveOutcome := do
  let clampedMax := min defaultMaxWorkBytes (max 1 maxWorkBytes)
  let clampedInit := min clampedMax (max 1 initWorkBytes)
  go clampedMax 32 clampedInit 1
where
  go (clampedMax : UInt64) : Nat → UInt64 → Nat → IO SolveOutcome
    | 0, curWork, attempts =>
      return { result := .workTooSmall, workBytesUsed := curWork.toNat, attempts := attempts }
    | steps + 1, curWork, attempts => do
      let work := allocWorkBuf curWork
      let (rawRes, _) ← solveBVBytesRaw progBA work fuel backend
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
    (fuel : UInt64 := defaultFuel)
    (backend : SolverBackend := .aot) : IO SolveOutcome := do
  let some progBA := packWordsArrayU32LE words
    | return { result := .unknown, workBytesUsed := 0, attempts := 0 }
  solvePackedBVProg progBA (fun () => mkUnsatWitnessArray words)
    initWorkBytes maxWorkBytes fuel backend

/-- Solve a `BVP1` 32-bit word stream in-process via verified `bv_solve_bytes`, with deterministic
`2x` workspace retry on `.workTooSmall` up to `min 1GiB maxWorkBytes`, returning `SolveOutcome`.
Zero axioms are emitted until `witness.addAxiom` is explicitly invoked. -/
def solveBVProgWithStats (words : List Nat)
    (initWorkBytes : UInt64 := defaultInitWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (fuel : UInt64 := defaultFuel)
    (backend : SolverBackend := .aot) : IO SolveOutcome := do
  let some progBA := packWordsU32LE words
    | return { result := .unknown, workBytesUsed := 0, attempts := 0 }
  solvePackedBVProg progBA (fun () => mkUnsatWitness words)
    initWorkBytes maxWorkBytes fuel backend

/-- Solve a `BVP1` 32-bit word stream in-process via verified `bv_solve_bytes`. -/
def solveBVProg (words : List Nat)
    (initWorkBytes : UInt64 := defaultInitWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (fuel : UInt64 := defaultFuel)
    (backend : SolverBackend := .aot) : IO VerifiedSolveResult := do
  return (← solveBVProgWithStats words initWorkBytes maxWorkBytes fuel backend).result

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
