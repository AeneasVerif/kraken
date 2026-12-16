/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.X64.PrintATT
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Driver
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Frontend.C0.Lower
public import LeanQbe.T.Frontend.C0.ToFlat
public import LeanQbe.T.LeanLCNF.Lower1Fast

/-!
# Self-Hosting Wave B1 Standalone LeanQbe Compiler CLI (`SelfHostWaveB1CompilerKernels`, SH-4)

Pure-Lean standalone x86-64 compiler backend & multi-frontend CLI (`leanqbeSelfHostCliMain`)
compiled verbatim through BOTH:
1. `LeanLCNF` (`FromIRElab` → `lowerModuleHoFast` → `Driver.compileTFlatFnTablesWith` →
   `Amd64.AsmV2.assembleDirectivesToElf64`, linked ONLY against 152-fn pure-C0 `rtC0SelfHostMod` +
   POSIX `test/lcnf/lcnf_io_shim.c`, with ZERO `libleanshared`, ZERO `libgmp`, and ZERO `libm`).
2. Lean 4's built-in compiler (`lean -c` → `leanc -O3`).

Pipelines exercised inside `leanqbe_selfhost_cli`:
- **Frontends**:
  - Built-in `LeanQbe.T` (`tqbe`) & C0 modules (`lrat_bytes`, `lrat_trim`, `bignum_mul4x4`, `uf`,
    `chacha20`, `kissat_heap`, `kissat_backtrack`, `kissat_heap_backtrack`).
  - `Frontend.C0.compileC0Source` (`--c0 <input.c>`: C0 lexer, preprocessor, parser, struct layout,
    SSA/switch lowering, and `lExprToTFlat`).
  - `LeanLCNF.lowerModuleHoFast` (`lcnf_demo` and `--lcnf <input.lcbin>`: `O(N log N)` Lean 4 LCNF
    defunctionalized closure & Perceus RC lowering).
- **Mid-End & Backend**:
  - `Module.optInline`, `earlyOptFlatWith`, `midStageFlatWithCfgTables` (`-O0`..`-O3`),
    `Spill.hints`, `Rega.lowerFlatFnTables`, and `Amd64.x64Isa` (`Amd64.Isel` + `postPair`).
- **Emitters**:
  - `--emit=obj`: `Amd64.AsmV2.lowerDirectives` + `Asm.Elf64.serializeElf64` (`ET_REL` ELF64 `.o`).
  - `--emit=asm`: `Amd64.toATTAligned` / `Kraken.X64.toATT` (GNU AT&T x86-64 assembly).
  - `--emit=c99` / `--emit=h`: `PrintC.ppModulePrefixed` / `PrintC.ppHeaderPrefixed`.
  - `--il`: `PrintQbe.fns` (QBE IL).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SelfHostWaveB1CompilerKernels

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.LeanLCNF

@[expose] public section

/-! ## 1. Total Fuel-Bounded Binary Codec for `LcModule` (`encodeLcModule` / `decodeLcModule`) -/

/-- Decompose an arbitrary `Nat` into little-endian base-256 bytes (`[]` for `0`). -/
def natToBytesLE (n : Nat) : List UInt8 :=
  if h : n == 0 then []
  else UInt8.ofNat (n % 256) :: natToBytesLE (n / 256)
termination_by n
decreasing_by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by simpa using h)
  exact Nat.div_lt_self hpos (by decide)

def encU8 (b : ByteArray) (v : UInt8) : ByteArray :=
  b.push v

def encBool (b : ByteArray) (v : Bool) : ByteArray :=
  b.push (if v then 1 else 0)

def encU32LE (b : ByteArray) (n : Nat) : ByteArray :=
  b.push (UInt8.ofNat (n &&& 0xff))
    |>.push (UInt8.ofNat ((n >>> 8) &&& 0xff))
    |>.push (UInt8.ofNat ((n >>> 16) &&& 0xff))
    |>.push (UInt8.ofNat ((n >>> 24) &&& 0xff))

/-- Encode arbitrary-precision `Nat` (`1` byte for `< 254`, `3` bytes for `< 65536`, else
`255` + `u32` byte-length + little-endian base-256 limbs). -/
def encNat (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 254 then
    b.push (UInt8.ofNat n)
  else if n < 65536 then
    b.push 254
      |>.push (UInt8.ofNat (n &&& 0xff))
      |>.push (UInt8.ofNat ((n >>> 8) &&& 0xff))
  else
    let limbs := natToBytesLE n
    let b1 := encU32LE (b.push 255) limbs.length
    limbs.foldl ByteArray.push b1

def encStr (b : ByteArray) (s : String) : ByteArray := Id.run do
  let utf8 := s.toUTF8
  let mut out := encNat b utf8.size
  for i in [0:utf8.size] do
    out := out.push utf8[i]!
  return out

def encList {α : Type} (enc : ByteArray → α → ByteArray) (b : ByteArray) (xs : List α) :
    ByteArray :=
  xs.foldl enc (encNat b xs.length)

def encTy (b : ByteArray) : LcTy → ByteArray
  | .object => encU8 b 0
  | .tobject => encU8 b 1
  | .tagged => encU8 b 2
  | .erased => encU8 b 3
  | .void => encU8 b 4
  | .uint8 => encU8 b 5
  | .uint16 => encU8 b 6
  | .uint32 => encU8 b 7
  | .uint64 => encU8 b 8
  | .usize => encU8 b 9
  | .float => encU8 b 10

def encArg (b : ByteArray) : LcArg → ByteArray
  | .erased => encU8 b 0
  | .var id => encNat (encU8 b 1) id

def encLit (b : ByteArray) : LcLit → ByteArray
  | .nat n => encNat (encU8 b 0) n
  | .str s => encStr (encU8 b 1) s
  | .scalar n => encNat (encU8 b 2) n

def encCtor (b : ByteArray) (c : LcCtor) : ByteArray :=
  let b := encStr b c.name
  let b := encNat b c.cidx
  let b := encNat b c.size
  let b := encNat b c.usize
  encNat b c.ssize

def encVal (b : ByteArray) : LcVal → ByteArray
  | .lit l => encLit (encU8 b 0) l
  | .erased => encU8 b 1
  | .ap f args => encList encArg (encNat (encU8 b 2) f) args
  | .ctor c args => encList encArg (encCtor (encU8 b 3) c) args
  | .oproj i x => encNat (encNat (encU8 b 4) i) x
  | .uproj i x => encNat (encNat (encU8 b 5) i) x
  | .sproj n off x => encNat (encNat (encNat (encU8 b 6) n) off) x
  | .fap f args => encList encArg (encStr (encU8 b 7) f) args
  | .pap f args => encList encArg (encStr (encU8 b 8) f) args
  | .reset n x => encNat (encNat (encU8 b 9) n) x
  | .reuse x c upd args => encList encArg (encBool (encCtor (encNat (encU8 b 10) x) c) upd) args
  | .box ty x => encNat (encTy (encU8 b 11) ty) x
  | .unbox x => encNat (encU8 b 12) x
  | .isShared x => encNat (encU8 b 13) x

def encParam (b : ByteArray) (p : LcParam) : ByteArray :=
  encBool (encTy (encNat b p.id) p.ty) p.borrow

def encPat (b : ByteArray) : LcPat → ByteArray
  | .ctor cidx nm => encStr (encNat (encU8 b 0) cidx) nm
  | .dflt => encU8 b 1

mutual
def encCode (c : LcCode) (b : ByteArray) : ByteArray :=
  match c with
  | .let_ x ty v k => encCode k (encVal (encTy (encNat (encU8 b 0) x) ty) v)
  | .jp j ps body k => encCode k (encCode body (encList encParam (encNat (encU8 b 1) j) ps))
  | .jmp j args => encList encArg (encNat (encU8 b 2) j) args
  | .cases x alts => encAltsGo alts (encNat (encNat (encU8 b 3) x) alts.length)
  | .ret x => encArg (encU8 b 4) x
  | .unreach => encU8 b 5
  | .oset x i y k => encCode k (encArg (encNat (encNat (encU8 b 6) x) i) y)
  | .uset x i y k => encCode k (encNat (encNat (encNat (encU8 b 7) x) i) y)
  | .sset x n off y ty k =>
    encCode k (encTy (encNat (encNat (encNat (encNat (encU8 b 8) x) n) off) y) ty)
  | .setTag x cidx k => encCode k (encNat (encNat (encU8 b 9) x) cidx)
  | .inc x n chk k => encCode k (encBool (encNat (encNat (encU8 b 10) x) n) chk)
  | .dec x n chk k => encCode k (encBool (encNat (encNat (encU8 b 11) x) n) chk)
  | .del x k => encCode k (encNat (encU8 b 12) x)

def encAltsGo : List (LcPat × LcCode) → ByteArray → ByteArray
  | [], b => b
  | (p, c) :: rest, b => encAltsGo rest (encCode c (encPat b p))
end

def encDecl (b : ByteArray) (d : LcDecl) : ByteArray :=
  encCode d.body (encTy (encList encParam (encStr b d.name) d.params) d.retTy)

def encExtern (b : ByteArray) (e : LcExtern) : ByteArray :=
  encTy (encList encTy (encStr b e.name) e.params) e.retTy

def encSnap (b : ByteArray) (s : LcSnap) : ByteArray :=
  encStr (encStr (encStr b s.name) s.mono) s.impure

/-- Serialize an `LcModule` into a compact `LCB1` binary `ByteArray`. -/
def encodeLcModule (m : LcModule) : ByteArray :=
  let hdr := ByteArray.empty.push 0x4c |>.push 0x43 |>.push 0x42 |>.push 0x31
  let b := encStr hdr m.name
  let b := encList encStr b m.roots
  let b := encList encDecl b m.decls
  let b := encList encExtern b m.externs
  encList encSnap b m.snaps

def decU8 (bs : ByteArray) (pos : Nat) : Except String (UInt8 × Nat) :=
  if h : pos < bs.size then .ok (bs[pos]'h, pos + 1)
  else .error "LcBin: unexpected EOF reading byte"

def decBool (bs : ByteArray) (pos : Nat) : Except String (Bool × Nat) := do
  let (v, pos1) ← decU8 bs pos
  match v with
  | 0 => .ok (false, pos1)
  | 1 => .ok (true, pos1)
  | _ => .error s!"LcBin: invalid Bool tag {v}"

def decU32LE (bs : ByteArray) (pos : Nat) : Except String (Nat × Nat) :=
  if h : pos + 3 < bs.size then
    let b0 := (bs[pos]'(by omega)).toNat
    let b1 := (bs[pos + 1]'(by omega)).toNat
    let b2 := (bs[pos + 2]'(by omega)).toNat
    let b3 := (bs[pos + 3]'h).toNat
    .ok (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24), pos + 4)
  else .error "LcBin: unexpected EOF reading u32"

def bytesToNatLEAux (bs : ByteArray) (base : Nat) : Nat → Except String Nat
  | 0 => .ok 0
  | k + 1 => do
    let hi ← bytesToNatLEAux bs (base + 1) k
    if h : base < bs.size then
      .ok ((bs[base]'h).toNat + 256 * hi)
    else .error "LcBin: unexpected EOF reading big Nat limbs"

def decNat (bs : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let (tag, pos1) ← decU8 bs pos
  if tag < 254 then
    .ok (tag.toNat, pos1)
  else if tag == 254 then
    if h : pos1 + 1 < bs.size then
      let lo := (bs[pos1]'(by omega)).toNat
      let hi := (bs[pos1 + 1]'h).toNat
      .ok (lo ||| (hi <<< 8), pos1 + 2)
    else .error "LcBin: unexpected EOF reading u16 Nat"
  else
    let (len, pos2) ← decU32LE bs pos1
    if pos2 + len > bs.size then
      .error "LcBin: Nat limb length exceeds buffer"
    else
      let v ← bytesToNatLEAux bs pos2 len
      .ok (v, pos2 + len)

def decStr (bs : ByteArray) (pos : Nat) : Except String (String × Nat) := do
  let (len, pos1) ← decNat bs pos
  if pos1 + len > bs.size then
    .error "LcBin: String byte length exceeds buffer"
  else
    let slice := bs.extract pos1 (pos1 + len)
    match String.fromUTF8? slice with
    | some s => .ok (s, pos1 + len)
    | none => .error "LcBin: invalid UTF-8 string"

def decListAux {α : Type} (dec : ByteArray → Nat → Except String (α × Nat))
    (bs : ByteArray) : Nat → Nat → List α → Except String (List α × Nat)
  | 0, pos, acc => .ok (acc.reverse, pos)
  | n + 1, pos, acc => do
    let (x, pos1) ← dec bs pos
    decListAux dec bs n pos1 (x :: acc)

def decList {α : Type} (dec : ByteArray → Nat → Except String (α × Nat))
    (bs : ByteArray) (pos : Nat) : Except String (List α × Nat) := do
  let (n, pos1) ← decNat bs pos
  if n > bs.size then .error "LcBin: list length exceeds buffer size"
  else decListAux dec bs n pos1 []

def decTy (bs : ByteArray) (pos : Nat) : Except String (LcTy × Nat) := do
  let (t, pos1) ← decU8 bs pos
  match t with
  | 0 => .ok (.object, pos1)
  | 1 => .ok (.tobject, pos1)
  | 2 => .ok (.tagged, pos1)
  | 3 => .ok (.erased, pos1)
  | 4 => .ok (.void, pos1)
  | 5 => .ok (.uint8, pos1)
  | 6 => .ok (.uint16, pos1)
  | 7 => .ok (.uint32, pos1)
  | 8 => .ok (.uint64, pos1)
  | 9 => .ok (.usize, pos1)
  | 10 => .ok (.float, pos1)
  | _ => .error s!"LcBin: invalid LcTy tag {t}"

def decArg (bs : ByteArray) (pos : Nat) : Except String (LcArg × Nat) := do
  let (t, pos1) ← decU8 bs pos
  match t with
  | 0 => .ok (.erased, pos1)
  | 1 => do let (id, pos2) ← decNat bs pos1; .ok (.var id, pos2)
  | _ => .error s!"LcBin: invalid LcArg tag {t}"

def decLit (bs : ByteArray) (pos : Nat) : Except String (LcLit × Nat) := do
  let (t, pos1) ← decU8 bs pos
  match t with
  | 0 => do let (n, pos2) ← decNat bs pos1; .ok (.nat n, pos2)
  | 1 => do let (s, pos2) ← decStr bs pos1; .ok (.str s, pos2)
  | 2 => do let (n, pos2) ← decNat bs pos1; .ok (.scalar n, pos2)
  | _ => .error s!"LcBin: invalid LcLit tag {t}"

def decCtor (bs : ByteArray) (pos : Nat) : Except String (LcCtor × Nat) := do
  let (name, p1) ← decStr bs pos
  let (cidx, p2) ← decNat bs p1
  let (size, p3) ← decNat bs p2
  let (usize, p4) ← decNat bs p3
  let (ssize, p5) ← decNat bs p4
  .ok ({ name, cidx, size, usize, ssize }, p5)

def decVal (bs : ByteArray) (pos : Nat) : Except String (LcVal × Nat) := do
  let (t, p1) ← decU8 bs pos
  match t with
  | 0 => do let (l, p2) ← decLit bs p1; .ok (.lit l, p2)
  | 1 => .ok (.erased, p1)
  | 2 => do
    let (f, p2) ← decNat bs p1
    let (as, p3) ← decList decArg bs p2
    .ok (.ap f as, p3)
  | 3 => do
    let (c, p2) ← decCtor bs p1
    let (as, p3) ← decList decArg bs p2
    .ok (.ctor c as, p3)
  | 4 => do let (i, p2) ← decNat bs p1; let (x, p3) ← decNat bs p2; .ok (.oproj i x, p3)
  | 5 => do let (i, p2) ← decNat bs p1; let (x, p3) ← decNat bs p2; .ok (.uproj i x, p3)
  | 6 => do
    let (n, p2) ← decNat bs p1
    let (off, p3) ← decNat bs p2
    let (x, p4) ← decNat bs p3
    .ok (.sproj n off x, p4)
  | 7 => do
    let (f, p2) ← decStr bs p1
    let (as, p3) ← decList decArg bs p2
    .ok (.fap f as, p3)
  | 8 => do
    let (f, p2) ← decStr bs p1
    let (as, p3) ← decList decArg bs p2
    .ok (.pap f as, p3)
  | 9 => do let (n, p2) ← decNat bs p1; let (x, p3) ← decNat bs p2; .ok (.reset n x, p3)
  | 10 => do
    let (x, p2) ← decNat bs p1
    let (c, p3) ← decCtor bs p2
    let (upd, p4) ← decBool bs p3
    let (as, p5) ← decList decArg bs p4
    .ok (.reuse x c upd as, p5)
  | 11 => do let (ty, p2) ← decTy bs p1; let (x, p3) ← decNat bs p2; .ok (.box ty x, p3)
  | 12 => do let (x, p2) ← decNat bs p1; .ok (.unbox x, p2)
  | 13 => do let (x, p2) ← decNat bs p1; .ok (.isShared x, p2)
  | _ => .error s!"LcBin: invalid LcVal tag {t}"

def decParam (bs : ByteArray) (pos : Nat) : Except String (LcParam × Nat) := do
  let (id, p1) ← decNat bs pos
  let (ty, p2) ← decTy bs p1
  let (borrow, p3) ← decBool bs p2
  .ok ({ id, ty, borrow }, p3)

def decPat (bs : ByteArray) (pos : Nat) : Except String (LcPat × Nat) := do
  let (t, p1) ← decU8 bs pos
  match t with
  | 0 => do let (cidx, p2) ← decNat bs p1; let (nm, p3) ← decStr bs p2; .ok (.ctor cidx nm, p3)
  | 1 => .ok (.dflt, p1)
  | _ => .error s!"LcBin: invalid LcPat tag {t}"

mutual
def decCode (bs : ByteArray) : Nat → Nat → Except String (LcCode × Nat)
  | 0, _ => .error "LcBin: decode fuel exhausted"
  | fuel + 1, pos => do
    let (t, p1) ← decU8 bs pos
    match t with
    | 0 => do
      let (x, p2) ← decNat bs p1
      let (ty, p3) ← decTy bs p2
      let (v, p4) ← decVal bs p3
      let (k, p5) ← decCode bs fuel p4
      .ok (.let_ x ty v k, p5)
    | 1 => do
      let (j, p2) ← decNat bs p1
      let (ps, p3) ← decList decParam bs p2
      let (body, p4) ← decCode bs fuel p3
      let (k, p5) ← decCode bs fuel p4
      .ok (.jp j ps body k, p5)
    | 2 => do
      let (j, p2) ← decNat bs p1
      let (as, p3) ← decList decArg bs p2
      .ok (.jmp j as, p3)
    | 3 => do
      let (x, p2) ← decNat bs p1
      let (n, p3) ← decNat bs p2
      if n > bs.size then .error "LcBin: cases alt count exceeds buffer"
      else
        let (alts, p4) ← decAlts bs fuel n p3 []
        .ok (.cases x alts, p4)
    | 4 => do let (a, p2) ← decArg bs p1; .ok (.ret a, p2)
    | 5 => .ok (.unreach, p1)
    | 6 => do
      let (x, p2) ← decNat bs p1
      let (i, p3) ← decNat bs p2
      let (y, p4) ← decArg bs p3
      let (k, p5) ← decCode bs fuel p4
      .ok (.oset x i y k, p5)
    | 7 => do
      let (x, p2) ← decNat bs p1
      let (i, p3) ← decNat bs p2
      let (y, p4) ← decNat bs p3
      let (k, p5) ← decCode bs fuel p4
      .ok (.uset x i y k, p5)
    | 8 => do
      let (x, p2) ← decNat bs p1
      let (n, p3) ← decNat bs p2
      let (off, p4) ← decNat bs p3
      let (y, p5) ← decNat bs p4
      let (ty, p6) ← decTy bs p5
      let (k, p7) ← decCode bs fuel p6
      .ok (.sset x n off y ty k, p7)
    | 9 => do
      let (x, p2) ← decNat bs p1
      let (cidx, p3) ← decNat bs p2
      let (k, p4) ← decCode bs fuel p3
      .ok (.setTag x cidx k, p4)
    | 10 => do
      let (x, p2) ← decNat bs p1
      let (n, p3) ← decNat bs p2
      let (chk, p4) ← decBool bs p3
      let (k, p5) ← decCode bs fuel p4
      .ok (.inc x n chk k, p5)
    | 11 => do
      let (x, p2) ← decNat bs p1
      let (n, p3) ← decNat bs p2
      let (chk, p4) ← decBool bs p3
      let (k, p5) ← decCode bs fuel p4
      .ok (.dec x n chk k, p5)
    | 12 => do
      let (x, p2) ← decNat bs p1
      let (k, p3) ← decCode bs fuel p2
      .ok (.del x k, p3)
    | _ => .error s!"LcBin: invalid LcCode tag {t}"

def decAlts (bs : ByteArray) :
    Nat → Nat → Nat → List (LcPat × LcCode) → Except String (List (LcPat × LcCode) × Nat)
  | _, 0, pos, acc => .ok (acc.reverse, pos)
  | 0, _ + 1, _, _ => .error "LcBin: decode fuel exhausted in alts"
  | fuel + 1, cnt + 1, pos, acc => do
    let (pat, p1) ← decPat bs pos
    let (code, p2) ← decCode bs fuel p1
    decAlts bs fuel cnt p2 ((pat, code) :: acc)
end

def decDecl (fuel : Nat) (bs : ByteArray) (pos : Nat) : Except String (LcDecl × Nat) := do
  let (name, p1) ← decStr bs pos
  let (params, p2) ← decList decParam bs p1
  let (retTy, p3) ← decTy bs p2
  let (body, p4) ← decCode bs fuel p3
  .ok ({ name, params, retTy, body }, p4)

def decExtern (bs : ByteArray) (pos : Nat) : Except String (LcExtern × Nat) := do
  let (name, p1) ← decStr bs pos
  let (params, p2) ← decList decTy bs p1
  let (retTy, p3) ← decTy bs p2
  .ok ({ name, params, retTy }, p3)

def decSnap (bs : ByteArray) (pos : Nat) : Except String (LcSnap × Nat) := do
  let (name, p1) ← decStr bs pos
  let (mono, p2) ← decStr bs p1
  let (impure, p3) ← decStr bs p2
  .ok ({ name, mono, impure }, p3)

/-- Deserialize an `LCB1` binary `ByteArray` back into an `LcModule`. -/
def decodeLcModule (bs : ByteArray) : Except String LcModule := do
  if bs.size < 4 || bs[0]! != 0x4c || bs[1]! != 0x43 || bs[2]! != 0x42 || bs[3]! != 0x31 then
    throw "LcBin: bad magic header (expected LCB1)"
  let fuel := bs.size + 1
  let (name, p1) ← decStr bs 4
  let (roots, p2) ← decList decStr bs p1
  let (decls, p3) ← decList (decDecl fuel) bs p2
  let (externs, p4) ← decList decExtern bs p3
  let (snaps, p5) ← decList decSnap bs p4
  if p5 != bs.size then
    throw s!"LcBin: trailing bytes ({bs.size - p5} B unconsumed)"
  pure { name, roots, decls, externs, snaps }

/-! ## 2. Self-Hosted Compiler Target Catalog & Unified Multi-Frontend x86-64 Pipeline -/

end

public section

/-- Closed 11-function Kissat VSIDS binary max-heap + literal assignment + phase-saving +
chronological backtracking module (`0` undefined externs). -/
def kissatHeapBacktrackFns : List Fn :=
  Examples.Kissat.Src.Heap.heap_fns ++ Examples.Kissat.Src.Backtrack.backtrack_fns

/-- Extended built-in target catalog combining all `LeanQbe.T.programs` (`lrat_bytes`, `lrat_trim`,
`bignum_mul4x4`, `uf`, `chacha20`, ...) with real Kissat C0 subsystems. -/
def selfHostFnPrograms : List (String × List Fn) :=
  programs ++
    [ ("kissat_heap", Examples.Kissat.Src.Heap.heap_fns)
    , ("kissat_backtrack", Examples.Kissat.Src.Backtrack.backtrack_fns)
    , ("kissat_heap_backtrack", kissatHeapBacktrackFns) ]

def allSelfHostTargetNames : List String :=
  selfHostFnPrograms.map Prod.fst

/-- `Type 0` loaded compiler input: either a validated built-in `selfHostFnPrograms` key or
already-lowered first-order `Frontend.C0.TFlatFn`s (from `--c0` or `LeanLCNF.lowerModuleHoFast`). -/
inductive LoadedInput : Type where
  | builtinProg (name : String)
  | tflats (tfs : List Frontend.C0.TFlatFn)

/-- Self-hosted CLI input selector. -/
inductive InputSource where
  | builtin (name : String)
  | c0File (path : String) (exits : List String)
  | lcnfFile (path : String)

/-- Self-hosted CLI command action. -/
inductive SelfHostAction where
  | list
  | il (src : InputSource)
  | bench (rounds : Nat)
  | compile (mode : Driver.EmitMode) (align : Bool) (out? hdr? pfx? : Option String)
      (src : InputSource) (optCfg : OptConfig)

def parseSelfHostArgsGo (mode : Driver.EmitMode) (align ilMode : Bool)
    (out? hdr? pfx? : Option String) (exits : List String) (src? : Option InputSource)
    (optCfg : OptConfig) : List String → Except String SelfHostAction
  | [] =>
    match src? with
    | none =>
      .error ("usage: leanqbe_selfhost_cli [-O0..-O3] [--opt-flags=<spec>] [--no-loop-align] " ++
        "[--emit=asm|obj|c99|h] [-o <out>] [--header <out.h>] [--sym-prefix <pfx>] " ++
        "(<program> | --c0 <in.c> [--exit <sym>] | --lcnf <in.lcbin>) | " ++
        "--il (<program> | --c0 <in.c> | --lcnf <in.lcbin>) | --bench <rounds> | --list")
    | some src =>
      let src' := match src with
        | .c0File p _ => .c0File p exits.reverse
        | other => other
      if ilMode then .ok (.il src')
      else if mode == .obj && out?.isNone then
        .error "leanqbe_selfhost_cli: --emit=obj requires -o <out.o>"
      else .ok (.compile mode align out? hdr? pfx? src' optCfg)
  | "--no-loop-align" :: xs =>
    parseSelfHostArgsGo mode false ilMode out? hdr? pfx? exits src? optCfg xs
  | "--il" :: xs =>
    parseSelfHostArgsGo mode align true out? hdr? pfx? exits src? optCfg xs
  | "-O0" :: xs =>
    parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits src? OptConfig.o0 xs
  | "-O1" :: xs =>
    parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits src? OptConfig.o1 xs
  | "-O2" :: xs =>
    parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits src? OptConfig.o2 xs
  | "-O3" :: xs =>
    parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits src? OptConfig.o3 xs
  | "--opt-flags" :: spec :: xs => do
    let cfg' ← Driver.parseOptFlags optCfg spec
    parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits src? cfg' xs
  | "--emit=asm" :: xs | "--emit" :: "asm" :: xs =>
    parseSelfHostArgsGo .asm align ilMode out? hdr? pfx? exits src? optCfg xs
  | "--emit=obj" :: xs | "--emit" :: "obj" :: xs =>
    parseSelfHostArgsGo .obj align ilMode out? hdr? pfx? exits src? optCfg xs
  | "--emit=c99" :: xs | "--emit" :: "c99" :: xs =>
    parseSelfHostArgsGo .c99 align ilMode out? hdr? pfx? exits src? optCfg xs
  | "--emit=h" :: xs | "--emit=header" :: xs | "--emit" :: "h" :: xs | "--emit" :: "header" :: xs =>
    parseSelfHostArgsGo .header align ilMode out? hdr? pfx? exits src? optCfg xs
  | "-o" :: path :: xs =>
    if out?.isSome then .error "leanqbe_selfhost_cli: duplicate -o flag"
    else parseSelfHostArgsGo mode align ilMode (some path) hdr? pfx? exits src? optCfg xs
  | "--header" :: path :: xs =>
    if hdr?.isSome then .error "leanqbe_selfhost_cli: duplicate --header flag"
    else parseSelfHostArgsGo mode align ilMode out? (some path) pfx? exits src? optCfg xs
  | "--sym-prefix" :: pfx :: xs =>
    if pfx?.isSome then .error "leanqbe_selfhost_cli: duplicate --sym-prefix flag"
    else parseSelfHostArgsGo mode align ilMode out? hdr? (some pfx) exits src? optCfg xs
  | "--c0" :: path :: xs =>
    if src?.isSome then .error "leanqbe_selfhost_cli: multiple input sources specified"
    else parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits (some (.c0File path [])) optCfg
      xs
  | "--exit" :: sym :: xs =>
    parseSelfHostArgsGo mode align ilMode out? hdr? pfx? (sym :: exits) src? optCfg xs
  | "--lcnf" :: path :: xs =>
    if src?.isSome then .error "leanqbe_selfhost_cli: multiple input sources specified"
    else parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits (some (.lcnfFile path)) optCfg
      xs
  | flag :: xs =>
    if flag.startsWith "--opt-flags=" then do
      let spec := (flag.drop "--opt-flags=".length).toString
      let cfg' ← Driver.parseOptFlags optCfg spec
      parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits src? cfg' xs
    else if flag.startsWith "--sym-prefix=" then
      if pfx?.isSome then .error "leanqbe_selfhost_cli: duplicate --sym-prefix flag"
      else
        let pfx := (flag.drop "--sym-prefix=".length).toString
        parseSelfHostArgsGo mode align ilMode out? hdr? (some pfx) exits src? optCfg xs
    else if flag.startsWith "--header=" then
      if hdr?.isSome then .error "leanqbe_selfhost_cli: duplicate --header flag"
      else
        let hdr := (flag.drop "--header=".length).toString
        parseSelfHostArgsGo mode align ilMode out? (some hdr) pfx? exits src? optCfg xs
    else if flag.startsWith "-" then
      .error s!"leanqbe_selfhost_cli: unknown or incomplete option '{flag}'"
    else if src?.isSome then
      .error s!"leanqbe_selfhost_cli: unexpected extra argument '{flag}'"
    else
      parseSelfHostArgsGo mode align ilMode out? hdr? pfx? exits (some (.builtin flag)) optCfg xs

def parseSelfHostArgs : List String → Except String SelfHostAction
  | ["--list"] => .ok .list
  | ["--bench", rStr] =>
    match rStr.toNat? with
    | some r => if r > 0 then .ok (.bench r) else .error "leanqbe_selfhost_cli: rounds must be > 0"
    | none => .error s!"leanqbe_selfhost_cli: invalid --bench rounds '{rStr}'"
  | args => parseSelfHostArgsGo .asm true false none none none [] none {} args

/-- Load an `InputSource` into `LoadedInput` (`IO (Except String LoadedInput)`). -/
def loadInputSource : InputSource → IO (Except String LoadedInput)
  | .builtin name =>
    match selfHostFnPrograms.lookup name with
    | some _ => pure (.ok (.builtinProg name))
    | none => pure (.error s!"unknown program {name} (try --list)")
  | .c0File path exits => do
    try
      let src ← IO.FS.readFile path
      return (LoadedInput.tflats ·) <$> Frontend.C0.compileC0Source exits src
    catch e =>
      return .error s!"failed to read C0 file '{path}': {e}"
  | .lcnfFile path => do
    try
      let bs ← IO.FS.readBinFile path
      return do
        let m ← decodeLcModule bs
        let tfs ← lowerModuleHoFast m
        .ok (.tflats tfs)
    catch e =>
      return .error s!"failed to read LCNF binary '{path}': {e}"

/-- Compile `LoadedInput` to `(globalNames, x64Directives)` under `optCfg`. -/
def compileLoadedToX64 (optCfg : OptConfig) :
    LoadedInput → Except String (List String × List x64Isa.Directive)
  | .builtinProg name => do
    let some fs := selfHostFnPrograms.lookup name
      | .error s!"unknown program {name} (try --list)"
    let fs' := if optCfg.enableEarly then (Module.optInline { fns := fs }).fns else fs
    let dirs ← Driver.compileFnsWith optCfg x64Isa x64LegalTarget fs'
    .ok (fs'.map Fn.name, dirs)
  | .tflats tfs => do
    let coreFfs := tfs.map Frontend.C0.TFlatFn.toCoreFlat
    let dirs ← Driver.compileTFlatFnsWith optCfg x64Isa x64LegalTarget coreFfs false
    .ok (tfs.map (·.name), dirs)

def loadedToFns : LoadedInput → List Fn
  | .builtinProg name => (selfHostFnPrograms.lookup name).getD []
  | .tflats tfs => Frontend.C0.tflatFnsToFns tfs

def emitAsmText (align : Bool) (globals : List String) (dirs : List x64Isa.Directive) : String :=
  let printer := if align then toATTAligned else Kraken.X64.toATT
  ".text\n" ++ String.join (globals.map fun g => s!".globl {g}\n") ++ printer dirs ++ "\n"

def emitElf64Bytes (align : Bool) (globals : List String) (dirs : List x64Isa.Directive) :
    Except String ByteArray :=
  LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64 globals dirs align true

/-- Hash a `ByteArray` deterministically into a 64-bit accumulator (`ByteArray.hash` + `mixHash`).
-/
def foldBytesDigest (acc : UInt64) (bs : ByteArray) : UInt64 :=
  mixHash acc (mixHash bs.size.toUInt64 (ByteArray.hash bs))

/-- Run `rounds` in-process `-O3` ELF64 + AT&T compilation rounds across 5 real benchmarks
(`lrat_bytes`, `lrat_trim`, `kissat_heap_backtrack`, `bignum_mul4x4`, `uf`), returning
`(totalEmittedBytes, digest)`. -/
@[noinline] def runSelfHostBenchSuite (rounds : Nat) : Except String (Nat × UInt64) := do
  let benchProgs : List String :=
    ["lrat_bytes", "lrat_trim", "kissat_heap_backtrack", "bignum_mul4x4", "uf"]
  let mut totBytes : Nat := 0
  let mut digest : UInt64 := 0x517cc1b727220a95
  for r in [0:rounds] do
    let cfg := if r % 2 == 0 then OptConfig.o3 else OptConfig.o2
    for nm in benchProgs do
      let (globals, dirs) ← compileLoadedToX64 cfg (.builtinProg nm)
      let elf ← emitElf64Bytes true globals dirs
      let asmTxt := emitAsmText true globals dirs
      let asmUtf8 := asmTxt.toUTF8
      totBytes := totBytes + elf.size + asmUtf8.size
      digest := foldBytesDigest (foldBytesDigest digest elf) asmUtf8
  return (totBytes, digest)

/-- Standalone `leanqbe_selfhost_cli` entrypoint (`List String → IO UInt32`). -/
@[noinline] def leanqbeSelfHostCliMain (args : List String) : IO UInt32 := do
  match parseSelfHostArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok .list =>
    for nm in allSelfHostTargetNames do
      IO.println nm
    return 0
  | .ok (.bench rounds) =>
    match runSelfHostBenchSuite rounds with
    | .ok (totBytes, digest) =>
      IO.println s!"BENCH rounds={rounds} totalBytes={totBytes} digest={digest}"
      return 0
    | .error e =>
      IO.eprintln s!"leanqbe_selfhost_cli: {e}"
      return 1
  | .ok (.il src) =>
    match ← loadInputSource src with
    | .error e =>
      IO.eprintln s!"leanqbe_selfhost_cli: {e}"
      return 2
    | .ok inp =>
      match PrintQbe.fns (loadedToFns inp) with
      | .ok txt =>
        IO.print (txt ++ "\n")
        return 0
      | .error e =>
        IO.eprintln s!"leanqbe_selfhost_cli: {e}"
        return 1
  | .ok (.compile mode align out? hdr? pfx? src optCfg) =>
    match ← loadInputSource src with
    | .error e =>
      IO.eprintln s!"leanqbe_selfhost_cli: {e}"
      return 2
    | .ok inp =>
      match mode with
      | .asm =>
        match compileLoadedToX64 optCfg inp with
        | .ok (globals, dirs) =>
          Driver.writeTextOut out? (emitAsmText align globals dirs)
          return 0
        | .error e =>
          IO.eprintln s!"leanqbe_selfhost_cli: {e}"
          return 1
      | .obj =>
        let some path := out? | do
          IO.eprintln "leanqbe_selfhost_cli: --emit=obj requires -o <out.o>"
          return 2
        let res := do
          let (globals, dirs) ← compileLoadedToX64 optCfg inp
          emitElf64Bytes align globals dirs
        match res with
        | .ok bytes =>
          IO.FS.writeBinFile path bytes
          return 0
        | .error e =>
          IO.eprintln s!"leanqbe_selfhost_cli: {e}"
          return 1
      | .c99 =>
        let fs := loadedToFns inp
        let pfx := pfx?.getD ""
        let res := do
          let csrc ← PrintC.ppModulePrefixed pfx fs
          let hsrc? ← hdr?.mapM fun _ => PrintC.ppHeaderPrefixed pfx fs
          pure (csrc, hsrc?)
        match res with
        | .ok (csrc, hsrc?) =>
          if let (some hpath, some hsrc) := (hdr?, hsrc?) then
            IO.FS.writeFile hpath hsrc
          Driver.writeTextOut out? csrc
          return 0
        | .error e =>
          IO.eprintln s!"leanqbe_selfhost_cli: {e}"
          return 1
      | .header =>
        let fs := loadedToFns inp
        let pfx := pfx?.getD ""
        match PrintC.ppHeaderPrefixed pfx fs with
        | .ok hsrc =>
          Driver.writeTextOut (out?.orElse fun _ => hdr?) hsrc
          return 0
        | .error e =>
          IO.eprintln s!"leanqbe_selfhost_cli: {e}"
          return 1

/-! ## 3. External C0 Translation-Unit Fixture (`sh4ExternalC0KernelSrc`) -/

/-- Self-contained multi-function C0 translation unit exercising structs, pointers, multi-return
`C0_RET2`/`C0_TIE2`, 64-bit mixing loops, sorted-array binary search, and IEEE-754 binary64 float
scientific literals (`Frontend.C0.Lexer` + `SoftFloat` + x86-64 XMM scalar float ISel). -/
def sh4ExternalC0KernelSrc : String :=
  "typedef struct {\n" ++
  "  u64 lo;\n" ++
  "  u64 hi;\n" ++
  "  u32 count;\n" ++
  "  u32 flags;\n" ++
  "} Sh4StatBox;\n\n" ++
  "typedef C0_RET2(u64, u64) sh4_pair_t;\n\n" ++
  "sh4_pair_t sh4_splitmix_pair(u64 seed, u64 rounds) {\n" ++
  "  u64 z = seed;\n" ++
  "  u64 acc = 0x9e3779b97f4a7c15ULL;\n" ++
  "  u64 i = 0ULL;\n" ++
  "  while (i < rounds) {\n" ++
  "    z = z + 0x9e3779b97f4a7c15ULL;\n" ++
  "    u64 t = (z ^ (z >> 30ULL)) * 0xbf58476d1ce4e5b9ULL;\n" ++
  "    t = (t ^ (t >> 27ULL)) * 0x94d049bb133111ebULL;\n" ++
  "    t = t ^ (t >> 31ULL);\n" ++
  "    acc = (acc ^ t) * 0xc6a4a7935bd1e995ULL;\n" ++
  "    i = i + 1ULL;\n" ++
  "  }\n" ++
  "  return C0_TUP2(sh4_pair_t, z, acc);\n" ++
  "}\n\n" ++
  "u64 sh4_bsearch_u64(u64 arr_ptr, u64 n, u64 needle) {\n" ++
  "  u64 *arr = (u64 *)arr_ptr;\n" ++
  "  u64 lo = 0ULL;\n" ++
  "  u64 hi = n;\n" ++
  "  while (lo < hi) {\n" ++
  "    u64 mid = lo + ((hi - lo) >> 1ULL);\n" ++
  "    u64 v = arr[mid];\n" ++
  "    if (v == needle) { return mid; }\n" ++
  "    if (v < needle) { lo = mid + 1ULL; } else { hi = mid; }\n" ++
  "  }\n" ++
  "  return 0xffffffffffffffffULL;\n" ++
  "}\n\n" ++
  "u64 sh4_mul128_mix(u64 a, u64 b) {\n" ++
  "  u64 lo = 0ULL;\n" ++
  "  u64 hi = 0ULL;\n" ++
  "  C0_TIE2(lo, hi, c0_umul128(a, b));\n" ++
  "  return (lo ^ hi) + c0_clz64(lo | 1ULL);\n" ++
  "}\n\n" ++
  "u64 sh4_eval_box(u64 box_ptr, u64 arr_ptr, u64 n, u64 target) {\n" ++
  "  Sh4StatBox *b = (Sh4StatBox *)box_ptr;\n" ++
  "  u64 z = 0ULL;\n" ++
  "  u64 acc = 0ULL;\n" ++
  "  C0_TIE2(z, acc, sh4_splitmix_pair(b->lo ^ b->hi, (u64)b->count));\n" ++
  "  u64 idx = sh4_bsearch_u64(arr_ptr, n, target);\n" ++
  "  b->lo = z;\n" ++
  "  b->hi = acc ^ idx;\n" ++
  "  b->flags = (idx < n) ? 1u : 0u;\n" ++
  "  return b->hi;\n" ++
  "}\n"

/-- C0 snippet with decimal scientific floating-point literals exercising `Frontend.C0.Lexer` →
`Float.ofScientific` → pure-C0 `SoftFloat` (`lcnf_float_bin`, `lcnf_float_un`) → `PrintC`. -/
def sh4FloatC0Src : String :=
  "u64 sh4_float_const_bits(void) {\n" ++
  "  f64 x = 7.5e-1;\n" ++
  "  f64 y = 1.25e2;\n" ++
  "  return c0_f64_to_bits(x + y);\n" ++
  "}\n"

end

end LeanQbeTest.T.SelfHostWaveB1CompilerKernels
