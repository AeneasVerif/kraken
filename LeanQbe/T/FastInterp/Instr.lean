module

public import LeanQbe.T.FastInterp.Core.Slot

/-!
# FastInterp Bytecode Instructions and Program Representation

Flat register-bytecode instruction set (`Instr`) with strictly scalar fields (`Slot`, `UInt64`,
`UInt32`, `UInt8` — zero `Nat`, zero `String`, zero `Ty` at run time) and compiled module container
(`FnInfo`, `Prog`, `Prog.wf`).

Values are stored zero-extended in 64-bit frame slots (`Slot := UInt16`), with `.bool` encoded as
`0` (`false`) or `1` (`true`) and `.bits n` (`n ≤ 64`) encoded as `UInt64.ofNat v.toNat`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-- Flat register-bytecode instruction set with strictly scalar operands. -/
inductive Instr where
  /-- Masked addition `(a + b) &&& m`. -/
  | addM (d a b : Slot) (m : UInt64)
  /-- Masked subtraction `(a - b) &&& m`. -/
  | subM (d a b : Slot) (m : UInt64)
  /-- Masked multiplication `(a * b) &&& m`. -/
  | mulM (d a b : Slot) (m : UInt64)
  /-- Masked negation `(0 - a) &&& m`. -/
  | negM (d a : Slot) (m : UInt64)
  /-- Bitwise AND `a &&& b`. -/
  | and (d a b : Slot)
  /-- Bitwise OR `a ||| b`. -/
  | or (d a b : Slot)
  /-- Bitwise XOR `a ^^^ b`. -/
  | xor (d a b : Slot)
  /-- Masked bitwise NOT `(~~~a) &&& m`. -/
  | notM (d a : Slot) (m : UInt64)
  /-- Masked logical left shift `(a <<< (b % n)) &&& m`. -/
  | shlM (d a b : Slot) (n : UInt8) (m : UInt64)
  /-- Logical right shift `a >>> (b % n)` (assumes `a < 2^n`). -/
  | lshr (d a b : Slot) (n : UInt8)
  /-- Masked arithmetic right shift of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
  | ashr (d a b : Slot) (n : UInt8) (m : UInt64)
  /-- Masked rotate left of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
  | rotl (d a b : Slot) (n : UInt8) (m : UInt64)
  /-- Masked rotate right of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
  | rotr (d a b : Slot) (n : UInt8) (m : UInt64)
  /-- Immediate masked addition `(a + imm) &&& m`. -/
  | addI (d a : Slot) (imm m : UInt64)
  /-- Immediate masked subtraction `(a - imm) &&& m`. -/
  | subI (d a : Slot) (imm m : UInt64)
  /-- Immediate masked multiplication `(a * imm) &&& m`. -/
  | mulI (d a : Slot) (imm m : UInt64)
  /-- Immediate bitwise AND `a &&& imm`. -/
  | andI (d a : Slot) (imm : UInt64)
  /-- Immediate bitwise OR `a ||| imm`. -/
  | orI (d a : Slot) (imm : UInt64)
  /-- Immediate bitwise XOR `a ^^^ imm`. -/
  | xorI (d a : Slot) (imm : UInt64)
  /-- Immediate masked logical left shift `(a <<< amt) &&& m`. -/
  | shlI (d a : Slot) (amt : UInt8) (m : UInt64)
  /-- Immediate logical right shift `a >>> amt`. -/
  | lshrI (d a : Slot) (amt : UInt8)
  /-- Immediate masked arithmetic right shift (`sh = 64 - n`, `amt + sh < 64`). -/
  | ashrI (d a : Slot) (amt sh : UInt8) (m : UInt64)
  /-- Immediate masked rotate left (`amt < n`, `1 ≤ n ≤ 64`). -/
  | rotlI (d a : Slot) (amt n : UInt8) (m : UInt64)
  /-- Immediate masked rotate right (`amt < n`, `1 ≤ n ≤ 64`). -/
  | rotrI (d a : Slot) (amt n : UInt8) (m : UInt64)
  /-- Slot-to-slot move `d := a`. -/
  | mov (d a : Slot)
  /-- Load 64-bit constant `d := imm`. -/
  | movI (d : Slot) (imm : UInt64)
  /-- Integer comparison (`o < 10`, `sh = 64 - n` for sign extension). -/
  | cmp (o : CmpCode) (d a b : Slot) (sh : UInt8)
  /-- Immediate integer comparison (`o < 10`, `sh = 64 - n`). -/
  | cmpI (o : CmpCode) (d a : Slot) (imm : UInt64) (sh : UInt8)
  /-- Conditional select `d := if c != 0 then a else b`. -/
  | select (d c a b : Slot)
  /-- Zero extension `d := a` (slot values are already zero-extended). -/
  | zext (d a : Slot)
  /-- Sign extension from `64 - sh` bits masked to `m`. -/
  | sext (d a : Slot) (sh : UInt8) (m : UInt64)
  /-- Truncation `d := a &&& m`. -/
  | trunc (d a : Slot) (m : UInt64)
  /-- Multi-result add with carry `(sum, cout) := a + b + cin` at width `n`. -/
  | addc (dsum dcout a b c : Slot) (n : UInt8) (m : UInt64)
  /-- Multi-result subtract with borrow `(diff, bout) := a - b - bin` masked by `m`. -/
  | subb (ddiff dbout a b c : Slot) (m : UInt64)
  /-- Unsigned widening multiply `(lo, hi) := a * b` at width `n`. -/
  | umulw (dlo dhi a b : Slot) (n : UInt8) (m : UInt64)
  /-- Signed widening multiply `(lo, hi) := a * b` at width `n` (`sh = 64 - n`). -/
  | smulw (dlo dhi a b : Slot) (n sh : UInt8) (m : UInt64)
  /-- Unsigned division trapping on `b == 0`. -/
  | udiv (d a b : Slot)
  /-- Signed division trapping on `b == 0` or `intMin / -1` (`sh = 64 - n`, `m = 2^n - 1`). -/
  | sdiv (d a b : Slot) (sh : UInt8) (m : UInt64)
  /-- Unsigned remainder trapping on `b == 0`. -/
  | urem (d a b : Slot)
  /-- Signed remainder trapping on `b == 0` or `intMin % -1`. -/
  | srem (d a b : Slot) (sh : UInt8) (m : UInt64)
  /-- Total unsigned division (`a / 0 = 0`). -/
  | udiv0 (d a b : Slot)
  /-- Total signed division (`a / 0 = 0`, `intMin / -1 = intMin`). -/
  | sdiv0 (d a b : Slot) (sh : UInt8) (m : UInt64)
  /-- Count leading zeros at width `64 - sh`. -/
  | clz (d a : Slot) (sh : UInt8)
  /-- Count trailing zeros at width `n`. -/
  | ctz (d a : Slot) (n : UInt8)
  /-- Population count. -/
  | popcnt (d a : Slot)
  /-- Byte swap at byte-multiple width `64 - sh`. -/
  | bswap (d a : Slot) (sh : UInt8)
  /-- 1-byte little-endian load masked with `m`. -/
  | ld1 (d a : Slot) (m : UInt64)
  /-- 2-byte little-endian load masked with `m`. -/
  | ld2 (d a : Slot) (m : UInt64)
  /-- 4-byte little-endian load masked with `m`. -/
  | ld4 (d a : Slot) (m : UInt64)
  /-- 8-byte little-endian load masked with `m`. -/
  | ld8 (d a : Slot) (m : UInt64)
  /-- 1-byte boolean load (traps if byte > 1). -/
  | ldBool (d a : Slot)
  /-- 1-byte store. -/
  | st1 (v a : Slot)
  /-- 2-byte store. -/
  | st2 (v a : Slot)
  /-- 4-byte store. -/
  | st4 (v a : Slot)
  /-- 8-byte store. -/
  | st8 (v a : Slot)
  /-- Unconditional jump to PC `tgt`. -/
  | jmp (tgt : UInt32)
  /-- Conditional branch to `tgt` when slot `c != 0`. -/
  | jnz (c : Slot) (tgt : UInt32)
  /-- Call `fn`, reading `arity` args at `argBase` and writing results at `retBase`. -/
  | call (fn : UInt32) (argBase retBase : Slot)
  /-- Indirect call via `callTables[tblIdx]`, reading 32-bit index from `idxSlot`, passing
  `arity` args at `argBase` and writing `retCount` results at `retBase`. -/
  | callTable (tblIdx : UInt32) (idxSlot argBase retBase : Slot) (arity retCount : UInt16)
  /-- Return `retCount` values starting at `resBase`. -/
  | ret (resBase : Slot)
  /-- Trap (undefined behavior). -/
  | trap
  /-- Scaled 4-byte little-endian load `[b + (i <<< 2) + disp] &&& m`. -/
  | ld4x (d b i : Slot) (disp m : UInt64)
  /-- Scaled 4-byte store `[b + (i <<< 2) + disp] := v`. -/
  | st4x (v b i : Slot) (disp : UInt64)
  /-- Indexed 1-byte little-endian load `[b + i + disp] &&& m`. -/
  | ld1x (d b i : Slot) (disp m : UInt64)
  /-- Indexed 1-byte store `[b + i + disp] := v`. -/
  | st1x (v b i : Slot) (disp : UInt64)
  /-- Displaced 8-byte little-endian load `[b + disp] &&& m`. -/
  | ld8d (d b : Slot) (disp m : UInt64)
  /-- Displaced 8-byte store `[b + disp] := v`. -/
  | st8d (v b : Slot) (disp : UInt64)
  /-- Scaled 8-byte little-endian load `[b + (i <<< 3) + disp] &&& m`. -/
  | ld8x (d b i : Slot) (disp m : UInt64)
  /-- Scaled 8-byte store `[b + (i <<< 3) + disp] := v`. -/
  | st8x (v b i : Slot) (disp : UInt64)
  /-- Displaced 4-byte little-endian load `[b + disp] &&& m`. -/
  | ld4d (d b : Slot) (disp m : UInt64)
  /-- Displaced 4-byte store `[b + disp] := v`. -/
  | st4d (v b : Slot) (disp : UInt64)
  /-- Displaced 1-byte little-endian load `[b + disp] &&& m`. -/
  | ld1d (d b : Slot) (disp m : UInt64)
  /-- Displaced 1-byte store `[b + disp] := v`. -/
  | st1d (v b : Slot) (disp : UInt64)
  /-- Conditional branch if `a == b`. -/
  | jeq (a b : Slot) (tgt : UInt32)
  /-- Conditional branch if `a != b`. -/
  | jne (a b : Slot) (tgt : UInt32)
  /-- Conditional branch if `a < b` (unsigned). -/
  | jult (a b : Slot) (tgt : UInt32)
  /-- Conditional branch if `a ≥ b` (unsigned). -/
  | juge (a b : Slot) (tgt : UInt32)
  /-- Conditional branch if `a == imm`. -/
  | jeqI (a : Slot) (imm : UInt64) (tgt : UInt32)
  /-- Conditional branch if `a != imm`. -/
  | jneI (a : Slot) (imm : UInt64) (tgt : UInt32)
  /-- Bit-test branch if `(a &&& imm) != 0`. -/
  | jtst (a : Slot) (imm : UInt64) (tgt : UInt32)
  /-- Bit-test branch if `(a &&& imm) == 0`. -/
  | jntst (a : Slot) (imm : UInt64) (tgt : UInt32)
  /-- Kissat `i8` values-array branch: `sext8(ld1[b + i]) > 0`. -/
  | jvgt (b i : Slot) (tgt : UInt32)
  /-- Kissat `i8` values-array branch: `sext8(ld1[b + i]) ≥ 0`. -/
  | jvge (b i : Slot) (tgt : UInt32)
  /-- Signed 8-bit positive branch: `sext8(a) > 0`. -/
  | jsgt8 (a : Slot) (tgt : UInt32)
  /-- Signed 8-bit negative branch: `sext8(a) < 0`. -/
  | jslt8 (a : Slot) (tgt : UInt32)
  /-- Loop increment-and-branch: `i := i + 1; if i < lim then goto tgt`. -/
  | incjlt (i lim : Slot) (tgt : UInt32)
  /-- Compute 64-bit stack slab address `d := sp + off.toUInt64` from active `sp`. -/
  | stackAddr (d : Slot) (off : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Compiled bytecode program. `fnNames[i]` holds the symbol name of `fns[i]`.
`callTables[t]` holds the resolved callee function indices for indirect-call table `t`.
`fnStackBytes[i]` holds the 16-byte-aligned stack slab size of `fns[i]` (`#[]` when unused),
and `spInit` holds the initial guest stack top in linear memory (`0` when unused). -/
structure Prog where
  code : Array Instr
  fns : Array FnInfo
  fnNames : Array String
  callTables : Array (Array UInt32) := #[]
  fnStackBytes : Array UInt32 := #[]
  spInit : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Return `P` with an updated initial guest stack top `spInit` (preserving bytecode verbatim). -/
@[inline] def Prog.withSp (P : Prog) (spInit : UInt64) : Prog :=
  { P with spInit := spInit }

/-- Check that `fns` has contiguous non-empty code ranges starting at `0`. -/
def checkFnContigLoop (fns : Array FnInfo) (idx curEntry : Nat) : Bool :=
  if h : idx < fns.size then
    let fn := fns[idx]
    0 < fn.codeLen.toNat &&
    fn.entry.toNat == curEntry &&
    checkFnContigLoop fns (idx + 1) (curEntry + fn.codeLen.toNat)
  else
    true
termination_by fns.size - idx

/-- Check that `fns` has contiguous non-empty code ranges starting at `0`. -/
def checkFnContig (fns : Array FnInfo) : Bool :=
  checkFnContigLoop fns 0 0

/-- Sum of `codeLen` across `fns`, used to verify full `[0, codeSize)` coverage. -/
def totalFnCodeLen (fns : Array FnInfo) : Nat :=
  fns.foldl (fun acc fn => acc + fn.codeLen.toNat) 0

/-- Check that `fns` partitions `[0, codeSize)` completely into contiguous non-empty ranges. -/
def checkFnCover (fns : Array FnInfo) (codeSize : Nat) : Bool :=
  checkFnContig fns && totalFnCodeLen fns == codeSize

/-- Check that `(fns, fnStackBytes)` activates per-function stack-slab tracking. -/
def stackLayoutOk (fns : Array FnInfo) (fnStackBytes : Array UInt32) : Bool :=
  !fnStackBytes.isEmpty &&
  fnStackBytes.size == fns.size &&
  checkFnContig fns

/-- Per-function stack slab byte size (`0` when `fnStackBytes` is empty or out of range). -/
@[inline] def fnStackBytesAt (fnStackBytes : Array UInt32) (fnIdx : Nat) : UInt32 :=
  fnStackBytes.getD fnIdx 0

/-- Find the stack slab byte size of the first function in `fns` containing `pc` (`0` if none). -/
def pcStackBytesLoop (fns : Array FnInfo) (fnStackBytes : Array UInt32) (pc idx : Nat) : UInt32 :=
  if h : idx < fns.size then
    let fn := fns[idx]
    if fn.entry.toNat ≤ pc && pc < fn.entry.toNat + fn.codeLen.toNat then
      fnStackBytes.getD idx 0
    else
      pcStackBytesLoop fns fnStackBytes pc (idx + 1)
  else 0
termination_by fns.size - idx

/-- Per-PC active function stack slab size (`0` when `fnStackBytes` is empty). -/
@[inline] def pcStackBytes (fns : Array FnInfo) (fnStackBytes : Array UInt32) (pc : Nat) : UInt32 :=
  if fnStackBytes.isEmpty then 0
  else pcStackBytesLoop fns fnStackBytes pc 0

/-- Sum of caller stack slab sizes across saved return PCs. -/
def sumStackBytes (fns : Array FnInfo) (fnStackBytes : Array UInt32) : List Nat → UInt64
  | [] => 0
  | retPc :: rest =>
    (pcStackBytes fns fnStackBytes retPc).toUInt64 + sumStackBytes fns fnStackBytes rest

/-- Canonical guest stack pointer `sp` at `(pc, stkPcs)` from `spInit` (`0` when inactive). -/
@[inline] def evalSpAt (fns : Array FnInfo) (fnStackBytes : Array UInt32) (spInit : UInt64)
    (pc : Nat) (stkPcs : List Nat) : UInt64 :=
  if stackLayoutOk fns fnStackBytes then
    spInit - (pcStackBytes fns fnStackBytes pc).toUInt64 -
      sumStackBytes fns fnStackBytes stkPcs
  else 0

/-- Whether `P` has active per-function stack-slab metadata. -/
@[inline] def Prog.stackActive (P : Prog) : Bool :=
  stackLayoutOk P.fns P.fnStackBytes

/-- Canonical guest stack pointer `sp` in `P` at `(pc, stkPcs)`. -/
@[inline] def Prog.evalSp (P : Prog) (pc : Nat) (stkPcs : List Nat) : UInt64 :=
  evalSpAt P.fns P.fnStackBytes P.spInit pc stkPcs

/-- Copy active stack-slab metadata `(fnStackBytes, spInit)` from `src` onto `dst` when
`src.stackActive` holds (leaving `dst` with `#[]` / `0` otherwise). -/
@[inline] def Prog.copyStackMeta (src dst : Prog) : Prog :=
  { dst with
    fnStackBytes := if src.stackActive then src.fnStackBytes else #[]
    spInit := if src.stackActive then src.spInit else 0 }

/-- Find function index by symbol name (used once at initialization, not in the dispatch loop). -/
def Prog.findFn (P : Prog) (name : String) : Option Nat :=
  P.fnNames.findIdx? (· == name)

/-- Check slot and scalar-field invariants for a single instruction inside `caller`. -/
def Instr.wf (fns : Array FnInfo) (caller : FnInfo) (ins : Instr) : Bool :=
  let ns := caller.numSlots.toNat
  let ok1 (a : Slot) := a.toNat < ns
  let ok2 (a b : Slot) := a.toNat < ns && b.toNat < ns
  let ok3 (a b c : Slot) := a.toNat < ns && b.toNat < ns && c.toNat < ns
  let ok4 (a b c d : Slot) := a.toNat < ns && b.toNat < ns && c.toNat < ns && d.toNat < ns
  let ok5 (a b c d e : Slot) := ok4 a b c d && e.toNat < ns
  let okWidth (n : UInt8) := 1 ≤ n.toNat && n.toNat ≤ 64
  match ins with
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .udiv d a b | .urem d a b | .udiv0 d a b =>
    ok3 d a b
  | .shlM d a b n _ | .lshr d a b n | .ashr d a b n _
  | .rotl d a b n _ | .rotr d a b n _ =>
    ok3 d a b && okWidth n
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .mov d a | .zext d a | .trunc d a _ | .popcnt d a
  | .ld1 d a _ | .ld2 d a _ | .ld4 d a _ | .ld8 d a _ | .ldBool d a
  | .st1 d a | .st2 d a | .st4 d a | .st8 d a =>
    ok2 d a
  | .shlI d a amt _ | .lshrI d a amt =>
    ok2 d a && amt.toNat < 64
  | .ashrI d a amt sh _ =>
    ok2 d a && amt.toNat + sh.toNat < 64
  | .rotlI d a amt n _ | .rotrI d a amt n _ =>
    ok2 d a && okWidth n && amt.toNat < n.toNat
  | .movI d _ | .stackAddr d _ =>
    ok1 d
  | .cmp o d a b sh =>
    ok3 d a b && o.toNat < 10 && sh.toNat < 64
  | .cmpI o d a _ sh =>
    ok2 d a && o.toNat < 10 && sh.toNat < 64
  | .select d c a b =>
    ok4 d c a b
  | .sext d a sh _ | .clz d a sh | .bswap d a sh =>
    ok2 d a && sh.toNat < 64
  | .ctz d a n =>
    ok2 d a && okWidth n
  | .addc d0 d1 a b c n _ =>
    ok5 d0 d1 a b c && n.toNat ≤ 64
  | .subb d0 d1 a b c _ =>
    ok5 d0 d1 a b c
  | .umulw d0 d1 a b n _ =>
    ok4 d0 d1 a b && okWidth n
  | .smulw d0 d1 a b n sh _ =>
    ok4 d0 d1 a b && okWidth n && sh.toNat == 64 - n.toNat
  | .sdiv d a b sh _ | .srem d a b sh _ | .sdiv0 d a b sh _ =>
    ok3 d a b && sh.toNat < 64
  | .jmp tgt =>
    tgtInRange caller tgt
  | .jnz c tgt =>
    ok1 c && tgtInRange caller tgt
  | .call fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee =>
      argBase.toNat + callee.arity.toNat ≤ ns &&
        retBase.toNat + callee.retCount.toNat ≤ ns
  | .callTable _ idxSlot argBase retBase arity retCount =>
    ok1 idxSlot &&
      argBase.toNat + arity.toNat ≤ ns &&
      retBase.toNat + retCount.toNat ≤ ns
  | .ret resBase =>
    resBase.toNat + caller.retCount.toNat ≤ ns
  | .trap => true
  | .ld4x d b i _ _ | .st4x d b i _ | .ld1x d b i _ _ | .st1x d b i _
  | .ld8x d b i _ _ | .st8x d b i _ =>
    ok3 d b i
  | .ld8d d b _ _ | .st8d d b _ | .ld4d d b _ _ | .st4d d b _
  | .ld1d d b _ _ | .st1d d b _ =>
    ok2 d b
  | .jeq a b tgt | .jne a b tgt | .jult a b tgt | .juge a b tgt
  | .jvgt a b tgt | .jvge a b tgt | .incjlt a b tgt =>
    ok2 a b && tgtInRange caller tgt
  | .jeqI a _ tgt | .jneI a _ tgt | .jtst a _ tgt | .jntst a _ tgt
  | .jsgt8 a tgt | .jslt8 a tgt =>
    ok1 a && tgtInRange caller tgt

/-- Check that every instruction in `[start, start + count)` is well-formed for `caller`. -/
def wfRange (code : Array Instr) (fns : Array FnInfo) (caller : FnInfo)
    (start count : Nat) : Bool :=
  match count with
  | 0 => true
  | k + 1 =>
    match code[start]? with
    | none => false
    | some ins => ins.wf fns caller && wfRange code fns caller (start + 1) k

/-- Well-formedness of a compiled `Prog`: valid tables, function ranges, jump targets, and slots. -/
def Prog.wf (P : Prog) : Bool :=
  P.fns.size == P.fnNames.size &&
  P.code.size < 2 ^ 32 &&
  P.fns.size < 2 ^ 32 &&
  namesNodup P.fnNames.toList &&
  P.fns.all fun fn =>
    0 < fn.codeLen.toNat &&
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size &&
    fn.arity.toNat ≤ fn.numSlots.toNat &&
    wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat

end LeanQbe.T.FastInterp
