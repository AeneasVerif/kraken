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
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace LeanQbe.T.FastInterp

@[expose] public section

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
  /-- Indirect call via 64-bit sentinel code handle in `ptrSlot`, passing `arity` args at
  `argBase` and writing `retCount` results at `retBase`. -/
  | callInd (ptrSlot argBase retBase : Slot) (arity retCount : UInt16)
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
  /-- Compute 64-bit `.rodata`/`.data.rel.ro` address `d := P.roBase + off.toUInt64`. -/
  | roAddr (d : Slot) (off : UInt32)
  deriving Inhabited

/-- Compiled bytecode program. `fnNames[i]` holds the symbol name of `fns[i]`.
`callTables[t]` holds the resolved callee function indices for indirect-call table `t`.
`fnStackBytes[i]` holds the 16-byte-aligned stack slab size of `fns[i]` (`#[]` when unused),
`spInit` holds the initial guest stack top in linear memory (`0` when unused), and `roBase` holds
the linear-memory base address of packed `.rodata`/`.data.rel.ro` (`0` when unused). -/
structure Prog where
  code : Array Instr
  fns : Array FnInfo
  fnNames : Array String
  callTables : Array (Array UInt32) := #[]
  fnStackBytes : Array UInt32 := #[]
  spInit : UInt64 := 0
  roBase : UInt64 := 0
  deriving Inhabited

/-- Return `P` with an updated initial guest stack top `spInit` (preserving bytecode verbatim). -/
@[inline] def Prog.withSp (P : Prog) (spInit : UInt64) : Prog :=
  { P with spInit := spInit }

/-- Return `P` with updated `.rodata` base `roBase` and initial guest stack top `spInit`. -/
@[inline] def Prog.withLayout (P : Prog) (roBase spInit : UInt64) : Prog :=
  { P with roBase := roBase, spInit := spInit }

/-- Whether `P` has active per-function stack-slab metadata. -/
@[inline] def Prog.stackActive (P : Prog) : Bool :=
  stackLayoutOk P.fns P.fnStackBytes

/-- Canonical guest stack pointer `sp` in `P` at `(pc, stkPcs)`. -/
@[inline] def Prog.evalSp (P : Prog) (pc : Nat) (stkPcs : List Nat) : UInt64 :=
  evalSpAt P.fns P.fnStackBytes P.spInit pc stkPcs

/-- Copy active stack-slab metadata `(fnStackBytes, spInit)` and `roBase` from `src` onto `dst`
(leaving stack metadata `#[]` / `0` when inactive). -/
@[inline] def Prog.copyStackMeta (src dst : Prog) : Prog :=
  { dst with
    fnStackBytes := if src.stackActive then src.fnStackBytes else #[]
    spInit := if src.stackActive then src.spInit else 0
    roBase := src.roBase }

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
  | .movI d _ | .stackAddr d _ | .roAddr d _ =>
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
  | .callInd ptrSlot argBase retBase arity retCount =>
    ok1 ptrSlot &&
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

end

/-! ## Non-exposed `O(N)` `DecidableEq` and `Repr` instances -/

public section

private abbrev InstrKey :=
  ((Nat × UInt16 × UInt16) × (UInt16 × UInt16 × UInt16)) ×
  ((UInt8 × UInt8 × UInt32) × (UInt64 × UInt64))

@[noinline] private def mkK (tag : Nat) (s0 s1 s2 s3 s4 : UInt16 := 0)
    (u0 u1 : UInt8 := 0) (w0 : UInt32 := 0) (q0 q1 : UInt64 := 0) : InstrKey :=
  (((tag, s0, s1), (s2, s3, s4)), ((u0, u1, w0), (q0, q1)))

@[noinline] private def k2 (tag : Nat) (s0 s1 : UInt16) : InstrKey :=
  (((tag, s0, s1), (0, 0, 0)), ((0, 0, 0), (0, 0)))
@[noinline] private def k3 (tag : Nat) (s0 s1 s2 : UInt16) : InstrKey :=
  (((tag, s0, s1), (s2, 0, 0)), ((0, 0, 0), (0, 0)))
@[noinline] private def k2q (tag : Nat) (s0 s1 : UInt16) (q0 : UInt64) : InstrKey :=
  (((tag, s0, s1), (0, 0, 0)), ((0, 0, 0), (q0, 0)))
@[noinline] private def k3q (tag : Nat) (s0 s1 s2 : UInt16) (q0 : UInt64) : InstrKey :=
  (((tag, s0, s1), (s2, 0, 0)), ((0, 0, 0), (q0, 0)))
@[noinline] private def k2qq (tag : Nat) (s0 s1 : UInt16) (q0 q1 : UInt64) : InstrKey :=
  (((tag, s0, s1), (0, 0, 0)), ((0, 0, 0), (q0, q1)))
@[noinline] private def k3qq (tag : Nat) (s0 s1 s2 : UInt16) (q0 q1 : UInt64) : InstrKey :=
  (((tag, s0, s1), (s2, 0, 0)), ((0, 0, 0), (q0, q1)))
@[noinline] private def k3uq (tag : Nat) (s0 s1 s2 : UInt16) (u0 : UInt8) (q0 : UInt64) :
    InstrKey :=
  (((tag, s0, s1), (s2, 0, 0)), ((u0, 0, 0), (q0, 0)))
@[noinline] private def k2uq (tag : Nat) (s0 s1 : UInt16) (u0 : UInt8) (q0 : UInt64) : InstrKey :=
  (((tag, s0, s1), (0, 0, 0)), ((u0, 0, 0), (q0, 0)))
@[noinline] private def k2uuq (tag : Nat) (s0 s1 : UInt16) (u0 u1 : UInt8) (q0 : UInt64) :
    InstrKey :=
  (((tag, s0, s1), (0, 0, 0)), ((u0, u1, 0), (q0, 0)))
@[noinline] private def k2u (tag : Nat) (s0 s1 : UInt16) (u0 : UInt8) : InstrKey :=
  (((tag, s0, s1), (0, 0, 0)), ((u0, 0, 0), (0, 0)))
@[noinline] private def k1w (tag : Nat) (s0 : UInt16) (w0 : UInt32) : InstrKey :=
  (((tag, s0, 0), (0, 0, 0)), ((0, 0, w0), (0, 0)))
@[noinline] private def k2w (tag : Nat) (s0 s1 : UInt16) (w0 : UInt32) : InstrKey :=
  (((tag, s0, s1), (0, 0, 0)), ((0, 0, w0), (0, 0)))
@[noinline] private def k1qw (tag : Nat) (s0 : UInt16) (q0 : UInt64) (w0 : UInt32) : InstrKey :=
  (((tag, s0, 0), (0, 0, 0)), ((0, 0, w0), (q0, 0)))

private def Instr.toKey (ins : Instr) : InstrKey :=
  Instr.casesOn (motive := fun _ => InstrKey) ins
    (k3q 0) (k3q 1) (k3q 2) (k2q 3) (k3 4) (k3 5) (k3 6) (k2q 7) (k3uq 8)
    (fun s0 s1 s2 u0 => mkK 9 (s0 := s0) (s1 := s1) (s2 := s2) (u0 := u0))
    (k3uq 10) (k3uq 11) (k3uq 12) (k2qq 13) (k2qq 14) (k2qq 15) (k2q 16) (k2q 17) (k2q 18)
    (k2uq 19) (k2u 20) (k2uuq 21) (k2uuq 22) (k2uuq 23) (k2 24)
    (fun s0 q0 => mkK 25 (s0 := s0) (q0 := q0))
    (fun u0 s0 s1 s2 u1 => mkK 26 (s0 := s0) (s1 := s1) (s2 := s2) (u0 := u0) (u1 := u1))
    (fun u0 s0 s1 q0 u1 => mkK 27 (s0 := s0) (s1 := s1) (u0 := u0) (u1 := u1) (q0 := q0))
    (fun s0 s1 s2 s3 => mkK 28 (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3))
    (k2 29) (k2uq 30) (k2q 31)
    (fun s0 s1 s2 s3 s4 u0 q0 => mkK 32 s0 s1 s2 s3 s4 u0 0 0 q0 0)
    (fun s0 s1 s2 s3 s4 q0 => mkK 33 s0 s1 s2 s3 s4 0 0 0 q0 0)
    (fun s0 s1 s2 s3 u0 q0 => mkK 34 s0 s1 s2 s3 0 u0 0 0 q0 0)
    (fun s0 s1 s2 s3 u0 u1 q0 => mkK 35 s0 s1 s2 s3 0 u0 u1 0 q0 0)
    (k3 36) (k3uq 37) (k3 38) (k3uq 39) (k3 40) (k3uq 41) (k2u 42) (k2u 43) (k2 44) (k2u 45)
    (k2q 46) (k2q 47) (k2q 48) (k2q 49) (k2 50) (k2 51) (k2 52) (k2 53) (k2 54)
    (fun w0 => mkK 55 (w0 := w0))
    (k1w 56)
    (fun w0 s0 s1 => mkK 57 (s0 := s0) (s1 := s1) (w0 := w0))
    (fun w0 s0 s1 s2 s3 s4 => mkK 58 s0 s1 s2 s3 s4 0 0 w0 0 0)
    (fun s0 s1 s2 s3 s4 => mkK 59 s0 s1 s2 s3 s4 0 0 0 0 0)
    (fun s0 => mkK 60 (s0 := s0))
    (mkK 61)
    (k3qq 62) (k3q 63) (k3qq 64) (k3q 65) (k2qq 66) (k2q 67) (k3qq 68) (k3q 69)
    (k2qq 70) (k2q 71) (k2qq 72) (k2q 73) (k2w 74) (k2w 75) (k2w 76) (k2w 77)
    (k1qw 78) (k1qw 79) (k1qw 80) (k1qw 81) (k2w 82) (k2w 83) (k1w 84) (k1w 85)
    (k2w 86) (k1w 87) (k1w 88)

private noncomputable def Instr.ofKey (k : InstrKey) : Option Instr :=
  let (((tag, s0, s1), (s2, s3, s4)), ((u0, u1, w0), (q0, q1))) := k
  ([
    .addM s0 s1 s2 q0, .subM s0 s1 s2 q0, .mulM s0 s1 s2 q0,
    .negM s0 s1 q0, .and s0 s1 s2, .or s0 s1 s2, .xor s0 s1 s2,
    .notM s0 s1 q0, .shlM s0 s1 s2 u0 q0, .lshr s0 s1 s2 u0,
    .ashr s0 s1 s2 u0 q0, .rotl s0 s1 s2 u0 q0,
    .rotr s0 s1 s2 u0 q0, .addI s0 s1 q0 q1, .subI s0 s1 q0 q1,
    .mulI s0 s1 q0 q1, .andI s0 s1 q0, .orI s0 s1 q0,
    .xorI s0 s1 q0, .shlI s0 s1 u0 q0, .lshrI s0 s1 u0,
    .ashrI s0 s1 u0 u1 q0, .rotlI s0 s1 u0 u1 q0,
    .rotrI s0 s1 u0 u1 q0, .mov s0 s1, .movI s0 q0,
    .cmp u0 s0 s1 s2 u1, .cmpI u0 s0 s1 q0 u1,
    .select s0 s1 s2 s3, .zext s0 s1, .sext s0 s1 u0 q0,
    .trunc s0 s1 q0, .addc s0 s1 s2 s3 s4 u0 q0,
    .subb s0 s1 s2 s3 s4 q0, .umulw s0 s1 s2 s3 u0 q0,
    .smulw s0 s1 s2 s3 u0 u1 q0, .udiv s0 s1 s2,
    .sdiv s0 s1 s2 u0 q0, .urem s0 s1 s2, .srem s0 s1 s2 u0 q0,
    .udiv0 s0 s1 s2, .sdiv0 s0 s1 s2 u0 q0, .clz s0 s1 u0,
    .ctz s0 s1 u0, .popcnt s0 s1, .bswap s0 s1 u0,
    .ld1 s0 s1 q0, .ld2 s0 s1 q0, .ld4 s0 s1 q0, .ld8 s0 s1 q0,
    .ldBool s0 s1, .st1 s0 s1, .st2 s0 s1, .st4 s0 s1, .st8 s0 s1,
    .jmp w0, .jnz s0 w0, .call w0 s0 s1,
    .callTable w0 s0 s1 s2 s3 s4, .callInd s0 s1 s2 s3 s4,
    .ret s0, .trap, .ld4x s0 s1 s2 q0 q1, .st4x s0 s1 s2 q0,
    .ld1x s0 s1 s2 q0 q1, .st1x s0 s1 s2 q0,
    .ld8d s0 s1 q0 q1, .st8d s0 s1 q0, .ld8x s0 s1 s2 q0 q1,
    .st8x s0 s1 s2 q0, .ld4d s0 s1 q0 q1, .st4d s0 s1 q0,
    .ld1d s0 s1 q0 q1, .st1d s0 s1 q0, .jeq s0 s1 w0,
    .jne s0 s1 w0, .jult s0 s1 w0, .juge s0 s1 w0,
    .jeqI s0 q0 w0, .jneI s0 q0 w0, .jtst s0 q0 w0,
    .jntst s0 q0 w0, .jvgt s0 s1 w0, .jvge s0 s1 w0,
    .jsgt8 s0 w0, .jslt8 s0 w0, .incjlt s0 s1 w0,
    .stackAddr s0 w0, .roAddr s0 w0
  ] : List Instr)[tag]?

private theorem Instr.ofKey_toKey (x : Instr) : Instr.ofKey x.toKey = some x := by
  cases x <;> rfl

public def Instr.decEq (a b : Instr) : Decidable (a = b) :=
  if ht : a.ctorIdx = b.ctorIdx then
    if hk : (a.toKey == b.toKey) = true then
      isTrue (by
        have heq : a.toKey = b.toKey := LawfulBEq.eq_of_beq hk
        have h1 := Instr.ofKey_toKey a
        have h2 := Instr.ofKey_toKey b
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2))
    else
      isFalse (fun h => hk (by subst h; exact beq_self_eq_true a.toKey))
  else
    isFalse (fun h => ht (congrArg Instr.ctorIdx h))

public instance : DecidableEq Instr := Instr.decEq

private def instrReprCsv : String :=
  "addM:abci,subM:abci,mulM:abci,negM:abi,and:abc,or:abc,xor:abc,notM:abi,shlM:abcfi," ++
  "lshr:abcf,ashr:abcfi,rotl:abcfi,rotr:abcfi,addI:abij,subI:abij,mulI:abij,andI:abi," ++
  "orI:abi,xorI:abi,shlI:abfi,lshrI:abf,ashrI:abfgi,rotlI:abfgi,rotrI:abfgi,mov:ab,movI:ai," ++
  "cmp:fabcg,cmpI:fabig,select:abcd,zext:ab,sext:abfi,trunc:abi,addc:abcdefi,subb:abcdei," ++
  "umulw:abcdfi,smulw:abcdfgi,udiv:abc,sdiv:abcfi,urem:abc,srem:abcfi,udiv0:abc," ++
  "sdiv0:abcfi,clz:abf,ctz:abf,popcnt:ab,bswap:abf,ld1:abi,ld2:abi,ld4:abi,ld8:abi," ++
  "ldBool:ab,st1:ab,st2:ab,st4:ab,st8:ab,jmp:h,jnz:ah,call:hab,callTable:habcde," ++
  "callInd:abcde,ret:a,trap:,ld4x:abcij,st4x:abci,ld1x:abcij,st1x:abci,ld8d:abij,st8d:abi," ++
  "ld8x:abcij,st8x:abci,ld4d:abij,st4d:abi,ld1d:abij,st1d:abi,jeq:abh,jne:abh,jult:abh," ++
  "juge:abh,jeqI:aih,jneI:aih,jtst:aih,jntst:aih,jvgt:abh,jvge:abh,jsgt8:ah,jslt8:ah," ++
  "incjlt:abh,stackAddr:ah,roAddr:ah"

private def instrReprSpecs : Array (String × ByteArray) :=
  ((instrReprCsv.splitOn ",").map fun entry =>
    match entry.splitOn ":" with
    | [nm, flds] => (nm, flds.toUTF8)
    | _ => (entry, ByteArray.empty)).toArray

private def fmtInstrKeyField (k : InstrKey) (code : UInt8) : Std.Format :=
  let (((_, s0, s1), (s2, s3, s4)), ((u0, u1, w0), (q0, q1))) := k
  match code with
  | 0x61 => reprArg s0
  | 0x62 => reprArg s1
  | 0x63 => reprArg s2
  | 0x64 => reprArg s3
  | 0x65 => reprArg s4
  | 0x66 => reprArg u0
  | 0x67 => reprArg u1
  | 0x68 => reprArg w0
  | 0x69 => reprArg q0
  | _ => reprArg q1

public def Instr.reprPrec (ins : Instr) (prec : Nat) : Std.Format :=
  let k := ins.toKey
  let (nm, flds) := instrReprSpecs.getD k.1.1.1 ("?", ByteArray.empty)
  let head := Std.Format.text ("LeanQbe.T.FastInterp.Instr." ++ nm)
  if flds.size == 0 then
    head
  else
    let parts := Id.run do
      let mut out : Array Std.Format := Array.emptyWithCapacity (flds.size + 1)
      out := out.push head
      for i in [0:flds.size] do
        out := out.push (fmtInstrKeyField k (flds.get! i))
      return out
    Repr.addAppParen (Std.Format.group (Std.Format.nest 2
      (Std.Format.joinSep parts.toList Std.Format.line))) prec

public instance : Repr Instr := ⟨Instr.reprPrec⟩

deriving instance DecidableEq, Repr for Prog

end

end LeanQbe.T.FastInterp
