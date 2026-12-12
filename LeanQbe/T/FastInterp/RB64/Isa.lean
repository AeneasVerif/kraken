/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.CoreIsa

/-!
# Unified 4-Family RB64 Virtual Machine ISA (`LeanQbe.T.FastInterp.RB64.Isa`)

Defines the L2 unified 4-family RB64 instruction set (`core | opt | amode | fbr`, 93 leaves total,
zero raw `(sh, m)` masks, 100% M1-clean with zero `FastInterp.Instr`/`Descr` imports):
* `CoreOp` (68 leaves, re-exported from `RB64.CoreIsa`): clean Δ0 RV64IM+Zbb-aligned ops.
* `OptOp` (10 leaves): direct/mid-tier specialized ops (`cmp`, `cmpi`, `muli`, `mulizw`, `subi`,
  `subizw`, `negzw`, `clzw`, `ctzw`, `bswapw`).
* `AmodeOp` (6 leaves): scaled/indexed loads & stores (`ld1x`, `st1x`, `ld4x`, `st4x`, `ld8x`,
  `st8x`); displacement forms remain in `CoreOp`.
* `FbrOp` (9 leaves): non-core fused branches (`jeqi`, `jnei`, `jtst`, `jntst`, `jvgt`, `jvge`,
  `jsgt8`, `jslt8`, `incjlt`).

Every operation on `RB64.Instr` (`tgt?`, `isTerminator`, `wf`, `canon`, `execIns`, `toFI`) uses
strict 2-level dispatch (4-arm outer match delegating to 4 per-family helpers) to prevent
quadratic `.olean` matcher blow-up (`A8`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-- Family 2 (`OptOp`, 10 leaves): unified comparison ops (`cmp`/`cmpi`), `CopyProp`/immediate
arithmetic specializations (`muli`/`mulizw`/`subi`/`subizw`/`negzw`), and sub-64 Zbb bitmanip
ops (`clzw`/`ctzw`/`bswapw`). -/
inductive OptOp where
  /-- Integer comparison (`o < 10`, signed width `w`) `d := evalCmp o w.shift a b`. -/
  | cmp (o : CmpCode) (d a b : Slot) (w : Width)
  /-- Immediate integer comparison (`o < 10`, signed width `w`) `d := evalCmp o w.shift a imm`. -/
  | cmpi (o : CmpCode) (d a : Slot) (imm : UInt64) (w : Width)
  /-- 64-bit multiply immediate `d := a * imm`. -/
  | muli (d a : Slot) (imm : UInt64)
  /-- Zero-extended 32-bit multiply immediate `d := (a * imm) &&& mask32`. -/
  | mulizw (d a : Slot) (imm : UInt64)
  /-- 64-bit subtract immediate `d := a - imm`. -/
  | subi (d a : Slot) (imm : UInt64)
  /-- Zero-extended 32-bit subtract immediate `d := (a - imm) &&& mask32`. -/
  | subizw (d a : Slot) (imm : UInt64)
  /-- Zero-extended 32-bit negation `d := (0 - a) &&& mask32`. -/
  | negzw (d a : Slot)
  /-- Sub-64 count leading zeros `d := clz64 a - sh` (`canon`: `0 < sh < 64`). -/
  | clzw (d a : Slot) (sh : UInt8)
  /-- Sub-64 count trailing zeros `d := evalCtz n a` (`canon`: `1 ≤ n < 64`). -/
  | ctzw (d a : Slot) (n : UInt8)
  /-- Sub-64 byte swap `d := bswap64 a >>> sh` (`canon`: `0 < sh < 64`). -/
  | bswapw (d a : Slot) (sh : UInt8)
  deriving BEq, Inhabited

/-- Family 3 (`AmodeOp`, 6 leaves): scaled/indexed zero-extending loads and stores
(displacement forms `lbu`/`lwu`/`ld`/`sb`/`sw`/`sd` live in `CoreOp`). -/
inductive AmodeOp where
  /-- Indexed 1-byte LE load `[b + i + disp] &&& 0xff`. -/
  | ld1x (d b i : Slot) (disp : UInt64)
  /-- Indexed 1-byte LE store `[b + i + disp] := v`. -/
  | st1x (v b i : Slot) (disp : UInt64)
  /-- Scaled 4-byte LE load `[b + (i <<< 2) + disp] &&& mask32`. -/
  | ld4x (d b i : Slot) (disp : UInt64)
  /-- Scaled 4-byte LE store `[b + (i <<< 2) + disp] := v`. -/
  | st4x (v b i : Slot) (disp : UInt64)
  /-- Scaled 8-byte LE load `[b + (i <<< 3) + disp]`. -/
  | ld8x (d b i : Slot) (disp : UInt64)
  /-- Scaled 8-byte LE store `[b + (i <<< 3) + disp] := v`. -/
  | st8x (v b i : Slot) (disp : UInt64)
  deriving BEq, Inhabited

/-- Family 4 (`FbrOp`, 9 leaves): non-core fused conditional branches
(`beqz`/`bnez`/`beq`/`bne`/`bltu`/`bgeu` live in `CoreOp`). -/
inductive FbrOp where
  /-- Conditional branch if `a == imm` (`canon`: `imm != 0`; `imm == 0` uses `CoreOp.beqz`). -/
  | jeqi (a : Slot) (imm : UInt64) (tgt : UInt32)
  /-- Conditional branch if `a != imm` (`canon` allows `imm == 0`, distinct from `bnez`). -/
  | jnei (a : Slot) (imm : UInt64) (tgt : UInt32)
  /-- Bit-test branch if `(a &&& imm) != 0`. -/
  | jtst (a : Slot) (imm : UInt64) (tgt : UInt32)
  /-- Bit-test branch if `(a &&& imm) == 0`. -/
  | jntst (a : Slot) (imm : UInt64) (tgt : UInt32)
  /-- Fused `i8` values-array branch: `sext8(ld1[b + i]) > 0`. -/
  | jvgt (b i : Slot) (tgt : UInt32)
  /-- Fused `i8` values-array branch: `sext8(ld1[b + i]) ≥ 0`. -/
  | jvge (b i : Slot) (tgt : UInt32)
  /-- Signed 8-bit positive branch: `sext8(a) > 0`. -/
  | jsgt8 (a : Slot) (tgt : UInt32)
  /-- Signed 8-bit negative branch: `sext8(a) < 0`. -/
  | jslt8 (a : Slot) (tgt : UInt32)
  /-- Loop increment-and-branch: `i := i + 1; if i < lim then goto tgt`. -/
  | incjlt (i lim : Slot) (tgt : UInt32)
  deriving BEq, Inhabited

/-- Unified 4-family RB64 instruction (`core | opt | amode | fbr`, 93 leaves total). -/
inductive Instr where
  | core (i : CoreOp)
  | opt (i : OptOp)
  | amode (i : AmodeOp)
  | fbr (i : FbrOp)
  deriving BEq, Inhabited

/-! ## Lightweight Smart Constructors on `RB64.Instr` -/

namespace Instr

@[inline] abbrev add (d a b : Slot) : Instr := .core (.add d a b)
@[inline] abbrev sub (d a b : Slot) : Instr := .core (.sub d a b)
@[inline] abbrev and (d a b : Slot) : Instr := .core (.and d a b)
@[inline] abbrev or (d a b : Slot) : Instr := .core (.or d a b)
@[inline] abbrev xor (d a b : Slot) : Instr := .core (.xor d a b)
@[inline] abbrev sll (d a b : Slot) : Instr := .core (.sll d a b)
@[inline] abbrev srl (d a b : Slot) : Instr := .core (.srl d a b)
@[inline] abbrev sra (d a b : Slot) : Instr := .core (.sra d a b)
@[inline] abbrev mul (d a b : Slot) : Instr := .core (.mul d a b)
@[inline] abbrev rol (d a b : Slot) : Instr := .core (.rol d a b)
@[inline] abbrev ror (d a b : Slot) : Instr := .core (.ror d a b)
@[inline] abbrev addzw (d a b : Slot) : Instr := .core (.addzw d a b)
@[inline] abbrev subzw (d a b : Slot) : Instr := .core (.subzw d a b)
@[inline] abbrev mulzw (d a b : Slot) : Instr := .core (.mulzw d a b)
@[inline] abbrev sllzw (d a b : Slot) : Instr := .core (.sllzw d a b)
@[inline] abbrev srazw (d a b : Slot) : Instr := .core (.srazw d a b)
@[inline] abbrev srlzw (d a b : Slot) : Instr := .core (.srlzw d a b)
@[inline] abbrev addi (d a : Slot) (imm : UInt64) : Instr := .core (.addi d a imm)
@[inline] abbrev andi (d a : Slot) (imm : UInt64) : Instr := .core (.andi d a imm)
@[inline] abbrev ori (d a : Slot) (imm : UInt64) : Instr := .core (.ori d a imm)
@[inline] abbrev xori (d a : Slot) (imm : UInt64) : Instr := .core (.xori d a imm)
@[inline] abbrev addizw (d a : Slot) (imm : UInt64) : Instr := .core (.addizw d a imm)
@[inline] abbrev sllizw (d a : Slot) (amt : UInt8) : Instr := .core (.sllizw d a amt)
@[inline] abbrev sraiw (d a : Slot) (amt : UInt8) : Instr := .core (.sraiw d a amt)
@[inline] abbrev slli (d a : Slot) (amt : UInt8) : Instr := .core (.slli d a amt)
@[inline] abbrev srli (d a : Slot) (amt : UInt8) : Instr := .core (.srli d a amt)
@[inline] abbrev srai (d a : Slot) (amt : UInt8) : Instr := .core (.srai d a amt)
@[inline] abbrev rori (d a : Slot) (amt : UInt8) : Instr := .core (.rori d a amt)
@[inline] abbrev mov (d a : Slot) : Instr := .core (.mov d a)
@[inline] abbrev movi (d : Slot) (imm : UInt64) : Instr := .core (.movi d imm)
@[inline] abbrev neg (d a : Slot) : Instr := .core (.neg d a)
@[inline] abbrev not (d a : Slot) : Instr := .core (.not d a)
@[inline] abbrev sextb (d a : Slot) : Instr := .core (.sextb d a)
@[inline] abbrev sexth (d a : Slot) : Instr := .core (.sexth d a)
@[inline] abbrev sextw (d a : Slot) : Instr := .core (.sextw d a)
@[inline] abbrev zextw (d a : Slot) : Instr := .core (.zextw d a)
@[inline] abbrev clz (d a : Slot) : Instr := .core (.clz d a)
@[inline] abbrev ctz (d a : Slot) : Instr := .core (.ctz d a)
@[inline] abbrev cpop (d a : Slot) : Instr := .core (.cpop d a)
@[inline] abbrev rev8 (d a : Slot) : Instr := .core (.rev8 d a)
@[inline] abbrev udivt (d a b : Slot) : Instr := .core (.udivt d a b)
@[inline] abbrev uremt (d a b : Slot) : Instr := .core (.uremt d a b)
@[inline] abbrev sdivt (d a b : Slot) (w : Width) : Instr := .core (.sdivt d a b w)
@[inline] abbrev sremt (d a b : Slot) (w : Width) : Instr := .core (.sremt d a b w)
@[inline] abbrev udivz (d a b : Slot) : Instr := .core (.udivz d a b)
@[inline] abbrev sdivz (d a b : Slot) (w : Width) : Instr := .core (.sdivz d a b w)
@[inline] abbrev lbu (d base : Slot) (disp : UInt64) : Instr := .core (.lbu d base disp)
@[inline] abbrev lhu (d base : Slot) (disp : UInt64) : Instr := .core (.lhu d base disp)
@[inline] abbrev lwu (d base : Slot) (disp : UInt64) : Instr := .core (.lwu d base disp)
@[inline] abbrev ld (d base : Slot) (disp : UInt64) : Instr := .core (.ld d base disp)
@[inline] abbrev sb (v base : Slot) (disp : UInt64) : Instr := .core (.sb v base disp)
@[inline] abbrev sh (v base : Slot) (disp : UInt64) : Instr := .core (.sh v base disp)
@[inline] abbrev sw (v base : Slot) (disp : UInt64) : Instr := .core (.sw v base disp)
@[inline] abbrev sd (v base : Slot) (disp : UInt64) : Instr := .core (.sd v base disp)
@[inline] abbrev jmp (tgt : UInt32) : Instr := .core (.jmp tgt)
@[inline] abbrev beqz (c : Slot) (tgt : UInt32) : Instr := .core (.beqz c tgt)
@[inline] abbrev bnez (c : Slot) (tgt : UInt32) : Instr := .core (.bnez c tgt)
@[inline] abbrev beq (a b : Slot) (tgt : UInt32) : Instr := .core (.beq a b tgt)
@[inline] abbrev bne (a b : Slot) (tgt : UInt32) : Instr := .core (.bne a b tgt)
@[inline] abbrev bltu (a b : Slot) (tgt : UInt32) : Instr := .core (.bltu a b tgt)
@[inline] abbrev bgeu (a b : Slot) (tgt : UInt32) : Instr := .core (.bgeu a b tgt)
@[inline] abbrev select (d c a b : Slot) : Instr := .core (.select d c a b)
@[inline] abbrev addc (dsum dcout a b c : Slot) : Instr := .core (.addc dsum dcout a b c)
@[inline] abbrev subb (ddiff dbout a b c : Slot) : Instr := .core (.subb ddiff dbout a b c)
@[inline] abbrev umulw (dlo dhi a b : Slot) : Instr := .core (.umulw dlo dhi a b)
@[inline] abbrev bcall (fn : UInt32) (argBase retBase : Slot) : Instr :=
  .core (.bcall fn argBase retBase)
@[inline] abbrev bcallt (tblIdx : UInt32) (idxSlot argBase retBase : Slot)
    (arity retCount : UInt16) : Instr :=
  .core (.bcallt tblIdx idxSlot argBase retBase arity retCount)
@[inline] abbrev bcalli (ptrSlot argBase retBase : Slot)
    (arity retCount : UInt16) : Instr :=
  .core (.bcalli ptrSlot argBase retBase arity retCount)
@[inline] abbrev stackAddr (d : Slot) (off : UInt32) : Instr :=
  .core (.stackAddr d off)
@[inline] abbrev roAddr (d : Slot) (off : UInt32) : Instr :=
  .core (.roAddr d off)
@[inline] abbrev bret (resBase : Slot) : Instr := .core (.bret resBase)
@[inline] abbrev trap : Instr := .core .trap

end Instr

/-! ## Unified Program Container (`A3` / `A6`) -/

/-- Compiled RB64 program container (append-only for future extensions). -/
structure Prog where
  code : Array Instr
  fns : Array FnInfo
  fnNames : Array String
  callTables : Array (Array UInt32) := #[]
  fnStackBytes : Array UInt32 := #[]
  spInit : UInt64 := 0
  roBase : UInt64 := 0
  deriving BEq, Inhabited

/-- Return `P` with an updated initial guest stack top `spInit`. -/
@[inline] def Prog.withSp (P : Prog) (spInit : UInt64) : Prog :=
  { P with spInit := spInit }

/-- Return `P` with updated `.rodata` base `roBase` and guest stack top `spInit`. -/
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

/-- Total sum of all per-function stack frame slabs in `P` (static acyclic upper bound). -/
def Prog.totalStackBytes (P : Prog) : Nat :=
  prefixStackBytes P.fnStackBytes P.fnStackBytes.size

/-- Look up a function index by symbol name. -/
def Prog.findFn (P : Prog) (name : String) : Option Nat :=
  P.fnNames.findIdx? (· == name)

/-! ## Strict 2-Level Structural Helpers (`tgt?`, `isTerminator`, `wf`, `canon`) -/

/-- Extract the branch target `UInt32` of a `FbrOp` (always `some`). -/
def FbrOp.tgt? : FbrOp → Option UInt32
  | .jeqi _ _ tgt | .jnei _ _ tgt | .jtst _ _ tgt | .jntst _ _ tgt
  | .jvgt _ _ tgt | .jvge _ _ tgt | .jsgt8 _ tgt | .jslt8 _ tgt
  | .incjlt _ _ tgt => some tgt

/-- Extract the branch target `UInt32` of `ins`, if `ins` is a jump or conditional branch. -/
def Instr.tgt? : Instr → Option UInt32
  | .core i => i.tgt?
  | .opt _ => none
  | .amode _ => none
  | .fbr i => i.tgt?

/-- Instructions that never fall through sequentially to `pc + 1`. -/
def Instr.isTerminator : Instr → Bool
  | .core i => i.isTerminator
  | .opt _ => false
  | .amode _ => false
  | .fbr _ => false

/-- Check slot and scalar-field well-formedness for one `OptOp` inside `caller`. -/
def OptOp.wf (caller : FnInfo) (ins : OptOp) : Bool :=
  let ns := caller.numSlots.toNat
  let ok2 (a b : Slot) := a.toNat < ns && b.toNat < ns
  let ok3 (a b c : Slot) := a.toNat < ns && b.toNat < ns && c.toNat < ns
  match ins with
  | .cmp o d a b _ => ok3 d a b && o.toNat < 10
  | .cmpi o d a _ _ => ok2 d a && o.toNat < 10
  | .muli d a _ | .mulizw d a _ | .subi d a _ | .subizw d a _ | .negzw d a => ok2 d a
  | .clzw d a sh | .bswapw d a sh => ok2 d a && sh.toNat < 64
  | .ctzw d a n => ok2 d a && 1 ≤ n.toNat && n.toNat ≤ 64

/-- Check slot bounds for one `AmodeOp` inside `caller`. -/
def AmodeOp.wf (caller : FnInfo) (ins : AmodeOp) : Bool :=
  let ns := caller.numSlots.toNat
  let ok3 (a b c : Slot) := a.toNat < ns && b.toNat < ns && c.toNat < ns
  match ins with
  | .ld1x d b i _ | .st1x d b i _
  | .ld4x d b i _ | .st4x d b i _
  | .ld8x d b i _ | .st8x d b i _ => ok3 d b i

/-- Check slot and target bounds for one `FbrOp` inside `caller`. -/
def FbrOp.wf (caller : FnInfo) (ins : FbrOp) : Bool :=
  let ns := caller.numSlots.toNat
  let ok1 (a : Slot) := a.toNat < ns
  let ok2 (a b : Slot) := a.toNat < ns && b.toNat < ns
  match ins with
  | .jeqi a _ tgt | .jnei a _ tgt | .jtst a _ tgt | .jntst a _ tgt
  | .jsgt8 a tgt | .jslt8 a tgt => ok1 a && tgtInRange caller tgt
  | .jvgt a b tgt | .jvge a b tgt | .incjlt a b tgt => ok2 a b && tgtInRange caller tgt

/-- Check slot and scalar-field well-formedness for one `RB64.Instr` inside `caller`
(strict 4-arm outer dispatch). -/
def Instr.wf (fns : Array FnInfo) (caller : FnInfo) : Instr → Bool
  | .core i => i.wf fns caller
  | .opt i => i.wf caller
  | .amode i => i.wf caller
  | .fbr i => i.wf caller

/-- Canonical-form predicate for `OptOp` enforcing disjoint shift/width bounds (`A3`). -/
def OptOp.canon : OptOp → Bool
  | .cmp o _ _ _ _ | .cmpi o _ _ _ _ => o.toNat < 10
  | .muli _ _ _ | .mulizw _ _ _ | .subi _ _ _ | .subizw _ _ _ | .negzw _ _ => true
  | .clzw _ _ sh | .bswapw _ _ sh => 0 < sh.toNat && sh.toNat < 64
  | .ctzw _ _ n => 1 ≤ n.toNat && n.toNat < 64

/-- Canonical-form predicate for `AmodeOp` (all 6 scaled/indexed forms are canonical). -/
def AmodeOp.canon : AmodeOp → Bool
  | .ld1x _ _ _ _ | .st1x _ _ _ _
  | .ld4x _ _ _ _ | .st4x _ _ _ _
  | .ld8x _ _ _ _ | .st8x _ _ _ _ => true

/-- Canonical-form predicate for `FbrOp` (`A3`: rejects `jeqi _ 0 _` which collides with `beqz`,
while allowing `jnei _ 0 _` which is distinct from `bnez` and required by `Pack64NatGcd`). -/
def FbrOp.canon : FbrOp → Bool
  | .jeqi _ imm _ => imm != 0
  | .jnei _ _ _ | .jtst _ _ _ | .jntst _ _ _
  | .jvgt _ _ _ | .jvge _ _ _ | .jsgt8 _ _ | .jslt8 _ _ | .incjlt _ _ _ => true

/-- Single canonical-form predicate on `RB64.Instr` (`A1`–`A3`, strict 4-arm outer dispatch). -/
def Instr.canon : Instr → Bool
  | .core i => i.canon
  | .opt i => i.canon
  | .amode i => i.canon
  | .fbr i => i.canon

/-- Check that every instruction in `P` is in canonical form (`Instr.canon`). -/
def Prog.canon (P : Prog) : Bool :=
  P.code.all Instr.canon

/-- Check that every instruction in `[start, start + count)` is well-formed for `caller`. -/
def wfRange (code : Array Instr) (fns : Array FnInfo) (caller : FnInfo)
    (start count : Nat) : Bool :=
  match count with
  | 0 => true
  | k + 1 =>
    match code[start]? with
    | none => false
    | some ins => ins.wf fns caller && wfRange code fns caller (start + 1) k

/-- Well-formedness of an `RB64.Prog`: valid tables, function ranges, targets, and slot bounds. -/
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

/-- Check that `fn`'s last instruction is a terminator (`jmp` / `bret` / `trap`). -/
def FnInfo.closed (code : Array Instr) (fn : FnInfo) : Bool :=
  match code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
  | some ins => ins.isTerminator
  | none => false

/-- Check that every function in `P` ends with a terminator. -/
def Prog.closed (P : Prog) : Bool :=
  P.fns.all (FnInfo.closed P.code)

end LeanQbe.T.FastInterp.RB64
