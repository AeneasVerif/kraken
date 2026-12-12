/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.Instr

/-!
# Total 1-to-1 Structural Translation `RB64 → FastInterp` (`LeanQbe.T.FastInterp.RB64.ToFI`)

M1-clean (zero proof imports) total 1-to-1 structural translation from the unified 4-family
`RB64.Instr` (`core | opt | amode | fbr`) to `FastInterp.Instr` (`A2`):
* Strictly 2-level dispatch (`CoreOp.toFI`, `OptOp.toFI`, `AmodeOp.toFI`, `FbrOp.toFI`, and
  4-arm outer `Instr.toFI`) to avoid quadratic `.olean` matcher bloat (`A8`).
* 100% branchless on `addi`, `addizw`, and `xori` (`A2`).
* `Prog.toFI P` preserves `fns` and `fnNames` definitionally (`(P.toFI).fns = P.fns` by `rfl`).
* `Instr.fromFI?` provides a linear left-inverse for $O(N)$ `toFI_injective_on_canon` proofs.
* Thin `lower`/`lowerPar`/`lowerWithStats`/`lowerParWithStats` wrappers preserve the `RB64`
  pipeline facade with zero window-scanning overhead (`W2`/`W3`/`W4` are emitted directly in
  `QbeToRB64`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## Strict 2-Level Structural Translation (`toFI`) -/

/-- Total 1-to-1 structural translation of `CoreOp` to `FastInterp.Instr`
(branchless on `addi`/`addizw`/`xori` per `A2`). -/
def CoreOp.toFI : CoreOp → FastInterp.Instr
  | .add d a b => .addM d a b mask64
  | .sub d a b => .subM d a b mask64
  | .and d a b => .and d a b
  | .or d a b => .or d a b
  | .xor d a b => .xor d a b
  | .sll d a b => .shlM d a b 64 mask64
  | .srl d a b => .lshr d a b 64
  | .sra d a b => .ashr d a b 64 mask64
  | .mul d a b => .mulM d a b mask64
  | .rol d a b => .rotl d a b 64 mask64
  | .ror d a b => .rotr d a b 64 mask64
  | .addzw d a b => .addM d a b mask32
  | .subzw d a b => .subM d a b mask32
  | .mulzw d a b => .mulM d a b mask32
  | .sllzw d a b => .shlM d a b 32 mask32
  | .srazw d a b => .ashr d a b 32 mask32
  | .srlzw d a b => .lshr d a b 32
  | .addi d a imm => .addI d a imm mask64
  | .andi d a imm => .andI d a imm
  | .ori d a imm => .orI d a imm
  | .xori d a imm => .xorI d a imm
  | .addizw d a imm => .addI d a imm mask32
  | .sllizw d a amt => .shlI d a amt mask32
  | .sraiw d a amt => .ashrI d a amt 32 mask64
  | .slli d a amt => .shlI d a amt mask64
  | .srli d a amt => .lshrI d a amt
  | .srai d a amt => .ashrI d a amt 0 mask64
  | .rori d a amt => .rotrI d a amt 64 mask64
  | .mov d a => .mov d a
  | .movi d imm => .movI d imm
  | .neg d a => .negM d a mask64
  | .not d a => .notM d a mask64
  | .sextb d a => .sext d a 56 mask64
  | .sexth d a => .sext d a 48 mask64
  | .sextw d a => .sext d a 32 mask64
  | .zextw d a => .trunc d a mask32
  | .clz d a => .clz d a 0
  | .ctz d a => .ctz d a 64
  | .cpop d a => .popcnt d a
  | .rev8 d a => .bswap d a 0
  | .udivt d a b => .udiv d a b
  | .uremt d a b => .urem d a b
  | .sdivt d a b w => .sdiv d a b w.shift w.mask
  | .sremt d a b w => .srem d a b w.shift w.mask
  | .udivz d a b => .udiv0 d a b
  | .sdivz d a b w => .sdiv0 d a b w.shift w.mask
  | .lbu d b disp => if disp == 0 then .ld1 d b 0xff else .ld1d d b disp 0xff
  | .lhu d b _ => .ld2 d b 0xffff
  | .lwu d b disp => if disp == 0 then .ld4 d b mask32 else .ld4d d b disp mask32
  | .ld d b disp => if disp == 0 then .ld8 d b mask64 else .ld8d d b disp mask64
  | .sb v b disp => if disp == 0 then .st1 v b else .st1d v b disp
  | .sh v b _ => .st2 v b
  | .sw v b disp => if disp == 0 then .st4 v b else .st4d v b disp
  | .sd v b disp => if disp == 0 then .st8 v b else .st8d v b disp
  | .jmp tgt => .jmp tgt
  | .beqz c tgt => .jeqI c 0 tgt
  | .bnez c tgt => .jnz c tgt
  | .beq a b tgt => .jeq a b tgt
  | .bne a b tgt => .jne a b tgt
  | .bltu a b tgt => .jult a b tgt
  | .bgeu a b tgt => .juge a b tgt
  | .select d c a b => .select d c a b
  | .addc d0 d1 a b c => .addc d0 d1 a b c 64 mask64
  | .subb d0 d1 a b c => .subb d0 d1 a b c mask64
  | .umulw d0 d1 a b => .umulw d0 d1 a b 64 mask64
  | .bcall fn ab rb => .call fn ab rb
  | .bcallt tblIdx idxSlot ab rb ar rc => .callTable tblIdx idxSlot ab rb ar rc
  | .bcalli ptrSlot ab rb ar rc => .callInd ptrSlot ab rb ar rc
  | .stackAddr d off => .stackAddr d off
  | .roAddr d off => .roAddr d off
  | .bret rb => .ret rb
  | .trap => .trap

/-- Total 1-to-1 structural translation of `OptOp` to `FastInterp.Instr`. -/
def OptOp.toFI : OptOp → FastInterp.Instr
  | .cmp o d a b w => .cmp o d a b w.shift
  | .cmpi o d a imm w => .cmpI o d a imm w.shift
  | .muli d a imm => .mulI d a imm mask64
  | .mulizw d a imm => .mulI d a imm mask32
  | .subi d a imm => .subI d a imm mask64
  | .subizw d a imm => .subI d a imm mask32
  | .negzw d a => .negM d a mask32
  | .clzw d a sh => .clz d a sh
  | .ctzw d a n => .ctz d a n
  | .bswapw d a sh => .bswap d a sh

/-- Total 1-to-1 structural translation of `AmodeOp` to `FastInterp.Instr`. -/
def AmodeOp.toFI : AmodeOp → FastInterp.Instr
  | .ld1x d b i disp => .ld1x d b i disp 0xff
  | .st1x v b i disp => .st1x v b i disp
  | .ld4x d b i disp => .ld4x d b i disp mask32
  | .st4x v b i disp => .st4x v b i disp
  | .ld8x d b i disp => .ld8x d b i disp mask64
  | .st8x v b i disp => .st8x v b i disp

/-- Total 1-to-1 structural translation of `FbrOp` to `FastInterp.Instr`. -/
def FbrOp.toFI : FbrOp → FastInterp.Instr
  | .jeqi a imm tgt => .jeqI a imm tgt
  | .jnei a imm tgt => .jneI a imm tgt
  | .jtst a imm tgt => .jtst a imm tgt
  | .jntst a imm tgt => .jntst a imm tgt
  | .jvgt b i tgt => .jvgt b i tgt
  | .jvge b i tgt => .jvge b i tgt
  | .jsgt8 a tgt => .jsgt8 a tgt
  | .jslt8 a tgt => .jslt8 a tgt
  | .incjlt i lim tgt => .incjlt i lim tgt

/-- Total 1-to-1 structural translation `RB64.Instr → FastInterp.Instr`
(strict 4-arm outer dispatch). -/
def Instr.toFI : Instr → FastInterp.Instr
  | .core i => i.toFI
  | .opt i => i.toFI
  | .amode i => i.toFI
  | .fbr i => i.toFI

/-- Total PC-preserving structural translation `RB64.Prog → FastInterp.Prog`.
Preserves `fns`, `fnNames`, `callTables`, `fnStackBytes`, `spInit`, and `roBase` (`rfl`). -/
def Prog.toFI (P : Prog) : FastInterp.Prog :=
  { code := P.code.map Instr.toFI
    fns := P.fns
    fnNames := P.fnNames
    callTables := P.callTables
    fnStackBytes := P.fnStackBytes
    spInit := P.spInit
    roBase := P.roBase }

/-! ## Linear Left-Inverse (`Instr.fromFI?`) for $O(N)$ Injectivity -/

/-- Decode a canonical `Width.shift` (`56 | 48 | 32 | 0`) back to `Width`. -/
@[inline] def Width.ofShift? : UInt8 → Option Width
  | 56 => some .w8
  | 48 => some .w16
  | 32 => some .w32
  | 0 => some .w64
  | _ => none

/-- Partial left-inverse of `Instr.toFI` on canonical instructions (`A1`–`A3`). -/
def Instr.fromFI? : FastInterp.Instr → Option Instr
  | .addM d a b m =>
    if m == mask64 then some (.core (.add d a b))
    else if m == mask32 then some (.core (.addzw d a b))
    else none
  | .subM d a b m =>
    if m == mask64 then some (.core (.sub d a b))
    else if m == mask32 then some (.core (.subzw d a b))
    else none
  | .mulM d a b m =>
    if m == mask64 then some (.core (.mul d a b))
    else if m == mask32 then some (.core (.mulzw d a b))
    else none
  | .negM d a m =>
    if m == mask64 then some (.core (.neg d a))
    else if m == mask32 then some (.opt (.negzw d a))
    else none
  | .and d a b => some (.core (.and d a b))
  | .or d a b => some (.core (.or d a b))
  | .xor d a b => some (.core (.xor d a b))
  | .notM d a m => if m == mask64 then some (.core (.not d a)) else none
  | .shlM d a b n m =>
    if n == 64 && m == mask64 then some (.core (.sll d a b))
    else if n == 32 && m == mask32 then some (.core (.sllzw d a b))
    else none
  | .lshr d a b n =>
    if n == 64 then some (.core (.srl d a b))
    else if n == 32 then some (.core (.srlzw d a b))
    else none
  | .ashr d a b n m =>
    if n == 64 && m == mask64 then some (.core (.sra d a b))
    else if n == 32 && m == mask32 then some (.core (.srazw d a b))
    else none
  | .rotl d a b n m =>
    if n == 64 && m == mask64 then some (.core (.rol d a b)) else none
  | .rotr d a b n m =>
    if n == 64 && m == mask64 then some (.core (.ror d a b)) else none
  | .addI d a imm m =>
    if m == mask64 then some (.core (.addi d a imm))
    else if m == mask32 then some (.core (.addizw d a imm))
    else none
  | .subI d a imm m =>
    if m == mask64 then some (.opt (.subi d a imm))
    else if m == mask32 then some (.opt (.subizw d a imm))
    else none
  | .mulI d a imm m =>
    if m == mask64 then some (.opt (.muli d a imm))
    else if m == mask32 then some (.opt (.mulizw d a imm))
    else none
  | .andI d a imm => some (.core (.andi d a imm))
  | .orI d a imm => some (.core (.ori d a imm))
  | .xorI d a imm => some (.core (.xori d a imm))
  | .shlI d a amt m =>
    if m == mask64 then some (.core (.slli d a amt))
    else if m == mask32 then some (.core (.sllizw d a amt))
    else none
  | .lshrI d a amt => some (.core (.srli d a amt))
  | .ashrI d a amt sh m =>
    if sh == 0 && m == mask64 then some (.core (.srai d a amt))
    else if sh == 32 && m == mask64 then some (.core (.sraiw d a amt))
    else none
  | .rotrI d a amt n m =>
    if n == 64 && m == mask64 then some (.core (.rori d a amt)) else none
  | .mov d a => some (.core (.mov d a))
  | .movI d imm => some (.core (.movi d imm))
  | .cmp o d a b sh =>
    match Width.ofShift? sh with
    | some w => some (.opt (.cmp o d a b w))
    | none => none
  | .cmpI o d a imm sh =>
    match Width.ofShift? sh with
    | some w => some (.opt (.cmpi o d a imm w))
    | none => none
  | .select d c a b => some (.core (.select d c a b))
  | .sext d a sh m =>
    if m != mask64 then none
    else if sh == 56 then some (.core (.sextb d a))
    else if sh == 48 then some (.core (.sexth d a))
    else if sh == 32 then some (.core (.sextw d a))
    else none
  | .trunc d a m => if m == mask32 then some (.core (.zextw d a)) else none
  | .addc d0 d1 a b c n m =>
    if n == 64 && m == mask64 then some (.core (.addc d0 d1 a b c)) else none
  | .subb d0 d1 a b c m =>
    if m == mask64 then some (.core (.subb d0 d1 a b c)) else none
  | .umulw d0 d1 a b n m =>
    if n == 64 && m == mask64 then some (.core (.umulw d0 d1 a b)) else none
  | .udiv d a b => some (.core (.udivt d a b))
  | .urem d a b => some (.core (.uremt d a b))
  | .sdiv d a b sh m =>
    match Width.ofShift? sh with
    | some w => if m == w.mask then some (.core (.sdivt d a b w)) else none
    | none => none
  | .srem d a b sh m =>
    match Width.ofShift? sh with
    | some w => if m == w.mask then some (.core (.sremt d a b w)) else none
    | none => none
  | .udiv0 d a b => some (.core (.udivz d a b))
  | .sdiv0 d a b sh m =>
    match Width.ofShift? sh with
    | some w => if m == w.mask then some (.core (.sdivz d a b w)) else none
    | none => none
  | .clz d a sh =>
    if sh == 0 then some (.core (.clz d a)) else some (.opt (.clzw d a sh))
  | .ctz d a n =>
    if n == 64 then some (.core (.ctz d a)) else some (.opt (.ctzw d a n))
  | .popcnt d a => some (.core (.cpop d a))
  | .bswap d a sh =>
    if sh == 0 then some (.core (.rev8 d a)) else some (.opt (.bswapw d a sh))
  | .ld1 d b m => if m == 0xff then some (.core (.lbu d b 0)) else none
  | .ld2 d b m => if m == 0xffff then some (.core (.lhu d b 0)) else none
  | .ld4 d b m => if m == mask32 then some (.core (.lwu d b 0)) else none
  | .ld8 d b m => if m == mask64 then some (.core (.ld d b 0)) else none
  | .st1 v b => some (.core (.sb v b 0))
  | .st2 v b => some (.core (.sh v b 0))
  | .st4 v b => some (.core (.sw v b 0))
  | .st8 v b => some (.core (.sd v b 0))
  | .ld1d d b disp m => if disp != 0 && m == 0xff then some (.core (.lbu d b disp)) else none
  | .ld4d d b disp m => if disp != 0 && m == mask32 then some (.core (.lwu d b disp)) else none
  | .ld8d d b disp m => if disp != 0 && m == mask64 then some (.core (.ld d b disp)) else none
  | .st1d v b disp => if disp != 0 then some (.core (.sb v b disp)) else none
  | .st4d v b disp => if disp != 0 then some (.core (.sw v b disp)) else none
  | .st8d v b disp => if disp != 0 then some (.core (.sd v b disp)) else none
  | .ld1x d b i disp m => if m == 0xff then some (.amode (.ld1x d b i disp)) else none
  | .st1x v b i disp => some (.amode (.st1x v b i disp))
  | .ld4x d b i disp m => if m == mask32 then some (.amode (.ld4x d b i disp)) else none
  | .st4x v b i disp => some (.amode (.st4x v b i disp))
  | .ld8x d b i disp m => if m == mask64 then some (.amode (.ld8x d b i disp)) else none
  | .st8x v b i disp => some (.amode (.st8x v b i disp))
  | .jmp tgt => some (.core (.jmp tgt))
  | .jnz c tgt => some (.core (.bnez c tgt))
  | .call fn ab rb => some (.core (.bcall fn ab rb))
  | .callTable tblIdx idxSlot ab rb ar rc =>
    some (.core (.bcallt tblIdx idxSlot ab rb ar rc))
  | .callInd ptrSlot ab rb ar rc =>
    some (.core (.bcalli ptrSlot ab rb ar rc))
  | .stackAddr d off => some (.core (.stackAddr d off))
  | .roAddr d off => some (.core (.roAddr d off))
  | .ret rb => some (.core (.bret rb))
  | .trap => some (.core .trap)
  | .jeq a b tgt => some (.core (.beq a b tgt))
  | .jne a b tgt => some (.core (.bne a b tgt))
  | .jult a b tgt => some (.core (.bltu a b tgt))
  | .juge a b tgt => some (.core (.bgeu a b tgt))
  | .jeqI a imm tgt =>
    if imm == 0 then some (.core (.beqz a tgt)) else some (.fbr (.jeqi a imm tgt))
  | .jneI a imm tgt => some (.fbr (.jnei a imm tgt))
  | .jtst a imm tgt => some (.fbr (.jtst a imm tgt))
  | .jntst a imm tgt => some (.fbr (.jntst a imm tgt))
  | .jvgt b i tgt => some (.fbr (.jvgt b i tgt))
  | .jvge b i tgt => some (.fbr (.jvge b i tgt))
  | .jsgt8 a tgt => some (.fbr (.jsgt8 a tgt))
  | .jslt8 a tgt => some (.fbr (.jslt8 a tgt))
  | .incjlt i lim tgt => some (.fbr (.incjlt i lim tgt))
  | .rotlI _ _ _ _ _ | .zext _ _ | .smulw _ _ _ _ _ _ _ | .ldBool _ _ => none

/-! ## Thin Compatibility Lowering Facade (Direct `Prog.toFI`, Zero Window Pass) -/

/-- Errors returned by `RB64.lower` / `RB64.lowerPar`. -/
inductive LowerError where
  | badProg
  | codeOverflow
  deriving DecidableEq, Repr, Inhabited

/-- Window statistics placeholder retained for static reporting compatibility
(`W2`/`W3`/`W4` are emitted directly in `QbeToRB64`, so all counters are `0`). -/
structure WindowStats where
  w2 : Nat := 0
  w3 : Nat := 0
  w4 : Nat := 0
  deriving Inhabited

/-- Total number of window fusions recorded (`0` post-L2 direct emit). -/
def WindowStats.total (st : WindowStats) : Nat :=
  st.w2 + st.w3 + st.w4

/-- Total 1-to-1 lowering of a well-formed `RB64.Prog` to `FastInterp.Prog` (`P.toFI`). -/
def lowerWithStats (P : Prog) : Except LowerError (FastInterp.Prog × WindowStats) :=
  if !P.wf then .error .badProg
  else .ok (P.toFI, {})

/-- Total 1-to-1 lowering of a well-formed `RB64.Prog` to `FastInterp.Prog`. -/
def lower (P : Prog) : Except LowerError FastInterp.Prog :=
  (lowerWithStats P).map Prod.fst

/-- Parallel-signature alias for `lowerWithStats` (O(N) `Prog.toFI`, zero window scan). -/
def lowerParWithStats (P : Prog) (_workers : Nat := 24) (_threshold : Nat := 16) :
    Except LowerError (FastInterp.Prog × WindowStats) :=
  lowerWithStats P

/-- Parallel-signature alias for `lower` (O(N) `Prog.toFI`, zero window scan). -/
def lowerPar (P : Prog) (_workers : Nat := 24) (_threshold : Nat := 16) :
    Except LowerError FastInterp.Prog :=
  lower P

end LeanQbe.T.FastInterp.RB64
