/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.UpstreamWp
public import LeanQbe.T.IL
public import LeanQbe.T.Module

/-!
# Verified AeneasBelt `MiniRust` → `LeanQbe.T` Compiler (`MiniRustSpec.Compile`)

Compiles verbatim AeneasBelt `MiniRust.Function` / `MiniRust.Program` (`Upstream.All`,
targeting `X86_64` LP64 layout) into `LeanQbe.T.Fn` / `LeanQbe.T.Module`:

- **Scalar Type Classification (`STy`)**: maps `IntType` (1/2/4/8-byte signed/unsigned),
  `Bool`, thin `Ptr`, `MiniRust.unitTy`, and `PatternedPrim` wrappers to flat `LeanQbe.T.Ty`
  registers.
- **SSA Local Promotion**: non-address-taken `BasicMem` stack locals (`StorageLive`/`StorageDead`)
  are promoted to `Expr.group` block parameters (`SEnv V locals`). Note: `CompileWf` proves
  `Fn.Wf` for the full lowering (including pointer dereferences and direct `Call`), while
  semantic equivalence & QBE refinement (`BasicMemBridge`) currently cover the `PureLocalScalarFn`
  (`CoreFnOk`) promoted-local scalar fragment.
- **Control Flow & `panic=abort`**: `Goto`, integer `Switch`, `Return`, `Unreachable` (`.hlt`),
  `Intrinsic .Abort` (`.exit "mr_abort" ()`), `Intrinsic .Assume` (`jnz _ _ hlt`), and
  direct `Call` lower to a single `Expr.group` over all basic blocks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Arg Tup Sym CmpOp OpCode op1 op2 i8 i16 i32 i64)

@[expose] public section

/-- Alias for `LeanQbe.T.Ty` to avoid shadowing `MiniRust.Ty`. -/
abbrev QTy := LeanQbe.T.Ty

/-- Convert an `IntType` value (in mathematical `Int`) to its `BitVec (size.raw * 8)`. -/
def intToBitVec (it : IntType) (x : Int) : BitVec (it.size.raw * 8) :=
  let m : Int := Int.ofNat (2 ^ (it.size.raw * 8))
  BitVec.ofNat (it.size.raw * 8) (Int.emod x m).toNat

/-- Abort exit symbol emitted by `Terminator.Intrinsic .Abort`. -/
def mrSpecAbortSym : Sym := "mr_abort"

/-- Default symbol naming for `MiniRust.FnName`. -/
def defaultFnSym (nm : FnName) : Sym := s!"mr_fn_{nm.raw.raw}"

/-! ## 1. Scalar Type Classification (`STy`) & Flat `LeanQbe.T` Register Layout -/

/-- Proof witness that 1 byte (`u8`/`i8`) is a supported scalar integer size. -/
abbrev validSize1 :
    u8IntTy.size.raw = 1 ∨ u8IntTy.size.raw = 2 ∨
    u8IntTy.size.raw = 4 ∨ u8IntTy.size.raw = 8 :=
  Or.inl rfl

/-- Proof witness that 8 bytes (`u64`/`i64`) is a supported scalar integer size. -/
abbrev validSize8 :
    u64IntTy.size.raw = 1 ∨ u64IntTy.size.raw = 2 ∨
    u64IntTy.size.raw = 4 ∨ u64IntTy.size.raw = 8 :=
  Or.inr (Or.inr (Or.inr rfl))

/-- Scalar MiniRust types supported in the compiled 64-bit subset. -/
inductive STy where
  | unit
  | bool
  | int (it : IntType) (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
  | ptr
  deriving DecidableEq, Repr

/-- Shorthand `STy` for 8-bit unsigned integer (`u8`). -/
abbrev STy.u8 : STy := .int u8IntTy validSize1

/-- Shorthand `STy` for 64-bit unsigned integer (`u64`). -/
abbrev STy.u64 : STy := .int u64IntTy validSize8

namespace STy

/-- Classify a `MiniRust.Ty` into a compiled scalar `STy`
(requiring exact `MiniRust.unitTy` zero-sized layout for `.unit`). -/
def ofTy : Ty → Option STy
  | .Int it =>
      if h1 : it.size.raw = 1 then some (.int it (Or.inl h1))
      else if h2 : it.size.raw = 2 then some (.int it (Or.inr (Or.inl h2)))
      else if h4 : it.size.raw = 4 then some (.int it (Or.inr (Or.inr (Or.inl h4))))
      else if h8 : it.size.raw = 8 then some (.int it (Or.inr (Or.inr (Or.inr h8))))
      else none
  | .Bool => some .bool
  | .Ptr p => if p.metaKind == .None then some .ptr else none
  | .PatternedPrim inner _ => ofTy inner
  | .Tuple [] head none =>
      if head == ⟨Size.ZERO, Align.ONE, none⟩ then some .unit else none
  | _ => none

/-- Flat `LeanQbe.T.Ty` register list for an `STy`. -/
@[reducible] def flatTys : STy → List QTy
  | .unit => []
  | .bool => [.bool]
  | .int it _ => [.bits (it.size.raw * 8)]
  | .ptr => [i64]

end STy

/-- Flat `LeanQbe.T.Ty` signature for a list of `STy`s. -/
@[reducible] def flatTysList : List STy → List QTy
  | [] => []
  | a :: as => a.flatTys ++ flatTysList as

/-! ## 2. PHOAS Scalar Values (`SVal`) & Local Environments (`SEnv`) -/

/-- A PHOAS operand holding a scalar `STy` value. -/
inductive SVal (V : QTy → Type) : STy → Type where
  | unit : SVal V .unit
  | bool (a : Arg V .bool) : SVal V .bool
  | int {it : IntType}
      (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
      (a : Arg V (.bits (it.size.raw * 8))) : SVal V (.int it hsz)
  | ptr (a : Arg V i64) : SVal V .ptr

namespace SVal

def default {V : QTy → Type} : (s : STy) → SVal V s
  | .unit => .unit
  | .bool => .bool (.imm false)
  | .int it hsz => .int hsz (.imm (BitVec.ofNat (it.size.raw * 8) 0))
  | .ptr => .ptr (.imm 0#64)

def toTup {V : QTy → Type} : {s : STy} → SVal V s → Tup (Arg V) s.flatTys
  | .unit, .unit => ()
  | .bool, .bool a => (a, ())
  | .int _ _, .int _ a => (a, ())
  | .ptr, .ptr a => (a, ())

def ofTup {V : QTy → Type} : {s : STy} → Tup V s.flatTys → SVal V s
  | .unit, () => .unit
  | .bool, (v, ()) => .bool (.var v)
  | .int _ hsz, (v, ()) => .int hsz (.var v)
  | .ptr, (v, ()) => .ptr (.var v)

end SVal

/-- Append two `Tup`s. -/
def tupAppend {F : QTy → Type} : {as bs : List QTy} → Tup F as → Tup F bs → Tup F (as ++ bs)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, tupAppend xs ys)

/-- Split a `Tup` at `as`. -/
def tupSplit {F : QTy → Type} : (as : List QTy) → {bs : List QTy} →
    Tup F (as ++ bs) → Tup F as × Tup F bs
  | [], _, ys => ((), ys)
  | _ :: as, _, (x, rest) =>
      let (xs, ys) := tupSplit as rest
      ((x, xs), ys)

/-- Local variable register environment indexed by `List STy`. -/
abbrev SEnv (V : QTy → Type) : List STy → Type
  | [] => PUnit
  | s :: rest => SVal V s × SEnv V rest

namespace SEnv

def default {V : QTy → Type} : (locals : List STy) → SEnv V locals
  | [] => ()
  | s :: rest => (SVal.default s, default rest)

def toTup {V : QTy → Type} : {locals : List STy} → SEnv V locals → Tup (Arg V) (flatTysList locals)
  | [], () => ()
  | _ :: _, (sv, env) => tupAppend sv.toTup (toTup env)

def ofTup {V : QTy → Type} : (locals : List STy) → Tup V (flatTysList locals) → SEnv V locals
  | [], () => ()
  | s :: rest, xs =>
      let (hd, tl) := tupSplit s.flatTys xs
      (SVal.ofTup hd, ofTup rest tl)

def get {V : QTy → Type} : {locals : List STy} → SEnv V locals → (i : Nat) →
    Option ((s : STy) × SVal V s)
  | [], _, _ => none
  | s :: _, (sv, _), 0 => some ⟨s, sv⟩
  | _ :: _, (_, env), i + 1 => get env i

def set {V : QTy → Type} : {locals : List STy} → SEnv V locals → (i : Nat) →
    {s : STy} → SVal V s → SEnv V locals
  | [], (), _, _, _ => ()
  | s' :: _, (sv, env), 0, s, v =>
      if h : s = s' then (h ▸ v, env) else (sv, env)
  | _ :: _, (sv, env), i + 1, _, v => (sv, set env i v)

end SEnv

/-! ## 3. Parsed Function Metadata (`ParsedFn`, `FnSigEnv`) -/

/-- Compiled function signature (`argTys`, `retTy`). -/
structure FnSig where
  sym : Sym
  argTys : List STy
  retTy : STy
  deriving DecidableEq, Repr

/-- Lookup table of compiled function signatures in a program. -/
abbrev FnSigEnv := List (FnName × FnSig)

def FnSigEnv.lookup (env : FnSigEnv) (nm : FnName) : Option FnSig :=
  (env.find? (fun (k, _) => k == nm)).map Prod.snd

/-- Static local index lookup in an ordered `List (LocalName × STy)`. -/
def findLocalIdx (locs : List (LocalName × STy)) (nm : LocalName) : Option (Nat × STy) :=
  let rec go (i : Nat) : List (LocalName × STy) → Option (Nat × STy)
    | [] => none
    | (k, s) :: rest => if k == nm then some (i, s) else go (i + 1) rest
  go 0 locs

/-- Static basic-block index lookup in an ordered `List (BbName × BasicBlock)`. -/
def findBbIdx (bbs : List (BbName × BasicBlock)) (nm : BbName) : Option Nat :=
  let rec go (i : Nat) : List (BbName × BasicBlock) → Option Nat
    | [] => none
    | (k, _) :: rest => if k == nm then some i else go (i + 1) rest
  go 0 bbs

/-- Parsed scalar-local `MiniRust.Function` ready for QBE codegen. -/
structure ParsedFn where
  sym : Sym
  fn : Function
  localEntries : List (LocalName × STy)
  argIdxs : List (Nat × STy)
  retIdx : Nat
  retSTy : STy
  bbEntries : List (BbName × BasicBlock)
  startBbIdx : Nat

def ParsedFn.localSTys (pf : ParsedFn) : List STy :=
  pf.localEntries.map Prod.snd

def ParsedFn.argSTys (pf : ParsedFn) : List STy :=
  pf.argIdxs.map Prod.snd

/-- Parse a `MiniRust.Function` into `ParsedFn` (checks all locals are scalar `STy`,
`ret` and `args` exist, and `start` block exists). -/
def parseFn (sym : Sym) (fn : Function) : Option ParsedFn := do
  let localEntries ← fn.locals.entries.mapM fun (nm, ty) => do
    let s ← STy.ofTy ty
    some (nm, s)
  let argIdxs ← fn.args.mapM fun nm => findLocalIdx localEntries nm
  let (retIdx, retSTy) ← findLocalIdx localEntries fn.ret
  let bbEntries := fn.blocks.entries
  let startBbIdx ← findBbIdx bbEntries fn.start
  some {
    sym := sym
    fn := fn
    localEntries := localEntries
    argIdxs := argIdxs
    retIdx := retIdx
    retSTy := retSTy
    bbEntries := bbEntries
    startBbIdx := startBbIdx
  }

/-! ## 4. QBE Codegen Helpers (`letOp1`, `letOp2`, Repeat-Signature Labels) -/

def letOp1 {V : QTy → Type} {L : List QTy → Type} {t u : QTy} {rs : List QTy}
    (c : OpCode [t] [u]) (a : Arg V t) (k : V u → LeanQbe.T.Expr V L rs) :
    LeanQbe.T.Expr V L rs :=
  .let_ (op1 c a) fun (r, ()) => k r

def letOp2 {V : QTy → Type} {L : List QTy → Type} {t u w : QTy} {rs : List QTy}
    (c : OpCode [t, u] [w]) (a : Arg V t) (b : Arg V u) (k : V w → LeanQbe.T.Expr V L rs) :
    LeanQbe.T.Expr V L rs :=
  .let_ (op2 c a b) fun (r, ()) => k r

/-- Repeat a block parameter signature `n` times for `Expr.group`. -/
@[reducible] def repSig (ts : List QTy) : Nat → List (List QTy)
  | 0 => []
  | n + 1 => ts :: repSig ts n

/-- Lookup the `idx`-th label in a repeat-signature `Tup L (repSig ts n)`. -/
def lookupRepLabel {L : List QTy → Type} {ts : List QTy} :
    {n : Nat} → Tup L (repSig ts n) → Nat → Option (L ts)
  | 0, (), _ => none
  | _ + 1, (l, _), 0 => some l
  | _ + 1, (_, ls), i + 1 => lookupRepLabel ls i

/-! ## 5. Operator, Place, Value, Statement & Terminator Codegen -/

/-- Emit a QBE unary integer op (`Neg` or `BitNot`). -/
def emitIntUnOp {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (op : IntUnOp) {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    (a : Arg V (.bits (it.size.raw * 8)))
    (k : SVal V (.int it hsz) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match op with
  | .Neg => letOp1 (.neg (.bits (it.size.raw * 8))) a fun r => k (.int hsz (.var r))
  | .BitNot => letOp1 (.not (.bits (it.size.raw * 8))) a fun r => k (.int hsz (.var r))
  | .CountOnes => .hlt

/-- Emit a QBE binary integer op (`Add`/`Sub`/`Mul`/`Div`/`Rem`/`Shl`/`Shr`/`Bit*`). -/
def emitIntBinOp {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (op : IntBinOp) {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    (a b : Arg V (.bits (it.size.raw * 8)))
    (k : SVal V (.int it hsz) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  let w := it.size.raw * 8
  let t : QTy := .bits w
  match op with
  | .Add | .AddUnchecked => letOp2 (.add t) a b fun r => k (.int hsz (.var r))
  | .Sub | .SubUnchecked => letOp2 (.sub t) a b fun r => k (.int hsz (.var r))
  | .Mul | .MulUnchecked => letOp2 (.mul t) a b fun r => k (.int hsz (.var r))
  | .Div | .DivExact =>
      match it.signed with
      | .Unsigned => letOp2 (.udiv w) a b fun r => k (.int hsz (.var r))
      | .Signed => letOp2 (.sdiv w) a b fun r => k (.int hsz (.var r))
  | .Rem =>
      match it.signed with
      | .Unsigned => letOp2 (.urem w) a b fun r => k (.int hsz (.var r))
      | .Signed => letOp2 (.srem w) a b fun r => k (.int hsz (.var r))
  | .Shl | .ShlUnchecked => letOp2 (.shl t) a b fun r => k (.int hsz (.var r))
  | .Shr | .ShrUnchecked =>
      match it.signed with
      | .Unsigned => letOp2 (.lshr t) a b fun r => k (.int hsz (.var r))
      | .Signed => letOp2 (.ashr t) a b fun r => k (.int hsz (.var r))
  | .BitAnd => letOp2 (.and t) a b fun r => k (.int hsz (.var r))
  | .BitOr => letOp2 (.or t) a b fun r => k (.int hsz (.var r))
  | .BitXor => letOp2 (.xor t) a b fun r => k (.int hsz (.var r))

/-- Map boolean `RelOp` + `Signedness` to `LeanQbe.T.CmpOp` (`none` for 3-way `.Cmp`). -/
def relOpToCmpOp? (op : RelOp) (s : Signedness) : Option CmpOp :=
  match op, s with
  | .Eq, _ => some .eq
  | .Ne, _ => some .ne
  | .Lt, .Unsigned => some .ult
  | .Le, .Unsigned => some .ule
  | .Gt, .Unsigned => some .ugt
  | .Ge, .Unsigned => some .uge
  | .Lt, .Signed => some .slt
  | .Le, .Signed => some .sle
  | .Gt, .Signed => some .sgt
  | .Ge, .Signed => some .sge
  | .Cmp, _ => none

/-- Emit an integer-to-integer width conversion (`zext` / `sext` / `trunc` / `copy`). -/
def emitIntCast {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    {src dst : IntType}
    (_hsrc : src.size.raw = 1 ∨ src.size.raw = 2 ∨ src.size.raw = 4 ∨ src.size.raw = 8)
    (hdst : dst.size.raw = 1 ∨ dst.size.raw = 2 ∨ dst.size.raw = 4 ∨ dst.size.raw = 8)
    (a : Arg V (.bits (src.size.raw * 8)))
    (k : SVal V (.int dst hdst) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  let sw := src.size.raw * 8
  let dw := dst.size.raw * 8
  if h : sw = dw then
    let a' : Arg V (.bits dw) := h ▸ a
    k (.int hdst a')
  else if sw < dw then
    match src.signed with
    | .Unsigned => letOp1 (.zext sw dw) a fun r => k (.int hdst (.var r))
    | .Signed => letOp1 (.sext sw dw) a fun r => k (.int hdst (.var r))
  else
    letOp1 (.trunc sw dw) a fun r => k (.int hdst (.var r))

/-- Emit a scalar memory load at address `addr` for `s : STy`. -/
def emitLoadScalar {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (s : STy) (addr : Arg V i64)
    (k : SVal V s → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match s with
  | .unit => k .unit
  | .bool =>
      .load i8 addr fun b =>
        letOp2 (.cmp .ne i8) (.var b) (.imm 0#8) fun r => k (.bool (.var r))
  | .int it hsz =>
      .load (.bits (it.size.raw * 8)) addr fun v => k (.int hsz (.var v))
  | .ptr =>
      .load i64 addr fun p => k (.ptr (.var p))

/-- Emit a scalar memory store at address `addr` for `sv : SVal V s`. -/
def emitStoreScalar {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    {s : STy} (sv : SVal V s) (addr : Arg V i64)
    (k : LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match s, sv with
  | .unit, .unit => k
  | .bool, .bool b =>
      letOp1 (.ofBool 8) b fun bv => .store (t := i8) (.var bv) addr k
  | .int it _, .int _ v =>
      .store (t := .bits (it.size.raw * 8)) v addr k
  | .ptr, .ptr p =>
      .store (t := i64) p addr k

/-- Compile a unary operator on an already-evaluated `SVal` (clean 1-level dispatch). -/
def compileUnOpVal {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (op : UnOp) {s : STy} (av : SVal V s)
    (k : (s' : STy) → SVal V s' → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match op with
  | .Int iop =>
      match av with
      | .int (it := it) hsz a =>
          emitIntUnOp iop hsz a fun rv => k (.int it hsz) rv
      | _ => .hlt
  | .Cast (.IntToInt dst) =>
      match av with
      | .int hsrc a =>
          match STy.ofTy (.Int dst) with
          | some (.int dst' hdst) =>
              emitIntCast hsrc hdst a fun rv => k (.int dst' hdst) rv
          | _ => .hlt
      | _ => .hlt
  | .Cast (.Transmute (.Int dst)) =>
      match av with
      | .bool b =>
          if h1 : dst.size.raw = 1 then
            let hdst : dst.size.raw = 1 ∨ dst.size.raw = 2 ∨
              dst.size.raw = 4 ∨ dst.size.raw = 8 := Or.inl h1
            letOp1 (.ofBool (dst.size.raw * 8)) b fun r =>
              k (.int dst hdst) (.int hdst (.var r))
          else .hlt
      | _ => .hlt
  | _ => .hlt

/-- Compile a binary operator on already-evaluated `SVal`s (clean 1-level dispatch). -/
def compileBinOpVal {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (op : BinOp) {ls rs' : STy} (lv : SVal V ls) (rv : SVal V rs')
    (k : (s : STy) → SVal V s → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match op with
  | .Int iop =>
      match lv, rv with
      | .int (it := it1) h1 la, .int (it := it2) _ ra =>
          if h : it2 = it1 then
            emitIntBinOp iop h1 la (h ▸ ra) fun resv => k (.int it1 h1) resv
          else .hlt
      | _, _ => .hlt
  | .Rel rop =>
      match lv, rv with
      | .int (it := it1) _ la, .int (it := it2) _ ra =>
          if h : it2 = it1 then
            match relOpToCmpOp? rop it1.signed with
            | some cop =>
                letOp2 (.cmp cop (.bits (it1.size.raw * 8)))
                  la (h ▸ ra) fun r => k .bool (.bool (.var r))
            | none => .hlt
          else .hlt
      | .ptr la, .ptr ra =>
          match relOpToCmpOp? rop .Unsigned with
          | some cop =>
              letOp2 (.cmp cop i64) la ra fun r => k .bool (.bool (.var r))
          | none => .hlt
      | _, _ => .hlt
  | .PtrOffset _ =>
      match lv, rv with
      | .ptr la, .int hsz ra =>
          emitIntCast hsz (dst := u64IntTy) validSize8 ra
            fun (.int _ off64) =>
              letOp2 (.add i64) la off64 fun r => k .ptr (.ptr (.var r))
      | _, _ => .hlt
  | _ => .hlt

/-- Fuel-bounded compiler for `PlaceExpr` (pointer address + pointee `Ty`) and `ValueExpr`. -/
def compileExprAux {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (pf : ParsedFn) (env : SEnv V pf.localSTys) :
    Nat → Sum PlaceExpr ValueExpr →
    (Sum (Arg V i64 × Ty) ((s : STy) × SVal V s) → LeanQbe.T.Expr V L rs) →
    LeanQbe.T.Expr V L rs
  | 0, _, _ => .hlt
  | fuel + 1, .inl pe, k =>
      match pe with
      | .Deref ptrExpr ty =>
          compileExprAux pf env fuel (.inr ptrExpr) fun res =>
            match res with
            | .inr ⟨.ptr, .ptr a⟩ => k (.inl (a, ty))
            | _ => .hlt
      | .Field root idx =>
          if idx < 0 then .hlt
          else
            compileExprAux pf env fuel (.inl root) fun res =>
              match res with
              | .inl (baseAddr, .Tuple fields _ none) =>
                  match fields[idx.toNat]? with
                  | some (off, fty) =>
                      if off.bytesNat == 0 then k (.inl (baseAddr, fty))
                      else
                        letOp2 (.add i64) baseAddr (.imm (BitVec.ofNat 64 off.bytesNat))
                          fun a' => k (.inl (.var a', fty))
                  | none => .hlt
              | _ => .hlt
      | .Index root idxExpr =>
          compileExprAux pf env fuel (.inl root) fun rRes =>
            match rRes with
            | .inl (baseAddr, .Array elem _) =>
                match elem.layout? X86_64 with
                | some (.Sized esz _) =>
                    compileExprAux pf env fuel (.inr idxExpr) fun iRes =>
                      match iRes with
                      | .inr ⟨.int it hsz, .int _ iv⟩ =>
                          if it.signed != .Unsigned then .hlt
                          else
                            emitIntCast hsz (dst := u64IntTy) validSize8 iv
                              fun (.int _ iv64) =>
                                letOp2 (.mul i64) iv64 (.imm (BitVec.ofNat 64 esz.bytesNat))
                                  fun off =>
                                    letOp2 (.add i64) baseAddr (.var off) fun a' =>
                                      k (.inl (.var a', elem))
                      | _ => .hlt
                | _ => .hlt
            | _ => .hlt
      | _ => .hlt
  | fuel + 1, .inr ve, k =>
      match ve with
      | .Constant c ty =>
          match c, STy.ofTy ty with
          | .Int i, some (.int it hsz) =>
              k (.inr ⟨.int it hsz, .int hsz (.imm (intToBitVec it i))⟩)
          | .Bool b, some .bool =>
              k (.inr ⟨.bool, .bool (.imm b)⟩)
          | .PointerWithoutProvenance addr, some .ptr =>
              k (.inr ⟨.ptr, .ptr (.imm (BitVec.ofNat 64 addr.toNat))⟩)
          | _, _ => .hlt
      | .Tuple [] ty =>
          match STy.ofTy ty with
          | some .unit => k (.inr ⟨.unit, .unit⟩)
          | _ => .hlt
      | .Load (.Local nm) =>
          match findLocalIdx pf.localEntries nm with
          | some (idx, _) =>
              match env.get idx with
              | some ⟨s, sv⟩ => k (.inr ⟨s, sv⟩)
              | none => .hlt
          | none => .hlt
      | .Load pe =>
          compileExprAux pf env fuel (.inl pe) fun res =>
            match res with
            | .inl (addr, ty) =>
                match STy.ofTy ty with
                | some s => emitLoadScalar s addr fun sv => k (.inr ⟨s, sv⟩)
                | none => .hlt
            | _ => .hlt
      | .AddrOf pe _ =>
          compileExprAux pf env fuel (.inl pe) fun res =>
            match res with
            | .inl (addr, _) => k (.inr ⟨.ptr, .ptr addr⟩)
            | _ => .hlt
      | .UnOp op arg =>
          compileExprAux pf env fuel (.inr arg) fun res =>
            match res with
            | .inr ⟨_, av⟩ => compileUnOpVal op av fun s rv => k (.inr ⟨s, rv⟩)
            | _ => .hlt
      | .BinOp op lhs rhs =>
          compileExprAux pf env fuel (.inr lhs) fun lRes =>
            compileExprAux pf env fuel (.inr rhs) fun rRes =>
              match lRes, rRes with
              | .inr ⟨_, lv⟩, .inr ⟨_, rv⟩ =>
                  compileBinOpVal op lv rv fun s resv => k (.inr ⟨s, resv⟩)
              | _, _ => .hlt
      | _ => .hlt

def compilePlaceAddr {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (pf : ParsedFn) (env : SEnv V pf.localSTys) (pe : PlaceExpr)
    (k : Arg V i64 → Ty → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  compileExprAux pf env 32 (.inl pe) fun res =>
    match res with
    | .inl (addr, ty) => k addr ty
    | _ => .hlt

def compileValue {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (pf : ParsedFn) (env : SEnv V pf.localSTys) (ve : ValueExpr)
    (k : (s : STy) → SVal V s → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  compileExprAux pf env 32 (.inr ve) fun res =>
    match res with
    | .inr ⟨s, sv⟩ => k s sv
    | _ => .hlt

/-- Compile a single `MiniRust.Statement`. -/
def compileStmt {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (pf : ParsedFn) (env : SEnv V pf.localSTys) (s : Statement)
    (k : SEnv V pf.localSTys → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match s with
  | .StorageLive _ | .StorageDead _
  | .Validate (.Local _) _ | .Deinit (.Local _) | .PlaceMention (.Local _) =>
      k env
  | .Validate _ _ | .Deinit _ | .PlaceMention _ =>
      .hlt
  | .Assign (.Local nm) rhs =>
      match findLocalIdx pf.localEntries nm with
      | some (idx, _) =>
          compileValue pf env rhs fun _ sv => k (env.set idx sv)
      | none => .hlt
  | .Assign dst rhs =>
      compilePlaceAddr pf env dst fun addr ty =>
        match STy.ofTy ty with
        | some sDst =>
            compileValue pf env rhs fun sVal sv =>
              if h : sVal = sDst then
                emitStoreScalar (h ▸ sv) addr (k env)
              else .hlt
        | none => .hlt
  | .SetDiscriminant _ _ => .hlt

/-- Compile a list of statements sequentially. -/
def compileStmts {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (pf : ParsedFn) (env : SEnv V pf.localSTys) :
    List Statement → (SEnv V pf.localSTys → LeanQbe.T.Expr V L rs) → LeanQbe.T.Expr V L rs
  | [], k => k env
  | s :: rest, k => compileStmt pf env s fun env' => compileStmts pf env' rest k

/-- Compile `Switch` case table into cascaded `jnz`. -/
def compileSwitchCases {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (pf : ParsedFn) (labels : Tup L (repSig (flatTysList pf.localSTys) pf.bbEntries.length))
    (env : SEnv V pf.localSTys)
    {it : IntType} (dv : Arg V (.bits (it.size.raw * 8)))
    (fallback : BbName) : List (Int × BbName) → LeanQbe.T.Expr V L rs
  | [] =>
      match findBbIdx pf.bbEntries fallback with
      | some idx =>
          match lookupRepLabel labels idx with
          | some lbl => .jump lbl env.toTup
          | none => .hlt
      | none => .hlt
  | (key, target) :: rest =>
      letOp2 (.cmp .eq (.bits (it.size.raw * 8))) dv (.imm (intToBitVec it key)) fun eq =>
        let hitExpr : LeanQbe.T.Expr V L rs :=
          match findBbIdx pf.bbEntries target with
          | some idx =>
              match lookupRepLabel labels idx with
              | some lbl => .jump lbl env.toTup
              | none => .hlt
          | none => .hlt
        .jnz (.var eq) hitExpr (compileSwitchCases pf labels env dv fallback rest)

/-- Compile a list of call `ArgumentExpr`s into a flat `Tup (Arg V) (flatTysList argTys)`. -/
def compileCallArgs {V : QTy → Type} {L : List QTy → Type} {rs : List QTy}
    (pf : ParsedFn) (env : SEnv V pf.localSTys) :
    (argTys : List STy) → List ArgumentExpr →
    (Tup (Arg V) (flatTysList argTys) → LeanQbe.T.Expr V L rs) →
    LeanQbe.T.Expr V L rs
  | [], [], k => k ()
  | s :: restTys, .ByValue e :: restArgs, k =>
      compileValue pf env e fun s' sv =>
        if h : s' = s then
          compileCallArgs pf env restTys restArgs fun tl =>
            k (tupAppend (h ▸ sv).toTup tl)
        else .hlt
  | s :: restTys, .InPlace pe :: restArgs, k =>
      compileValue pf env (.Load pe) fun s' sv =>
        if h : s' = s then
          compileCallArgs pf env restTys restArgs fun tl =>
            k (tupAppend (h ▸ sv).toTup tl)
        else .hlt
  | _, _, _ => .hlt

/-- Compile a `MiniRust.Terminator`. -/
def compileTerm {V : QTy → Type} {L : List QTy → Type}
    (sigs : FnSigEnv) (pf : ParsedFn)
    (labels : Tup L (repSig (flatTysList pf.localSTys) pf.bbEntries.length))
    (env : SEnv V pf.localSTys) (t : Terminator) :
    LeanQbe.T.Expr V L pf.retSTy.flatTys :=
  match t with
  | .Goto target =>
      match findBbIdx pf.bbEntries target with
      | some idx =>
          match lookupRepLabel labels idx with
          | some lbl => .jump lbl env.toTup
          | none => .hlt
      | none => .hlt
  | .Switch val cases fallback =>
      compileValue pf env val fun s sv =>
        match s, sv with
        | .int _ _, .int _ dv =>
            compileSwitchCases pf labels env dv fallback cases.entries
        | _, _ => .hlt
  | .Unreachable => .hlt
  | .Intrinsic .Abort _ _ _ =>
      .exit mrSpecAbortSym (as := []) ()
  | .Intrinsic .Assume args _ (some nb) =>
      match args with
      | [condExpr] =>
          compileValue pf env condExpr fun s sv =>
            match s, sv with
            | .bool, .bool bv =>
                match findBbIdx pf.bbEntries nb with
                | some idx =>
                    match lookupRepLabel labels idx with
                    | some lbl => .jnz bv (.jump lbl env.toTup) .hlt
                    | none => .hlt
                | none => .hlt
            | _, _ => .hlt
      | _ => .hlt
  | .Intrinsic _ _ _ _ => .hlt
  | .Call (.Constant (.FnPointer callee) _) _ args (.Local dest) (some nb) none =>
      match sigs.lookup callee, findLocalIdx pf.localEntries dest, findBbIdx pf.bbEntries nb with
      | some sig, some (destIdx, destSTy), some nbIdx =>
          if hret : sig.retTy = destSTy then
            match lookupRepLabel labels nbIdx with
            | some lbl =>
                compileCallArgs pf env sig.argTys args fun qArgs =>
                  .call sig.sym (as := flatTysList sig.argTys) (bs := sig.retTy.flatTys) qArgs
                    fun retVals =>
                      let sv : SVal V destSTy := hret ▸ SVal.ofTup retVals
                      .jump lbl (env.set destIdx sv).toTup
            | none => .hlt
          else .hlt
      | _, _, _ => .hlt
  | .Call _ _ _ _ _ _ => .hlt
  | .StartUnwind _ _ | .StopUnwind _ | .ResumeUnwind => .hlt
  | .Return =>
      match env.get pf.retIdx with
      | some ⟨s, sv⟩ =>
          if h : s = pf.retSTy then .ret (h ▸ sv).toTup else .hlt
      | none => .hlt

/-- Build the `Blocks` tuple for all basic blocks in `pf.bbEntries`. -/
def compileBlocks {V : QTy → Type} {L : List QTy → Type}
    (sigs : FnSigEnv) (pf : ParsedFn)
    (labels : Tup L (repSig (flatTysList pf.localSTys) pf.bbEntries.length)) :
    (bbs : List (BbName × BasicBlock)) →
    LeanQbe.T.Blocks V L pf.retSTy.flatTys (repSig (flatTysList pf.localSTys) bbs.length)
  | [] => .nil
  | (_, bb) :: rest =>
      .cons
        (fun xs =>
          let env := SEnv.ofTup pf.localSTys xs
          compileStmts pf env bb.statements fun env' =>
            compileTerm sigs pf labels env' bb.terminator)
        (compileBlocks sigs pf labels rest)

/-- Initialize local register environment with incoming function argument values. -/
def initArgEnv {V : QTy → Type} {locals : List STy}
    (env : SEnv V locals) :
    (argIdxs : List (Nat × STy)) →
    Tup V (flatTysList (argIdxs.map Prod.snd)) → SEnv V locals
  | [], () => env
  | (idx, s) :: rest, xs =>
      let (hd, tl) := tupSplit s.flatTys xs
      initArgEnv (env.set idx (SVal.ofTup hd)) rest tl

/-- Compile a `ParsedFn` into a PHOAS `LeanQbe.T.Func`. -/
def compileParsedBody (sigs : FnSigEnv) (pf : ParsedFn) :
    LeanQbe.T.Func (flatTysList pf.argSTys) pf.retSTy.flatTys :=
  fun _ _ args =>
    let env0 : SEnv _ pf.localSTys := initArgEnv (SEnv.default pf.localSTys) pf.argIdxs args
    .group
      (fun labels => compileBlocks sigs pf labels pf.bbEntries)
      (fun labels =>
        match lookupRepLabel labels pf.startBbIdx with
        | some lbl => .jump lbl env0.toTup
        | none => .hlt)

/-- Compile a `ParsedFn` into a `LeanQbe.T.Fn`. -/
def compileParsedFn (sigs : FnSigEnv) (pf : ParsedFn) : LeanQbe.T.Fn :=
  ⟨pf.sym, flatTysList pf.argSTys, pf.retSTy.flatTys, compileParsedBody sigs pf⟩

/-- Compile a `MiniRust.Function` into a `LeanQbe.T.Fn`. -/
def compileFunc (sigs : FnSigEnv) (sym : Sym) (fn : Function) : Option LeanQbe.T.Fn :=
  (parseFn sym fn).map (compileParsedFn sigs)

/-- Build `FnSigEnv` for all functions in a `MiniRust.Program`. -/
def buildSigEnv (symOf : FnName → Sym) (prog : Program) : Option FnSigEnv :=
  prog.functions.entries.mapM fun (nm, fn) => do
    let pf ← parseFn (symOf nm) fn
    some (nm, ⟨pf.sym, pf.argSTys, pf.retSTy⟩)

/-- Compile a `MiniRust.Program` into a `LeanQbe.T.Module`. -/
def compileProgram (prog : Program) (symOf : FnName → Sym := defaultFnSym) :
    Option LeanQbe.T.Module :=
  match buildSigEnv symOf prog with
  | none => none
  | some sigs =>
      (prog.functions.entries.mapM fun (nm, fn) => compileFunc sigs (symOf nm) fn).map
        fun fns => { fns := fns }

end

end LeanQbe.T.Frontend.MiniRustSpec
