module

public import LeanQbe.T.IL

/-!
# WebAssembly 1.0/2.0 Core Integer AST (`LeanQbe.T.Wasm.Ast`)

Defines the target-independent core integer WebAssembly syntax for verified sandbox lowering:
* Value and signature types (`WValTy`, `WFuncTy`, `WBlockTy`), supporting `i32`/`i64` scalars and
  multi-value block/function signatures.
* Core integer operations: unary (`eqz`, `clz`, `ctz`, `popcnt`, `extend{8,16,32}_s`), binary
  (`add`, `sub`, `mul`, `div_{u,s}`, `rem_{u,s}`, `and`, `or`, `xor`, `shl`, `shr_{u,s}`,
  `rot{l,r}`), relational (`eq`, `ne`, `{lt,gt,le,ge}_{s,u}`), conversions (`wrap_i64`,
  `extend_i32_{s,u}`), and parametric (`drop`, `select`).
* Locals, immutable globals, linear memory (`{i32,i64}.{load,store}*` with static `offset`),
  `memory.size`/`memory.grow`, structured control (`block`, `loop`, `if_`, `br`, `br_if`,
  `br_table`, `return_`, `unreachable`, `nop`), and direct function `call`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option compiler.extract_closed false

public section

namespace LeanQbe.T.Wasm

@[expose] def decEqByKey {α κ : Type} [DecidableEq κ] (key : α → κ)
    (inv : ∀ a b, key a = key b → a = b) : DecidableEq α := fun a b =>
  if h : key a = key b then isTrue (inv a b h) else isFalse fun e => h (congrArg key e)

set_option genCtorIdx true in
/-- Core integer WebAssembly scalar value type (`i32` or `i64`). -/
inductive WValTy where | i32 | i64 deriving DecidableEq, Inhabited

/-- Lower a WebAssembly value type to its `LeanQbe.T.Ty` representation. -/
@[expose, reducible] def WValTy.toTy (t : WValTy) : Ty :=
  WValTy.casesOn (motive := fun _ => Ty) t T.i32 T.i64
/-- Bit width of a `WValTy` (`32` or `64`). -/
@[expose, reducible] def WValTy.bitWidth (t : WValTy) : Nat :=
  WValTy.casesOn (motive := fun _ => Nat) t 32 64
/-- Byte size of a scalar `WValTy` (`4` or `8`). -/
@[expose, reducible] def WValTy.bytes (t : WValTy) : Nat :=
  WValTy.casesOn (motive := fun _ => Nat) t 4 8
/-- Default zero `Arg V t.toTy` for trap/error padding returns. -/
@[expose] def WValTy.zeroArg {V : Ty → Type} : (t : WValTy) → Arg V t.toTy
  | .i32 => .imm 0#32 | .i64 => .imm 0#64

/-- WebAssembly function signature (`params -> results`). -/
structure WFuncTy where
  params : List WValTy := []
  results : List WValTy := []
  deriving Inhabited
instance : DecidableEq WFuncTy := decEqByKey (fun f => (f.params, f.results)) fun a b h => by
  cases a; cases b; cases (Prod.mk.inj h).1; cases (Prod.mk.inj h).2; rfl

/-- Structured block type annotation (Wasm 1.0 empty/single value or Wasm 2.0 type index /
inline multi-value signature). -/
inductive WBlockTy where
  | empty | val (t : WValTy) | func (typeIdx : Nat) | inline (ft : WFuncTy)
  deriving Inhabited
@[expose] def WBlockTy.toKey (b : WBlockTy) : Option (WValTy ⊕ Nat ⊕ WFuncTy) :=
  WBlockTy.casesOn (motive := fun _ => Option (WValTy ⊕ Nat ⊕ WFuncTy)) b
    none (fun t => some (.inl t)) (fun i => some (.inr (.inl i))) (fun f => some (.inr (.inr f)))
instance : DecidableEq WBlockTy := decEqByKey WBlockTy.toKey fun a b h => by
  cases a <;> cases b <;> first | rfl | (cases h <;> rfl)

/-- Resolve a `WBlockTy` against a module's type section `types`. -/
@[expose] def WBlockTy.resolve (types : List WFuncTy) (b : WBlockTy) : Option WFuncTy :=
  WBlockTy.casesOn (motive := fun _ => Option WFuncTy) b
    (some ⟨[], []⟩) (fun t => some ⟨[], [t]⟩) (fun idx => types[idx]?) some

/-- Linear memory access width (`1`, `2`, `4`, or `8` bytes). -/
inductive WMemWidth where | w8 | w16 | w32 | w64 deriving Inhabited
@[expose] def WMemWidth.tag (w : WMemWidth) : Nat :=
  WMemWidth.casesOn (motive := fun _ => Nat) w 0 1 2 3
instance : DecidableEq WMemWidth := decEqByKey WMemWidth.tag fun a b h => by
  have inv : ∀ x : WMemWidth, ([.w8, .w16, .w32, .w64][x.tag]?).getD .w64 = x :=
    fun x => by cases x <;> rfl
  rw [← inv a, ← inv b, h]

/-- Access byte count of `WMemWidth`. -/
@[expose, reducible] def WMemWidth.bytes (w : WMemWidth) : Nat :=
  WMemWidth.casesOn (motive := fun _ => Nat) w 1 2 4 8
/-- Access bit width of `WMemWidth`. -/
@[expose, reducible] def WMemWidth.bits (w : WMemWidth) : Nat :=
  WMemWidth.casesOn (motive := fun _ => Nat) w 8 16 32 64
/-- `LeanQbe.T.Ty` corresponding to `WMemWidth`. -/
@[expose, reducible] def WMemWidth.memTy (w : WMemWidth) : Ty :=
  WMemWidth.casesOn (motive := fun _ => Ty) w T.i8 T.i16 T.i32 T.i64

/-- Static WebAssembly memory immediate (`offset` added unsigned in 64-bit effective address, plus
alignment hint `align`). -/
structure WMemArg where
  offset : UInt32 := 0
  align : Nat := 0
  deriving Inhabited

instance : DecidableEq WMemArg := decEqByKey (fun a => (a.offset, a.align)) fun a b h => by
  cases a; cases b; cases (Prod.mk.inj h).1; cases (Prod.mk.inj h).2; rfl

/-- Core integer unary operators (`eqz` has separate fixed `i32` output type). -/
inductive WUnOp where | clz | ctz | popcnt | extend8_s | extend16_s | extend32_s deriving Inhabited
@[expose] def WUnOp.tag (op : WUnOp) : Nat :=
  WUnOp.casesOn (motive := fun _ => Nat) op 0 1 2 3 4 5
instance : DecidableEq WUnOp := decEqByKey WUnOp.tag fun a b h => by
  have inv : ∀ x : WUnOp,
      ([.clz, .ctz, .popcnt, .extend8_s, .extend16_s, .extend32_s][x.tag]?).getD .extend32_s = x :=
    fun x => by cases x <;> rfl
  rw [← inv a, ← inv b, h]

/-- Core integer binary arithmetic, division/remainder, bitwise, shift, and rotate operators. -/
inductive WBinOp where
  | add | sub | mul | div_u | div_s | rem_u | rem_s | and | or | xor | shl | shr_u | shr_s
  | rotl | rotr
  deriving Inhabited
@[expose] def WBinOp.tag (op : WBinOp) : Nat :=
  WBinOp.casesOn (motive := fun _ => Nat) op 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14
instance : DecidableEq WBinOp := decEqByKey WBinOp.tag fun a b h => by
  have inv : ∀ x : WBinOp, ([.add, .sub, .mul, .div_u, .div_s, .rem_u, .rem_s, .and, .or, .xor,
      .shl, .shr_u, .shr_s, .rotl, .rotr][x.tag]?).getD .rotr = x := fun x => by cases x <;> rfl
  rw [← inv a, ← inv b, h]

/-- Core integer relational operators (`[w, w] -> [i32]`). -/
inductive WRelOp where
  | eq | ne | lt_s | lt_u | gt_s | gt_u | le_s | le_u | ge_s | ge_u
  deriving Inhabited
@[expose] def WRelOp.tag (op : WRelOp) : Nat :=
  WRelOp.casesOn (motive := fun _ => Nat) op 0 1 2 3 4 5 6 7 8 9
instance : DecidableEq WRelOp := decEqByKey WRelOp.tag fun a b h => by
  have inv : ∀ x : WRelOp,
      ([.eq, .ne, .lt_s, .lt_u, .gt_s, .gt_u, .le_s, .le_u, .ge_s, .ge_u][x.tag]?).getD .ge_u = x :=
    fun x => by cases x <;> rfl
  rw [← inv a, ← inv b, h]

set_option genSizeOf true in
set_option genSizeOfSpec false in
set_option genCtorIdx true in
/-- Core integer WebAssembly 1.0/2.0 instruction AST with structured control trees. -/
inductive WInstr where
  | unreachable | nop
  | block (bt : WBlockTy) (body : List WInstr)
  | loop (bt : WBlockTy) (body : List WInstr)
  | if_ (bt : WBlockTy) (thenBody : List WInstr) (elseBody : List WInstr)
  | br (depth : Nat) | br_if (depth : Nat)
  | br_table (targets : List Nat) (defaultTarget : Nat)
  | return_ | call (fnIdx : Nat) | drop | select
  | local_get (idx : Nat) | local_set (idx : Nat) | local_tee (idx : Nat) | global_get (idx : Nat)
  | load (resTy : WValTy) (width : WMemWidth) (signed : Bool) (arg : WMemArg)
  | store (srcTy : WValTy) (width : WMemWidth) (arg : WMemArg)
  | aux_load (resTy : WValTy) (arg : WMemArg := {})
  | aux_store (srcTy : WValTy) (arg : WMemArg := {})
  | memory_size | memory_grow | memory_copy | memory_fill
  | i32_const (v : BitVec 32) | i64_const (v : BitVec 64) | eqz (w : WValTy)
  | unop (w : WValTy) (op : WUnOp) | binop (w : WValTy) (op : WBinOp)
  | relop (w : WValTy) (op : WRelOp)
  | wrap_i64 | extend_i32_s | extend_i32_u
  deriving Inhabited

private theorem WInstr_sizeOf_2_eq : ∀ xs : List WInstr, WInstr._sizeOf_2 xs = sizeOf xs
  | [] => rfl
  | x :: xs => by
    change 1 + sizeOf x + WInstr._sizeOf_2 xs = 1 + sizeOf x + sizeOf xs
    rw [WInstr_sizeOf_2_eq xs]

@[simp] theorem WInstr.block.sizeOf_spec (bt : WBlockTy) (body : List WInstr) :
    sizeOf (WInstr.block bt body) = 1 + sizeOf bt + sizeOf body :=
  congrArg (1 + 0 + ·) (WInstr_sizeOf_2_eq body)
@[simp] theorem WInstr.loop.sizeOf_spec (bt : WBlockTy) (body : List WInstr) :
    sizeOf (WInstr.loop bt body) = 1 + sizeOf bt + sizeOf body :=
  congrArg (1 + 0 + ·) (WInstr_sizeOf_2_eq body)
@[simp] theorem WInstr.if_.sizeOf_spec (bt : WBlockTy) (t e : List WInstr) :
    sizeOf (WInstr.if_ bt t e) = 1 + sizeOf bt + sizeOf t + sizeOf e := by
  change 1 + 0 + WInstr._sizeOf_2 t + WInstr._sizeOf_2 e = 1 + 0 + sizeOf t + sizeOf e
  rw [WInstr_sizeOf_2_eq, WInstr_sizeOf_2_eq]

/-- Immutable global variable declaration. -/
structure WGlobalDecl where
  ty : WValTy
  mut_ : Bool := false
  init : BitVec 64 := 0#64
  deriving Inhabited

instance : DecidableEq WGlobalDecl := decEqByKey (fun g => (g.ty, g.mut_, g.init)) fun a b h => by
  cases a; cases b; cases (Prod.mk.inj h).1
  cases (Prod.mk.inj (Prod.mk.inj h).2).1; cases (Prod.mk.inj (Prod.mk.inj h).2).2; rfl

/-- Linear memory section metadata. -/
structure WMemSpec where
  initPages : Nat := 1
  maxPages : Option Nat := none
  deriving Inhabited

instance : DecidableEq WMemSpec := decEqByKey (fun m => (m.initPages, m.maxPages)) fun a b h => by
  cases a; cases b; cases (Prod.mk.inj h).1; cases (Prod.mk.inj h).2; rfl

/-- Effective page cap for `memory.grow`, clamped to the Wasm32 65536-page (4 GiB) limit. -/
@[expose, reducible] def WMemSpec.effectiveMaxPages (spec : WMemSpec) : Nat :=
  Nat.min (spec.maxPages.getD 65536) 65536
/-- Effective byte cap (`effectiveMaxPages * 65536`) as a 64-bit value (`≤ 2^32`). -/
@[expose, reducible] def WMemSpec.maxBytes (spec : WMemSpec) : BitVec 64 :=
  BitVec.ofNat 64 (spec.effectiveMaxPages * 65536)

/-- Core WebAssembly function definition. -/
structure WFunc where
  name : Sym
  typeIdx : Nat
  locals : List WValTy := []
  body : List WInstr := []
  deriving Inhabited

/-- Active linear-memory data segment from WebAssembly Section 11 (`memory 0`). -/
structure WDataSeg where
  offset : BitVec 32 := 0#32
  data : ByteArray := ByteArray.empty
  deriving Inhabited

/-- Core WebAssembly module (`types`, `funcs`, optional `memory`, immutable `globals`, optional
active `dataSegs`, and optional isolated auxiliary runtime region `auxBytes` + `auxInits`). -/
structure WModule where
  types : List WFuncTy := []
  funcs : List WFunc := []
  memory : Option WMemSpec := some {}
  globals : List WGlobalDecl := []
  dataSegs : List WDataSeg := []
  auxBytes : Nat := 0
  auxInits : List (UInt32 × WValTy × BitVec 64) := []
  deriving Inhabited

namespace WInstr
/-- Shorthand constructors for readable WebAssembly guest kernels. -/
abbrev i32_add : WInstr := .binop .i32 .add
abbrev i32_sub : WInstr := .binop .i32 .sub
abbrev i32_le_s : WInstr := .relop .i32 .le_s
abbrev i64_add : WInstr := .binop .i64 .add
end WInstr

end LeanQbe.T.Wasm
