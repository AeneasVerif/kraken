module

public import LeanQbe.T.Wasm.Ast

/-!
# WebAssembly Core Validator (`LeanQbe.T.Wasm.Validate`)

Decidable type, arity, local/global/memory-bounds, and structured control-flow validator
`validateModule : WModule → Bool` for the AST in `LeanQbe.T.Wasm.Ast`, including standard
polymorphic stack tracking after `unreachable`/`br`/`br_table`/`return_`.

Also proves `distinctNames_nodup` and `validateModule_elim` used by `LeanQbe.T.Wasm.Lower` and
`LeanQbe.T.Wasm.Safety`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

/-- Maximum supported WebAssembly function parameter count (with 2 ABI args = 6 GPRs). -/
abbrev maxWasmParams : Nat := 4

/-- Maximum supported WebAssembly function result count (with status/fuel = 4 GPRs). -/
abbrev maxWasmResults : Nat := 2

/-- Validation context for a single WebAssembly function body. -/
structure WValCtx where
  types : List WFuncTy
  fnTypes : List WFuncTy
  hasMem : Bool
  globals : List WGlobalDecl
  locals : List WValTy
  results : List WValTy
  labels : List (List WValTy)
  auxBytes : Nat := 0
  deriving Repr, Inhabited

/-- Abstract operand stack used during validation (head of `vals` is top of stack;
`none` denotes an unknown polymorphic value produced in unreachable code). -/
structure VStack where
  vals : List (Option WValTy)
  unreach : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Pop any single value from `s` (returns `none` type if `vals = []` in unreachable code). -/
@[expose] def popAny (s : VStack) : Option (Option WValTy × VStack) :=
  match s.vals with
  | t :: rest => some (t, { s with vals := rest })
  | [] => if s.unreach then some (none, s) else none

/-- Pop a value of expected type `e` from `s` (matches `none` or empty unreachable stack). -/
@[expose] def popExpect (e : WValTy) (s : VStack) : Option VStack :=
  match s.vals with
  | some t :: rest => if t == e then some { s with vals := rest } else none
  | none :: rest => some { s with vals := rest }
  | [] => if s.unreach then some s else none

/-- Unify two optional operand types for polymorphic `select` in unreachable code. -/
@[expose] def unifyValTy? : Option WValTy → Option WValTy → Option (Option WValTy)
  | none, t => some t
  | t, none => some t
  | some a, some b => if a == b then some (some a) else none

/-- Pop a reversed signature list from the top of `s` (first element popped from head). -/
@[expose] def popListRev : List WValTy → VStack → Option VStack
  | [], s => some s
  | t :: ts, s => do
    let s' ← popExpect t s
    popListRev ts s'

/-- Pop `ts` (Wasm bottom-to-top order, so `ts.getLast` is on top of `s`). -/
@[expose] def popList (ts : List WValTy) (s : VStack) : Option VStack :=
  popListRev ts.reverse s

/-- Push `ts` onto `s` (Wasm bottom-to-top order, so `ts.getLast` ends up on top). -/
@[expose] def pushList (ts : List WValTy) (s : VStack) : VStack :=
  { s with vals := (ts.map some).reverse ++ s.vals }

/-- Pop `a` and push `res`. -/
@[expose, reducible] def popPush1 (a res : WValTy) (s : VStack) : Option VStack := do
  let s1 ← popExpect a s
  some (pushList [res] s1)

/-- Pop `top` then `next` and push `res`. -/
@[expose, reducible] def pop2Push1 (top next res : WValTy) (s : VStack) : Option VStack := do
  let s1 ← popExpect top s
  let s2 ← popExpect next s1
  some (pushList [res] s2)

/-- Pop three `i32` operands from `s` (`memory.copy`/`memory.fill`). -/
@[expose, reducible] def pop3_i32 (s : VStack) : Option VStack := do
  let s1 ← popExpect .i32 s
  let s2 ← popExpect .i32 s1
  popExpect .i32 s2

/-- Check that `s` ends a block expecting exactly `expected`. -/
@[expose] def validateEnd (expected : List WValTy) (s : VStack) : Bool :=
  match popList expected s with
  | some rem => rem.vals.isEmpty
  | none => false

/-- Validate unary operator width against legal target widths (`extend32_s` only on `i64`). -/
@[expose] def validateUnOp (w : WValTy) : WUnOp → Bool
  | .clz | .ctz | .popcnt | .extend8_s | .extend16_s => true
  | .extend32_s => w == .i64

/-- Validate WebAssembly linear memory alignment (`2^align ≤ width.bytes`). -/
@[expose] def validateMemAlign (width : WMemWidth) (align : Nat) : Bool :=
  match width with
  | .w8 => align ≤ 0
  | .w16 => align ≤ 1
  | .w32 => align ≤ 2
  | .w64 => align ≤ 3

/-- Validate WebAssembly linear memory load width/signedness combination. -/
@[expose] def validateLoad (resTy : WValTy) (width : WMemWidth) (signed : Bool) : Bool :=
  (width.bits < resTy.bitWidth) || (width.bits == resTy.bitWidth && !signed)

/-- Validate WebAssembly linear memory store width against source type width. -/
@[expose] def validateStore (srcTy : WValTy) (width : WMemWidth) : Bool :=
  width.bits ≤ srcTy.bitWidth

/-- Unreachable empty stack produced by `unreachable`/`br`/`br_table`/`return_`. -/
@[expose, reducible] def unreachStack : VStack := { vals := [], unreach := true }

mutual
/-- Validate one `WInstr` against `ctx` and `s`, returning the post-instruction stack. -/
@[expose] def validateInstr (ctx : WValCtx) (s : VStack) : WInstr → Option VStack
  | .unreachable => some unreachStack
  | .nop => some s
  | .block bt body => do
    let ft ← bt.resolve ctx.types
    let sAfter ← popList ft.params s
    let ctx' := { ctx with labels := ft.results :: ctx.labels }
    let sBody0 : VStack := { vals := (ft.params.map some).reverse, unreach := false }
    let sBodyEnd ← validateSeq ctx' sBody0 body
    if validateEnd ft.results sBodyEnd then some (pushList ft.results sAfter) else none
  | .loop bt body => do
    let ft ← bt.resolve ctx.types
    let sAfter ← popList ft.params s
    let ctx' := { ctx with labels := ft.params :: ctx.labels }
    let sBody0 : VStack := { vals := (ft.params.map some).reverse, unreach := false }
    let sBodyEnd ← validateSeq ctx' sBody0 body
    if validateEnd ft.results sBodyEnd then some (pushList ft.results sAfter) else none
  | .if_ bt thenBody elseBody => do
    let ft ← bt.resolve ctx.types; let s1 ← popExpect .i32 s; let sAfter ← popList ft.params s1
    let ctx' := { ctx with labels := ft.results :: ctx.labels }
    let sBody0 : VStack := { vals := (ft.params.map some).reverse, unreach := false }
    let sThenEnd ← validateSeq ctx' sBody0 thenBody
    let sElseEnd ← validateSeq ctx' sBody0 elseBody
    if validateEnd ft.results sThenEnd && validateEnd ft.results sElseEnd then
      some (pushList ft.results sAfter)
    else none
  | .br depth => do
    let lblTys ← ctx.labels[depth]?; let _ ← popList lblTys s; some unreachStack
  | .br_if depth => do
    let lblTys ← ctx.labels[depth]?; let s1 ← popExpect .i32 s
    let s2 ← popList lblTys s1; some (pushList lblTys s2)
  | .br_table targets defaultTarget => do
    let s1 ← popExpect .i32 s; let defTys ← ctx.labels[defaultTarget]?
    if targets.all (fun t => ctx.labels[t]? == some defTys) then
      let _ ← popList defTys s1; some unreachStack
    else none
  | .return_ => do let _ ← popList ctx.results s; some unreachStack
  | .call fnIdx => do
    let ft ← ctx.fnTypes[fnIdx]?; let s1 ← popList ft.params s; some (pushList ft.results s1)
  | .drop => do let (_, s1) ← popAny s; some s1
  | .select => do
    let s1 ← popExpect .i32 s
    let (t2, s2) ← popAny s1
    let (t1, s3) ← popAny s2
    let t ← unifyValTy? t1 t2
    some { s3 with vals := t :: s3.vals }
  | .local_get idx => do let t ← ctx.locals[idx]?; some (pushList [t] s)
  | .local_set idx => do let t ← ctx.locals[idx]?; popExpect t s
  | .local_tee idx => do let t ← ctx.locals[idx]?; let s1 ← popExpect t s; some (pushList [t] s1)
  | .global_get idx => do let g ← ctx.globals[idx]?; some (pushList [g.ty] s)
  | .load resTy width signed arg =>
    if ctx.hasMem && validateLoad resTy width signed && validateMemAlign width arg.align then
      popPush1 .i32 resTy s
    else none
  | .store srcTy width arg => do
    if ctx.hasMem && validateStore srcTy width && validateMemAlign width arg.align then
      let s1 ← popExpect srcTy s; popExpect .i32 s1
    else none
  | .aux_load resTy _ =>
    if ctx.auxBytes > 0 then popPush1 .i32 resTy s else none
  | .aux_store srcTy _ => do
    if ctx.auxBytes > 0 then
      let s1 ← popExpect srcTy s; popExpect .i32 s1
    else none
  | .memory_size => if ctx.hasMem then some (pushList [.i32] s) else none
  | .memory_grow => if ctx.hasMem then popPush1 .i32 .i32 s else none
  | .memory_copy | .memory_fill => if ctx.hasMem then pop3_i32 s else none
  | .i32_const _ => some (pushList [.i32] s)
  | .i64_const _ => some (pushList [.i64] s)
  | .eqz w => popPush1 w .i32 s
  | .unop w op => if validateUnOp w op then popPush1 w w s else none
  | .binop w _ => pop2Push1 w w w s
  | .relop w _ => pop2Push1 w w .i32 s
  | .wrap_i64 => popPush1 .i64 .i32 s
  | .extend_i32_s | .extend_i32_u => popPush1 .i32 .i64 s

/-- Validate a sequence of instructions left-to-right. -/
@[expose] def validateSeq (ctx : WValCtx) (s : VStack) : List WInstr → Option VStack
  | [] => some s
  | i :: rest => do let s' ← validateInstr ctx s i; validateSeq ctx s' rest
end

/-- Check that all strings in a list are pairwise distinct. -/
@[expose] def distinctNames : List Sym → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinctNames xs

/-- Check one function signature against module type section and ABI bounds. -/
@[expose] def resolveOneFnType (types : List WFuncTy) (f : WFunc) : Option WFuncTy := do
  let ft ← types[f.typeIdx]?
  if ft.params.length ≤ maxWasmParams && ft.results.length ≤ maxWasmResults then some ft else none

/-- Auxiliary recursive resolver for function signatures across a function list. -/
@[expose] def resolveFnTypesAux (types : List WFuncTy) : List WFunc → Option (List WFuncTy)
  | [] => some []
  | f :: fs => do
    let ft ← resolveOneFnType types f; let rest ← resolveFnTypesAux types fs; some (ft :: rest)

/-- Resolved function signature table for module `m`, returning `none` if any `typeIdx` is invalid
or exceeds the verified register ABI limits. -/
@[expose] def resolveModuleFnTypes (m : WModule) : Option (List WFuncTy) :=
  resolveFnTypesAux m.types m.funcs

/-- Validate a single function `f` inside module `m` given resolved `fnTypes`. -/
@[expose] def validateFunc (m : WModule) (fnTypes : List WFuncTy) (f : WFunc) : Bool :=
  match m.types[f.typeIdx]? with
  | none => false
  | some ft =>
    let okAbi :=
      !f.name.isEmpty && ft.params.length ≤ maxWasmParams && ft.results.length ≤ maxWasmResults
    if !okAbi then false else
      let ctx : WValCtx :=
        { types := m.types, fnTypes := fnTypes, hasMem := m.memory.isSome, globals := m.globals,
          locals := ft.params ++ f.locals, results := ft.results, labels := [ft.results],
          auxBytes := m.auxBytes }
      match validateSeq ctx { vals := [], unreach := false } f.body with
      | some sEnd => validateEnd ft.results sEnd
      | none => false

/-- Validate optional linear memory section metadata. -/
@[expose] def validateMemory : Option WMemSpec → Bool
  | none => true
  | some mem =>
    mem.initPages ≤ 65536 && mem.maxPages.all (fun mx => mem.initPages ≤ mx && mx ≤ 65536)

/-- Validate active memory-0 data segments (`offset + data.size ≤ min(2^32, initPages * 65536)`).
-/
@[expose] def validateDataSegs (mem? : Option WMemSpec) (segs : List WDataSeg) : Bool :=
  if segs.isEmpty then true
  else match mem? with
    | none => false
    | some mem =>
      let initBytes := mem.initPages * 65536
      segs.all fun s =>
        s.offset.toNat + s.data.size ≤ 2 ^ 32 && s.offset.toNat + s.data.size ≤ initBytes

/-- Validate isolated auxiliary-state initializers against `auxBytes`. -/
@[expose] def validateAuxInits (auxBytes : Nat)
    (inits : List (UInt32 × WValTy × BitVec 64)) : Bool :=
  inits.all fun (off, ty, _) => off.toNat + ty.bytes ≤ auxBytes

/-- Decidable full validator for a `WModule`. -/
@[expose] def validateModule (m : WModule) : Bool :=
  let okGlobals := m.globals.all (fun g => !g.mut_)
  let okMem := validateMemory m.memory
  let okData := validateDataSegs m.memory m.dataSegs
  let okAux := decide (m.auxBytes ≤ 2 ^ 32) && validateAuxInits m.auxBytes m.auxInits
  let okNames := distinctNames (m.funcs.map (·.name))
  match resolveModuleFnTypes m with
  | none => false
  | some fnTypes =>
    okGlobals && okMem && okData && okAux && okNames && m.funcs.all (validateFunc m fnTypes)

/-! ## Module Validation Inversion Lemmas -/

theorem distinctNames_nodup : ∀ {xs : List Sym}, distinctNames xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinctNames, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa [List.contains_iff_mem] using h.1, distinctNames_nodup h.2⟩

theorem validateModule_elim {m : WModule} (h : validateModule m = true) :
    (m.funcs.map (·.name)).Nodup ∧ (∀ g ∈ m.globals, g.mut_ = false) ∧
    validateMemory m.memory = true ∧ validateDataSegs m.memory m.dataSegs = true ∧
    m.auxBytes ≤ 2 ^ 32 ∧ ∃ fnTypes,
      resolveModuleFnTypes m = some fnTypes ∧ ∀ f ∈ m.funcs, validateFunc m fnTypes f = true := by
  simp only [validateModule] at h; cases hres : resolveModuleFnTypes m with
  | none => simp [hres] at h
  | some fnTypes =>
    rw [hres] at h; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hg, hm⟩, hd⟩, haux, _⟩, hnd⟩, hfuncs⟩
    exact ⟨distinctNames_nodup hnd,
      fun g hgm => by have hg' := hg g hgm; cases hbm : g.mut_ <;> rw [hbm] at hg' <;> simp_all,
      hm, hd, haux, fnTypes, rfl, hfuncs⟩

end LeanQbe.T.Wasm
