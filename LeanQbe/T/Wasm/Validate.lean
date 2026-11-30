module

public import LeanQbe.T.Wasm.Ast

/-!
# WebAssembly Core Validator (`LeanQbe.T.Wasm.Validate`)

Decidable type, arity, local/global/memory-bounds, and structured control-flow validator
`validateModule : WModule → Bool` for the AST in `LeanQbe.T.Wasm.Ast`, including standard
polymorphic stack tracking after `unreachable`/`br`/`br_table`/`return_`.

Also proves exact stack-shape inversion lemmas used by `LeanQbe.T.Wasm.Lower` and
`LeanQbe.T.Wasm.Safety` to relate reachable stacks to lowered IR arguments.
-/

set_option autoImplicit false

@[expose] public section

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
  deriving Repr, Inhabited

/-- Abstract operand stack used during validation (head of `vals` is top of stack;
`none` denotes an unknown polymorphic value produced in unreachable code). -/
structure VStack where
  vals : List (Option WValTy)
  unreach : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Pop any single value from `s` (returns `none` type if `vals = []` in unreachable code). -/
def popAny (s : VStack) : Option (Option WValTy × VStack) :=
  match s.vals with
  | t :: rest => some (t, { s with vals := rest })
  | [] => if s.unreach then some (none, s) else none

/-- Pop a value of expected type `e` from `s` (matches `none` or empty unreachable stack). -/
def popExpect (e : WValTy) (s : VStack) : Option VStack :=
  match s.vals with
  | some t :: rest => if t == e then some { s with vals := rest } else none
  | none :: rest => some { s with vals := rest }
  | [] => if s.unreach then some s else none

/-- Unify two optional operand types for polymorphic `select` in unreachable code. -/
def unifyValTy? : Option WValTy → Option WValTy → Option (Option WValTy)
  | none, t => some t
  | t, none => some t
  | some a, some b => if a == b then some (some a) else none

/-- Pop a reversed signature list from the top of `s` (first element popped from head). -/
def popListRev : List WValTy → VStack → Option VStack
  | [], s => some s
  | t :: ts, s => do
    let s' ← popExpect t s
    popListRev ts s'

/-- Pop `ts` (Wasm bottom-to-top order, so `ts.getLast` is on top of `s`). -/
def popList (ts : List WValTy) (s : VStack) : Option VStack :=
  popListRev ts.reverse s

/-- Push `ts` onto `s` (Wasm bottom-to-top order, so `ts.getLast` ends up on top). -/
def pushList (ts : List WValTy) (s : VStack) : VStack :=
  { s with vals := (ts.map some).reverse ++ s.vals }

/-- Pop `a` and push `res`. -/
@[reducible] def popPush1 (a res : WValTy) (s : VStack) : Option VStack := do
  let s1 ← popExpect a s
  some (pushList [res] s1)

/-- Pop `top` then `next` and push `res`. -/
@[reducible] def pop2Push1 (top next res : WValTy) (s : VStack) : Option VStack := do
  let s1 ← popExpect top s
  let s2 ← popExpect next s1
  some (pushList [res] s2)

/-- Pop three `i32` operands from `s` (`memory.copy`/`memory.fill`). -/
@[reducible] def pop3_i32 (s : VStack) : Option VStack := do
  let s1 ← popExpect .i32 s
  let s2 ← popExpect .i32 s1
  popExpect .i32 s2

/-- Check that `s` ends a block expecting exactly `expected`. -/
def validateEnd (expected : List WValTy) (s : VStack) : Bool :=
  match popList expected s with
  | some rem => rem.vals.isEmpty
  | none => false

/-- Validate unary operator width against legal target widths (`extend32_s` only on `i64`). -/
def validateUnOp (w : WValTy) : WUnOp → Bool
  | .clz | .ctz | .popcnt | .extend8_s | .extend16_s => true
  | .extend32_s => w == .i64

/-- Validate WebAssembly linear memory alignment (`2^align ≤ width.bytes`). -/
def validateMemAlign (width : WMemWidth) (align : Nat) : Bool :=
  match width with
  | .w8 => align ≤ 0
  | .w16 => align ≤ 1
  | .w32 => align ≤ 2
  | .w64 => align ≤ 3

/-- Validate WebAssembly linear memory load width/signedness combination. -/
def validateLoad (resTy : WValTy) (width : WMemWidth) (signed : Bool) : Bool :=
  (width.bits < resTy.bitWidth) || (width.bits == resTy.bitWidth && !signed)

/-- Validate WebAssembly linear memory store width against source type width. -/
def validateStore (srcTy : WValTy) (width : WMemWidth) : Bool :=
  width.bits ≤ srcTy.bitWidth

/-- Unreachable empty stack produced by `unreachable`/`br`/`br_table`/`return_`. -/
@[reducible] def unreachStack : VStack := { vals := [], unreach := true }

mutual
/-- Validate one `WInstr` against `ctx` and `s`, returning the post-instruction stack. -/
def validateInstr (ctx : WValCtx) (s : VStack) : WInstr → Option VStack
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
def validateSeq (ctx : WValCtx) (s : VStack) : List WInstr → Option VStack
  | [] => some s
  | i :: rest => do let s' ← validateInstr ctx s i; validateSeq ctx s' rest
end

/-- Check that all strings in a list are pairwise distinct. -/
def distinctNames : List Sym → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinctNames xs

/-- Check one function signature against module type section and ABI bounds. -/
def resolveOneFnType (types : List WFuncTy) (f : WFunc) : Option WFuncTy := do
  let ft ← types[f.typeIdx]?
  if ft.params.length ≤ maxWasmParams && ft.results.length ≤ maxWasmResults then some ft else none

/-- Auxiliary recursive resolver for function signatures across a function list. -/
def resolveFnTypesAux (types : List WFuncTy) : List WFunc → Option (List WFuncTy)
  | [] => some []
  | f :: fs => do
    let ft ← resolveOneFnType types f; let rest ← resolveFnTypesAux types fs; some (ft :: rest)

/-- Resolved function signature table for module `m`, returning `none` if any `typeIdx` is invalid
or exceeds the verified register ABI limits. -/
def resolveModuleFnTypes (m : WModule) : Option (List WFuncTy) := resolveFnTypesAux m.types m.funcs

/-- Validate a single function `f` inside module `m` given resolved `fnTypes`. -/
def validateFunc (m : WModule) (fnTypes : List WFuncTy) (f : WFunc) : Bool :=
  match m.types[f.typeIdx]? with
  | none => false
  | some ft =>
    let okAbi :=
      !f.name.isEmpty && ft.params.length ≤ maxWasmParams && ft.results.length ≤ maxWasmResults
    if !okAbi then false else
      let ctx : WValCtx :=
        { types := m.types, fnTypes := fnTypes, hasMem := m.memory.isSome, globals := m.globals,
          locals := ft.params ++ f.locals, results := ft.results, labels := [ft.results] }
      match validateSeq ctx { vals := [], unreach := false } f.body with
      | some sEnd => validateEnd ft.results sEnd
      | none => false

/-- Validate optional linear memory section metadata. -/
def validateMemory : Option WMemSpec → Bool
  | none => true
  | some mem =>
    mem.initPages ≤ 65536 && mem.maxPages.all (fun mx => mem.initPages ≤ mx && mx ≤ 65536)

/-- Decidable full validator for a `WModule`. -/
def validateModule (m : WModule) : Bool :=
  let okGlobals := m.globals.all (fun g => !g.mut_)
  let okMem := validateMemory m.memory; let okNames := distinctNames (m.funcs.map (·.name))
  match resolveModuleFnTypes m with
  | none => false
  | some fnTypes => okGlobals && okMem && okNames && m.funcs.all (validateFunc m fnTypes)

/-! ## Stack & Signature Inversion Lemmas -/

theorem popAny_unreach {s : VStack} {t : Option WValTy} {s' : VStack}
    (h : popAny s = some (t, s')) : s'.unreach = s.unreach := by
  rcases s with ⟨vs, ur⟩
  cases vs with
  | nil =>
    cases ur <;> simp only [popAny, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · cases h; rfl
  | cons hd tl => simp only [popAny, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]

theorem popAny_reach_spec {s : VStack} (hu : s.unreach = false) {t : Option WValTy} {s' : VStack}
    (h : popAny s = some (t, s')) : s.vals = t :: s'.vals ∧ s'.unreach = false := by
  rcases s with ⟨vs, ur⟩
  cases ur with
  | true => cases hu
  | false =>
    cases vs with
    | nil => simp only [popAny, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | cons hd tl =>
      simp only [popAny, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [h.1, ← h.2], by rw [← h.2]⟩

theorem popExpect_unreach {e : WValTy} {s s' : VStack}
    (h : popExpect e s = some s') : s'.unreach = s.unreach := by
  rcases s with ⟨vs, ur⟩
  cases vs with
  | nil =>
    cases ur <;> simp only [popExpect, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · cases h; rfl
  | cons hd tl =>
    cases hd with
    | none => simp only [popExpect, Option.some.injEq] at h; rw [← h]
    | some t =>
      simp only [popExpect] at h
      split at h
      · cases h; rfl
      · cases h

theorem popExpect_reach_spec {e : WValTy} {s : VStack} (hu : s.unreach = false)
    (hc : ∀ x ∈ s.vals, x.isSome) {s' : VStack} (h : popExpect e s = some s') :
    s.vals = some e :: s'.vals ∧ s'.unreach = false ∧ ∀ x ∈ s'.vals, x.isSome := by
  rcases s with ⟨vs, ur⟩
  cases vs with
  | nil =>
    cases ur with
    | true => cases hu
    | false => simp only [popExpect, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | cons hd tl =>
    cases hd with
    | none =>
      have hhd := hc none List.mem_cons_self
      simp only [Option.isSome_none] at hhd
      cases hhd
    | some t =>
      simp only [popExpect] at h
      split at h
      · next heq =>
        cases h
        have hte : t = e := beq_iff_eq.mp heq
        subst hte
        exact ⟨rfl, hu, fun x hx => hc x (List.mem_cons_of_mem _ hx)⟩
      · cases h

theorem popListRev_unreach : ∀ {ts : List WValTy} {s s' : VStack},
    popListRev ts s = some s' → s'.unreach = s.unreach
  | [], _, _, h => by simp only [popListRev, Option.some.injEq] at h; rw [h]
  | _ :: _, _, _, h => by
    simp only [popListRev, Bind.bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, h1, h2⟩; exact (popListRev_unreach h2).trans (popExpect_unreach h1)

theorem popListRev_reach_spec : ∀ {ts : List WValTy} {s s' : VStack},
    s.unreach = false → (∀ x ∈ s.vals, x.isSome) → popListRev ts s = some s' →
    s.vals = ts.map some ++ s'.vals ∧ s'.unreach = false ∧ ∀ x ∈ s'.vals, x.isSome
  | [], _, _, hu, hc, h => by
    simp only [popListRev, Option.some.injEq] at h; subst h; exact ⟨rfl, hu, hc⟩
  | _ :: _, _, _, hu, hc, h => by
    simp only [popListRev, Bind.bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, h1, h2⟩
    obtain ⟨hs1, hu1, hc1⟩ := popExpect_reach_spec hu hc h1
    obtain ⟨hs2, hu2, hc2⟩ := popListRev_reach_spec hu1 hc1 h2
    exact ⟨by simp [hs1, hs2], hu2, hc2⟩

theorem popList_reach_spec {ts : List WValTy} {s s' : VStack}
    (hu : s.unreach = false) (hc : ∀ x ∈ s.vals, x.isSome) (h : popList ts s = some s') :
    s.vals = (ts.map some).reverse ++ s'.vals ∧ s'.unreach = false := by
  have := popListRev_reach_spec hu hc h
  simpa [List.map_reverse] using And.intro this.1 this.2.1

theorem validateEnd_reach_eq {expected : List WValTy} {s : VStack}
    (hu : s.unreach = false) (hc : ∀ x ∈ s.vals, x.isSome)
    (h : validateEnd expected s = true) :
    s.vals = (expected.map some).reverse := by
  simp only [validateEnd] at h; cases hp : popList expected s with
  | none => simp [hp] at h
  | some rem =>
    simp only [hp] at h; obtain ⟨hs, _⟩ := popList_reach_spec hu hc hp
    rw [hs, List.isEmpty_iff.mp h, List.append_nil]

theorem distinctNames_nodup : ∀ {xs : List Sym}, distinctNames xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinctNames, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa [List.contains_iff_mem] using h.1, distinctNames_nodup h.2⟩

theorem resolveModuleFnTypes_spec {m : WModule} {fts : List WFuncTy}
    (h : resolveModuleFnTypes m = some fts) : fts.length = m.funcs.length ∧
    (∀ (i : Nat) (f : WFunc), m.funcs[i]? = some f →
      ∃ ft, m.types[f.typeIdx]? = some ft ∧ fts[i]? = some ft ∧
        ft.params.length ≤ maxWasmParams ∧ ft.results.length ≤ maxWasmResults) := by
  suffices haux : ∀ (fs : List WFunc) (res : List WFuncTy),
      resolveFnTypesAux m.types fs = some res → res.length = fs.length ∧
      (∀ (i : Nat) (f : WFunc), fs[i]? = some f →
        ∃ ft, m.types[f.typeIdx]? = some ft ∧ res[i]? = some ft ∧
          ft.params.length ≤ maxWasmParams ∧ ft.results.length ≤ maxWasmResults) from
    haux m.funcs fts h
  intro fs; induction fs with
  | nil => intro res hm; simp_all [resolveFnTypesAux]
  | cons fn rest ih =>
    intro res hm; simp only [resolveFnTypesAux, Bind.bind, Option.bind_eq_some_iff] at hm
    rcases hm with ⟨ft, h1, rrest, h2, hres⟩; cases hres
    simp only [resolveOneFnType, Bind.bind, Option.bind_eq_some_iff] at h1
    rcases h1 with ⟨ft', ht, hcond⟩; split at hcond
    · next hok =>
      cases hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hlen, hfn⟩ := ih rrest h2
      refine ⟨by simp [hlen], fun i f hf => by cases i <;> simp_all⟩
    · simp at hcond

theorem validateModule_elim {m : WModule} (h : validateModule m = true) :
    (m.funcs.map (·.name)).Nodup ∧ (∀ g ∈ m.globals, g.mut_ = false) ∧
    validateMemory m.memory = true ∧ ∃ fnTypes,
      resolveModuleFnTypes m = some fnTypes ∧ ∀ f ∈ m.funcs, validateFunc m fnTypes f = true := by
  simp only [validateModule] at h; cases hres : resolveModuleFnTypes m with
  | none => simp [hres] at h
  | some fnTypes =>
    rw [hres] at h; simp only [Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨⟨hg, hm⟩, hnd⟩, hfuncs⟩
    exact ⟨distinctNames_nodup hnd,
      fun g hgm => by have hg' := hg g hgm; cases hbm : g.mut_ <;> rw [hbm] at hg' <;> simp_all,
      hm, fnTypes, rfl, hfuncs⟩

theorem validateFunc_elim {m : WModule} {fnTypes : List WFuncTy} {f : WFunc}
    (h : validateFunc m fnTypes f = true) :
    ∃ ft sEnd, m.types[f.typeIdx]? = some ft ∧ !f.name.isEmpty = true ∧
      ft.params.length ≤ maxWasmParams ∧ ft.results.length ≤ maxWasmResults ∧
      validateSeq
        { types := m.types, fnTypes := fnTypes, hasMem := m.memory.isSome, globals := m.globals,
          locals := ft.params ++ f.locals, results := ft.results, labels := [ft.results] }
        { vals := [], unreach := false } f.body = some sEnd ∧
        validateEnd ft.results sEnd = true := by
  simp only [validateFunc] at h; cases ht : m.types[f.typeIdx]? with
  | none => simp [ht] at h
  | some ft =>
    rw [ht] at h; dsimp only at h; split at h
    · simp at h
    · have hok' : (!f.name.isEmpty && ft.params.length ≤ maxWasmParams &&
          ft.results.length ≤ maxWasmResults) = true := by
        cases hcond : (!f.name.isEmpty && ft.params.length ≤ maxWasmParams &&
            ft.results.length ≤ maxWasmResults) <;> simp_all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
      split at h
      · next sEnd hs => exact ⟨ft, sEnd, rfl, hok'.1.1, hok'.1.2, hok'.2, hs, h⟩
      · simp at h

end LeanQbe.T.Wasm
