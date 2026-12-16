module

public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Notation
public import LeanQbe.T.Rodata
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Notation
public meta import LeanQbe.T.Rodata
public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr
public meta import Lean.Compiler.LCNF.PhaseExt
public meta import Lean.Compiler.LCNF.AuxDeclCache

/-!
# Inline `static const` Table Elaborator & Bit-Packed Extraction Lemmas (`ConstTableElab`)

Leaf module extracted from `Elab.lean` (`c0_extensions_and_templates_plan.md` §2.5) owning:
* `packBvList_get`, `packBvList_get_shl`, `packBvList_get_shl_64`, `packBvList_get_bool`
* `addExposedDecl` (shared declaration emitter)
* `elabConstTableDecls`: emits `<tbl>_vals` (without `forceExpose := true`), `@[simp]` length
  lemma `<tbl>_vals_length`, `<tbl>_packed` or `<tbl>_tree`, `<tbl>_lookup`, and (when WP rules
  are imported) `<tbl>_packed_get` / `<tbl>_tree_wp` / `<tbl>_get_wp`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

/-! ## Bit-Packed Constant Table Extraction Lemmas -/

private def getBitSlice (w : Nat) (xs : List (BitVec w)) (base b : Nat) : Bool :=
  if base * w ≤ b ∧ b < (base + xs.length) * w then
    match xs[(b - base * w) / w]? with
    | some v => v.getLsbD ((b - base * w) % w)
    | none => false
  else false

private theorem packBvList_foldl_getLsbD (w : Nat) :
    ∀ (xs : List (BitVec w)) (base : Nat) (acc : BitVec 64) (b : Nat), b < 64 →
      ((xs.zipIdx base).foldl (fun a (v, k) => a ||| (v.setWidth 64 <<< (k * w))) acc).getLsbD b =
        (acc.getLsbD b || getBitSlice w xs base b) := by
  intro xs
  induction xs with
  | nil =>
    intro base acc b _
    have hlt : ¬(base * w ≤ b ∧ b < (base + 0) * w) := by rw [Nat.add_zero]; omega
    simp only [List.zipIdx_nil, List.foldl_nil, getBitSlice, List.length_nil, hlt, ↓reduceIte,
      Bool.or_false]
  | cons x xs ih =>
    intro base acc b hb
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih (base + 1) _ b hb]
    have hcur : (acc ||| (x.setWidth 64 <<< (base * w))).getLsbD b =
        (acc.getLsbD b ||
          (if base * w ≤ b ∧ b < base * w + w then x.getLsbD (b - base * w) else false)) := by
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      by_cases h1 : base * w ≤ b
      · have hnotlt : ¬(b < base * w) := by omega
        have h64 : b - base * w < 64 := by omega
        by_cases h2 : b < base * w + w
        · simp only [hb, h1, h2, hnotlt, h64, decide_true, decide_false, Bool.not_false,
            Bool.true_and, and_self, ↓reduceIte]
        · have hge : w ≤ b - base * w := by omega
          have hfalse : x.getLsbD (b - base * w) = false := BitVec.getLsbD_of_ge x _ hge
          simp only [hb, h1, h2, hnotlt, h64, hfalse, decide_true, decide_false, Bool.not_false,
            Bool.true_and, Bool.and_false, and_false, ↓reduceIte]
      · have hlt : b < base * w := by omega
        simp only [hb, h1, hlt, decide_true, Bool.not_true, Bool.false_and, Bool.and_false,
          false_and, ↓reduceIte]
    rw [hcur, Bool.or_assoc]
    congr 1
    by_cases hw : w = 0
    · subst hw
      have h0 : ¬(base * 0 ≤ b ∧ b < base * 0 + 0) := by omega
      have h0' : ¬((base + 1) * 0 ≤ b ∧ b < (base + 1 + xs.length) * 0) := by omega
      have h0'' : ¬(base * 0 ≤ b ∧ b < (base + (x :: xs).length) * 0) := by omega
      simp only [getBitSlice, h0, h0', h0'', ↓reduceIte, Bool.false_or]
    have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    have hm1 : (base + 1) * w = base * w + w := Nat.succ_mul base w
    have hm2 : (base + (x :: xs).length) * w = base * w + w + xs.length * w := by
      simp only [List.length_cons]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have hm3 : (base + 1 + xs.length) * w = base * w + w + xs.length * w := by
      rw [Nat.add_mul, Nat.succ_mul]
    simp only [getBitSlice, hm1, hm2, hm3]
    by_cases hhead : base * w ≤ b ∧ b < base * w + w
    · have hnot1 : ¬(base * w + w ≤ b ∧ b < base * w + w + xs.length * w) := by omega
      have hall : base * w ≤ b ∧ b < base * w + w + xs.length * w := by omega
      have hdiv : (b - base * w) / w = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : (b - base * w) % w = b - base * w := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hhead),
        ite_eq_right_of_eq_false _ _ (eq_false hnot1),
        ite_eq_left_of_eq_true _ _ (eq_true hall), hdiv, hmod,
        List.getElem?_cons_zero, Bool.or_false]
    · by_cases htail : base * w + w ≤ b ∧ b < base * w + w + xs.length * w
      · have hall : base * w ≤ b ∧ b < base * w + w + xs.length * w := by omega
        have hdiv : (b - base * w) / w = (b - (base * w + w)) / w + 1 := by
          rw [show b - base * w = (b - (base * w + w)) + w by omega, Nat.add_div_right _ hwpos]
        have hmod : (b - base * w) % w = (b - (base * w + w)) % w := by
          rw [show b - base * w = (b - (base * w + w)) + w by omega, Nat.add_mod_right]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hhead),
          ite_eq_left_of_eq_true _ _ (eq_true htail),
          ite_eq_left_of_eq_true _ _ (eq_true hall), hdiv, hmod,
          List.getElem?_cons_succ, Bool.false_or]
      · have hall : ¬(base * w ≤ b ∧ b < base * w + w + xs.length * w) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hhead),
          ite_eq_right_of_eq_false _ _ (eq_false htail),
          ite_eq_right_of_eq_false _ _ (eq_false hall), Bool.false_or]

public section

theorem packBvList_get {w : Nat} (hw : 0 < w) (vals : List (BitVec w))
    (hfit : vals.length * w ≤ 64) (i : Nat) (hi : i < vals.length) :
    ((packBvList w vals) >>> (i * w)).setWidth w = vals[i]'hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj_w
  have hb64 : i * w + j < 64 := by
    have : (i + 1) * w ≤ vals.length * w := Nat.mul_le_mul_right w hi
    rw [Nat.succ_mul] at this
    omega
  rw [BitVec.getLsbD_setWidth]
  simp only [hj_w, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
  have hfold := packBvList_foldl_getLsbD w vals 0 0#64 (i * w + j) hb64
  rw [packBvList, hfold]
  have hcond : i * w + j < vals.length * w := by
    have : (i + 1) * w ≤ vals.length * w := Nat.mul_le_mul_right w hi
    rw [Nat.succ_mul] at this
    omega
  have hdiv : (i * w + j) / w = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hj_w, Nat.zero_add]
  have hmod : (i * w + j) % w = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_w]
  simp only [BitVec.getLsbD_zero, Bool.false_or, getBitSlice, Nat.zero_mul, Nat.zero_add,
    Nat.sub_zero, Nat.zero_le, true_and, hcond, reduceIte, hdiv, hmod, List.getElem?_eq_getElem hi]

theorem packBvList_get_shl {w sh : Nat} (hw : 0 < w) (hpow : w = 2 ^ sh)
    (vals : List (BitVec w)) (hfit : vals.length * w ≤ 64)
    (idx : BitVec 64) (hi : idx.toNat < vals.length) :
    ((packBvList w vals >>> ((idx <<< sh).toNat % 64))).setWidth w =
      vals[idx.toNat]'hi := by
  have hlt64 : idx.toNat * w < 64 := by
    have : (idx.toNat + 1) * w ≤ vals.length * w := Nat.mul_le_mul_right w hi
    rw [Nat.succ_mul] at this
    omega
  have hshl_nat : (idx <<< sh).toNat % 64 = idx.toNat * w := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hpow]
    have hmul : idx.toNat * w < 2 ^ 64 := by
      have : 64 < 2 ^ 64 := by decide
      omega
    rw [Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt hlt64]
  rw [hshl_nat]
  exact packBvList_get hw vals hfit idx.toNat hi

theorem packBvList_get_shl_64 (vals : List (BitVec 64)) (hfit : vals.length * 64 ≤ 64)
    (idx : BitVec 64) (hi : idx.toNat < vals.length) :
    (packBvList 64 vals >>> ((idx <<< 6).toNat % 64)) = vals[idx.toNat]'hi := by
  have h := packBvList_get_shl (w := 64) (sh := 6) (by decide) rfl vals hfit idx hi
  simpa only [BitVec.setWidth_eq] using h

end

private theorem bv64_and1_eq_ite_setWidth1 (x : BitVec 64) :
    (x &&& 1#64) = if x.setWidth 1 == 1#1 then 1#64 else 0#64 := by
  have h1bit : ∀ (b : Bool), x.getLsbD 0 = b → x.setWidth 1 = if b then 1#1 else 0#1 := by
    intro b hb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h0 : i = 0 := by omega
    subst h0
    rw [BitVec.getLsbD_setWidth, hb]
    cases b <;> rfl
  have hand : ∀ (b : Bool), x.getLsbD 0 = b → x &&& 1#64 = if b then 1#64 else 0#64 := by
    intro b hb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      rw [BitVec.getLsbD_and, hb]
      cases b <;> rfl
    | succ k =>
      rw [BitVec.getLsbD_and]
      have h1z : (1#64).getLsbD (k + 1) = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_succ]
        simp only [Nat.reduceDiv, Nat.zero_testBit, Bool.and_false]
      rw [h1z, Bool.and_false]
      cases b
      · exact (BitVec.getLsbD_zero (w := 64) (i := k + 1)).symm
      · exact h1z.symm
  cases hb : x.getLsbD 0
  · rw [hand false hb, h1bit false hb]; rfl
  · rw [hand true hb, h1bit true hb]; rfl

private theorem bv64_and1_ne0_iff_setWidth1 (x : BitVec 64) :
    ((x &&& 1#64) != 0#64) = (x.setWidth 1 == 1#1) := by
  rw [bv64_and1_eq_ite_setWidth1]
  cases (x.setWidth 1 == 1#1) <;> decide

public section

theorem packBvList_get_bool (vals : List Bool) (hfit : vals.length ≤ 64)
    (idx : BitVec 64) (hi : idx.toNat < vals.length) :
    ((packBvList 1 (vals.map fun b => if b then 1#1 else 0#1) >>>
        (idx.toNat % 64)) &&& 1#64 != 0#64) = vals[idx.toNat]'hi := by
  have hmod : idx.toNat % 64 = idx.toNat := Nat.mod_eq_of_lt (by omega)
  have hget := packBvList_get (w := 1) (by decide)
    (vals.map fun b => if b then 1#1 else 0#1) (by simpa using hfit) idx.toNat (by simpa using hi)
  rw [Nat.mul_one] at hget
  rw [hmod, bv64_and1_ne0_iff_setWidth1, hget]
  simp only [List.getElem_map]
  cases vals[idx.toNat]'hi <;> decide

/-- Bit-mask equality companion to `packBvList_get_bool` for `@[grind =]` pattern matching
without `!= 0#64`. -/
theorem packBvList_get_bool_and1 (vals : List Bool) (hfit : vals.length ≤ 64)
    (idx : BitVec 64) (hi : idx.toNat < vals.length) :
    ((packBvList 1 (vals.map fun b => if b then 1#1 else 0#1) >>>
        (idx.toNat % 64)) &&& 1#64) =
      if vals[idx.toNat]'hi then 1#64 else 0#64 := by
  have hmod : idx.toNat % 64 = idx.toNat := Nat.mod_eq_of_lt (by omega)
  have hget := packBvList_get (w := 1) (by decide)
    (vals.map fun b => if b then 1#1 else 0#1) (by simpa using hfit) idx.toNat (by simpa using hi)
  rw [Nat.mul_one] at hget
  rw [hmod, bv64_and1_eq_ite_setWidth1, hget]
  simp only [List.getElem_map]
  cases vals[idx.toNat]'hi <;> decide

end

/-! ## Shared Declaration Emitter & Inline Const-Table Elaboration -/

meta section
set_option compiler.reuse false

open Lean Elab Command Term Meta
open LeanQbe.T.Notation

@[noinline] private def failCmd {α : Type} (msg : String) : CommandElabM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

/-- Snapshot current pure LCNF `baseExt`/`monoExt` and `auxDeclCacheExt` states before compiling
a PHOAS declaration. -/
@[noinline] private def snapshotLcnfState : CoreM (
    Lean.Compiler.LCNF.DeclExtState .pure ×
    Lean.Compiler.LCNF.DeclExtState .pure ×
    (List Lean.Compiler.LCNF.AuxDeclCacheKey ×
      PersistentHashMap Lean.Compiler.LCNF.AuxDeclCacheKey Name)) := do
  let env ← getEnv
  return (Lean.Compiler.LCNF.baseExt.getState env,
    Lean.Compiler.LCNF.monoExt.getState env,
    Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.getState env)

@[noinline] private def withAsyncFalse (act : CoreM Unit) : CoreM Unit :=
  withOptions (Elab.async.set · false) act

/-- Add a non-polymorphic definition, optionally compile it, and enable realizations.
* `forceExpose := true` exports the body even outside an `@[expose]` section (so downstream
  `module` proofs can unfold it).
* `compile := false` skips `compileDecl` completely and marks `name` `noncomputable` (`0` LCNF,
  `.ir`, or `.c` output).
* `pruneLcnf`: when `some true` (or `none` on a `LeanQbe.T.Func` body), compiles `name` so
  `.ir`/`.c` and runtime `reifyFunc` keep working, then restores `baseExt`, `monoExt`, and
  `auxDeclCacheExt` to their pre-compile snapshot (`0` pure LCNF AST bloat in `.olean.private`,
  no synthetic `.extern [.opaque]` stubs, and exact `Std3Guard`/`AuditAxioms` IR parity). -/
public def addExposedDecl (name : Name) (type value : Lean.Expr) (forceExpose : Bool := false)
    (compile : Bool := true) (pruneLcnf : Option Bool := none) : CoreM Unit := do
  let decl := .defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe
  }
  addDecl decl (forceExpose := forceExpose)
  let doPrune := pruneLcnf.getD (type.isAppOfArity ``LeanQbe.T.Func 2)
  if !compile then
    modifyEnv (Lean.addNoncomputable · name)
  else if doPrune then
    withAsyncFalse do
      let (baseBefore, monoBefore, auxBefore) ← snapshotLcnfState
      compileDecl decl
      modifyEnv fun env =>
        let env := Lean.Compiler.LCNF.baseExt.setState env baseBefore
        let env := Lean.Compiler.LCNF.monoExt.setState env monoBefore
        Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState env auxBefore
  else
    compileDecl decl
  enableRealizationsForConst name

@[noinline] private def elabGeneratedConstCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_const_table>" with
  | .ok stx => elabCommand stx
  | .error err =>
    failCmd s!"c0 const table: generated code does not parse: {err}\n{src}"

@[noinline] private def constElemTyExpr (elemBits : Nat) (isBool : Bool) : Lean.Expr :=
  if isBool then boolTyExpr
  else if elemBits == 8 then i8TyExpr
  else if elemBits == 16 then i16TyExpr
  else if elemBits == 32 then i32TyExpr
  else if elemBits == 64 then i64TyExpr
  else mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) (mkNatLit elemBits)

@[noinline] private def constElemValExpr (elemBits : Nat) (isBool : Bool) (entry : Nat) :
    Lean.Expr :=
  if isBool then Lean.mkConst (if entry != 0 then ``Bool.true else ``Bool.false)
  else bvNatLit (mkNatLit elemBits) entry

private def buildConstTreeGo (ltE tsE rsBoolE sigI64E codeUlt : Lean.Expr)
    (vals : List Nat) (elemBits : Nat) (isBool : Bool) :
    Nat → Nat → Nat → Nat → Lean.Expr
  | 0, d, lo, _ =>
    let V := Lean.Expr.bvar (d + 4)
    let L := Lean.Expr.bvar (d + 3)
    let rsE := Lean.Expr.bvar (d + 2)
    let jVar := Lean.Expr.bvar (d + 1)
    let valE := constElemValExpr elemBits isBool vals[lo]!
    let immE := mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) V ltE valE
    let argsE := mkTupElems tyConst (mkArgApp V) [ltE] [immE]
    mkApp6 (Lean.mkConst ``LeanQbe.T.Expr.jump) V L rsE tsE jVar argsE
  | fuel + 1, d, lo, hi =>
    if lo + 1 ≥ hi then
      buildConstTreeGo ltE tsE rsBoolE sigI64E codeUlt vals elemBits isBool 0 d lo hi
    else
      let mid := (lo + hi) / 2
      let V := Lean.Expr.bvar (d + 4)
      let L := Lean.Expr.bvar (d + 3)
      let rsE := Lean.Expr.bvar (d + 2)
      let idxVar := Lean.Expr.bvar d
      let V1 := Lean.Expr.bvar (d + 5)
      let L1 := Lean.Expr.bvar (d + 4)
      let rs1 := Lean.Expr.bvar (d + 3)
      let tBranch := buildConstTreeGo ltE tsE rsBoolE sigI64E codeUlt
        vals elemBits isBool fuel (d + 1) lo mid
      let eBranch := buildConstTreeGo ltE tsE rsBoolE sigI64E codeUlt
        vals elemBits isBool fuel (d + 1) mid hi
      let midImm := mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) V i64TyExpr
        (bvNatLit (mkNatLit 64) mid)
      let argsE := mkTupElems tyConst (mkArgApp V) [i64TyExpr, i64TyExpr] [idxVar, midImm]
      let opE := mkApp5 (Lean.mkConst ``LeanQbe.T.Op.mk) V rsBoolE sigI64E codeUlt argsE
      let pTupTy := mkTupTy tyConst V [boolTyExpr]
      let p1Ref := mkTypedProj tyConst V1 [boolTyExpr] (.bvar 0) 0
      let cVarArg := mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) V1 boolTyExpr p1Ref
      let jnzE := mkApp6 (Lean.mkConst ``LeanQbe.T.Expr.jnz) V1 L1 rs1 cVarArg tBranch eBranch
      let lamE := Lean.Expr.lam `p pTupTy jnzE .default
      mkApp6 (Lean.mkConst ``LeanQbe.T.Expr.let_) V L rsE rsBoolE opE lamE

/-- Directly build the balanced `.ult` PHOAS `Lean.Expr` matching `buildConstTableTreeLExpr`. -/
@[noinline] private def buildConstTreeExpr (vals : List Nat) (elemBits : Nat) (isBool : Bool) :
    Lean.Expr × Lean.Expr :=
  let vSort := Lean.Expr.forallE `t tyConst (.sort 1) .default
  let lSort := Lean.Expr.forallE `ts listTyConst (.sort 1) .default
  let ltE := constElemTyExpr elemBits isBool
  let tsE := listLit tyConst [ltE]
  let rsBoolE := listLit tyConst [boolTyExpr]
  let sigI64E := listLit tyConst [i64TyExpr, i64TyExpr]
  let codeUlt := mkApp4 (Lean.mkConst ``LeanQbe.T.OpCode.cmp)
    (Lean.mkConst ``LeanQbe.T.CmpOp.ult) i64TyExpr boolTyExpr (mkMaskEqRefl boolTyExpr)
  let contTy := mkApp (.bvar 1) tsE
  let idxTy := mkApp2 (Lean.mkConst ``LeanQbe.T.Arg) (.bvar 3) i64TyExpr
  let resTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Expr) (.bvar 4) (.bvar 3) (.bvar 2)
  let body := buildConstTreeGo ltE tsE rsBoolE sigI64E codeUlt
    vals elemBits isBool vals.length 0 0 vals.length
  let valExpr :=
    Lean.Expr.lam `V vSort
      (Lean.Expr.lam `L lSort
        (Lean.Expr.lam `rs listTyConst
          (Lean.Expr.lam `J contTy
            (Lean.Expr.lam `idx idxTy body .default) .default) .implicit) .implicit) .implicit
  let typeExpr :=
    Lean.Expr.forallE `V vSort
      (Lean.Expr.forallE `L lSort
        (Lean.Expr.forallE `rs listTyConst
          (Lean.Expr.forallE `J contTy
            (Lean.Expr.forallE `idx idxTy resTy .default) .default) .implicit) .implicit) .implicit
  (valExpr, typeExpr)

private def substTChars (vals : Array String) : List Char → String → String
  | [], acc => acc
  | '$' :: c :: rest, acc =>
    let d := c.toNat - '0'.toNat
    if c >= '0' && c <= '9' then
      match vals[d]? with
      | some v => substTChars vals rest (acc ++ v)
      | none => substTChars vals (c :: rest) (acc.push '$')
    else substTChars vals (c :: rest) (acc.push '$')
  | c :: rest, acc => substTChars vals rest (acc.push c)

@[noinline] private def substT (tpl : String) (vals : Array String) : String :=
  substTChars vals tpl.toList ""

private def indentLines2Go : List String → String → String
  | [], acc => acc
  | ln :: rest, acc =>
    if ln.isEmpty then indentLines2Go rest acc
    else
      let acc' := if acc.isEmpty then "  " ++ ln else acc ++ "\n  " ++ ln
      indentLines2Go rest acc'

private def genTreeWpProofGo (tblName : String) (elemBits : Nat) (isBool : Bool)
    (vals : List Nat) : Nat → Nat → Nat → Nat → String × Nat
  | 0, lo, _, nodeId =>
    let v := vals[lo]!
    let elemStr :=
      if isBool then (if v != 0 then "true" else "false")
      else s!"BitVec.ofNat {elemBits} {v}"
    let tpl :=
      "  rw [LeanQbe.T.wp_jump]\n  \
       have hv : $0_vals[idx.val.toNat]'hi = $1 := by\n    \
       generalize hk_idx : idx.val.toNat = k_idx at *\n    \
       have hk_eq : k_idx = $2 := by omega\n    \
       subst hk_eq\n    \
       rfl\n  \
       simp only [LeanQbe.T.vals_cons, LeanQbe.T.vals_nil, LeanQbe.T.Arg.val_imm]\n  \
       change J ($1, ()) m\n  \
       rw [← hv]\n  \
       exact hJ\n"
    (substT tpl #[tblName, elemStr, toString lo], nodeId)
  | fuel + 1, lo, hi, nodeId =>
    if lo + 1 ≥ hi then
      genTreeWpProofGo tblName elemBits isBool vals 0 lo hi nodeId
    else
      let mid := (lo + hi) / 2
      let nid := nodeId + 1
      let (leftStr, n1) := genTreeWpProofGo tblName elemBits isBool vals fuel lo mid nid
      let (rightStr, n2) := genTreeWpProofGo tblName elemBits isBool vals fuel mid hi n1
      let tpl :=
        "  refine LeanQbe.T.wp_ult _ _ _ fun c_$0 hc_$0 => ?_\n  \
         rw [LeanQbe.T.wp_jnz]\n  \
         refine ⟨fun hcT_$0 => ?_, fun hcF_$0 => ?_⟩\n  \
         ·\n    \
         have hlt_$0 : idx.val.toNat < $1 := by\n      \
         rw [LeanQbe.T.Arg.val_var] at hcT_$0\n      \
         have hc' : c_$0 = true := hcT_$0\n      \
         rw [hc', LeanQbe.T.Arg.val_imm] at hc_$0\n      \
         have hc'' : decide (idx.val.toNat < $1) = true :=\n        \
         by simpa using hc_$0.symm\n      \
         exact of_decide_eq_true hc''\n\
         $2\n  \
         ·\n    \
         have hge_$0 : $1 ≤ idx.val.toNat := by\n      \
         rw [LeanQbe.T.Arg.val_var] at hcF_$0\n      \
         have hc' : c_$0 = false := hcF_$0\n      \
         rw [hc', LeanQbe.T.Arg.val_imm] at hc_$0\n      \
         have hc'' : decide (idx.val.toNat < $1) = false :=\n        \
         by simpa using hc_$0.symm\n      \
         exact Nat.le_of_not_lt (of_decide_eq_false hc'')\n\
         $3\n"
      let body := substT tpl
        #[toString nid, toString mid,
          indentLines2Go (leftStr.splitOn "\n") "",
          indentLines2Go (rightStr.splitOn "\n") ""]
      (body, n2)

private def mkByteExprs (bs : ByteArray) : Nat → Nat → List Lean.Expr → List Lean.Expr
  | 0, _, accRev => accRev.reverse
  | rem + 1, i, accRev =>
    let b := bs.get! i
    let e := mkApp (Lean.mkConst ``UInt8.ofNat) (mkNatLit b.toNat)
    mkByteExprs bs rem (i + 1) (e :: accRev)

/-- Build a kernel-reducible `Lean.Expr` of type `ByteArray` from a `ByteArray`. -/
public def byteArrayToExpr (bs : ByteArray) : Lean.Expr :=
  let u8Ty := Lean.mkConst ``UInt8
  let elems := mkByteExprs bs bs.size 0 []
  let arrE := mkApp2 (Lean.mkConst ``Array.mk [.zero]) u8Ty (listLit u8Ty elems)
  mkApp (Lean.mkConst ``ByteArray.mk) arrE

/-- Build a kernel-reducible `Lean.Expr` of type `LeanQbe.T.RodataItem`. -/
public def rodataItemToExpr : RodataItem → Lean.Expr
  | .bytes bs => mkApp (Lean.mkConst ``LeanQbe.T.RodataItem.bytes) (byteArrayToExpr bs)
  | .zero n => mkApp (Lean.mkConst ``LeanQbe.T.RodataItem.zero) (mkNatLit n)
  | .fnPtr sym => mkApp (Lean.mkConst ``LeanQbe.T.RodataItem.fnPtr) (mkStrLit sym)
  | .roPtr sym add =>
    let addE := mkApp (Lean.mkConst ``Int64.ofInt) (mkIntLit add.toInt)
    mkApp2 (Lean.mkConst ``LeanQbe.T.RodataItem.roPtr) (mkStrLit sym) addE

private def mkRodataItemExprs : List RodataItem → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | it :: rest, accRev => mkRodataItemExprs rest (rodataItemToExpr it :: accRev)

/-- Build a kernel-reducible `Lean.Expr` of type `LeanQbe.T.RodataDef`. -/
public def rodataDefToExpr (d : RodataDef) : Lean.Expr :=
  let itemsE := listLit (Lean.mkConst ``LeanQbe.T.RodataItem) (mkRodataItemExprs d.items [])
  let globE := Lean.mkConst (if d.isGlobal then ``Bool.true else ``Bool.false)
  mkApp4 (Lean.mkConst ``LeanQbe.T.RodataDef.mk) (mkStrLit d.name) (mkNatLit d.align) itemsE globE

private def pushLeBytes (v : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    pushLeBytes v rem (k + 1) (acc.push (UInt8.ofNat ((v >>> (8 * k)) &&& 0xFF)))

private def packRodataBytes (eb : Nat) : List Nat → ByteArray → ByteArray
  | [], acc => acc
  | v :: vs, acc => packRodataBytes eb vs (pushLeBytes v eb 0 acc)

private def mkConstValExprs (isBool : Bool) (wE : Lean.Expr) :
    List Nat → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | n :: rest, accRev =>
    let e :=
      if isBool then Lean.mkConst (if n != 0 then ``Bool.true else ``Bool.false)
      else bvNatLit wE n
    mkConstValExprs isBool wE rest (e :: accRev)

@[noinline] private def elabBoolPackedTable (tblName expAttr eqAttr boolSimpAttr : String)
    (hasWp : Bool) : CommandElabM Unit := do
  let lkTpl :=
    "$0def $1_lookup (idx : BitVec 64) : Bool :=\n  \
     (($1_packed >>> (idx.toNat % 64)) &&& 1#64) != 0#64"
  elabGeneratedConstCmd (substT lkTpl #[expAttr, tblName])
  if hasWp then
    let getTpl :=
      "$0 theorem $1_packed_get (i : BitVec 64)\n    \
       (hi : i.toNat < $1_vals.length) :\n    \
       ((($1_packed >>> (i.toNat % 64)) &&& 1#64) != 0#64) =\n      \
       $1_vals[i.toNat]'hi := by\n  \
       have hp : $1_packed = LeanQbe.T.Frontend.C0.packBvList 1\n      \
       ($1_vals.map fun b => if b then 1#1 else 0#1) := by decide\n  \
       rw [hp]\n  \
       exact LeanQbe.T.Frontend.C0.packBvList_get_bool $1_vals (by decide) i hi"
    elabGeneratedConstCmd (substT getTpl #[boolSimpAttr, tblName])
    let bitTpl :=
      "$0 theorem $1_packed_bit (i : BitVec 64)\n    \
       (hi : i.toNat < $1_vals.length) :\n    \
       (($1_packed >>> (i.toNat % 64)) &&& 1#64) =\n      \
       if $1_vals[i.toNat]'hi then 1#64 else 0#64 := by\n  \
       have hp : $1_packed = LeanQbe.T.Frontend.C0.packBvList 1\n      \
       ($1_vals.map fun b => if b then 1#1 else 0#1) := by decide\n  \
       rw [hp]\n  \
       exact LeanQbe.T.Frontend.C0.packBvList_get_bool_and1 $1_vals (by decide) i hi"
    elabGeneratedConstCmd (substT bitTpl #[eqAttr, tblName])
    let wpTpl :=
      "theorem $0_get_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n    \
       {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n    \
       {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n    \
       {k : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.Ty.bool] →\n      \
       LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n    \
       (hi : idx.val.toNat < $0_vals.length)\n    \
       (hk : LeanQbe.T.wp Γ Q X (k ($0_vals[idx.val.toNat]'hi, ())) m) :\n    \
       LeanQbe.T.wp Γ Q X\n      \
       (.let_ (LeanQbe.T.Op.mk (.lshr LeanQbe.T.i64) (.imm $0_packed, idx, ())) fun p1 =>\n       \
       .let_ (LeanQbe.T.Op.mk (.and LeanQbe.T.i64) (.var p1.1, .imm 1#64, ())) fun p2 =>\n       \
       .let_ (LeanQbe.T.Op.mk (.cmp .ne LeanQbe.T.i64 LeanQbe.T.Ty.bool rfl)\n         \
       (.var p2.1, .imm 0#64, ())) k) m := by\n  \
       refine LeanQbe.T.wp_lshr _ _ _ fun v1 hv1 => ?_\n  \
       refine LeanQbe.T.wp_and _ _ _ fun v2 hv2 => ?_\n  \
       refine LeanQbe.T.wp_ne _ _ _ fun c hc => ?_\n  \
       rw [LeanQbe.T.Arg.val_imm] at hv1\n  \
       rw [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm] at hv2\n  \
       rw [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm] at hc\n  \
       subst hv1; subst hv2\n  \
       have hne : c = ((($0_packed >>> (idx.val.toNat % 64)) &&& 1#64) != 0#64) := by\n    \
       simp only [bne] at hc ⊢; exact hc\n  \
       rw [hne, $0_packed_get idx.val hi]\n  \
       exact hk"
    elabGeneratedConstCmd (substT wpTpl #[tblName])

@[noinline] private def elabU64PackedTable (tblName expAttr eqAttr : String)
    (hasWp : Bool) : CommandElabM Unit := do
  let lkTpl :=
    "$0def $1_lookup (idx : BitVec 64) : BitVec 64 :=\n  \
     $1_packed >>> ((idx <<< 6).toNat % 64)"
  elabGeneratedConstCmd (substT lkTpl #[expAttr, tblName])
  if hasWp then
    let getTpl :=
      "$0 theorem $1_packed_get (i : BitVec 64)\n    \
       (hi : i.toNat < $1_vals.length) :\n    \
       ($1_packed >>> ((i <<< 6).toNat % 64)) =\n      \
       $1_vals[i.toNat]'hi := by\n  \
       have hp : $1_packed = LeanQbe.T.Frontend.C0.packBvList 64 $1_vals := by decide\n  \
       rw [hp]\n  \
       exact LeanQbe.T.Frontend.C0.packBvList_get_shl_64 $1_vals (by decide) i hi"
    elabGeneratedConstCmd (substT getTpl #[eqAttr, tblName])
    let wpTpl :=
      "theorem $0_get_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n    \
       {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n    \
       {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n    \
       {k : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.i64] →\n      \
       LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n    \
       (hi : idx.val.toNat < $0_vals.length)\n    \
       (hk : LeanQbe.T.wp Γ Q X (k ($0_vals[idx.val.toNat]'hi, ())) m) :\n    \
       LeanQbe.T.wp Γ Q X\n      \
       (.let_ (LeanQbe.T.Op.mk (.shl LeanQbe.T.i64)\n          \
       (idx, .imm (BitVec.ofNat 64 6), ())) fun p1 =>\n       \
       .let_ (LeanQbe.T.Op.mk (.lshr LeanQbe.T.i64)\n          \
       (.imm $0_packed, .var p1.1, ())) k) m := by\n  \
       refine LeanQbe.T.wp_shl _ _ _ fun v1 hv1 => ?_\n  \
       refine LeanQbe.T.wp_lshr _ _ _ fun v2 hv2 => ?_\n  \
       rw [LeanQbe.T.Arg.val_imm] at hv1\n  \
       rw [LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val_var] at hv2\n  \
       have hsh : (BitVec.ofNat 64 6).toNat % 64 = 6 := rfl\n  \
       rw [hsh] at hv1\n  \
       subst hv2; subst hv1\n  \
       rw [$0_packed_get idx.val hi]\n  \
       exact hk"
    elabGeneratedConstCmd (substT wpTpl #[tblName])

@[noinline] private def elabSub64PackedTable (tblName expAttr eqAttr elemTyStr : String)
    (w sh : Nat) (hasWp : Bool) : CommandElabM Unit := do
  let ws := toString w
  let shs := toString sh
  let lkTpl :=
    "$0def $1_lookup (idx : BitVec 64) : BitVec $2 :=\n  \
     ($1_packed >>> ((idx <<< $3).toNat % 64)).setWidth $2"
  elabGeneratedConstCmd (substT lkTpl #[expAttr, tblName, ws, shs])
  if hasWp then
    let getTpl :=
      "$0 theorem $1_packed_get (i : BitVec 64)\n    \
       (hi : i.toNat < $1_vals.length) :\n    \
       ($1_packed >>> ((i <<< $3).toNat % 64)).setWidth $2 =\n      \
       $1_vals[i.toNat]'hi := by\n  \
       have hp : $1_packed = LeanQbe.T.Frontend.C0.packBvList $2 $1_vals := by decide\n  \
       rw [hp]\n  \
       exact LeanQbe.T.Frontend.C0.packBvList_get_shl (w := $2) (sh := $3)\n    \
       (by decide) rfl $1_vals (by decide) i hi"
    elabGeneratedConstCmd (substT getTpl #[eqAttr, tblName, ws, shs])
    let wpTpl :=
      "theorem $0_get_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n    \
       {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n    \
       {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n    \
       {k : LeanQbe.T.Tup LeanQbe.T.Val [$1] →\n      \
       LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n    \
       (hi : idx.val.toNat < $0_vals.length)\n    \
       (hk : LeanQbe.T.wp Γ Q X (k ($0_vals[idx.val.toNat]'hi, ())) m) :\n    \
       LeanQbe.T.wp Γ Q X\n      \
       (.let_ (LeanQbe.T.Op.mk (.shl LeanQbe.T.i64)\n          \
       (idx, .imm (BitVec.ofNat 64 $3), ())) fun p1 =>\n       \
       .let_ (LeanQbe.T.Op.mk (.lshr LeanQbe.T.i64)\n          \
       (.imm $0_packed, .var p1.1, ())) fun p2 =>\n       \
       .let_ (LeanQbe.T.Op.mk (.trunc 64 $2) (.var p2.1, ())) k) m := by\n  \
       refine LeanQbe.T.wp_shl _ _ _ fun v1 hv1 => ?_\n  \
       refine LeanQbe.T.wp_lshr _ _ _ fun v2 hv2 => ?_\n  \
       refine LeanQbe.T.wp_trunc (by decide) _ _ fun v3 hv3 => ?_\n  \
       rw [LeanQbe.T.Arg.val_imm] at hv1\n  \
       rw [LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val_var] at hv2\n  \
       rw [LeanQbe.T.Arg.val_var] at hv3\n  \
       have hsh : (BitVec.ofNat 64 $3).toNat % 64 = $3 := rfl\n  \
       rw [hsh] at hv1\n  \
       subst hv3; subst hv2; subst hv1\n  \
       rw [$0_packed_get idx.val hi]\n  \
       exact hk"
    elabGeneratedConstCmd (substT wpTpl #[tblName, elemTyStr, ws, shs])

@[noinline] private def elabTreeTable (ns : Name) (tbl : ResolvedConstTable)
    (expAttr elemTyStr retTyStr : String) (forceExpose hasWp : Bool) : CommandElabM Unit := do
  let tblName := tbl.name
  let len := tbl.vals.length
  let w := tbl.elemBits
  let (treeExpr, treeTy) := buildConstTreeExpr tbl.vals w tbl.isBool
  let treeName := ns ++ Name.mkSimple (tblName ++ "_tree")
  liftCoreM <| addExposedDecl treeName treeTy treeExpr forceExpose (pruneLcnf := some true)
  let defElt := if tbl.isBool then "false" else s!"(0 : BitVec {w})"
  let lkTpl :=
    "$0def $1_lookup (idx : BitVec 64) : $2 :=\n  $1_vals[idx.toNat]?.getD $3"
  elabGeneratedConstCmd (substT lkTpl #[expAttr, tblName, retTyStr, defElt])
  if hasWp then
    let (wpBody, _) := genTreeWpProofGo tblName w tbl.isBool tbl.vals len 0 len 0
    let treeWpTpl :=
      "theorem $0_tree_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n    \
       {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n    \
       {J : LeanQbe.T.Cont [$1]} {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n    \
       (hi : idx.val.toNat < $0_vals.length)\n    \
       (hJ : J ($0_vals[idx.val.toNat]'hi, ()) m) :\n    \
       LeanQbe.T.wp Γ Q X ($0_tree J idx) m := by\n  \
       have hi_len : idx.val.toNat < $2 := by\n    \
       simpa only [$0_vals_length] using hi\n  \
       unfold $0_tree\n\
       $3"
    elabGeneratedConstCmd (substT treeWpTpl #[tblName, elemTyStr, toString len, wpBody])
    let getWpTpl :=
      "theorem $0_get_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n    \
       {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n    \
       {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [[$1]] →\n      \
       LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [[$1]]}\n    \
       {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n    \
       (hi : idx.val.toNat < $0_vals.length)\n    \
       (hbody : ∀ (J : LeanQbe.T.Cont [$1]),\n      \
       LeanQbe.T.wp Γ Q X\n        \
       (LeanQbe.T.Blocks.get (bodies (J, ())) .here ($0_vals[idx.val.toNat]'hi, ())) m) :\n    \
       LeanQbe.T.wp Γ Q X\n      \
       (.group (sig := [[$1]]) bodies (fun Js => $0_tree Js.1 idx)) m :=\n  \
       LeanQbe.T.wp_join_group\n    \
       (fun xs m' => xs = ($0_vals[idx.val.toNat]'hi, ()) ∧ m' = m)\n    \
       (fun J xs m' ⟨hxs, hm'⟩ => hxs ▸ hm' ▸ hbody J)\n    \
       (fun J hJ => $0_tree_wp hi (hJ _ _ ⟨rfl, rfl⟩))"
    elabGeneratedConstCmd (substT getWpTpl #[tblName, elemTyStr])

/-- Emit Lean defs & WP theorems for one resolved `static const` table.
`<tbl>_vals` is NEVER forced-exposed; a `@[simp]` `<tbl>_vals_length` theorem is emitted instead.
When `asRodata := true`, emits `<tbl>_rodata : RodataDef` for first-class `.rodata` lowering
instead of inline bit-packing or `.ult` decision-tree theorems. -/
public def elabConstTableDecls (ns : Name) (tbl : ResolvedConstTable)
    (forceExpose hasWp : Bool) (asRodata : Bool := false) : CommandElabM Unit := do
  let tblName := tbl.name
  let valsName := ns ++ Name.mkSimple (tblName ++ "_vals")
  let len := tbl.vals.length
  let w := tbl.elemBits
  let wE := mkNatLit w
  let (valsTy, valsExpr, elemTyStr, retTyStr) :=
    if tbl.isBool then
      let bTy := Lean.mkConst ``Bool
      let vTy := mkApp (Lean.mkConst ``List [.zero]) bTy
      let es := mkConstValExprs true wE tbl.vals []
      (vTy, listLit bTy es, "LeanQbe.T.Ty.bool", "Bool")
    else
      let bvTy := mkApp (Lean.mkConst ``BitVec) wE
      let vTy := mkApp (Lean.mkConst ``List [.zero]) bvTy
      let es := mkConstValExprs false wE tbl.vals []
      (vTy, listLit bvTy es, s!"(LeanQbe.T.Ty.bits {w})", s!"BitVec {w}")
  liftCoreM <| addExposedDecl valsName valsTy valsExpr false
  let isPubScope := (← getScope).isPublic
  let homAttr := if isPubScope then "@[simp, grind hom]" else "@[simp, local grind hom]"
  let eqAttr := if isPubScope then "@[grind =]" else "@[local grind =]"
  let boolSimpAttr := if isPubScope then "@[simp]" else "@[local simp]"
  elabGeneratedConstCmd <|
    s!"{homAttr} theorem {tblName}_vals_length : {tblName}_vals.length = {len} := by rfl"
  if asRodata then
    let eb := if tbl.isBool then 1 else w / 8
    let bs := packRodataBytes eb tbl.vals ByteArray.empty
    let rd : RodataDef := RodataDef.ofBytes tblName bs (max 1 eb) false
    let rdName := ns ++ Name.mkSimple (tblName ++ "_rodata")
    liftCoreM <| addExposedDecl rdName (Lean.mkConst ``LeanQbe.T.RodataDef)
      (rodataDefToExpr rd) forceExpose
    return
  let expAttr := if forceExpose then "@[expose] " else ""
  let totalBits := len * w
  if totalBits ≤ 64 then
    let packedBv := packBvListNat w tbl.vals
    let packedName := ns ++ Name.mkSimple (tblName ++ "_packed")
    let packedTy := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
    let packedExpr := bvNatLit (mkNatLit 64) packedBv.toNat
    liftCoreM <| addExposedDecl packedName packedTy packedExpr forceExpose
    let sh := if w == 1 then 0 else if w == 8 then 3 else if w == 16 then 4
      else if w == 32 then 5 else if w == 64 then 6 else 0
    if tbl.isBool then
      elabBoolPackedTable tblName expAttr eqAttr boolSimpAttr hasWp
    else if w == 64 then
      elabU64PackedTable tblName expAttr eqAttr hasWp
    else
      elabSub64PackedTable tblName expAttr eqAttr elemTyStr w sh hasWp
  else
    elabTreeTable ns tbl expAttr elemTyStr retTyStr forceExpose hasWp

end

end LeanQbe.T.Frontend.C0
