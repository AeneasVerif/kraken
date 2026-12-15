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

public section

namespace LeanQbe.T.Frontend.C0

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Notation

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
    simp [getBitSlice]
  | cons x xs ih =>
    intro base acc b hb
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih (base + 1) _ b hb]
    have hcur : (acc ||| (x.setWidth 64 <<< (base * w))).getLsbD b =
        (acc.getLsbD b ||
          (if base * w ≤ b ∧ b < base * w + w then x.getLsbD (b - base * w) else false)) := by
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      by_cases h1 : base * w ≤ b
      · have hnotlt : ¬(b < base * w) := by omega
        have h64 : b - base * w < 64 := by omega
        by_cases h2 : b < base * w + w
        · simp [hb, h1, h2, hnotlt, h64]
        · have hge : w ≤ b - base * w := by omega
          have hfalse : x.getLsbD (b - base * w) = false := BitVec.getLsbD_of_ge x _ hge
          simp [hb, h1, h2, hnotlt, h64, hfalse]
      · have hlt : b < base * w := by omega
        simp [hb, h1, hlt]
    rw [hcur, Bool.or_assoc]
    congr 1
    by_cases hw : w = 0
    · subst hw; simp [getBitSlice]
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
    · have hnot1 : ¬(base * w + w ≤ b) := by omega
      have hall : base * w ≤ b ∧ b < base * w + w + xs.length * w := by omega
      have hdiv : (b - base * w) / w = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : (b - base * w) % w = b - base * w := Nat.mod_eq_of_lt (by omega)
      simp [hhead, hnot1, hall, hdiv, hmod]
    · by_cases htail : base * w + w ≤ b ∧ b < base * w + w + xs.length * w
      · have hnb : ¬(b < base * w + w) := by omega
        have hall : base * w ≤ b ∧ b < base * w + w + xs.length * w := by omega
        have hdiv : (b - base * w) / w = (b - (base * w + w)) / w + 1 := by
          rw [show b - base * w = (b - (base * w + w)) + w by omega]
          rw [Nat.add_div_right _ hwpos]
        have hmod : (b - base * w) % w = (b - (base * w + w)) % w := by
          rw [show b - base * w = (b - (base * w + w)) + w by omega]
          rw [Nat.add_mod_right]
        simp [hnb, htail, hall, hdiv, hmod]
      · have hall : ¬(base * w ≤ b ∧ b < base * w + w + xs.length * w) := by omega
        simp [hhead, htail, hall]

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

private theorem bv64_and1_eq_ite_setWidth1 (x : BitVec 64) :
    (x &&& 1#64) = if x.setWidth 1 == 1#1 then 1#64 else 0#64 := by
  by_cases h0 : x.getLsbD 0
  · have ha : x &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => simp [h0]
      | succ k => simp [BitVec.getLsbD_and]
    have hb : x.setWidth 1 = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have : i = 0 := by omega
      subst this; simp [h0]
    simp [ha, hb]
  · have ha : x &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => simpa using h0
      | succ k => simp [BitVec.getLsbD_and]
    have hb : x.setWidth 1 = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have : i = 0 := by omega
      subst this; simpa using h0
    simp [ha, hb]

private theorem bv64_and1_ne0_iff_setWidth1 (x : BitVec 64) :
    ((x &&& 1#64) != 0#64) = (x.setWidth 1 == 1#1) := by
  rw [bv64_and1_eq_ite_setWidth1]
  cases (x.setWidth 1 == 1#1) <;> decide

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

/-! ## Shared Declaration Emitter & Inline Const-Table Elaboration -/

/-- Snapshot current pure LCNF `baseExt`/`monoExt` and `auxDeclCacheExt` states before compiling
a PHOAS declaration. -/
private meta def snapshotLcnfState : CoreM (
    Lean.Compiler.LCNF.DeclExtState .pure ×
    Lean.Compiler.LCNF.DeclExtState .pure ×
    (List Lean.Compiler.LCNF.AuxDeclCacheKey ×
      PersistentHashMap Lean.Compiler.LCNF.AuxDeclCacheKey Name)) := do
  let env ← getEnv
  return (Lean.Compiler.LCNF.baseExt.getState env,
    Lean.Compiler.LCNF.monoExt.getState env,
    Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.getState env)

/-- Add a non-polymorphic definition, optionally compile it, and enable realizations.
* `forceExpose := true` exports the body even outside an `@[expose]` section (so downstream
  `module` proofs can unfold it).
* `compile := false` skips `compileDecl` completely and marks `name` `noncomputable` (`0` LCNF,
  `.ir`, or `.c` output).
* `pruneLcnf`: when `some true` (or `none` on a `LeanQbe.T.Func` body), compiles `name` so
  `.ir`/`.c` and runtime `reifyFunc` keep working, then restores `baseExt`, `monoExt`, and
  `auxDeclCacheExt` to their pre-compile snapshot (`0` pure LCNF AST bloat in `.olean.private`,
  no synthetic `.extern [.opaque]` stubs, and exact `Std3Guard`/`AuditAxioms` IR parity). -/
meta def addExposedDecl (name : Name) (type value : Lean.Expr) (forceExpose : Bool := false)
    (compile : Bool := true) (pruneLcnf : Option Bool := none) : CoreM Unit := do
  let decl := .defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe
  }
  addDecl decl (forceExpose := forceExpose)
  let doPrune := pruneLcnf.getD (type.isAppOfArity ``LeanQbe.T.Func 2)
  if !compile then
    modifyEnv (Lean.addNoncomputable · name)
  else if doPrune then
    withOptions (Elab.async.set · false) do
      let (baseBefore, monoBefore, auxBefore) ← snapshotLcnfState
      compileDecl decl
      modifyEnv fun env =>
        let env := Lean.Compiler.LCNF.baseExt.setState env baseBefore
        let env := Lean.Compiler.LCNF.monoExt.setState env monoBefore
        Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState env auxBefore
  else
    compileDecl decl
  enableRealizationsForConst name

private meta def elabGeneratedConstCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_const_table>" with
  | .ok stx => elabCommand stx
  | .error err =>
    throwError "c0 const table: generated code does not parse: {err}\n{src}"

private meta def constElemTyExpr (elemBits : Nat) (isBool : Bool) : Lean.Expr :=
  if isBool then boolTyExpr
  else match elemBits with
    | 8 => i8TyExpr
    | 16 => i16TyExpr
    | 32 => i32TyExpr
    | 64 => i64TyExpr
    | n => mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) (mkNatLit n)

private meta def constElemValExpr (elemBits : Nat) (isBool : Bool) (entry : Nat) : Lean.Expr :=
  if isBool then Lean.mkConst (if entry != 0 then ``Bool.true else ``Bool.false)
  else bvNatLit (mkNatLit elemBits) entry

/-- Directly build the balanced `.ult` PHOAS `Lean.Expr` matching `buildConstTableTreeLExpr`. -/
private meta def buildConstTreeExprM (vals : List Nat) (elemBits : Nat) (isBool : Bool) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let vSort := Lean.Expr.forallE `t tyConst (.sort 1) .default
  let lSort := Lean.Expr.forallE `ts listTyConst (.sort 1) .default
  withLocalDecl `V .implicit vSort fun V =>
  withLocalDecl `L .implicit lSort fun L =>
  withLocalDecl `rs .implicit listTyConst fun rsExpr => do
    let ltE := constElemTyExpr elemBits isBool
    let tsE := listLit tyConst [ltE]
    let contTy := mkApp L tsE
    let idxTy := mkApp2 (Lean.mkConst ``LeanQbe.T.Arg) V i64TyExpr
    withLocalDeclD `J contTy fun jFVar =>
    withLocalDeclD `idx idxTy fun idxFVar => do
      let argF := mkArgApp V
      let rsBoolE := listLit tyConst [boolTyExpr]
      let sigI64E := listLit tyConst [i64TyExpr, i64TyExpr]
      let codeUlt := mkApp4 (Lean.mkConst ``LeanQbe.T.OpCode.cmp)
        (Lean.mkConst ``LeanQbe.T.CmpOp.ult) i64TyExpr boolTyExpr (mkMaskEqRefl boolTyExpr)
      let pTupTy := mkTupTy tyConst V [boolTyExpr]
      let p1Ref := mkTypedProj tyConst V [boolTyExpr] (.bvar 0) 0
      let cVarArg := mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) V boolTyExpr p1Ref
      let rec go (lo hi : Nat) : Lean.Expr :=
        if h : lo + 1 ≥ hi then
          let valE := constElemValExpr elemBits isBool vals[lo]!
          let immE := mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) V ltE valE
          let argsE := mkTupElems tyConst argF [ltE] [immE]
          mkAppN (Lean.mkConst ``LeanQbe.T.Expr.jump) #[V, L, rsExpr, tsE, jFVar, argsE]
        else
          let mid := (lo + hi) / 2
          let tBranch := go lo mid
          let eBranch := go mid hi
          let midImm := mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) V i64TyExpr
            (bvNatLit (mkNatLit 64) mid)
          let argsE := mkTupElems tyConst argF [i64TyExpr, i64TyExpr] [idxFVar, midImm]
          let opE := mkAppN (Lean.mkConst ``LeanQbe.T.Op.mk)
            #[V, rsBoolE, sigI64E, codeUlt, argsE]
          let jnzE := mkAppN (Lean.mkConst ``LeanQbe.T.Expr.jnz)
            #[V, L, rsExpr, cVarArg, tBranch, eBranch]
          let lamE := Lean.Expr.lam `p pTupTy jnzE .default
          mkAppN (Lean.mkConst ``LeanQbe.T.Expr.let_) #[V, L, rsExpr, rsBoolE, opE, lamE]
      termination_by hi - lo
      decreasing_by all_goals omega
      let body := go 0 vals.length
      let valExpr ← mkLambdaFVars #[V, L, rsExpr, jFVar, idxFVar] body
      let resTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Expr) V L rsExpr
      let typeExpr ← mkForallFVars #[V, L, rsExpr, jFVar, idxFVar] resTy
      pure (valExpr, typeExpr)

private meta partial def genTreeWpProof (tblName : String) (elemBits : Nat) (isBool : Bool)
    (vals : List Nat) (lo hi nodeId : Nat) : String × Nat :=
  if lo + 1 ≥ hi then
    let v := vals[lo]!
    let elemStr :=
      if isBool then (if v != 0 then "true" else "false")
      else s!"BitVec.ofNat {elemBits} {v}"
    let lines :=
      "  rw [LeanQbe.T.wp_jump]\n" ++
      s!"  have hv : {tblName}_vals[idx.val.toNat]'hi = {elemStr} := by\n" ++
      "    generalize hk_idx : idx.val.toNat = k_idx at *\n" ++
      s!"    have hk_eq : k_idx = {lo} := by omega\n" ++
      "    subst hk_eq\n" ++
      "    rfl\n" ++
      "  simp only [LeanQbe.T.vals_cons, LeanQbe.T.vals_nil, LeanQbe.T.Arg.val_imm]\n" ++
      s!"  change J ({elemStr}, ()) m\n" ++
      "  rw [← hv]\n" ++
      "  exact hJ\n"
    (lines, nodeId)
  else
    let mid := (lo + hi) / 2
    let nid := nodeId + 1
    let (leftStr, n1) := genTreeWpProof tblName elemBits isBool vals lo mid nid
    let (rightStr, n2) := genTreeWpProof tblName elemBits isBool vals mid hi n1
    let indent2 := fun (s : String) =>
      String.intercalate "\n" ((s.splitOn "\n").filter (· != "") |>.map ("  " ++ ·))
    let body :=
      s!"  refine LeanQbe.T.wp_ult _ _ _ fun c_{nid} hc_{nid} => ?_\n" ++
      "  rw [LeanQbe.T.wp_jnz]\n" ++
      s!"  refine ⟨fun hcT_{nid} => ?_, fun hcF_{nid} => ?_⟩\n" ++
      "  ·\n" ++
      s!"    have hlt_{nid} : idx.val.toNat < {mid} := by\n" ++
      s!"      rw [LeanQbe.T.Arg.val_var] at hcT_{nid}\n" ++
      s!"      have hc' : c_{nid} = true := hcT_{nid}\n" ++
      s!"      rw [hc', LeanQbe.T.Arg.val_imm] at hc_{nid}\n" ++
      s!"      have hc'' : decide (idx.val.toNat < {mid}) = true :=\n" ++
      s!"        by simpa using hc_{nid}.symm\n" ++
      "      exact of_decide_eq_true hc''\n" ++
      indent2 leftStr ++ "\n" ++
      "  ·\n" ++
      s!"    have hge_{nid} : {mid} ≤ idx.val.toNat := by\n" ++
      s!"      rw [LeanQbe.T.Arg.val_var] at hcF_{nid}\n" ++
      s!"      have hc' : c_{nid} = false := hcF_{nid}\n" ++
      s!"      rw [hc', LeanQbe.T.Arg.val_imm] at hc_{nid}\n" ++
      s!"      have hc'' : decide (idx.val.toNat < {mid}) = false :=\n" ++
      s!"        by simpa using hc_{nid}.symm\n" ++
      "      exact Nat.le_of_not_lt (of_decide_eq_false hc'')\n" ++
      indent2 rightStr ++ "\n"
    (body, n2)

/-- Build a kernel-reducible `Lean.Expr` of type `ByteArray` from a `ByteArray`. -/
meta def byteArrayToExpr (bs : ByteArray) : Lean.Expr :=
  let u8Ty := Lean.mkConst ``UInt8
  let elems := bs.data.toList.map fun b =>
    mkApp (Lean.mkConst ``UInt8.ofNat) (mkNatLit b.toNat)
  let arrE := mkApp2 (Lean.mkConst ``Array.mk [.zero]) u8Ty (listLit u8Ty elems)
  mkApp (Lean.mkConst ``ByteArray.mk) arrE

/-- Build a kernel-reducible `Lean.Expr` of type `LeanQbe.T.RodataItem`. -/
meta def rodataItemToExpr : RodataItem → Lean.Expr
  | .bytes bs => mkApp (Lean.mkConst ``LeanQbe.T.RodataItem.bytes) (byteArrayToExpr bs)
  | .zero n => mkApp (Lean.mkConst ``LeanQbe.T.RodataItem.zero) (mkNatLit n)
  | .fnPtr sym => mkApp (Lean.mkConst ``LeanQbe.T.RodataItem.fnPtr) (mkStrLit sym)
  | .roPtr sym add =>
    let addE := mkApp (Lean.mkConst ``Int64.ofInt) (mkIntLit add.toInt)
    mkApp2 (Lean.mkConst ``LeanQbe.T.RodataItem.roPtr) (mkStrLit sym) addE

/-- Build a kernel-reducible `Lean.Expr` of type `LeanQbe.T.RodataDef`. -/
meta def rodataDefToExpr (d : RodataDef) : Lean.Expr :=
  let itemsE := listLit (Lean.mkConst ``LeanQbe.T.RodataItem) (d.items.map rodataItemToExpr)
  let globE := Lean.mkConst (if d.isGlobal then ``Bool.true else ``Bool.false)
  mkApp4 (Lean.mkConst ``LeanQbe.T.RodataDef.mk) (mkStrLit d.name) (mkNatLit d.align) itemsE globE

/-- Emit Lean defs & WP theorems for one resolved `static const` table.
`<tbl>_vals` is NEVER forced-exposed; a `@[simp]` `<tbl>_vals_length` theorem is emitted instead.
When `asRodata := true`, emits `<tbl>_rodata : RodataDef` for first-class `.rodata` lowering
instead of inline bit-packing or `.ult` decision-tree theorems. -/
meta def elabConstTableDecls (ns : Name) (tbl : ResolvedConstTable)
    (forceExpose hasWp : Bool) (asRodata : Bool := false) : CommandElabM Unit := do
  let tblName := tbl.name
  let valsName := ns ++ Name.mkSimple (tblName ++ "_vals")
  let len := tbl.vals.length
  let w := tbl.elemBits
  let (valsTy, valsExpr, elemTyStr, retTyStr) ←
    if tbl.isBool then
      let bTy := Lean.mkConst ``Bool
      let vTy := mkApp (Lean.mkConst ``List [.zero]) bTy
      let es := tbl.vals.map fun n => Lean.mkConst (if n != 0 then ``Bool.true else ``Bool.false)
      pure (vTy, listLit bTy es, "LeanQbe.T.Ty.bool", "Bool")
    else
      let bvTy := mkApp (Lean.mkConst ``BitVec) (mkNatLit w)
      let vTy := mkApp (Lean.mkConst ``List [.zero]) bvTy
      let es := tbl.vals.map fun n => bvNatLit (mkNatLit w) n
      pure (vTy, listLit bvTy es, s!"(LeanQbe.T.Ty.bits {w})", s!"BitVec {w}")
  liftCoreM <| addExposedDecl valsName valsTy valsExpr false
  let isPubScope := (← getScope).isPublic
  let homAttr := if isPubScope then "@[simp, grind hom]" else "@[simp, local grind hom]"
  let eqAttr := if isPubScope then "@[grind =]" else "@[local grind =]"
  let boolSimpAttr := if isPubScope then "@[simp]" else "@[local simp]"
  elabGeneratedConstCmd <|
    s!"{homAttr} theorem {tblName}_vals_length : {tblName}_vals.length = {len} := by rfl"
  if asRodata then
    let eb := if tbl.isBool then 1 else w / 8
    let bs := tbl.vals.foldl (fun acc v =>
      (List.range eb).foldl (fun bAcc k =>
        bAcc.push (UInt8.ofNat ((v >>> (8 * k)) &&& 0xFF))) acc) ByteArray.empty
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
    let sh := match w with | 1 => 0 | 8 => 3 | 16 => 4 | 32 => 5 | 64 => 6 | _ => 0
    if tbl.isBool then
      elabGeneratedConstCmd <|
        s!"{expAttr}def {tblName}_lookup (idx : BitVec 64) : Bool :=\n" ++
        s!"  (({tblName}_packed >>> (idx.toNat % 64)) &&& 1#64) != 0#64"
      if hasWp then
        -- `grind =` rejects `!= 0#64` (`[not (decide _ _)]`), so stamp `@[simp]` on
        -- `_packed_get` and `@[grind =]` on the `&&& 1#64` companion `_packed_bit`.
        elabGeneratedConstCmd <|
          s!"{boolSimpAttr} theorem {tblName}_packed_get (i : BitVec 64)\n" ++
          s!"    (hi : i.toNat < {tblName}_vals.length) :\n" ++
          s!"    ((({tblName}_packed >>> (i.toNat % 64)) &&& 1#64) != 0#64) =\n" ++
          s!"      {tblName}_vals[i.toNat]'hi := by\n" ++
          s!"  have hp : {tblName}_packed = LeanQbe.T.Frontend.C0.packBvList 1\n" ++
          s!"      ({tblName}_vals.map fun b => if b then 1#1 else 0#1) := by decide\n" ++
          "  rw [hp]\n" ++
          s!"  exact LeanQbe.T.Frontend.C0.packBvList_get_bool {tblName}_vals (by decide) i hi"
        elabGeneratedConstCmd <|
          s!"{eqAttr} theorem {tblName}_packed_bit (i : BitVec 64)\n" ++
          s!"    (hi : i.toNat < {tblName}_vals.length) :\n" ++
          s!"    (({tblName}_packed >>> (i.toNat % 64)) &&& 1#64) =\n" ++
          s!"      if {tblName}_vals[i.toNat]'hi then 1#64 else 0#64 := by\n" ++
          s!"  have hp : {tblName}_packed = LeanQbe.T.Frontend.C0.packBvList 1\n" ++
          s!"      ({tblName}_vals.map fun b => if b then 1#1 else 0#1) := by decide\n" ++
          "  rw [hp]\n" ++
          s!"  exact LeanQbe.T.Frontend.C0.packBvList_get_bool_and1 {tblName}_vals (by decide) i hi"
        elabGeneratedConstCmd <|
          "theorem " ++ tblName ++ "_get_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n" ++
          "    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n" ++
          "    {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
          "    {k : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.Ty.bool] →\n" ++
          "      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n" ++
          s!"    (hi : idx.val.toNat < {tblName}_vals.length)\n" ++
          s!"    (hk : LeanQbe.T.wp Γ Q X (k ({tblName}_vals[idx.val.toNat]'hi, ())) m) :\n" ++
          "    LeanQbe.T.wp Γ Q X\n" ++
          s!"      (.let_ (LeanQbe.T.Op.mk (.lshr LeanQbe.T.i64) " ++
          s!"(.imm {tblName}_packed, idx, ())) fun p1 =>\n" ++
          "       .let_ (LeanQbe.T.Op.mk (.and LeanQbe.T.i64) " ++
          "(.var p1.1, .imm 1#64, ())) fun p2 =>\n" ++
          "       .let_ (LeanQbe.T.Op.mk (.cmp .ne LeanQbe.T.i64 LeanQbe.T.Ty.bool rfl)\n" ++
          "         (.var p2.1, .imm 0#64, ())) k) m := by\n" ++
          "  refine LeanQbe.T.wp_lshr _ _ _ fun v1 hv1 => ?_\n" ++
          "  refine LeanQbe.T.wp_and _ _ _ fun v2 hv2 => ?_\n" ++
          "  refine LeanQbe.T.wp_ne _ _ _ fun c hc => ?_\n" ++
          "  rw [LeanQbe.T.Arg.val_imm] at hv1\n" ++
          "  rw [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm] at hv2\n" ++
          "  rw [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm] at hc\n" ++
          "  subst hv1; subst hv2\n" ++
          s!"  have hne : c = ((({tblName}_packed >>> (idx.val.toNat % 64)) &&& 1#64) " ++
          "!= 0#64) := by\n" ++
          "    simp only [bne] at hc ⊢; exact hc\n" ++
          "  rw [hne, " ++ tblName ++ "_packed_get idx.val hi]\n" ++
          "  exact hk"
    else if w == 64 then
      elabGeneratedConstCmd <|
        s!"{expAttr}def {tblName}_lookup (idx : BitVec 64) : BitVec 64 :=\n" ++
        s!"  {tblName}_packed >>> ((idx <<< 6).toNat % 64)"
      if hasWp then
        elabGeneratedConstCmd <|
          s!"{eqAttr} theorem {tblName}_packed_get (i : BitVec 64)\n" ++
          s!"    (hi : i.toNat < {tblName}_vals.length) :\n" ++
          s!"    ({tblName}_packed >>> ((i <<< 6).toNat % 64)) =\n" ++
          s!"      {tblName}_vals[i.toNat]'hi := by\n" ++
          s!"  have hp : {tblName}_packed = " ++
          s!"LeanQbe.T.Frontend.C0.packBvList 64 {tblName}_vals := by decide\n" ++
          "  rw [hp]\n" ++
          s!"  exact LeanQbe.T.Frontend.C0.packBvList_get_shl_64 " ++
          s!"{tblName}_vals (by decide) i hi"
        elabGeneratedConstCmd <|
          "theorem " ++ tblName ++ "_get_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n" ++
          "    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n" ++
          "    {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
          "    {k : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.i64] →\n" ++
          "      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n" ++
          s!"    (hi : idx.val.toNat < {tblName}_vals.length)\n" ++
          s!"    (hk : LeanQbe.T.wp Γ Q X (k ({tblName}_vals[idx.val.toNat]'hi, ())) m) :\n" ++
          "    LeanQbe.T.wp Γ Q X\n" ++
          "      (.let_ (LeanQbe.T.Op.mk (.shl LeanQbe.T.i64)\n" ++
          "          (idx, .imm (BitVec.ofNat 64 6), ())) fun p1 =>\n" ++
          "       .let_ (LeanQbe.T.Op.mk (.lshr LeanQbe.T.i64)\n" ++
          s!"          (.imm {tblName}_packed, .var p1.1, ())) k) m := by\n" ++
          "  refine LeanQbe.T.wp_shl _ _ _ fun v1 hv1 => ?_\n" ++
          "  refine LeanQbe.T.wp_lshr _ _ _ fun v2 hv2 => ?_\n" ++
          "  rw [LeanQbe.T.Arg.val_imm] at hv1\n" ++
          "  rw [LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val_var] at hv2\n" ++
          "  have hsh : (BitVec.ofNat 64 6).toNat % 64 = 6 := rfl\n" ++
          "  rw [hsh] at hv1\n" ++
          "  subst hv2; subst hv1\n" ++
          s!"  rw [{tblName}_packed_get idx.val hi]\n" ++
          "  exact hk"
    else
      elabGeneratedConstCmd <|
        s!"{expAttr}def {tblName}_lookup (idx : BitVec 64) : BitVec {w} :=\n" ++
        s!"  ({tblName}_packed >>> ((idx <<< {sh}).toNat % 64)).setWidth {w}"
      if hasWp then
        elabGeneratedConstCmd <|
          s!"{eqAttr} theorem {tblName}_packed_get (i : BitVec 64)\n" ++
          s!"    (hi : i.toNat < {tblName}_vals.length) :\n" ++
          s!"    ({tblName}_packed >>> ((i <<< {sh}).toNat % 64)).setWidth {w} =\n" ++
          s!"      {tblName}_vals[i.toNat]'hi := by\n" ++
          s!"  have hp : {tblName}_packed = " ++
          s!"LeanQbe.T.Frontend.C0.packBvList {w} {tblName}_vals := by decide\n" ++
          "  rw [hp]\n" ++
          s!"  exact LeanQbe.T.Frontend.C0.packBvList_get_shl (w := {w}) (sh := {sh})\n" ++
          s!"    (by decide) rfl {tblName}_vals (by decide) i hi"
        elabGeneratedConstCmd <|
          "theorem " ++ tblName ++ "_get_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n" ++
          "    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n" ++
          "    {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
          "    {k : LeanQbe.T.Tup LeanQbe.T.Val [" ++ elemTyStr ++ "] →\n" ++
          "      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n" ++
          s!"    (hi : idx.val.toNat < {tblName}_vals.length)\n" ++
          s!"    (hk : LeanQbe.T.wp Γ Q X (k ({tblName}_vals[idx.val.toNat]'hi, ())) m) :\n" ++
          "    LeanQbe.T.wp Γ Q X\n" ++
          "      (.let_ (LeanQbe.T.Op.mk (.shl LeanQbe.T.i64)\n" ++
          s!"          (idx, .imm (BitVec.ofNat 64 {sh}), ())) fun p1 =>\n" ++
          "       .let_ (LeanQbe.T.Op.mk (.lshr LeanQbe.T.i64)\n" ++
          s!"          (.imm {tblName}_packed, .var p1.1, ())) fun p2 =>\n" ++
          s!"       .let_ (LeanQbe.T.Op.mk (.trunc 64 {w}) (.var p2.1, ())) k) m := by\n" ++
          "  refine LeanQbe.T.wp_shl _ _ _ fun v1 hv1 => ?_\n" ++
          "  refine LeanQbe.T.wp_lshr _ _ _ fun v2 hv2 => ?_\n" ++
          "  refine LeanQbe.T.wp_trunc (by decide) _ _ fun v3 hv3 => ?_\n" ++
          "  rw [LeanQbe.T.Arg.val_imm] at hv1\n" ++
          "  rw [LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val_var] at hv2\n" ++
          "  rw [LeanQbe.T.Arg.val_var] at hv3\n" ++
          s!"  have hsh : (BitVec.ofNat 64 {sh}).toNat % 64 = {sh} := rfl\n" ++
          "  rw [hsh] at hv1\n" ++
          "  subst hv3; subst hv2; subst hv1\n" ++
          s!"  rw [{tblName}_packed_get idx.val hi]\n" ++
          "  exact hk"
  else
    let (treeExpr, treeTy) ← liftTermElabM (buildConstTreeExprM tbl.vals w tbl.isBool)
    let treeName := ns ++ Name.mkSimple (tblName ++ "_tree")
    liftCoreM <| addExposedDecl treeName treeTy treeExpr forceExpose (pruneLcnf := some true)
    let defElt := if tbl.isBool then "false" else s!"(0 : BitVec {w})"
    elabGeneratedConstCmd <|
      s!"{expAttr}def {tblName}_lookup (idx : BitVec 64) : {retTyStr} :=\n" ++
      s!"  {tblName}_vals[idx.toNat]?.getD {defElt}"
    if hasWp then
      let (wpBody, _) := genTreeWpProof tblName w tbl.isBool tbl.vals 0 len 0
      elabGeneratedConstCmd <|
        "theorem " ++ tblName ++ "_tree_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n" ++
        "    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n" ++
        "    {J : LeanQbe.T.Cont [" ++ elemTyStr ++ "]}" ++
        " {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
        s!"    (hi : idx.val.toNat < {tblName}_vals.length)\n" ++
        s!"    (hJ : J ({tblName}_vals[idx.val.toNat]'hi, ()) m) :\n" ++
        s!"    LeanQbe.T.wp Γ Q X ({tblName}_tree J idx) m := by\n" ++
        s!"  have hi_len : idx.val.toNat < {len} := by\n" ++
        s!"    simpa only [{tblName}_vals_length] using hi\n" ++
        s!"  unfold {tblName}_tree\n" ++
        wpBody
      elabGeneratedConstCmd <|
        "theorem " ++ tblName ++ "_get_wp {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n" ++
        "    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}\n" ++
        "    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [[" ++ elemTyStr ++ "]] →\n" ++
        "      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [[" ++ elemTyStr ++ "]]}\n" ++
        "    {idx : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
        s!"    (hi : idx.val.toNat < {tblName}_vals.length)\n" ++
        "    (hbody : ∀ (J : LeanQbe.T.Cont [" ++ elemTyStr ++ "]),\n" ++
        "      LeanQbe.T.wp Γ Q X\n" ++
        s!"        (LeanQbe.T.Blocks.get (bodies (J, ())) .here " ++
        s!"({tblName}_vals[idx.val.toNat]'hi, ())) m) :\n" ++
        "    LeanQbe.T.wp Γ Q X\n" ++
        "      (.group (sig := [[" ++ elemTyStr ++ "]]) bodies " ++
        s!"(fun Js => {tblName}_tree Js.1 idx)) m :=\n" ++
        "  LeanQbe.T.wp_join_group\n" ++
        s!"    (fun xs m' => xs = ({tblName}_vals[idx.val.toNat]'hi, ()) ∧ m' = m)\n" ++
        "    (fun J xs m' ⟨hxs, hm'⟩ => hxs ▸ hm' ▸ hbody J)\n" ++
        s!"    (fun J hJ => {tblName}_tree_wp hi (hJ _ _ ⟨rfl, rfl⟩))"

end LeanQbe.T.Frontend.C0
