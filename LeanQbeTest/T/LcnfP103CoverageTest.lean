module

import LeanQbe.T.LeanLCNF.Sem.E2E
import LeanQbeTest.T.Common.AxiomAudit
meta import Lean
meta import LeanQbe.T.LeanLCNF.BasicElab
meta import LeanQbe.T.LeanLCNF.Lower1
meta import LeanQbe.T.Bootstrap0.Splice0
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# P1-03 First-Order Primitive & ABI Coverage Verification (`LcnfP103CoverageTest`)

Verifies end-to-end support for all P1-03 additions to `LeanLCNF`:
1. Kernel-checked `isPhase1Prim` coverage across `Array.*`, `ByteArray.*`, `Int64.*`,
   `String.Pos.Raw.*`, and `Char.*`.
2. Real Lean extraction (`lcnf_of_lean!` + `splice_lcnf_tflat!`) of `>6`-parameter (`8`-arg),
   `Array`, `ByteArray`, `Int64`, and `Char` code into `inFirstOrderFragment = true`.
3. `>6`-parameter (`8`-arg) synthetic module lowered via `lowerModule` and proved
   `ModuleOk (linkRtC0Env ...) (linkLcnfWithRtC0 ...)` via `lowerModule_moduleOk`.
4. Big-`Nat` literal (`2^65 + 7 ≥ 2^63`) rejected by `allowBigNat = false`, accepted by
   `inFirstOrderFragmentExts [] true`, lowered via `lowerModuleWithExts`, initialized cleanly
   via `OnceCellGlobalsOk.of_replicate_zero`, and proved `ModuleOk` via
   `lowerModuleWithExts_rtFfi_moduleOk`.
5. Standard-axiom purity check (`<= [propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfP103CoverageTest

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open Runtime.Spec
open Runtime.Spec.Rt
open Runtime.Spec.BigNum
open LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. `isPhase1Prim` Classifier (`Array`/`ByteArray`/`Int64`/`String.Pos.Raw`/`Char`) -/

theorem phase1Prim_array_ok :
    isPhase1Prim "Array.empty" 1 .tobject &&
    isPhase1Prim "Array.mkEmpty" 2 .tobject &&
    isPhase1Prim "Array.emptyWithCapacity" 2 .tobject &&
    isPhase1Prim "Array.mk" 2 .tobject &&
    isPhase1Prim "Array.replicate" 3 .tobject &&
    isPhase1Prim "Array.size" 2 .tobject &&
    isPhase1Prim "Array.usize" 2 .usize &&
    isPhase1Prim "Array.push" 3 .tobject &&
    isPhase1Prim "Array.pop" 2 .tobject &&
    isPhase1Prim "Array.toList" 2 .tobject &&
    isPhase1Prim "Array.getInternal" 4 .tobject &&
    isPhase1Prim "Array.get!Internal" 4 .tobject &&
    isPhase1Prim "Array.uget" 4 .tobject &&
    isPhase1Prim "Array.getInternalBorrowed" 4 .tobject &&
    isPhase1Prim "Array.get!InternalBorrowed" 4 .tobject &&
    isPhase1Prim "Array.ugetBorrowed" 4 .tobject &&
    isPhase1Prim "Array.set" 5 .tobject &&
    isPhase1Prim "Array.set!" 4 .tobject &&
    isPhase1Prim "Array.uset" 5 .tobject &&
    isPhase1Prim "Array.swap" 6 .tobject &&
    isPhase1Prim "Array.swapIfInBounds" 4 .tobject &&
    isPhase1Prim "Array.propagateMark" 4 .tobject = true := by
  decide

theorem phase1Prim_byteArray_ok :
    isPhase1Prim "ByteArray.empty" 0 .tobject &&
    isPhase1Prim "ByteArray.emptyWithCapacity" 1 .tobject &&
    isPhase1Prim "ByteArray.mk" 1 .tobject &&
    isPhase1Prim "ByteArray.data" 1 .tobject &&
    isPhase1Prim "ByteArray.size" 1 .tobject &&
    isPhase1Prim "ByteArray.usize" 1 .usize &&
    isPhase1Prim "ByteArray.push" 2 .tobject &&
    isPhase1Prim "ByteArray.set!" 3 .tobject &&
    isPhase1Prim "ByteArray.set" 4 .tobject &&
    isPhase1Prim "ByteArray.uset" 4 .tobject &&
    isPhase1Prim "ByteArray.get!" 2 .uint8 &&
    isPhase1Prim "ByteArray.get" 3 .uint8 &&
    isPhase1Prim "ByteArray.uget" 3 .uint8 &&
    isPhase1Prim "ByteArray.beq" 2 .uint8 &&
    isPhase1Prim "ByteArray.decEq" 2 .uint8 &&
    isPhase1Prim "ByteArray.decidableLT" 2 .uint8 &&
    isPhase1Prim "ByteArray.compare" 2 .uint8 &&
    isPhase1Prim "ByteArray.propagateMark" 2 .tobject = true := by
  decide

theorem phase1Prim_int64_char_pos_ok :
    isPhase1Prim "Int64.ofNat" 1 .uint64 &&
    isPhase1Prim "Int64.toInt" 1 .tobject &&
    isPhase1Prim "Int64.neg" 1 .uint64 &&
    isPhase1Prim "Int64.complement" 1 .uint64 &&
    isPhase1Prim "Int64.add" 2 .uint64 &&
    isPhase1Prim "Int64.sub" 2 .uint64 &&
    isPhase1Prim "Int64.mul" 2 .uint64 &&
    isPhase1Prim "Int64.land" 2 .uint64 &&
    isPhase1Prim "Int64.lor" 2 .uint64 &&
    isPhase1Prim "Int64.xor" 2 .uint64 &&
    isPhase1Prim "Int64.decEq" 2 .uint8 &&
    isPhase1Prim "Int64.decLt" 2 .uint8 &&
    isPhase1Prim "Int64.decLe" 2 .uint8 &&
    isPhase1Prim "String.Pos.Raw.next" 2 .tobject &&
    isPhase1Prim "String.Pos.Raw.next'" 3 .tobject &&
    isPhase1Prim "String.Pos.Raw.extract" 3 .tobject &&
    isPhase1Prim "String.Pos.Raw.atEnd" 2 .uint8 &&
    isPhase1Prim "String.Pos.Raw.isValid" 2 .uint8 &&
    isPhase1Prim "String.Pos.Raw.get" 2 .uint32 &&
    isPhase1Prim "String.Pos.Raw.get!" 2 .uint32 &&
    isPhase1Prim "String.Pos.Raw.get'" 3 .uint32 &&
    isPhase1Prim "Char.ofNat" 1 .uint32 &&
    isPhase1Prim "Char.ofNatAux" 2 .uint32 &&
    isPhase1Prim "Char.utf8Size" 1 .tobject = true := by
  decide

/-! ## 2. Real Lean Extraction with `>6` Params, `Int64`, `Char`, `Array`, and `ByteArray` -/

def p103Sum8 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) : UInt64 :=
  a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7

def p103Int64Char (x y : Int64) (c : Nat) : Nat :=
  let z := (x + y) - (x * 2)
  let sz := (Char.ofNat c).utf8Size
  if z == 0 then sz else z.toInt.natAbs

def p103ArrBa (a : Array Nat) (ba : ByteArray) (n : Nat) : Nat :=
  let a := a.push n
  let ba := ba.push 7
  a.size + ba.size

lcnf_of_lean! p103LcMod [p103Sum8, p103Int64Char, p103ArrBa]
splice_lcnf_tflat! p103Tfs p103LcMod

theorem p103LcMod_inFirstOrder : p103LcMod.inFirstOrderFragment = true := by
  decide

theorem p103Tfs_acyc : (linkLcnfWithRtC0 p103Tfs).checkAcyclic = true := by
  t_kernel_rfl

/-! ## 3. `>6`-Parameter (`8`-Arg) Soundness via `lowerModule_moduleOk` -/

def sum8LeafDecl : LcDecl :=
  { name := "p103_sum8_leaf"
    params :=
      [ { id := 0, ty := .uint64 }, { id := 1, ty := .uint64 }
      , { id := 2, ty := .uint64 }, { id := 3, ty := .uint64 }
      , { id := 4, ty := .uint64 }, { id := 5, ty := .uint64 }
      , { id := 6, ty := .uint64 }, { id := 7, ty := .uint64 } ]
    retTy := .uint64
    body :=
      .let_ 8 .uint64 (.fap "UInt64.add" [.var 0, .var 7])
        (.ret (.var 8)) }

def sum8CallerDecl : LcDecl :=
  { name := "p103_sum8_caller"
    params := [{ id := 0, ty := .uint64 }, { id := 1, ty := .uint64 }]
    retTy := .uint64
    body :=
      .let_ 2 .uint64
        (.fap "p103_sum8_leaf"
          [.var 0, .var 0, .var 0, .var 0, .var 0, .var 0, .var 0, .var 1])
        (.ret (.var 2)) }

def sum8Mod : LcModule :=
  { name := "p103_sum8_mod"
    decls := [sum8LeafDecl, sum8CallerDecl]
    externs := []
    roots := ["p103_sum8_caller"]
    snaps := [] }

def sum8Tfs : List Frontend.C0.TFlatFn :=
  match lowerModule sum8Mod with
  | .ok tfs => tfs
  | .error _ => []

theorem sum8Mod_fo : sum8Mod.inFirstOrderFragment = true := by decide
theorem sum8Mod_lower : lowerModule sum8Mod = .ok sum8Tfs := by
  have hok : (lowerModule sum8Mod).isOk = true := by decide
  dsimp only [sum8Tfs]
  cases h : lowerModule sum8Mod with
  | error _ => rw [h] at hok; cases hok
  | ok _ => rfl
theorem sum8Mod_acyc : (linkLcnfWithRtC0 sum8Tfs).checkAcyclic = true := by decide

def sum8LeafSpec : HSpec := fun ws σ Q _ =>
  ∃ a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64,
    ws = [Word.i64 a0, Word.i64 a1, Word.i64 a2, Word.i64 a3,
          Word.i64 a4, Word.i64 a5, Word.i64 a6, Word.i64 a7] ∧
    Q (Word.i64 (a0 + a7)) σ

def sum8CallerSpec : HSpec := fun ws σ Q _ =>
  ∃ a b : BitVec 64, ws = [Word.i64 a, Word.i64 b] ∧
    ∀ (extraArgs' : List (BitVec 64)) (hlen : extraArgs'.length = rtExtraSlots),
      Q (Word.i64 (a + b)) { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen } }

def sum8Delta : HEnv := fun nm ws σ Q X =>
  if nm = "p103_sum8_leaf" then sum8LeafSpec ws σ Q X
  else if nm = "p103_sum8_caller" then sum8CallerSpec ws σ Q X
  else False

private theorem sum8Delta_retTyped : HEnv.RetTyped sum8Mod sum8Delta := by
  intro d hd as σ Q₁ Q₂ X₁ X₂ hQ _ hS
  simp only [sum8Mod, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · simp only [sum8Delta, sum8LeafDecl, ↓reduceIte, sum8LeafSpec] at hS ⊢
    rcases hS with ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl, hq⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl, hQ _ σ rfl hq⟩
  · simp only [sum8Delta, sum8CallerDecl, ↓reduceIte, sum8CallerSpec] at hS ⊢
    rcases hS with ⟨a, b, rfl, hq⟩
    exact ⟨a, b, rfl, fun ex hl => hQ _ _ rfl (hq ex hl)⟩

private theorem sum8Mod_hModuleOk : HModuleOk sum8Delta sum8Mod := by
  intro d hd rt as σ Q X _ _ hcall
  simp only [sum8Mod, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · simp only [sum8Delta, sum8LeafDecl, ↓reduceIte, sum8LeafSpec] at hcall
    rcases hcall with ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl, hq⟩
    simp only [sum8LeafDecl, HValEnv.bindAll]
    rw [HWp.eq_1, HVal.wp.eq_10]
    have hnp : isPrimName "UInt64.add" = true := by decide
    simp only [HValEnv.evalArgsOwn.eq_2, HValEnv.evalArgsOwn.eq_1, HValEnv.evalArgOwn,
      HValEnv.set, hnp, ↓reduceIte, HPrim.wp, splitDot, Word.toBV64?, Word.i64,
      HUintPrimWp, uintWidth?]
    simp only [HWp.eq_5, HValEnv.evalArgAt, HValEnv.set]
    exact hq
  · simp only [sum8Delta, sum8CallerDecl, ↓reduceIte, sum8CallerSpec] at hcall
    rcases hcall with ⟨a, b, rfl, hq⟩
    simp only [sum8CallerDecl, HValEnv.bindAll]
    rw [HWp.eq_1, HVal.wp.eq_10]
    have hnp : isPrimName "p103_sum8_leaf" = false := by decide
    have hlt : ¬ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ regArgs) := by decide
    simp only [HValEnv.evalArgsOwn.eq_2, HValEnv.evalArgsOwn.eq_1, HValEnv.evalArgOwn,
      HValEnv.set, Option.map, hnp, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil, show (0 = 1) = False from by decide,
      show (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ regArgs) = False from eq_false hlt]
    intro extraArgs hlen
    refine ⟨(fun r σ' => r = Word.i64 (a + b) ∧
      σ' = { σ with st := { σ.st with extraArgs := extraArgs, extraLen := hlen } }),
      (fun _ _ => False), ?_, ?_, ?_⟩
    · simp only [sum8Delta, ↓reduceIte, sum8LeafSpec]
      exact ⟨a, a, a, a, a, a, a, b, rfl, rfl, trivial⟩
    · rintro r σ' ⟨rfl, rfl⟩
      refine ⟨Word.i64 (a + b), rfl, ?_⟩
      simp only [HWp, HValEnv.evalArgAt, HValEnv.set, LcTy.toTTy]
      exact hq extraArgs hlen
    · exact fun _ _ hf => hf.elim

/-- Verified `ModuleOk` for `8`-parameter (`> regArgs`) `sum8Mod` via `lowerModule_moduleOk`. -/
theorem sum8Mod_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv sum8Mod sum8Delta)) (linkLcnfWithRtC0 sum8Tfs) :=
  lowerModule_moduleOk sum8Mod_fo sum8Mod_lower sum8Mod_acyc sum8Delta_retTyped
    sum8Mod_hModuleOk (fun d hd => by
      simp only [sum8Mod, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide)

/-! ## 4. Big-`Nat` (`≥ 2^63`) Once-Cell Literal Soundness (`allowBigNat = true`) -/

def bigNatVal : Nat := 2 ^ 65 + 7

private theorem natToLimbs_bigNatVal : natToLimbs bigNatVal = [7, 2] := by
  have h1 : natToLimbs (2 ^ 65 + 7) = 7 :: natToLimbs 2 := by
    rw [natToLimbs]; decide
  have h2 : natToLimbs 2 = 2 :: natToLimbs 0 := by
    rw [natToLimbs]; decide
  have h3 : natToLimbs 0 = [] := by
    rw [natToLimbs]; decide
  rw [bigNatVal, h1, h2, h3]

def bigNatDecl : LcDecl :=
  { name := "p103_big_nat"
    params := [{ id := 0, ty := .uint64 }]
    retTy := .tobject
    body := .let_ 1 .tobject (.lit (.nat bigNatVal)) (.ret (.var 1)) }

def bigNatMod : LcModule :=
  { name := "p103_big_nat_mod"
    decls := [bigNatDecl]
    externs := []
    roots := ["p103_big_nat"]
    snaps := [] }

theorem bigNatMod_rej_base : bigNatMod.inFirstOrderFragment = false := by decide
theorem bigNatMod_rej_false : bigNatMod.inFirstOrderFragmentExts [] false = false := by decide

theorem bigNatMod_fo : bigNatMod.inFirstOrderFragmentExts [] true = true := by
  simp only [LcModule.inFirstOrderFragmentExts, LcModule.stripExts_nil, checkLcModuleExts,
    checkC0Externs, symsNodup, bigNatMod, bigNatDecl, List.map_cons, List.map_nil,
    List.contains_nil, Bool.not_false, Bool.and_true, List.all_cons, List.all_nil,
    LcDecl.inFirstOrderExts, LcCode.inFirstOrderExts, LcVal.inFirstOrderExts,
    LcTy.width, LcCode.lits, dedupNat, natToLimbs_bigNatVal]
  decide

theorem bigNatMod_env_lits :
    (firstOrderLEnvExts bigNatMod [] true).bigNatLits = [(bigNatVal, 0)] := by
  simp only [firstOrderLEnvExts, LcModule.stripExts_nil, bigNatMod, bigNatDecl,
    LcCode.lits, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  decide

private def lowerBigNatDeclRes : Except String Frontend.C0.TFlatFn := do
  let tys := bigNatDecl.params.map (·.ty.toTTy)
  let act : LM _ := withParams tys fun rt pargs => do
    let c0 : LCtx :=
      { fn := bigNatDecl.name, rt, retTy := bigNatDecl.retTy,
        params := bigNatDecl.params.map (·.ty) }
    let c := c0.bindAll bigNatDecl.params pargs
    readOnceCell c.rt 0 (fun done =>
      call1 "lcnf_nat_alloc" [i64, i64] i64 [c.rt, imm64 [imm64 7, imm64 2].length] fun p =>
        storeFields p 16 [imm64 7, imm64 2] (done p)) fun r => do
      let c' := c.bind 1 r .tobject
      pure (.ret [c'.retTy.toTTy] [← argAt c' (.var 1) c'.retTy])
  let ((ps, body), _) ← act.run 1
  finishFn (mangleLc bigNatDecl.name) ps bigNatDecl.retTy.toTTy body

def bigNatTfs : List Frontend.C0.TFlatFn :=
  match lowerBigNatDeclRes with
  | .ok fn => [fn]
  | .error _ => []

private theorem lowerCode_bigNat (c : LCtx) :
    lowerCodeWithExts [] (firstOrderLEnvExts bigNatMod [] true) c bigNatDecl.body =
      readOnceCell c.rt 0 (fun done =>
        call1 "lcnf_nat_alloc" [i64, i64] i64 [c.rt, imm64 2] fun p =>
          storeFields p 16 [imm64 7, imm64 2] (done p)) (fun r => do
        let c' := c.bind 1 r .tobject
        pure (.ret [c'.retTy.toTTy] [← argAt c' (.var 1) c'.retTy])) := by
  have hge : (bigNatVal < 2 ^ 63) = false := by decide
  have hlen : ([imm64 7, imm64 2] : List LArg).length = 2 := rfl
  have hstj :
      selfTailJump? c (.let_ 1 .tobject (.lit (.nat bigNatVal)) (.ret (.var 1))) = none := by
    simp [selfTailJump?]
  simp only [bigNatDecl, lowerCodeWithExts]
  rw [hstj]
  simp only [lowerValWithExts, lowerVal, hge, Bool.false_eq_true, ↓reduceIte,
    bigNatMod_env_lits, List.lookup, BEq.beq, decide_true, readBigNatLit,
    natToLimbs_bigNatVal, List.map_cons, List.map_nil, hlen]

private theorem lowerBigNatDeclRes_eq :
    lowerDeclWithExts [] (firstOrderLEnvExts bigNatMod [] true) bigNatDecl =
      lowerBigNatDeclRes := by
  have hst : hasSelfTail bigNatDecl.name bigNatDecl.params.length bigNatDecl.body = false := by
    decide
  unfold lowerDeclWithExts lowerBigNatDeclRes
  simp only [hst, Bool.false_eq_true, ↓reduceIte]
  have hact :
      (fun rt pargs =>
        lowerCodeWithExts [] (firstOrderLEnvExts bigNatMod [] true)
          (({ fn := bigNatDecl.name, rt, retTy := bigNatDecl.retTy,
              params := bigNatDecl.params.map (·.ty) } : LCtx).bindAll bigNatDecl.params pargs)
          bigNatDecl.body) =
      (fun rt pargs =>
        let c0 : LCtx :=
          { fn := bigNatDecl.name, rt, retTy := bigNatDecl.retTy,
            params := bigNatDecl.params.map (·.ty) }
        let c := c0.bindAll bigNatDecl.params pargs
        readOnceCell c.rt 0 (fun done =>
          call1 "lcnf_nat_alloc" [i64, i64] i64 [c.rt, imm64 2] fun p =>
            storeFields p 16 [imm64 7, imm64 2] (done p)) fun r => do
          let c' := c.bind 1 r .tobject
          pure (.ret [c'.retTy.toTTy] [← argAt c' (.var 1) c'.retTy])) := by
    funext rt pargs
    exact lowerCode_bigNat _
  rw [hact]
  dsimp only [Bind.bind, Pure.pure, withParams]
  rfl

theorem bigNatMod_lower : lowerModuleWithExts bigNatMod [] = .ok bigNatTfs := by
  have hok : lowerBigNatDeclRes.isOk = true := by decide
  have hchk : checkLcModuleExts bigNatMod [] none = true := by decide
  have hpap : bigNatMod.papTargets = [] := by decide
  have hclo : bigNatMod.cloTargets = .ok [] := by
    simp [LcModule.cloTargets, hpap, Pure.pure, Except.pure]
  have hlits : bigNatDecl.body.lits = ([], [bigNatVal]) := by decide
  have hconsts : ([bigNatDecl].filter fun d => d.params.isEmpty && !d.retTy.isScalar) = [] := by
    decide
  have hdd : dedupNat [bigNatVal] = [bigNatVal] := by decide
  have hmax : bigNatMod.maxAp = 0 := by decide
  have hgtFalse :
      ¬ ((bigNatMod.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar).length +
        (dedupStr ((bigNatMod.decls.map (·.body.lits)).flatMap (·.1))).length +
        (dedupNat ((bigNatMod.decls.map (·.body.lits)).flatMap (·.2))).length > rtGlobalSlots) := by
    decide
  have henv :
      ({ decls := [(bigNatDecl.name, bigNatDecl)]
         funIds := []
         globals := []
         strLits := []
         bigNatLits := [(bigNatVal, 0)] } : LEnv) =
      firstOrderLEnvExts bigNatMod [] true := by
    simp [firstOrderLEnvExts, LcModule.stripExts_nil, bigNatMod, hlits, dedupNat]
  have hmodEq : lowerModuleWithExts bigNatMod [] =
      (do
        let fn ← lowerBigNatDeclRes
        if !symsNodup [fn.name] then throw "LeanLCNF: mangled symbol collision"
        pure [fn]) := by
    unfold lowerModuleWithExts
    simp only [LcModule.stripExts_nil, hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, hclo]
    rw [ite_eq_right hgtFalse, hpap, hmax]
    have hzi : ([bigNatVal] : List Nat).zip (List.range ([bigNatVal] : List Nat).length) =
        [(bigNatVal, 0)] := by decide
    simp only [bigNatMod, hconsts, hlits, dedupStr, List.length_nil, Nat.zero_add, hdd,
      hzi, List.zip_nil_left, List.foldl_nil, List.foldl_cons, List.isEmpty_nil, ↓reduceIte,
      List.range_zero, List.mapM_nil, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mapM_cons, Pure.pure, Except.pure]
    rw [henv, lowerBigNatDeclRes_eq]
    cases lowerBigNatDeclRes with
    | error e => rfl
    | ok _ => rfl
  rw [hmodEq]
  dsimp only [bigNatTfs]
  cases h : lowerBigNatDeclRes with
  | error e => rw [h] at hok; cases hok
  | ok fn =>
    have hnd : (!symsNodup [fn.name]) = false := by
      have hname : fn.name = mangleLc "p103_big_nat" := by
        have : (match lowerBigNatDeclRes with | .ok f => f.name | .error _ => "") =
            mangleLc "p103_big_nat" := by decide
        rw [h] at this
        exact this
      rw [hname]
      decide
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hnd, Bool.false_eq_true,
      ↓reduceIte]

theorem bigNatMod_acyc : (linkLcnfWithRtFfi bigNatTfs false).checkAcyclic = true := by
  t_kernel_rfl

def bigNatSpec : HSpec := fun ws σ Q _ =>
  ∃ u : BitVec 64, ws = [Word.i64 u] ∧
    (natToLimbs bigNatVal).length ≤ Runtime.Ref.mpzMaxLimbs ∧
    canAllocBytes σ.st (16 + 8 * max 1 (natToLimbs bigNatVal).length) ∧
    σ.objs.length + 1 ≤ σ.st.workCap ∧
    (∀ o ∈ σ.objs, o.Wf) ∧ lcnfHeapClosed σ.objs ∧
    ∀ p st' objs',
      st'.PreservesCallMeta σ.st → st'.workCap = σ.st.workCap →
      st'.rem ≤ σ.st.rem →
      σ.st.rem - (16 + 8 * max 1 (natToLimbs bigNatVal).length) ≤ st'.rem →
      Runtime.Spec.BigNum.natRep p bigNatVal objs' →
      (∃ o ∈ objs', o.addr = p ∧ o.Wf ∧ o.rc = 0#32) →
      (objs' = σ.objs ∧ st' = σ.st ∨
        ∃ newObj : LcnfObj, objs' = newObj :: σ.objs ∧ newObj.addr = p ∧
          newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧
          (∀ o ∈ σ.objs, o.addr ≠ p)) →
      Q (Word.i64 p) { σ with st := st', objs := objs' }

def bigNatDelta : HEnv := fun nm ws σ Q X =>
  if nm = "p103_big_nat" then bigNatSpec ws σ Q X else False

private theorem bigNatDelta_retTyped :
    HEnv.RetTyped (bigNatMod.stripExts []) bigNatDelta := by
  intro d hd as σ Q₁ Q₂ X₁ X₂ hQ _ hS
  rw [LcModule.stripExts_nil] at hd
  rcases List.mem_singleton.mp hd with rfl
  simp only [bigNatDelta, bigNatDecl, ↓reduceIte, bigNatSpec] at hS ⊢
  rcases hS with ⟨u, rfl, hlim, hca, hwc, hwf, hcl, hcont⟩
  exact ⟨u, rfl, hlim, hca, hwc, hwf, hcl, fun rv st' objs' a1 a2 a3 a4 a5 a6 a7 =>
    hQ _ _ rfl (hcont rv st' objs' a1 a2 a3 a4 a5 a6 a7)⟩

private theorem bigNatMod_hModuleOk :
    HModuleOk bigNatDelta (bigNatMod.stripExts []) := by
  intro d hd rt as σ Q X _ _ hcall
  rw [LcModule.stripExts_nil] at hd
  rcases List.mem_singleton.mp hd with rfl
  simp only [bigNatDelta, bigNatDecl, ↓reduceIte, bigNatSpec] at hcall
  rcases hcall with ⟨u, rfl, hlim, hca, hwc, hwf, hcl, hcont⟩
  have hge : ¬ (bigNatVal < 2 ^ 63) := by decide
  simp only [bigNatDecl, HValEnv.bindAll]
  rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_right hge]
  refine ⟨hlim, hca, hwc, hwf, hcl, fun rv st' objs' a1 a2 a3 a4 a5 a6 a7 => ?_⟩
  have heq := hcont rv st' objs' a1 a2 a3 a4 a5 a6 a7
  simp only [HWp, HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy]
  exact heq

/-- Initial zero globals satisfy `OnceCellGlobalsOk` for `bigNatMod`'s once-cell table. -/
theorem bigNat_init_onceCell (σ : HState)
    (hz : σ.st.globals = List.replicate rtGlobalSlots 0#64) :
    OnceCellGlobalsOk (firstOrderLEnvExts bigNatMod [] true).bigNatLits σ :=
  OnceCellGlobalsOk.of_replicate_zero hz

/-- Verified `ModuleOk` for `bigNatMod` (`2^65 + 7 ≥ 2^63` via `allowBigNat = true`). -/
theorem bigNatMod_moduleOk :
    ModuleOk
      (linkRtWithFfiEnv
        (liftEnvWithExts [] (firstOrderLEnvExts bigNatMod [] true).bigNatLits
          (bigNatMod.stripExts []) bigNatDelta))
      (linkLcnfWithRtFfi bigNatTfs false) :=
  lowerModuleWithExts_rtFfi_moduleOk (exts := []) (allowBigNat := true) bigNatMod_fo
    bigNatMod_lower bigNatMod_acyc bigNatDelta_retTyped (HEnv.ExtsOk_nil _)
    (fun _ _ _ _ _ _ _ ⟨_, hc, _⟩ => by cases hc) bigNatMod_hModuleOk
    (fun d hd => by
      rw [LcModule.stripExts_nil] at hd
      rcases List.mem_singleton.mp hd with rfl
      decide)

/-! ## 5. Standard-Axiom Purity Check (`<= std3`) -/

#eval checkDeclsStd3
  [ ``LeanQbeTest.T.LcnfP103CoverageTest.phase1Prim_array_ok
  , ``LeanQbeTest.T.LcnfP103CoverageTest.phase1Prim_byteArray_ok
  , ``LeanQbeTest.T.LcnfP103CoverageTest.phase1Prim_int64_char_pos_ok
  , ``LeanQbeTest.T.LcnfP103CoverageTest.p103LcMod_inFirstOrder
  , ``LeanQbeTest.T.LcnfP103CoverageTest.p103Tfs_acyc
  , ``LeanQbeTest.T.LcnfP103CoverageTest.sum8Mod_fo
  , ``LeanQbeTest.T.LcnfP103CoverageTest.sum8Mod_lower
  , ``LeanQbeTest.T.LcnfP103CoverageTest.sum8Mod_acyc
  , ``LeanQbeTest.T.LcnfP103CoverageTest.sum8Delta_retTyped
  , ``LeanQbeTest.T.LcnfP103CoverageTest.sum8Mod_hModuleOk
  , ``LeanQbeTest.T.LcnfP103CoverageTest.sum8Mod_moduleOk
  , ``LeanQbeTest.T.LcnfP103CoverageTest.natToLimbs_bigNatVal
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatMod_rej_base
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatMod_rej_false
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatMod_fo
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatMod_env_lits
  , ``LeanQbeTest.T.LcnfP103CoverageTest.lowerCode_bigNat
  , ``LeanQbeTest.T.LcnfP103CoverageTest.lowerBigNatDeclRes_eq
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatMod_lower
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatMod_acyc
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatDelta_retTyped
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatMod_hModuleOk
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNat_init_onceCell
  , ``LeanQbeTest.T.LcnfP103CoverageTest.bigNatMod_moduleOk ]

end LeanQbeTest.T.LcnfP103CoverageTest

end
