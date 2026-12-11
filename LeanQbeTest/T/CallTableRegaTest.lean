/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.LegalCheck3
import LeanQbe.T.LegalLemmas
import LeanQbe.T.LegalFlatLemmas
import LeanQbe.T.Live
import LeanQbe.T.Spill
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.RegaLabClean
import LeanQbe.T.RegaLemmas
import LeanQbe.T.BlockLayoutTarget
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Flat

/-!
# Legalization, `Live`/`Spill`, `Rega`, & `BlockLayoutTarget` `callTable` Tests (`IC-2b`)

Verifies `IC-2b` (`<= std3`):
1. `Legal`: `supportsSourceTables`, `Func.legal_tables_wf`, `Func.legal_tables_isLegal`,
   `Fn.legal_tables_spec`, and `legalFlatTables_eq` on both scalar and `.pair`-splitting
   `.callTable` functions, plus 0-diff `Fn.legal_spec`.
2. `Live` & `Spill`: `Live.toTreeExpr` and `Spill.hints` on `.callTable` (including live-across
   values).
3. Pitfall 5 regression: `Rega.isZeroLeaf` returns `false` (and `effFrame > 0`) when
   `E.callees = []` and `tables = [⟨"empty_tbl", []⟩]`, and `true` (`effFrame = 0`) for `[]`.
4. Concrete `Rega.lowerFn` / `Rega.lowerFlatFnTables` lowering of `.callTable` on a mock ISA with
   `callIdxReg? := some .rIdx` (exercising `callIdxReg?` shuffle, `canonAbi i32`, fail-closed
   rejections, `lowerFlatFnTables_eq_lowerFn`, `lowerFn_labelsUnique`, and `lowerFn_label_mem`).
5. Generic `Target` soundness via `Rega.lowerFn_tables_correct`, 0-diff `Rega.lowerFn_correct`,
   `BlockLayout.layoutDirs_lowerFn_tables_correct`, and 0-diff `layoutDirs_lowerFn_correct`.
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Notation

namespace LeanQbeTest.T.CallTableRegaTest

/-! ## 1. Legalization (`Legal*`, `LegalFlat*`) on `.callTable` -/

abbrev x64 : LegalTarget := LegalTarget.x64AVX512
abbrev arm : LegalTarget := LegalTarget.aarch64

def arithTbl : CallTable := ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩
def pairTbl : CallTable := ⟨"pair_tbl", ["pair_add", "pair_sub"]⟩

tqbe_def incFunc : Func [i64] [i64] := tqbe(%x:l) {
  %y =l add %x, 1:l
  ret %y
}

tqbe_def dispatchScalar : Func [i32, i64] [i64] := tqbe(%tag:w, %x:l) {
  %r =l call_table ⟨arithTbl⟩[%tag](%x)
  ret %r
}

tqbe_def dispatchLiveAcross : Func [i32, i64, i64] [i64] := tqbe(%tag:w, %x:l, %keep:l) {
  %r =l call_table ⟨arithTbl⟩[%tag](%x)
  %s =l add %r, %keep
  ret %s
}

def dispatchPair : Func [i32, .pair i64 i64] [.pair i64 i64] :=
  fun _ _ (tag, p, ()) =>
    .callTable pairTbl (as := [.pair i64 i64]) (bs := [.pair i64 i64])
      (.var tag) (.var p, ()) fun (r, ()) => .ret (.var r, ())

noncomputable def incFn : Fn := ⟨"fn_inc", [i64], [i64], incFunc⟩
noncomputable def dispatchScalarFn : Fn := ⟨"dispatch_scalar", [i32, i64], [i64], dispatchScalar⟩
noncomputable def dispatchLiveAcrossFn : Fn :=
  ⟨"dispatch_live_across", [i32, i64, i64], [i64], dispatchLiveAcross⟩
def dispatchPairFn : Fn := ⟨"dispatch_pair", [i32, .pair i64 i64], [.pair i64 i64], dispatchPair⟩

theorem incFunc_wf : incFunc.Wf := by t_wf_reify
theorem dispatchScalar_wf : dispatchScalar.Wf := by t_wf_reify
theorem dispatchLiveAcross_wf : dispatchLiveAcross.Wf := by t_wf_reify
theorem dispatchPair_wf : dispatchPair.Wf := by t_wf_reify

theorem incFunc_supp_x64 : incFunc.supportsSource x64 = true := by t_kernel_rfl
theorem dispatchScalar_supp_false : dispatchScalar.supportsSource x64 = false := by t_kernel_rfl
theorem dispatchScalar_supp_tables_x64 : dispatchScalar.supportsSourceTables x64 = true := by
  t_kernel_rfl
theorem dispatchScalar_supp_tables_arm : dispatchScalar.supportsSourceTables arm = true := by
  t_kernel_rfl
theorem dispatchPair_supp_tables_x64 : dispatchPair.supportsSourceTables x64 = true := by
  t_kernel_rfl

theorem dispatchScalar_legalTables_wf : (dispatchScalarFn.legalTables x64).Wf :=
  Fn.legal_tables_wf x64 dispatchScalar_wf

theorem dispatchScalar_legalTables_isLegal :
    (dispatchScalarFn.legalTables x64).body.isLegal x64 = true :=
  Fn.legal_tables_isLegal x64 dispatchScalarFn dispatchScalar_wf dispatchScalar_supp_tables_x64

theorem dispatchPair_legalTables_isLegal :
    (dispatchPairFn.legalTables x64).body.isLegal x64 = true :=
  Fn.legal_tables_isLegal x64 dispatchPairFn dispatchPair_wf dispatchPair_supp_tables_x64

theorem dispatchPair_legalTables_sig :
    (dispatchPairFn.legalTables x64).as = [i32, i64, i64] ∧
    (dispatchPairFn.legalTables x64).rs = [i64, i64] :=
  ⟨rfl, rfl⟩

theorem incFn_legal_spec_check (Γ : Env) (xs : Tup Val [i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : Func.spec Γ incFn.body xs m Q X) :
    Func.spec (legalEnv x64 Γ) (incFn.legal x64).body (encodeTup x64 [i64] xs) m
      (legalPost x64 Q) (legalXPost x64 X) :=
  Fn.legal_spec x64 incFn incFunc_wf incFunc_supp_x64 Γ xs m Q X h

theorem dispatchScalar_legal_tables_spec (Γ : Env) (xs : Tup Val [i32, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : Func.spec Γ dispatchScalarFn.body xs m Q X) :
    Func.spec (legalEnv x64 Γ) (dispatchScalarFn.legalTables x64).body
      (encodeTup x64 [i32, i64] xs) m (legalPost x64 Q) (legalXPost x64 X) :=
  Fn.legal_tables_spec x64 dispatchScalarFn dispatchScalar_wf dispatchScalar_supp_tables_x64
    Γ xs m Q X h

theorem dispatchPair_legal_tables_spec (Γ : Env) (xs : Tup Val [i32, .pair i64 i64]) (m : Mem 64)
    (Q : Post [.pair i64 i64]) (X : XPost) (h : Func.spec Γ dispatchPairFn.body xs m Q X) :
    Func.spec (legalEnv x64 Γ) (dispatchPairFn.legalTables x64).body
      (encodeTup x64 [i32, .pair i64 i64] xs) m (legalPost x64 Q) (legalXPost x64 X) :=
  Fn.legal_tables_spec x64 dispatchPairFn dispatchPair_wf dispatchPair_supp_tables_x64
    Γ xs m Q X h

def dispatchScalarFlat : TFlat [i64] :=
  .callTable arithTbl (as := [i64]) [i64] (.var 1) (.var 0, ()) (.ret (.var 0, ()))

theorem dispatchScalarFlat_wf :
    dispatchScalarFlat.wfCheck (pushTypes [i32, i64] []) [] = true := rfl

theorem dispatchScalarFlat_direct :
    dispatchScalarFlat.isLegalDirect x64 true = true := rfl

theorem dispatchScalarFlat_legalTables_eq :
    legalFlatTables x64 (as := [i32, i64]) dispatchScalarFlat =
      reifyFunc (Func.legalTables x64 (denoteFunc (as := [i32, i64]) dispatchScalarFlat)) :=
  legalFlatTables_eq x64 dispatchScalarFlat dispatchScalarFlat_wf

/-! ## 2. Minimal Mock `Isa` with `callIdxReg?`, `leafZeroFrame := true`, & `LabelClean` -/

private inductive ToyReg
  | sp | ra | scr | arg0 | arg1 | ret0 | rIdx | cs0
  deriving DecidableEq, Repr

private inductive ToyDir
  | label (s : Sym)
  | mov (d s : ToyReg)
  | movi (d : ToyReg) (v : BitVec 64)
  | add (d a b : ToyReg)
  | pro (n : Nat)
  | epi (n : Nat)
  | slotSt (i : Nat) (r : ToyReg)
  | slotLd (r : ToyReg) (i : Nat)
  | canon (t : Ty) (r : ToyReg)
  | call (f : Sym)
  | callTable (tbl : Sym) (r : ToyReg)
  | exitJmp (f : Sym)
  | ret
  | jmp (l : Sym)
  | jcc (l : Sym)
  | nop
  deriving DecidableEq, Repr

private def toyGpr : GprIsa ToyReg Empty Unit ToyDir where
  condReads _ := FlagMask.none
  negCond _ := ()
  zeroFlags := []
  clearFlags := []
  mov d s := [.mov d s]
  movi d c := [.movi d c]
  setcc _ _ := [.nop]
  jmp l := [.jmp l]
  jcc _ l := [.jcc l]
  jnzGpr _ l := ([.jcc l], FlagMask.none)
  op code pas dsts _ :=
    match code, pas, dsts with
    | .add (.bits n), (.gpr a, .gpr b, ()), (.gpr d, ()) =>
      if n == 64 || n == 32 then some ([.add d a b], FlagMask.none) else none
    | _, _, _ => none
  load _ _ _ := none
  store _ _ _ := none
  supportsScalarOp _ _ := false

private def toyFrame (idxReg? : Option ToyReg) : FrameIsa ToyReg ToyDir where
  label := .label
  sp := .sp
  scratch := [.scr]
  allocatable := [.arg0, .arg1, .ret0, .rIdx, .cs0]
  calleeSaved := [.cs0]
  raRegs := [.ra]
  argRegs := [.arg0, .arg1]
  retRegs := [.ret0]
  raBytes := 8
  frameSize n := 8 * n + 16
  prologue n := ([.pro n], FlagMask.none)
  epilogue n := ([.epi n], FlagMask.none)
  slotSt i r := [.slotSt i r]
  slotLd r i := [.slotLd r i]
  canonAbi t r := ([.canon t r], FlagMask.none)
  call f := [.call f]
  exitJmp f := [.exitJmp f]
  ret := [.ret]
  leafZeroFrame := true
  callIdxReg? := idxReg?
  tableStride := 4
  callTable tbl r := [.callTable tbl r]
  emitTable tbl := .label tbl.name :: tbl.targets.map .jmp

private def toyIsa (idxReg? : Option ToyReg := some .rIdx) : Isa where
  Reg := ToyReg
  VReg := Empty
  Cond := Unit
  Directive := ToyDir
  gpr := toyGpr
  vec := VecIsa.empty ToyReg Unit ToyDir
  frame := toyFrame idxReg?

private theorem toyLabelClean (idxReg? : Option ToyReg) : Rega.LabelClean (toyIsa idxReg?) where
  label_inj _ _ h := by cases h; rfl
  mov _ _ _ h := by dsimp only [toyIsa, toyGpr, toyFrame] at h; cases h with | tail _ h => cases h
  movi _ _ _ h := by dsimp only [toyIsa, toyGpr, toyFrame] at h; cases h with | tail _ h => cases h
  setcc _ _ _ h := by dsimp only [toyIsa, toyGpr, toyFrame] at h; cases h with | tail _ h => cases h
  jmp _ _ h := by dsimp only [toyIsa, toyGpr, toyFrame] at h; cases h with | tail _ h => cases h
  jcc _ _ _ h := by dsimp only [toyIsa, toyGpr, toyFrame] at h; cases h with | tail _ h => cases h
  jnzGpr _ _ _ h := by
    dsimp only [toyIsa, toyGpr, toyFrame] at h; cases h with | tail _ h => cases h
  op code pas dsts _ c cl hop := by
    cases code <;> simp only [toyIsa, toyGpr] at hop <;> try cases hop
    rename_i t
    cases t <;> try cases hop
    rename_i n
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pa <;> try cases hop
    cases pb <;> try cases hop
    cases pd <;> try cases hop
    dsimp only at hop
    split at hop
    · cases hop; intro l h; dsimp only [toyIsa, toyFrame] at h
      cases h with | tail _ h => cases h
    · cases hop
  load _ _ _ _ _ h := by simp [toyIsa, toyGpr] at h
  store _ _ _ _ _ h := by simp [toyIsa, toyGpr] at h
  clearFlags _ h := by dsimp only [toyIsa, toyGpr] at h; cases h
  vmov _ d _ := d.elim
  vmovi _ d _ _ _ := d.elim
  vslotSt _ _ s := s.elim
  vslotLd _ d _ := d.elim
  vop _ _ _ _ _ _ h := by simp [toyIsa, VecIsa.empty] at h
  vload _ d _ _ _ _ := d.elim
  vstore _ s _ _ _ _ := s.elim
  prologue _ _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h
  epilogue _ _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h
  slotSt _ _ _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h
  slotLd _ _ _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h
  canonAbi _ _ _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h
  call _ _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h
  callTable _ _ _ _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h
  exitJmp _ _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h
  ret _ h := by dsimp only [toyIsa, toyFrame] at h; cases h with | tail _ h => cases h

/-! ## 3. Pitfall 5 Regression: `Rega.isZeroLeaf` & `effFrame` on Empty-Target Table -/

private def emptyHints : (toyIsa).Hints := {}
private def emptyExt : Rega.Ext := { callees := [], exits := [] }
private def emptyTbl : CallTable := ⟨"empty_tbl", []⟩

theorem pitfall5_zeroLeaf_without_tables :
    Rega.isZeroLeaf (toyIsa) emptyHints emptyExt [] = true ∧
    Rega.effFrame (toyIsa) emptyHints emptyExt [] = 0 :=
  ⟨rfl, rfl⟩

theorem pitfall5_nonZeroLeaf_with_empty_table :
    Rega.isZeroLeaf (toyIsa) emptyHints emptyExt [emptyTbl] = false ∧
    Rega.effFrame (toyIsa) emptyHints emptyExt [emptyTbl] = 16 :=
  ⟨rfl, rfl⟩

/-! ## 4. Concrete `Live`/`Spill` + `Rega.lowerFn` / `lowerFlatFnTables` on `.callTable` -/

private def arithExt : Rega.Ext :=
  { callees := [("fn_inc", [i64], [i64]), ("fn_dec", [i64], [i64])], exits := [] }

private def dispatchFlatFn : TFlatFn :=
  { name := "dispatch_scalar"
    as := [i32, i64]
    rs := [i64]
    body := dispatchScalarFlat }

private def dispatchCanonFlat : TFlat [i64] :=
  .let_ ⟨.add i32, (.var 1, .var 1, ())⟩
    (.callTable arithTbl (as := [i64]) [i64] (.var 0) (.var 1, ()) (.ret (.var 0, ())))

private def dispatchCanonFlatFn : TFlatFn :=
  { name := "dispatch_canon"
    as := [i32, i64]
    rs := [i64]
    body := dispatchCanonFlat }

theorem dispatchCanonFlat_wf :
    dispatchCanonFlat.wfCheck (pushTypes [i32, i64] []) [] = true := rfl

private def canonHints : (toyIsa).Hints :=
  { dest := .insert .empty 2 (.gpr .rIdx) }

private def expectedScalarCode : List ToyDir :=
  [ .label "dispatch_scalar"
  , .pro 0
  , .mov .rIdx .arg0
  , .mov .arg0 .arg1
  , .callTable "arith_tbl" .rIdx
  , .epi 0
  , .ret ]

private def expectedCanonCode : List ToyDir :=
  [ .label "dispatch_canon"
  , .pro 0
  , .add .rIdx .arg0 .arg0
  , .mov .arg0 .arg1
  , .canon i32 .rIdx
  , .callTable "arith_tbl" .rIdx
  , .epi 0
  , .ret ]

theorem lowerFn_callTable_ok :
    Rega.lowerFn (toyIsa) emptyHints arithExt dispatchFlatFn.toFn [arithTbl] =
      .ok expectedScalarCode := rfl

theorem lowerFn_callTable_canonIdx_ok :
    Rega.lowerFn (toyIsa) canonHints arithExt dispatchCanonFlatFn.toFn [arithTbl] =
      .ok expectedCanonCode := rfl

theorem lowerFlatFnTables_callTable_eq :
    Rega.lowerFlatFnTables (toyIsa) emptyHints arithExt dispatchFlatFn [arithTbl] =
      Rega.lowerFn (toyIsa) emptyHints arithExt dispatchFlatFn.toFn [arithTbl] :=
  Rega.lowerFlatFnTables_eq_lowerFn (toyIsa) emptyHints arithExt dispatchFlatFn [arithTbl]
    dispatchScalarFlat_wf

theorem lowerFlatFnTables_callTable_canonIdx_eq :
    Rega.lowerFlatFnTables (toyIsa) canonHints arithExt dispatchCanonFlatFn [arithTbl] =
      Rega.lowerFn (toyIsa) canonHints arithExt dispatchCanonFlatFn.toFn [arithTbl] :=
  Rega.lowerFlatFnTables_eq_lowerFn (toyIsa) canonHints arithExt dispatchCanonFlatFn [arithTbl]
    dispatchCanonFlat_wf

theorem lowerFn_callTable_reject_no_tables :
    Rega.lowerFn (toyIsa) emptyHints arithExt dispatchFlatFn.toFn [] =
      .error "callTable: table" := rfl

theorem lowerFn_callTable_reject_no_idxReg :
    Rega.lowerFn (toyIsa none) {} arithExt dispatchFlatFn.toFn [arithTbl] =
      .error "callTable: target" := rfl

theorem lowerFn_callTable_reject_missing_callee :
    Rega.lowerFn (toyIsa) emptyHints { callees := [("fn_inc", [i64], [i64])], exits := [] }
      dispatchFlatFn.toFn [arithTbl] = .error "callTable: table" := rfl

theorem lowerFn_callTable_labelsUnique :
    ∀ (i j : Nat) (l : Sym), expectedScalarCode[i]? = some ((toyIsa).frame.label l) →
      expectedScalarCode[j]? = some ((toyIsa).frame.label l) → i = j :=
  Rega.lowerFn_labelsUnique (toyLabelClean (some .rIdx)) lowerFn_callTable_ok

theorem lowerFn_callTable_label_mem :
    ∀ (i : Nat) (l : Sym), expectedScalarCode[i]? = some ((toyIsa).frame.label l) →
      l = "dispatch_scalar" ∨ ∃ a : Nat, l = Rega.lname "dispatch_scalar" a :=
  fun _ _ h => Rega.lowerFn_label_mem (toyLabelClean (some .rIdx)) lowerFn_callTable_ok h

meta section

private inductive SpillReg
  | sp | ra | scr | arg0 | arg1 | arg2 | ret0 | rIdx | cs0
  deriving DecidableEq, Repr

private def spillIsa : Isa where
  Reg := SpillReg
  VReg := Empty
  Cond := Unit
  Directive := Unit
  gpr := {
    condReads := fun _ => FlagMask.none
    negCond := fun _ => ()
    zeroFlags := []
    clearFlags := []
    mov := fun _ _ => [()]
    movi := fun _ _ => [()]
    setcc := fun _ _ => [()]
    jmp := fun _ => [()]
    jcc := fun _ _ => [()]
    jnzGpr := fun _ _ => ([()], FlagMask.none)
    op := fun code pas dsts _ =>
      match code, pas, dsts with
      | .add (.bits 64), (.gpr _, .gpr _, ()), (.gpr _, ()) => some ([()], FlagMask.none)
      | _, _, _ => none
    load := fun _ _ _ => none
    store := fun _ _ _ => none
    supportsScalarOp := fun _ _ => false
  }
  vec := VecIsa.empty SpillReg Unit Unit
  frame := {
    label := fun _ => ()
    sp := .sp
    scratch := [.scr]
    allocatable := [.arg0, .arg1, .arg2, .ret0, .rIdx, .cs0]
    calleeSaved := [.cs0]
    raRegs := [.ra]
    argRegs := [.arg0, .arg1, .arg2]
    retRegs := [.ret0]
    raBytes := 8
    frameSize := fun n => 8 * n + 16
    prologue := fun _ => ([()], FlagMask.none)
    epilogue := fun _ => ([()], FlagMask.none)
    slotSt := fun _ _ => [()]
    slotLd := fun _ _ => [()]
    canonAbi := fun _ _ => ([()], FlagMask.none)
    call := fun _ => [()]
    exitJmp := fun _ => [()]
    ret := [()]
    leafZeroFrame := true
    callIdxReg? := some .rIdx
    tableStride := 4
    callTable := fun _ _ => [()]
    emitTable := fun _ => [()]
  }

private def spillLiveFn : Fn :=
  { name := "dispatch_live_across"
    as := [i32, i64, i64]
    rs := [i64]
    body := denoteFunc (as := [i32, i64, i64])
      (.callTable ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩ (as := [i64]) [i64]
        (.var 2) (.var 1, ())
        (.let_ ⟨.add i64, (.var 0, .var 1, ())⟩ (.ret (.var 0, ())))) }

private def spillLiveHints : spillIsa.Hints := Spill.hints spillIsa spillLiveFn

private def spillArithExt : Rega.Ext :=
  { callees := [("fn_inc", [i64], [i64]), ("fn_dec", [i64], [i64])], exits := [] }

#guard spillLiveHints.saved == [.cs0]
#guard (Rega.lowerFn spillIsa spillLiveHints spillArithExt spillLiveFn
  [⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩]).isOk

end

/-! ## 5. Parametric `Target` Soundness (`Rega` & `BlockLayoutTarget`) -/

theorem target_lowerFn_tables_correct_demo (T : Target) (host : T.mach.Host)
    (hints : T.toIsa.Hints) (E : Rega.Ext) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E dispatchScalarFn [arithTbl] = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E [arithTbl] ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E [arithTbl] + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host [arithTbl]) :
    T.FnSpec host dispatchScalarFn.name (Func.spec Γ dispatchScalarFn.body) n nX :=
  Rega.lowerFn_tables_correct T host hints E [arithTbl] dispatchScalarFn Γ n nX bound
    dispatchScalar_wf hl hc hu hfr hn hcal hex htables

theorem target_lowerFn_correct_zeroDiff_demo (T : Target) (host : T.mach.Host)
    (hints : T.toIsa.Hints) (E : Rega.Ext) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E incFn = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host incFn.name (Func.spec Γ incFn.body) n nX :=
  Rega.lowerFn_correct T host hints E incFn Γ n nX bound incFunc_wf hl hc hu hfr hn hcal hex

theorem layout_lowerFn_tables_correct_demo {T : Target} {C : Type}
    {ops : BlockLayout.LayoutOps T.Directive C} (S : BlockLayout.LayoutHostSpec T ops)
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext) (Γ : Env) (n nX : Nat)
    (bound : Sym → Nat) {origCode : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E dispatchScalarFn [arithTbl] = .ok origCode)
    (hc : (BlockLayout.layoutDirs ops origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E [arithTbl] ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E [arithTbl] + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host [arithTbl]) :
    T.FnSpec host dispatchScalarFn.name (Func.spec Γ dispatchScalarFn.body) n nX :=
  BlockLayout.layoutDirs_lowerFn_tables_correct S host hints E [arithTbl] dispatchScalarFn Γ
    n nX bound dispatchScalar_wf hl hc hu hfr hn hcal hex htables

theorem layout_lowerFn_correct_zeroDiff_demo {T : Target} {C : Type}
    {ops : BlockLayout.LayoutOps T.Directive C} (S : BlockLayout.LayoutHostSpec T ops)
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext) (Γ : Env) (n nX : Nat)
    (bound : Sym → Nat) {origCode : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E incFn = .ok origCode)
    (hc : (BlockLayout.layoutDirs ops origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host incFn.name (Func.spec Γ incFn.body) n nX :=
  BlockLayout.layoutDirs_lowerFn_correct S host hints E incFn Γ n nX bound incFunc_wf hl hc hu
    hfr hn hcal hex

/-! ## 6. `<= std3` Axiom Audit -/

#assert_std3 LeanQbeTest.T.CallTableRegaTest.dispatchScalar_legalTables_wf
#assert_std3 LeanQbeTest.T.CallTableRegaTest.dispatchScalar_legalTables_isLegal
#assert_std3 LeanQbeTest.T.CallTableRegaTest.dispatchPair_legalTables_isLegal
#assert_std3 LeanQbeTest.T.CallTableRegaTest.incFn_legal_spec_check
#assert_std3 LeanQbeTest.T.CallTableRegaTest.dispatchScalar_legal_tables_spec
#assert_std3 LeanQbeTest.T.CallTableRegaTest.dispatchPair_legal_tables_spec
#assert_std3 LeanQbeTest.T.CallTableRegaTest.dispatchScalarFlat_legalTables_eq
#assert_std3 LeanQbeTest.T.CallTableRegaTest.pitfall5_zeroLeaf_without_tables
#assert_std3 LeanQbeTest.T.CallTableRegaTest.pitfall5_nonZeroLeaf_with_empty_table
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFn_callTable_ok
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFn_callTable_canonIdx_ok
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFlatFnTables_callTable_eq
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFlatFnTables_callTable_canonIdx_eq
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFn_callTable_reject_no_tables
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFn_callTable_reject_no_idxReg
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFn_callTable_reject_missing_callee
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFn_callTable_labelsUnique
#assert_std3 LeanQbeTest.T.CallTableRegaTest.lowerFn_callTable_label_mem
#assert_std3 LeanQbeTest.T.CallTableRegaTest.target_lowerFn_tables_correct_demo
#assert_std3 LeanQbeTest.T.CallTableRegaTest.target_lowerFn_correct_zeroDiff_demo
#assert_std3 LeanQbeTest.T.CallTableRegaTest.layout_lowerFn_tables_correct_demo
#assert_std3 LeanQbeTest.T.CallTableRegaTest.layout_lowerFn_correct_zeroDiff_demo

end LeanQbeTest.T.CallTableRegaTest
