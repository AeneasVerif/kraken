module

import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import Lean.Elab.Tactic
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.KStep
import Kraken.Eval
import Kraken.Tactics
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics
import Kraken.AArch64.Sep

/-!
# Track C Held Benchmark: AArch64 `KStep` over C Structs (`record → bytes`)

Benchmarks Arm64 `LDR`/`STR`/`STP`/`LDP` stepping (`kprologue` / `kstep` / `kframe`)
refolding into structural `S.At` / `S.toBytes` over real repo C layouts:
1. `ArAigDesc` (`32B`): `of_region_frame` → `STP`/`STR W`/`LDP`/`LDR W` → `ArAigDesc.At`
2. Padded `BstNode` (`24B`, 4B `_pad0`): `LDR W`/`ADD W`/`STR W`/`STR`/`LDR` preserving `_pad0`
3. Nested `OuterDimacs` (`48B`, embedded `KissatDimacs d`): `LDP`/`ADD`/`STP`/`STR` refolding
   through nested struct setters `set_d_mv` / `set_d_nc` / `set_arena_cap`
4. Region collapse (`BstNode.of_region_frame` → `STR`/`STR W` → `BstNode.of_region`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.FrameCalc.RecordArm64KStepBenchTest

open Std Std.ExtHashMap Kraken.AArch64.Parser
open Kraken (WellFormedLayout)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

c0_record_bytes! [ArAigDesc, BstNode, OuterDimacs] "
typedef struct {
  u64 aig;
  u64 olit;
  u32 M;
  u32 I;
  u32 A;
  u32 O;
} ArAigDesc;

typedef struct {
  u64 left;
  u32 key;
  u64 right;
} BstNode;

typedef struct {
  u64 mv;
  u64 nc;
  u64 cur;
  u64 val;
} KissatDimacs;

typedef struct {
  KissatDimacs d;
  u64 arena_cap;
  u64 wcap;
} OuterDimacs;
"

private theorem ext32_setWidth64 (x : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.setWidth 64 x) = x := by
  ext i hi; simp [hi, show i < 64 by omega]

private theorem ksimp_ofInt_ofBytes64 (v : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl v

private theorem ksimp_ofInt_ofBytes32 (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes 32 4 rfl v

private theorem ksimp_int64_toInt_1 : (1 : Int64).toInt = 1 := rfl
private theorem ksimp_bv_ofInt32_1 : BitVec.ofInt 32 1 = 1#32 := rfl
private theorem ksimp_bv_ofInt64_1 : BitVec.ofInt 64 1 = 1#64 := rfl

attribute [local ksimp] BitVec.extractLsb'_eq_self ext32_setWidth64
  ksimp_ofInt_ofBytes64 ksimp_ofInt_ofBytes32

local syntax (name := tacSimpLastSep)
  "simp_last_sep" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

@[local tactic tacSimpLastSep]
private meta def elabSimpLastSep : Lean.Elab.Tactic.Tactic := fun stx => do
  let `(tactic| simp_last_sep [$xs,*]) := stx | Lean.Elab.throwUnsupportedSyntax
  Lean.Elab.Tactic.withMainContext do
    let mut lastSep? : Option Lean.FVarId := none
    for decl in ← Lean.getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← Lean.instantiateMVars decl.type
      if (ty.isApp && ty.appFn!.getAppFn.isConstOf ``Std.ExtHashMap.sep) ||
         ty.getAppFn.isConstOf ``Std.ExtHashMap.sep then
        lastSep? := some decl.fvarId
    if let some fv := lastSep? then
      let g ← Lean.Elab.Tactic.getMainGoal
      let (_, g') ← g.revert #[fv]
      Lean.Elab.Tactic.replaceMainGoal [g']
      Lean.Elab.Tactic.evalTactic (← `(tactic| simp +zetaDelta only [$xs,*]))
      let g2 ← Lean.Elab.Tactic.getMainGoal
      let (_, g3) ← g2.intro1P
      Lean.Elab.Tactic.replaceMainGoal [g3]

/-! ## 1. `ArAigDesc` (`32B`): `of_region_frame` + `STP`/`STR W`/`LDP`/`LDR W` -/

def arm_ar_init_read_prog : Program := ⸨prog|
  stp x1, x2, [sp, #0]
  str w3, [sp, #16]
  str w4, [sp, #20]
  str w5, [sp, #24]
  str w6, [sp, #28]
  ldp x7, x9, [sp, #0]
  ldr w10, [sp, #24]
⸩

theorem arm_ar_init_read_correct [layout : WellFormedLayout arm_ar_init_read_prog]
    (s₀ : MachineData)
    (R : DataMem → Prop)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (hm : (region s₀.regs.SP.toBitVec 32 ⋆ R) s₀.dmem) :
    Eventually (step1 arm_ar_init_read_prog.toExecutable)
      (fun s' =>
        s'.1.regs.X7 = s₀.regs.X1 ∧
        s'.1.regs.X9 = s₀.regs.X2 ∧
        s'.1.regs.X10 =
          UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 s₀.regs.X5.toBitVec)) ∧
        (Eq (({ aig := s₀.regs.X1.toBitVec,
                 olit := s₀.regs.X2.toBitVec,
                 M := BitVec.extractLsb' 0 32 s₀.regs.X3.toBitVec,
                 I := BitVec.extractLsb' 0 32 s₀.regs.X4.toBitVec,
                 A := BitVec.extractLsb' 0 32 s₀.regs.X5.toBitVec,
                 O := BitVec.extractLsb' 0 32 s₀.regs.X6.toBitVec } : ArAigDesc).At
              s₀.regs.SP.toBitVec) ⋆ R)
          s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  obtain ⟨desc0, hdesc0⟩ := ArAigDesc.of_region_frame hm
  clear hm
  kprologue arm_ar_init_read_prog with s₀
  simp only at hdesc0 hsp_align
  have h_pos16 : (16 : Int64).toInt = 16 := rfl
  have h_pos20 : (20 : Int64).toInt = 20 := rfl
  have h_pos24 : (24 : Int64).toInt = 24 := rfl
  have h_pos28 : (28 : Int64).toInt = 28 := rfl
  sym =>
  kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int64.toInt_zero]
  sym =>
  kstep; kframe; kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos16]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos20]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos24]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos28]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int64.toInt_zero]
  sym =>
  kstep; kframe; kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos24]
  sym =>
  kstep; kframe; kstep
  tactic =>
  apply Eventually.done
  refine ⟨rfl, rfl, rfl, ?_⟩
  framecalc

/-! ## 2. Padded `BstNode` (`24B`): read-modify-write preserving `_pad0` -/

def arm_bst_bump_key_prog : Program := ⸨prog|
  ldr w1, [sp, #8]
  add w1, w1, #1
  str w1, [sp, #8]
  str x2, [sp, #16]
  ldr x3, [sp, #0]
⸩

theorem arm_bst_bump_key_correct [layout : WellFormedLayout arm_bst_bump_key_prog]
    (s₀ : MachineData)
    (b : BstNode) (R : DataMem → Prop)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (hm : (Eq (b.At s₀.regs.SP.toBitVec) ⋆ R) s₀.dmem) :
    Eventually (step1 arm_bst_bump_key_prog.toExecutable)
      (fun s' =>
        s'.1.regs.X3 = UInt64.ofBitVec b.left ∧
        (Eq (({ b with key := b.key + 1#32, right := s₀.regs.X2.toBitVec } : BstNode).At
            s₀.regs.SP.toBitVec) ⋆ R)
          s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue arm_bst_bump_key_prog with s₀
  simp only at hm hsp_align
  have h_pos8 : (8 : Int64).toInt = 8 := rfl
  have h_pos16 : (16 : Int64).toInt = 16 := rfl
  sym =>
  kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos8]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos8]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos16]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int64.toInt_zero]
  sym =>
  kstep; kframe; kstep
  tactic =>
  apply Eventually.done
  simp_last_sep [ksimp_ofInt_ofBytes64, ksimp_ofInt_ofBytes32, ext32_setWidth64,
    ksimp_int64_toInt_1, ksimp_bv_ofInt32_1]
  refine ⟨trivial, ?_⟩
  framecalc

/-! ## 3. Nested `OuterDimacs` (`48B`): `LDP`/`ADD`/`STP`/`STR` refold into `KissatDimacs d` -/

def arm_outer_dimacs_prog : Program := ⸨prog|
  ldp x1, x2, [sp, #0]
  add x1, x1, #1
  stp x1, x2, [sp, #0]
  str x3, [sp, #32]
⸩

theorem arm_outer_dimacs_correct [layout : WellFormedLayout arm_outer_dimacs_prog]
    (s₀ : MachineData)
    (o : OuterDimacs) (R : DataMem → Prop)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (hm : (Eq (o.At s₀.regs.SP.toBitVec) ⋆ R) s₀.dmem) :
    Eventually (step1 arm_outer_dimacs_prog.toExecutable)
      (fun s' =>
        (Eq (({ o with d := { o.d with mv := o.d.mv + 1#64 }, arena_cap := s₀.regs.X3.toBitVec }
            : OuterDimacs).At s₀.regs.SP.toBitVec) ⋆ R)
          s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue arm_outer_dimacs_prog with s₀
  simp only at hm hsp_align
  have h_pos32 : (32 : Int64).toInt = 32 := rfl
  sym =>
  kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep; kframe; kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep; kframe; kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos32]
  sym =>
  kstep; kframe; kstep
  tactic =>
  apply Eventually.done
  simp_last_sep [ksimp_ofInt_ofBytes64, BitVec.extractLsb'_eq_self, ksimp_int64_toInt_1,
    ksimp_bv_ofInt64_1]
  framecalc

/-! ## 4. Padded `BstNode` region lifecycle (`of_region_frame` → writes → `region`) -/

def arm_bst_init_free_prog : Program := ⸨prog|
  str x1, [sp, #0]
  str w2, [sp, #8]
  str x3, [sp, #16]
⸩

theorem arm_bst_init_free_correct [layout : WellFormedLayout arm_bst_init_free_prog]
    (s₀ : MachineData)
    (R : DataMem → Prop)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (hm : (region s₀.regs.SP.toBitVec 24 ⋆ R) s₀.dmem) :
    Eventually (step1 arm_bst_init_free_prog.toExecutable)
      (fun s' => (region s₀.regs.SP.toBitVec 24 ⋆ R) s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  obtain ⟨b0, hb0⟩ := BstNode.of_region_frame hm
  clear hm
  kprologue arm_bst_init_free_prog with s₀
  simp only at hb0 hsp_align
  have h_pos8 : (8 : Int64).toInt = 8 := rfl
  have h_pos16 : (16 : Int64).toInt = 16 := rfl
  sym =>
  kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int64.toInt_zero]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos8]
  sym =>
  kstep; kframe; kstep
  tactic =>
  simp only [hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos16]
  sym =>
  kstep; kframe; kstep
  tactic =>
  apply Eventually.done
  framecalc

#eval Lean.collectAxioms ``arm_ar_init_read_correct
#eval Lean.collectAxioms ``arm_bst_bump_key_correct
#eval Lean.collectAxioms ``arm_outer_dimacs_correct
#eval Lean.collectAxioms ``arm_bst_init_free_correct

end LeanQbeTest.T.FrameCalc.RecordArm64KStepBenchTest
