/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Arm64.FrameLemmas
import LeanQbe.T.Arm64.IselPairLemmas5
import LeanQbe.T.Arm64.BlockLayoutLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# AAPCS64 AArch64 Indirect Jump-Table (`callTable`) Backend & `ByteSem` Tests (`IC-4c`)

Arch-isolated (`0` x86-64 imports), `<= std3`, `0` `@[extern]`, `0` `sorry`:
1. `armFrame` configuration (`callIdxReg? = some (.reg .X9)`, `tableStride = 4`,
   `[adr x16, tbl; add x16, x16, x9, lsl #2; blr x16]`, `[b f]`, `Native.abiClean = true`,
   `noLitAddrProg = true`, and Pitfall 5 empty-table non-zero-leaf stack-frame preservation).
2. Closed 3-function indirect-call module (`fn_inc`, `fn_dec`, `dispatch`) lowered through
   `armTarget` (`Rega.lowerFlatFnTables` + `pairDirs ∘ armLayoutDirs` + `armFrame.emitTable`),
   validated by `arm64_image_check` (exercising `ImageCheck.instrLabel?`'s `.ADR` arm), discharged
   via `arm64_tablesOk_of_codeImage` + `armPostPair_lowerFn_tables_correct`, and lifted all the
   way to closed host-free `Arm64.Native.byteSem` execution (`dispatch(0, 41) = 42` and
   `dispatch(1, 41) = 40`).
3. `#assert_std3` audit on all new `IC-4c` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CallTableArm64Test

open Std Std.ExtHashMap
open Kraken
open LeanQbe.T LeanQbe.T.Notation LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. `armFrame`, `abiClean`, & Pitfall 5 Checks -/

def arithTbl : CallTable := ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩
def emptyTbl : CallTable := ⟨"empty_tbl", []⟩

theorem armFrame_callTable_config :
    armFrame.callIdxReg? = some (.reg .X9) ∧
    armFrame.tableStride = 4 ∧
    abiClean (armFrame.callTable "arith_tbl" (.reg .X9)) = true ∧
    abiClean (armFrame.emitTable arithTbl) = true ∧
    noLitAddrProg (armFrame.callTable "arith_tbl" (.reg .X9)) = true ∧
    noLitAddrProg (armFrame.emitTable arithTbl) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pitfall 5 on concrete `armTarget.toIsa`: even when `E.callees = []`
and `emptyTbl.targets = []`, `isZeroLeaf = false` and `effFrame = 16` so `BLR x16` never clobbers
caller `X30` (`LR`). -/
theorem arm_pitfall5_empty_table_nonZeroLeaf :
    let hArm : armTarget.toIsa.Hints := {}
    let E : Rega.Ext := { callees := [], exits := [] }
    Rega.isZeroLeaf armTarget.toIsa hArm E [] = true ∧
    Rega.effFrame armTarget.toIsa hArm E [] = 0 ∧
    Rega.isZeroLeaf armTarget.toIsa hArm E [emptyTbl] = false ∧
    Rega.effFrame armTarget.toIsa hArm E [emptyTbl] = 16 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Closed Indirect-Call Module, `arm64_image_check`, & `Arm64.Native.byteSem` -/

def incFlat : TFlatFn :=
  { name := "fn_inc", as := [i64], rs := [i64]
    body := .let_ ⟨.add i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ())) }

def decFlat : TFlatFn :=
  { name := "fn_dec", as := [i64], rs := [i64]
    body := .let_ ⟨.sub i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ())) }

def dispatchFlat : TFlatFn :=
  { name := "dispatch", as := [i64, i64], rs := [i64]
    body := .let_ ⟨.trunc 64 32, (.var 1, ())⟩
      (.callTable arithTbl (as := [i64]) [i64] (.var 0) (.var 1, ()) (.ret (.var 0, ()))) }

abbrev incFn : Fn := incFlat.toFn
abbrev decFn : Fn := decFlat.toFn
abbrev dispatchFn : Fn := dispatchFlat.toFn

theorem incFlat_wf : incFlat.body.wfCheck (pushTypes incFlat.as []) [] = true := rfl
theorem decFlat_wf : decFlat.body.wfCheck (pushTypes decFlat.as []) [] = true := rfl
theorem dispatchFlat_wf : dispatchFlat.body.wfCheck (pushTypes dispatchFlat.as []) [] = true := rfl

theorem incFn_wf : incFn.Wf := by t_wf_reify
theorem decFn_wf : decFn.Wf := by t_wf_reify
theorem dispatchFn_wf : dispatchFn.Wf := by t_wf_reify

def dispatchMod : Module :=
  { fns := [incFn, decFn, dispatchFn], externs := [], exits := [] }

def dispatchEnv : Env
  | "fn_inc", [.bits 64], [.bits 64] => fun (x, ()) m Q _ => Q (x + 1#64, ()) m
  | "fn_dec", [.bits 64], [.bits 64] => fun (x, ()) m Q _ => Q (x - 1#64, ()) m
  | "dispatch", [.bits 64, .bits 64], [.bits 64] => fun (tag, x, ()) m Q _ =>
      ((tag.setWidth 32 = 0#32 ∧ Q (x + 1#64, ()) m) ∨
       (tag.setWidth 32 = 1#32 ∧ Q (x - 1#64, ()) m))
  | _, _, _ => fun _ _ _ _ => False

theorem dispatchMod_acyclic : dispatchMod.checkAcyclic = true := by decide

theorem incFn_wp : ∀ xs m Q X,
    dispatchEnv "fn_inc" [i64] [i64] xs m Q X → Func.wp dispatchEnv incFn.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  exact hQ

theorem decFn_wp : ∀ xs m Q X,
    dispatchEnv "fn_dec" [i64] [i64] xs m Q X → Func.wp dispatchEnv decFn.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  exact hQ

theorem dispatchFn_wp : ∀ xs m Q X,
    dispatchEnv "dispatch" [i64, i64] [i64] xs m Q X →
      Func.wp dispatchEnv dispatchFn.body xs m Q X := by
  rintro ⟨tag, x, ⟨⟩⟩ m Q X (⟨ht0, hQ⟩ | ⟨ht1, hQ⟩)
  · refine ⟨"fn_inc",
      by change ["fn_inc", "fn_dec"][(tag.setWidth 32).toNat]? = some "fn_inc"; rw [ht0]; rfl,
      (fun r m' => r = (x + 1#64, ()) ∧ m' = m), (fun _ _ _ _ => False), ⟨rfl, rfl⟩, ?_,
      fun _ _ _ _ hf => hf.elim⟩
    rintro ⟨r, ⟨⟩⟩ m' ⟨heq, rfl⟩
    injection heq with hr; subst hr; exact hQ
  · refine ⟨"fn_dec",
      by change ["fn_inc", "fn_dec"][(tag.setWidth 32).toNat]? = some "fn_dec"; rw [ht1]; rfl,
      (fun r m' => r = (x - 1#64, ()) ∧ m' = m), (fun _ _ _ _ => False), ⟨rfl, rfl⟩, ?_,
      fun _ _ _ _ hf => hf.elim⟩
    rintro ⟨r, ⟨⟩⟩ m' ⟨heq, rfl⟩
    injection heq with hr; subst hr; exact hQ

theorem dispatchModOk : ModuleOk dispatchEnv dispatchMod :=
  Module.moduleOk_of_checkAcyclic dispatchMod_acyclic
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact incFn_wf
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact decFn_wf
        · rcases List.mem_cons.mp hf with rfl | hf
          · exact dispatchFn_wf
          · nomatch hf)
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact incFn_wp
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact decFn_wp
        · rcases List.mem_cons.mp hf with rfl | hf
          · exact dispatchFn_wp
          · nomatch hf)

def dispatchUnit : QbeUnit := ⟨dispatchMod, dispatchEnv, dispatchModOk⟩

def leafExt : Rega.Ext := { callees := [], exits := [] }
def dispatchExt : Rega.Ext :=
  { callees := [("fn_inc", [i64], [i64]), ("fn_dec", [i64], [i64])], exits := [] }

def incHints : armTarget.toIsa.Hints := { dest := .insert .empty 1 (.gpr (.reg .X0)) }
def decHints : armTarget.toIsa.Hints := { dest := .insert .empty 1 (.gpr (.reg .X0)) }
def dispatchHints : armTarget.toIsa.Hints := { dest := .insert .empty 2 (.gpr (.reg .X9)) }

def incRaw : List Directive :=
  (Rega.lowerFlatFnTables armTarget.toIsa incHints leafExt incFlat []).toOption.getD []
def decRaw : List Directive :=
  (Rega.lowerFlatFnTables armTarget.toIsa decHints leafExt decFlat []).toOption.getD []
def dispatchRaw : List Directive :=
  (Rega.lowerFlatFnTables armTarget.toIsa dispatchHints dispatchExt dispatchFlat
    [arithTbl]).toOption.getD []

def incDirs : List Directive := armTarget.toIsa.postPair incRaw
def decDirs : List Directive := armTarget.toIsa.postPair decRaw
def dispatchDirs : List Directive := armTarget.toIsa.postPair dispatchRaw
def tblDirs : List Directive := armFrame.emitTable arithTbl

def dispatchProg : _root_.Program :=
  incDirs ++ decDirs ++ dispatchDirs ++ tblDirs

theorem lower_inc_ok :
    Rega.lowerFn armTarget.toIsa incHints leafExt incFn [] = .ok incRaw := by
  rw [← Rega.lowerFlatFnTables_eq_lowerFn armTarget.toIsa incHints leafExt incFlat [] incFlat_wf]
  rfl

theorem lower_dec_ok :
    Rega.lowerFn armTarget.toIsa decHints leafExt decFn [] = .ok decRaw := by
  rw [← Rega.lowerFlatFnTables_eq_lowerFn armTarget.toIsa decHints leafExt decFlat [] decFlat_wf]
  rfl

theorem lower_dispatch_ok :
    Rega.lowerFn armTarget.toIsa dispatchHints dispatchExt dispatchFn [arithTbl] =
      .ok dispatchRaw := by
  rw [← Rega.lowerFlatFnTables_eq_lowerFn armTarget.toIsa dispatchHints dispatchExt dispatchFlat
    [arithTbl] dispatchFlat_wf]
  rfl

theorem dispatchProg_abiClean : abiClean dispatchProg = true := rfl
theorem dispatchProg_noLitAddr : noLitAddrProg dispatchProg = true := rfl

-- Kernel-validated `CodeImage` for `dispatchProg` (`arm64_image_check` scans `adr x16, arith_tbl`
-- through the new `.ADR` arm in `ImageCheck.instrLabel?`).
arm64_image_check dispatchImg := dispatchProg exports ["dispatch", "fn_inc", "fn_dec"]

private theorem infix_of_sub_prefix {α : Type} {a b c : List α} {j k : Nat}
    (h1 : a.IsInfixAt b j) (h2 : b.IsInfixAt c k) (hj : j ≤ b.length := by decide) :
    a.IsInfixAt c (k + j) := by
  rcases h1 with ⟨r1, hr1⟩; rcases h2 with ⟨r2, hr2⟩
  refine ⟨r1 ++ r2, ?_⟩
  rw [← List.drop_drop, ← hr2, List.drop_append_of_le_length hj, ← hr1, List.append_assoc]

private theorem incDirs_infix_prog : incDirs.IsInfixAt dispatchProg 0 :=
  ⟨decDirs ++ dispatchDirs ++ tblDirs, by simp [dispatchProg, List.append_assoc]⟩

private theorem decDirs_infix_prog : decDirs.IsInfixAt dispatchProg incDirs.length :=
  ⟨dispatchDirs ++ tblDirs, by simp [dispatchProg, List.append_assoc]⟩

private theorem dispatchDirs_infix_prog :
    dispatchDirs.IsInfixAt dispatchProg (incDirs.length + decDirs.length) :=
  ⟨tblDirs, by
    dsimp only [dispatchProg]
    rw [List.append_assoc (incDirs ++ decDirs) dispatchDirs tblDirs,
      ← List.length_append, List.drop_left]⟩

private theorem tblDirs_infix_prog :
    tblDirs.IsInfixAt dispatchProg
      (incDirs.length + decDirs.length + dispatchDirs.length) :=
  ⟨[], by
    dsimp only [dispatchProg]
    rw [List.append_nil,
      show incDirs.length + decDirs.length + dispatchDirs.length =
        (incDirs ++ decDirs ++ dispatchDirs).length by simp [Nat.add_assoc],
      List.drop_left]⟩

/-- `arm64_tablesOk_of_codeImage` discharges `armTarget.TablesOk` at every load address `base`. -/
theorem dispatchImg_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + dispatchImg.image.text.size < 2 ^ 64) :
    armTarget.TablesOk (imageHostOf dispatchImg.core base) [arithTbl] := by
  obtain ⟨hinf, hload⟩ := dispatchImg.hosts base hfit
  refine arm64_tablesOk_of_codeImage hload fun tbl hmem => ?_
  simp only [List.mem_singleton] at hmem; subst hmem
  exact ⟨0 + (incDirs.length + decDirs.length + dispatchDirs.length),
    infix_of_sub_prefix tblDirs_infix_prog hinf⟩

/-- Also test `armLayout_tablesOk` directly on `armLayout`. -/
theorem dispatchProg_armLayout_tablesOk :
    armTarget.TablesOk (armLayout.layoutOf dispatchProg (by decide)) [arithTbl] :=
  armLayout_tablesOk (by decide) (by decide) fun tbl hmem => by
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨_, tblDirs_infix_prog⟩

theorem dispatchImg_fnSpecs (base : Int64)
    (hfit : base.toUInt64.toNat + dispatchImg.image.text.size < 2 ^ 64) :
    let h := imageHostOf dispatchImg.core base
    armTarget.FnSpec h "fn_inc" (Func.spec dispatchEnv incFn.body) 0 0 ∧
    armTarget.FnSpec h "fn_dec" (Func.spec dispatchEnv decFn.body) 0 0 ∧
    armTarget.FnSpec h "dispatch" (Func.spec dispatchEnv dispatchFn.body) 16 0 := by
  obtain ⟨hinf, hload⟩ := dispatchImg.hosts base hfit
  let h := imageHostOf dispatchImg.core base
  have hu : armTarget.LabelsUnique h := fun i j l hi hj => hload.labels_unique i j l hi hj
  have hinc : armTarget.FnSpec h "fn_inc" (Func.spec dispatchEnv incFn.body) 0 0 :=
    armPostPair_lowerFn_tables_correct h incHints leafExt [] incFn dispatchEnv 0 0 (fun _ => 0)
      incFn_wf lower_inc_ok (infix_of_sub_prefix incDirs_infix_prog hinf) hu (by decide) (by decide)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm) (armTarget.TablesOk_nil h)
  have hdec : armTarget.FnSpec h "fn_dec" (Func.spec dispatchEnv decFn.body) 0 0 :=
    armPostPair_lowerFn_tables_correct h decHints leafExt [] decFn dispatchEnv 0 0 (fun _ => 0)
      decFn_wf lower_dec_ok (infix_of_sub_prefix decDirs_infix_prog hinf) hu (by decide) (by decide)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm) (armTarget.TablesOk_nil h)
  have hdisp : armTarget.FnSpec h "dispatch" (Func.spec dispatchEnv dispatchFn.body) 16 0 :=
    armPostPair_lowerFn_tables_correct h dispatchHints dispatchExt [arithTbl] dispatchFn
      dispatchEnv 16 0 (fun _ => 0) dispatchFn_wf lower_dispatch_ok
      (infix_of_sub_prefix dispatchDirs_infix_prog hinf) hu (by decide) (by decide)
      (fun g as bs hm => by
        rcases List.mem_cons.mp hm with h1 | hm2
        · cases h1; exact ⟨hinc, by decide⟩
        · rcases List.mem_cons.mp hm2 with h2 | hm3
          · cases h2; exact ⟨hdec, by decide⟩
          · nomatch hm3)
      (fun _ hm => nomatch hm) (dispatchImg_tablesOk base hfit)
  exact ⟨hinc, hdec, hdisp⟩

private theorem dispatch_nativeFnSpec (base : Int64)
    (hfit : base.toUInt64.toNat + dispatchImg.image.text.size < 2 ^ 64)
    (a₀ a₁ : NativeArg) :
    armTarget.FnSpec (imageHostOf dispatchImg.core base) "dispatch"
      (dispatchUnit.nativeSpec "dispatch" [a₀, a₁]) 16 0 := by
  have hdisp := (dispatchImg_fnSpecs base hfit).2.2
  refine Target.FnSpec.of_spec armTarget hdisp fun xs m Q X ⟨body, hmem, hwp⟩ => ?_
  have hb : body = dispatchFn.body := by
    rcases List.mem_cons.mp hmem with h1 | hmem
    · exact nomatch (Fn.mk.inj h1).1
    · rcases List.mem_cons.mp hmem with h2 | hmem
      · exact nomatch (Fn.mk.inj h2).1
      · rcases List.mem_cons.mp hmem with h3 | hmem
        · exact eq_of_heq (Fn.mk.inj h3).2.2.2
        · nomatch hmem
  subst hb
  exact wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hx => hx.elim) _ m hwp

def dispatch0Abi : NativeAbi := NativeAbi.ofArgs #[.imm 0, .imm 41]
def dispatch1Abi : NativeAbi := NativeAbi.ofArgs #[.imm 1, .imm 41]

theorem dispatch0_qbeCallSpec :
    QbeCallSpec dispatchUnit "dispatch" dispatch0Abi (nativeArenaDom dispatch0Abi)
      (fun _ obs => obs.rc = 42#64) := by
  refine ⟨dispatchFn.body,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by decide, fun _ h => h, fun _ _ inBufs scrBufs _ _ _ _ m _ => ?_⟩
  have hpre : dispatchEnv "dispatch" [i64, i64] [i64] (0#64, 41#64, ()) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs dispatch0Abi.outs outs ∧ rets.1 = 42#64)
      (fun _ _ _ _ => False) :=
    Or.inl ⟨rfl, #[], ArenaReadsOuts.empty, rfl⟩
  exact dispatchFn_wp (0#64, 41#64, ()) m _ _ hpre

theorem dispatch1_qbeCallSpec :
    QbeCallSpec dispatchUnit "dispatch" dispatch1Abi (nativeArenaDom dispatch1Abi)
      (fun _ obs => obs.rc = 40#64) := by
  refine ⟨dispatchFn.body,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by decide, fun _ h => h, fun _ _ inBufs scrBufs _ _ _ _ m _ => ?_⟩
  have hpre : dispatchEnv "dispatch" [i64, i64] [i64] (1#64, 41#64, ()) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs dispatch1Abi.outs outs ∧ rets.1 = 40#64)
      (fun _ _ _ _ => False) :=
    Or.inr ⟨rfl, #[], ArenaReadsOuts.empty, rfl⟩
  exact dispatchFn_wp (1#64, 41#64, ()) m _ _ hpre

theorem dispatchImg_imageOk : ImageOk dispatchImg.image ["dispatch", "fn_inc", "fn_dec"] := by
  refine ⟨by rw [checkImageCore_textSize dispatchImg.core]; decide, fun g hg => ?_⟩
  have hv := checkImageCore_hasValidEntry dispatchImg.core hg
  simp only [CodeImage.hasValidEntry] at hv
  cases he : dispatchImg.image.entry? g with
  | none => rw [he] at hv; cases hv
  | some off => rw [he] at hv; exact ⟨off, rfl, by simpa using hv⟩

/-- Closed host-free `Arm64.Native.byteSem` specification for `dispatch(0, 41) = 42`. -/
theorem dispatch0_byteSem_spec :
    dispatchImg.image.Spec byteSem (nativeArenaDom dispatch0Abi) "dispatch" dispatch0Abi
      (fun _ obs => obs.rc = 42#64) := by
  refine spec_byteSem_of_pinned dispatchImg_imageOk.size_lt
    (fun base _ => noLitAddrProg_imageHostOf dispatchImg.core dispatchProg_noLitAddr base) ?_
  exact spec_of_nativeFnSpec dispatchImg_imageOk (bound := 16) (nX := 0) (by decide)
    List.mem_cons_self dispatch0_qbeCallSpec fun base hfit =>
      ⟨dispatchImg.loaded base hfit, dispatch_nativeFnSpec base hfit (.imm 0) (.imm 41)⟩

/-- Closed host-free `Arm64.Native.byteSem` specification for `dispatch(1, 41) = 40`. -/
theorem dispatch1_byteSem_spec :
    dispatchImg.image.Spec byteSem (nativeArenaDom dispatch1Abi) "dispatch" dispatch1Abi
      (fun _ obs => obs.rc = 40#64) := by
  refine spec_byteSem_of_pinned dispatchImg_imageOk.size_lt
    (fun base _ => noLitAddrProg_imageHostOf dispatchImg.core dispatchProg_noLitAddr base) ?_
  exact spec_of_nativeFnSpec dispatchImg_imageOk (bound := 16) (nX := 0) (by decide)
    List.mem_cons_self dispatch1_qbeCallSpec fun base hfit =>
      ⟨dispatchImg.loaded base hfit, dispatch_nativeFnSpec base hfit (.imm 1) (.imm 41)⟩

/-- Closed non-vacuous `Arm64.Native.byteSem` execution of BOTH trampoline slots (`0 -> 42`,
`1 -> 40`) directly from the assembled AArch64 machine bytes. -/
theorem dispatch_both_slots_run_byteSem :
    (∃ obs, dispatchImg.image.Returns byteSem "dispatch" dispatch0Abi #[] obs ∧ obs.rc = 42#64) ∧
    (∃ obs, dispatchImg.image.Returns byteSem "dispatch" dispatch1Abi #[] obs ∧ obs.rc = 40#64) :=
  ⟨CodeImage.exists_returns_of_spec dispatch0_byteSem_spec (by decide),
   CodeImage.exists_returns_of_spec dispatch1_byteSem_spec (by decide)⟩

/-! ## 3. `<= std3` Axiom Audit -/

#assert_std3 LeanQbe.T.Arm64.armAdr_spec
#assert_std3 LeanQbe.T.Arm64.armCallReg_spec
#assert_std3 LeanQbe.T.Arm64.armJmpReg_spec
#assert_std3 LeanQbe.T.Arm64.armFrameSpec_spec
#assert_std3 LeanQbe.T.Arm64.arm_frameSpec
#assert_std3 LeanQbe.T.Arm64.emitTables_infix_of_flatMap
#assert_std3 LeanQbe.T.Arm64.armEmitTable_tablesOk
#assert_std3 LeanQbe.T.Arm64.pairFrameSpec
#assert_std3 LeanQbe.T.Arm64.pair_tablesOk_of_arm
#assert_std3 LeanQbe.T.Arm64.lowerFn_pair_tables_correct
#assert_std3 LeanQbe.T.Arm64.lowerFn_pair_correct
#assert_std3 LeanQbe.T.Arm64.arm_lowerFn_layout_pair_tables_correct
#assert_std3 LeanQbe.T.Arm64.arm_lowerFn_layout_pair_correct
#assert_std3 LeanQbe.T.Arm64.armLabelClean
#assert_std3 LeanQbe.T.Arm64.armPostPair_lowerFn_tables_correct
#assert_std3 LeanQbe.T.Arm64.armLayout_tablesOk
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_codeImage
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_codeImage_flatMap
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_build
#assert_std3 LeanQbeTest.T.CallTableArm64Test.armFrame_callTable_config
#assert_std3 LeanQbeTest.T.CallTableArm64Test.arm_pitfall5_empty_table_nonZeroLeaf
#assert_std3 LeanQbeTest.T.CallTableArm64Test.dispatchImg_tablesOk
#assert_std3 LeanQbeTest.T.CallTableArm64Test.dispatchProg_armLayout_tablesOk
#assert_std3 LeanQbeTest.T.CallTableArm64Test.dispatchImg_fnSpecs
#assert_std3 LeanQbeTest.T.CallTableArm64Test.dispatch0_byteSem_spec
#assert_std3 LeanQbeTest.T.CallTableArm64Test.dispatch1_byteSem_spec
#assert_std3 LeanQbeTest.T.CallTableArm64Test.dispatch_both_slots_run_byteSem
/-- Exported root witness referencing all private `CallTableArm64Test` theorems so `audit_axioms`
verifies their transitive proof DAG at `.exported` level while keeping leaf-test imports strictly
private (`[M6]`). -/
public theorem ic4c_arm64_test_suite_std3 : True :=
  let _ := @armFrame_callTable_config
  let _ := @arm_pitfall5_empty_table_nonZeroLeaf
  let _ := @dispatchImg_tablesOk
  let _ := @dispatchProg_armLayout_tablesOk
  let _ := @dispatchImg_fnSpecs
  let _ := @dispatch0_byteSem_spec
  let _ := @dispatch1_byteSem_spec
  let _ := @dispatch_both_slots_run_byteSem
  trivial

#assert_std3 LeanQbeTest.T.CallTableArm64Test.ic4c_arm64_test_suite_std3

end LeanQbeTest.T.CallTableArm64Test
