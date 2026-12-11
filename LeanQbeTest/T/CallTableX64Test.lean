/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Frame
import LeanQbe.T.Amd64.FrameLemmas
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.BlockLayoutLemmas
import LeanQbe.T.Amd64.ScalarTarg
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Native.AbiClean
import LeanQbe.T.Amd64.Native.ByteSemDecode
import LeanQbe.T.Amd64.Native.ByteSemInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.Spill
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.RegaFlat
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Native.Std3Guard

/-!
# Amd64 8-Byte `.text` Trampoline Tables & Non-Relaxable `ElfLower` Tests (`IC-4b`)

End-to-end x86-64 verification (`<= std3`, 0 diff on `Amd64/AsmV2/ImageCheck.lean` and
`Claims/X64/*`):
1. `x64Frame` configuration (`callIdxReg? = some .rax`, `tableStride = 8`), `x64CallTable`
   (`leaq tbl(%rip), %r10; leaq (%r10, %rax, 8), %r10; call *%r10`), and `x64EmitTable`
   (`[jmp rel32 f; nop 3]`), plus `x64Scalar_frameSpec` compatibility.
2. Real x86-64 `Rega.lowerFlatFnTables` + `x64LayoutDirs` lowering of `fn_inc`, `fn_dec`,
   `dispatch`, and `dispatch_live` (with live-across-call callee-saved `.rbx`), verified under
   `x64UniformLayout` (`x64_tablesOk_of_uniformLayout`) and `x64_postPair_lowerFn_tables_correct`.
3. Pitfall 3 regression in `ElfLower`: close-range trampoline jumps (`< 30` bytes from callees)
   stay 5-byte `jmp rel32` + 3-byte `nop 3` (`0xE9 ... 0x0F 0x1F 0x00`) under both
   `loopAlign = false` and `loopAlign = true`, while an adjacent non-table local branch still
   relaxes to 2-byte `jmp rel8` (`0xEB`). Verified via `lowerDirectives_closed_sound_pinned`,
   `lowerDirectives_closed_sound_aligned_pinned`, and `x64_tablesOk_of_pinned_v2Layout`.
4. `x64_native_image` (zero edits to `ImageCheck.lean`!) + `checkTableStrides` →
   `x64_tablesOk_of_codeImage` → closed `x64Target.FnSpec` for `"dispatch"` and `"dispatch_live"`
   at every non-wrapping `base : Int64`, plus `abiClean`, `noBareRelLabelProg`, negative stride
   rejection, and `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CallTableX64Test

open Kraken
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. `x64Frame` Configuration & Trampoline Emission -/

def arithTbl : CallTable := ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩

theorem x64Frame_table_config :
    x64Frame.callIdxReg? = some .rax ∧ x64Frame.tableStride = 8 :=
  ⟨rfl, rfl⟩

theorem x64EmitTable_arith :
    x64Frame.emitTable arithTbl =
      [ .label "arith_tbl",
        x64JmpD "fn_inc", x64NopD 3,
        x64JmpD "fn_dec", x64NopD 3 ] := rfl

theorem x64CallTable_three_instrs :
    (x64Frame.callTable "arith_tbl" .rax).length = 3 := rfl

/-! ## 2. Real x86-64 `Rega` + `x64LayoutDirs` Lowering & `x64UniformLayout` Soundness -/

def incFlat : TFlatFn :=
  { name := "fn_inc"
    as := [i64]
    rs := [i64]
    body := .let_ ⟨.add i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ())) }

def decFlat : TFlatFn :=
  { name := "fn_dec"
    as := [i64]
    rs := [i64]
    body := .let_ ⟨.sub i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ())) }

def dispatchFlat : TFlatFn :=
  { name := "dispatch"
    as := [i32, i64]
    rs := [i64]
    body := .callTable arithTbl (as := [i64]) [i64] (.var 1) (.var 0, ()) (.ret (.var 0, ())) }

def dispatchLiveFlat : TFlatFn :=
  { name := "dispatch_live"
    as := [i32, i64, i64]
    rs := [i64]
    body :=
      .callTable arithTbl (as := [i64]) [i64] (.var 2) (.var 1, ())
        (.let_ ⟨.add i64, (.var 0, .var 1, ())⟩ (.ret (.var 0, ()))) }

theorem incFlat_wf : incFlat.wfCheck = true := rfl
theorem decFlat_wf : decFlat.wfCheck = true := rfl
theorem dispatchFlat_wf : dispatchFlat.wfCheck = true := rfl
theorem dispatchLiveFlat_wf : dispatchLiveFlat.wfCheck = true := rfl

def emptyExt : Rega.Ext := { callees := [], exits := [] }
def arithExt : Rega.Ext :=
  { callees := [("fn_inc", [i64], [i64]), ("fn_dec", [i64], [i64])], exits := [] }

def incHints : x64Isa.Hints :=
  { dest := .node none (.node (some (.gpr .rax)) .empty .empty) .empty }

def decHints : x64Isa.Hints :=
  { dest := .node none (.node (some (.gpr .rax)) .empty .empty) .empty }

def dispatchHints : x64Isa.Hints := {}

def dispatchLiveHints : x64Isa.Hints :=
  { saved := [.rbx]
    pre := .node (some { clearFlags := false, moves := [.mov .rbx .rdx] }) .empty .empty
    dest := .node none .empty
      (.node none (.node (some (.gpr .rax)) .empty .empty) .empty) }

/- Confirm `Spill.hints` also computes a valid hint set for `dispatchLiveFlat`. -/
#guard (Rega.lowerFlatFnTables x64Isa (Spill.hints x64Isa dispatchLiveFlat.toFn)
  arithExt dispatchLiveFlat [arithTbl]).isOk

private def unwrapCode : Except String (List Directive) → List Directive
  | .ok ds => ds
  | .error _ => []

def incOrigCode : List Directive :=
  unwrapCode (Rega.lowerFlatFnTables x64Isa incHints emptyExt incFlat [])
def decOrigCode : List Directive :=
  unwrapCode (Rega.lowerFlatFnTables x64Isa decHints emptyExt decFlat [])
def dispatchOrigCode : List Directive :=
  unwrapCode (Rega.lowerFlatFnTables x64Isa dispatchHints arithExt dispatchFlat [arithTbl])
def dispatchLiveOrigCode : List Directive :=
  unwrapCode (Rega.lowerFlatFnTables x64Isa dispatchLiveHints arithExt dispatchLiveFlat [arithTbl])

theorem incLower_ok :
    Rega.lowerFn x64Target.toIsa incHints emptyExt incFlat.toFn [] = .ok incOrigCode := by
  change Rega.lowerFn x64Isa incHints emptyExt incFlat.toFn [] = .ok incOrigCode
  rw [← Rega.lowerFlatFnTables_eq_lowerFn _ _ _ _ _ incFlat_wf]
  t_kernel_rfl

theorem decLower_ok :
    Rega.lowerFn x64Target.toIsa decHints emptyExt decFlat.toFn [] = .ok decOrigCode := by
  change Rega.lowerFn x64Isa decHints emptyExt decFlat.toFn [] = .ok decOrigCode
  rw [← Rega.lowerFlatFnTables_eq_lowerFn _ _ _ _ _ decFlat_wf]
  t_kernel_rfl

theorem dispatchLower_ok :
    Rega.lowerFn x64Target.toIsa dispatchHints arithExt dispatchFlat.toFn [arithTbl] =
      .ok dispatchOrigCode := by
  change Rega.lowerFn x64Isa dispatchHints arithExt dispatchFlat.toFn [arithTbl] =
    .ok dispatchOrigCode
  rw [← Rega.lowerFlatFnTables_eq_lowerFn _ _ _ _ _ dispatchFlat_wf]
  t_kernel_rfl

theorem dispatchLiveLower_ok :
    Rega.lowerFn x64Target.toIsa dispatchLiveHints arithExt dispatchLiveFlat.toFn [arithTbl] =
      .ok dispatchLiveOrigCode := by
  change Rega.lowerFn x64Isa dispatchLiveHints arithExt dispatchLiveFlat.toFn [arithTbl] =
    .ok dispatchLiveOrigCode
  rw [← Rega.lowerFlatFnTables_eq_lowerFn _ _ _ _ _ dispatchLiveFlat_wf]
  t_kernel_rfl

def incCode : List Directive := x64LayoutDirs incOrigCode
def decCode : List Directive := x64LayoutDirs decOrigCode
def dispatchCode : List Directive := x64LayoutDirs dispatchOrigCode
def dispatchLiveCode : List Directive := x64LayoutDirs dispatchLiveOrigCode
def tblCode : List Directive := x64EmitTable arithTbl

/-- Complete laid-out x86-64 program with `fn_inc`, `fn_dec`, `dispatch`, `dispatch_live`, and
the 8-byte `.text` trampoline table `arith_tbl`. -/
def callTblProg : _root_.Program :=
  incCode ++ decCode ++ dispatchCode ++ dispatchLiveCode ++ tblCode

theorem callTblProg_abiClean : abiClean callTblProg = true := by t_kernel_rfl
theorem callTblProg_noBareRel : noBareRelLabelProg callTblProg = true := by t_kernel_rfl

/-- Target environment assigning `x + 1` to `"fn_inc"` and `x - 1` to `"fn_dec"`. -/
def arithEnv : Env := fun sym as bs xs m Q _ =>
  match sym, as, bs, xs with
  | "fn_inc", [.bits 64], [.bits 64], (x, ()) => Q (x + 1#64, ()) m
  | "fn_dec", [.bits 64], [.bits 64], (x, ()) => Q (x - 1#64, ()) m
  | _, _, _, _ => False

private theorem inc_spec_eq (xs : Tup Val [i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : arithEnv "fn_inc" [i64] [i64] xs m Q X) :
    Func.spec arithEnv incFlat.toFn.body xs m Q X := by
  rcases xs with ⟨x, ⟨⟩⟩
  exact h

private theorem dec_spec_eq (xs : Tup Val [i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : arithEnv "fn_dec" [i64] [i64] xs m Q X) :
    Func.spec arithEnv decFlat.toFn.body xs m Q X := by
  rcases xs with ⟨x, ⟨⟩⟩
  exact h

private theorem list_isInfixAt_append_left {α : Type} (xs ys : List α) :
    xs.IsInfixAt (xs ++ ys) 0 := ⟨ys, by simp⟩

private theorem list_isInfixAt_append_right {α : Type} {xs ys zs : List α} {k : Nat}
    (h : xs.IsInfixAt zs k) : xs.IsInfixAt (ys ++ zs) (ys.length + k) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    Nat.add_sub_cancel_left]
  exact ht

private theorem inc_infix_callTblProg : incCode.IsInfixAt callTblProg 0 := by
  unfold callTblProg
  simp only [List.append_assoc]
  exact list_isInfixAt_append_left _ _

private theorem dec_infix_callTblProg : decCode.IsInfixAt callTblProg incCode.length := by
  unfold callTblProg
  simp only [List.append_assoc]
  exact list_isInfixAt_append_right (list_isInfixAt_append_left _ _)

private theorem dispatch_infix_callTblProg :
    dispatchCode.IsInfixAt callTblProg (incCode.length + decCode.length) := by
  unfold callTblProg
  simp only [List.append_assoc]
  have h1 := list_isInfixAt_append_right (ys := decCode) (list_isInfixAt_append_left dispatchCode
    (dispatchLiveCode ++ tblCode))
  have h2 := list_isInfixAt_append_right (ys := incCode) h1
  simpa [Nat.add_assoc] using h2

private theorem dispatchLive_infix_callTblProg :
    dispatchLiveCode.IsInfixAt callTblProg
      (incCode.length + (decCode.length + dispatchCode.length)) := by
  unfold callTblProg
  simp only [List.append_assoc]
  exact list_isInfixAt_append_right (list_isInfixAt_append_right (list_isInfixAt_append_right
    (list_isInfixAt_append_left _ _)))

private theorem tbl_infix_callTblProg :
    tblCode.IsInfixAt callTblProg
      (incCode.length + (decCode.length + (dispatchCode.length + dispatchLiveCode.length))) := by
  unfold callTblProg
  simp only [List.append_assoc]
  have h0 : tblCode.IsInfixAt tblCode 0 := ⟨[], by simp⟩
  have h1 := list_isInfixAt_append_right (ys := dispatchLiveCode) h0
  have h2 := list_isInfixAt_append_right (ys := dispatchCode) h1
  have h3 := list_isInfixAt_append_right (ys := decCode) h2
  have h4 := list_isInfixAt_append_right (ys := incCode) h3
  simpa [Nat.add_assoc] using h4

/-- Generic `FnSpec` derivation for `"dispatch"` and `"dispatch_live"` on ANY x86-64 host `h`
containing `callTblProg` with unique labels and `x64Target.TablesOk h [arithTbl]`. -/
theorem callTblProg_fnSpecs (h : _root_.Host) (hprog : h.prog = callTblProg)
    (hu : @_root_.Host.LabelsUnique h) (htables : x64Target.TablesOk h [arithTbl]) :
    x64Target.FnSpec h "dispatch" (Func.spec arithEnv dispatchFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchHints arithExt [arithTbl] + 8) 0 ∧
    x64Target.FnSpec h "dispatch_live" (Func.spec arithEnv dispatchLiveFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchLiveHints arithExt [arithTbl] + 8) 0 := by
  have huT : x64Target.LabelsUnique h := hu
  have hinc_spec : x64Target.FnSpec h "fn_inc" (arithEnv "fn_inc" [i64] [i64]) 0 0 := by
    have h0 := x64_postPair_lowerFn_tables_correct h incHints emptyExt [] incFlat.toFn
      arithEnv 0 0 (fun _ => 0) (Func.wf_of_denote incFlat.body rfl) incLower_ok
      (by simpa [hprog, x64Target_toIsa, x64Isa, incCode] using inc_infix_callTblProg)
      huT (by decide) (by decide) (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (fun _ hm => nomatch hm)
    intro xs m Q X hs
    exact h0 xs m Q X (inc_spec_eq xs m Q X hs)
  have hdec_spec : x64Target.FnSpec h "fn_dec" (arithEnv "fn_dec" [i64] [i64]) 0 0 := by
    have h0 := x64_postPair_lowerFn_tables_correct h decHints emptyExt [] decFlat.toFn
      arithEnv 0 0 (fun _ => 0) (Func.wf_of_denote decFlat.body rfl) decLower_ok
      (by simpa [hprog, x64Target_toIsa, x64Isa, decCode] using dec_infix_callTblProg)
      huT (by decide) (by decide) (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (fun _ hm => nomatch hm)
    intro xs m Q X hs
    exact h0 xs m Q X (dec_spec_eq xs m Q X hs)
  have hcal : ∀ (h_hints : x64Target.toIsa.Hints),
      ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ arithExt.callees →
        x64Target.FnSpec h g (arithEnv g as bs) 0 0 ∧
          Rega.effFrame x64Target.toIsa h_hints arithExt [arithTbl] + x64Frame.raBytes + 0 ≤
            Rega.effFrame x64Target.toIsa h_hints arithExt [arithTbl] + 8 := by
    intro hh g as bs hm
    simp only [arithExt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hinc_spec, by change _ + 8 + 0 ≤ _ + 8; omega⟩
    · exact ⟨hdec_spec, by change _ + 8 + 0 ≤ _ + 8; omega⟩
  refine ⟨?_, ?_⟩
  · exact x64_postPair_lowerFn_tables_correct h dispatchHints arithExt [arithTbl] dispatchFlat.toFn
      arithEnv (Rega.effFrame x64Target.toIsa dispatchHints arithExt [arithTbl] + 8) 0 (fun _ => 0)
      (Func.wf_of_denote dispatchFlat.body rfl) dispatchLower_ok
      (by simpa [hprog, x64Target_toIsa, x64Isa, dispatchCode] using dispatch_infix_callTblProg)
      huT (by omega) (by decide) (hcal dispatchHints) (fun _ hm => nomatch hm) htables
  · exact x64_postPair_lowerFn_tables_correct h dispatchLiveHints arithExt [arithTbl]
      dispatchLiveFlat.toFn arithEnv
      (Rega.effFrame x64Target.toIsa dispatchLiveHints arithExt [arithTbl] + 8) 0 (fun _ => 0)
      (Func.wf_of_denote dispatchLiveFlat.body rfl) dispatchLiveLower_ok
      (by simpa [hprog, x64Target_toIsa, x64Isa, dispatchLiveCode]
          using dispatchLive_infix_callTblProg)
      huT (by omega) (by decide) (hcal dispatchLiveHints) (fun _ hm => nomatch hm) htables

/-- `x64UniformLayout` end-to-end check using `x64_tablesOk_of_uniformLayout`. -/
theorem callTblProg_uniform_fnSpecs :
    let h := x64Layout.layoutOf callTblProg (by t_kernel_rfl)
    x64Target.TablesOk h [arithTbl] ∧
    x64Target.FnSpec h "dispatch" (Func.spec arithEnv dispatchFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchHints arithExt [arithTbl] + 8) 0 ∧
    x64Target.FnSpec h "dispatch_live" (Func.spec arithEnv dispatchLiveFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchLiveHints arithExt [arithTbl] + 8) 0 := by
  have hsmall : x64ProgSmall callTblProg = true := by t_kernel_rfl
  have hnd : x64Layout.labelsNodup callTblProg = true := by t_kernel_rfl
  let h := x64Layout.layoutOf callTblProg hsmall
  have hu : @_root_.Host.LabelsUnique h := x64Layout.labelsUnique_layoutOf hsmall hnd
  have htables : x64Target.TablesOk h [arithTbl] :=
    x64_tablesOk_of_uniformLayout h [arithTbl] rfl hu (fun tbl htbl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htbl
      subst htbl
      exact ⟨_, tbl_infix_callTblProg⟩)
  exact ⟨htables, callTblProg_fnSpecs h rfl hu htables⟩

/-! ## 3. Pitfall 3 Regression: `ElfLower` Pins Close-Range Trampoline Jumps -/

/-- Tight program placing `fn_inc` / `fn_dec` < 30 bytes from `arith_tbl` (within `±127`B) PLUS a
normal local short jump (`jmp L_after` over `nop 1`) to verify pinning is surgical to
`[jmp rel32; nop 3]` slots. -/
def closeTblProg : _root_.Program :=
  [ .label "local_branch"
  , x64JmpD "L_after"
  , x64NopD 1
  , .label "L_after"
  , .instr (.regular .W64 .W64 .ret) ] ++
  incCode ++ decCode ++ dispatchCode ++ tblCode

def closeTblGlobals : List String := ["local_branch", "fn_inc", "fn_dec", "dispatch"]

/- Verify via `ElfLower.lowerDirectives` (`loopAlign = false` and `loopAlign = true`) that:
1. Both modes succeed with `relocs = []`.
2. Every trampoline slot in `arith_tbl` is emitted as 8 bytes `[0xE9, .., 0x0F, 0x1F, 0x00]`
   (NEVER relaxed to 2-byte `0xEB` `jmp rel8` despite `< 30`B target distance!).
3. The non-table `jmp L_after` in `local_branch` STILL relaxes to 2-byte `0xEB` (`jmp rel8`). -/
run_meta do
  for loopAlign in [false, true] do
    let lm ← match lowerDirectives closeTblGlobals closeTblProg loopAlign true with
      | .ok m => pure m
      | .error e => throwError "lowerDirectives (loopAlign={loopAlign}) failed: {e}"
    unless lm.relocs.isEmpty do
      throwError "lowerDirectives (loopAlign={loopAlign}) emitted unexpected relocs"
    let some tblOff := (lm.labels.find? (·.name == "arith_tbl")).map (·.offset)
      | throwError "missing arith_tbl label"
    -- Slot 0 (`jmp fn_inc; nop 3`): 5B `E9 ...` + 3B `0F 1F 00`
    unless lm.bytes.get! tblOff == 0xE9 &&
        lm.bytes.get! (tblOff + 5) == 0x0F &&
        lm.bytes.get! (tblOff + 6) == 0x1F &&
        lm.bytes.get! (tblOff + 7) == 0x00 do
      throwError "Pitfall 3 regression (loopAlign={loopAlign}): slot 0 not 8-byte [E9..; 0F 1F 00]"
    -- Slot 1 (`jmp fn_dec; nop 3`): starts at `tblOff + 8`, 5B `E9 ...` + 3B `0F 1F 00`
    unless lm.bytes.get! (tblOff + 8) == 0xE9 &&
        lm.bytes.get! (tblOff + 13) == 0x0F &&
        lm.bytes.get! (tblOff + 14) == 0x1F &&
        lm.bytes.get! (tblOff + 15) == 0x00 do
      throwError "Pitfall 3 regression (loopAlign={loopAlign}): slot 1 not 8-byte [E9..; 0F 1F 00]"
    -- Non-table `jmp L_after` at `local_branch` still relaxes to 2-byte `0xEB` (`jmp rel8`)
    let some lbOff := (lm.labels.find? (·.name == "local_branch")).map (·.offset)
      | throwError "missing local_branch label"
    unless lm.bytes.get! lbOff == 0xEB do
      throwError "surgical pinning check failed (loopAlign={loopAlign}): local jmp did not relax"

/-- Symbolic Pitfall 3 composition (`<= std3`): any successful `lowerDirectives`
(`loopAlign = false`, `relocs = []`) on `closeTblProg` yields an `rc : RelaxChoices` and `Host`
satisfying `CodeBlobRefinesProg XedKrakenDecodeRel` AND `x64Target.TablesOk h [arithTbl]`. -/
theorem closeTblProg_elfLower_tablesOk (lm : ElfLoweredModule)
    (h : lowerDirectives closeTblGlobals closeTblProg false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (hsmall :
        ((mkX64V2Layout rc closeTblProg baseAddr).apply closeTblProg).sizeBefore
          closeTblProg.length < 2 ^ 64),
      let layout := mkX64V2Layout rc closeTblProg baseAddr
      let host := mkX64V2Host closeTblProg layout hsmall
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        closeTblProg layout (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      x64Target.TablesOk host [arithTbl] := by
  obtain ⟨rc, _, hpin, ⟨hsmall, hu⟩, href⟩ :=
    lowerDirectives_closed_sound_pinned closeTblGlobals closeTblProg true lm h hno baseAddr
  refine ⟨rc, hsmall, href, ?_⟩
  refine x64_tablesOk_of_pinned_v2Layout (rc := rc) (prog := closeTblProg) (baseAddr := baseAddr)
    rfl rfl hu ?_ ?_
  · intro i f hjmp hnop
    have hi : i < closeTblProg.length := (List.getElem?_eq_some_iff.mp hjmp).1
    have hp : isPinnedTableJmp closeTblProg[i] closeTblProg[i + 1]? = true := by
      have heq : closeTblProg[i] = x64JmpD f := (List.getElem?_eq_some_iff.mp hjmp).2
      rw [heq, hnop]
      rfl
    exact hpin i hi hp
  · intro tbl htbl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htbl
    subst htbl
    refine ⟨by decide, ?_⟩
    unfold closeTblProg
    simp only [List.append_assoc]
    have h0 : tblCode.IsInfixAt tblCode 0 := ⟨[], by simp⟩
    have h1 := list_isInfixAt_append_right (ys := dispatchCode) h0
    have h2 := list_isInfixAt_append_right (ys := decCode) h1
    have h3 := list_isInfixAt_append_right (ys := incCode) h2
    have h4 := list_isInfixAt_append_right
      (ys := [.label "local_branch", x64JmpD "L_after", x64NopD 1, .label "L_after",
        .instr (.regular .W64 .W64 .ret)]) h3
    exact ⟨_, h4⟩

/-- `loopAlign = true` Pitfall 3 pinning witness from `lowerDirectives_closed_sound_aligned_pinned`.
-/
theorem closeTblProg_elfLower_aligned_pinned (lm : ElfLoweredModule)
    (h : lowerDirectives closeTblGlobals closeTblProg true true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded closeTblProg dirsAligned ∧
      (∀ (i : Nat) (hi : i < closeTblProg.length),
        isPinnedTableJmp closeTblProg[i] closeTblProg[i + 1]? = true →
        rc.isShortBranch (brIdxAt closeTblProg i 0) = false) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned (mkX64V2Layout rc dirsAligned baseAddr)
        (CodeBlob.mkChecked .x86_64 lm.bytes) := by
  obtain ⟨rc, dirsAligned, hpad, _, hpin, _, href⟩ :=
    lowerDirectives_closed_sound_aligned_pinned closeTblGlobals closeTblProg true lm h hno baseAddr
  exact ⟨rc, dirsAligned, hpad, hpin, href⟩

/-- Mixed `RelaxChoices` matching `ElfLower`: branch 0 (`jmp L_after`) is short (`true`, 2 bytes),
while trampoline jumps 1 and 2 (`jmp fn_inc`, `jmp fn_dec`) are pinned near (`false`, 5 bytes). -/
def closeTblPinnedRc : RelaxChoices :=
  { shortBranches := #[true, false, false], alignLoopHeaders := false }

/-- Corrupted `RelaxChoices` relaxing trampoline jump 1 to 2-byte `jmp rel8` (must be rejected!).
-/
def closeTblCorruptedRc : RelaxChoices :=
  { shortBranches := #[true, true, false], alignLoopHeaders := false }

theorem closeTbl_strides_pinned_ok :
    checkTableStrides closeTblPinnedRc closeTblProg [arithTbl] = true := rfl

theorem closeTbl_strides_corrupted_reject :
    checkTableStrides closeTblCorruptedRc closeTblProg [arithTbl] = false := rfl

/-! ## 4. End-to-End `x64_native_image` + `x64_tablesOk_of_codeImage` + `FnSpec` (`<= std3`) -/

/- Validate `callTblProg` via `x64_native_image` with ZERO edits to `ImageCheck.lean`! -/
x64_native_image callTblImg := callTblProg exports ["fn_inc", "fn_dec", "dispatch", "dispatch_live"]

/- Validate `closeTblProg` with mixed short-local / pinned-trampoline `closeTblPinnedRc`! -/
x64_native_image closeTblImg (rc := closeTblPinnedRc) := closeTblProg
  exports ["local_branch", "fn_inc", "fn_dec", "dispatch"]

theorem callTblImg_strides :
    checkTableStrides .allRel32 callTblProg [arithTbl] = true := rfl

/-- Closed (`0` build hypotheses): `x64_tablesOk_of_codeImage` discharges `TablesOk` on
`callTblImg.hostOf base` at every non-wrapping `base : Int64`. -/
theorem callTblImg_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + callTblImg.text.size < 2 ^ 64) :
    x64Target.TablesOk (callTblImg.hostOf base) [arithTbl] :=
  x64_tablesOk_of_codeImage (callTblImg.loaded base hfit).2 rfl rfl callTblImg_strides

/-- Closed (`0` build hypotheses): `x64_tablesOk_of_codeImage` discharges `TablesOk` on
`closeTblImg.hostOf base` (mixed short local jump + pinned 8-byte trampoline slots!). -/
theorem closeTblImg_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + closeTblImg.text.size < 2 ^ 64) :
    x64Target.TablesOk (closeTblImg.hostOf base) [arithTbl] :=
  x64_tablesOk_of_codeImage (closeTblImg.loaded base hfit).2 rfl rfl closeTbl_strides_pinned_ok

/-- Closed end-to-end `x64Target.FnSpec` for BOTH `"dispatch"` and `"dispatch_live"` on the
kernel-validated `callTblImg` at every non-wrapping `base : Int64` (`<= std3`). -/
theorem callTblImg_fnSpecs (base : Int64)
    (hfit : base.toUInt64.toNat + callTblImg.text.size < 2 ^ 64) :
    x64Target.FnSpec (callTblImg.hostOf base) "dispatch"
      (Func.spec arithEnv dispatchFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchHints arithExt [arithTbl] + 8) 0 ∧
    x64Target.FnSpec (callTblImg.hostOf base) "dispatch_live"
      (Func.spec arithEnv dispatchLiveFlat.toFn.body)
      (Rega.effFrame x64Target.toIsa dispatchLiveHints arithExt [arithTbl] + 8) 0 :=
  callTblProg_fnSpecs (callTblImg.hostOf base) rfl (callTblImg.loaded base hfit).2.labels_unique
    (callTblImg_tablesOk base hfit)

/-- Concrete tag-0 (`fn_inc`: `x + 1`) and tag-1 (`fn_dec`: `x - 1`) `Func.spec` witnesses for
`"dispatch"` on `callTblImg`. -/
theorem dispatch_spec_tag0_tag1 (x : BitVec 64) (m : Mem 64) :
    Func.spec arithEnv dispatchFlat.toFn.body (0#32, x, ()) m
      (fun r m' => r = (x + 1#64, ()) ∧ m' = m) (fun _ _ _ _ => False) ∧
    Func.spec arithEnv dispatchFlat.toFn.body (1#32, x, ()) m
      (fun r m' => r = (x - 1#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
  refine ⟨?_, ?_⟩
  · exact ⟨"fn_inc", rfl, fun r m' => r = (x + 1#64, ()) ∧ m' = m, fun _ _ _ _ => False,
      ⟨rfl, rfl⟩, fun _ _ h => h, fun _ _ _ _ h => h.elim⟩
  · exact ⟨"fn_dec", rfl, fun r m' => r = (x - 1#64, ()) ∧ m' = m, fun _ _ _ _ => False,
      ⟨rfl, rfl⟩, fun _ _ h => h, fun _ _ _ _ h => h.elim⟩

/- Verify `closeTblImg` matches `ElfLower.lowerDirectives` (`loopAlign = false`) byte-for-byte! -/
run_meta do
  let lm ← match lowerDirectives closeTblGlobals closeTblProg false true with
    | .ok m => pure m
    | .error e => throwError "lowerDirectives failed: {e}"
  let imgBytes := (CodeImage.ofNat .x86_64 closeTblImg.textNat closeTblImg.entries).text
  unless imgBytes == lm.bytes do
    throwError "closeTblImg bytes ({imgBytes.size}B) != ElfLower bytes ({lm.bytes.size}B)"

/-- Verify Intel XED decoding (`decodeXed?` → `decodeToKraken`) on the emitted 8-byte trampoline
table suffix of `callTblImg` (`[jmp rel32 fn_inc (5B); nop 3 (3B); jmp rel32 fn_dec (5B);
nop 3 (3B)]` = last 16 bytes of `callTblImg.text`). -/
theorem callTblImg_trampoline_xed_decode :
    let sz := callTblImg.text.size
    let slot0 := callTblImg.text.extract (sz - 16) sz
    let pad0 := callTblImg.text.extract (sz - 11) sz
    let slot1 := callTblImg.text.extract (sz - 8) sz
    let pad1 := callTblImg.text.extract (sz - 3) sz
    (((decodeXed? slot0).bind decodeToKraken).map (·.len),
     ((decodeXed? pad0).bind decodeToKraken).map (·.len),
     ((decodeXed? slot1).bind decodeToKraken).map (·.len),
     ((decodeXed? pad1).bind decodeToKraken).map (·.len)) =
      (some 5, some 3, some 5, some 3) := by
  dsimp only
  t_kernel_rfl

/-! ## 5. `<= std3` Axiom Audits -/

#assert_std3 LeanQbe.T.Amd64.x64CallTable_spec
#assert_std3 LeanQbe.T.Amd64.x64_lowerFn_layout_tables_correct
#assert_std3 LeanQbe.T.Amd64.x64_postPair_lowerFn_tables_correct
#assert_std3 LeanQbe.T.Amd64.x64_tablesOk_of_slot_step
#assert_std3 LeanQbe.T.Amd64.x64_tablesOk_of_uniformLayout
#assert_std3 LeanQbe.T.Amd64.AsmV2.relaxLoop_pinned
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_pinned_sound
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_aligned_pinned_assemble
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_closed_sound_pinned
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_closed_sound_aligned_pinned
#assert_std3 LeanQbe.T.Amd64.AsmV2.NativeBridge.x64_tablesOk_of_v2Layout
#assert_std3 LeanQbe.T.Amd64.AsmV2.NativeBridge.x64_tablesOk_of_codeImage
#assert_std3 LeanQbe.T.Amd64.AsmV2.NativeBridge.x64_tablesOk_of_build
#assert_std3 LeanQbe.T.Amd64.AsmV2.NativeBridge.x64_tablesOk_of_pinned_v2Layout

#assert_std3 LeanQbeTest.T.CallTableX64Test.callTblProg_abiClean
#assert_std3 LeanQbeTest.T.CallTableX64Test.callTblProg_noBareRel
#assert_std3 LeanQbeTest.T.CallTableX64Test.callTblProg_uniform_fnSpecs
#assert_std3 LeanQbeTest.T.CallTableX64Test.closeTblProg_elfLower_tablesOk
#assert_std3 LeanQbeTest.T.CallTableX64Test.closeTblProg_elfLower_aligned_pinned
#assert_std3 LeanQbeTest.T.CallTableX64Test.callTblImg_tablesOk
#assert_std3 LeanQbeTest.T.CallTableX64Test.closeTblImg_tablesOk
#assert_std3 LeanQbeTest.T.CallTableX64Test.callTblImg_fnSpecs
#assert_std3 LeanQbeTest.T.CallTableX64Test.dispatch_spec_tag0_tag1
#assert_std3 LeanQbeTest.T.CallTableX64Test.callTblImg_trampoline_xed_decode

end LeanQbeTest.T.CallTableX64Test
