module

import LeanQbe.T.Amd64.Asm.LayoutBridge
import LeanQbe.T.Amd64.Asm.LayoutElab
import LeanQbe.T.Amd64.Asm.LoopAlign
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.BenchmarkCertKit
import LeanQbe.T.Examples.LratBytes
import LeanQbeTest.T.Common.Fixtures
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.MainCertElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbe.T.Amd64.Asm.LayoutBridge
meta import LeanQbe.T.Amd64.Asm.LoopAlign

/-!
# End-to-End `LayoutBridge` & `LoopAlign` Verification Tests (`Amd64LayoutBridgeTest`)

Exercises Theorems B, C, and D (`LayoutBridge` + `LoopAlign`) end-to-end (`<= std3`):
1. Compiles a real verified multi-chunk SysV x64 `LinkedCert` (`x64BridgeCert` on `certMod`),
   assembles its code via `assembleValidated`, validates the literal `LoweredModule` in the Lean
   kernel (`checkLoweredLit ... = true` via `t_kernel_rfl`), and instantiates
   `linkedCertLit_assembled_sound`, `linkedCert_assembled_sound`, and
   `linkedCert_assembled_sound_src` onto a real `1..15`B `Host.ofLayout` with
   `CodeImageRefinesHost M0DecodeRel` and `x64Target.FnSpec` for ALL `baseAddr : Int64`.
2. Lifts `x64BridgeCert` to `LinkedCertScc` (`x64BridgeScc`) and instantiates
   `linkedCertSccLit_assembled_sound` and `linkedCertScc_assembled_sound`.
3. Validates `LeanQbe.T.Amd64.LratBytes.lratCert` (`assembleValidated lratCert.code`,
   `checkProgLowered`, `checkLoweredLit`) and instantiates `linkedCert_assembled_sound` for
   `lratCert` (`0` `Kissat/Build/*` rebuilds).
4. Exercises `LoopAlign.insertLoopNops` (Theorem D) on an unaligned backward loop (`loopSumProg`):
   verifies explicit `1..12`B `nopDir k` insertion, `0`-directive insertion when already aligned,
   exact 32-byte alignment of loop headers, byte-for-byte equality with `lowerDirectives ... true`,
   `CodeImageRefinesHost M0DecodeRel`, and `Program.wp` / `Host.eventually_nop_label` /
   `SequentialWp.wp_insertLoopNopsWith` preservation.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64LayoutBridgeTest

open Lean Meta Elab Command
open Std Std.ExtHashMap
open Kraken Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm LeanQbe.T.Asm
open LeanQbeTest.T.Common.Fixtures

/-! ## 1. Verified X64 `LinkedCert` & `LinkedCertScc` + Meta Literal Assembler -/

theorem certMod_legalSig : LegalSigAll x64LegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

compile_linked_chunks! x64BridgeCert
  x64Target x64Layout x64LegalTarget x64LabelClean certMod 2

private theorem x64BridgeCert_calls :
    checkChunksCalls [] [] (x64BridgeCert.chunks.map Chunk.acyc) = true := by
  rfl

noncomputable def x64BridgeScc :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean certMod [] [] 0 2048 [] :=
  LinkedCertScc.ofLinkedCert x64BridgeCert rfl x64BridgeCert_calls

assemble_lit! x64BridgeLm x64BridgeCert.code

theorem x64Bridge_lit_check : checkLoweredLit x64BridgeCert.code x64BridgeLm = true := by
  t_kernel_rfl

/-! ## 2. Concrete Theorem C Instantiations on `x64BridgeCert` & `x64BridgeScc` -/

/-- Unconditional concrete Theorem C witness upgrading `x64BridgeCert` from 4-byte
`x64UniformLayout` to real `1..15`B `Host.ofLayout` for EVERY `baseAddr : Int64`. -/
theorem x64BridgeCert_real_host (baseAddr : Int64) :
    ∃ h : _root_.Host,
      h.prog = x64BridgeCert.code ∧
      h.layout =
        x64BridgeLm.toLayout (checkLoweredLit_wf _ _ x64Bridge_lit_check)
          x64BridgeCert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel x64BridgeCert.code h.layout (emitText x64BridgeLm) ∧
      (∀ f ∈ certMod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule certMod certΓ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (x64BridgeCert.bound f.name) 0) :=
  linkedCertLit_assembled_sound x64BridgeCert x64Bridge_lit_check baseAddr certΓ
    certMod_acyclic certMod_wf certMod_wp

/-- Concrete `x64Target.FnSpec` for `main_entry` on the variable-length `Host.ofLayout`
at `baseAddr = 0x400000`, upgraded with zero reproof from `x64BridgeCert`. -/
theorem x64BridgeCert_main_src_at_400000 :
    ∃ h : _root_.Host,
      h.prog = x64BridgeCert.code ∧
      CodeImageRefinesHost M0DecodeRel x64BridgeCert.code h.layout (emitText x64BridgeLm) ∧
      x64Target.Defined h "main_entry" ∧
      x64Target.FnSpec h "main_entry" mainSpec (x64BridgeCert.bound "main_entry") 0 := by
  obtain ⟨h, hprog, _, _, href, hspecs⟩ := x64BridgeCert_real_host 0x400000
  obtain ⟨hdef, hfn⟩ := hspecs fnMain fnMain_mem_certMod
  have ⟨has, hrs⟩ := certMod_legalSig fnMain fnMain_mem_certMod
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem fnMain_mem_certMod))
    (certΓ_noExit "main_entry" [i64, i64] [i64]) hfn
  exact ⟨h, hprog, href, hdef, hsrc⟩

/-- Generic Theorem C witness for `x64BridgeCert` (`assemble_layout_sound`). -/
theorem x64BridgeCert_runtime_sound {lm : LoweredModule}
    (hok : assembleValidated x64BridgeCert.code = .ok lm) (baseAddr : Int64) :
    ∃ h : _root_.Host,
      h.prog = x64BridgeCert.code ∧
      CodeImageRefinesHost M0DecodeRel x64BridgeCert.code h.layout (emitText lm) ∧
      x64Target.Defined h "main_entry" ∧
      x64Target.FnSpec h "main_entry" mainSpec (x64BridgeCert.bound "main_entry") 0 := by
  obtain ⟨h, hprog, _, _, href, hspecs⟩ :=
    linkedCert_assembled_sound_src x64BridgeCert hok baseAddr certΓ
      certMod_acyclic certMod_wf certMod_wp certMod_legalSig
      (fun f hf => certΓ_noExit f.name f.as f.rs)
  obtain ⟨hdef, hfn⟩ := hspecs fnMain fnMain_mem_certMod
  exact ⟨h, hprog, href, hdef, hfn⟩

/-- Unconditional concrete Theorem C witness for `LinkedCertScc` (`x64BridgeScc`) onto
real variable-length `Host.ofLayout` for EVERY `baseAddr : Int64`. -/
theorem x64BridgeScc_real_host (baseAddr : Int64) :
    ∃ h : _root_.Host,
      h.prog = x64BridgeScc.code ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel x64BridgeScc.code h.layout (emitText x64BridgeLm) ∧
      (∀ f ∈ certMod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (LinkRec.Env.onlyFn f (x64BridgeScc.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (x64BridgeScc.bound f.name) 0) := by
  obtain ⟨h, hprog, _, hu, href, hspecs⟩ :=
    linkedCertSccLit_assembled_sound x64BridgeScc x64Bridge_lit_check baseAddr certMod_wf
  exact ⟨h, hprog, hu, href, hspecs⟩

/-- Theorem C witness instantiating `linkedCert_assembled_sound` on pre-verified
`LeanQbe.T.Amd64.LratBytes.lratCert`. -/
theorem lratCert_assembled_sound {lm : LoweredModule}
    (hok : assembleValidated LeanQbe.T.Amd64.LratBytes.lratCert.code = .ok lm)
    (baseAddr : Int64)
    (Γ : Env)
    (hacyc : LeanQbe.T.Examples.LratBytes.lratBytesModule.checkAcyclic = true)
    (hwf : ∀ f ∈ LeanQbe.T.Examples.LratBytes.lratBytesModule.fns, f.Wf)
    (hwp : ∀ f ∈ LeanQbe.T.Examples.LratBytes.lratBytesModule.fns,
      ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = LeanQbe.T.Amd64.LratBytes.lratCert.code ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel LeanQbe.T.Amd64.LratBytes.lratCert.code
        h.layout (emitText lm) ∧
      (∀ f ∈ LeanQbe.T.Examples.LratBytes.lratBytesModule.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.ofModule LeanQbe.T.Examples.LratBytes.lratBytesModule Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (LeanQbe.T.Amd64.LratBytes.lratCert.bound f.name) 0) := by
  obtain ⟨h, hprog, _, hu, href, hspecs⟩ :=
    linkedCert_assembled_sound LeanQbe.T.Amd64.LratBytes.lratCert hok baseAddr Γ hacyc hwf hwp
  exact ⟨h, hprog, hu, href, hspecs⟩

/-! ## 3. Runtime Smoke Check on Full `lratCert.code` (Meta Verification) -/

smoke_assemble! LeanQbe.T.Amd64.LratBytes.lratCert.code

/-! ## 4. Theorem D: Verified `LoopAlign` Pass & `Program.wp` Preservation -/

private def loopSumProg : _root_.Program :=
  [ .label "sum_loop"
  , nopDir 12
  , nopDir 8
  , ins (.xor (q .rax) (.regOrMem (.reg (q .rax))))
  , ins (.test (q .rdi) (.regOrMem (.reg (q .rdi))))
  , ins (.jcc .le ".Ldone")
  , .label ".Lloop"
  , ins (.add (q .rax) (.regOrMem (.reg (q .rdi))))
  , ins (.sub (q .rdi) (.imm (.int64 1)))
  , ins (.jcc .g ".Lloop")
  , .label ".Ldone"
  , ins .ret ]

private def loopSumAlignedExpected : _root_.Program :=
  [ .label "sum_loop"
  , nopDir 12
  , nopDir 8
  , ins (.xor (q .rax) (.regOrMem (.reg (q .rax))))
  , ins (.test (q .rdi) (.regOrMem (.reg (q .rdi))))
  , ins (.jcc .le ".Ldone")
  , nopDir 4
  , .label ".Lloop"
  , ins (.add (q .rax) (.regOrMem (.reg (q .rdi))))
  , ins (.sub (q .rdi) (.imm (.int64 1)))
  , ins (.jcc .g ".Lloop")
  , .label ".Ldone"
  , ins .ret ]

theorem loopSum_eq_insertLoopNopsWith :
    loopSumAlignedExpected =
      insertLoopNopsWith (fun | ".Lloop" => 4 | _ => 0) loopSumProg := by
  decide

assemble_lit! loopSumAlignedLm loopSumAlignedExpected

theorem loopSumAligned_lit_check :
    checkLoweredLit loopSumAlignedExpected loopSumAlignedLm = true := by
  t_kernel_rfl

/-- Theorem B + D literal witness on `loopSumAlignedExpected`: real `1..15`B `Kraken.Layout`,
`CodeImageRefinesHost M0DecodeRel`, and `Host.LabelsUnique` for every `baseAddr : Int64`. -/
theorem loopSumAligned_layout_sound (baseAddr : Int64) :
    ∃ h : _root_.Host,
      h.prog = loopSumAlignedExpected ∧
      h.layout =
        loopSumAlignedLm.toLayout (checkLoweredLit_wf _ _ loopSumAligned_lit_check)
          loopSumAlignedExpected baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel loopSumAlignedExpected h.layout
        (emitText loopSumAlignedLm) := by
  have r := assembleLit_layout_sound loopSumAligned_lit_check baseAddr
  obtain ⟨hsz, hu⟩ := r.2.2.2.1
  exact ⟨mkX64Host loopSumAlignedExpected _ hsz, rfl, rfl, hu, r.2.2.2.2⟩

/-- Direct `LoopAlign` WP preservation: inserting explicit `nopDir 4` before `.Lloop`
preserves `Program.wp` for any straightline block `p` via `SequentialWp.wp_insertLoopNopsWith`. -/
theorem loopAlign_sequentialWp_preserved [h : _root_.Host]
    (p : _root_.Program) (Q : MachineData → Prop) (E : Int64 → MachineData → Prop)
    (s : MachineData) (hseq : SequentialWp p Q E s) :
    _root_.Program.wp (insertLoopNopsWith (fun | ".Lloop" => 4 | _ => 0) p) Q E s :=
  SequentialWp.wp_insertLoopNopsWith _ hseq

/-- Concrete `Host.eventually_nop_label` step across `nopDir 4 :: .label ".Lloop"` inside
`loopSumAlignedExpected` on the real assembled `Host.ofLayout`. -/
theorem loopSumAligned_nop_label_step (baseAddr : Int64)
    (s : MachineData) (post : @_root_.Post MachineState) :
    let hwf := checkLoweredLit_wf _ _ loopSumAligned_lit_check
    let layout := loopSumAlignedLm.toLayout hwf loopSumAlignedExpected baseAddr
    let exe := @Kraken.Layout.apply _ _ layout loopSumAlignedExpected
    let hsz : Executable.sizeBefore exe loopSumAlignedExpected.length < 2 ^ 64 :=
      (assembleLit_layout_sound loopSumAligned_lit_check baseAddr).2.2.2.1.choose
    let hInst : _root_.Host := mkX64Host loopSumAlignedExpected layout hsz
    Eventually (step1 (@_root_.Host.exe hInst)) post ⟨s, @_root_.Host.addrOf hInst 8⟩ →
    Eventually (step1 (@_root_.Host.exe hInst)) post ⟨s, @_root_.Host.addrOf hInst 6⟩ := by
  dsimp only
  intro hnext
  exact @Host.eventually_nop_label (mkX64Host loopSumAlignedExpected _ _)
    6 4 ".Lloop" post s rfl rfl hnext

-- Runtime `LoopAlign` + byte-for-byte parity + 32B alignment checks via `run_cmd`.
run_cmd do
  let progAligned ← match insertLoopNops loopSumProg with
    | .ok p => pure p
    | .error e => throwError "insertLoopNops failed: {e}"
  unless progAligned == loopSumAlignedExpected do
    throwError "insertLoopNops output mismatch"
  let lmExplicit ← match assembleValidated progAligned with
    | .ok lm => pure lm
    | .error e => throwError "assembleValidated progAligned failed: {e}"
  let lmImplicit ← match lowerDirectives [] loopSumProg true with
    | .ok lm => pure lm
    | .error e => throwError "lowerDirectives loopAlign=true failed: {e}"
  unless (emitText lmExplicit).data.toList == (emitText lmImplicit).data.toList do
    throwError "byte-for-byte parity mismatch between insertLoopNops and loopAlign=true"
  let some loopOff := lookupLabelList (progLabelOffsets progAligned lmExplicit.items 0) ".Lloop"
    | throwError "missing .Lloop offset"
  unless loopOff % 32 == 0 do
    throwError ".Lloop not 32-byte aligned: offset {loopOff}"
  -- Verify `insertLoopNops` emits 0 directives when loop header is already 32B-aligned.
  let alignedPadProg : _root_.Program :=
    [ .label "entry"
    , nopDir 12, nopDir 12, nopDir 8
    , .label ".Lhdr"
    , ins (.jcc .g ".Lhdr")
    , ins .ret ]
  let idemp ← match insertLoopNops alignedPadProg with
    | .ok p => pure p
    | .error e => throwError "already-aligned insertLoopNops failed: {e}"
  unless idemp == alignedPadProg do
    throwError "already-aligned loop header should emit 0 NOP directives"
  logInfo m!"LoopAlign parity OK: .Lloop at offset {loopOff} (mod 32 = {loopOff % 32})"

end LeanQbeTest.T.Amd64LayoutBridgeTest
