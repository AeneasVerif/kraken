module

import LeanQbe.T.Arm64.Asm.LayoutBridge
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.BenchmarkCertKit
import LeanQbeTest.T.Common.Fixtures
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.FlatLemmas
meta import Lean
import LeanQbe.T.MainCertElab
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.TargLemmas
meta import LeanQbe.T.Arm64.Asm.Lower
meta import LeanQbe.T.Arm64.Asm.LowerSound
meta import LeanQbe.T.Arm64.Asm.Decode
meta import LeanQbe.T.Arm64.Asm.LayoutBridge
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AArch64 Assembled Layout Bridge End-to-End Tests (`Arm64LayoutBridgeTest`)

End-to-end verification of `LeanQbe.T.Arm64.Asm.LayoutBridge` on real compiled AArch64
certificates (zero Kissat rebuilds):
1. Upgrades a real 6-function compiled `LinkedCert` (`certMod`) directly to
   `Kraken.AArch64.Host.ofLayout` (`loweredHost`) + `CodeImageRefinesHost Arm64DecodeRel`
   via `linkedCert_assembled_sound_src`, projecting to concrete Kraken
   `Eventually (step1 Host.exe)`.
2. Upgrades a real 2-function compiled `LinkedCertScc` (`sccSampleMod`) via
   `linkedCertScc_assembled_sound_src` to `loweredHost` + `CodeImageRefinesHost`.
3. Exercises `.p2align 4` loop alignment + padded 8B literal pool layout (`loweredLayout`,
   `lowerDirectives_label_addrOf`, `arm64_codeImageRefinesHost`).
4. Runs `MetaM` checks lowering actual `armCert.code`, `armSccCert.code`, and a `.p2align 4`
   + literal-pool program, plus `Common.AxiomAudit.checkAllowedAxioms` (`<= std3`, `0 unsafe`)
   and `Common.AxiomAudit.checkNoForbiddenMods` (`0` x86-64 leakage).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64LayoutBridgeTest

open Std Std.ExtHashMap
open Lean Lean.Meta
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Asm LeanQbe.T.Asm
open LeanQbe.T.LinkRec
open Kraken
open LeanQbeTest.T.Common.Fixtures
open LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. Compiled `LinkedCert` & `LinkedCertScc` Certificates on `armTarget` -/

compile_linked_chunks! armCert
  armTarget armLayout armLegalTarget armLabelClean certMod 2 (compile := true)

def sccSampleMod : BudgetModule :=
  { fns := [⟨fnScale, 8, 8⟩, ⟨fnInc, 8, 8⟩] }

theorem sccSampleMod_wf : ∀ f ∈ sccSampleMod.toModule.fns, f.Wf := by
  intro f hf
  simp [sccSampleMod, BudgetModule.toModule] at hf
  rcases hf with rfl | rfl
  · exact fnScale_wf
  · exact fnInc_wf

compile_linked_budget_scc! armSccCert
  armTarget armLayout armLegalTarget armLabelClean sccSampleMod 1 (maxBound := 256)
  (compile := true)

/-! ## 2. Zero-Reproof Certificate Upgrades to `loweredHost` & `CodeImageRefinesHost` -/

/-- Assembled `Host.ofLayout` for `armCert` at `baseAddr`. -/
@[instance_reducible] noncomputable def armCertHost
    (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals armCert.code false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) : _root_.Host :=
  loweredHost baseAddr globals (armCert.code ++ ([] : List Sym).map armTarget.frame.label)
    false lm (by simp only [List.map_nil, List.append_nil]; exact hlow) hsz

/-- Assembled `Host.ofLayout` for `armSccCert` at `baseAddr`. -/
@[instance_reducible] noncomputable def armSccCertHost
    (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals armSccCert.code false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) : _root_.Host :=
  loweredHost baseAddr globals (armSccCert.code ++ ([] : List Sym).map armTarget.frame.label)
    false lm (by simp only [List.map_nil, List.append_nil]; exact hlow) hsz

/-- Real 6-function `LinkedCert` upgraded to `loweredHost` (`armCertHost`) +
`CodeImageRefinesHost` + `Host.LabelsUnique` via `linkedCert_assembled_sound_src`. -/
theorem armCert_assembled_sound
    (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals armCert.code false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    {f : Fn} (hf : f ∈ certMod.fns)
    (has : armLegalTarget.legalSig f.as = f.as)
    (hrs : armLegalTarget.legalSig f.rs = f.rs) :
    let h := armCertHost baseAddr globals lm hlow hsz
    armTarget.Defined h f.name ∧
    armTarget.FnSpec h f.name (certΓ f.name f.as f.rs) (armCert.bound f.name) 0 ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h :=
  linkedCert_assembled_sound_src armCert baseAddr globals lm
    (by simp only [List.map_nil, List.append_nil]; exact hlow) hsz
    certΓ certMod_acyclic certMod_wf certMod_wp hf has hrs (certΓ_noExit f.name f.as f.rs)

/-- Concrete Kraken Arm64 `Eventually (step1 h.exe)` execution theorem directly on the
assembled `loweredHost` image of `armCert` (`main_entry(p, d) = mainVal v d`). -/
theorem armCert_assembled_main_eventually
    (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals armCert.code false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (p v d : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = p) (hx1 : (s.regs.getXReg .X1).toBitVec = d)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armCert.bound "main_entry"))
        (armCert.bound "main_entry") ⋆ R) :
    letI : Host := armCertHost baseAddr globals lm hlow hsz
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (st.data.regs.getXReg .X0).toBitVec = mainVal v d ∧
        (st.data.dmem =⋆ cell64 p (pairMem v d) ⋆
          region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armCert.bound "main_entry"))
            (armCert.bound "main_entry") ⋆ R))
      ⟨s, Labels.label "main_entry"⟩ := by
  let h := armCertHost baseAddr globals lm hlow hsz
  obtain ⟨_, hfn, _, _⟩ := armCert_assembled_sound baseAddr globals lm hlow hsz fnMain_mem_certMod
    (by decide) (by decide)
  change armTarget.FnSpec h "main_entry" mainSpec (armCert.bound "main_entry") 0 at hfn
  obtain ⟨m, hm, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hmem
  have hargs : armTarget.ArgsIn (as := [i64, i64]) (p, d, ()) s :=
    ⟨_, rfl,
      .cons ⟨by decide, by simpa [get_reg] using hx0⟩
        (.cons ⟨by decide, by simpa [get_reg] using hx1⟩ .nil)⟩
  have hspec : mainSpec (p, d, ()) m
      (fun (r, ()) m' => r = mainVal v d ∧ cell64 p (pairMem v d) m')
      (fun _ _ _ _ => False) :=
    ⟨v, emp, by rwa [sep_emp], fun _ hm' => ⟨rfl, by rwa [sep_emp] at hm'⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (arm64_of_returns (hh := h) hfn hspec s ra R hargs hra hsp hmEq)
  rintro st ⟨hpc, _, _, ⟨r, ⟨⟩⟩, m', ⟨rfl, hm'⟩, hrets, hmem'⟩
  have hx0' : (st.data.regs.getXReg .X0).toBitVec = mainVal v d := by
    simpa [armInit, get_reg] using armInit.retsIn_singleton (mainVal v d) st.data hrets
  exact ⟨hpc, hx0', sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmem'⟩

/-- Real 2-function `LinkedCertScc` upgraded to `loweredHost` (`armSccCertHost`) +
`CodeImageRefinesHost` + `Host.LabelsUnique` via `linkedCertScc_assembled_sound_src`. -/
theorem armSccCert_assembled_sound
    (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals armSccCert.code false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (Γ₀ : Env) {f : Fn} (hf : f ∈ sccSampleMod.toModule.fns)
    (has : armLegalTarget.legalSig f.as = f.as)
    (hrs : armLegalTarget.legalSig f.rs = f.rs) :
    let h := armSccCertHost baseAddr globals lm hlow hsz
    armTarget.Defined h f.name ∧
    armTarget.FnSpec h f.name
      (legalEnv armLegalTarget (Env.onlyFn f (armSccCert.sem Γ₀)) f.name f.as f.rs)
      (armSccCert.bound f.name) 0 ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h :=
  linkedCertScc_assembled_sound_src armSccCert baseAddr globals lm
    (by simp only [List.map_nil, List.append_nil]; exact hlow) hsz
    Γ₀ sccSampleMod_wf hf has hrs

/-- Standalone `.p2align 4` loop-header + literal-pool layout refinement bundle. -/
theorem loopPool_bridge_sound
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs true = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) :
    let h := loweredHost baseAddr globals dirs true lm hlow hsz
    (∀ j, 0 < loweredInsnSize lm j) ∧
    Kraken.Executable.sizeBefore h.exe h.prog.length = (emitText lm).size ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h :=
  ⟨loweredInsnSize_pos lm (lowerDirectives_wf globals dirs true lm hlow),
   assembledProg_sizeBefore_total baseAddr globals dirs true lm hlow,
   arm64_codeImageRefinesHost baseAddr globals dirs true lm hlow hsz,
   lowerDirectives_labelsUnique baseAddr globals dirs true lm hlow hsz⟩

/-! ## 3. Live `MetaM` End-to-End Lowering, Decode, Literal-Pool, & Axiom Checks -/

private meta def checkLoweredImage (tag : String) (globals : List String)
    (dirs : List _root_.Directive) (loopAlign : Bool) : MetaM LoweredModule := do
  match lowerDirectives globals dirs loopAlign with
  | .error e => throwError "{tag}: lowerDirectives failed: {e}"
  | .ok lm =>
    let text := emitText lm
    if text.size != lm.poolStart + 8 * lm.poolEntries.length then
      throwError "{tag}: emitText size mismatch"
    for h : i in [0 : lm.insns.length] do
      let li := lm.insns[i]
      if li.offset != 4 * i then
        throwError "{tag}: insn offset mismatch at {i}"
      let w := readU32LE text li.offset
      if decode w != some li.resolved then
        throwError "{tag}: decode mismatch at {i}"
      if let some slot := li.poolSlot? then
        let got := readU64LE text (lm.poolStart + 8 * slot)
        if got != lm.poolEntries[slot]! then
          throwError "{tag}: literal pool mismatch at slot {slot}"
    return lm

private meta def loopPoolTestDirs : List _root_.Directive :=
  let r0 : RegOrZr .W64 := .low (.reg .X0) .W64
  let r1 : RegOrZr .W64 := .low (.reg .X1) .W64
  let r30 : RegOrZr .W64 := .low (.reg .X30) .W64
  [ .label "loop_pool_fn"
  , .instr ⟨.W64, .LDR r0 (.lit (.pool { expr := .int64 0x1122334455667788 }))⟩
  , .label "loop_pool_fn.Lhdr"
  , .instr ⟨.W64, .CBZ r1 (.label "loop_pool_fn.Ldone")⟩
  , .instr ⟨.W64, .B (.label "loop_pool_fn.Lhdr")⟩
  , .label "loop_pool_fn.Ldone"
  , .instr ⟨.W64, .RET r30⟩ ]

run_meta do
  let certCode := armCert.aux.c0_code ++ armCert.aux.c1_code ++ armCert.aux.c2_code
  let _lmCert ← checkLoweredImage "armCert" (certMod.fns.map Fn.name) certCode false
  let sccCode := armSccCert.aux.c0_code ++ armSccCert.aux.c1_code
  let _lmScc ← checkLoweredImage "armSccCert"
    (sccSampleMod.toModule.fns.map Fn.name) sccCode false
  let lmLoop ← checkLoweredImage "loopPool" ["loop_pool_fn"] loopPoolTestDirs true
  if !lmLoop.insns.any (·.isAlignNop) then
    throwError "loopPool: expected .p2align 4 NOP insertion"
  if !lmLoop.needPadWord || lmLoop.poolEntries != [UInt64.ofBitVec 0x1122334455667788#64] then
    throwError "loopPool: expected needPadWord = true and 1 literal pool entry"
  let hdrLbl? := lmLoop.labels.find? (·.name == "loop_pool_fn.Lhdr")
  match hdrLbl? with
  | none => throwError "loopPool: missing loop_pool_fn.Lhdr label"
  | some lb =>
    if lb.offset % 16 != 0 then
      throwError "loopPool: expected 16-byte aligned loop_pool_fn.Lhdr, got offset {lb.offset}"
  checkAllowedAxioms
    [ ``LeanQbe.T.Arm64.Asm.loweredInsnSize_pos
    , ``LeanQbe.T.Arm64.Asm.assembledProg_sizeBefore_total
    , ``LeanQbe.T.Arm64.Asm.lowerDirectives_labelsUnique
    , ``LeanQbe.T.Arm64.Asm.lowerDirectives_label_addrOf
    , ``LeanQbe.T.Arm64.Asm.codeImageRefinesHost_of_decode
    , ``LeanQbe.T.Arm64.Asm.arm64_codeImageRefinesHost
    , ``LeanQbe.T.Arm64.Asm.linkedCert_assembled_sound
    , ``LeanQbe.T.Arm64.Asm.linkedCert_assembled_sound_noAlignNop
    , ``LeanQbe.T.Arm64.Asm.linkedCert_assembled_sound_src
    , ``LeanQbe.T.Arm64.Asm.linkedCertScc_assembled_sound
    , ``LeanQbe.T.Arm64.Asm.linkedCertScc_assembled_sound_noAlignNop
    , ``LeanQbe.T.Arm64.Asm.linkedCertScc_assembled_sound_src
    , ``LeanQbeTest.T.Arm64LayoutBridgeTest.armCert_assembled_sound
    , ``LeanQbeTest.T.Arm64LayoutBridgeTest.armCert_assembled_main_eventually
    , ``LeanQbeTest.T.Arm64LayoutBridgeTest.armSccCert_assembled_sound
    , ``LeanQbeTest.T.Arm64LayoutBridgeTest.loopPool_bridge_sound
    ]
  let env ← getEnv
  checkNoForbiddenMods "Arm64LayoutBridgeTest" env.header.moduleNames
    (fun m => isForbiddenX64Mod m || isForbiddenVecMod m || isForbiddenVllMod m)

end LeanQbeTest.T.Arm64LayoutBridgeTest
