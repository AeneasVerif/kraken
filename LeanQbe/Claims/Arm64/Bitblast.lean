module

public import LeanQbe.T.Arm64.BitblastPlanFidelity
public import LeanQbe.T.Arm64.BitblastAriscaCert

/-!
# Bitvector Bitblasting (`kbCert` Landed + `baCert` Compilation-Only) (`Bitblast.lean`)

**Assurance Level:** **L2 (Kraken assembly-level, layout-polymorphic over directives)** for
`kbCert`; **L0 (`compilation_only`)** for `baCert`.

## Plain-English Claim
1. **Kissat + Bitblast (`kbCert`, landed)**: Composes Kissat with the `64`-fn bitblaster
   (`kb_arm64_bound_le`, `kb_arm64_emit_eq`, `kb_arm64_fnSpec`, `kb_arm64_unsat_of_host`,
   `kb_arm64_nv_unsat_run`): `X0 = 20#64 → ∀ prog, BVProg.parse progBytes = some prog → prog.Unsat`.
2. **Bitblast + ARiSCA + ArtSolver (`baCert`, compilation-only)**: `114`-fn cert exposing
   `ba_arm64_bound_le`, `ba_arm64_emit_eq`, and `ModuleOk`-conditional bridges (`ba_arm64_*`).

## Trusted Definitions (TCB)
* `BVProg.parse`, `BVLogicalExpr.Unsat`, Kraken `Host`, `step1`, `Host.exe`, `MachineData`,
  `Mem 64`.

## Explicit Non-Claims / Known Gaps
* **`baCert` is `compilation_only` (L0)**: `ba_arm64_*_of_moduleOk` assume unproved
  `(hM : ModuleOk Γ ALinked.baMod)` (`ArtSolver` WP proofs pending).
* **`kbCert` is UNSAT-only with trivial NV witness**: `kb_arm64_nv_unsat_run` executes
  `BCONST false` (`fuel = 1`) via `bvSolveTrivialUnsatCond` on `kbCert.host`, without exercising
  bitblasting or Kissat search. `kb_arm64_unsat_of_host` concludes the `∀`-form (not SAT models).
* **Kraken assembly-level (`step1` over directives) & `bv_decide_qbe` tactic gaps**: Targets
  Kraken directives, not byte-fetching `stepB`. `bv_decide_qbe` currently mints conclusion axiom
  `_leanqbe.bv_solve.ax` outside `kbCert`'s dependency cone, `.aot` performs no digest check, and
  `emit_obj_arm64.lean` passes `bindDefinedGlobalsLocally = true`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Bitblast

open Std.Tactic.BVDecide Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.Build.Arm64 LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
open LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
open LeanQbe.T.Examples.Bitblast.Spec
  (ValidBVP1 bvInitFitsCond u32At nodesOff bvSolveTrivialUnsatCond)

public section

section KeyDefinitions
/-- `bvSolveBytesSpec`: preserves `(bytes progPtr progBytes ⋆ region workPtr workCap ⋆ R)`,
guarantees `20#64 → ∀ prog, BVProg.parse = some prog → prog.Unsat`, plus trivial-UNSAT. -/
public theorem bvSolveBytesSpec_def (progPtr progLen workPtr workCap fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    bvSolveBytesSpec (progPtr, progLen, workPtr, workCap, fuel, ()) m Q X ↔
      ∃ (progBytes : List UInt8) (R : Mem 64 → Prop), progLen.toNat = progBytes.length ∧
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m ∧
        ∀ (r : BitVec 64) (m' : Mem 64),
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m' →
          (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel → r = 20#64) →
          Q (r, ()) m' := Iff.rfl

/-- `bvSolveTrivialUnsatCond`: constant-input negated-true root bytecode forcing `ret0 = 20#64`. -/
public theorem bvSolveTrivialUnsatCond_def (progPtr : BitVec 64) (progBytes : List UInt8)
    (workPtr workCap fuel : BitVec 64) :
    bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel ↔
      let pad := (8 - (workPtr.toNat % 8)) % 8
      fuel ≠ 0#64 ∧ progPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧ workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      pad + 128 ≤ workCap.toNat ∧ ValidBVP1 progBytes ∧
      bvInitFitsCond progBytes (workCap.toNat - pad) ∧
      (∀ i < u32At progBytes 3, u32At progBytes (nodesOff (u32At progBytes 2)
        (u32At progBytes 4) + 5 * i) = BVProg.opBConst) ∧
      u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
        5 * u32At progBytes 5 + 2) % 2 = 0 := Iff.rfl

/-- Unfolding the unproved `ModuleOk` hypothesis required by `baCert` compilation-only theorems. -/
public theorem moduleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔ M.namesNodup ∧ ∀ pre fn post, M.fns = pre ++ fn :: post →
      fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
        ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.1, h.2⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
end KeyDefinitions

/-- Entry stack bound guarantee for `"bv_solve_bytes"` in `KLinked.kbCert`. -/
theorem kb_arm64_bound_le : KLinked.kbCert.bound "bv_solve_bytes" ≤ 2048 :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_bound_le

/-- Kernel emission equality tying `KEmitData.{fns, hints}` to `KLinked.kbCert`. -/
theorem kb_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0 KEmitData.fns
      KEmitData.hints = Except.ok (KLinked.kbCert.code, KLinked.kbCert.bounds) :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_emit_eq

/-- Arbitrary-host `Defined` + `FnSpec` for `"bv_solve_bytes"` from `KLinked.kbCert`. -/
theorem kb_arm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "bv_solve_bytes" ∧ armTarget.FnSpec hh "bv_solve_bytes"
      bvSolveBytesSpec (KLinked.kbCert.bound "bv_solve_bytes") 0 :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_fnSpec k₀ hc hu

/-- Arbitrary-host AAPCS64 UNSAT soundness + framing for `bv_solve_bytes` (`kbCert`). -/
theorem kb_arm64_unsat_of_host [hh : Host] (k₀ : Nat)
    (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (progPtr progLen workPtr workCap fuel : BitVec 64) (progBytes : List UInt8) (m : Mem 64)
    (Rm R : Mem 64 → Prop) (s : MachineData) (ra : Int64) (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = progPtr) (hx1 : (s.regs.getXReg .X1).toBitVec = progLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = workPtr) (hx3 : (s.regs.getXReg .X3).toBitVec = workCap)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
      (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23,
      .X24, .X25, .X26, .X27, .X28, .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧
      st.data.regs.SP = s.regs.SP ∧ ∃ m', (bytes progPtr progBytes ⋆
        region workPtr workCap.toNat ⋆ Rm) m' ∧ ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
        (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
          (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧ (st.data.dmem =⋆ Eq m' ⋆ region
          (s.regs.SP.toBitVec - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
          (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R)) ⟨s, Labels.label "bv_solve_bytes"⟩ :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_unsat_of_host k₀ hc hu progPtr progLen workPtr workCap fuel
    progBytes m Rm R s ra hplen hm hx0 hx1 hx2 hx3 hx4 hra hsp hmem

/-- Unconditional concrete-host UNSAT execution witness (`ret0 = 20#64`) on `kbCert.host`. -/
theorem kb_arm64_nv_unsat_run : let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ())
    Eventually (armTarget.mach.step KLinked.kbCert.host) (fun st => armTarget.mach.pc st =
      armInit.ra0 ∧ armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
      ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (armTarget.mach.mkState (armInit.initState (KLinked.kbCert.bound "bv_solve_bytes")
        nvSlabBytes args) (armTarget.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_nv_unsat_run

/-- Entry stack bound guarantee (`≤ 2048`) for `"bv_solve_bytes_art"` in `ALinked.baCert`. -/
theorem ba_arm64_bound_le : ALinked.baCert.bound "bv_solve_bytes_art" ≤ 2048 :=
  T.Arm64.BitblastAriscaCert.ba_arm64_bound_le

/-- Kernel emission equality tying `AEmitData.{fns, hints}` to `ALinked.baCert`. -/
theorem ba_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0 AEmitData.fns
      AEmitData.hints = Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  T.Arm64.BitblastAriscaCert.ba_arm64_emit_eq

/-- Compilation-only (`hM : ModuleOk Γ ALinked.baMod` unproved): whole-module `FnSpec`. -/
theorem ba_arm64_module_fnSpec_of_moduleOk [hh : Host] (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ ALinked.baMod.fns) : armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (Γ f.name f.as f.rs) (ALinked.baCert.bound f.name) 0 :=
  T.Arm64.BitblastAriscaCert.ba_arm64_module_fnSpec_of_moduleOk Γ hM hnoex k₀ hc hu hf

/-- Compilation-only (`hM : ModuleOk Γ ALinked.baMod` unproved): entry `FnSpec`. -/
theorem ba_arm64_entry_fnSpec_of_moduleOk [hh : Host] (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "bv_solve_bytes_art" ∧ armTarget.FnSpec hh "bv_solve_bytes_art"
      (Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64])
      (ALinked.baCert.bound "bv_solve_bytes_art") 0 :=
  T.Arm64.BitblastAriscaCert.ba_arm64_entry_fnSpec_of_moduleOk Γ hM hnoex k₀ hc hu

/-- Compilation-only (`hM : ModuleOk Γ ALinked.baMod` unproved): Kraken `Eventually` lift. -/
theorem ba_arm64_entry_eventually_of_moduleOk [hh : Host] (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (prog_ptr prog_len art_ptr art_len work_ptr work_cap : BitVec 64) {m : Mem 64}
    {Q : Post [i64]} (hspec : Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64]
      (prog_ptr, prog_len, art_ptr, art_len, work_ptr, work_cap, ()) m Q (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = prog_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = prog_len)
    (hx2 : (s.regs.getXReg .X2).toBitVec = art_ptr) (hx3 : (s.regs.getXReg .X3).toBitVec = art_len)
    (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = work_cap) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_art"))
      (ALinked.baCert.bound "bv_solve_bytes_art") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23,
      .X24, .X25, .X26, .X27, .X28, .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧
      st.data.regs.SP = s.regs.SP ∧ ∃ m', Q ((st.data.regs.getXReg .X0).toBitVec, ()) m' ∧
        (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
          (ALinked.baCert.bound "bv_solve_bytes_art")) (ALinked.baCert.bound
          "bv_solve_bytes_art") ⋆ R)) ⟨s, Labels.label "bv_solve_bytes_art"⟩ :=
  T.Arm64.BitblastAriscaCert.ba_arm64_entry_eventually_of_moduleOk Γ hM hnoex k₀ hc hu prog_ptr
    prog_len art_ptr art_len work_ptr work_cap hspec s ra R hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem
end

example : ALinked.baMod.fns.length = 114 := rfl

/-- info: 'LeanQbe.Claims.Arm64.Bitblast.bvSolveBytesSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.bvSolveBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.bvSolveTrivialUnsatCond_def'
depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.bvSolveTrivialUnsatCond_def
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.moduleOk_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.moduleOk_def
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_bound_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_bound_le
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_emit_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_unsat_of_host'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_unsat_of_host
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_nv_unsat_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_nv_unsat_run
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_bound_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_bound_le
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_emit_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_module_fnSpec_of_moduleOk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_module_fnSpec_of_moduleOk
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_entry_fnSpec_of_moduleOk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_entry_fnSpec_of_moduleOk
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_entry_eventually_of_moduleOk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_entry_eventually_of_moduleOk
end LeanQbe.Claims.Arm64.Bitblast
