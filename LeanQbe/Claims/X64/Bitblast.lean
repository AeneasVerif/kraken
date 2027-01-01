module

public import LeanQbe.T.Amd64.BitblastPlanFidelity

/-!
# Bitblast + Kissat Certificate on x86-64 (`LeanQbe/Claims/X64/Bitblast.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`kbCert` (`0` `ModuleOk` hypotheses; `baCert` claims live in `Claims/X64/BitblastArisca.lean`).

## Plain-English Claim
**`kbCert` (Full `Kissat + Bitblast`, `518` fns = `454` Kissat + `64` Bitblast — PROVED):**
* `kb_x64_legalSigAll`, `kb_x64_bound_le` (`≤ 2048 B`), & `kb_x64_emit_eq`: Kernel legality,
  stack bound, and `compileModule` directive emission equality for `KEmitData.{fns, hints}`.
* `kb_x64_fnSpec` & `kb_x64_unsat_of_host`: For any `[hh : Host]` embedding `kbCert.code` with
  `LabelsUnique`, `"bv_solve_bytes"` satisfies `bvSolveBytesSpec`, frames callee-saved regs /
  heap, and proves `prog.Unsat` whenever `%rax = 20#64`.
* `kb_x64_nv_unsat_run`: Unconditional run on `kbCert.host` returning `%rax = 20#64` on
  `BCONST false` (`fuel = 1`).

## Trusted Definitions (TCB)
* `BVLogicalExpr`, `BVProg.parse`, `BVLogicalExpr.Unsat`, `bvSolveBytesSpec`, `KLinked.{kbMod,
  kbCert}`, `x64Target`, `Host`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps
* **`kbCert` is UNSAT-only (`step1`)**: Proves `%rax = 20#64 → prog.Unsat` on directives (not SAT
  / not `stepB`); `kb` runs `BCONST false`; `bv_decide_qbe` certifies via `LeanQbe.Attest` over
  `bvSolveBufUnit` (`bvSolveRealX64`, `≤ std3` + `_native_obs`, zero `_leanqbe.bv_solve.ax`);
  standalone `.aot` omits digest check; `bv_decide_qbe/c/EmitX64.lean` passes `loopAlign = false`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Bitblast

open Std.Internal.Sat Std.Tactic.BVDecide Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.Amd64.BitblastPlanFidelity
open LeanQbe.T.Examples.Bitblast LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Full LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.Build.Amd64

public section

section KeyDefinitions
/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl

/-- `x64Target.FnSpec h sym spec n nX`: machine execution satisfies `spec` on valid SysV
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    x64Target.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
        x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            x64Target.RetsIn rets st.data ∧ x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ x64Target.Defined h sym' ∧
            st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
            x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ (ra' : Int64) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
              (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl

/-- Trivial-UNSAT completeness precondition (`bvSolveTrivialUnsatCond`): non-null bounds, valid
`ValidBVP1` bytecode, fitting workspace, constant AIG nodes, and false root parity. -/
public theorem bvSolveTrivialUnsatCond_def (progPtr : BitVec 64) (progBytes : List UInt8)
    (workPtr workCap fuel : BitVec 64) :
    bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel ↔
      let pad := (8 - (workPtr.toNat % 8)) % 8
      fuel ≠ 0#64 ∧ progPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧ workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      pad + 128 ≤ workCap.toNat ∧ ValidBVP1 progBytes ∧
      bvInitFitsCond progBytes (workCap.toNat - pad) ∧
      (∀ i < u32At progBytes 3,
        u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * i) =
          BVProg.opBConst) ∧
      u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
        5 * u32At progBytes 5 + 2) % 2 = 0 := Iff.rfl

/-- `bvSolveBytesSpec`: disjoint BV program bytes & workspace region, preserved on return;
`20#64` implies parsed `BVLogicalExpr` `Unsat`, and `bvSolveTrivialUnsatCond` forces `20#64`. -/
public theorem bvSolveBytesSpec_def :
    bvSolveBytesSpec = fun ⟨progPtr, progLen, workPtr, workCap, fuel, ⟨⟩⟩ m Q _X =>
      ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
        progLen.toNat = progBytes.length ∧
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m ∧
        ∀ (r : BitVec 64) (m' : Mem 64),
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m' →
          (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel → r = 20#64) →
          Q (r, ⟨⟩) m' := rfl

end KeyDefinitions

/-- Signature legality for `518`-fn `KLinked.kbMod`. -/
theorem kb_x64_legalSigAll : LegalSigAll x64LegalTarget KLinked.kbMod.fns :=
  LeanQbe.T.Amd64.BitblastPlanFidelity.kb_x64_legalSigAll
/-- Stack bound (`≤ 2048` B) for `"bv_solve_bytes"` in `KLinked.kbCert`. -/
theorem kb_x64_bound_le : KLinked.kbCert.bound "bv_solve_bytes" ≤ 2048 :=
  LeanQbe.T.Amd64.BitblastPlanFidelity.kb_x64_bound_le
/-- Kernel `compileModule` equality for `KEmitData.{fns, hints}` (`kbCert`). -/
theorem kb_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        KEmitData.fns KEmitData.hints = Except.ok (KLinked.kbCert.code, KLinked.kbCert.bounds) :=
  LeanQbe.T.Amd64.BitblastPlanFidelity.kb_x64_emit_eq
/-- Arbitrary-`Host` `Defined` + `FnSpec` for `"bv_solve_bytes"` in `KLinked.kbCert`. -/
theorem kb_x64_fnSpec [hh : Host] (k₀ : Nat) (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) : x64Target.Defined hh "bv_solve_bytes" ∧
      x64Target.FnSpec hh "bv_solve_bytes" bvSolveBytesSpec
        (KLinked.kbCert.bound "bv_solve_bytes") 0 :=
  LeanQbe.T.Amd64.BitblastPlanFidelity.kb_x64_fnSpec k₀ hc hu

/-- Arbitrary-`Host` x86-64 UNSAT soundness + heap/callee-saved framing for `KLinked.kbCert`. -/
theorem kb_x64_unsat_of_host [hh : Host] (k₀ : Nat)
    (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64) (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = progPtr) (hrsi : s.regs.get64 .rsi = progLen)
    (hrdx : s.regs.get64 .rdx = workPtr) (hrcx : s.regs.get64 .rcx = workCap)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
        (KLinked.kbCert.bound "bv_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ m', (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            st.data.regs.get64 .rax = 20#64) ∧ (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "bv_solve_bytes"⟩ :=
  LeanQbe.T.Amd64.BitblastPlanFidelity.kb_x64_unsat_of_host k₀ hc hu progPtr progLen workPtr workCap
    fuel progBytes m Rm R s ra hplen hm hrdi hrsi hrdx hrcx hr8 hsp hmem

/-- Unconditional concrete-host x86-64 UNSAT execution (`%rax = 20#64`) on `KLinked.kbCert.host`. -/
theorem kb_x64_nv_unsat_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvSlabPtr, Proofs.Full.nvProgLen, nvSlabWorkPtr, Proofs.Full.nvWorkCap,
       Proofs.Full.nvFuel, ())
    Eventually (x64Target.mach.step KLinked.kbCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (x64Target.mach.mkState
        (x64Init.initState (KLinked.kbCert.bound "bv_solve_bytes") nvSlabBytes args)
        (x64Target.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  LeanQbe.T.Amd64.BitblastPlanFidelity.kb_x64_nv_unsat_run

end

/-- info: 'LeanQbe.Claims.X64.Bitblast.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.Bitblast.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.Bitblast.bvSolveTrivialUnsatCond_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.bvSolveTrivialUnsatCond_def
/-- info: 'LeanQbe.Claims.X64.Bitblast.bvSolveBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.bvSolveBytesSpec_def
/-- info: 'LeanQbe.Claims.X64.Bitblast.kb_x64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.kb_x64_legalSigAll
/-- info: 'LeanQbe.Claims.X64.Bitblast.kb_x64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.kb_x64_bound_le
/-- info: 'LeanQbe.Claims.X64.Bitblast.kb_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.kb_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.Bitblast.kb_x64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.kb_x64_fnSpec
/-- info: 'LeanQbe.Claims.X64.Bitblast.kb_x64_unsat_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.kb_x64_unsat_of_host
/-- info: 'LeanQbe.Claims.X64.Bitblast.kb_x64_nv_unsat_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.kb_x64_nv_unsat_run
end LeanQbe.Claims.X64.Bitblast
