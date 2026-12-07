/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AigerBmcCert

/-!
# Certified SysV x86-64 AIGER 1.9 `k`-Step BMC Claims (`Claims.X64.AigerBmc`)

Self-contained audit entrypoint for LeanQBE's closed `580`-fn SysV x86-64 AIGER 1.9 bounded
model checker (`AigerBmc`, `2152` B entry stack `≤ 4096` B across all `580` functions).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.AigerBmc

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AigerBmcCert
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.KissatLink (cecPlanLinkedMod)
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Link
open LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv
open LeanQbe.T.Examples.Cec.BmcLinkedBridge
open LeanQbe.T.Examples.Cec.Build.Amd64

public section

section KeyDefinitions

/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl

/-- `x64Target.FnSpec h sym spec n nX`: SysV execution satisfies `spec` on `n`-byte frame `R`. -/
theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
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

/-- Trusted AIGER 1.9 safety reachability (`c U (c ∧ b)` at cycle `k` on property `i`). -/
theorem Aiger19_BadReachableAt_def (g : Aiger19) (i k : Nat) :
    g.BadReachableAt i k =
      (∃ (h : i < g.badLits.size) (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I),
        (g.base.toSeqCircuit).initOk s0 ∧
        (∀ t ≤ k, ∀ c ∈ g.cons.toList,
          g.base.evalLit (tr t) (stateAt g.base.toSeqCircuit s0 tr t) c = true) ∧
        g.base.evalLit (tr k) (stateAt g.base.toSeqCircuit s0 tr k) g.badLits[i] = true) :=
  rfl

/-- Bounded safety: property `i` does not fire within cycles `0 .. k`. -/
theorem Aiger19_SafeUpTo_def (g : Aiger19) (i k : Nat) :
    g.SafeUpTo i k = ∀ t ≤ k, ¬ g.BadReachableAt i t := rfl

/-- `48`-byte `BmcDesc` descriptor footprint `bmcDescMem descPtr d`. -/
theorem bmcDescMem_def (descPtr : BitVec 64) (d : BmcDescState) :
    bmcDescMem descPtr d =
      (array64 descPtr d.u64s ⋆ array (t := i32) (descPtr + 32#64) [d.prop, d.k] ⋆
        array64 (descPtr + 40#64) [d.rsvd]) := rfl

/-- `24`-fn BMC module with sole extern `cec_check_bytes`. -/
theorem aigBmcModule_def :
    aigBmcModule = { fns := aigBmcFns, externs := aigBmcExterns, exits := [] } := rfl

/-- Closed `580`-fn linked BMC + CEC + Bitblast + Kissat module. -/
theorem aigBmcLinkedMod_def : aigBmcLinkedMod = cecPlanLinkedMod.link aigBmcModule := rfl

end KeyDefinitions

/-- All `580` signatures in `BmcLinked.bmcMod` satisfy `x64LegalTarget`. -/
theorem bmc_x64_legalSigAll : LegalSigAll x64LegalTarget BmcLinked.bmcMod.fns :=
  AigerBmcCert.bmc_x64_legalSigAll

/-- Stack bound (`≤ 4096` B) for `"aig_bmc"` in `bmcCert`. -/
theorem bmc_x64_bound_le : BmcLinked.bmcCert.bound "aig_bmc" ≤ 4096 :=
  AigerBmcCert.bmc_x64_bound_le

/-- Exact stack bound (`2152` B) for `"aig_bmc"` in `bmcCert`. -/
theorem bmc_x64_bound_eq : BmcLinked.bmcCert.bound "aig_bmc" = 2152 :=
  AigerBmcCert.bmc_x64_bound_eq

/-- Whole-module stack bound check (`≤ 4096` B across all `580` functions). -/
theorem bmc_x64_bounds_le :
    (BmcLinked.bmcCert.bounds.all fun p => Nat.ble p.2 4096) = true :=
  AigerBmcCert.bmc_x64_bounds_le

/-- Kernel `compileModule` emission identity reproducing `BmcLinked.bmcCert.code`. -/
theorem bmc_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        BmcEmitData.fns BmcEmitData.hints =
      Except.ok (BmcLinked.bmcCert.code, BmcLinked.bmcCert.bounds) :=
  AigerBmcCert.bmc_x64_emit_eq

/-- Closed-module `.text` byte provenance for `BmcLinked.bmcCert.code` on SysV x86-64. -/
theorem bmc_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals BmcLinked.bmcCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc BmcLinked.bmcCert.code none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc BmcLinked.bmcCert.code baseAddr
      let exe := Kraken.Layout.apply layout BmcLinked.bmcCert.code
      (∃ hsmall : exe.sizeBefore BmcLinked.bmcCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host BmcLinked.bmcCert.code layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        BmcLinked.bmcCert.code layout blob :=
  AigerBmcCert.bmc_x64_obj_sound globals lm h hno baseAddr

/-- Arbitrary-host `Defined` + `FnSpec` for `"aig_bmc"` from `bmcCert`. -/
theorem bmc_x64_fnSpec [hh : _root_.Host] (k₀ : Nat)
    (hc : BmcLinked.bmcCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique) :
    x64Target.Defined hh "aig_bmc" ∧
      x64Target.FnSpec hh "aig_bmc" (aigBmcLinkedEnv "aig_bmc" [i64, i64, i64] [i64])
        (BmcLinked.bmcCert.bound "aig_bmc") 0 :=
  AigerBmcCert.bmc_x64_fnSpec k₀ hc hu

/-- Arbitrary-host SysV x86-64 soundness (`20#64 ⇒ SafeUpTo`, `10#64 ⇒ BadReachableAt`, `0#64`
reject). -/
theorem bmc_x64_sound_of_host [hh : _root_.Host] (k₀ : Nat)
    (hc : BmcLinked.bmcCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (BmcLinked.bmcCert.bound "aig_bmc"))
          (BmcLinked.bmcCert.bound "aig_bmc") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = bmcAccept64 ∨ st.data.regs.get64 .rax = bmcSat64 ∨
          st.data.regs.get64 .rax = bmcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (BmcLinked.bmcCert.bound "aig_bmc"))
              (BmcLinked.bmcCert.bound "aig_bmc" + 8) ⋆ R) st.data.dmem) ∧
        (st.data.regs.get64 .rax = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧ g.SafeUpTo d.prop.toNat d.k.toNat) ∧
        (st.data.regs.get64 .rax = bmcSat64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "aig_bmc")) :=
  AigerBmcCert.bmc_x64_sound_of_host k₀ hc hu s ra descPtr hintsPtr hintsLen d aigBs hintsBs
    workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- Arbitrary-host SysV x86-64 `k`-induction base soundness (`20#64 ⇒ KIndBase`). -/
theorem bmc_x64_safe_kIndBase [hh : _root_.Host] (k₀ : Nat)
    (hc : BmcLinked.bmcCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (BmcLinked.bmcCert.bound "aig_bmc"))
          (BmcLinked.bmcCert.bound "aig_bmc") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            KIndBase (g.monitor d.prop.toNat) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
              (d.k.toNat + 1)))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "aig_bmc")) :=
  AigerBmcCert.bmc_x64_safe_kIndBase k₀ hc hu s ra descPtr hintsPtr hintsLen d aigBs hintsBs
    workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- Closed `x64Init` non-vacuity: 2-bit counter at `k = 2` returns `20#64` (`SafeUpTo 0 2`). -/
theorem bmc_x64_nv_safe_run :
    Eventually (x64Target.mach.step BmcLinked.bmcCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = bmcAccept64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧ bmcNvG.SafeUpTo 0 2)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (BmcLinked.bmcCert.bound "aig_bmc") bmcNvSafeCase.slabBytes
          (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr BmcLinked.bmcCert.host "aig_bmc")) :=
  AigerBmcCert.bmc_x64_nv_safe_run

/-- Closed `x64Init` non-vacuity: 2-bit counter at `k = 3` returns `10#64` (`BadReachableAt`).
-/
theorem bmc_x64_nv_cex_run :
    Eventually (x64Target.mach.step BmcLinked.bmcCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = bmcSat64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧ ∃ t ≤ 3, bmcNvG.BadReachableAt 0 t)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (BmcLinked.bmcCert.bound "aig_bmc") bmcNvCexCase.slabBytes
          (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr BmcLinked.bmcCert.host "aig_bmc")) :=
  AigerBmcCert.bmc_x64_nv_cex_run

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.X64.AigerBmc.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.AigerBmc.bmc_x64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.bmc_x64_bound_eq
/-- info: 'LeanQbe.Claims.X64.AigerBmc.bmc_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.bmc_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.AigerBmc.bmc_x64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.bmc_x64_obj_sound
/-- info: 'LeanQbe.Claims.X64.AigerBmc.bmc_x64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.bmc_x64_fnSpec
/-- info: 'LeanQbe.Claims.X64.AigerBmc.bmc_x64_sound_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.bmc_x64_sound_of_host
/-- info: 'LeanQbe.Claims.X64.AigerBmc.bmc_x64_safe_kIndBase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.bmc_x64_safe_kIndBase
/-- info: 'LeanQbe.Claims.X64.AigerBmc.bmc_x64_nv_safe_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.bmc_x64_nv_safe_run
/-- info: 'LeanQbe.Claims.X64.AigerBmc.bmc_x64_nv_cex_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerBmc.bmc_x64_nv_cex_run

end LeanQbe.Claims.X64.AigerBmc
