/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AigerBmcCert

/-!
# Certified AAPCS64 Arm64 AIGER 1.9 `k`-Step BMC Claims (`Claims.Arm64.AigerBmc`)

Self-contained audit entrypoint for LeanQBE's closed `580`-fn AAPCS64 Arm64 AIGER 1.9 bounded
model checker (`AigerBmc`, `2000` B entry stack `≤ 2048` B / `≤ 4096` B across all `580` fns).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.AigerBmc

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open Kraken.AArch64
open LeanQbe.T.Arm64.AigerBmcCert
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.KissatLink (cecPlanLinkedMod)
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Link
open LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv
open LeanQbe.T.Examples.Cec.BmcLinkedBridge
open LeanQbe.T.Examples.Cec.Build.Arm64

public section

section KeyDefinitions

/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
theorem armTarget_Defined_def (h : _root_.Host) (l : Sym) :
    armTarget.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (armTarget.frame.label l) := Iff.rfl

/-- `armTarget.FnSpec h sym spec n nX`: AAPCS64 execution satisfies `spec` on `n`-byte frame. -/
theorem armTarget_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧
              n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl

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

/-- All `580` signatures in `BmcLinked.bmcMod` satisfy `armLegalTarget`. -/
theorem bmc_arm64_legalSigAll : LegalSigAll armLegalTarget BmcLinked.bmcMod.fns :=
  AigerBmcCert.bmc_arm64_legalSigAll

/-- Stack bound (`≤ 4096` B) for `"aig_bmc"` in `bmcCert`. -/
theorem bmc_arm64_bound_le : BmcLinked.bmcCert.bound "aig_bmc" ≤ 4096 :=
  AigerBmcCert.bmc_arm64_bound_le

/-- Tight stack bound (`≤ 2048` B) for `"aig_bmc"` in `bmcCert`. -/
theorem bmc_arm64_bound_le_2048 : BmcLinked.bmcCert.bound "aig_bmc" ≤ 2048 :=
  AigerBmcCert.bmc_arm64_bound_le_2048

/-- Exact stack bound (`2000` B) for `"aig_bmc"` in `bmcCert`. -/
theorem bmc_arm64_bound_eq : BmcLinked.bmcCert.bound "aig_bmc" = 2000 :=
  AigerBmcCert.bmc_arm64_bound_eq

/-- Whole-module stack bound check (`≤ 4096` B across all `580` functions). -/
theorem bmc_arm64_bounds_le :
    (BmcLinked.bmcCert.bounds.all fun p => Nat.ble p.2 4096) = true :=
  AigerBmcCert.bmc_arm64_bounds_le

/-- Kernel `compileModule` emission identity reproducing `BmcLinked.bmcCert.code`. -/
theorem bmc_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        BmcEmitData.fns BmcEmitData.hints =
      Except.ok (BmcLinked.bmcCert.code, BmcLinked.bmcCert.bounds) :=
  AigerBmcCert.bmc_arm64_emit_eq

/-- Closed-module `.text` byte provenance for `BmcLinked.bmcCert.code` on AAPCS64 Arm64. -/
theorem bmc_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals BmcLinked.bmcCert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 BmcLinked.bmcCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧ (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (AsmV2.lookupLabel lm.blob.labels) (AsmV2.lookupPoolAddr lm.blob)
        BmcLinked.bmcCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  AigerBmcCert.bmc_arm64_obj_sound globals lm h hno

/-- Arbitrary-host `Defined` + `FnSpec` for `"aig_bmc"` from `bmcCert`. -/
theorem bmc_arm64_fnSpec [hh : _root_.Host] (k₀ : Nat)
    (hc : BmcLinked.bmcCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique) :
    armTarget.Defined hh "aig_bmc" ∧
      armTarget.FnSpec hh "aig_bmc" (aigBmcLinkedEnv "aig_bmc" [i64, i64, i64] [i64])
        (BmcLinked.bmcCert.bound "aig_bmc") 0 :=
  AigerBmcCert.bmc_arm64_fnSpec k₀ hc hu

/-- Arbitrary-host AAPCS64 Arm64 soundness (`20#64 ⇒ SafeUpTo`, `10#64 ⇒ BadReachableAt`,
`0#64` reject). -/
theorem bmc_arm64_sound_of_host [hh : _root_.Host] (k₀ : Nat)
    (hc : BmcLinked.bmcCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (BmcLinked.bmcCert.bound "aig_bmc"))
        (BmcLinked.bmcCert.bound "aig_bmc") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = bmcAccept64 ∨
          (st.data.regs.getXReg .X0).toBitVec = bmcSat64 ∨
          (st.data.regs.getXReg .X0).toBitVec = bmcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (BmcLinked.bmcCert.bound "aig_bmc"))
              (BmcLinked.bmcCert.bound "aig_bmc") ⋆ R) st.data.dmem) ∧
        ((st.data.regs.getXReg .X0).toBitVec = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧ g.SafeUpTo d.prop.toNat d.k.toNat) ∧
        ((st.data.regs.getXReg .X0).toBitVec = bmcSat64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "aig_bmc")) :=
  AigerBmcCert.bmc_arm64_sound_of_host k₀ hc hu s ra descPtr hintsPtr hintsLen d aigBs hintsBs
    workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- Arbitrary-host AAPCS64 Arm64 `k`-induction base soundness (`20#64 ⇒ KIndBase`). -/
theorem bmc_arm64_safe_kIndBase [hh : _root_.Host] (k₀ : Nat)
    (hc : BmcLinked.bmcCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (BmcLinked.bmcCert.bound "aig_bmc"))
        (BmcLinked.bmcCert.bound "aig_bmc") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            KIndBase (g.monitor d.prop.toNat) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
              (d.k.toNat + 1)))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "aig_bmc")) :=
  AigerBmcCert.bmc_arm64_safe_kIndBase k₀ hc hu s ra descPtr hintsPtr hintsLen d aigBs hintsBs
    workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- Closed `armInit` non-vacuity: 2-bit counter at `k = 2` returns `20#64` (`SafeUpTo 0 2`). -/
theorem bmc_arm64_nv_safe_run :
    Eventually (armTarget.mach.step BmcLinked.bmcCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = bmcAccept64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧ bmcNvG.SafeUpTo 0 2)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (BmcLinked.bmcCert.bound "aig_bmc") bmcNvSafeCase.slabBytes
          (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr BmcLinked.bmcCert.host "aig_bmc")) :=
  AigerBmcCert.bmc_arm64_nv_safe_run

/-- Closed `armInit` non-vacuity: 2-bit counter at `k = 3` returns `10#64` (`BadReachableAt`).
-/
theorem bmc_arm64_nv_cex_run :
    Eventually (armTarget.mach.step BmcLinked.bmcCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = bmcSat64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧ ∃ t ≤ 3, bmcNvG.BadReachableAt 0 t)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (BmcLinked.bmcCert.bound "aig_bmc") bmcNvCexCase.slabBytes
          (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr BmcLinked.bmcCert.host "aig_bmc")) :=
  AigerBmcCert.bmc_arm64_nv_cex_run

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.armTarget_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_bound_eq
/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_obj_sound
/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_sound_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_sound_of_host
/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_safe_kIndBase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_safe_kIndBase
/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_nv_safe_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_nv_safe_run
/-- info: 'LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_nv_cex_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerBmc.bmc_arm64_nv_cex_run

end LeanQbe.Claims.Arm64.AigerBmc
