/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecFrontDoor19Cert

/-!
# Certified AAPCS64 Arm64 AIGER 1.9 Front-Door CEC Claims (`Claims.Arm64.CecFrontDoor19`)

Audit entrypoint for LeanQBE's closed `584`-fn AAPCS64 Arm64 AIGER 1.9 front-door equivalence
checker (`CecFrontDoor19`, `2016` B entry stack `≤ 2048` B / `≤ 4096` B across all `584` fns).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.CecFrontDoor19

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open Kraken.AArch64
open LeanQbe.T.Arm64.CecFrontDoor19Cert
open LeanQbe.T.Examples.Cec LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.KissatLink (cecPlanLinkedMod)
open LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv
open LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge LeanQbe.T.Examples.Cec.Build.Arm64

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

/-- Latch reset compatibility checked by `fd19_check_resets` (`0/1` exact, free match). -/
theorem ResetCompat_def (g0 g1 : AigerSeq) (rm : RMap) :
    ResetCompat g0 g1 rm = ∀ j : Nat, j < g1.L → match rm.entries.getD j .free with
      | .goldBit idx inv => ∃ b : Bool, g1.latchReset.getD j .undef = LatchReset.ofBool b ∧
        g0.latchReset.getD idx .undef = LatchReset.ofBool (b ^^ inv)
      | .constVal v => g1.latchReset.getD j .undef = LatchReset.ofBool v
      | .free => True := rfl

/-- Unlinked `28`-fn AIGER 1.9 front-door module (sole extern `cec_check_bytes`). -/
theorem cecFd19PairModule_def :
    cecFd19PairModule = { fns := cecFd19PairFns, externs := cecFd19PairExterns, exits := [] } :=
  rfl

/-- Closed `584`-fn linked AIGER 1.9 front-door + CEC + Bitblast + Kissat module (`0` externs).
-/
theorem cecFd19LinkedMod_def :
    cecFd19LinkedMod = cecPlanLinkedMod.link cecFd19PairModule := rfl

end KeyDefinitions

/-- All `584` function signatures in `FrontDoor19Linked.cecFd19Mod` satisfy `armLegalTarget`. -/
theorem cecFd19_arm64_legalSigAll :
    LegalSigAll armLegalTarget FrontDoor19Linked.cecFd19Mod.fns :=
  CecFrontDoor19Cert.cecFd19_arm64_legalSigAll
/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_aiger19_pair"` in `cecFd19Cert`. -/
theorem cecFd19_arm64_bound_le :
    FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair" ≤ 4096 :=
  CecFrontDoor19Cert.cecFd19_arm64_bound_le
/-- Tight stack bound guarantee (`≤ 2048` B) for `"cec_check_aiger19_pair"` in `cecFd19Cert`. -/
theorem cecFd19_arm64_bound_le_2048 :
    FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair" ≤ 2048 :=
  CecFrontDoor19Cert.cecFd19_arm64_bound_le_2048
/-- Exact stack bound (`2016` B) for `"cec_check_aiger19_pair"` in `cecFd19Cert`. -/
theorem cecFd19_arm64_bound_eq :
    FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair" = 2016 :=
  CecFrontDoor19Cert.cecFd19_arm64_bound_eq
/-- Whole-module stack bound check (`≤ 4096` B across all `584` functions). -/
theorem cecFd19_arm64_bounds_le :
    FrontDoor19Linked.cecFd19Cert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  CecFrontDoor19Cert.cecFd19_arm64_bounds_le

/-- Kernel emission equality tying `FrontDoor19EmitData.{fns, hints}` to `cecFd19Cert`. -/
theorem cecFd19_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        FrontDoor19EmitData.fns FrontDoor19EmitData.hints =
      Except.ok (FrontDoor19Linked.cecFd19Cert.code, FrontDoor19Linked.cecFd19Cert.bounds) :=
  CecFrontDoor19Cert.cecFd19_arm64_emit_eq

/-- Closed-module `.text` byte provenance for `FrontDoor19Linked.cecFd19Cert.code` on Arm64. -/
theorem cecFd19_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals FrontDoor19Linked.cecFd19Cert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 FrontDoor19Linked.cecFd19Cert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧ (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (AsmV2.lookupLabel lm.blob.labels) (AsmV2.lookupPoolAddr lm.blob)
        FrontDoor19Linked.cecFd19Cert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  CecFrontDoor19Cert.cecFd19_arm64_obj_sound globals lm h hno

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_aiger19_pair"` from `cecFd19Cert`. -/
theorem cecFd19_arm64_fnSpec [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_aiger19_pair" ∧
      armTarget.FnSpec hh "cec_check_aiger19_pair"
        (cecFd19LinkedEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64])
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") 0 :=
  CecFrontDoor19Cert.cecFd19_arm64_fnSpec k₀ hc hu

/-- Arbitrary-host AAPCS64 Arm64 machine soundness (`20#64 → TraceEquiv`, `10#64 → MiterNonEquiv`,
`0#64` reject). -/
theorem cecFd19_arm64_sound_of_host [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st => armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∨
          (st.data.regs.getXReg .X0).toBitVec = fdSat64 ∨
          (st.data.regs.getXReg .X0).toBitVec = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64
              (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
              (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R)
            st.data.dmem) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_arm64_sound_of_host k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem

/-- AAPCS64 Arm64 accept soundness (`X0 = 20#64 → TraceEquiv + ResetCompat`). -/
theorem cecFd19_arm64_accept_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st => armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_arm64_accept_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem

/-- Combinational (`L = 0`) AAPCS64 Arm64 accept soundness (`evalComb`). -/
theorem cecFd19_arm64_comb_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st => armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ h0 h1, parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧ h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            (h0.base.L = 0 ∧ h1.base.L = 0 → ∀ iv, h0.base.evalComb iv = h1.base.evalComb iv)))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_arm64_comb_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs hintsBs workBs R hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmZero hHintsLen hWCapLen
    hmem

/-- AAPCS64 Arm64 counterexample soundness (`X0 = 10#64 → MiterNonEquiv`). -/
theorem cecFd19_arm64_cex_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st => armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_arm64_cex_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem

/-- Closed `armInit` non-vacuity witness: `9`-field `0 0 0 0` accept (`20#64`). -/
theorem cecFd19_arm64_nv_hdr9_run :
    Eventually (armTarget.mach.step FrontDoor19Linked.cecFd19Cert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ h0 h1 rm p,
          parseAiger19 hdr9GoldBs = some h0 ∧ parseAiger19 hdr9ImplBs = some h1 ∧
          h0.nFields = 9 ∧ h1.nFields = 9 ∧ h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") hdr9NvCase.slabBytes
          (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoor19Linked.cecFd19Cert.host
          "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_arm64_nv_hdr9_run
/-- Closed `armInit` non-vacuity witness: `B/J/F ≠ 0` seq accept (`20#64` + `TraceEquiv`). -/
theorem cecFd19_arm64_nv_bjf_run :
    Eventually (armTarget.mach.step FrontDoor19Linked.cecFd19Cert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
          parseAiger19 bjfGoldBs = some h0 ∧ parseAiger19 bjfImplBs = some h1 ∧
          h0.bad.size = 1 ∧ h0.justice.size = 1 ∧ h0.fair.size = 1 ∧
          h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
          ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
            (h1.base.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") bjfNvCase.slabBytes
          (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoor19Linked.cecFd19Cert.host
          "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_arm64_nv_bjf_run
/-- Closed `armInit` non-vacuity witness: latch reset mismatch rejects (`0#64`). -/
theorem cecFd19_arm64_nv_rst_run :
    Eventually (armTarget.mach.step FrontDoor19Linked.cecFd19Cert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdReject64 ∧
        ∃ h0 h1 rm,
          parseAiger19 rstGoldBs = some h0 ∧ parseAiger19 rstImplBs = some h1 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ¬ ResetCompat h0.base h1.base rm)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") rstNvCase.slabBytes
          (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoor19Linked.cecFd19Cert.host
          "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_arm64_nv_rst_run
end

/-! ## Axiom Checks (`<= std3`) -/
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.armTarget_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_bound_eq
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_obj_sound
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_accept_sound
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_comb_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_comb_sound
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_cex_sound
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_nv_hdr9_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_nv_hdr9_run
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_nv_bjf_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_nv_bjf_run
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor19.cecFd19_arm64_nv_rst_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_arm64_nv_rst_run
end LeanQbe.Claims.Arm64.CecFrontDoor19
