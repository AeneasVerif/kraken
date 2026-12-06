module

public import LeanQbe.T.Arm64.BitblastPlanFidelity
public import LeanQbe.T.Arm64.BitblastAriscaCert

/-!
# Bitvector Bitblasting (`kbCert` & `baCert` on AAPCS64 Arm64) (`Bitblast.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`kbCert` and `baCert` (`baCert` is guest-parametric over any validated `.wasm` `LinkedCertScc`
with stack `≤ 30720 B`; `0` `ModuleOk` hypotheses).

## Plain-English Claim
1. **Kissat + Bitblast (`kbCert`, landed)**: Composes Kissat with the `64`-fn bitblaster
   (`kb_arm64_bound_le`, `kb_arm64_emit_eq`, `kb_arm64_fnSpec`, `kb_arm64_unsat_of_host`,
   `kb_arm64_nv_unsat_run`): `X0 = 20#64 → ∀ prog, BVProg.parse progBytes = some prog → prog.Unsat`.
2. **Bitblast + ARiSCA + WasmFull (`baCert`, `114` fns, proved host + parametric guest)**: Links
   `ariscaArm64WasmFullCert` with `Core` and `ArtSolver` (`≤ 32768 B`, `ba_arm64_legalSigAll`,
   `ba_arm64_bound_le`, `ba_arm64_bounds_le`, `ba_arm64_emit_eq`), discharging `ModuleOk` via
   `Proofs.AriscaFull` (`ba_arm64_linked_certScc_fnSpec`, `ba_arm64_unsat_eventually`, plus
   parametric termination + frame + static `nvMiterProgBytes` UNSAT witness `ba_arm64_unsat_nv` /
   `ba_arm64_terminates_nv`, without asserting `X0 = 20#64`).

## Trusted Definitions (TCB)
* `BVProg.parse`, `BVLogicalExpr.Unsat`, `bvSolveBytesSpec`, `bvSolveBytesAriscaSpec`,
  `WasmMemInv`, `decodeNormalizeAndLowerWasm`, Kraken `Host`, `step1`, `Host.exe`, `MachineData`,
  `Mem 64`.

## Explicit Non-Claims / Known Gaps
* **`kbCert` & `baCert` are UNSAT-only (`step1` directives)**: Both prove `X0 = 20#64 → prog.Unsat`
  at Kraken assembly level (not SAT models, not `stepB`); `baCert` quantifies over `10` guest
  hypotheses (`hdec..hbound ≤ 30720 B`) and `ba_arm64_unsat_nv` witnesses termination + framing
  only (does NOT assert `X0 = 20#64`); `kb_arm64_nv_unsat_run` runs `BCONST false`.
* **`bv_decide_qbe` gaps**: Mints `_leanqbe.bv_solve.ax` outside `kbCert`'s cone; `.aot` omits
  digest checks; `emit_obj_arm64.lean` passes `bindDefinedGlobalsLocally = true`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Bitblast

open Std.Tactic.BVDecide Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AriscaCertWasmFull LeanQbe.T.Arm64.BitblastAriscaCert
open LeanQbe.T.Examples.Bitblast LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Full LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.Build.Arm64 LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
open LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
open LeanQbe.T.Examples.Bitblast.Spec
  (ValidBVP1 bvInitFitsCond u32At nodesOff bvSolveTrivialUnsatCond)

public section

section KeyDefinitions
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : _root_.Host) (l : Sym) :
    armTarget.Defined h l ↔
      ∃ k : Nat, (armTarget.mach.prog h)[k]? = some (armTarget.frame.label l) := Iff.rfl

/-- `armTarget.FnSpec h sym spec n nX`: machine execution satisfies `spec` on valid AAPCS64
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem armTarget_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ rets m', Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ sym' cs xs m', X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl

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

/-- `bvSolveBytesAriscaSpec`: Wasm-sandboxed bitblaster+ARiSCA UNSAT contract preserving
`WasmMemInv` and guaranteeing `20#64 → ∀ prog, BVProg.parse progBytes = some prog → prog.Unsat`. -/
public theorem bvSolveBytesAriscaSpec_def :
    bvSolveBytesAriscaSpec = fun ⟨progPtr, progLen, vmCtx, _fuel, workPtr, workCap, ⟨⟩⟩ m Q _ =>
      ∃ progBytes memBase memLen memCap R, progLen.toNat = progBytes.length ∧
        let Rhost := bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R
        Wasm.WasmMemInv true vmCtx memBase memLen memCap Rhost m ∧
          ∀ (ret : BitVec 64) (m' : Mem 64),
            (ret = 20#64 →
              ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
            (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
              Wasm.WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
            Q (ret, ⟨⟩) m' := rfl
end KeyDefinitions

/-- Signature legality for all functions in `KLinked.kbMod` on `armLegalTarget`. -/
theorem kb_arm64_legalSigAll : LegalSigAll armLegalTarget KLinked.kbMod.fns :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_legalSigAll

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
      (nvSlabPtr, Proofs.Full.nvProgLen, nvSlabWorkPtr, Proofs.Full.nvWorkCap,
       Proofs.Full.nvFuel, ())
    Eventually (armTarget.mach.step KLinked.kbCert.host) (fun st => armTarget.mach.pc st =
      armInit.ra0 ∧ armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
      ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (armTarget.mach.mkState (armInit.initState (KLinked.kbCert.bound "bv_solve_bytes")
        nvSlabBytes args) (armTarget.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_nv_unsat_run

/-- Signature legality for `114`-fn `ALinked.baMod` under `armLegalTarget`. -/
theorem ba_arm64_legalSigAll : LegalSigAll armLegalTarget ALinked.baMod.fns :=
  T.Arm64.BitblastAriscaCert.ba_arm64_legalSigAll

/-- Entry stack bound guarantee (`≤ 32768`) for `"bv_solve_bytes_arisca"` in `ALinked.baCert`. -/
theorem ba_arm64_bound_le : ALinked.baCert.bound "bv_solve_bytes_arisca" ≤ 32768 :=
  T.Arm64.BitblastAriscaCert.ba_arm64_bound_le

/-- Whole-module stack bound check (`≤ 32768` B across all `114` host functions). -/
theorem ba_arm64_bounds_le : ALinked.baCert.bounds.all (fun p => Nat.ble p.2 32768) = true :=
  T.Arm64.BitblastAriscaCert.ba_arm64_bounds_le

/-- Kernel emission equality tying `AEmitData.{fns, hints}` to `ALinked.baCert`. -/
theorem ba_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes ALinked.baExt [] 0 AEmitData.fns
      AEmitData.hints = Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  T.Arm64.BitblastAriscaCert.ba_arm64_emit_eq

/-- Closed `Defined` + `FnSpec` for `"bv_solve_bytes_arisca"` linking any validated `.wasm` guest
`LinkedCertScc` (`≤ 30720` B) onto `[hh : Host]`. -/
theorem ba_arm64_linked_certScc_fnSpec [hh : Host] {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "bv_solve_bytes_arisca" ∧
      armTarget.FnSpec hh "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
        (ALinked.baCert.bound "bv_solve_bytes_arisca") 0 :=
  T.Arm64.BitblastAriscaCert.ba_arm64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft
    hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Closed AAPCS64 Arm64 Kraken `Eventually` UNSAT soundness (`X0 = 20#64 → prog.Unsat`)
linking any validated `.wasm` guest `LinkedCertScc` onto `[hh : Host]`. -/
theorem ba_arm64_unsat_eventually [hh : Host] {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (progPtr progLen vmCtx fuel workPtr workCap : BitVec 64) (progBytes : List UInt8)
    (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (hplen : progLen.toNat = progBytes.length)
    (hwmem : Wasm.WasmMemInv true vmCtx memBase memLen memCap
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = progPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = progLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = vmCtx)
    (hx3 : (s.regs.getXReg .X3).toBitVec = fuel)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : (Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
        (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ Rext) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∀ prog : BVLogicalExpr, Ref.BVProg.parse progBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true vmCtx memBase memLen' memCap
              (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') ∧
          (Eq m' ⋆
            region (s.regs.SP.toBitVec -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ Rext) st.data.dmem)
      ⟨s, Labels.label "bv_solve_bytes_arisca"⟩ :=
  T.Arm64.BitblastAriscaCert.ba_arm64_unsat_eventually hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu progPtr progLen vmCtx fuel workPtr workCap progBytes
    memBase memLen memCap R hplen hwmem s ra Rext hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmemS

/-- Parametric AAPCS64 Arm64 termination + frame + static `nvMiterProgBytes` UNSAT witness (does
NOT assert `X0 = 20#64`; `bvSolveBytesAriscaSpec` is soundness-only over an abstract guest). -/
theorem ba_arm64_unsat_nv [hh : Host] {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    let gap := List.replicate (nvVmCtx.toNat - (0x20000#64 : BitVec 64).toNat) 0
    let Rext := Eq (gap.At (0x20000#64 : BitVec 64))
    Eventually (step1 Host.exe)
      (fun st => st.pc = (0x1234 : Int64) ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = ba_arm64_nv_state.regs.getXReg r) ∧
        st.data.regs.SP = (0x20000 : UInt64) ∧
        (∀ prog : BVLogicalExpr, Ref.BVProg.parse nvMiterProgBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen', nvMemLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true nvVmCtx nvMemBase memLen' nvMemCap
              (bytes Proofs.AriscaFull.nvProgPtr nvMiterProgBytes ⋆
                region Proofs.AriscaFull.nvWorkPtr Proofs.AriscaFull.nvWorkCap.toNat ⋆ emp) m') ∧
          (Eq m' ⋆
            region (0x20000#64 -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ Rext) st.data.dmem)
      ⟨ba_arm64_nv_state, Labels.label "bv_solve_bytes_arisca"⟩ :=
  T.Arm64.BitblastAriscaCert.ba_arm64_unsat_nv hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu
/-- Honest-name alias for `ba_arm64_unsat_nv` (termination + frame; no `X0 = 20#64` verdict). -/
abbrev ba_arm64_terminates_nv := @LeanQbe.Claims.Arm64.Bitblast.ba_arm64_unsat_nv
end

example : ALinked.baMod.fns.length = 114 := rfl

/-- info: 'LeanQbe.Claims.Arm64.Bitblast.bvSolveBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.bvSolveBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.bvSolveTrivialUnsatCond_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.bvSolveTrivialUnsatCond_def
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.bvSolveBytesAriscaSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.bvSolveBytesAriscaSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_bound_le
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_unsat_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_unsat_of_host
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_nv_unsat_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_nv_unsat_run
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_legalSigAll
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_bound_le
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_bounds_le
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_linked_certScc_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_unsat_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_unsat_eventually
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.ba_arm64_unsat_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.ba_arm64_unsat_nv
end LeanQbe.Claims.Arm64.Bitblast
