module

public import LeanQbe.T.Amd64.BitblastPlanFidelity
public import LeanQbe.T.Amd64.BitblastAriscaCert

/-!
# Bitblast + Kissat & Bitblast + ARiSCA Certificates on x86-64 (`LeanQbe/Claims/X64/Bitblast.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`kbCert` and `baCert` (`baCert` is guest-parametric over any validated `.wasm` `LinkedCertScc`
with stack `≤ 30720 B`; `0` `ModuleOk` hypotheses).

## Plain-English Claim
1. **`kbCert` (Full `Kissat + Bitblast`, `518` fns = `454` Kissat + `64` Bitblast — PROVED):**
   * `kb_x64_legalSigAll`, `kb_x64_bound_le` (`≤ 2048 B`), & `kb_x64_emit_eq`: Kernel legality,
     stack bound, and `compileModule` directive emission equality for `KEmitData.{fns, hints}`.
   * `kb_x64_fnSpec` & `kb_x64_unsat_of_host`: For any `[hh : Host]` embedding `kbCert.code` with
     `LabelsUnique`, `"bv_solve_bytes"` satisfies `bvSolveBytesSpec`, frames callee-saved regs /
     heap, and proves `prog.Unsat` whenever `%rax = 20#64`.
   * `kb_x64_nv_unsat_run`: Unconditional run on `kbCert.host` returning `%rax = 20#64` on
     `BCONST false` (`fuel = 1`).
2. **`baCert` (`Bitblast + ARiSCA + WasmFull`, `114` fns — PROVED HOST + PARAMETRIC GUEST):**
   * `ba_x64_legalSigAll`, `ba_x64_bound_le` (`≤ 32768 B`), `ba_x64_bounds_le`, & `ba_x64_emit_eq`:
     Kernel legality, stack bounds across `ariscaX64WasmFullCert ++ coreLC ++ artLC`, and
     `compileModule` emission equality for `AEmitData.{fns, hints}`.
   * `ba_x64_linked_certScc_fnSpec` & `ba_x64_unsat_eventually`: Closed end-to-end guest-linked
     soundness (`0` `ModuleOk` hypotheses) for any validated `.wasm` guest `LinkedCertScc`
     (`≤ 30720 B`), proving `prog.Unsat` whenever `%rax = 20#64` + `WasmMemInv` preservation.
   * `ba_x64_unsat_nv` (`ba_x64_terminates_nv`): Parametric termination + frame + static
     `nvMiterProgBytes` UNSAT witness (does NOT assert `%rax = 20#64` over an abstract guest).

## Trusted Definitions (TCB)
* `BVLogicalExpr`, `BVProg.parse`, `BVLogicalExpr.Unsat`, `bvSolveBytesSpec`,
  `bvSolveBytesAriscaSpec`, `WasmMemInv`, `decodeNormalizeAndLowerWasm`, `KLinked.{kbMod, kbCert}`,
  `ALinked.{baMod, baCert}`, `x64Target`, `Host`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps
* **`baCert` & `kbCert` are UNSAT-only (`step1`)**: Prove `%rax = 20#64 → prog.Unsat` on directives
  (not SAT/not `stepB`); `baCert` assumes `10` guest hyps (`≤ 30720 B`) and `ba_x64_unsat_nv` proves
  termination/framing only (no `%rax = 20#64`); `kb` runs `BCONST false`; `bv_decide_qbe` mints
  `_leanqbe.bv_solve.ax`; `.aot` omits digest check; `emit_obj_x64.lean` uses `loopAlign = true`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Bitblast

open Std.Sat Std.Tactic.BVDecide Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Amd64.BitblastPlanFidelity LeanQbe.T.Amd64.BitblastAriscaCert
open LeanQbe.T.Examples.Bitblast LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Full LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas LeanQbe.T.Examples.Bitblast.Build.Amd64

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
      ⟨s, Labels.label "bv_solve_bytes"⟩ :=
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

/-- Signature legality for `114`-fn `ALinked.baMod` under `x64LegalTarget`. -/
theorem ba_x64_legalSigAll : LegalSigAll x64LegalTarget ALinked.baMod.fns :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_legalSigAll
/-- Stack bound (`≤ 32768` B) for `"bv_solve_bytes_arisca"` in `ALinked.baCert`. -/
theorem ba_x64_bound_le : ALinked.baCert.bound "bv_solve_bytes_arisca" ≤ 32768 :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_bound_le
/-- Whole-module stack bound check (`≤ 32768` B across all `114` host functions). -/
theorem ba_x64_bounds_le : ALinked.baCert.bounds.all (fun p => Nat.ble p.2 32768) = true :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_bounds_le
/-- Kernel `compileModule` equality for `AEmitData.{fns, hints}` (`baCert`). -/
theorem ba_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes ALinked.baExt [] 0
        AEmitData.fns AEmitData.hints = Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_emit_eq

/-- Closed `Defined` + `FnSpec` for `"bv_solve_bytes_arisca"` linking any validated `.wasm` guest
`LinkedCertScc` (`≤ 30720` B) onto `[hh : Host]`. -/
theorem ba_x64_linked_certScc_fnSpec [hh : Host] {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : Wasm.WFunc}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true) (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] }) (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    x64Target.Defined hh "bv_solve_bytes_arisca" ∧
      x64Target.FnSpec hh "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
        (ALinked.baCert.bound "bv_solve_bytes_arisca") 0 :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem
    hft hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Closed SysV x64 Kraken `Eventually` UNSAT soundness (`%rax = 20#64 → prog.Unsat`)
linking any validated `.wasm` guest `LinkedCertScc` onto `[hh : Host]`. -/
theorem ba_x64_unsat_eventually [hh : Host] {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : Wasm.WFunc}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true) (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] }) (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (progPtr progLen vmCtx fuel workPtr workCap : BitVec 64) (progBytes : List UInt8)
    (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (hplen : progLen.toNat = progBytes.length)
    (hwmem : Wasm.WasmMemInv true vmCtx memBase memLen memCap
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = progPtr) (hrsi : s.regs.get64 .rsi = progLen)
    (hrdx : s.regs.get64 .rdx = vmCtx) (hrcx : s.regs.get64 .rcx = fuel)
    (hr8 : s.regs.get64 .r8 = workPtr) (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : (Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
        (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∀ prog : BVLogicalExpr, Ref.BVProg.parse progBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true vmCtx memBase memLen' memCap
              (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') ∧
          (Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca" + 8) ⋆ Rext) st.data.dmem)
      ⟨s, Labels.label "bv_solve_bytes_arisca"⟩ :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_unsat_eventually hdec haux hsub hwf hname hmem
    hft hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu progPtr progLen vmCtx fuel workPtr
    workCap progBytes memBase memLen memCap R hplen hwmem s ra Rext hrdi hrsi hrdx hrcx hr8
    hsp hmemS

/-- Parametric SysV x64 termination + frame + static `nvMiterProgBytes` UNSAT witness (does NOT
assert `%rax = 20#64`; `bvSolveBytesAriscaSpec` is soundness-only over an abstract guest). -/
theorem ba_x64_unsat_nv [hh : Host] {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : Wasm.WFunc}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true) (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] }) (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    let gap := List.replicate
      (nvVmCtx.toNat - ((0x20008#64 : BitVec 64).toNat +
        (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length)) 0
    let Rext := Eq (gap.At ((0x20008#64 : BitVec 64) +
      BitVec.ofNat 64 (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length))
    Eventually (step1 Host.exe)
      (fun st => st.pc = (0x1234 : Int64) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = ba_x64_nv_state.regs.get64 r) ∧
        st.data.regs.get64 .rsp = 0x20008#64 + 8#64 ∧
        (∀ prog : BVLogicalExpr, Ref.BVProg.parse nvMiterProgBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen', nvMemLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true nvVmCtx nvMemBase memLen' nvMemCap
              (bytes Proofs.AriscaFull.nvProgPtr nvMiterProgBytes ⋆
                region Proofs.AriscaFull.nvWorkPtr Proofs.AriscaFull.nvWorkCap.toNat ⋆ emp) m') ∧
          (Eq m' ⋆
            region (0x20008#64 -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca" + 8) ⋆ Rext) st.data.dmem)
      ⟨ba_x64_nv_state, Labels.label "bv_solve_bytes_arisca"⟩ :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_unsat_nv hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu
/-- Honest-name alias for `ba_x64_unsat_nv` (termination + frame; no `%rax = 20#64` verdict). -/
abbrev ba_x64_terminates_nv := @LeanQbe.Claims.X64.Bitblast.ba_x64_unsat_nv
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
/-- info: 'LeanQbe.Claims.X64.Bitblast.bvSolveBytesAriscaSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.bvSolveBytesAriscaSpec_def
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
/-- info: 'LeanQbe.Claims.X64.Bitblast.ba_x64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.ba_x64_legalSigAll
/-- info: 'LeanQbe.Claims.X64.Bitblast.ba_x64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.ba_x64_bound_le
/-- info: 'LeanQbe.Claims.X64.Bitblast.ba_x64_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.ba_x64_bounds_le
/-- info: 'LeanQbe.Claims.X64.Bitblast.ba_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.ba_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.Bitblast.ba_x64_linked_certScc_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.ba_x64_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.X64.Bitblast.ba_x64_unsat_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.ba_x64_unsat_eventually
/-- info: 'LeanQbe.Claims.X64.Bitblast.ba_x64_unsat_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bitblast.ba_x64_unsat_nv
end LeanQbe.Claims.X64.Bitblast
