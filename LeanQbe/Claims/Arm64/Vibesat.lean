module

public import Kraken.Separation
public import LeanQbe.T.Examples.Vibesat.Link.Arm64

/-!
# Verified Wasm-Accelerated Vibesat UNSAT Solver on AAPCS64 (`LeanQbe/Claims/Arm64/Vibesat.lean`)

**Assurance Level:** **Assembly** (guest-parametric with 16 undischarged guest hypotheses for
arbitrary-`Host` theorems; fixed-layout `vibesatClosedHost` for closed/run theorems).

## Plain-English Claim
`vibesatHostInlMod` (`436` C0 functions = `413` frozen Kissat leaf functions, `18` `XorGaussWasm`
witness-verifier/commit functions, and `5` `Vibesat.Src.Search` functions, calling `1` external
Wasm function `vibesat_wasm_xorgauss`) compiles into AAPCS64 Arm64 host certificate
`vibesatArm64HostCert` (entry `vibesat_solve_bytes`, stack `1568 B ≤ 2048 B`, guest bound `864 B`):
1. `vibesat_arm64_entry_bound` & `vibesat_arm64_linked{_certScc,}_fnSpec`: Linking
   `vibesatArm64HostCert` with ANY validated acyclic freestanding Wasm guest
   (`vibesat_wasm_xorgauss` stack `≤ 864 B`) satisfies `armTarget.Defined` and `armTarget.FnSpec`
   for `vibesatHostEnv` on ANY `[h : armTarget.mach.Host]` embedding both code blobs (`nX = 0`).
2. `vibesat_arm64_closed_linked_fnSpec`, `vibesat_arm64_solve_bytes_unsat`, &
   `vibesat_arm64_unsat_correct`: On `vibesatClosedHost`, AAPCS64 execution of `vibesat_solve_bytes`
   preserves `(bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R)` and `X19..X29`/`SP`, returns
   `X0 ∈ {0#64, 10#64, 20#64}`, and `X0 = 20#64` implies `cnf.Unsat`.
3. `vibesat_arm64_run_unsat`: Concrete accepting UNSAT AArch64 Kraken witness on
   `vibesatClosedHost` for `nvM6UnsatBytes`, returning `x0 = 20#64` with `nvM6UnsatCnf.Unsat`.

## Trusted Definitions (TCB)
* DIMACS parser & CNF semantics (`parseDimacs`, `CNF.Unsat`) (`Kissat.Ref`, `Std.Sat`).
* Wasm SFI normalization & memory invariant (`decodeNormalizeAndLowerWasm`, `WasmVmFrame`).
* Kraken AArch64 operational semantics (`armTarget`, `armInit`, `Host`, `step1`, `Eventually`).

## Explicit Non-Claims / Known Gaps
* **Parametric with 16 undischarged guest hypotheses**: NO concrete `XorGauss` `LinkedCert` is
  instantiated in this repo; all 6 machine theorems carry undischarged guest hypotheses (`hdec`,
  `guestCert`, `hble ≤ 864 B`, etc.).
* **NV witness skips Wasm and GF(2)**: `vibesat_arm64_run_unsat` uses `(x1) ∧ (¬x1)`
  (`nvM6UnsatBytes`) with a `6144 B` workspace (`< 1 MiB` Wasm threshold), returning `20#64` from
  the DIMACS parser without invoking Wasm or GF(2) verification.
* **Fixed uniform layout & Kraken directives**: `vibesat_arm64_{closed_linked_fnSpec,
  solve_bytes_unsat,unsat_correct,run_unsat}` fix `vibesatClosedHost` (`armLayout`); all theorems
  govern Kraken directives (`step1`), not byte-fetching `stepB` or ELF bytes. SAT `10#64` is
  unproved. Standard Lean kernel axioms (`std3`) enforced via `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Vibesat

open Std.Sat Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.Solver
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.Full
open LeanQbe.T.Examples.Vibesat.Link LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.Link.Arm64

section KeyDefinitions

/-- Concrete AAPCS64 Arm64 stack-frame limit (`864` B) allocated to `vibesat_wasm_xorgauss`. -/
public theorem vibesatArm64GuestBound_def : vibesatArm64GuestBound = 864 := rfl

/-- Exact extern signature required of the lowered Wasm `XorGauss` entrypoint. -/
public theorem vibesatWasmExtSig_def :
    vibesatWasmExtSig = ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) :=
  rfl

/-- `vibesatClosedHost` produces a `LabelsUnique` host whenever guest names are `Nodup`,
`fnNameOk`, and disjoint from `vibesatHostInlMod`. -/
public theorem vibesatClosedHost_labelsUnique {maxBG : Nat} {topoMod : Module}
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : topoMod.fns.all (fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    armTarget.LabelsUnique (vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall) :=
  Common.vibesatClosedHost_labelsUnique armLayout armLabelClean guestCert vibesatArm64HostCert
    hsmall hndG hokG hdisj
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : Host) (l : Sym) :
    armTarget.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (armTarget.frame.label l) := Iff.rfl
/-- `armTarget.FnSpec h sym spec n nX`: AAPCS64 AArch64 execution satisfies `spec` on valid entry
states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem armTarget_FnSpec_def (h : Host) (sym : Sym) {as bs : List Ty} (spec : Spec as bs)
    (n nX : Nat) : armTarget.FnSpec h sym spec n nX ↔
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
/-- Wasm SFI extern contract (`vibesatWasmExternSpec`): separates `[memBase, memLen, memCap]` +
guest linear memory `region memBase memCap.toNat` from host `R`, bounds `remFuel ≤ fuel`,
monotonically preserves `memLen ≤ memLen' ≤ memCap`, and yields status `∈ {0, 1, 2}`. -/
public theorem vibesatWasmExternSpec_def (vmCtx fuel : BitVec 64)
    (vinOff outOff maxOut : BitVec 32) (m : Mem 64) (Q : Post [i32, i64, i32]) (X : XPost) :
    vibesatWasmExternSpec (vmCtx, fuel, vinOff, outOff, maxOut, ()) m Q X ↔
      ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
        memLen.toNat ≤ memCap.toNat ∧ (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) m ∧
        ∀ (ys : Tup Val [i32, i64, i32]) (m' : Mem 64),
          (ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) → ys.2.1.toNat ≤ fuel.toNat →
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ memLen'.toNat ≤ memCap.toNat ∧
            (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
              cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) m') → Q ys m' :=
  ⟨fun ⟨mb, ml, mc, R, ⟨hle, hm⟩, hq⟩ => ⟨mb, ml, mc, R, hle, hm, fun ys m' h0 h1 ⟨ml', a, b,
      hm'⟩ => hq ys m' ⟨h0, h1, ml', a, b, hm'⟩⟩, fun ⟨mb, ml, mc, R, hle, hm, hq⟩ => ⟨mb, ml, mc,
    R, ⟨hle, hm⟩, fun ys m' ⟨h0, h1, ml', a, b, hm'⟩ => hq ys m' h0 h1 ⟨ml', a, b, hm'⟩⟩⟩
/-- AAPCS64 Arm64 ABI parameter and frame predicates (`arm64KissatAbi`). -/
public theorem arm64KissatAbi_def (s s' : MachineData) (a0 a1 a2 a3 a4 : BitVec 64)
    (ra : Int64) (b : Nat) :
    (arm64KissatAbi.args5Ok s a0 a1 a2 a3 a4 ↔
      (s.regs.getXReg .X0).toBitVec = a0 ∧ (s.regs.getXReg .X1).toBitVec = a1 ∧
      (s.regs.getXReg .X2).toBitVec = a2 ∧ (s.regs.getXReg .X3).toBitVec = a3 ∧
      (s.regs.getXReg .X4).toBitVec = a4) ∧
    (arm64KissatAbi.stackPre s ra ↔ s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) ∧
    (arm64KissatAbi.entryFrame s ra b = region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b) ∧
    (arm64KissatAbi.exitFrame s b = region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b) ∧
    (arm64KissatAbi.calleeSpOk s s' ↔
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        s'.regs.getXReg r = s.regs.getXReg r) ∧ s'.regs.SP = s.regs.SP) ∧
    (arm64KissatAbi.retGpr s = (s.regs.getXReg .X0).toBitVec) :=
  ⟨Iff.rfl, Iff.rfl, rfl, rfl, Iff.rfl, rfl⟩
/-- Concrete AArch64 initialization constants (`ra0 = 0x1234`, `sp0 = 0x1000#64`,
`ret0 = .reg .X0`). -/
public theorem armInit_consts_def :
    armInit.ra0 = 0x1234 ∧ armInit.sp0 = 0x1000#64 ∧ armInit.ret0 = .reg .X0 := ⟨rfl, rfl, rfl⟩
/-- Entry solver contract (`SolveBytesPost`, `solveBytesSpec`, `vibesatHostEnv`). -/
public theorem solveBytesSpec_def (cnf_ptr cnf_len work_ptr work_len fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    solveBytesSpec (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q X ↔
      ∃ (cnfBytes : List UInt8) (wlen : Nat) (R : Mem 64 → Prop),
        SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen ∧
        (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) m ∧
        ∀ r m', SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r →
          (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) m' → Q (r, ()) m' := by
  simp only [solveBytesSpec, FnContract.toSpec]
  exact ⟨fun ⟨⟨cb, wl⟩, R, hp, hm, hq⟩ => ⟨cb, wl, R, hp, hm, fun r m' hpost hm' =>
      hq (r, ()) () m' hpost hm'⟩, fun ⟨cb, wl, R, hp, hm, hq⟩ => ⟨(cb, wl), R, hp, hm,
    fun ⟨r, ()⟩ () m' hpost hm' => hq r m' hpost hm'⟩⟩
/-- `vibesatHostEnv` at `"vibesat_solve_bytes"` accepts `solveBytesSpec`. -/
public theorem vibesatHostEnv_entry_of_solveBytesSpec {a : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : solveBytesSpec a m Q X) :
    vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  vibesat_solve_bytes_env_sat a m Q X h

end KeyDefinitions

/-- Exact compiled AAPCS64 Arm64 stack bound (`1568` B) for `"vibesat_solve_bytes"`. -/
public theorem vibesat_arm64_entry_bound :
    vibesatArm64HostCert.bound "vibesat_solve_bytes" = 1568 := vibesat_arm64_solve_bytes_bound
/-- `"vibesat_solve_bytes"` fits inside `arm64KissatAbi.maxStack` (`1568 ≤ 2048` B). -/
public theorem vibesat_arm64_entry_bound_le :
    vibesatArm64HostCert.bound "vibesat_solve_bytes" ≤ arm64KissatAbi.maxStack :=
  vibesat_arm64_solve_bytes_bound_le
/-- Arbitrary-`Host` Arm64 `FnSpec` linking `vibesatArm64HostCert` with any acyclic Wasm guest
`LinkedCertScc` (`vibesat_wasm_xorgauss` stack `≤ 864` B). -/
public theorem vibesat_arm64_linked_certScc_fnSpec {maxBG : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0
      maxBG []) (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (h : armTarget.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (armTarget.mach.prog h) k_g)
    (hc_h : vibesatArm64HostCert.code.IsInfixAt (armTarget.mach.prog h) k_h)
    (hu : armTarget.LabelsUnique h) :
    armTarget.Defined h "vibesat_solve_bytes" ∧ armTarget.FnSpec h "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  Arm64.vibesat_arm64_linked_certScc_fnSpec hdec hsub hwf hnm hmem hty hfEntry guestCert hacyc
    hble h k_g k_h hc_g hc_h hu
/-- Arbitrary-`Host` Arm64 `FnSpec` linking `vibesatArm64HostCert` with any acyclic Wasm guest
`LinkedCert` (`vibesat_wasm_xorgauss` stack `≤ 864` B). -/
public theorem vibesat_arm64_linked_fnSpec {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (h : armTarget.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (armTarget.mach.prog h) k_g)
    (hc_h : vibesatArm64HostCert.code.IsInfixAt (armTarget.mach.prog h) k_h)
    (hu : armTarget.LabelsUnique h) :
    armTarget.Defined h "vibesat_solve_bytes" ∧ armTarget.FnSpec h "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  Arm64.vibesat_arm64_linked_fnSpec hdec hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    guestCert hble h k_g k_h hc_g hc_h hu
/-- Closed-host Arm64 `FnSpec` on `vibesatClosedHost` combining `guestCert` & host cert. -/
public theorem vibesat_arm64_closed_linked_fnSpec {maxBG : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let h := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    armTarget.Defined h "vibesat_solve_bytes" ∧ armTarget.FnSpec h "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  Arm64.vibesat_arm64_closed_linked_fnSpec hdec hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    guestCert hble hsmall hndG hokG hdisj
/-- End-to-end AAPCS64 Arm64 UNSAT soundness + callee-saved/heap framing (`1568` B stack) over any
disjoint DIMACS buffer, workspace, and validated acyclic Wasm `XorGauss` guest. -/
public theorem vibesat_arm64_solve_bytes_unsat {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs =
      Except.ok (wm, qm)) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true) (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [.i32, .i32, .i32], results := [.i32] }) (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : (s.regs.getXReg .X0).toBitVec = cnf_ptr ∧ (s.regs.getXReg .X1).toBitVec =
      BitVec.ofNat 64 cnfBytes.length ∧ (s.regs.getXReg .X2).toBitVec = work_ptr ∧
      (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen ∧ (s.regs.getXReg .X4).toBitVec = fuel)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
      (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) s.dmem) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    Eventually (step1 hh.exe) (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 0#64
      ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
        cnf.Unsat) ∧ ((∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
          .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP) ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
        (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) st.data.dmem)
      ⟨s, armTarget.mach.labelAddr hh "vibesat_solve_bytes"⟩ :=
  Arm64.vibesat_arm64_solve_bytes_unsat hdec hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    guestCert hble hsmall hndG hokG hdisj cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R
    hargs hsp hmemPre
/-- Simplified AAPCS64 Arm64 UNSAT soundness corollary (`X0 = 20#64 → cnf.Unsat`). -/
public theorem vibesat_arm64_unsat_correct {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs =
      Except.ok (wm, qm)) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true) (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [.i32, .i32, .i32], results := [.i32] }) (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : (s.regs.getXReg .X0).toBitVec = cnf_ptr ∧ (s.regs.getXReg .X1).toBitVec =
      BitVec.ofNat 64 cnfBytes.length ∧ (s.regs.getXReg .X2).toBitVec = work_ptr ∧
      (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen ∧ (s.regs.getXReg .X4).toBitVec = fuel)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
      (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) s.dmem) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    Eventually (step1 hh.exe) (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 0#64
      ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
        cnf.Unsat)) ⟨s, armTarget.mach.labelAddr hh "vibesat_solve_bytes"⟩ :=
  Arm64.vibesat_arm64_unsat_correct hdec hsub hacyc hext hexits hwf hnm hmem hty hfEntry guestCert
    hble hsmall hndG hokG hdisj cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp
    hmemPre
/-- Concrete accepting UNSAT AAPCS64 Arm64 Kraken witness (`x0 = 20#64`, `nvM6UnsatCnf.Unsat`) on
`vibesatClosedHost` (unit-forced `(x1) ∧ (¬x1)` via `6144 B < 1 MiB`, skipping Wasm/GF(2)). -/
public theorem vibesat_arm64_run_unsat {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs =
      Except.ok (wm, qm)) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true) (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [.i32, .i32, .i32], results := [.i32] }) (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    let b := vibesatArm64HostCert.bound "vibesat_solve_bytes"
    Eventually (armTarget.mach.step hh) (fun st => armTarget.mach.pc st = armInit.ra0 ∧
      armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
      ((fun m' => nvM6UnsatCnf.Unsat ∧ (bytes nvM6CnfPtr nvM6UnsatBytes ⋆
        region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆ armTarget.Exit armInit.sp0 b ⋆ emp)
        (armTarget.mach.mem (armTarget.mach.data st)))
      (armTarget.mach.mkState (armInit.initState b (m6NvPayload nvM6UnsatBytes)
          (as := [i64, i64, i64, i64, i64]) (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
           nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (armTarget.mach.labelAddr hh "vibesat_solve_bytes")) :=
  Arm64.vibesat_arm64_run_unsat hdec hsub hacyc hext hexits hwf hnm hmem hty hfEntry guestCert hble
    hsmall hndG hokG hdisj

/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesatArm64GuestBound_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms vibesatArm64GuestBound_def
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesatWasmExtSig_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms vibesatWasmExtSig_def
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesatClosedHost_labelsUnique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatClosedHost_labelsUnique
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.armTarget_Defined_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.armTarget_FnSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms armTarget_FnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesatWasmExternSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatWasmExternSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.arm64KissatAbi_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arm64KissatAbi_def
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.armInit_consts_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms armInit_consts_def
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.solveBytesSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solveBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesatHostEnv_entry_of_solveBytesSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatHostEnv_entry_of_solveBytesSpec
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesat_arm64_entry_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_entry_bound
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesat_arm64_entry_bound_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_entry_bound_le
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesat_arm64_linked_certScc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesat_arm64_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_linked_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesat_arm64_closed_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_closed_linked_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesat_arm64_solve_bytes_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_solve_bytes_unsat
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesat_arm64_unsat_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_unsat_correct
/-- info: 'LeanQbe.Claims.Arm64.Vibesat.vibesat_arm64_run_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_run_unsat

end LeanQbe.Claims.Arm64.Vibesat
