module

public import Kraken.Separation
public import LeanQbe.T.Examples.Vibesat.Link.Amd64

/-!
# Verified Wasm-Accelerated Vibesat UNSAT Solver on x86-64 (`LeanQbe/Claims/X64/Vibesat.lean`)

**Assurance Level:** **Assembly** (guest-parametric with 16 undischarged guest hypotheses for
arbitrary-`Host` theorems; fixed-layout `vibesatClosedHost` for closed/run theorems).

## Plain-English Claim
`vibesatHostInlMod` (`436` C0 functions = `413` frozen Kissat leaf functions, `18` `XorGaussWasm`
witness-verifier/commit functions, and `5` `Vibesat.Src.Search` functions, calling `1` external
Wasm function `vibesat_wasm_xorgauss`) compiles into SysV x86-64 host certificate
`vibesatX64HostCert` (entry `vibesat_solve_bytes`, stack `1816 B ≤ 2048 B`, guest bound `1048 B`):
1. `vibesat_x64_entry_bound` & `vibesat_x64_linked{_certScc,}_fnSpec`: Linking `vibesatX64HostCert`
   with ANY validated acyclic freestanding Wasm guest (`vibesat_wasm_xorgauss` stack `≤ 1048 B`)
   satisfies `x64Target.Defined` and `x64Target.FnSpec` for `vibesatHostEnv` on ANY
   `[h : x64Target.mach.Host]` embedding both code blobs with unique labels (`nX = 0`).
2. `vibesat_x64_closed_linked_fnSpec`, `vibesat_x64_solve_bytes_unsat`, &
   `vibesat_x64_unsat_correct`: On `vibesatClosedHost`, SysV execution of `vibesat_solve_bytes`
   preserves `(bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R)` and callee-saved regs,
   returns `%rax ∈ {0#64, 10#64, 20#64}`, and `%rax = 20#64` implies `cnf.Unsat`.
3. `vibesat_x64_run_unsat`: Concrete accepting UNSAT Kraken execution witness on
   `vibesatClosedHost` for `nvM6UnsatBytes`, returning `%rax = 20#64` with `nvM6UnsatCnf.Unsat`.

## Trusted Definitions (TCB)
* DIMACS parser & CNF semantics (`parseDimacs`, `CNF.Unsat`) (`Kissat.Ref`, `Std.Sat`).
* Wasm SFI normalization & memory invariant (`decodeNormalizeAndLowerWasm`, `WasmVmFrame`).
* Kraken x86-64 operational semantics (`x64Target`, `x64Init`, `Host`, `step1`, `Eventually`).

## Explicit Non-Claims / Known Gaps
* **Parametric with 16 undischarged guest hypotheses**: NO concrete `XorGauss` `LinkedCert` is
  instantiated in this repo; all 6 machine theorems carry undischarged guest hypotheses (`hdec`,
  `guestCert`, `hble ≤ 1048 B`, etc.).
* **NV witness skips Wasm and GF(2)**: `vibesat_x64_run_unsat` uses `(x1) ∧ (¬x1)`
  (`nvM6UnsatBytes`) with a `6144 B` workspace (`< 1 MiB` Wasm threshold), returning `20#64` from
  the DIMACS parser without invoking Wasm or GF(2) verification.
* **Fixed uniform layout & Kraken directives**: `vibesat_x64_{closed_linked_fnSpec,
  solve_bytes_unsat,unsat_correct,run_unsat}` fix `vibesatClosedHost` (`x64Layout`); all theorems
  govern Kraken directives (`step1`), not byte-fetching `stepB` or ELF bytes. SAT `10#64` is
  unproved. Standard Lean kernel axioms (`std3`) enforced via `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Vibesat

open Std.Sat Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.Solver
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.Link.Amd64

section KeyDefinitions

/-- Concrete x86-64 stack-frame limit (`1048` B) allocated to `vibesat_wasm_xorgauss`. -/
public theorem vibesatX64GuestBound_def : vibesatX64GuestBound = 1048 := rfl

/-- Exact extern signature required of the lowered Wasm `XorGauss` entrypoint. -/
public theorem vibesatWasmExtSig_def :
    vibesatWasmExtSig = ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) :=
  rfl

/-- `vibesatClosedHost` produces a `LabelsUnique` host whenever guest names are `Nodup`, `fnNameOk`,
and disjoint from `vibesatHostInlMod`. -/
public theorem vibesatClosedHost_labelsUnique {maxBG : Nat} {topoMod : Module}
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : topoMod.fns.all (fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name) :
    x64Target.LabelsUnique (vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall) :=
  LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost_labelsUnique x64Layout x64LabelClean
    guestCert vibesatX64HostCert hsmall hndG hokG hdisj
/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl
/-- `x64Target.FnSpec h sym spec n nX`: SysV x86-64 execution satisfies `spec` on valid entry
states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) : x64Target.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
        x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            x64Target.RetsIn rets st.data ∧ x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧
            x64Target.Defined h sym' ∧ st.pc = x64Target.mach.labelAddr h sym' ∧
            x64Target.ArgsIn xs st.data ∧ x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ (ra' : Int64) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧
              x64Target.frameSpec.raReg st.data ra' ∧ (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl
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
/-- SysV x86-64 ABI parameter and frame predicates (`x64KissatAbi` + `x64Init`). -/
public theorem x64KissatAbi_def (s s' : MachineData) (a0 a1 a2 a3 a4 : BitVec 64)
    (ra : Int64) (b : Nat) :
    (x64KissatAbi.args5Ok s a0 a1 a2 a3 a4 ↔
      s.regs.get64 .rdi = a0 ∧ s.regs.get64 .rsi = a1 ∧ s.regs.get64 .rdx = a2 ∧
      s.regs.get64 .rcx = a3 ∧ s.regs.get64 .r8 = a4) ∧
    (x64KissatAbi.stackPre s ra ↔ (s.regs.get64 .rsp + 8#64).toNat % 16 = 0) ∧
    (x64KissatAbi.entryFrame s ra b = (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
      cell64 (s.regs.get64 .rsp) ra.toBitVec)) ∧
    (x64KissatAbi.exitFrame s b = region (s.regs.get64 .rsp - BitVec.ofNat 64 b) (b + 8)) ∧
    (x64KissatAbi.calleeSpOk s s' ↔
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], s'.regs.get64 r = s.regs.get64 r) ∧
      s'.regs.get64 .rsp = s.regs.get64 .rsp + 8#64) ∧
    (x64KissatAbi.retGpr s = s.regs.get64 .rax) := ⟨Iff.rfl, Iff.rfl, rfl, rfl, Iff.rfl, rfl⟩
/-- Concrete x86-64 initialization constants (`ra0 = 0x1234`, `sp0 = 0x0ff8#64`, `ret0 = .rax`). -/
public theorem x64Init_consts_def :
    x64Init.ra0 = 0x1234 ∧ x64Init.sp0 = 0x0ff8#64 ∧ x64Init.ret0 = .rax := ⟨rfl, rfl, rfl⟩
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

/-- Exact compiled SysV x86-64 stack bound (`1816` B) for `"vibesat_solve_bytes"`. -/
public theorem vibesat_x64_entry_bound :
    vibesatX64HostCert.bound "vibesat_solve_bytes" = 1816 := vibesat_x64_solve_bytes_bound
/-- `"vibesat_solve_bytes"` fits inside `x64KissatAbi.maxStack` (`1816 ≤ 2048` B). -/
public theorem vibesat_x64_entry_bound_le :
    vibesatX64HostCert.bound "vibesat_solve_bytes" ≤ x64KissatAbi.maxStack :=
  vibesat_x64_solve_bytes_bound_le
/-- Arbitrary-`Host` x86-64 `FnSpec` linking `vibesatX64HostCert` with any acyclic Wasm guest
`LinkedCertScc` (`vibesat_wasm_xorgauss` stack `≤ 1048` B). -/
public theorem vibesat_x64_linked_certScc_fnSpec {maxBG : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0
      maxBG []) (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (h : x64Target.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (x64Target.mach.prog h) k_g)
    (hc_h : vibesatX64HostCert.code.IsInfixAt (x64Target.mach.prog h) k_h)
    (hu : x64Target.LabelsUnique h) :
    x64Target.Defined h "vibesat_solve_bytes" ∧ x64Target.FnSpec h "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_linked_certScc_fnSpec hdec hsub hwf hnm hmem hty
    hfEntry guestCert hacyc hble h k_g k_h hc_g hc_h hu
/-- Arbitrary-`Host` x86-64 `FnSpec` linking `vibesatX64HostCert` with any acyclic Wasm guest
`LinkedCert` (`vibesat_wasm_xorgauss` stack `≤ 1048` B). -/
public theorem vibesat_x64_linked_fnSpec {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (h : x64Target.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (x64Target.mach.prog h) k_g)
    (hc_h : vibesatX64HostCert.code.IsInfixAt (x64Target.mach.prog h) k_h)
    (hu : x64Target.LabelsUnique h) :
    x64Target.Defined h "vibesat_solve_bytes" ∧ x64Target.FnSpec h "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_linked_fnSpec hdec hsub hacyc hext hexits hwf
    hnm hmem hty hfEntry guestCert hble h k_g k_h hc_g hc_h hu
/-- Closed-host x86-64 `FnSpec` on `vibesatClosedHost` combining `guestCert` & host cert. -/
public theorem vibesat_x64_closed_linked_fnSpec {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let h := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    x64Target.Defined h "vibesat_solve_bytes" ∧ x64Target.FnSpec h "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_closed_linked_fnSpec hdec hsub hacyc hext hexits
    hwf hnm hmem hty hfEntry guestCert hble hsmall hndG hokG hdisj
/-- End-to-end SysV x86-64 UNSAT soundness + callee-saved/heap framing (`1816` B stack) over any
disjoint DIMACS buffer, workspace, and validated acyclic Wasm `XorGauss` guest. -/
public theorem vibesat_x64_solve_bytes_unsat {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : s.regs.get64 .rdi = cnf_ptr ∧ s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length ∧
      s.regs.get64 .rdx = work_ptr ∧ s.regs.get64 .rcx = BitVec.ofNat 64 wlen ∧
      s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ (region (s.regs.get64 .rsp -
        BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
      (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    Eventually (step1 hh.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64 .rax = 0#64 ∨
      st.data.regs.get64 .rax = 10#64 ∨ st.data.regs.get64 .rax = 20#64) ∧
      (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      ((∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64) ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64
          (vibesatX64HostCert.bound "vibesat_solve_bytes"))
        (vibesatX64HostCert.bound "vibesat_solve_bytes" + 8) ⋆ R) st.data.dmem)
      ⟨s, x64Target.mach.labelAddr hh "vibesat_solve_bytes"⟩ :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_solve_bytes_unsat hdec hsub hacyc hext hexits
    hwf hnm hmem hty hfEntry guestCert hble hsmall hndG hokG hdisj cnf_ptr work_ptr fuel cnfBytes
    wlen hcfit hwfit s ra R hargs hsp hmemPre
/-- Simplified SysV x86-64 UNSAT soundness corollary (`%rax = 20#64 → cnf.Unsat`). -/
public theorem vibesat_x64_unsat_correct {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : s.regs.get64 .rdi = cnf_ptr ∧ s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length ∧
      s.regs.get64 .rdx = work_ptr ∧ s.regs.get64 .rcx = BitVec.ofNat 64 wlen ∧
      s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ (region (s.regs.get64 .rsp -
        BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
      (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    Eventually (step1 hh.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64 .rax = 0#64 ∨
      st.data.regs.get64 .rax = 10#64 ∨ st.data.regs.get64 .rax = 20#64) ∧
      (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat))
      ⟨s, x64Target.mach.labelAddr hh "vibesat_solve_bytes"⟩ :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_unsat_correct hdec hsub hacyc hext hexits hwf
    hnm hmem hty hfEntry guestCert hble hsmall hndG hokG hdisj cnf_ptr work_ptr fuel cnfBytes
    wlen hcfit hwfit s ra R hargs hsp hmemPre
/-- Concrete accepting UNSAT x86-64 Kraken witness (`%rax = 20#64`, `nvM6UnsatCnf.Unsat`) on
`vibesatClosedHost` (unit-forced `(x1) ∧ (¬x1)` via `6144 B < 1 MiB`, skipping Wasm/GF(2)). -/
public theorem vibesat_x64_run_unsat {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    let b := vibesatX64HostCert.bound "vibesat_solve_bytes"
    Eventually (x64Target.mach.step hh) (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
      x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
      ((fun m' => nvM6UnsatCnf.Unsat ∧ (bytes nvM6CnfPtr nvM6UnsatBytes ⋆
        region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆ x64Target.Exit x64Init.sp0 b ⋆ emp)
        (x64Target.mach.mem (x64Target.mach.data st)))
      (x64Target.mach.mkState (x64Init.initState b (m6NvPayload nvM6UnsatBytes)
          (as := [i64, i64, i64, i64, i64]) (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
           nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (x64Target.mach.labelAddr hh "vibesat_solve_bytes")) :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_run_unsat hdec hsub hacyc hext hexits hwf hnm
    hmem hty hfEntry guestCert hble hsmall hndG hokG hdisj

/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesatX64GuestBound_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms vibesatX64GuestBound_def
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesatWasmExtSig_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms vibesatWasmExtSig_def
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesatClosedHost_labelsUnique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatClosedHost_labelsUnique
/-- info: 'LeanQbe.Claims.X64.Vibesat.x64Target_Defined_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.Vibesat.x64Target_FnSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesatWasmExternSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatWasmExternSpec_def
/-- info: 'LeanQbe.Claims.X64.Vibesat.x64KissatAbi_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64KissatAbi_def
/-- info: 'LeanQbe.Claims.X64.Vibesat.x64Init_consts_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Init_consts_def
/-- info: 'LeanQbe.Claims.X64.Vibesat.solveBytesSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solveBytesSpec_def
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesatHostEnv_entry_of_solveBytesSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatHostEnv_entry_of_solveBytesSpec
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesat_x64_entry_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_entry_bound
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesat_x64_entry_bound_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_entry_bound_le
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesat_x64_linked_certScc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesat_x64_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_linked_fnSpec
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesat_x64_closed_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_closed_linked_fnSpec
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesat_x64_solve_bytes_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_solve_bytes_unsat
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesat_x64_unsat_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_unsat_correct
/-- info: 'LeanQbe.Claims.X64.Vibesat.vibesat_x64_run_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_run_unsat

end LeanQbe.Claims.X64.Vibesat
