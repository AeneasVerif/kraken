module

public import LeanQbe.T.Wasm.Safety
public import LeanQbe.T.Wasm.Decode
public import LeanQbe.T.Wasm.Pipeline
public import LeanQbe.T.Main
public import LeanQbe.T.MainCertProof
import LeanQbe.T.Logic.MemLemmas

/-!
# WebAssembly SFI Memory Safety (`LeanQbe/Claims/Core/WasmSfi.lean`)

## Plain-English Claim
1. `wasm_preserves_host_mem`: Every validated Wasm module `m` (`validateModule m = true`)
   lowered via `lowerModule m` executes safely under `Env.semScc` on IR `Mem 64`: any host
   frame `R` disjoint from `(vmCtx, memBase, memCap)` is preserved, `memLen ≤ memLen'`,
   `remFuel ≤ fuel`, no OOB/div traps escape, and `status ∈ {0#32, 1#32, 2#32}`.
2. `lowerModule_moduleOk`: Acyclic lowered guests satisfy `ModuleOk (WasmSandboxEnvAny m)`.
3. `decodeAndLowerWasm_semScc`: Any binary `.wasm` stream accepted by `decodeAndLowerWasm`
   inherits universal `WasmSandboxEnv` / `Env.semScc` sandbox safety (`Wasm/Decode.lean:563`).
4. Concrete dual-verdict IR witnesses (`wasm_status0_witness`, `wasm_status1_witness`): On a
   validated Wasm `i32.div_u` guest (`wasmDivMod`), `(10, 2)` reaches normal return
   `(status = 0#32, res = 5#32)` and `(10, 0)` safely traps with `status = 1#32` under `Func.wp`.
5. Target-abstract Assembly certification helpers (`wasmAuditMod`, `wasm_fnSpec_noExit`,
   `wasm_of_returns_ret1_i32`) back closed dual-arch theorems in `Claims/{X64,Arm64}/WasmSfi.lean`
   with zero `LeanQbeTest` imports.

## Trusted Definitions (TCB)
* `WModule`, `WFunc`, `validateModule`, `lowerModule`, `decodeWasmBytes`, `decodeAndLowerWasm`.
* `WasmMemInv`, `WasmPost`, `wasmAbiParams`, `wasmAbiResults`, `WasmSandboxEnvAny`, `Env.semScc`,
  `ModuleOk` (restated inline below).
* Typed IR semantics `Func.wp`, `Mem 64` (`LeanQbe.T.*`).

## Explicit Non-Claims / Known Gaps
* **SFI memory safety ONLY, NOT functional Wasm conformance**: Does not equate lowered execution
  with the WebAssembly spec on arbitrary guest computations.
* **QBE IR-level scope here**: Concrete x86-64 / AArch64 Assembly certificates live in
  `Claims/X64/WasmSfi.lean` and `Claims/Arm64/WasmSfi.lean`.
* **Validator scope**: Single linear memory only; floats/SIMD rejected by `validateModule`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.WasmSfi
open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm Kraken
public section

section KeyDefinitions
/-- Lowered parameter ABI: `(vmCtx : i64, fuel : i64, ...params)`. -/
theorem wasmAbiParams_def (ft : WFuncTy) :
    wasmAbiParams ft = [T.i64, T.i64] ++ ft.params.map WValTy.toTy := rfl
/-- Lowered return ABI: `(status : i32, remFuel : i64, ...results)`. -/
theorem wasmAbiResults_def (ft : WFuncTy) :
    wasmAbiResults ft = T.i32 :: T.i64 :: ft.results.map WValTy.toTy := rfl
/-- Host-guest separation invariant (`WasmMemInv`): `vmCtx` holds `[memBase, memLen, memCap]`
alongside guest `region memBase memCap.toNat`, disjoint (`⋆`) from host frame `R`. -/
theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) :
    WasmMemInv hasMem vmCtx memBase memLen memCap R mem ↔
      (if hasMem then
        memLen.toNat ≤ memCap.toNat ∧
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
           cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
      else R mem) := Iff.rfl
/-- Sandbox postcondition: `status ∈ {0,1,2}`, `remFuel ≤ fuel`, `memLen ≤ memLen'`. -/
theorem WasmPost_def (hasMem : Bool) (vmCtx memBase memLen memCap fuel : BitVec 64)
    (retTys : List WValTy) (R : Mem 64 → Prop)
    (ys : Tup Val (wasmRetSig retTys)) (mem' : Mem 64) :
    WasmPost hasMem vmCtx memBase memLen memCap fuel retTys R ys mem' ↔
      ((ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) ∧
       ys.2.1.toNat ≤ fuel.toNat ∧
       ∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
         WasmMemInv hasMem vmCtx memBase memLen' memCap R mem') := Iff.rfl
/-- Function-level sandbox contract at fuel bound `i`. -/
theorem WasmFnSpec_def (hasMem : Bool) (ft : WFuncTy) (i : Nat)
    (xs : Tup Val (wasmAbiParams ft)) (mem : Mem 64) (Q : Post (wasmAbiResults ft))
    (X : XPost) :
    WasmFnSpec hasMem ft i xs mem Q X ↔
      (xs.2.1.toNat ≤ i ∧
       ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
         WasmMemInv hasMem xs.1 memBase memLen memCap R mem ∧
         ∀ ys mem', WasmPost hasMem xs.1 memBase memLen memCap xs.2.1 ft.results R ys mem' →
           Q ys mem') := Iff.rfl
/-- Existential fuel-bounded sandbox environment over `m.funcs`. -/
theorem WasmSandboxEnvAny_def (m : WModule) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (mem : Mem 64) (Q : Post bs) (X : XPost) :
    WasmSandboxEnvAny m f as bs xs mem Q X ↔
      ∃ i, ∃ fn ∈ m.funcs,
        ∃ (ha : as = wasmAbiParams ((m.types[fn.typeIdx]?).getD {}))
          (hb : bs = wasmAbiResults ((m.types[fn.typeIdx]?).getD {})),
          f = fn.name ∧
          WasmFnSpec m.memory.isSome ((m.types[fn.typeIdx]?).getD {}) i
            (ha ▸ xs) mem (hb ▸ Q) X := Iff.rfl
/-- One-step callee environment inside `Env.semScc`. -/
theorem Env.sccStep_def (M : Module) (Γ Γext : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.sccStep M Γ Γext f as bs xs m Q X ↔
      (((f, as, bs) ∈ M.fns.map Fn.sig ∧ Γ f as bs xs m Q X) ∨
       ((f, as, bs) ∈ M.externs.map Extern.sig ∧ Γext f as bs xs m Q X)) := Iff.rfl
/-- Least fixed point `Env.semScc M Γext` (Knaster–Tarski lfp of `Env.sccOp M Γext`). -/
theorem Env.semScc_def (M : Module) (Γext : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.semScc M Γext f as bs xs m Q X ↔
      ∀ Γ : Env, Env.le (Env.sccOp M Γext Γ) Γ → Γ f as bs xs m Q X := Iff.rfl
/-- Unfolded fixed-point equation for `Env.semScc`. -/
theorem Env.semScc_fix (M : Module) (Γext : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.semScc M Γext f as bs xs m Q X ↔
      ((f, as, bs) ∈ M.fns.map Fn.sig ∧ ∃ fn ∈ M.fns, fn.name = f ∧
        ∃ (ha : fn.as = as) (hr : fn.rs = bs),
          Func.wp (Env.sccStep M (Env.semScc M Γext) Γext) fn.body (ha ▸ xs) m (hr ▸ Q) X) := by
  have hfix : Env.semScc M Γext = Env.sccOp M Γext (Env.semScc M Γext) := by
    simpa [Env.semScc] using Env.lfp_fix (sccOp_mono M Γext)
  exact iff_of_eq (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (congrFun hfix f) as) bs) xs) m) Q) X)
/-- Acyclic module soundness `ModuleOk Γ M`. -/
theorem ModuleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔
      M.namesNodup ∧
      ∀ pre fn post, M.fns = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
          ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.nodup, h.fnsOk⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
/-- Combined binary `.wasm` decoder + validator + QBE IR lowerer (`Wasm/Decode.lean:551`). -/
theorem decodeAndLowerWasm_def (bs : ByteArray) :
    decodeAndLowerWasm bs =
      (match decodeWasmBytes bs with
      | .error e => .error e
      | .ok m =>
        if validateModule m then .ok (m, lowerModule m)
        else .error "decodeAndLowerWasm: module validation failed") := rfl

end KeyDefinitions
/-- Primary Wasm SFI safety theorem (`Env.semScc` on `Mem 64`). -/
theorem wasm_preserves_host_mem {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (Γext : Env) {f : WFunc} (hf : f ∈ m.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((m.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv m.memory.isSome vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem',
      (ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) → ys.2.1.toNat ≤ fuel.toNat →
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
        WasmMemInv m.memory.isSome vmCtx memBase memLen' memCap R mem') → Q ys mem') :
    Env.semScc (lowerModule m) Γext f.name
      (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  LeanQbe.T.Wasm.wasm_preserves_host_mem hv haux Γext hf vmCtx memBase memLen memCap fuel args
    hmem Q X fun ys mem' hp => hpost ys mem' hp.1 hp.2.1 hp.2.2
/-- Acyclic validated Wasm modules satisfy `ModuleOk` under `WasmSandboxEnvAny`. -/
theorem lowerModule_moduleOk {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (hacyc : (lowerModule m).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny m) (lowerModule m) :=
  LeanQbe.T.Wasm.lowerModule_moduleOk hv haux hacyc
/-- Bytes-in Wasm SFI theorem (`Wasm/Decode.lean:563`): ANY `.wasm` binary accepted by
`decodeAndLowerWasm` inherits universal `WasmSandboxEnv` / `Env.semScc` memory safety. -/
theorem decodeAndLowerWasm_semScc {bs : ByteArray} {m : WModule} {qm : Module}
    (h : decodeAndLowerWasm bs = .ok (m, qm)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv m i) (qm.fns.map Fn.sig))
      (Env.semScc qm Γext) :=
  LeanQbe.T.Wasm.decodeAndLowerWasm_semScc h Γext

/-! ## Concrete Status-0 & Status-1 Witnesses (`i32.div_u`) -/
/-- Validated Wasm guest `div_u(a, b) -> a /_u b` exercising both normal return (`0#32`) and
SFI division-by-zero trap (`1#32`). -/
@[expose] def fnDivU : WFunc :=
  { name := "div_u", typeIdx := 0, locals := [],
    body := [.local_get 0, .local_get 1, .binop .i32 .div_u] }
@[expose] def wasmDivMod : WModule :=
  { types := [{ params := [.i32, .i32], results := [.i32] }],
    funcs := [fnDivU], memory := none, globals := [] }
theorem wasmDivMod_valid : validateModule wasmDivMod = true := by decide
private theorem wasm_divU_wp (Γ : Env) (m : Mem 64) (Q : Post [i32, i64, i32]) (X : XPost)
    (a b : BitVec 32) :
    Func.wp Γ (lowerFn wasmDivMod fnDivU).body (0#64, 10#64, a, b, ()) m Q X ↔
      (b = 0#32 → Q (1#32, 10#64, 0#32, ()) m) ∧ (b ≠ 0#32 → Q (0#32, 10#64, a / b, ()) m) := by
  have h0 : getLocalWithOrigin 0 [WValTy.i32, WValTy.i32]
      (appendZeroLocals [WValTy.i32, WValTy.i32] [] (varsTup (V := Val) (a, b, ()))) 0 =
      some (.i32 (.var a) (some 0)) := rfl
  have h1 : getLocalWithOrigin 1 [WValTy.i32, WValTy.i32]
      (appendZeroLocals [WValTy.i32, WValTy.i32] [] (varsTup (V := Val) (a, b, ()))) 1 =
      some (.i32 (.var b) (some 1)) := rfl
  unfold Func.wp; conv => lhs; arg 4; whnf
  simp only [wp]
  constructor
  · intro h; have hb := h (fun _ _ => True, ()) ⟨fun _ _ _ => trivial, trivial⟩
    simp [wasmDivMod, fnDivU, lowerSeq, lowerSimpleInstr, getLocal, emitBinOp, emitDivRemCore,
      popExpectS, popArgsAux, SVal.ofArg, mkTrapExpr, zeroArgs, WValTy.zeroArg,
      List.getElem?_cons_zero, Option.getD_some, h0, h1, wp, Op.wp, OpCode.wp, Arg.val, vals,
      liftCmp, CmpOp.evalBits] at hb
    exact ⟨fun hz => by subst hz; exact hb.1 rfl, fun hne => (hb.2 (decide_eq_false hne)).2⟩
  · intro hQ Js _
    simp [wasmDivMod, fnDivU, lowerSeq, lowerSimpleInstr, getLocal, emitBinOp, emitDivRemCore,
      popExpectS, popArgsAux, SVal.ofArg, mkTrapExpr, zeroArgs, WValTy.zeroArg,
      List.getElem?_cons_zero, Option.getD_some, h0, h1, wp, Op.wp, OpCode.wp, Arg.val, vals,
      liftCmp, CmpOp.evalBits]
    exact ⟨fun hz => hQ.1 (of_decide_eq_true hz),
      fun hne => ⟨of_decide_eq_false hne, hQ.2 (of_decide_eq_false hne)⟩⟩
/-- Concrete **status-0 (normal return)** witness: `div_u(10, 2)` executes under `Func.wp` to
`(status = 0#32, remFuel = 10#64, res = 5#32)` preserving arbitrary `m : Mem 64`. -/
theorem wasm_status0_witness (Γ : Env) (m : Mem 64) (Q : Post [i32, i64, i32]) (X : XPost) :
    Func.wp Γ (lowerFn wasmDivMod fnDivU).body (0#64, 10#64, 10#32, 2#32, ()) m Q X ↔
      Q (0#32, 10#64, 5#32, ()) m := by
  simpa using wasm_divU_wp Γ m Q X 10#32 2#32
/-- Concrete **status-1 (SFI trap)** witness: `div_u(10, 0)` avoids UB and traps cleanly under
`Func.wp` with `(status = 1#32, remFuel = 10#64, res = 0#32)` preserving arbitrary `m : Mem 64`. -/
theorem wasm_status1_witness (Γ : Env) (m : Mem 64) (Q : Post [i32, i64, i32]) (X : XPost) :
    Func.wp Γ (lowerFn wasmDivMod fnDivU).body (0#64, 10#64, 10#32, 0#32, ()) m Q X ↔
      Q (1#32, 10#64, 0#32, ()) m := by
  simpa using wasm_divU_wp Γ m Q X 10#32 0#32

/-! ## Audit Guest & Target-Abstract Assembly Helpers (`Claims/{X64,Arm64}/WasmSfi.lean`) -/
@[expose] def fnMix32 : WFunc :=
  { name := "mix32", typeIdx := 0, locals := [], body :=
      [ .local_get 0, .local_get 1, .unop .i32 .popcnt, .binop .i32 .add,
        .i32_const 0x9e3779b1#32, .binop .i32 .mul, .local_get 1, .i32_const 7#32,
        .binop .i32 .or, .binop .i32 .rem_u, .local_get 0, .binop .i32 .xor ] }
@[expose] def fnWriteHash : WFunc :=
  { name := "write_hash", typeIdx := 0, locals := [.i32], body :=
      [ .local_get 1,
        .if_ .empty [.i32_const 0x13579bdf#32, .local_get 1, .call 0, .local_set 2]
          [.i32_const 0x2468ace0#32, .local_set 2],
        .local_get 0, .local_get 2, .store .i32 .w32 { offset := 0 }, .memory_size ] }
@[expose] def fnSumMix : WFunc :=
  { name := "sum_mix", typeIdx := 0, locals := [.i32, .i32], body :=
      [ .i32_const 0#32, .local_set 2, .i32_const 0#32, .local_set 3,
        .block .empty [.loop .empty
          [ .local_get 2, .local_get 1, .relop .i32 .ge_u, .br_if 1,
            .local_get 3, .local_get 0, .local_get 2, .i32_const 4#32, .binop .i32 .mul,
            .binop .i32 .add, .load .i32 .w32 false { offset := 0 }, .call 0, .local_set 3,
            .local_get 2, .i32_const 1#32, .binop .i32 .add, .local_set 2, .br 0 ]],
        .local_get 3 ] }
/-- Multi-function validated WebAssembly guest (`mix32`, `write_hash`, `sum_mix`). -/
@[expose] def wasmAuditMod : WModule :=
  { types := [{ params := [.i32, .i32], results := [.i32] }],
    funcs := [fnMix32, fnWriteHash, fnSumMix],
    memory := some { initPages := 1, maxPages := some 2 }, globals := [] }
@[expose] def wasmQbeMod : Module := lowerModule wasmAuditMod
theorem wasmAuditMod_valid : validateModule wasmAuditMod = true := by decide
theorem wasmQbeMod_acyclic : wasmQbeMod.checkAcyclic = true :=
  lowerModule_checkAcyclic wasmAuditMod_valid (by decide)
theorem wasm_legalSigAll (wm : WModule) {lt : LegalTarget}
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    LegalSigAll lt (lowerModule wm).fns :=
  fun f hf => lowerModule_legalSig wm h32 h64 f hf
private theorem wasm_wp_all {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (hacyc : (lowerModule wm).checkAcyclic = true) :
    ∀ f ∈ (lowerModule wm).fns, ∀ xs m Q X,
      WasmSandboxEnvAny wm f.name f.as f.rs xs m Q X →
      Func.wp (WasmSandboxEnvAny wm) f.body xs m Q X := by
  have hok := lowerModule_moduleOk hv haux hacyc
  intro f hf; rcases List.mem_iff_append.mp hf with ⟨pre, post, hsp⟩
  exact (hok.fnsOk pre f post hsp).2.2
theorem wasm_fnSpec_noExit {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxB : Nat} {wm : WModule}
    (cert : LinkedCert T L lt hcl (lowerModule wm) [] [] 0 maxB) (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (hacyc : (lowerModule wm).checkAcyclic = true)
    (hleg : LegalSigAll lt (lowerModule wm).fns) (h : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    {f : Fn} (hf : f ∈ (lowerModule wm).fns) :
    T.Defined h f.name ∧
      T.FnSpec h f.name (WasmSandboxEnvAny wm f.name f.as f.rs) (cert.bound f.name) 0 :=
  cert.fnSpec_noExit_of_legalSigAll h (WasmSandboxEnvAny wm) k₀ hc hu
    hacyc (lowerModule_wf wm) hleg (wasm_wp_all hv haux hacyc) hf (fun _ _ _ _ _ x => x)
theorem wasm_fnSpec_wf {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxB : Nat} {wm : WModule}
    (cert : LinkedCert T L lt hcl (lowerModule wm) [] [] 0 maxB) (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (hacyc : (lowerModule wm).checkAcyclic = true)
    (hleg : LegalSigAll lt (lowerModule wm).fns) (h : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) {params results : List WValTy}
    (hparams : ((wm.types[wf.typeIdx]?).getD {}).params = params)
    (hresults : ((wm.types[wf.typeIdx]?).getD {}).results = results) :
    T.FnSpec h wf.name
      (WasmSandboxEnvAny wm wf.name (wasmAbiParams ⟨params, results⟩)
        (wasmAbiResults ⟨params, results⟩)) (cert.bound wf.name) 0 := by
  have hfn := (wasm_fnSpec_noExit cert hv haux hacyc hleg h k₀ hc hu
    (List.mem_map.mpr ⟨wf, hwf, rfl⟩)).2
  have hftEq : (wm.types[wf.typeIdx]?).getD {} = ⟨params, results⟩ := by
    cases h : (wm.types[wf.typeIdx]?).getD {}; simp_all
  dsimp only [lowerFn] at hfn; rw [hftEq] at hfn; exact hfn
theorem wasm_argsIn_4 {T : Target} {s : T.mach.MData} {r0 r1 r2 r3 : T.Reg}
    (ha : T.toIsa.assignArgs [i64, i64, i32, i32] =
      some (.gpr r0, .gpr r1, .gpr r2, .gpr r3, ()))
    {v0 v1 : BitVec 64} {v2 v3 : BitVec 32}
    (h0 : T.mach.getGpr s r0 = v0) (h1 : T.mach.getGpr s r1 = v1)
    (h2 : T.mach.getGpr s r2 = BitVec.setWidth 64 v2)
    (h3 : T.mach.getGpr s r3 = BitVec.setWidth 64 v3) :
    T.ArgsIn (as := [i64, i64, i32, i32]) (v0, v1, v2, v3, ()) s :=
  ⟨_, ha, .cons ⟨by decide, h0⟩ (.cons ⟨by decide, h1⟩
    (.cons ⟨by decide, h2⟩ (.cons ⟨by decide, h3⟩ .nil)))⟩
theorem wasm_sandbox_spec {wm : WModule} (hhasMem : wm.memory.isSome = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) {params results : List WValTy}
    (hparams : ((wm.types[wf.typeIdx]?).getD {}).params = params)
    (hresults : ((wm.types[wf.typeIdx]?).getD {}).results = results)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (wargs : Tup Val (params.map WValTy.toTy)) {m₀ : Mem 64}
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀) :
    WasmSandboxEnvAny wm wf.name (wasmAbiParams ⟨params, results⟩)
      (wasmAbiResults ⟨params, results⟩) (vmCtx, fuel, wargs) m₀
      (WasmPost true vmCtx memBase memLen memCap fuel results emp) (fun _ _ _ _ => False) := by
  have hft : (wm.types[wf.typeIdx]?).getD {} = ⟨params, results⟩ := by
    cases h : (wm.types[wf.typeIdx]?).getD {}; simp_all
  refine ⟨fuel.toNat, wf, hwf, ?_⟩; rw [hft]
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, memBase, memLen, memCap, emp,
    by simpa [hhasMem] using hm₀, by rw [hhasMem]; exact fun _ _ x => x⟩
theorem wasm_of_returns_ret1_i32 {T : Target} {State : Type}
    {step : State → (State → Prop) → Prop} {pc : State → T.mach.Addr}
    {data : State → T.mach.MData} {mem : State → Mem 64}
    {calPred spPred : State → Prop} {init : State} {ra : T.mach.Addr}
    {vmCtx memBase memLen memCap fuel : BitVec 64} {exitFrame R : Mem 64 → Prop}
    {r0 r1 r2 : T.Reg}
    (hassignRets : T.toIsa.assignRets [i32, i64, i32] = some (.gpr r0, .gpr r1, .gpr r2, ()))
    (hrun : Eventually step
      (fun st => pc st = ra ∧ calPred st ∧ spPred st ∧
        ∃ (rets : Tup Val [i32, i64, i32]) (m' : Mem 64),
          WasmPost true vmCtx memBase memLen memCap fuel [.i32] emp rets m' ∧
          T.RetsIn rets (data st) ∧ (mem st =⋆ Eq m' ⋆ exitFrame ⋆ R)) init) :
    Eventually step
      (fun st => pc st = ra ∧ calPred st ∧ spPred st ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap (exitFrame ⋆ R) (mem st)) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          (T.mach.getGpr (data st) r0).truncate 32 = status ∧
          T.mach.getGpr (data st) r1 = remFuel ∧
          (T.mach.getGpr (data st) r2).truncate 32 = res) init := by
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, hcal, hsp, ⟨st0, rf, r0v, ⟨⟩⟩, m', hpost, ⟨locsR, hlocR, hrelR⟩, hmem'⟩
  rcases hpost with ⟨hst, hrf, memLen', hlen', hcap', hsepInv⟩
  simp only [sep_emp] at hsepInv
  have hmem'' : ((cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat) ⋆
      exitFrame ⋆ R) (mem st) :=
    sep_mono (fun _ => sep_mono fun _ e => e ▸ hsepInv) hmem'
  have hdmem : ∃ ml', memLen.toNat ≤ ml'.toNat ∧
      WasmMemInv true vmCtx memBase ml' memCap (exitFrame ⋆ R) (mem st) :=
    ⟨memLen', hlen', hcap', sep_cast hmem'' (by ac_rfl)⟩
  rw [hassignRets] at hlocR; injection hlocR with h1; subst h1
  cases hrelR; rename_i hr0 h1; cases h1; rename_i hr1 h2; cases h2; rename_i hr2 _
  exact ⟨hpc, hcal, hsp, hdmem, st0, r0v, rf, hst, hrf,
    by simpa [BitVec.truncate] using congrArg (BitVec.setWidth 32) hr0.2,
    by simpa using hr1.2,
    by simpa [BitVec.truncate] using congrArg (BitVec.setWidth 32) hr2.2⟩

end
/--
info: 'LeanQbe.Claims.Core.WasmSfi.wasm_preserves_host_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Core.WasmSfi.wasm_preserves_host_mem
/--
info: 'LeanQbe.Claims.Core.WasmSfi.lowerModule_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Core.WasmSfi.lowerModule_moduleOk
/--
info: 'LeanQbe.Claims.Core.WasmSfi.decodeAndLowerWasm_semScc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.WasmSfi.decodeAndLowerWasm_semScc
/--
info: 'LeanQbe.Claims.Core.WasmSfi.wasm_status0_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Core.WasmSfi.wasm_status0_witness
/--
info: 'LeanQbe.Claims.Core.WasmSfi.wasm_status1_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Core.WasmSfi.wasm_status1_witness
end LeanQbe.Claims.Core.WasmSfi
