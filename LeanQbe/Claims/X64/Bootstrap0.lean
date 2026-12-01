module

public import LeanQbe.T.Bootstrap0.Mod0
public import LeanQbe.T.Bootstrap0.Cert

/-!
# Stage-0 Baseline Compiler Syntactic Certs (`LeanQbe/Claims/X64/Bootstrap0.lean`)

**Assurance Level:** **L0 (`compilation_only`)** — syntactic well-formedness, acyclicity, and stack
bounds ONLY (`0` WP, `ModuleOk`, `FnSpec`, or `Eventually` proofs for compiler functions).

## Plain-English Claim
Stage-A kernel checks for `leanqbe0Mod0` (`124`-function extracted separate baseline compiler
`leanqbe0Compile`, NOT WS1 `compileModule`) and its closed link onto `rtC0CoreCert` (`80`-function
C0 runtime = `204` functions total, `0` externs, exit `["lcnf_panic"]`, `nX = 64`):
1. `leanqbe0Mod0_wf`, `leanqbe0Mod0_acyclic`, & `leanqbe0Mod0_legalSig`: All `124` functions of
   `leanqbe0Mod0` are structurally well-formed, acyclic, and signature-legal under `x64LegalTarget`.
2. `leanqbe0Cert_bounds_len`, `_bounds_le`, & `_bounds_le_max`: All `124` functions compile cleanly
   into a SysV x86-64 `LinkedCert` (`bounds ≤ 1152 ≤ 2048 B`) against `rtC0CoreAllExt` (`≤ 272 B`).
3. `leanqbe0LinkedMod_*` & `leanqbe0LinkedCert_*`: Appending `leanqbe0Cert` onto `rtC0CoreCert`
   yields a closed `204`-fn, `0`-extern `LinkedCert` with stack bounds `≤ 1152 ≤ 2048 B`.

## Trusted Definitions (TCB)
* Structural IR predicates & compiler cert (`Fn.Wf`, `Module.checkAcyclic`, `LegalSigAll`,
  `LinkedCert`, `leanqbe0Mod0`, `leanqbe0Cert`, `leanqbe0LinkedMod`, `leanqbe0LinkedCert`).

## Explicit Non-Claims / Known Gaps
* **Separate baseline compiler, `compilation_only` (L0)**: `leanqbe0Mod0` compiles `leanqbe0Compile`
  (NOT WS1 `compileModule`), with ZERO `ModuleOk`/`FnSpec`/`Eventually` proof for any of its `124`
  compiler functions; `rtC0Core` runtime `FnSpec`s live in `LcnfRuntime.lean`, NOT here.
* **Extraction boundary & separate Stage-B/C**: LCNF-to-IR lowering (`splice_lcnf_tflat!`) IS
  kernel-checked via `Eq.refl`/`t_kernel_rfl`, whereas Lean-to-LCNF extraction (`lcnf_of_lean!`)
  is out-of-kernel. Stage-B (`Sound0`, `bridge_leanqbe0Compile_fnSpec`) and differential Stage-C
  fixpoint checks (`Bootstrap0CleanTest`) are outside this file; no Arm64 Bootstrap0 cert exists.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Bootstrap0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Bootstrap0

public section

section KeyDefinitions

/-- PHOAS function well-formedness (`Fn.Wf`): relational soundness across instantiations. -/
public theorem Fn_Wf_def (f : Fn) : f.Wf ↔ Func.Wf f.body := Iff.rfl

/-- Signature legality (`LegalSigAll`): every function's signature is invariant under ABI
legalization (`x64LegalTarget.legalSig`). -/
public theorem LegalSigAll_def (fs : List Fn) :
    LegalSigAll x64LegalTarget fs ↔
      (∀ f ∈ fs, x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs) :=
  Iff.rfl

/-- Acyclicity checker (`Module.checkAcyclic`): unique symbol names plus strictly callees-first
module call/exit ordering (`checkFnsCallsOk`). -/
public theorem Module_checkAcyclic_def (M : Module) :
    M.checkAcyclic =
      (M.checkNamesNodup && Module.checkFnsCallsOk M.exits (M.externs.map Extern.sig) [] M.fns) :=
  rfl

/-- Closed/open `LinkedCert` stack-bound length witness (`cert.bounds.length = mod.fns.length`). -/
public theorem LinkedCert_bounds_len_eq {mod : Module} {ext : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod ext exits nX maxBound) :
    cert.bounds.length = mod.fns.length :=
  cert.bounds_length

/-- Every per-function stack bound recorded in `LinkedCert` satisfies `cert.bound f ≤ maxBound`. -/
public theorem LinkedCert_bound_le_max_def {mod : Module} {ext : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod ext exits nX maxBound)
    (f : Sym) : cert.bound f ≤ maxBound :=
  cert.bound_le_max f

end KeyDefinitions

/-- All `124` functions in `leanqbe0Mod0` satisfy PHOAS `Fn.Wf`. -/
theorem leanqbe0Mod0_wf : ∀ f ∈ leanqbe0Mod0.fns, f.Wf :=
  LeanQbe.T.Bootstrap0.leanqbe0Mod0_wf

/-- Call graph of `leanqbe0Mod0` (`124` functions) is strictly acyclic. -/
theorem leanqbe0Mod0_acyclic : leanqbe0Mod0.checkAcyclic = true :=
  LeanQbe.T.Bootstrap0.leanqbe0Mod0_acyclic

/-- All `124` functions in `leanqbe0Mod0` satisfy `x64LegalTarget.legalSig`. -/
theorem leanqbe0Mod0_legalSig : LegalSigAll x64LegalTarget leanqbe0Mod0.fns :=
  LeanQbe.T.Bootstrap0.leanqbe0Mod0_legalSig

/-- Kernel check that `leanqbe0Cert` records stack bounds for all `124` compiler functions. -/
theorem leanqbe0Cert_bounds_len : leanqbe0Cert.bounds.length = 124 :=
  LeanQbe.T.Bootstrap0.leanqbe0Cert_bounds_len

/-- Kernel check that all stack bounds in `leanqbe0Cert` are `≤ 2048` bytes. -/
theorem leanqbe0Cert_bounds_le : leanqbe0Cert.bounds.all (fun p => Nat.ble p.2 2048) = true :=
  LeanQbe.T.Bootstrap0.leanqbe0Cert_bounds_le

/-- Kernel check that all stack bounds in `leanqbe0Cert` are `≤ 1152` bytes. -/
theorem leanqbe0Cert_bounds_le_max :
    leanqbe0Cert.bounds.all (fun p => Nat.ble p.2 1152) = true :=
  LeanQbe.T.Bootstrap0.leanqbe0Cert_bounds_le_max

/-- All `204` functions in `leanqbe0LinkedMod` (`80` runtime + `124` compiler) satisfy `Fn.Wf`. -/
theorem leanqbe0LinkedMod_wf : ∀ f ∈ leanqbe0LinkedMod.fns, f.Wf :=
  LeanQbe.T.Bootstrap0.leanqbe0LinkedMod_wf

/-- Call graph of `leanqbe0LinkedMod` (`204` functions) is strictly acyclic. -/
theorem leanqbe0LinkedMod_acyclic : leanqbe0LinkedMod.checkAcyclic = true :=
  LeanQbe.T.Bootstrap0.leanqbe0LinkedMod_acyclic

/-- All `204` functions in `leanqbe0LinkedMod` satisfy `x64LegalTarget.legalSig`. -/
theorem leanqbe0LinkedMod_legalSig : LegalSigAll x64LegalTarget leanqbe0LinkedMod.fns :=
  LeanQbe.T.Bootstrap0.leanqbe0LinkedMod_legalSig

/-- Kernel check that `leanqbe0LinkedCert` records stack bounds for all `204` linked functions. -/
theorem leanqbe0LinkedCert_bounds_len : leanqbe0LinkedCert.bounds.length = 204 :=
  LeanQbe.T.Bootstrap0.leanqbe0LinkedCert_bounds_len

/-- Kernel check that all stack bounds in `leanqbe0LinkedCert` are `≤ 2048` bytes. -/
theorem leanqbe0LinkedCert_bounds_le :
    leanqbe0LinkedCert.bounds.all (fun p => Nat.ble p.2 2048) = true :=
  LeanQbe.T.Bootstrap0.leanqbe0LinkedCert_bounds_le

/-- Kernel check that all stack bounds in `leanqbe0LinkedCert` are `≤ 1152` bytes. -/
theorem leanqbe0LinkedCert_bounds_le_max :
    leanqbe0LinkedCert.bounds.all (fun p => Nat.ble p.2 1152) = true :=
  LeanQbe.T.Bootstrap0.leanqbe0LinkedCert_bounds_le_max

end

/-- info: 'LeanQbe.Claims.X64.Bootstrap0.Fn_Wf_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.Fn_Wf_def
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.LegalSigAll_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.LegalSigAll_def
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.Module_checkAcyclic_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.Module_checkAcyclic_def
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.LinkedCert_bounds_len_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.LinkedCert_bounds_len_eq
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.LinkedCert_bound_le_max_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.LinkedCert_bound_le_max_def
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0Mod0_wf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0Mod0_wf
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0Mod0_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0Mod0_acyclic
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0Mod0_legalSig' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0Mod0_legalSig
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0Cert_bounds_len' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0Cert_bounds_len
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0Cert_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0Cert_bounds_le
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0Cert_bounds_le_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0Cert_bounds_le_max
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedMod_wf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedMod_wf
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedMod_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedMod_acyclic
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedMod_legalSig' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedMod_legalSig
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedCert_bounds_len' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedCert_bounds_len
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedCert_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedCert_bounds_le
/-- info: 'LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedCert_bounds_le_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Bootstrap0.leanqbe0LinkedCert_bounds_le_max

end LeanQbe.Claims.X64.Bootstrap0
