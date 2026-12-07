module

public import Kraken.OmniSemantics
public import Kraken.Layout
public import Kraken.Mem
public import Kraken.Separation
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Target
public import LeanQbe.T.LinkLfp
public import LeanQbe.T.Xcap.Bridge

/-!
# Core Machine Model, Separation Logic, ABI & Linking (`LeanQbe/Claims/Core/MachineModel.lean`)

## Plain-English Claim
Arch-neutral `KeyDefinitions` and foundational bridges shared by every `LeanQbe/Claims/` module:
1. **Omnisemantic termination (`Eventually`)**: Unfolding (`Eventually_iff`) and inductive
   least-fixed-point minimality (`Eventually_least`), guaranteeing total all-paths termination
   (no divergence, traps, or partial-correctness loopholes).
2. **Executable layout (`Kraken.Layout`)**: Directive sizing (`Layout.size`) and address assignment
   (`Layout.apply`) over abstract instruction/constant directives.
3. **64-bit separation-logic memory (`Mem 64`)**: `Mem`, `⋆`, `=⋆`, `emp`, `List.At`, `bytes`,
   `region`, `cell64`, and `cell` restated via `rfl` / `Iff.rfl`.
4. **Target ABI & `FnSpec` contract**: `AbiGprHolds` (**explicitly documenting 64-bit
   zero-extension** of sub-64-bit `.bits n` / `.bool` arguments and returns), `Machine.AbiHolds`,
   `Target.ArgsIn`, `Target.RetsIn`, `Target.Restored`, `Target.Entry`, `Target.Exit`, and
   `Target.FnSpec`.
5. **Cyclic SCC static-bound linking (`link_scc_static`)**: Hypothesis-free Kleene-approximant
   machine soundness (`LeanQbe/T/LinkLfp.lean`) with linear stack bound `baseBound + d * stepBound`.
6. **XCAP termination-preserving characterization (`fnSpec_iff_forall_targetSafe_cptr`)**: Exact
   bi-directional equivalence between `Target.FnSpec` and XCAP `TargetSafe` / `TargetClosed`
   code-pointer specs (`LeanQbe/T/Xcap/Bridge.lean`).

## Trusted Definitions (TCB)
* `Eventually`, `Kraken.Directive`, `Kraken.Layout`, `Mem`, `Std.ExtHashMap.sep` (`⋆`), `emp`,
  `List.At`, `bytes`, `region`, `cell64`, `AbiGprHolds`, `Target.ArgsIn`, `Target.RetsIn`,
  `Target.Restored`, `Target.FnSpec` (all restated inline in `section KeyDefinitions` below).
* Arch-specific `Host`, `step1`, and `Effects.All` (faults = `False`, `undefined` = `∀`,
  access checks = no-ops) live in `LeanQbe/Claims/X64/Machine.lean` and
  `LeanQbe/Claims/Arm64/Machine.lean` to maintain strict Core ISA isolation.

## Explicit Non-Claims / Known Gaps
* **Arch-neutral abstraction**: Governs abstract `Kraken.Layout` and `Target.mach.step` rather
  than concrete x86-64 / AArch64 instruction decoding or byte-fetching (`stepB`).
* **Sub-64-bit ABI zero-extension**: `AbiGprHolds` requires `.bits n` (`n ≤ 64`) and `.bool`
  values in ABI GPRs to be 64-bit zero-extended (`regVal = v.setWidth 64`), stronger than raw
  SysV / AAPCS64 C ABI rules for callers.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.MachineModel

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.LinkScc
open LeanQbe.T.Xcap

public section

section KeyDefinitions

/-! ### 1. Inductive Total-Correctness Modality (`Eventually`) -/

/-- One-step unfolding of `Eventually`: either `post s` holds now, or there is a step predicate
`mid_p` satisfied by `trans s mid_p` from which every successor reaches `post`. -/
theorem Eventually_iff {State : Type} (trans : State → (State → Prop) → Prop)
    (post : State → Prop) (s : State) :
    Eventually trans post s ↔
      post s ∨ ∃ mid_p, trans s mid_p ∧ ∀ mid, mid_p mid → Eventually trans post mid := by
  constructor
  · intro h
    cases h with
    | done _ hp => exact Or.inl hp
    | step _ mid_p ht hcont => exact Or.inr ⟨mid_p, ht, hcont⟩
  · rintro (hp | ⟨mid_p, ht, hcont⟩)
    · exact .done s hp
    · exact .step s mid_p ht hcont

/-- Inductive minimality (least fixed point) of `Eventually`: any predicate `P` closed under
`post` and backward `trans` steps contains `Eventually trans post`. -/
theorem Eventually_least {State : Type} (trans : State → (State → Prop) → Prop)
    (post P : State → Prop)
    (hdone : ∀ s, post s → P s)
    (hstep : ∀ s mid_p, trans s mid_p → (∀ mid, mid_p mid → P mid) → P s) :
    ∀ s, Eventually trans post s → P s := by
  intro s h
  induction h with
  | done _ hp => exact hdone _ hp
  | step _ _ ht _ ih => exact hstep _ _ ht ih

/-! ### 2. Abstract Executable Layout (`Kraken.Layout`) -/

/-- Directive byte-size rule for `Kraken.Layout`: instructions take `l.instrSize idx` (`> 0`),
labels take `0`, byte arrays take `arr.size`, and symbolic words take `bytes`. -/
theorem Layout.size_instr_def {I C : Type} {p : Kraken.Program I C} [l : Kraken.Layout p]
    {ins : I} {idx : Nat} (h : p[idx]? = some (.instr ins)) :
    l.size idx = l.instrSize idx := by
  unfold Kraken.Layout.size; rw [h]

theorem Layout.size_label_def {I C : Type} {p : Kraken.Program I C} [l : Kraken.Layout p]
    {lbl : Label} {idx : Nat} (h : p[idx]? = some (.label lbl)) :
    l.size idx = 0 := by
  unfold Kraken.Layout.size; rw [h]

theorem Layout.size_byteArray_def {I C : Type} {p : Kraken.Program I C} [l : Kraken.Layout p]
    {arr : ByteArray} {idx : Nat} (h : p[idx]? = some (.byteArray arr)) :
    l.size idx = arr.size := by
  unfold Kraken.Layout.size; rw [h]

theorem Layout.size_word_def {I C : Type} {p : Kraken.Program I C} [l : Kraken.Layout p]
    {n : Nat} {c : C} {idx : Nat} (h : p[idx]? = some (.word n c)) :
    l.size idx = n := by
  unfold Kraken.Layout.size; rw [h]

/-- `Layout.apply` pairs each directive with its layout size starting at `l.start`. -/
theorem Layout.apply_def {I C : Type} (prog : Kraken.Program I C) (l : Kraken.Layout prog) :
    l.apply prog =
      { startAddr := l.start
        program := prog.mapIdx fun idx d => { directive := d, size := l.size idx } } := rfl

/-! ### 3. Separation-Logic Byte Memory (`Mem 64`) -/

/-- `Mem w` is an extensional finite partial map from `BitVec w` addresses to `UInt8` bytes. -/
theorem Mem_def (w : Nat) : Mem w = Std.ExtHashMap (BitVec w) UInt8 := rfl

/-- Notation `m =⋆ P` is predicate application `P m`. -/
theorem mem_holds_def (m : Mem 64) (P : Mem 64 → Prop) : (m =⋆ P) ↔ P m := Iff.rfl

/-- Separating conjunction `P ⋆ Q` splits `m` into disjoint (`a.inter b = ∅`) sub-heaps `a`, `b`
whose union is `m`. -/
theorem sep_def (P Q : Mem 64 → Prop) (m : Mem 64) :
    (P ⋆ Q) m ↔ ∃ a b : Mem 64, a.union b = m ∧ a.inter b = ∅ ∧ P a ∧ Q b := sep_iff

/-- Empty heap predicate `emp m` holds iff `m = ∅`. -/
theorem emp_def (m : Mem 64) : emp m ↔ m = ∅ := emp_iff

/-- Concrete byte slice `bytes a bs`: exact heap `bs.At a` storing `bs[i]` at `a + i`. -/
theorem bytes_def (a : BitVec 64) (bs : List UInt8) (m : Mem 64) :
    bytes a bs m ↔ bs.At a = m := Iff.rfl

/-- Uninitialized / arbitrary byte region `region a n`: `n` mapped bytes starting at `a`. -/
theorem region_def (a : BitVec 64) (n : Nat) (m : Mem 64) :
    region a n m ↔ ∃ bs : List UInt8, bs.length = n ∧ m = bs.At a := Iff.rfl

/-- Little-endian 64-bit word cell `cell64 a v`: 8 bytes `Int.toBytes 8 v.toInt` at `a`. -/
theorem cell64_def (a v : BitVec 64) (m : Mem 64) :
    cell64 a v m ↔ (Int.toBytes 8 v.toInt).At a = m := Iff.rfl

/-- Typed value cell `cell a v`: `t.bytes` little-endian bytes of `toBits t v` at `a`. -/
theorem cell_def {t : Ty} (a : BitVec 64) (v : Val t) (m : Mem 64) :
    cell a v m ↔
      (Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt).At a = m := Iff.rfl

/-! ### 4. Calling Convention (`AbiGprHolds`, `ArgsIn`, `RetsIn`, `Restored`) -/

/-- Sub-64-bit ABI GPR convention for `.bool`: **64-bit zero-extended** (`0#64` or `1#64`). -/
theorem AbiGprHolds_bool_def (regVal : BitVec 64) (b : Bool) :
    AbiGprHolds regVal .bool b ↔ regVal = BitVec.ofNat 64 b.toNat := Iff.rfl

/-- Sub-64-bit ABI GPR convention for `.bits n`: `n ≤ 64` and **64-bit zero-extended**
(`regVal = v.setWidth 64`, not merely matching the low `n` bits). -/
theorem AbiGprHolds_bits_def (regVal : BitVec 64) (n : Nat) (v : BitVec n) :
    AbiGprHolds regVal (.bits n) v ↔ n ≤ 64 ∧ regVal = v.setWidth 64 := Iff.rfl

/-- `Machine.AbiHolds` maps `.gpr` locations to `AbiGprHolds` and `.vec` locations to `VecHolds`. -/
theorem Machine.AbiHolds_gpr_def {R V C D : Type} (M : Machine R V C D) (s : M.MData)
    (t : Ty) (r : R) (v : Val t) :
    M.AbiHolds s t (.gpr r) v ↔ AbiGprHolds (M.getGpr s r) t v := Iff.rfl

theorem Machine.AbiHolds_vec_def {R V C D : Type} (M : Machine R V C D) (s : M.MData)
    (t : Ty) (vr : V) (v : Val t) :
    M.AbiHolds s t (.vec vr) v ↔ VecHolds (M.getVec s vr) t v := Iff.rfl

/-- Incoming ABI arguments `T.ArgsIn args s`: `T.toIsa.assignArgs as` succeeds with locations
`locs` each satisfying `T.mach.AbiHolds s` (including 64-bit zero-ext for sub-64-bit GPRs). -/
theorem Target.ArgsIn_def (T : Target) {as : List Ty} (args : Tup Val as) (s : T.mach.MData) :
    T.ArgsIn args s ↔
      ∃ locs, T.toIsa.assignArgs as = some locs ∧ TRel (T.mach.AbiHolds s) locs args := Iff.rfl

/-- Outgoing ABI return values `T.RetsIn rets s`: `T.toIsa.assignRets bs` succeeds with locations
`locs` each satisfying `T.mach.AbiHolds s` (including 64-bit zero-ext for sub-64-bit GPRs). -/
theorem Target.RetsIn_def (T : Target) {bs : List Ty} (rets : Tup Val bs) (s : T.mach.MData) :
    T.RetsIn rets s ↔
      ∃ locs, T.toIsa.assignRets bs = some locs ∧ TRel (T.mach.AbiHolds s) locs rets := Iff.rfl

/-- Callee-saved GPR preservation and stack-pointer restoration (`sp' = sp + raBytes`). -/
theorem Target.Restored_def (T : Target) (s s' : T.mach.MData) :
    T.Restored s s' ↔
      (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s' r = T.mach.getGpr s r) ∧
        T.mach.getGpr s' T.frame.sp =
          T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes := Iff.rfl

end KeyDefinitions

/-! ## Foundational Linking & XCAP Bridge Theorems -/

/-- Hypothesis-free cyclic SCC static-bound linking (`LeanQbe/T/LinkLfp.lean`): every function in
a compiled cyclic SCC satisfies `T.FnSpec` for the `d`-step Kleene approximant
`Env.unfoldRecAt mod Γext d` at linear stack bound `M.baseBound + d * M.stepBound`. -/
theorem link_scc_static {T : Target} [PostPairOk T] {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel : Nat}
    {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host)
    (Γext : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1
        (legalEnv lt (Env.restrict Γext (mod.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2)
        p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined h g) :
    ∀ d ≤ fuel, ∀ f ∈ mod.fns, T.Defined h f.name ∧
      T.FnSpec h f.name
        (legalEnv lt (Env.onlyFn f (Env.unfoldRecAt mod Γext d)) f.name
          (lt.legalSig f.as) (lt.legalSig f.rs))
        (M.baseBound + d * M.stepBound) nX :=
  LeanQbe.T.link_scc_static M mod hfs h Γext k₀ hc hu hcyc hwf hsupp hext hext_uniq hexits

/-- `ModuleSccOk` corollary of `link_scc_static` (`LeanQbe/T/LinkLfp.lean`). -/
theorem link_scc_static_of_scc {ι : Type} {idx : RecIdx ι} {T : Target} [PostPairOk T]
    {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel : Nat}
    {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host)
    (Γrec : ι → Env) (Γext : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hcyc : checkCyclic mod = true)
    (hM : ModuleSccOk idx Γrec Γext true mod)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1
        (legalEnv lt (Env.restrict Γext (mod.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2)
        p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined h g)
    {i : ι} (hi : idx.depth i ≤ fuel) {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧
      T.FnSpec h f.name
        (legalEnv lt (Env.onlyFn f (Γrec i)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (M.baseBound + idx.depth i * M.stepBound) nX :=
  LeanQbe.T.link_scc_static_of_scc M mod hfs h Γrec Γext k₀ hc hu hcyc hM hsupp
    hext hext_uniq hexits hi hf

/-- Exact termination-preserving bi-directional characterization of `Target.FnSpec` via XCAP
`TargetSafe` code-pointer specifications (`LeanQbe/T/Xcap/Bridge.lean`). -/
theorem fnSpec_iff_forall_targetSafe_cptr {T : Target} (C : AddrCodec T) {host : T.mach.Host}
    {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    T.FnSpec host sym spec n nX ↔
      ∀ (H : T.mach.State → Prop),
        cptr (TargetSafe T C host H) (C.toBits (T.mach.labelAddr host sym))
          (targetCallPre T C host spec n nX (TargetSafe T C host H)) :=
  LeanQbe.T.Xcap.fnSpec_iff_forall_targetSafe_cptr C

/-- Exact `TargetClosed`-polymorphic XCAP characterization of `Target.FnSpec`. -/
theorem fnSpec_iff_forall_targetClosed_cptr {T : Target} (C : AddrCodec T) {host : T.mach.Host}
    {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    T.FnSpec host sym spec n nX ↔
      ∀ (Ψ : CodeSpec T.mach.MData) (H : T.mach.State → Prop),
        TargetClosed T C host Ψ H →
        cptr Ψ (C.toBits (T.mach.labelAddr host sym)) (targetCallPre T C host spec n nX Ψ) :=
  LeanQbe.T.Xcap.fnSpec_iff_forall_targetClosed_cptr C

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/-- info: 'LeanQbe.Claims.Core.MachineModel.Eventually_iff' does not depend on any axioms -/
#guard_msgs in #print axioms LeanQbe.Claims.Core.MachineModel.Eventually_iff

/-- info: 'LeanQbe.Claims.Core.MachineModel.Eventually_least' does not depend on any axioms -/
#guard_msgs in #print axioms LeanQbe.Claims.Core.MachineModel.Eventually_least

/--
info: 'LeanQbe.Claims.Core.MachineModel.AbiGprHolds_bits_def' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.MachineModel.AbiGprHolds_bits_def

/--
info: 'LeanQbe.Claims.Core.MachineModel.Target.ArgsIn_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.MachineModel.Target.ArgsIn_def

/--
info: 'LeanQbe.Claims.Core.MachineModel.link_scc_static' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.MachineModel.link_scc_static

/--
info: 'LeanQbe.Claims.Core.MachineModel.link_scc_static_of_scc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.MachineModel.link_scc_static_of_scc

/--
info: 'LeanQbe.Claims.Core.MachineModel.fnSpec_iff_forall_targetSafe_cptr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.MachineModel.fnSpec_iff_forall_targetSafe_cptr

/--
info: 'LeanQbe.Claims.Core.MachineModel.fnSpec_iff_forall_targetClosed_cptr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.MachineModel.fnSpec_iff_forall_targetClosed_cptr

end LeanQbe.Claims.Core.MachineModel
