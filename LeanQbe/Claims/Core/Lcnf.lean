module

public import LeanQbe.T.LeanLCNF.Sem.Perceus
public import LeanQbe.T.LeanLCNF.Sem.LowerSound4
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-!
# Lean LCNF Pipeline & Runtime Soundness (`LeanQbe/Claims/Core/Lcnf.lean`)

**Assurance Level:** **QBE** (uncomposed IR/LCNF pipeline halves: `RcCheck` checker soundness,
first-order lowering `ModuleOk`, and `80`-function C0 runtime `ModuleOk`).

## Plain-English Claim
1. `perceus_sound`: Perceus reference-counting verification (`RcCheck m = true`,
   `perceusModWf m = true`) lifts pure functional correctness (`PModuleOk Δp m`) into heap
   correctness (`HModuleOk (hOfP m Δp) m`) on linear/RC-managed values.
2. `lowerModule_moduleOk`: For any acyclic, non-self-looping first-order LCNF module
   (`m.inFirstOrderFragment = true`), lowering via `lowerModule m = .ok progTfs` and linking with
   the verified C0 runtime produces a `ModuleOk` typed IR module preserving `liftEnv m Δ`.
3. `rtC0CoreMod_moduleOk`: The `80`-function core C0 runtime `rtC0CoreMod` (`35/38` `Lower.rtCalls`,
   `0` externs, `exits = ["lcnf_panic"]`) satisfies `ModuleOk rtC0CoreEnv rtC0CoreMod`.

## Trusted Definitions (TCB)
* LCNF AST and fragment predicates (`LcModule`, `inFirstOrderFragment`, `hasSelfTail`).
* Pure/heap specs (`PModuleOk`, `HModuleOk`, `HEnv.RetTyped`, `hOfP`, `liftEnv`, `linkRtC0Env`,
  `ModuleOk`, restated inline in `section KeyDefinitions` via kernel-checked equivalences).
* Lowering and runtime linking (`lowerModule`, `linkLcnfWithRtC0`, `rtC0CoreEnv`).

## Explicit Non-Claims / Known Gaps
* **Uncomposed IR halves & fragment restrictions**: `perceus_sound` checks Lean's own RC
  annotations (`RcCheck` with `HandlesRcSound` `≤` monotonicity, not an RC insertion pass or
  leak-freedom proof). `inFirstOrderFragment` excludes `reset`/`reuse`/`isShared`/`oset`, and
  `lowerModule_moduleOk` requires `hasSelfTail ... = false`; composed end-to-end theorems
  (`lean_fn_compiled_*` in `LeanLCNF/Sem/E2E.lean`) and target certificates (`LcnfRuntime.lean`)
  live outside `Claims/Core/`.
* **Out-of-kernel meta extraction & float externs**: `lcnf_of_lean!` translates Lean 4 kernel
  terms into `LcModule` outside the Lean kernel. Three float runtime ops (`lcnf_float_bin`,
  `lcnf_float_un`, `lcnf_float_of_sci`) remain external to `rtC0CoreMod`.
* **Non-vacuity**: Only `rtC0CoreMod` dimension checks (`example`) appear here (0 runtime runs).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Lcnf

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

public section

section KeyDefinitions

/-- Tier-P (pure, RC-erased) module correctness: every declaration `d ∈ m.decls` satisfies its
pure weakest precondition `PWp` under `Δ`. -/
theorem PModuleOk_def (Δ : PEnv) (m : LcModule) :
    PModuleOk Δ m ↔
      ∀ d ∈ m.decls, ∀ as Q X,
        as.length = d.params.length → Δ d.name as Q X →
        PWp (modArityOf m) Δ PJEnv.empty (PValEnv.empty.bindAll d.params as) Q X d.body :=
  Iff.rfl

/-- Tier-H (heap / RC) module correctness: every declaration `d ∈ m.decls` satisfies `HWp` from
any well-formed runtime heap `HInv rt σ` and matching word arguments `paramsMatch d.params as`. -/
theorem HModuleOk_def (Δ : HEnv) (m : LcModule) :
    HModuleOk Δ m ↔
      ∀ d ∈ m.decls, ∀ rt as σ Q X,
        HInv rt σ → paramsMatch d.params as → Δ d.name as σ Q X →
        HWp Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ :=
  Iff.rfl

/-- Return-type discipline for Tier-H contracts: every `Δ d.name` is monotone and only calls its
normal postcondition on words matching `d.retTy.toTTy`. -/
theorem HEnv.RetTyped_def (m : LcModule) (Δ : HEnv) :
    HEnv.RetTyped m Δ ↔
      ∀ d ∈ m.decls, ∀ as σ (Q₁ Q₂ : HPost) (X₁ X₂ : HXPost),
        (∀ r σ', r.1 = d.retTy.toTTy → Q₁ r σ' → Q₂ r σ') →
        (∀ c σ', X₁ c σ' → X₂ c σ') →
        Δ d.name as σ Q₁ X₁ → Δ d.name as σ Q₂ X₂ := Iff.rfl

/-- Perceus lifting `hOfP m Δp`: interprets pure `Δp` on heap `σ` satisfying `RcInv` and
resource invariants (`PResOk`, `ResStateInv`), requiring heap cleanliness, representation
(`ValRep`), RC soundness (`HandlesRcSound`), and frame preservation (`CallPreserve`) on exit. -/
theorem hOfP_def (m : LcModule) (Δp : PEnv) (fn : String) (as : List Word) (σ : HState)
    (Q : HPost) (X : HXPost) :
    hOfP m Δp fn as σ Q X ↔
      ∃ (rt : BitVec 64) (d : LcDecl) (Δr : PResEnv) (pvs : List PVal)
        (extH ghostH : List (BitVec 64)) (rem₀ wr₀ rcr₀ : Nat)
        (Qp : PPost) (Xp : PXPost) (Pr : PResPost) (Er : PResXPost),
        d ∈ m.decls ∧ d.name = fn ∧
        PResOk Δr m ∧
        RcInv rt (entryRcFrame d pvs as extH ghostH) σ ∧
        HandlesInHeap (extH ++ ghostH) σ.objs ∧
        ResStateInv σ rem₀ wr₀ rcr₀ ∧
        pvs.length = d.params.length ∧
        Δp fn pvs Qp Xp ∧
        Δr fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
        (∀ r rw σ' rem' wr' rcr',
          Qp r → Pr r rem' wr' rcr' →
          HeapClean rt σ' →
          ResStateInv σ' rem' wr' rcr' →
          ValRep d.retTy r rw σ'.objs →
          (¬d.retTy.isScalar → ¬d.retTy.needsRc →
            ∃ bv, rw = Word.i64 bv ∧ (bv &&& 1#64) ≠ 0#64) →
          HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
          CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' →
          Q rw σ') ∧
        (∀ c rem' wr' rcr' σ', Xp c → Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ') :=
  Iff.rfl

/-- Lift a single Tier-H contract `S` to a QBE IR `Spec`, wrapping `(σ.mem rt ⋆ R)` around
register (`0..4`) + spilled (`5..`) arguments and routing panics to `X "lcnf_panic"`. -/
theorem liftDeclSpec_def (S : HSpec) (params : List LcParam) (retTy : LcTy)
    (args : Tup Val (i64 :: (params.map (·.ty.toTTy)).take regArgs)) (m : Mem 64)
    (Q : Post [retTy.toTTy]) (X : XPost) :
    liftDeclSpec S params retTy args m Q X ↔
      let spilled := (params.map (·.ty.toTTy)).drop regArgs
      ∃ (σ : HState) (R : Mem 64 → Prop),
        spilled.length ≤ σ.st.extraArgs.length ∧
        HInv args.1 σ ∧ (σ.mem args.1 ⋆ R) m ∧
        S (wordsOfTup args.2 ++ spilledWords σ.st.extraArgs spilled) σ
          (fun r σ' =>
            ∃ h : r.1 = retTy.toTTy,
              ∀ m', HInv args.1 σ' → (σ'.mem args.1 ⋆ R) m' → Q (h ▸ r.2, ()) m')
          (fun c σ' =>
            ∀ m', (σ'.mem args.1 ⋆ R) m' → X "lcnf_panic" [i64, i64] (args.1, c, ()) m') :=
  Iff.rfl

/-- Lift a Tier-H module environment `Δ` into QBE IR `Env` by mangling `d.name` and applying
`liftDeclSpec (Δ d.name) d.params d.retTy`. -/
theorem liftEnv_def (m : LcModule) (Δ : HEnv) (sym : Sym) (as rs : List Ty)
    (xs : Tup Val as) (mem : Mem 64) (Q : Post rs) (X : XPost) :
    liftEnv m Δ sym as rs xs mem Q X ↔
      ∃ d ∈ m.decls,
        mangleLc d.name = sym ∧
        ∃ (ha : (i64 :: (d.params.map (·.ty.toTTy)).take regArgs) = as)
          (hr : [d.retTy.toTTy] = rs),
          liftDeclSpec (Δ d.name) d.params d.retTy (ha ▸ xs) mem (hr ▸ Q) X := Iff.rfl

/-- Linked runtime+program IR environment: dispatches `rtCoreFnNames` to `rtC0CoreEnv` and all
other symbols to `progEnv`. -/
theorem linkRtC0Env_def (progEnv : Env) (nm : Sym) (as rs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    linkRtC0Env progEnv nm as rs xs m Q X ↔
      (if nm ∈ rtCoreFnNames then rtC0CoreEnv nm as rs xs m Q X
       else progEnv nm as rs xs m Q X) := Iff.rfl

/-- Acyclic module soundness `ModuleOk Γ M`: unique names, and every `fn` is `Wf`, calls only
earlier functions or declared externs (`M.exits` for exits), and satisfies `Γ → Func.wp`. -/
theorem ModuleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔
      M.namesNodup ∧
      ∀ pre fn post, M.fns = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
          ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.nodup, h.fnsOk⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end KeyDefinitions

/-- Perceus RC pass soundness: `RcCheck` refines pure `PModuleOk` to heap `HModuleOk`
(see `PModuleOk_def`, `HModuleOk_def`, and `hOfP_def` above). -/
theorem perceus_sound {m : LcModule} {Δp : PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpure : PModuleOk Δp m) :
    HModuleOk (hOfP m Δp) m :=
  LeanQbe.T.LeanLCNF.Sem.perceus_sound hrc hmwf hpure

/-- First-order LCNF lowering + runtime linking produces a `ModuleOk` typed IR module
(see `ModuleOk_def`, `linkRtC0Env_def`, `liftEnv_def`, and `HEnv.RetTyped_def` above). -/
theorem lowerModule_moduleOk {m : LcModule} {progTfs : List Frontend.C0.TFlatFn} {Δ : HEnv}
    (hfrag : m.inFirstOrderFragment = true) (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hret : HEnv.RetTyped m Δ) (hmOk : HModuleOk Δ m)
    (hnoLoop : ∀ d ∈ m.decls, hasSelfTail d.name d.params.length d.body = false) :
    ModuleOk (linkRtC0Env (liftEnv m Δ)) (linkLcnfWithRtC0 progTfs) :=
  LeanQbe.T.LeanLCNF.Sem.lowerModule_moduleOk hfrag hlow hacyc hret hmOk hnoLoop

/-- All `80` functions of the core LCNF C0 runtime satisfy `ModuleOk` (`ModuleOk_def`). -/
theorem rtC0CoreMod_moduleOk : ModuleOk rtC0CoreEnv rtC0CoreMod :=
  LeanQbe.T.LeanLCNF.Runtime.Proofs.Full.rtC0CoreMod_moduleOk

end

/-- Sanity checks on `rtC0CoreMod` dimensions (`80` functions, `0` externs, panic exit). -/
example : rtC0CoreMod.fns.length = 80 := rtC0CoreFns_length
example : rtC0CoreMod.externs = [] := rtC0CoreMod_externs_nil
example : rtC0CoreMod.exits = ["lcnf_panic"] := rtC0CoreMod_exits_eq

/-- info: 'LeanQbe.Claims.Core.Lcnf.perceus_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Lcnf.perceus_sound
/-- info: 'LeanQbe.Claims.Core.Lcnf.lowerModule_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Lcnf.lowerModule_moduleOk
/-- info: 'LeanQbe.Claims.Core.Lcnf.rtC0CoreMod_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Lcnf.rtC0CoreMod_moduleOk

end LeanQbe.Claims.Core.Lcnf
