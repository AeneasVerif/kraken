module

public import LeanQbe.T.LeanLCNF.Sem.Perceus
public import LeanQbe.T.LeanLCNF.Sem.LowerSound4
public import LeanQbe.T.LeanLCNF.LcnfC0FullProof

/-!
# Lean LCNF Pipeline & Runtime Soundness (`LeanQbe/Claims/Core/Lcnf.lean`)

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
* Pure/heap specs (`PModuleOk`, `HModuleOk`, `HEnv.RetTyped`, `hOfP`, `liftEnv`, `RcCheck`).
* Lowering and runtime linking (`lowerModule`, `linkLcnfWithRtC0`, `linkRtC0Env`, `rtC0CoreEnv`).

## Explicit Non-Claims / Known Gaps (at `03105688`)
* **First-order, non-self-looping fragment**: `lowerModule_moduleOk` requires
  `m.inFirstOrderFragment = true` and `hasSelfTail ... = false` (higher-order PAP/closure calls
  and general self/mutual recursion use separate theorems or remain outside this contract).
* **Out-of-kernel meta extraction**: `lcnf_of_lean!` translates Lean 4 kernel terms into `LcModule`
  outside the Lean kernel and is checked by differential testing rather than a kernel proof.
* **External float primitives**: `3` of the `38` `Lower.rtCalls` entries (`lcnf_float_bin`,
  `lcnf_float_un`, `lcnf_float_of_sci`) are external to `rtC0CoreMod` (`80` functions) and remain
  trusted specifications when linking float-using LCNF programs.
* Concrete x86-64/AArch64 target certificates (`lean_fn_compiled_*` / `LcnfE2ECert*`) live outside
  `Claims/Core/`. Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Lcnf

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

public section

/-- Perceus RC pass soundness: `RcCheck` refines pure `PModuleOk` to heap `HModuleOk`. -/
theorem perceus_sound {m : LcModule} {Δp : PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpure : PModuleOk Δp m) :
    HModuleOk (hOfP m Δp) m :=
  LeanQbe.T.LeanLCNF.Sem.perceus_sound hrc hmwf hpure

/-- First-order LCNF lowering + runtime linking produces a `ModuleOk` typed IR module. -/
theorem lowerModule_moduleOk {m : LcModule} {progTfs : List Frontend.C0.TFlatFn} {Δ : HEnv}
    (hfrag : m.inFirstOrderFragment = true) (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hret : HEnv.RetTyped m Δ) (hmOk : HModuleOk Δ m)
    (hnoLoop : ∀ d ∈ m.decls, hasSelfTail d.name d.params.length d.body = false) :
    ModuleOk (linkRtC0Env (liftEnv m Δ)) (linkLcnfWithRtC0 progTfs) :=
  LeanQbe.T.LeanLCNF.Sem.lowerModule_moduleOk hfrag hlow hacyc hret hmOk hnoLoop

/-- All `80` functions of the core LCNF C0 runtime satisfy `ModuleOk`. -/
theorem rtC0CoreMod_moduleOk : ModuleOk rtC0CoreEnv rtC0CoreMod :=
  LeanQbe.T.LeanLCNF.rtC0CoreMod_moduleOk

end

/-- Sanity checks on `rtC0CoreMod` dimensions (`80` functions, `0` externs, panic exit). -/
example : rtC0CoreMod.fns.length = 80 := rtC0CoreFns_length
example : rtC0CoreMod.externs = [] := rtC0CoreMod_externs_nil
example : rtC0CoreMod.exits = ["lcnf_panic"] := rtC0CoreMod_exits_eq

#print axioms LeanQbe.Claims.Core.Lcnf.perceus_sound
#print axioms LeanQbe.Claims.Core.Lcnf.lowerModule_moduleOk
#print axioms LeanQbe.Claims.Core.Lcnf.rtC0CoreMod_moduleOk

end LeanQbe.Claims.Core.Lcnf
