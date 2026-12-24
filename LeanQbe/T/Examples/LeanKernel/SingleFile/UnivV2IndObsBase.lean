/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Compiled Observation Base (`SingleFile/UnivV2IndObsBase`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) foundation for
`P4-IndObs-1`:

1. **Universal & Binary Postcondition Conjunction (`v2ObsEnvAll` / `v2ObsEnvConj`)**:
   - Proves `v2Obs_func_wpRoInd_all` for ANY well-formed `Func.wpRoInd` (including `.stackalloc`,
     `.roAddr`, `.fnAddr`, `.callTable`, `.callInd`, and `.group` mutual loops).
   - Lifts `v2ObsEnvAll` across `foldFnEnv` and `extendSemEnv`, proving `sfV2IndPreEnv_all`,
     `sfV2IndPreEnv_conj`, `sfV2IndPreEnv_canon_all`, and `sfV2IndPreEnv_canon_conj` directly on
     the compiled 31-function `sfV2IndPreEnv` over `sfCanonΓ2Plain`.
2. **Semantic Layer-1 Bridges**:
   - Pure `LkLevel` to `VLevel` zero/never-zero bridges (`lkLevel_isNeverZero_to_vLevel`,
     `lkLevel_isAlwaysZero_to_vLevel`) and recursor-name identity (`lkMkRecName_eq_vNameMkRec`).
   - Exact `sfV2IndPreEnv` lifting from `sfV2IndL1L2Base ro` into `sfCanonΓ2Plain` and direct
     `sfV2IndCanonΓ_has_ad_add_inductive_canon`.
3. **Honest Pure-`Prop` State Invariants (`V2IndObsEntryInv`, `V2IndObsSt0`, `V2IndObsSt1`,
   `V2IndObsSt2`)**:
   - Pure `Prop` definitions reusing `MR 159` `LkTwoZoneExtInv`/`sfSafeEnvInv`/`sfSafeTcInv`,
     `MR 123` multi-`(tc, v, lkenv)` `sfTcAll7CicIn` (`M = 0, fl = 128`), caller-side
     `NoQuotShadow` + `LkInductHookSafe` (from `lk_sf_v2_check_std3_decl`), and the explicit
     `hasLargeElim = false → isK = false` guard pending the 1-line `SimpleInductV2.lean:1569`
     C0 fix.
   - Includes a formal refutation lemma `v2IndHeaderObs_nil_forces_lpsOk` documenting why
     unguarded `v2IndHeaderObs` cannot carry a heap-representing `St0` without an entry invariant.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsBase: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp
open SingleFile.FullWpCanon SingleFile.FullWpL1Env2 SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp SingleFile.UnivArenaTotalSafetyWpBase
open SingleFile.UnivDeclStepTotalSafeBase SingleFile.UnivDeclStepTotalSafeEnvBase
open SingleFile.UnivAddDeclIndWpBase
open SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcFullCicBase
open SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3
open SingleFile.UnivTcFullCicCore2 SingleFile.UnivTcFullCicClose
open TypeChecker.Whnf TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundTop
open SingleFile.UnivV2SimpleIndExtractTop
open SingleFile.UnivV2SimpleIndSafeBase SingleFile.UnivV2SimpleIndSafeState
open SingleFile.UnivV2SimpleIndSafeSpecs SingleFile.UnivV2SimpleIndSafePos
open SingleFile.UnivV2SimpleIndSafeChecksBase
open SingleFile.UnivV2SimpleIndSafeTcAdapters SingleFile.UnivV2SimpleIndSafeChecks1
open SingleFile.UnivV2SimpleIndSafeAddIndBase SingleFile.UnivV2SimpleIndSafeTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LiveLevelsIn LiveFootprint BorrowStepH FreshOwnedH liveFootprint_reach liveFootprint_mono_on
   liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
  (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open Env.DeclCicBridge

/-! ## 1. Universal & Binary Postcondition Conjunction (`v2ObsEnvAll` / `v2ObsEnvConj`) -/

public section

/-- Postcondition monotonicity for an `Env`. -/
@[expose] def v2ObsEnvPostMono (Γ : Env) : Prop :=
  ∀ g as bs xs m Q₁ Q₂ X,
    (∀ r m', Q₁ r m' → Q₂ r m') →
    Γ g as bs xs m Q₁ X → Γ g as bs xs m Q₂ X

/-- Exit-postcondition monotonicity for an `Env`. -/
@[expose] def v2ObsEnvXMono (Γ : Env) : Prop :=
  ∀ g as bs xs m Q X₁ X₂,
    (∀ h cs ys m', X₁ h cs ys m' → X₂ h cs ys m') →
    Γ g as bs xs m Q X₁ → Γ g as bs xs m Q X₂

/-- Universal non-empty postcondition conjunction for an `Env`. -/
@[expose] def v2ObsEnvAll (Γ : Env) : Prop :=
  ∀ {ι : Type} [Nonempty ι] {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Qs : ι → Post bs} {X : XPost},
    (∀ i, Γ f as bs xs m (Qs i) X) →
    Γ f as bs xs m (fun r m' => ∀ i, Qs i r m') X

/-- Binary postcondition conjunction for an `Env`. -/
@[expose] def v2ObsEnvConj (Γ : Env) : Prop :=
  ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
    {Q₁ Q₂ : Post bs} {X : XPost},
    Γ f as bs xs m Q₁ X → Γ f as bs xs m Q₂ X →
    Γ f as bs xs m (fun r m' => Q₁ r m' ∧ Q₂ r m') X

/-- Postcondition and exit-postcondition monotonicity for a `CodeSpecEnv`. -/
@[expose] def v2ObsCodeSpecMono (Ψ : CodeSpecEnv) : Prop :=
  ∀ p as bs xs m Q₁ Q₂ X₁ X₂,
    Ψ p as bs xs m Q₁ X₁ →
    (∀ r m', Q₁ r m' → Q₂ r m') →
    (∀ g cs ys m', X₁ g cs ys m' → X₂ g cs ys m') →
    Ψ p as bs xs m Q₂ X₂

/-- Universal non-empty postcondition conjunction for a `CodeSpecEnv`. -/
@[expose] def v2ObsCodeSpecAll (Ψ : CodeSpecEnv) : Prop :=
  ∀ {ι : Type} [Nonempty ι] {p : BitVec 64} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Qs : ι → Post bs} {X : XPost},
    (∀ i, Ψ p as bs xs m (Qs i) X) →
    Ψ p as bs xs m (fun r m' => ∀ i, Qs i r m') X

/-- Every `v2ObsEnvAll` environment satisfies binary `v2ObsEnvConj`. -/
theorem v2ObsEnvAll_to_conj {Γ : Env} (hM : v2ObsEnvPostMono Γ) (hA : v2ObsEnvAll Γ) :
    v2ObsEnvConj Γ := by
  intro f as bs xs m Q₁ Q₂ X h1 h2
  have hPair : ∀ b : Bool, Γ f as bs xs m (fun r m' => if b then Q₁ r m' else Q₂ r m') X :=
    fun b => by cases b <;> simpa using ‹_›
  exact hM f as bs xs m _ _ X (fun r m' hall => ⟨hall true, hall false⟩)
    (hA (ι := Bool) hPair)

/-- Every `EnvXFree` environment satisfies `v2ObsEnvXMono`. -/
theorem v2Obs_envXFree_to_xMono {Γ : Env} (hx : EnvXFree Γ) : v2ObsEnvXMono Γ :=
  fun g as bs xs m Q X₁ X₂ _ h => hx g as bs xs m Q X₁ X₂ h

end

private theorem floatResultWp_all {ι : Type} (f : Fmt)
    (res : Float.Model.UnpackedFloat) {Ps : ι → BitVec f.width → Prop}
    (h : ∀ i, floatResultWp f res (Ps i)) :
    floatResultWp f res (fun r => ∀ i, Ps i r) := by
  dsimp only [floatResultWp] at h ⊢
  cases hnan : res.isNaN
  · intro i; have hi := h i; rw [hnan] at hi; exact hi
  · intro r hr i; have hi := h i; rw [hnan] at hi; exact hi r hr

private theorem liftFloatRel1_all {ι : Type}
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel1 op t a (Ps i)) → liftFloatRel1 op t a (fun r => ∀ i, Ps i r) := by
  intro t
  induction t with
  | bool => intro a Ps h i; exact h i
  | bits _ => intro a Ps h i; exact h i
  | float f => intro a Ps h; exact floatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a Ps h
    have h1 := ihs a.1 (fun i x => liftFloatRel1 op u a.2 (fun y => Ps i (x, y))) h
    exact liftFloatRel1_mono op s a.1 _ _
      (fun x hx => ihu a.2 (fun i y => Ps i (x, y)) hx) h1

private theorem liftFloatRel2_all {ι : Type}
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel2 op t a b (Ps i)) → liftFloatRel2 op t a b (fun r => ∀ i, Ps i r) := by
  intro t
  induction t with
  | bool => intro a b Ps h i; exact h i
  | bits _ => intro a b Ps h i; exact h i
  | float f => intro a b Ps h; exact floatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a b Ps h
    have h1 := ihs a.1 b.1 (fun i x => liftFloatRel2 op u a.2 b.2 (fun y => Ps i (x, y))) h
    exact liftFloatRel2_mono op s a.1 b.1 _ _
      (fun x hx => ihu a.2 b.2 (fun i y => Ps i (x, y)) hx) h1

private theorem liftFloatRel3_all {ι : Type}
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b c : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel3 op t a b c (Ps i)) → liftFloatRel3 op t a b c (fun r => ∀ i, Ps i r) := by
  intro t
  induction t with
  | bool => intro a b c Ps h i; exact h i
  | bits _ => intro a b c Ps h i; exact h i
  | float f => intro a b c Ps h; exact floatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a b c Ps h
    have h1 := ihs a.1 b.1 c.1
      (fun i x => liftFloatRel3 op u a.2 b.2 c.2 (fun y => Ps i (x, y))) h
    exact liftFloatRel3_mono op s a.1 b.1 c.1 _ _
      (fun x hx => ihu a.2 b.2 c.2 (fun i y => Ps i (x, y)) hx) h1

private theorem convertFloat_all {ι : Type} (src dst : Fmt) (b : BitVec src.width)
    {Ps : ι → BitVec dst.width → Prop} (h : ∀ i, convertFloat src dst b (Ps i)) :
    convertFloat src dst b (fun r => ∀ i, Ps i r) := by
  dsimp only [convertFloat] at h ⊢
  cases hu : unpackFloat src b with
  | notANumber => intro r hr i; have hi := h i; rw [hu] at hi; exact hi r hr
  | finite _ _ _ _ => intro i; have hi := h i; rw [hu] at hi; exact hi
  | zero _ => intro i; have hi := h i; rw [hu] at hi; exact hi
  | infinity _ => intro i; have hi := h i; rw [hu] at hi; exact hi

private theorem convertFloatTree_all {ι : Type} :
    ∀ (s d : Ty) (a : Val s) (Ps : ι → Val d → Prop),
      (∀ i, convertFloatTree s d a (Ps i)) → convertFloatTree s d a (fun r => ∀ i, Ps i r) := by
  intro s
  induction s with
  | bool => intro d a Ps h; cases d <;> (intro i; exact h i)
  | bits _ => intro d a Ps h; cases d <;> (intro i; exact h i)
  | float sf =>
    intro d a Ps h
    cases d with
    | float df => exact convertFloat_all sf df a h
    | bool | bits _ | pair _ _ => intro i; exact h i
  | pair s₁ s₂ ih1 ih2 =>
    intro d a Ps h
    cases d with
    | pair d₁ d₂ =>
      have h1 := ih1 d₁ a.1 (fun i x => convertFloatTree s₂ d₂ a.2 (fun y => Ps i (x, y))) h
      exact convertFloatTree_mono s₁ d₁ a.1
        (fun x hx => ih2 d₂ a.2 (fun i y => Ps i (x, y)) hx) h1
    | bool | bits _ | float _ => intro i; exact h i

private theorem opCode_wp_all {ι : Type} [Nonempty ι] {sig rs : List Ty}
    (code : OpCode sig rs) (args : Tup Val sig) (Ps : ι → Tup Val rs → Prop)
    (h : ∀ i, code.wp args (Ps i)) : code.wp args (fun r => ∀ i, Ps i r) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  cases code with
  | copy _ | declassify _ | neg _ | not _ | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _
    | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | unpair _ _ | bitcast _ _ _
    | shufd _ _ | vmovemask _ | splat _ _ | extractLane _ _ _
    | fneg _ | fabs _ | uitofp _ _ | sitofp _ _ | prefetch _ =>
    rcases args with ⟨a, ⟨⟩⟩; intro i; exact h i
  | fsqrt t =>
    rcases args with ⟨a, ⟨⟩⟩; exact liftFloatRel1_all _ t a _ h
  | fptoui f n =>
    rcases args with ⟨a, ⟨⟩⟩; dsimp only [OpCode.wp] at h ⊢
    cases htr : truncToInt (unpackFloat f a) with
    | none => intro v i; have hi := h i; rw [htr] at hi; exact hi v
    | some z =>
      by_cases hr : 0 ≤ z ∧ z < (2 ^ n : Int)
      · simp only [hr]; intro i; have hi := h i; simp only [htr, hr] at hi
        exact hi
      · simp only [hr, ↓reduceIte]; intro v i; have hi := h i
        simp only [htr, hr, ↓reduceIte] at hi; exact hi v
  | fptosi f n =>
    rcases args with ⟨a, ⟨⟩⟩; dsimp only [OpCode.wp] at h ⊢
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; intro v i; have hi := h i; simp only [hn, ↓reduceIte] at hi
      exact hi v
    · simp only [hn, ↓reduceIte]
      cases htr : truncToInt (unpackFloat f a) with
      | none => intro v i; have hi := h i; simp only [hn, htr, ↓reduceIte] at hi; exact hi v
      | some z =>
        by_cases hr : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int)
        · simp only [hr]; intro i; have hi := h i
          simp only [hn, htr, hr, ↓reduceIte] at hi; exact hi
        · simp only [hr, ↓reduceIte]; intro v i; have hi := h i
          simp only [hn, htr, hr, ↓reduceIte] at hi; exact hi v
  | fcvt f g =>
    rcases args with ⟨a, ⟨⟩⟩; exact convertFloat_all f g a h
  | vfcvt s d =>
    rcases args with ⟨a, ⟨⟩⟩; exact convertFloatTree_all s d a _ h
  | add _ | sub _ | mul _ | and _ | or _ | xor _ | shl _ | lshr _ | ashr _ | rotl _ | rotr _
    | umulw _ | smulw _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _
    | mkpair _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256msg1 | sha256msg2
    | pcmpMask _ _ | insertLane _ _ _ | perm128 _ _ | permd _ _ =>
    rcases args with ⟨a, b, ⟨⟩⟩; intro i; exact h i
  | cmp _ _ _ hc | fcmp _ _ _ hc =>
    subst hc; rcases args with ⟨a, b, ⟨⟩⟩; intro i; exact h i
  | udiv _ | sdiv _ | urem _ | srem _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact ⟨(h i0).1, fun i => (h i).2⟩
  | fadd t | fsub t | fmul t | fdiv t =>
    rcases args with ⟨a, b, ⟨⟩⟩; exact liftFloatRel2_all _ t a b _ h
  | ternlog _ _ | fshl _ | fshr _ | select _ | addc _ | subb _ | sha256rnds2 =>
    rcases args with ⟨a, b, c, ⟨⟩⟩; intro i; exact h i
  | blend _ _ hc =>
    subst hc; rcases args with ⟨a, b, c, ⟨⟩⟩; intro i; exact h i
  | ffma t =>
    rcases args with ⟨a, b, c, ⟨⟩⟩; exact liftFloatRel3_all _ t a b c _ h

private def LabelEnvLe (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ ts j j₁, lookupL ls₁ ts j = some j₁ →
    ∃ j₂, lookupL ls₂ ts j = some j₂ ∧ ∀ xs m, j₁ xs m → j₂ xs m

private def TupContLe : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Prop
  | [], (), () => True
  | _ :: _, (j₁, Js₁), (j₂, Js₂) => (∀ xs m, j₁ xs m → j₂ xs m) ∧ TupContLe Js₁ Js₂

private theorem labelEnvLe_cons {ts0 : List Ty} {j₁ j₂ : Cont ts0}
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}
    (hj : ∀ xs m, j₁ xs m → j₂ xs m) (hls : LabelEnvLe ls₁ ls₂) :
    LabelEnvLe (⟨ts0, j₁⟩ :: ls₁) (⟨ts0, j₂⟩ :: ls₂) := by
  intro ts j k hk; cases j with
  | zero =>
    dsimp only [lookupL, listGet?, castListTy] at hk ⊢
    split at hk
    · subst_vars; injection hk with h; subst h; exact ⟨j₂, rfl, hj⟩
    · cases hk
  | succ j' => exact hls ts j' k hk

private theorem labelEnvLe_pushTup :
    ∀ {sig : List (List Ty)} {Js₁ Js₂ : Tup Cont sig}
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      TupContLe Js₁ Js₂ → LabelEnvLe ls₁ ls₂ →
      LabelEnvLe (pushTup Js₁ ls₁) (pushTup Js₂ ls₂)
  | [], (), (), _, _, _, hls => hls
  | _ :: _, (_, _), (_, _), _, _, ⟨h1, h2⟩, hls => by
    dsimp only [pushTup]
    exact labelEnvLe_pushTup h2 (labelEnvLe_cons h1 hls)

private theorem tupContLe_refl : ∀ {sig : List (List Ty)} (Js : Tup Cont sig), TupContLe Js Js
  | [], () => trivial
  | _ :: _, (_, Js) => ⟨fun _ _ h => h, tupContLe_refl Js⟩

private theorem denoteB_closed_mono_ls {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (tb : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (Js : Tup Cont sig),
      (∀ (b : TFlat rs) (vs' : List ((t : Ty) × Val t))
        {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
        sizeOf b < sizeOf tb → LabelEnvLe ls₁ ls₂ → ∀ m,
        wpRoInd ro Γ Ψ Q X (denote Val Cont b vs' ls₁) m →
        wpRoInd ro Γ Ψ Q X (denote Val Cont b vs' ls₂) m) →
      ∀ {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}, LabelEnvLe ls₁ ls₂ →
        ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls₂) Js →
        ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls₁) Js
  | [], .nil, _, (), _, _, _, _, _ => trivial
  | ts0 :: _, .cons b bs, vs, (j, Js), hRec, _, _, hls, hc => by
    have hltB : sizeOf b < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
      simp only [TBlocks.cons.sizeOf_spec]; omega
    have hltBs : sizeOf bs < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
      simp only [TBlocks.cons.sizeOf_spec]; omega
    exact ⟨fun xs m hb => hc.1 xs m (hRec b (pushTup xs vs) hltB hls m hb),
      denoteB_closed_mono_ls bs vs Js
        (fun b' vs' _ _ hlt hl' m' hb => hRec b' vs' (Nat.lt_trans hlt hltBs) hl' m' hb) hls hc.2⟩

private theorem denote_wpRoInd_mono_ls {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty} :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} {Q : Post rs} {X : XPost},
      LabelEnvLe ls₁ ls₂ → ∀ m,
      wpRoInd ro Γ Ψ Q X (denote Val Cont tf vs ls₁) m →
      wpRoInd ro Γ Ψ Q X (denote Val Cont tf vs ls₂) m
  | .let_ op k => by
    intro vs _ _ Q X hls m h; dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at h; exact False.elim h
    | some args' =>
      rw [hda] at h; dsimp only at h ⊢
      exact Op.wp_mono (fun r hr => denote_wpRoInd_mono_ls k (pushTup r vs) hls m hr) h
  | .roAddr sym k => by
    intro vs _ _ Q X hls m ⟨p, hp, hk⟩
    exact ⟨p, hp, denote_wpRoInd_mono_ls k (⟨i64, p⟩ :: vs) hls m hk⟩
  | .fnAddr sym k => by
    intro vs _ _ Q X hls m ⟨p, hp, hk⟩
    exact ⟨p, hp, denote_wpRoInd_mono_ls k (⟨i64, p⟩ :: vs) hls m hk⟩
  | .load t a k => by
    intro vs _ _ Q X hls m h; dsimp only [denote] at h ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at h; exact False.elim h
    | some a' =>
      rw [hda] at h; rcases h with ⟨v, hv, hk⟩
      exact ⟨v, hv, denote_wpRoInd_mono_ls k (⟨t, v⟩ :: vs) hls m hk⟩
  | .store v a k => by
    intro vs _ _ Q X hls m h; dsimp only [denote] at h ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at h; exact False.elim h
    | some v' =>
      cases hda : denoteArg vs a with
      | none => rw [hdv, hda] at h; exact False.elim h
      | some a' =>
        rw [hdv, hda] at h; exact ⟨h.1, denote_wpRoInd_mono_ls k vs hls _ h.2⟩
  | .call f bs args k _ => by
    intro vs _ _ Q X hls m h; dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h; exact False.elim h
    | some args' =>
      rw [hda] at h; rcases h with ⟨P, E, hcall, hP, hE⟩
      exact ⟨P, E, hcall,
        fun r m' hp => denote_wpRoInd_mono_ls k (pushTup r vs) hls m' (hP r m' hp),
        hE⟩
  | .callTable tbl bs idx args k => by
    intro vs _ _ Q X hls m h; dsimp only [denote] at h ⊢
    cases hdi : denoteArg vs idx with
    | none => rw [hdi] at h; exact False.elim h
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdi, hda] at h; exact False.elim h
      | some args' =>
        rw [hdi, hda] at h; rcases h with ⟨f, hf, P, E, hcall, hP, hE⟩
        exact ⟨f, hf, P, E, hcall,
          fun r m' hp => denote_wpRoInd_mono_ls k (pushTup r vs) hls m' (hP r m' hp), hE⟩
  | .callInd fn bs args k => by
    intro vs _ _ Q X hls m h; dsimp only [denote] at h ⊢
    cases hdf : denoteArg vs fn with
    | none => rw [hdf] at h; exact False.elim h
    | some fn' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdf, hda] at h; exact False.elim h
      | some args' =>
        rw [hdf, hda] at h; rcases h with ⟨P, E, hcall, hP, hE⟩
        exact ⟨P, E, hcall,
          fun r m' hp => denote_wpRoInd_mono_ls k (pushTup r vs) hls m' (hP r m' hp), hE⟩
  | .stackalloc size align ts body k => by
    intro vs _ _ Q X hls m ⟨hok, hbody⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    exact hbody p bs hal hlen hdisj m_all hm done fun res m_out ⟨m', hm', hk⟩ =>
      hdone res m_out ⟨m', hm', denote_wpRoInd_mono_ls k (pushTup res vs) hls m' hk⟩
  | .jnz c t e => by
    intro vs _ _ Q X hls m h; dsimp only [denote] at h ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at h; exact False.elim h
    | some c' =>
      rw [hdc] at h
      exact ⟨fun hc => denote_wpRoInd_mono_ls t vs hls m (h.1 hc),
        fun hc => denote_wpRoInd_mono_ls e vs hls m (h.2 hc)⟩
  | .jump (ts := ts) j args => by
    intro vs ls₁ ls₂ Q X hls m h; dsimp only [denote] at h ⊢
    cases hl : lookupL ls₁ ts j with
    | none => rw [hl] at h; exact False.elim h
    | some j₁ =>
      cases hda : denoteArgs vs args with
      | none => rw [hl, hda] at h; exact False.elim h
      | some args' =>
        rw [hl, hda] at h; obtain ⟨j₂, hl2, himp⟩ := hls ts j j₁ hl
        rw [hl2]; exact himp _ m h
  | .ret vs' => by
    intro vs _ _ Q X _ m h; exact h
  | .exit f args => by
    intro vs _ _ Q X _ m h; exact h
  | .hlt => by
    intro _ _ _ _ _ _ _ h; exact False.elim h
  | .group bodies k => by
    intro vs _ _ Q X hls m h Js hc
    refine denote_wpRoInd_mono_ls k vs (labelEnvLe_pushTup (tupContLe_refl Js) hls) m (h Js ?_)
    exact denoteB_closed_mono_ls bodies vs Js
      (fun b vs' _ _ hlt hl' m' hb => denote_wpRoInd_mono_ls b vs' hl' m' hb)
      (labelEnvLe_pushTup (tupContLe_refl Js) hls) hc
termination_by tf => sizeOf tf
decreasing_by
  all_goals simp_wf; omega

private theorem region_complement_unique {p : BitVec 64} {n : Nat} {m₁ m₂ m_out : Mem 64}
    (h1 : (Eq m₁ ⋆ region p n) m_out) (h2 : (Eq m₂ ⋆ region p n) m_out) : m₁ = m₂ := by
  obtain ⟨_, mr1, hu1, hd1, rfl, bs1, hl1, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, mr2, hu2, hd2, rfl, bs2, hl2, rfl⟩ := sep_iff.mp h2
  apply Std.ExtHashMap.ext_getElem?; intro k
  by_cases hkr : k ∈ bs1.At p
  · have hkr2 : k ∈ bs2.At p := by rw [mem_At_iff] at hkr ⊢; rw [hl2, ← hl1]; exact hkr
    have hnin1 : k ∉ m₁ := fun hm => by
      have hbad : k ∈ m₁.inter (bs1.At p) := by rw [inter_eq, mem_inter_iff]; exact ⟨hm, hkr⟩
      rw [hd1] at hbad; exact absurd hbad (by simp)
    have hnin2 : k ∉ m₂ := fun hm => by
      have hbad : k ∈ m₂.inter (bs2.At p) := by rw [inter_eq, mem_inter_iff]; exact ⟨hm, hkr2⟩
      rw [hd2] at hbad; exact absurd hbad (by simp)
    rw [Std.ExtHashMap.getElem?_eq_none hnin1, Std.ExtHashMap.getElem?_eq_none hnin2]
  · have hkr2 : k ∉ bs2.At p := fun h => hkr (by rw [mem_At_iff] at h ⊢; rw [hl1, ← hl2]; exact h)
    have heq := congrArg (fun mp : Mem 64 => mp[k]?) (hu1.trans hu2.symm)
    simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hkr,
      Std.ExtHashMap.getElem?_eq_none hkr2] at heq
    exact heq

private def LabelEnvAll {ι : Type} (ls₀ : List ((ts : List Ty) × Cont ts))
    (lsF : ι → List ((ts : List Ty) × Cont ts))
    (lsO : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ ts j j₀, lookupL ls₀ ts j = some j₀ →
    (∀ i, ∃ jf, lookupL (lsF i) ts j = some jf) →
    ∃ jo, lookupL lsO ts j = some jo ∧
      ∀ xs m, j₀ xs m → (∀ i jf, lookupL (lsF i) ts j = some jf → jf xs m) → jo xs m

private def TupContAll {ι : Type} :
    {sig : List (List Ty)} → Tup Cont sig → (ι → Tup Cont sig) → Tup Cont sig → Prop
  | [], (), _, () => True
  | _ :: _, (j₀, Js₀), JsF, (jo, JsO) =>
    (∀ xs m, j₀ xs m → (∀ i, (JsF i).1 xs m) → jo xs m) ∧
    TupContAll Js₀ (fun i => (JsF i).2) JsO

private theorem labelEnvAll_cons {ι : Type} {ts0 : List Ty}
    {j₀ : Cont ts0} {jF : ι → Cont ts0} {jo : Cont ts0}
    (hj : ∀ xs m, j₀ xs m → (∀ i, jF i xs m) → jo xs m)
    {ls₀ : List ((ts : List Ty) × Cont ts)} {lsF : ι → List ((ts : List Ty) × Cont ts)}
    {lsO : List ((ts : List Ty) × Cont ts)} (hls : LabelEnvAll ls₀ lsF lsO) :
    LabelEnvAll (⟨ts0, j₀⟩ :: ls₀) (fun i => ⟨ts0, jF i⟩ :: lsF i) (⟨ts0, jo⟩ :: lsO) := by
  intro ts j k hk hEx; cases j with
  | zero =>
    dsimp only [lookupL, listGet?, castListTy] at hk ⊢
    split at hk
    · subst_vars; injection hk with h; subst h
      refine ⟨jo, rfl, fun xs m h0 hF => hj xs m h0 fun i => hF i (jF i) ?_⟩
      rfl
    · cases hk
  | succ j' => exact hls ts j' k hk hEx

private theorem labelEnvAll_pushTup {ι : Type} :
    ∀ {sig : List (List Ty)} {Js₀ : Tup Cont sig} {JsF : ι → Tup Cont sig} {JsO : Tup Cont sig}
      {ls₀ : List ((ts : List Ty) × Cont ts)} {lsF : ι → List ((ts : List Ty) × Cont ts)}
      {lsO : List ((ts : List Ty) × Cont ts)},
      TupContAll Js₀ JsF JsO → LabelEnvAll ls₀ lsF lsO →
      LabelEnvAll (pushTup Js₀ ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup JsO lsO)
  | [], (), _, (), _, _, _, _, hls => hls
  | _ :: _, (_, _), _, (_, _), _, _, _, ⟨h1, h2⟩, hls => by
    dsimp only [pushTup]
    exact labelEnvAll_pushTup h2 (labelEnvAll_cons h1 hls)

private def tupContLfp : {sig : List (List Ty)} → (Tup Cont sig → Prop) → Tup Cont sig
  | [], _ => ()
  | _ :: _, P =>
    (fun xs m => ∀ Js, P Js → Js.1 xs m,
     tupContLfp (fun Js' => ∃ j, P (j, Js')))

private theorem tupContLfp_le_aux :
    ∀ {sig : List (List Ty)} (P : Tup Cont sig → Prop) (Js : Tup Cont sig),
      P Js → TupContLe (tupContLfp P) Js
  | [], _, (), _ => trivial
  | _ :: _, P, (j, JsTail), hP =>
    ⟨fun _ _ hl => hl (j, JsTail) hP,
     tupContLfp_le_aux (fun Js' => ∃ j', P (j', Js')) JsTail ⟨j, hP⟩⟩

private theorem closedRoInd_lfp_le_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) :
    let P := fun Js => ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont bodies vs (pushTup Js ls)) Js
    ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont bodies vs (pushTup (tupContLfp P) ls))
      (tupContLfp P) := by
  intro P
  let rec hWalk : ∀ {s : List (List Ty)} (tb : TBlocks rs s) (Q' : Tup Cont s → Prop),
      (∀ Js, Q' Js → ClosedRoInd ro Γ Ψ Q X
        (denoteB Val Cont tb vs (pushTup (tupContLfp P) ls)) Js) →
      ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs (pushTup (tupContLfp P) ls)) (tupContLfp Q')
    | [], .nil, _, _ => trivial
    | _ :: _, .cons b bs, Q', hQ' =>
      ⟨fun _xs _m hb Js hJs => (hQ' Js hJs).1 _xs _m hb,
       hWalk bs (fun Js' => ∃ j, Q' (j, Js')) (fun Js' ⟨j, hJs⟩ => (hQ' (j, Js') hJs).2)⟩
  refine hWalk bodies P fun Js hJs => ?_
  have hLe := tupContLfp_le_aux P Js hJs
  exact denoteB_closed_mono_ls bodies vs Js
    (fun b vs' _ _ _ hl' m' hb => denote_wpRoInd_mono_ls b vs' hl' m' hb)
    (labelEnvLe_pushTup hLe (fun _ _ j hj => ⟨j, hj, fun _ _ h => h⟩)) hJs

private def tupContStep (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → TBlocks rs sig → List ((t : Ty) × Val t) →
    List ((ts : List Ty) × Cont ts) → Tup Cont sig
  | [], .nil, _, _ => ()
  | _ :: _, .cons b bs, vs, ls =>
    (fun xs m => wpRoInd ro Γ Ψ Q X (denote Val Cont b (pushTup xs vs) ls) m,
     tupContStep ro Γ Ψ Q X bs vs ls)

private theorem tupContStep_le_of_closed {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (tb : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (Js : Tup Cont sig),
      ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls) Js →
      TupContLe (tupContStep ro Γ Ψ Q X tb vs ls) Js
  | [], .nil, _, _, (), _ => trivial
  | _ :: _, .cons _ bs, vs, ls, (_, JsTail), hc =>
    ⟨hc.1, tupContStep_le_of_closed bs vs ls JsTail hc.2⟩

private theorem tupContStep_closed {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (tb : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      LabelEnvLe ls₁ ls₂ →
      ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls₁) (tupContStep ro Γ Ψ Q X tb vs ls₂)
  | [], .nil, _, _, _, _ => trivial
  | _ :: _, .cons b bs, vs, _, _, hls =>
    ⟨fun xs m hb => denote_wpRoInd_mono_ls b (pushTup xs vs) hls m hb,
     tupContStep_closed bs vs hls⟩

private def tupContGood {ι : Type} :
    {sig : List (List Ty)} → (ι → Tup Cont sig) → Tup Cont sig → Tup Cont sig
  | [], _, () => ()
  | _ :: _, JsF, (jo, JsO) =>
    (fun xs m => (∀ i, (JsF i).1 xs m) → jo xs m,
     tupContGood (fun i => (JsF i).2) JsO)

private theorem tupContGood_all {ι : Type} :
    ∀ {sig : List (List Ty)} (JsF : ι → Tup Cont sig) (JsO : Tup Cont sig),
      TupContAll (tupContGood JsF JsO) JsF JsO
  | [], _, () => trivial
  | _ :: _, JsF, (_, JsO) =>
    ⟨fun _ _ h0 hF => h0 hF, tupContGood_all (fun i => (JsF i).2) JsO⟩

private theorem denote_wpRoInd_all_aux {ι : Type} [Nonempty ι] {ro : RoState} {Γ : Env}
    {Ψ : CodeSpecEnv} (hΓM : v2ObsEnvPostMono Γ) (hΓX : v2ObsEnvXMono Γ) (hΓA : v2ObsEnvAll Γ)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ) {rs : List Ty} :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      (ls₀ : List ((ts : List Ty) × Cont ts)) (lsF : ι → List ((ts : List Ty) × Cont ts))
      (lsO : List ((ts : List Ty) × Cont ts))
      (Q₀ : Post rs) (Qs : ι → Post rs) (X : XPost),
      LabelEnvAll ls₀ lsF lsO → ∀ m,
      wpRoInd ro Γ Ψ Q₀ X (denote Val Cont tf vs ls₀) m →
      (∀ i, wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont tf vs (lsF i)) m) →
      wpRoInd ro Γ Ψ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X (denote Val Cont tf vs lsO) m
  | .let_ op k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' =>
      rw [hda] at h0; dsimp only at h0 ⊢
      have hBoth : ∀ s : Option ι,
          Op.wp ⟨op.code, args'⟩ (fun r =>
            match s with
            | none => wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m
            | some i => wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m) :=
        fun s => match s with
          | none => h0
          | some i => by have hi := hF i; rw [hda] at hi; exact hi
      have hAll := opCode_wp_all op.code (vals args') _ hBoth
      exact Op.wp_mono (fun r hr =>
        denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m
          (hr none) (fun i => hr (some i))) hAll
  | .roAddr sym k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m ⟨p0, hp0, h0⟩ hF
    refine ⟨p0, hp0, denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (⟨i64, p0⟩ :: vs)
      ls₀ lsF lsO Q₀ Qs X hls m h0 fun i => ?_⟩
    obtain ⟨pi, hpi, hi⟩ := hF i; rw [hp0] at hpi; injection hpi with heq; subst heq; exact hi
  | .fnAddr sym k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m ⟨p0, hp0, h0⟩ hF
    refine ⟨p0, hp0, denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (⟨i64, p0⟩ :: vs)
      ls₀ lsF lsO Q₀ Qs X hls m h0 fun i => ?_⟩
    obtain ⟨pi, hpi, hi⟩ := hF i; rw [hp0] at hpi; injection hpi with heq; subst heq; exact hi
  | .load t a k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at h0; exact False.elim h0
    | some a' =>
      rw [hda] at h0; rcases h0 with ⟨v0, hv0, hk0⟩
      refine ⟨v0, hv0, denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (⟨t, v0⟩ :: vs)
        ls₀ lsF lsO Q₀ Qs X hls m hk0 fun i => ?_⟩
      have hi := hF i; rw [hda] at hi; rcases hi with ⟨vi, hvi, hki⟩
      rw [hv0] at hvi; injection hvi with heq; subst heq; exact hki
  | .store v a k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at h0; exact False.elim h0
    | some v' =>
      cases hda : denoteArg vs a with
      | none => rw [hdv, hda] at h0; exact False.elim h0
      | some a' =>
        rw [hdv, hda] at h0
        exact ⟨h0.1, denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k vs ls₀ lsF lsO Q₀ Qs X hls _
          h0.2 fun i => by have hi := hF i; rw [hdv, hda] at hi; exact hi.2⟩
  | .call f (as := as) bs args k _ => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' =>
      rw [hda] at h0; rcases h0 with ⟨P0, E0, hc0, hP0, hE0⟩
      have hCallAll : ∀ s : Option ι,
          Γ f as bs (vals args') m
            (fun r m' => match s with
              | none => wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m'
              | some i => wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m')
            X := fun s => match s with
        | none => hΓX f as bs (vals args') m _ E0 X hE0 (hΓM f as bs (vals args') m P0 _ E0 hP0 hc0)
        | some i => by
            have hi := hF i; rw [hda] at hi; rcases hi with ⟨Pi, Ei, hci, hPi, hEi⟩
            exact hΓX f as bs (vals args') m _ Ei X hEi
              (hΓM f as bs (vals args') m Pi _ Ei hPi hci)
      refine ⟨_, X, hΓA hCallAll, fun r m' hall =>
        denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m'
          (hall none) (fun i => hall (some i)), fun _ _ _ _ hx => hx⟩
  | .callTable tbl (as := as) bs idx args k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdi : denoteArg vs idx with
    | none => rw [hdi] at h0; exact False.elim h0
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdi, hda] at h0; exact False.elim h0
      | some args' =>
        rw [hdi, hda] at h0; rcases h0 with ⟨f, hf, P0, E0, hc0, hP0, hE0⟩
        have hCallAll : ∀ s : Option ι,
            Γ f as bs (vals args') m
              (fun r m' => match s with
                | none => wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m'
                | some i => wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m')
              X := fun s => match s with
          | none =>
              hΓX f as bs (vals args') m _ E0 X hE0 (hΓM f as bs (vals args') m P0 _ E0 hP0 hc0)
          | some i => by
              have hi := hF i; rw [hdi, hda] at hi
              rcases hi with ⟨fi, hfi, Pi, Ei, hci, hPi, hEi⟩
              rw [hf] at hfi; injection hfi with heq; subst heq
              exact hΓX f as bs (vals args') m _ Ei X hEi
                (hΓM f as bs (vals args') m Pi _ Ei hPi hci)
        refine ⟨f, hf, _, X, hΓA hCallAll, fun r m' hall =>
          denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m'
            (hall none) (fun i => hall (some i)), fun _ _ _ _ hx => hx⟩
  | .callInd fn (as := as) bs args k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdf : denoteArg vs fn with
    | none => rw [hdf] at h0; exact False.elim h0
    | some fn' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdf, hda] at h0; exact False.elim h0
      | some args' =>
        rw [hdf, hda] at h0; rcases h0 with ⟨P0, E0, hc0, hP0, hE0⟩
        have hCallAll : ∀ s : Option ι,
            Ψ fn'.val as bs (vals args') m
              (fun r m' => match s with
                | none => wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m'
                | some i => wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m')
              X := fun s => match s with
          | none => hΨM fn'.val as bs (vals args') m P0 _ E0 X hc0 hP0 hE0
          | some i => by
              have hi := hF i; rw [hdf, hda] at hi; rcases hi with ⟨Pi, Ei, hci, hPi, hEi⟩
              exact hΨM fn'.val as bs (vals args') m Pi _ Ei X hci hPi hEi
        refine ⟨_, X, hΨA hCallAll, fun r m' hall =>
          denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m'
            (hall none) (fun i => hall (some i)), fun _ _ _ _ hx => hx⟩
  | .stackalloc size align ts body k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m ⟨hok, h0⟩ hF
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    let d0 : Cont ts := fun res m_out =>
      ∃ m', (Eq m' ⋆ region p size) m_out ∧
        wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup res vs) ls₀) m'
    let dF : ι → Cont ts := fun i res m_out =>
      ∃ m', (Eq m' ⋆ region p size) m_out ∧
        wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup res vs) (lsF i)) m'
    have hDall : ∀ res m_out, d0 res m_out → (∀ i, dF i res m_out) → done res m_out := by
      intro res m_out ⟨m0, hm0, hk0⟩ hFi
      refine hdone res m_out ⟨m0, hm0,
        denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup res vs) ls₀ lsF lsO Q₀ Qs X
          hls m0 hk0 fun i => ?_⟩
      obtain ⟨mi, hmi, hki⟩ := hFi i
      exact (region_complement_unique hmi hm0) ▸ hki
    have hb0 := h0 p bs hal hlen hdisj m_all hm d0 (fun _ _ h => h)
    have hbF : ∀ i, wpRoInd ro Γ Ψ
        (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Qs i r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
        (denote Val Cont body (⟨i64, p⟩ :: vs) [⟨ts, dF i⟩]) m_all :=
      fun i => (hF i).2 p bs hal hlen hdisj m_all hm (dF i) (fun _ _ h => h)
    have hRes := denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA body (⟨i64, p⟩ :: vs)
      [⟨ts, d0⟩] (fun i => [⟨ts, dF i⟩]) [⟨ts, done⟩]
      (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q₀ r m')
      (fun i r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Qs i r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
      (labelEnvAll_cons hDall (fun _ _ _ h => nomatch h)) m_all hb0 hbF
    refine wpRoInd_mono ?_ (fun _ _ _ _ hx => hx) _ m_all hRes
    rintro r m_out ⟨⟨m0, hm0, hq0⟩, hqF⟩
    refine ⟨m0, hm0, hq0, fun i => ?_⟩
    obtain ⟨mi, hmi, hqi⟩ := hqF i
    exact (region_complement_unique hmi hm0) ▸ hqi
  | .jnz c t e => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at h0; exact False.elim h0
    | some c' =>
      rw [hdc] at h0; dsimp only at h0 ⊢
      refine ⟨fun hc => denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA t vs ls₀ lsF lsO Q₀ Qs X
          hls m (h0.1 hc) (fun i => by have hi := hF i; rw [hdc] at hi; exact hi.1 hc),
        fun hc => denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA e vs ls₀ lsF lsO Q₀ Qs X
          hls m (h0.2 hc) (fun i => by have hi := hF i; rw [hdc] at hi; exact hi.2 hc)⟩
  | .jump (ts := ts) j args => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hl0 : lookupL ls₀ ts j with
    | none => rw [hl0] at h0; exact False.elim h0
    | some j0 =>
      cases hda : denoteArgs vs args with
      | none => rw [hl0, hda] at h0; exact False.elim h0
      | some args' =>
        rw [hl0, hda] at h0; dsimp only at h0
        have hExF : ∀ i, ∃ jf, lookupL (lsF i) ts j = some jf := fun i => by
          have hi := hF i; rw [hda] at hi
          cases hli : lookupL (lsF i) ts j with
          | none => rw [hli] at hi; exact False.elim hi
          | some jf => exact ⟨jf, rfl⟩
        obtain ⟨jo, hlo, hjo⟩ := hls ts j j0 hl0 hExF
        rw [hlo]; dsimp only
        refine hjo _ m h0 fun i jf hli => ?_
        have hi := hF i; rw [hli, hda] at hi; exact hi
  | .ret vs' => by
    intro vs ls₀ lsF lsO Q₀ Qs X _ m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs vs' with
    | none => rw [hda] at h0; exact False.elim h0
    | some vs'' =>
      rw [hda] at h0; dsimp only at h0 ⊢
      exact ⟨h0, fun i => by have hi := hF i; rw [hda] at hi; exact hi⟩
  | .exit f args => by
    intro vs ls₀ lsF lsO Q₀ Qs X _ m h0 _
    dsimp only [denote] at h0 ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' => rw [hda] at h0; exact h0
  | .hlt => by intro _ _ _ _ _ _ _ _ _ h0 _; exact False.elim h0
  | .group bodies k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF Js hc
    let P_i : ι → Tup Cont _ → Prop := fun i Js' =>
      ClosedRoInd ro Γ Ψ (Qs i) X (denoteB Val Cont bodies vs (pushTup Js' (lsF i))) Js'
    let JsF : ι → Tup Cont _ := fun i => tupContLfp (P_i i)
    have hClosedF : ∀ i, P_i i (JsF i) := fun i =>
      closedRoInd_lfp_le_step bodies vs (lsF i)
    have hUnfoldF : ∀ i, TupContLe (JsF i)
        (tupContStep ro Γ Ψ (Qs i) X bodies vs (pushTup (JsF i) (lsF i))) := fun i => by
      have hStepLe := tupContStep_le_of_closed bodies vs (pushTup (JsF i) (lsF i)) (JsF i)
        (hClosedF i)
      have hStepClosed : P_i i
          (tupContStep ro Γ Ψ (Qs i) X bodies vs (pushTup (JsF i) (lsF i))) :=
        tupContStep_closed bodies vs
          (labelEnvLe_pushTup hStepLe (fun _ _ j hj => ⟨j, hj, fun _ _ h => h⟩))
      exact tupContLfp_le_aux (P_i i) _ hStepClosed
    let JsGood := tupContGood JsF Js
    have hlsAll := labelEnvAll_pushTup (tupContGood_all JsF Js) hls
    have hClosedGood : ClosedRoInd ro Γ Ψ Q₀ X
        (denoteB Val Cont bodies vs (pushTup JsGood ls₀)) JsGood := by
      have hWalk : ∀ {s : List (List Ty)} (tb : TBlocks rs s),
          (∀ (b : TFlat rs), sizeOf b < sizeOf tb →
            ∀ (vs' : List ((t : Ty) × Val t)) (m' : Mem 64),
              wpRoInd ro Γ Ψ Q₀ X (denote Val Cont b vs' (pushTup JsGood ls₀)) m' →
              (∀ i, wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont b vs' (pushTup (JsF i) (lsF i))) m') →
              wpRoInd ro Γ Ψ (fun r m'' => Q₀ r m'' ∧ ∀ i, Qs i r m'') X
                (denote Val Cont b vs' (pushTup Js lsO)) m') →
          ∀ (JF : ι → Tup Cont s) (JO : Tup Cont s),
          (∀ i, TupContLe (JF i)
            (tupContStep ro Γ Ψ (Qs i) X tb vs (pushTup (JsF i) (lsF i)))) →
          ClosedRoInd ro Γ Ψ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X
            (denoteB Val Cont tb vs (pushTup Js lsO)) JO →
          ClosedRoInd ro Γ Ψ Q₀ X (denoteB Val Cont tb vs (pushTup JsGood ls₀))
            (tupContGood JF JO) := by
        let rec go : ∀ {s : List (List Ty)} (tb : TBlocks rs s),
            (∀ (b : TFlat rs), sizeOf b < sizeOf tb →
              ∀ (vs' : List ((t : Ty) × Val t)) (m' : Mem 64),
                wpRoInd ro Γ Ψ Q₀ X (denote Val Cont b vs' (pushTup JsGood ls₀)) m' →
                (∀ i, wpRoInd ro Γ Ψ (Qs i) X
                  (denote Val Cont b vs' (pushTup (JsF i) (lsF i))) m') →
                wpRoInd ro Γ Ψ (fun r m'' => Q₀ r m'' ∧ ∀ i, Qs i r m'') X
                  (denote Val Cont b vs' (pushTup Js lsO)) m') →
            ∀ (JF : ι → Tup Cont s) (JO : Tup Cont s),
            (∀ i, TupContLe (JF i)
              (tupContStep ro Γ Ψ (Qs i) X tb vs (pushTup (JsF i) (lsF i)))) →
            ClosedRoInd ro Γ Ψ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X
              (denoteB Val Cont tb vs (pushTup Js lsO)) JO →
            ClosedRoInd ro Γ Ψ Q₀ X (denoteB Val Cont tb vs (pushTup JsGood ls₀))
              (tupContGood JF JO)
          | [], .nil, _, _, _, _, _ => trivial
          | ts0 :: _, .cons b bs, hRec, JF, JO, hUnf, hc => by
            have hltB : sizeOf b < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
              simp only [TBlocks.cons.sizeOf_spec]; omega
            have hltBs : sizeOf bs < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
              simp only [TBlocks.cons.sizeOf_spec]; omega
            exact ⟨fun xs m hb0 hJF =>
              hc.1 xs m (hRec b hltB (pushTup xs vs) m hb0 fun i => (hUnf i).1 xs m (hJF i)),
              go bs (fun b' hb' => hRec b' (Nat.lt_trans hb' hltBs))
                (fun i => (JF i).2) JO.2 (fun i => (hUnf i).2) hc.2⟩
        exact @go
      exact hWalk bodies (fun b hb vs' m' hb0 hbF =>
        denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA b vs'
          (pushTup JsGood ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup Js lsO)
          Q₀ Qs X hlsAll m' hb0 hbF) JsF Js hUnfoldF hc
    exact denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k vs
      (pushTup JsGood ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup Js lsO)
      Q₀ Qs X hlsAll m (h0 JsGood hClosedGood) (fun i => hF i (JsF i) (hClosedF i))
termination_by tf => sizeOf tf
decreasing_by
  all_goals simp_wf; omega

public section

/-- Universal non-empty postcondition intersection for any well-formed `Func.wpRoInd`. -/
theorem v2Obs_func_wpRoInd_all {ι : Type} [Nonempty ι] {ro : RoState} {Γ : Env}
    {Ψ : CodeSpecEnv} {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    (hΓM : v2ObsEnvPostMono Γ) (hΓX : v2ObsEnvXMono Γ) (hΓA : v2ObsEnvAll Γ)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    {xs : Tup Val as} {m : Mem 64} {Qs : ι → Post rs} {X : XPost}
    (hAll : ∀ i, Func.wpRoInd ro Γ Ψ f xs m (Qs i) X) :
    Func.wpRoInd ro Γ Ψ f xs m (fun r m' => ∀ i, Qs i r m') X := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hRen : ∀ i, Func.wpRoInd ro Γ Ψ (Func.renorm f) xs m (Qs i) X :=
    fun i => (Func.renorm_wpRoInd_iff hwf xs m (Qs i) X).mpr (hAll i)
  have hComb := denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA (reifyFunc f) (pushTup xs [])
    [] (fun _ => []) [] (Qs i0) Qs X (fun _ _ _ h => nomatch h) m (hRen i0) hRen
  have hWeak := wpRoInd_mono (fun r m' h => h.2) (fun _ _ _ _ hx => hx) _ m hComb
  exact (Func.renorm_wpRoInd_iff hwf xs m _ X).mp hWeak

private theorem v2Obs_extendFnEnv_postMono {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    (hΓM : v2ObsEnvPostMono Γ) (f : Fn) : v2ObsEnvPostMono (extendFnEnv ro Ψ Γ f) := by
  intro g as bs xs m Q₁ Q₂ _ himp h
  dsimp only [extendFnEnv] at h ⊢
  by_cases hg : g = f.name
  · simp only [hg, ↓reduceIte] at h ⊢
    obtain ⟨ha, hr, hwp⟩ := h; subst ha; subst hr
    exact ⟨rfl, rfl, wpRoInd_mono himp (fun _ _ _ _ hx => hx) _ m hwp⟩
  · simp only [hg, ↓reduceIte] at h ⊢
    exact hΓM g as bs xs m Q₁ Q₂ _ himp h

/-- `foldFnEnv` preserves `v2ObsEnvPostMono`. -/
theorem v2Obs_foldFnEnv_postMono {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hΓM : v2ObsEnvPostMono Γ₀) : ∀ fns : List Fn, v2ObsEnvPostMono (foldFnEnv ro Ψ Γ₀ fns)
  | [] => fun g as bs xs m Q₁ Q₂ _ himp h => hΓM g as bs xs m Q₁ Q₂ _ himp h
  | f :: fs => v2Obs_foldFnEnv_postMono (v2Obs_extendFnEnv_postMono hΓM f) fs

private theorem v2Obs_extendFnEnv_all {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    (hΓM : v2ObsEnvPostMono Γ) (hΓX : v2ObsEnvXMono Γ) (hΓA : v2ObsEnvAll Γ)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    {f : Fn} (hwf : f.Wf) : v2ObsEnvAll (extendFnEnv ro Ψ Γ f) := by
  intro ι hne g as bs xs m Qs _ hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  dsimp only [extendFnEnv] at hAll ⊢
  by_cases hg : g = f.name
  · simp only [hg, ↓reduceIte] at hAll ⊢
    obtain ⟨ha, hr, _⟩ := hAll i0; subst ha; subst hr
    refine ⟨rfl, rfl, v2Obs_func_wpRoInd_all hwf hΓM hΓX hΓA hΨM hΨA fun i => ?_⟩
    obtain ⟨_, _, hi⟩ := hAll i; exact hi
  · simp only [hg, ↓reduceIte] at hAll ⊢
    exact hΓA hAll

/-- `foldFnEnv` preserves `v2ObsEnvAll` across any list of well-formed functions `fns`. -/
theorem v2Obs_foldFnEnv_all {ro : RoState} {Ψ : CodeSpecEnv}
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ) :
    ∀ {Γ₀ : Env}, v2ObsEnvPostMono Γ₀ → v2ObsEnvXMono Γ₀ → v2ObsEnvAll Γ₀ →
      ∀ fns : List Fn, (∀ f ∈ fns, f.Wf) → v2ObsEnvAll (foldFnEnv ro Ψ Γ₀ fns)
  | _, _, _, hΓA, [], _ => fun hAll => hΓA hAll
  | _, hΓM, hΓX, hΓA, f :: fs, hwf =>
    v2Obs_foldFnEnv_all hΨM hΨA (v2Obs_extendFnEnv_postMono hΓM f)
      (v2Obs_envXFree_to_xMono (extendFnEnv_xFree ro Ψ _ f))
      (v2Obs_extendFnEnv_all hΓM hΓX hΓA hΨM hΨA (hwf f List.mem_cons_self))
      fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

/-- `extendSemEnv` preserves `v2ObsEnvPostMono` when `sem` preserves it. -/
theorem v2Obs_extendSemEnv_postMono {names : List Sym} {sem : Env → Env} {Γ : Env}
    (hSemM : v2ObsEnvPostMono Γ → v2ObsEnvPostMono (sem Γ)) (hΓM : v2ObsEnvPostMono Γ) :
    v2ObsEnvPostMono (extendSemEnv names sem Γ) := by
  intro g as bs xs m Q₁ Q₂ _ himp h
  dsimp only [extendSemEnv] at h ⊢
  by_cases hg : g ∈ names
  · simp only [hg, ↓reduceIte] at h ⊢; exact hSemM hΓM g as bs xs m Q₁ Q₂ _ himp h
  · simp only [hg, ↓reduceIte] at h ⊢; exact hΓM g as bs xs m Q₁ Q₂ _ himp h

/-- `extendSemEnv` preserves `v2ObsEnvAll` when `sem` preserves it. -/
theorem v2Obs_extendSemEnv_all {names : List Sym} {sem : Env → Env} {Γ : Env}
    (hSemA : v2ObsEnvAll Γ → v2ObsEnvAll (sem Γ)) (hΓA : v2ObsEnvAll Γ) :
    v2ObsEnvAll (extendSemEnv names sem Γ) := by
  intro ι hne g as bs xs m Qs _ hAll
  haveI : Nonempty ι := hne
  dsimp only [extendSemEnv] at hAll ⊢
  by_cases hg : g ∈ names
  · simp only [hg, ↓reduceIte] at hAll ⊢; exact hSemA hΓA hAll
  · simp only [hg, ↓reduceIte] at hAll ⊢; exact hΓA hAll

/-- `sfBotCodeSpec` satisfies `v2ObsCodeSpecMono`. -/
theorem sfBotCodeSpec_mono : v2ObsCodeSpecMono sfBotCodeSpec :=
  fun _ _ _ _ _ _ _ _ _ h _ _ => h.elim

/-- `sfBotCodeSpec` satisfies `v2ObsCodeSpecAll`. -/
theorem sfBotCodeSpec_all : v2ObsCodeSpecAll sfBotCodeSpec :=
  fun {_} hne _ _ _ _ _ _ _ hAll => let ⟨i0⟩ := hne; (hAll i0).elim

/-- Every `f ∈ sfV2IndPreFns` is well-formed (`f.Wf`). -/
theorem sfV2IndPreFns_wf : ∀ f ∈ sfV2IndPreFns, f.Wf := by
  intro f hf
  apply lkSfV2SimpleInd_fns_wf
  rw [sfV2Ind_split32_eq]
  exact List.mem_append_left _ hf

/-- `sfCanonΓL1 L1Mod ro` satisfies `v2ObsEnvPostMono`. -/
theorem sfCanonΓL1_postMono (L1Mod : Module) (ro : RoState) :
    v2ObsEnvPostMono (sfCanonΓL1 L1Mod ro) :=
  v2Obs_foldFnEnv_postMono (fun _ _ _ _ _ _ _ _ _ h => h.elim) L1Mod.fns

/-- `sfCanonΓL1 L1Mod ro` satisfies `v2ObsEnvAll` whenever all functions in `L1Mod` are `Wf`. -/
theorem sfCanonΓL1_all (L1Mod : Module) (ro : RoState) (hwf : ∀ f ∈ L1Mod.fns, f.Wf) :
    v2ObsEnvAll (sfCanonΓL1 L1Mod ro) :=
  v2Obs_foldFnEnv_all sfBotCodeSpec_mono sfBotCodeSpec_all
    (fun _ _ _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ _ _ h => h.elim)
    (fun {_} hne _ _ _ _ _ _ _ hAll => let ⟨i0⟩ := hne; (hAll i0).elim) L1Mod.fns hwf

/-- `sfCanonΓL1 lkSfRtLiveMod ro` unconditionally satisfies `v2ObsEnvAll`. -/
theorem sfCanonΓL1_rtLive_all (ro : RoState) :
    v2ObsEnvAll (sfCanonΓL1 lkSfRtLiveMod ro) :=
  @sfCanonΓL1_all lkSfRtLiveMod ro (fun f hf => lkSfRtLive_fns_wf f hf)

/-- `sfCanonΓ1bPlain L1Mod ro` satisfies `v2ObsEnvPostMono`. -/
theorem sfCanonΓ1bPlain_postMono (L1Mod : Module) (ro : RoState) :
    v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) :=
  v2Obs_foldFnEnv_postMono (sfCanonΓL1_postMono L1Mod ro) lkSfAccHookMod.fns

/-- `sfCanonΓ1bPlain L1Mod ro` satisfies `v2ObsEnvAll` whenever all functions in `L1Mod`
are `Wf`. -/
theorem sfCanonΓ1bPlain_all (L1Mod : Module) (ro : RoState) (hwf : ∀ f ∈ L1Mod.fns, f.Wf) :
    v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) :=
  v2Obs_foldFnEnv_all sfBotCodeSpec_mono sfBotCodeSpec_all
    (sfCanonΓL1_postMono L1Mod ro)
    (v2Obs_envXFree_to_xMono (foldFnEnv_xFree ro sfBotCodeSpec _ L1Mod.fns))
    (sfCanonΓL1_all L1Mod ro hwf)
    lkSfAccHookMod.fns lkSfAccHook_fns_wf

/-- `sfV2IndPreEnv ro sfBotCodeSpec Γ₀` preserves `v2ObsEnvPostMono`. -/
theorem sfV2IndPreEnv_postMono (ro : RoState) {Γ₀ : Env} (hM : v2ObsEnvPostMono Γ₀) :
    v2ObsEnvPostMono (sfV2IndPreEnv ro sfBotCodeSpec Γ₀) :=
  v2Obs_foldFnEnv_postMono hM sfV2IndPreFns

/-- `sfV2IndPreEnv ro sfBotCodeSpec Γ₀` satisfies `v2ObsEnvXMono`. -/
theorem sfV2IndPreEnv_xMono (ro : RoState) (Γ₀ : Env) :
    v2ObsEnvXMono (sfV2IndPreEnv ro sfBotCodeSpec Γ₀) :=
  v2Obs_envXFree_to_xMono (foldFnEnv_xFree ro sfBotCodeSpec Γ₀ sfV2IndPreFns)

/-- `sfV2IndPreEnv ro sfBotCodeSpec Γ₀` satisfies `v2ObsEnvAll` for any monotone/all base `Γ₀`. -/
theorem sfV2IndPreEnv_all (ro : RoState) {Γ₀ : Env}
    (hM : v2ObsEnvPostMono Γ₀) (hX : v2ObsEnvXMono Γ₀) (hA : v2ObsEnvAll Γ₀) :
    v2ObsEnvAll (sfV2IndPreEnv ro sfBotCodeSpec Γ₀) :=
  v2Obs_foldFnEnv_all sfBotCodeSpec_mono sfBotCodeSpec_all hM hX hA sfV2IndPreFns sfV2IndPreFns_wf

/-- `sfV2IndPreEnv ro sfBotCodeSpec Γ₀` satisfies binary `v2ObsEnvConj`. -/
theorem sfV2IndPreEnv_conj (ro : RoState) {Γ₀ : Env}
    (hM : v2ObsEnvPostMono Γ₀) (hX : v2ObsEnvXMono Γ₀) (hA : v2ObsEnvAll Γ₀) :
    v2ObsEnvConj (sfV2IndPreEnv ro sfBotCodeSpec Γ₀) :=
  v2ObsEnvAll_to_conj (sfV2IndPreEnv_postMono ro hM) (sfV2IndPreEnv_all ro hM hX hA)

/-- Canonical `sfV2IndPreEnv` directly beneath `lk_sf_v2_ad_add_inductive` in `sfV2IndCanonΓ`. -/
@[expose] def sfV2IndCanonPreEnv (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Env :=
  sfV2IndPreEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro)

/-- `sfV2IndCanonPreEnv` satisfies `v2ObsEnvPostMono`. -/
theorem sfV2IndCanonPreEnv_postMono (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    v2ObsEnvPostMono (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
  sfV2IndPreEnv_postMono ro
    (v2Obs_extendSemEnv_postMono hSemM (sfCanonΓ1bPlain_postMono L1Mod ro))

/-- `sfV2IndCanonPreEnv` satisfies `v2ObsEnvAll`. -/
theorem sfV2IndCanonPreEnv_all (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    v2ObsEnvAll (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hM2 : v2ObsEnvPostMono (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) :=
    v2Obs_extendSemEnv_postMono hSemM (sfCanonΓ1bPlain_postMono L1Mod ro)
  have hX2 : v2ObsEnvXMono (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) :=
    v2Obs_envXFree_to_xMono (extendSemEnv_xFree _ _ _)
  have hA2 : v2ObsEnvAll (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) :=
    v2Obs_extendSemEnv_all hSemA (sfCanonΓ1bPlain_all L1Mod ro hL1Wf)
  intro ι hne g as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  unfold sfV2IndCanonPreEnv at hAll ⊢
  exact sfV2IndPreEnv_all ro hM2 hX2 hA2 hAll

/-- `sfV2IndCanonPreEnv` satisfies binary `v2ObsEnvConj`. -/
theorem sfV2IndCanonPreEnv_conj (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    v2ObsEnvConj (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
  v2ObsEnvAll_to_conj
    (sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM)
    (sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA)

/-- `sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)` embeds into `sfV2IndCanonPreEnv`. -/
theorem sfV2IndPreEnv_l1l2_le_canon {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    Env.le (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
  sfV2IndPreEnv_mono
    (sfV2IndL1L2Base_le_sfCanonΓ2Plain deps api hL2Sub ro hL1Le hB128)

/-- Direct `MR 130` entry `lk_sf_v2_ad_add_inductive` WP over `sfV2IndCanonPreEnv`. -/
theorem sfV2IndCanonΓ_has_ad_add_inductive_canon (L1Mod L2PlainMod : Module)
    (semL2Plain : Env → Env) (ro : RoState) :
    (sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_v2_ad_add_inductive"
      (v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
  intro xs m Q X hs
  unfold sfV2IndCanonΓ
    _root_.LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase.sfV2SimpleIndEnv
  have hx : EnvXFree (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) :=
    extendSemEnv_xFree _ _ _
  rw [sfV2Ind_split32_eq, foldFnEnv_append _ _ hx, foldFnEnv, foldFnEnv]
  dsimp only [extendFnEnv]
  have hnm : "lk_sf_v2_ad_add_inductive" = lk_sf_v2_ad_add_inductive.name := rfl
  rw [ite_eq_left hnm]
  refine ⟨rfl, rfl, func_wp_to_wpRoInd
    (lk_sf_v2_ad_add_inductive_wp (v2EnvSub_refl _) xs m Q _ hs)⟩

/-! ## 2. Semantic Layer-1 Level / Name / Env Bridges -/

/-- Pure `LkLevel.isNeverZero` to `VLevel.IsNotZero` bridge across `lkLevelToVLevel`. -/
theorem lkLevel_isNeverZero_to_vLevel {lps : List LkName} :
    ∀ {u : LkLevel} {vl : VLevel},
      lkLevelToVLevel lps u = some vl → u.isNeverZero = true → vl.IsNotZero
  | .zero, _, _, h => by simp [LkLevel.isNeverZero] at h
  | .succ u, _, htr, _ => by
    simp only [lkLevelToVLevel] at htr
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at htr; cases htr
    | some v =>
      rw [hu] at htr; cases htr; exact VLevel.isNotZero_succ v
  | .max a b, _, htr, h => by
    simp only [lkLevelToVLevel] at htr
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at htr; cases htr
    | some va =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at htr; cases htr
      | some vb =>
        rw [ha, hb] at htr; cases htr
        simp only [LkLevel.isNeverZero, Bool.or_eq_true] at h
        rcases h with ha' | hb'
        · exact VLevel.isNotZero_max_left (lkLevel_isNeverZero_to_vLevel ha ha')
        · exact VLevel.isNotZero_max_right (lkLevel_isNeverZero_to_vLevel hb hb')
  | .imax a b, _, htr, h => by
    simp only [lkLevelToVLevel] at htr
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at htr; cases htr
    | some va =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at htr; cases htr
      | some vb =>
        rw [ha, hb] at htr; cases htr
        simp only [LkLevel.isNeverZero] at h
        have hvb := lkLevel_isNeverZero_to_vLevel hb h
        intro v
        have hpos := hvb v
        simp only [VLevel.eval]
        rw [ite_eq_right (Nat.ne_of_gt hpos)]
        exact Nat.lt_of_lt_of_le hpos (Nat.le_max_right _ _)
  | .param _, _, _, h => by simp [LkLevel.isNeverZero] at h
  | .mvar _, _, _, h => by simp [LkLevel.isNeverZero] at h

/-- Pure `LkLevel.isAlwaysZero` to `VLevel.IsZero` bridge across `lkLevelToVLevel`. -/
theorem lkLevel_isAlwaysZero_to_vLevel {lps : List LkName} :
    ∀ {u : LkLevel} {vl : VLevel},
      lkLevelToVLevel lps u = some vl → u.isAlwaysZero = true → vl.IsZero
  | .zero, _, htr, _ => by
    simp only [lkLevelToVLevel] at htr; cases htr; exact VLevel.isZero_zero
  | .succ _, _, _, h => by simp [LkLevel.isAlwaysZero] at h
  | .max a b, _, htr, h => by
    simp only [lkLevelToVLevel] at htr
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at htr; cases htr
    | some va =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at htr; cases htr
      | some vb =>
        rw [ha, hb] at htr; cases htr
        simp only [LkLevel.isAlwaysZero, Bool.and_eq_true] at h
        have hva := lkLevel_isAlwaysZero_to_vLevel ha h.1
        have hvb := lkLevel_isAlwaysZero_to_vLevel hb h.2
        intro v; simp [VLevel.eval, hva v, hvb v]
  | .imax a b, _, htr, h => by
    simp only [lkLevelToVLevel] at htr
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at htr; cases htr
    | some va =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at htr; cases htr
      | some vb =>
        rw [ha, hb] at htr; cases htr
        simp only [LkLevel.isAlwaysZero] at h
        have hvb := lkLevel_isAlwaysZero_to_vLevel hb h
        exact VLevel.imax_of_isZero hvb
  | .param _, _, _, h => by simp [LkLevel.isAlwaysZero] at h
  | .mvar _, _, _, h => by simp [LkLevel.isAlwaysZero] at h

/-- `LkName.str nm "rec".toUTF8.toList` coincides with
`vNameToLkName (lkNameToVName nm).mkRec`. -/
theorem lkMkRecName_eq_vNameMkRec (nm : LkName) :
    LkName.str nm "rec".toUTF8.toList = vNameToLkName (lkNameToVName nm).mkRec := by
  have hInv : ∀ n : LkName, vNameToLkName (lkNameToVName n) = n := by
    intro n; induction n with
    | anonymous => rfl
    | str p s ih => simp [lkNameToVName, vNameToLkName, ih]
    | num p k ih => simp [lkNameToVName, vNameToLkName, ih]
  simp [VName.mkRec, VName.appendStr, vNameToLkName, hInv]

/-- Pure-`Prop` local hash-table alignment between `LkDecodeEnvData` and `LkEnv`:
every lookup in `ed.slots` agrees with `(lkenv.find? nm).isSome`. -/
@[expose] def V2IndObsEnvTableAligned (m : Mem 64) (ed : LkDecodeEnvData) (lkenv : LkEnv) : Prop :=
  if ed.cap ≠ 0#64 ∧ ed.es ≠ 0#64 then
    ∃ (kns : Nat → Option LkName) (Rs : Mem 64 → Prop),
      (ed.cap &&& (ed.cap - 1#64)) = 0#64 ∧ ed.cap.toNat < 2 ^ 59 ∧
      ed.slots.length = ed.cap.toNat ∧
      (lkEnvSlots ed.es ed.slots ⋆ Rs) m ∧
      LkEnvSlotsMeta m ed.slots kns ∧
      ∀ nm : LkName,
        (match lkEnvFindSlot ed.slots kns nm.hash nm (ed.cap - 1#64)
            (nm.hash &&& (ed.cap - 1#64)) ed.cap.toNat with
          | some j => (ed.slots[j]!).cinfo ≠ 0#64
          | none => False) ↔ (lkenv.find? nm).isSome = true
  else
    ∀ nm : LkName, lkenv.find? nm = none

/-- Pure-`Prop` caller-side std3 hook & flag discipline on an inductive candidate `(lps, np, lkIt)`:
enforces `NoQuotShadow` (checked by `lk_sf_v2_check_std3_decl` in `KernelV2.lean:1438-1443`),
`LkInductHookSafe` (`Eq`/`Iff`/`Nonempty`/`False`), and `hasLargeElim = false → isK = false`
(guarding `SimpleInductV2.lean:1569` pending the 1-line C0 fix). -/
@[expose] def V2IndObsHookGuard (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (np : Nat) (lkIt : LkInductiveType) : Prop :=
  lkNameToVName lkIt.name ≠ vNameQuot ∧
  lkNameToVName lkIt.name ≠ vNameQuotMk ∧
  (∀ c ∈ lkIt.ctors, lkNameToVName c.name ≠ vNameQuot ∧ lkNameToVName c.name ≠ vNameQuotMk) ∧
  LkInductHookSafe lkenv env lps np [lkIt] ∧
  (lkIt.hasLargeElim = false → lkIt.isK = false)

/-- Pure-`Prop` universe-bounded `HasTypeCastB` telescope well-formedness at valuation `v`
(direct output of `MR 123` `sfTcAll7CicIn` without requiring cast elimination). -/
@[expose] def V2IndObsTeleWFCastB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ tele : List VExpr) : Prop :=
  match tele with
  | [] => True
  | A :: rest =>
      (∃ u : VLevel, InBound (u.eval v) ∧ HasTypeCastB InBound bud env oc U v Γ A (.sort u)) ∧
      V2IndObsTeleWFCastB InBound bud env oc U v (A :: Γ) rest

/-- Lift `V2IndObsTeleWFCastB` to `VTelescopeWFB` under a cast-to-`HasTypeB` bridge on sorts. -/
theorem v2IndObsTeleWFCastB_to_teleWFB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    (hCast : ∀ {Γ A u}, InBound (u.eval v) →
      HasTypeCastB InBound bud env oc U v Γ A (.sort u) →
      HasTypeB InBound bud env U v Γ A (.sort u)) :
    ∀ {Γ tele : List VExpr},
      V2IndObsTeleWFCastB InBound bud env oc U v Γ tele →
      VTelescopeWFB InBound bud env U v Γ tele
  | _, [], _ => .nil
  | _, _ :: _, ⟨⟨_, hBu, hTy⟩, hRest⟩ =>
    .cons hBu (hCast hBu hTy) (v2IndObsTeleWFCastB_to_teleWFB hCast hRest)

/-- Pure-`Prop` `A`-polymorphic, `x'`-free `lk_tc_ensure_sort` soundness at fuel `fl`:
given ANY well-typed `e' : A` (not necessarily typed by a syntactic `.sort w`, and needing no
inhabitant `x' : e'`), a non-null return `r ≠ 0#64` realizes `.sort uE` with `u'.WF lps.length`,
`lkLevelToVLevel lps uE = some u'`, `InBound (u'.eval v)`, and
`IsDefEqCastB ... e' (.sort u') A`. -/
@[expose] def V2IndObsEnsureSortSound {Frame : Type} (InBound : Nat → Prop) (bud : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (fl : Nat) (Γ : Env) : Prop :=
  ∀ {H S Fr k Δ lps e s e' A m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    Γ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') A)) X

/-- Pure-`Prop` `MR 123` (`M = 0, fl = 128`) multi-`(tc, v)` TC soundness bundle in `Γ` across
all valuations `us` in `okInd` (combining `sfTcAll7CicIn` and `V2IndObsEnsureSortSound`). -/
@[expose] def V2IndObsTcFamily {Frame : Type} (InBound : Nat → Prop) (budSub : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (okInd : List Nat → Prop)
    (okV : List LkName → Prop)
    (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop) (Γ : Env) : Prop :=
  (∃ us0, us0.length = lps.length ∧ okInd us0) ∧
  okV lps ∧
  ∀ (us : List Nat), us.length = lps.length → okInd us →
    let v := fun i => us.getD i 0
    TcCastMeta InBound budSub env oc lkenv ∧
    ∀ tc : BitVec 64,
      sfTcAll7CicIn InBound budSub env oc lkenv v okV tc (invH v tc) 128 Γ ∧
      V2IndObsEnsureSortSound InBound budSub env oc lkenv v okV tc (invH v tc) 128 Γ

end

private theorem v2Obs_ext_mem_by_any (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem v2Obs_ensureSortCore_anyTy
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hwhnf : ∀ {H S Fr k Δ lps e eE e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ eE → TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf"
        t3 tExpE (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' s A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core"
      t4 tExpE (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlc, hcoh, htrE⟩ := hd
  have hmem : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hlt : kBudget M k 2 (lkMDataDepth eE) ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm hdE)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec]
  refine cCall_fullRec_ext (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (v2Obs_ext_mem_by_any _ (by decide))
    (hs.tag_ok H Fr Δ lps k e eE m _ hm hdE fun t m1 hm1 h3 _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; by_cases ht : t = 3#32
  · rw [ite_eq_left ht]; obtain ⟨uE, rfl⟩ := h3 ht
    cases htrE with
    | sort huL =>
      have hBu : InBound (VLevel.eval v _) := hmE.inBound_wf.2.2 (Nat.le_succ _) (hmE.sort_inv heT)
      exact cCall_fullRec_ext (ex := Extern.mk "lk_inc" [i64] [])
        (v2Obs_ext_mem_by_any _ (by decide))
        (hs.inc_ok H S Fr Δ lps k e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
          fun H2 m2 hbr2 hfrE hm2 =>
            hQ true e 0#32 H2 m2 hbr2 hm2 fun _ =>
              ⟨hfrE, uE, _, lkLevelToVLevel_wf huL,
               liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE, huL, hBu, heT⟩)
  · rw [ite_eq_right ht]
    refine cCall_fullRec_fn hlt hmemW
      (hwhnf hk hv hm1 hfp hSe hdE hlc hcoh htrE heT fun ok nw err H2 m2 hbr2 hm2 hnw => ?_)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hQ false 0#64 err H2 m2 hbr2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrNw, nw', ⟨nwE, hdnwE, _, _, htrNw⟩, hdeq⟩ := hnw rfl
      refine cCall_fullRec_ext (ex := Extern.mk "lk_obj_tag" [i64] [i32])
        (v2Obs_ext_mem_by_any _ (by decide))
        (hs.tag_ok H2 Fr Δ lps k nw nwE m2 _ hm2 hdnwE fun t2 m3 hm3 h3' _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2]; obtain ⟨uE, rfl⟩ := h3' ht2
        cases htrNw with
        | sort huL =>
          have hBu := hmE.inBound_wf.2.2 (Nat.le_succ _) (hmE.sort_inv (IsDefEqCastB.refl_r hdeq))
          exact hQ true nw 0#32 H2 m3 hbr2 hm3 fun _ =>
            ⟨hfrNw, uE, _, lkLevelToVLevel_wf huL, hdnwE, huL, hBu, hdeq⟩
      · rw [ite_eq_right ht2]
        have hfp2 := liveFootprint_mono_on hfp hbr2.1
        let Snw := HeapReach H2 (fun p => S p ∨ p = nw)
        have hfpSnw : LiveFootprint H2 Snw :=
          liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
            hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdnwE)
        refine fullFailH hs hm3 hfpSnw (hSs.elim Or.inl (hfp2.2 s)) (Or.inl rfl) (Or.inl rfl)
          fun ec H4' m4 hbr4' hm4 => ?_
        have hfrNw4 := freshOwnedH_comp_borrow hfp (fun _ hp => TwoZoneReach.root (Or.inl hp))
          (TwoZoneReach.root (Or.inr rfl)) (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrNw hbr4'
        exact cCall_fullRec_ext (ex := Extern.mk "lk_dec" [i64, i64] [i32])
          (v2Obs_ext_mem_by_any _ (by decide))
          (hs.dec_drop_ok H4' S Fr Δ lps k nw m4 _ hm4 (liveFootprint_mono_on hfp hfrNw4.1.1)
            hfrNw4.2.1 fun _ H5 m5 hst5 hm5 =>
              hQ false 0#64 ec H5 m5
                (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                  (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrNw4 hst5)
                hm5 fun hc => by cases hc)

private theorem v2Obs_ensureSort_anyTy_m0_fl
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH} (ro : RoState)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (fl : Nat) (hfl : fl ≤ 128) :
    V2IndObsEnsureSortSound InBound bud env oc lkenv v okV tc invH fl (sfV2IndL1L2Base ro) := by
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE fl
  intro H S Fr k Δ lps e s e' A m X hk hv hm hfp hSe hSs hd heT
  have hWrap : lkTcFullRecEnv (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 k 4 0)
      "lean__tc_ensure_sort" t4 tExpE (rt, tc, e, s, ()) m
      (fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') A))
      (fun _ _ _ _ => False) := by
    have hmem : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    have hmemC : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by
        dsimp only [lkTcCoreRecFns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    have hpos := kBudget_pos 0 k 4 0
    rw [show kBudget 0 k 4 0 = (kBudget 0 k 4 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort) hmem ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
    have hlt : kBudget 0 k 3 0 ≤ kBudget 0 k 4 0 - 1 := kBudget_sub1_rank (by omega) (Nat.le_refl _)
    exact cCall_fullRec_fn hlt hmemC
      (v2Obs_ensureSortCore_anyTy hmE hs hfull.whnf_ok hk hv hm hfp hSe hSs hd heT
        fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)
  have hfn : lk_tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hpos5 := kBudget_pos 0 fl 5 0
  have hLe : kBudget 0 k 4 0 ≤ kBudget 0 fl 5 0 - 1 := by
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 4) hk; unfold kBudget at hm1 ⊢; omega
  have hLeMax : kBudget 0 fl 5 0 ≤ kBudget 0 128 6 0 := by
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 5) hfl; unfold kBudget at hm1 ⊢; omega
  refine Or.inr (Or.inr ⟨lk_tc_ensure_sort, hfn, rfl, rfl, rfl, kBudget 0 fl 5 0, hLeMax, ?_⟩)
  rw [show kBudget 0 fl 5 0 = (kBudget 0 fl 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
    (by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
  exact fullWrapExpEH hs hLe lean__tc_ensure_sort
    (lkTcFullRecMod_mem_core (by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    _ rfl hm hfp (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap

public section

/-- Discharge `V2IndObsTcFamily` in `sfV2IndCanonPreEnv` directly from `MR 123`
`sfV2IndL1L2Base_has_tc_all7_m0_fl128` + `v2Obs_ensureSort_anyTy_m0_fl128` +
`sfV2IndPreEnv_l1l2_le_canon`! -/
theorem v2IndObsTcFamily_of_mr123 {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {rt pool stRaw : BitVec 64}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    (hOkV : okV lps)
    (hAllTc : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      TcCastMeta InBound budSub env oc lkenv ∧
      ∀ tc : BitVec 64,
        TcLowerCicInvH Frame InBound budSub env oc lkenv v okV rt pool stRaw tc (invH v tc) 0
          (sfTcCompiledExtEnv sfBotCodeSpec) ∧
        TcLowerDeepInvH Frame InBound budSub env oc lkenv v okV rt pool stRaw tc (invH v tc)
          (sfTcCompiledExtEnv sfBotCodeSpec) ∧
        TcLowerDefEqInvH Frame InBound budSub env oc lkenv v okV rt pool stRaw tc (invH v tc)
          (sfTcCompiledExtEnv sfBotCodeSpec)) :
    V2IndObsTcFamily InBound budSub env oc lkenv lps okInd okV invH
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  refine ⟨hNonEmpty, hOkV, fun us hlen hok => ?_⟩
  obtain ⟨hmE, hLow⟩ := hAllTc us hlen hok
  refine ⟨hmE, fun tc => ?_⟩
  obtain ⟨hs, hdI, hdE⟩ := hLow tc
  have hBase := sfV2IndL1L2Base_has_tc_all7_m0_fl128 ro hmE hs hdI hdE
  have hEsBase : V2IndObsEnsureSortSound InBound budSub env oc lkenv (fun i => us.getD i 0) okV tc
      (invH (fun i => us.getD i 0) tc) 128 (sfV2IndL1L2Base ro) :=
    v2Obs_ensureSort_anyTy_m0_fl ro hmE hs hdI hdE 128 (Nat.le_refl 128)
  have hLe : Env.le (sfV2IndL1L2Base ro) (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
    fun g as bs xs m Q X h =>
      sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 g as bs xs m Q X
        (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec g as bs xs m Q X h)
  exact ⟨sfTcAll7CicIn_mono hLe hBase,
    fun hk hv hm hfp hSe hSs hd heT => hLe _ _ _ _ _ _ _ (hEsBase hk hv hm hfp hSe hSs hd heT)⟩

/-! ## 3. Honest Pure-`Prop` Entry & Stage 0–2 State Invariants -/

/-- Decidable syntactic Pi-sort spine check (`∀ ..., Sort u`) on `LkExpr`: every node on the
spine has tag `7` (`.forallE`) or tag `3` (`.sort`), hitting compiled `lean__tc_whnf`'s instant
easy-tag fast path! -/
@[expose] def v2ObsIsPiSort : LkExpr → Bool
  | .forallE _ _ b _ => v2ObsIsPiSort b
  | .sort _ => true
  | _ => false

theorem v2Obs_isPiSort_instPure {s : List LkExpr} {f : Bool} :
    ∀ {e : LkExpr} {off : Nat},
      v2ObsIsPiSort e = true → v2ObsIsPiSort (e.instantiatePure off s f) = true
  | .forallE _ _ bd _, off, h => by
    unfold LkExpr.instantiatePure
    by_cases hs : s.isEmpty
    · rw [ite_eq_left hs]; exact h
    · rw [ite_eq_right hs]; dsimp only [v2ObsIsPiSort]
      exact v2Obs_isPiSort_instPure (e := bd) (off := off + 1) h
  | .sort _, _, _ => by unfold LkExpr.instantiatePure; split <;> rfl
  | .bvar _, _, h | .fvar _, _, h | .mvar _, _, h | .const _ _, _, h | .app _ _, _, h
  | .lam _ _ _ _, _, h | .letE _ _ _ _ _, _, h | .lit _, _, h | .mdata _ _, _, h
  | .proj _ _ _, _, h => by cases h

/-- Pure structural constant-occurrence predicate on `LkExpr` mirroring compiled
`lk_v2_ind_has_occ(rt, pool, ind_name, e)`. -/
@[expose] def v2Obs_lkExprHasOcc (nm : LkName) : LkExpr → Bool
  | .const cn _ => cn == nm
  | .app f a => v2Obs_lkExprHasOcc nm f || v2Obs_lkExprHasOcc nm a
  | .lam _ d b _ => v2Obs_lkExprHasOcc nm d || v2Obs_lkExprHasOcc nm b
  | .forallE _ d b _ => v2Obs_lkExprHasOcc nm d || v2Obs_lkExprHasOcc nm b
  | .letE _ t v b _ =>
      v2Obs_lkExprHasOcc nm t || v2Obs_lkExprHasOcc nm v || v2Obs_lkExprHasOcc nm b
  | .mdata _ e => v2Obs_lkExprHasOcc nm e
  | .proj _ _ e => v2Obs_lkExprHasOcc nm e
  | _ => false

/-- Pure `Prop`: `x` occurs as a `forallE` domain along the spine of `e`. -/
@[expose] def v2Obs_inForallDom : LkExpr → LkExpr → Prop
  | .forallE _ d b _, x => x = d ∨ v2Obs_inForallDom b x
  | _, _ => False

/-- Value-tracking `lk_v2_ind_has_occ` spec extending `lkV2IndHasOccSpec` with
`res = 0#32 → v2Obs_lkExprHasOcc indNm eE = false` (discharged constructively from
`v2Obs_hasOcc_walk` + `V2IndObsPosHelperCallees`!). -/
@[expose] def v2ObsHasOccValSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, indNmP, e, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (indNm : LkName) (eE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H indNmP indNm ∧ HeapReach H (rcSupp R) indNmP ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (res = 0#32 → v2Obs_lkExprHasOcc indNm eE = false) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (res, ()) m'

/-- Exact `cdecl` type binding `(fid : tyE)` inside a live `lctxNodes` chain. -/
@[expose] def v2ObsLctxFvarTy (H : LkHeapMap) (lctxNodes : List (BitVec 64))
    (fid : LkName) (tyE : LkExpr) : Prop :=
  ∃ (p dp np idxp fidp unp typ : BitVec 64) (idx : Nat) (un : LkName) (bi : LkBinderInfo),
    p ∈ lctxNodes ∧
    LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
    LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
    LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧ LiveExprIn H typ tyE

/-- Freshness invariant for name-generator prefix `pfxNm` at counter `ngIdx` over `lctxNodes`:
every `lctx` entry whose fvar has the form `.num pfxNm k` satisfies `k < ngIdx.toNat`. -/
@[expose] def v2ObsLctxFreshAt (pfxNm : LkName) (ngIdx : BitVec 64)
    (H : LkHeapMap) (lctxNodes : List (BitVec 64)) : Prop :=
  ∀ p ∈ lctxNodes, ∀ dp np hval fid,
    LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] hval →
    LiveLctxEntryMemSafe H dp fid →
    ∀ k, fid = .num pfxNm k → k < ngIdx.toNat

/-- Unique-fvar-name invariant on `lctxNodes`: distinct nodes in `lctxNodes` carry distinct fvar
names (so `lk_lctx_find_decl` uniquely recovers the exact `cdecl` for any live fvar!). -/
@[expose] def v2ObsLctxNoDup (H : LkHeapMap) (lctxNodes : List (BitVec 64)) : Prop :=
  ∀ p1 ∈ lctxNodes, ∀ p2 ∈ lctxNodes, ∀ dp1 np1 h1 dp2 np2 h2 fid,
    LkTwoZoneCtor H LkPersistMap.empty p1 0 [dp1, np1] h1 →
    LiveLctxEntryMemSafe H dp1 fid →
    LkTwoZoneCtor H LkPersistMap.empty p2 0 [dp2, np2] h2 →
    LiveLctxEntryMemSafe H dp2 fid →
    p1 = p2

private theorem v2Obs_lctxChain_reach_base {H : LkHeapMap} {R : BitVec 64 → Prop} :
    ∀ {ns : List (BitVec 64)} {cur : BitVec 64},
      LiveLctxChainMemSafe H ns cur → (cur ≠ 1#64 → HeapReach H R cur) →
      ∀ q ∈ ns, HeapReach H R q
  | [], _, .nil, _, _, hq => nomatch hq
  | p :: rest, _, .cons _ hc0 _ hrest, hr, q, hq => by
    have hpNe1 : p ≠ 1#64 := fun h => by
      have hs := hc0.2.1; rw [h] at hs; simp [isTaggedScalar] at hs
    have hpR : HeapReach H R p := hr hpNe1
    rcases List.mem_cons.mp hq with rfl | hqr
    · exact hpR
    · have ⟨eNp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc0 (k := 1) (by simp) (by simp)
      exact v2Obs_lctxChain_reach_base hrest (fun _ => TwoZoneReach.step hpR eNp) q hqr

private theorem v2Obs_lctxChain_entry_at {H : LkHeapMap} :
    ∀ {ns : List (BitVec 64)} {cur : BitVec 64},
      LiveLctxChainMemSafe H ns cur → ∀ p ∈ ns,
        ∃ dp np fid, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
          LiveLctxEntryMemSafe H dp fid
  | [], _, .nil, _, hp => nomatch hp
  | _ :: _, _, .cons _ hc hEnt htl, p, hp =>
    (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, _, _, hc, hEnt⟩)
      (v2Obs_lctxChain_entry_at htl p)

private theorem v2Obs_twoZoneCtor_rev_leOn {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {p : BitVec 64} {tg1 tg2 : Nat} {os1 os2 : List (BitVec 64)} {sc1 sc2 : List UInt8}
    (hle : LkHeapLeOn S H H') (hp : S p)
    (hc1 : LkTwoZoneCtor H LkPersistMap.empty p tg1 os1 sc1)
    (hc2 : LkTwoZoneCtor H' LkPersistMap.empty p tg2 os2 sc2) :
    tg1 = tg2 ∧ os1 = os2 ∧ sc1 = sc2 := by
  rcases hc1 with ⟨_, _, ⟨o1, ho1, ht1, _, hp1⟩ | ⟨_, hpe, _⟩⟩
  · rcases hc2 with ⟨_, _, ⟨o2, ho2, ht2, _, hp2⟩ | ⟨_, hpe, _⟩⟩
    · obtain ⟨o1', ho1', hpay', htag', _, _⟩ := hle p o1 hp ho1
      rw [ho1'] at ho2; cases ho2
      have hpeq : LkObjPayload.ctor os1 sc1 = LkObjPayload.ctor os2 sc2 :=
        hp1.symm.trans (hpay'.symm.trans hp2)
      injection hpeq with hOs hSc
      exact ⟨by rw [← ht1, ← ht2, htag'], hOs, hSc⟩
    · cases hpe
  · cases hpe

private theorem v2Obs_liveName_det_leOn {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hwf' : LkHeapWf H') :
    ∀ {p : BitVec 64} {n1 n2 : LkName}, S p →
      LiveNameIn H p n1 → LiveNameIn H' p n2 → n1 = n2
  | _, .anonymous, .anonymous, _, _, _ => rfl
  | _, .anonymous, .str _ _, _, h1, ⟨_, _, hc2, _, _⟩ =>
    absurd (h1 ▸ hc2.2.1) (by decide)
  | _, .anonymous, .num _ _, _, h1, ⟨_, _, hc2, _, _⟩ =>
    absurd (h1 ▸ hc2.2.1) (by decide)
  | _, .str _ _, .anonymous, _, ⟨_, _, hc1, _, _⟩, h2 =>
    absurd (h2 ▸ hc1.2.1) (by decide)
  | _, .num _ _, .anonymous, _, ⟨_, _, hc1, _, _⟩, h2 =>
    absurd (h2 ▸ hc1.2.1) (by decide)
  | _, .str _ _, .num _ _, hp, ⟨_, _, hc1, _, _⟩, ⟨_, _, hc2, _, _⟩ =>
    absurd (v2Obs_twoZoneCtor_rev_leOn hle hp hc1 hc2).1 (by decide)
  | _, .num _ _, .str _ _, hp, ⟨_, _, hc1, _, _⟩, ⟨_, _, hc2, _, _⟩ =>
    absurd (v2Obs_twoZoneCtor_rev_leOn hle hp hc1 hc2).1 (by decide)
  | p, .str a1 s1, .str a2 s2, hp, ⟨pp1, sp1, hc1, ha1, hs1⟩, ⟨pp2, sp2, hc2, ha2, hs2⟩ => by
    have ⟨_, hos, _⟩ := v2Obs_twoZoneCtor_rev_leOn hle hp hc1 hc2
    injection hos with hppe htl; injection htl with hspe _
    subst hppe; subst hspe
    have hppS : S pp1 := hcl p pp1 hp (Or.inl ⟨1, [pp1, sp1], _, hc1, List.mem_cons_self⟩)
    have hspS : S sp1 := hcl p sp1 hp (Or.inl ⟨1, [pp1, sp1], _, hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have haEq := v2Obs_liveName_det_leOn hle hcl hwf' hppS ha1 ha2
    have hsEq : s1 = s2 := by
      rcases hs1 with ⟨_, _, _, ⟨o1, _, _, _, ho1, _, hp1, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
      · rcases hs2 with ⟨_, _, _, ⟨o2, _, _, _, ho2, _, hp2, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
        · obtain ⟨o1', ho1', hpay', _, _, _⟩ := hle sp1 o1 hspS ho1
          rw [ho1'] at ho2; cases ho2
          have hpeq := hp1.symm.trans (hpay'.symm.trans hp2)
          injection hpeq with _ _ _ hbs
          exact List.append_inj_left' hbs rfl
        · cases hpe
      · cases hpe
    rw [haEq, hsEq]
  | p, .num a1 k1, .num a2 k2, hp, ⟨pp1, np1, hc1, ha1, hn1⟩, ⟨pp2, np2, hc2, ha2, hn2⟩ => by
    have ⟨_, hos, _⟩ := v2Obs_twoZoneCtor_rev_leOn hle hp hc1 hc2
    injection hos with hppe htl; injection htl with hnpe _
    subst hppe; subst hnpe
    have hppS : S pp1 := hcl p pp1 hp (Or.inl ⟨2, [pp1, np1], _, hc1, List.mem_cons_self⟩)
    have hnpS : S np1 := hcl p np1 hp (Or.inl ⟨2, [pp1, np1], _, hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have haEq := v2Obs_liveName_det_leOn hle hcl hwf' hppS ha1 ha2
    have hkEq : k1 = k2 := by
      have hBoxSc : ∀ x : BitVec 64, isTaggedScalar (lkBox x) = true := fun x => by
        unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
        intro h0
        have hb := congrArg (fun b : BitVec 64 => b.getLsbD 0) h0
        simp at hb
      rcases hn1 with (⟨hk1, rfl⟩ | ⟨_, o1, _, _, _, ls1, _, ho1, _, hp1, _, _, _, _, hv1⟩) |
          ⟨_, _, _, _, hpe, _⟩
      · rcases hn2 with (⟨hk2, hEq⟩ | ⟨_, o2, _, _, _, _, _, ho2, _, _, _, _, _, _, _⟩) |
            ⟨_, _, _, _, hpe, _⟩
        · have hUnb : (lkBox (BitVec.ofNat 64 k1) >>> 1).toNat =
              (lkBox (BitVec.ofNat 64 k2) >>> 1).toNat :=
            congrArg (fun x : BitVec 64 => (x >>> 1).toNat) hEq
          have hStep : ∀ m : Nat, m ≤ lkMaxSmallNat →
              (lkBox (BitVec.ofNat 64 m) >>> 1).toNat = m := fun m hm => by
            have hlt : m < 2 ^ 63 := by unfold lkMaxSmallNat at hm; omega
            have h1 : lkBox (BitVec.ofNat 64 m) >>> 1 = BitVec.ofNat 64 m := by
              unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
              by_cases h63 : i < 63
              · simp; exact fun _ => by omega
              · have hi63 : i = 63 := by omega
                subst hi63
                simp only [Nat.reduceAdd, Nat.lt_irrefl, BitVec.getLsbD_ofNat,
                  Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
                rfl
            rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hStep k1 hk1, hStep k2 hk2] at hUnb; exact hUnb
        · have hwf2 := hwf' _ o2 ho2
          have hsc := hBoxSc (BitVec.ofNat 64 k1)
          rw [hwf2.2] at hsc; cases hsc
        · cases hpe
      · rcases hn2 with (⟨_, hEq⟩ | ⟨_, o2, _, _, _, ls2, _, ho2, _, hp2, _, _, _, _, hv2⟩) |
            ⟨_, _, _, _, hpe, _⟩
        · obtain ⟨o1', ho1', _, _, _, _⟩ := hle np1 o1 hnpS ho1
          have hwf1 := hwf' np1 o1' ho1'
          have hsc := hBoxSc (BitVec.ofNat 64 k2)
          rw [← hEq, hwf1.2] at hsc; cases hsc
        · obtain ⟨o1', ho1', hpay', _, _, _⟩ := hle np1 o1 hnpS ho1
          rw [ho1'] at ho2; cases ho2
          have hpeq := hp1.symm.trans (hpay'.symm.trans hp2)
          injection hpeq with _ _ _ hls; rw [← hv1, ← hv2, hls]
        · cases hpe
      · cases hpe
    rw [haEq, hkEq]

private theorem v2Obs_lctxNode_rev_leOn {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    {lctxNodes : List (BitVec 64)} {lh p dp np : BitVec 64} {hval : List UInt8} {fid : LkName}
    (hle : LkHeapLeOn (HeapReach H R) H H') (hwf' : LkHeapWf H')
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hLhR : lh ≠ 1#64 → HeapReach H R lh) (hp : p ∈ lctxNodes)
    (hc' : LkTwoZoneCtor H' LkPersistMap.empty p 0 [dp, np] hval)
    (hEnt' : LiveLctxEntryMemSafe H' dp fid) :
    ∃ dp0 np0, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp0, np0] (scalarToBytes i64 fid.hash) ∧
      LiveLctxEntryMemSafe H dp0 fid := by
  obtain ⟨dp0, np0, fid0, hc0, hEnt0⟩ := v2Obs_lctxChain_entry_at hLctx p hp
  have hpR := v2Obs_lctxChain_reach_base hLctx hLhR p hp
  have ⟨_, hos, _⟩ := v2Obs_twoZoneCtor_rev_leOn hle hpR hc0 hc'
  injection hos with hdpEq _; subst hdpEq
  have ⟨eDp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc0 (k := 0) (by simp) (by simp)
  have hDpR := TwoZoneReach.step hpR eDp
  have getFidP : ∀ {H0 : LkHeapMap} {dpX : BitVec 64} {fX : LkName},
      LiveLctxEntryMemSafe H0 dpX fX →
      ∃ t os sc fidP, LkTwoZoneCtor H0 LkPersistMap.empty dpX t os sc ∧
        os[1]? = some fidP ∧ LiveNameIn H0 fidP fX := by
    rintro H0 dpX fX (⟨_, fidP, _, _, _, _, _, _, hc, _, hf, _, _⟩ |
        ⟨_, fidP, _, _, _, _, _, _, _, hc, _, hf, _, _, _⟩)
    · exact ⟨0, _, _, fidP, hc, rfl, hf⟩
    · exact ⟨1, _, _, fidP, hc, rfl, hf⟩
  obtain ⟨t0, os0, sc0, fp0, hcD0, hos0, hfp0⟩ := getFidP hEnt0
  obtain ⟨t1, os1, sc1, fp1, hcD1, hos1, hfp1⟩ := getFidP hEnt'
  have ⟨_, hosEq, _⟩ := v2Obs_twoZoneCtor_rev_leOn hle hDpR hcD0 hcD1
  subst hosEq; rw [hos0] at hos1; injection hos1 with hfpEq; subst hfpEq
  have hfpR : HeapReach H R fp0 := TwoZoneReach.step hDpR
    (Or.inl ⟨t0, os0, sc0, hcD0, by
      rcases List.getElem?_eq_some_iff.mp hos0 with ⟨h1, rfl⟩; exact List.getElem_mem h1⟩)
  have hEq := v2Obs_liveName_det_leOn hle (heapClosed_reach H _) hwf' hfpR hfp0 hfp1
  subst hEq; exact ⟨dp0, np0, hc0, hEnt0⟩

/-- Monotonicity of `v2ObsLctxFvarTy` under `LkHeapLeOn` on nodes reachable from `lh`. -/
theorem v2ObsLctxFvarTy_mono {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    {lctxNodes : List (BitVec 64)} {lh : BitVec 64} {fid : LkName} {tyE : LkExpr}
    (hle : LkHeapLeOn (HeapReach H R) H H')
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hLhR : lh ≠ 1#64 → HeapReach H R lh)
    (hTy : v2ObsLctxFvarTy H lctxNodes fid tyE) :
    v2ObsLctxFvarTy H' lctxNodes fid tyE := by
  obtain ⟨p, dp, np, idxp, fidp, unp, typ, idx, un, bi, hpMem, hcP, hcDp, hIdx, hFid, hUn,
    hTyE⟩ := hTy
  have hpR : HeapReach H R p := v2Obs_lctxChain_reach_base hLctx hLhR p hpMem
  have ⟨eDp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 0) (by simp) (by simp)
  have hDpR : HeapReach H R dp := TwoZoneReach.step hpR eDp
  have ⟨e0, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcDp (k := 0) (by simp) (by simp)
  have ⟨e1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcDp (k := 1) (by simp) (by simp)
  have ⟨e2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcDp (k := 2) (by simp) (by simp)
  have ⟨e3, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcDp (k := 3) (by simp) (by simp)
  exact ⟨p, dp, np, idxp, fidp, unp, typ, idx, un, bi, hpMem,
    lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hpR hcP,
    lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hDpR hcDp,
    liveNatIn_mono_on hle (TwoZoneReach.step hDpR e0) hIdx,
    liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hDpR e1) hFid,
    liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hDpR e2) hUn,
    liveExprIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hDpR e3) hTyE⟩

/-- Monotonicity of `v2ObsLctxFreshAt` under `LkHeapLeOn` and non-decreasing `ngIdx`. -/
theorem v2ObsLctxFreshAt_mono {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    {pfxNm : LkName} {ng1 ng2 : BitVec 64} {lctxNodes : List (BitVec 64)} {lh : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H R) H H') (hwf' : LkHeapWf H')
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hLhR : lh ≠ 1#64 → HeapReach H R lh) (hngLe : ng1.toNat ≤ ng2.toNat)
    (hFr : v2ObsLctxFreshAt pfxNm ng1 H lctxNodes) :
    v2ObsLctxFreshAt pfxNm ng2 H' lctxNodes := by
  intro p hp dp np hval fid hc' hEnt' k hk
  obtain ⟨dp0, np0, hc0, hEnt0⟩ := v2Obs_lctxNode_rev_leOn hle hwf' hLctx hLhR hp hc' hEnt'
  exact Nat.lt_of_lt_of_le (hFr p hp dp0 np0 _ fid hc0 hEnt0 k hk) hngLe

/-- Monotonicity of `v2ObsLctxNoDup` under `LkHeapLeOn`. -/
theorem v2ObsLctxNoDup_mono {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    {lctxNodes : List (BitVec 64)} {lh : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H R) H H') (hwf' : LkHeapWf H')
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hLhR : lh ≠ 1#64 → HeapReach H R lh)
    (hNd : v2ObsLctxNoDup H lctxNodes) :
    v2ObsLctxNoDup H' lctxNodes := by
  intro p1 hp1 p2 hp2 dp1 np1 h1 dp2 np2 h2 fid hc1 hEnt1 hc2 hEnt2
  obtain ⟨dp10, np10, hc10, hEnt10⟩ := v2Obs_lctxNode_rev_leOn hle hwf' hLctx hLhR hp1 hc1 hEnt1
  obtain ⟨dp20, np20, hc20, hEnt20⟩ := v2Obs_lctxNode_rev_leOn hle hwf' hLctx hLhR hp2 hc2 hEnt2
  exact hNd p1 hp1 p2 hp2 dp10 np10 _ dp20 np20 _ fid hc10 hEnt10 hc20 hEnt20

/-- Parameter `lctx` domain-type invariant: `par[0..params.length)` are distinct fvars `parFids`
with live `cdecl` domain types `parDomEs` in `lctxN` translating to `params`! -/
@[expose] def V2IndObsParLctxOk (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (params : List VExpr) (H : LkHeapMap) (lctxN par : List (BitVec 64)) : Prop :=
  ∃ (parFids : List LkName) (parDomEs : List LkExpr),
    parFids.length = params.length ∧ parDomEs.length = params.length ∧ parFids.Nodup ∧
    (∀ k (hk : k < params.length) (hkl : k < par.length) (hkf : k < parFids.length)
        (hkd : k < parDomEs.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
      TrExprS env lkenv lps
        ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        (parDomEs[k]'hkd) (params[k]'hk))

/-- Monotonicity of `V2IndObsParLctxOk` under `LkHeapLeOn`. -/
theorem v2Obs_parLctxOk_mono {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {params : List VExpr} {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    {lctxN par : List (BitVec 64)} {lh : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H R) H H')
    (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hLhR : lh ≠ 1#64 → HeapReach H R lh)
    (hParR : ∀ k (_hk : k < params.length) (hkl : k < par.length), HeapReach H R (par[k]'hkl))
    (hOk : V2IndObsParLctxOk env lkenv lps params H lctxN par) :
    V2IndObsParLctxOk env lkenv lps params H' lctxN par := by
  obtain ⟨parFids, parDomEs, hfL, hdL, hnd, hEach⟩ := hOk
  refine ⟨parFids, parDomEs, hfL, hdL, hnd, fun k hk hkl hkf hkd => ?_⟩
  obtain ⟨hFv, hTy, hTr⟩ := hEach k hk hkl hkf hkd
  exact ⟨liveExprIn_mono_on hle (heapClosed_reach H _) (hParR k hk hkl) hFv,
    v2ObsLctxFvarTy_mono hle hLctx hLhR hTy, hTr⟩

/-- Pure-`Prop` Stage-5/6 scratch-array slice of `LkSimpleIndSt` (`ti`, `ui`, `bu`, `uv`, `vv`,
`xs`, `rules_arr`). -/
@[expose] def v2ObsRecScratchMem (st : BitVec 64) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  fun m => ∃ ti ui bu uv vv xs ra : List (BitVec 64),
    ti.length = 16 ∧ ui.length = 16 ∧ bu.length = 64 ∧ uv.length = 64 ∧
    vv.length = 64 ∧ xs.length = 32 ∧ ra.length = 64 ∧
    (array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆
     array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
     array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆
     array64 (st + 4400#64) ra ⋆ F) m

/-- Pure-`Prop` Stage-3/4/5/6 tail-frame slice of `LkSimpleIndSt` (all arrays & counters beyond
Stage 1/2: `seen_ctors`, `n_added`, `added_names`, `indices`, `minors`, plus scratch arrays). -/
@[expose] def v2ObsStage36TailMem (st nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64)
    (indices minors added seenCtors : List (BitVec 64))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
  cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆
  cell64 (st + 256#64) nAdd ⋆ cell64 (st + 264#64) tmpFv ⋆
  array64 (st + 400#64) indices ⋆ array64 (st + 528#64) minors ⋆
  array64 (st + 1040#64) added ⋆ array64 (st + 1584#64) seenCtors ⋆
  v2ObsRecScratchMem st F

/-- Value-tracking `lk_v2_ind_mk_local_for` spec (pure C0: records `v2ObsLctxFvarTy` for `dom`,
freshness `v2ObsLctxFreshAt`, and uniqueness `v2ObsLctxNoDup` — 100% discharged from real
compiled `sfV2IndCanonPreEnv`!). -/
@[expose] def v2ObsMkLocalForValSpec : Spec [i64, i64] [i64] :=
  fun (st, piP, ()) m Q _ =>
    ∃ (rt lh ln pool ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes : List (BitVec 64)) (pfxNm un : LkName) (dom body : LkExpr) (bi : LkBinderInfo)
      (F : Mem 64 → Prop),
      st + 168#64 ≠ 0#64 ∧ st + 192#64 ≠ 0#64 ∧ ngIdx.toNat < 0xFFFFFFFF ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧ LiveNameIn H ngPfx pfxNm ∧
      v2ObsLctxFreshAt pfxNm ngIdx H lctxNodes ∧ v2ObsLctxNoDup H lctxNodes ∧
      LiveExprIn H piP (.forallE un dom body bi) ∧ HeapReach H (rcSupp R) piP ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) ∧
      LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m ∧
      ∀ (fv lh' ln' ng' : BitVec 64) (H' : LkHeapMap) (lctxN' : List (BitVec 64)) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' →
        (ng' = ngIdx ∨ ng' = ngIdx + 1#64) →
        LiveLctxChainMemSafe H' lctxN' lh' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' →
        v2ObsLctxNoDup H' lctxN' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) R))) →
        (fv = 0#64 → lh' = lh ∧ lctxN' = lctxNodes) →
        (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxNodes ∧
          v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid dom ∧
          (∀ fid' ty', v2ObsLctxFvarTy H lctxNodes fid' ty' → fid' ≠ fid)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
         sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng' ⋆ F) m' →
        Q (fv, ()) m'

/-- Easy-tag fast-path spec of `lk_v2_ind_tc_whnf(st, e)` when `v2ObsIsPiSort eE = true` (tag `7`
`.forallE` or tag `3` `.sort`): compiled `lean__tc_whnf` short-circuits immediately returning
`r = e` (`LiveExprIn H' r eE`), 100% discharged from real compiled `sfV2IndCanonPreEnv`! -/
@[expose] def v2ObsWhnfEasySpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e eE ∧ v2ObsIsPiSort eE = true ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE) →
        Q (r, ()) m'

/-- Easy-tag fast-path spec of `lk_v2_ind_tc_ensure_sort(st, e)` when `e` is already `.sort uE`
(tag `3`): compiled `lean__tc_ensure_sort_core` short-circuits immediately returning `se = e`
(`LiveExprIn H' se (.sort uE)`), 100% discharged from real compiled `sfV2IndCanonPreEnv`! -/
@[expose] def v2ObsEnsureSortEasySpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (uE : LkLevel) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e (.sort uE) ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (se : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        (se = 0#64 → tmpErr' ≠ 0#32) →
        (se ≠ 0#64 → tmpErr' = 0#32 ∧ se = e ∧ LiveExprIn H' se (.sort uE)) →
        Q (se, ()) m'

/-- Honest pure-`Prop` entry invariant for `lk_sf_v2_ad_add_inductive`:
combines `MR 159`'s two-zone heap + `sfSafeEnvInv` + `sfSafeTcInv` + `LiveDeclIn` +
`LkNatPairCompat` with `V2IndObsEnvTableAligned` (`envRaw` realizes `lkenv`) and caller-side
`V2IndObsHookGuard` + syntactic Pi-sort `v2ObsIsPiSort lkIt.type = true` (when `declV` is a valid
single-type non-unsafe inductive). -/
@[expose] def V2IndObsEntryInv (env : Spec.VEnv) (lkenv : LkEnv)
    (tcCtx rt pool envRaw decl outErr : BitVec 64)
    (declV : LkDecl) (m : Mem 64) : Prop :=
  ∃ (stRaw hooks mrdP fuelP : BitVec 64) (errP padP oe0 : BitVec 32)
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
    (R0 : Bag) (F : Mem 64 → Prop),
    let outMem : BitVec 32 → Mem 64 → Prop :=
      fun oe => if outErr = 0#64 then emp else cell (t := i32) outErr oe
    let F_call : BitVec 32 → Mem 64 → Prop :=
      fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ outMem oe ⋆ F
    rt ≠ 0#64 ∧ tcCtx ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ decl ≠ 0#64 ∧
    sfSafeEnvInv (H0, ext0) envRaw ed0 ∧ sfSafeTcInv (H0, ext0) stRaw envRaw td0 ∧
    v2EnvRecArityOk (H0, ext0) ed0 ∧ td0.ngIdx.toNat ≤ 0xFFFFFFFF ∧
    LkLiveHeapInv rt H0 m ∧ LkNatPairCompat (LiveNatIn H0) m ∧
    LiveDeclIn H0 decl declV ∧ HeapReach H0 (rcSupp R0) decl ∧
    v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)) ∧
    v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (F_call oe0) ∧
    LkExtFramed ext0
      (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ F_call oe0) ∧
    (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
     td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ F_call oe0) m ∧
    V2IndObsEnvTableAligned m ed0 lkenv ∧
    (∀ lps np lkIt, declV = .inductDecl lps np [lkIt] false →
      V2IndObsHookGuard env lkenv lps np lkIt ∧ v2ObsIsPiSort lkIt.type = true)

/-- Honest Stage-0 state invariant `V2IndObsSt0` immediately after `lk_ngen_init_kernel_fresh`
succeeds inside `lk_sf_v2_ad_add_inductive`: carries initialized `LkSimpleIndSt` fields
(including `v2ObsStage36TailMem`), `lps.Nodup`, `LkInductiveType.Realizes`,
`V2IndObsEnvTableAligned`, `V2IndObsHookGuard`, and `v2ObsIsPiSort lkIt.type = true`. -/
@[expose] def V2IndObsSt0 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType) (m0 : Mem 64) : Prop :=
  lps.Nodup ∧
  v2ObsIsPiSort lkIt.type = true ∧
  ∃ (envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx0 : BitVec 64)
    (isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr0 : BitVec 32)
    (params0 ta seen0 added0 idx0 min0 : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (envData : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
    (pfxNm : LkName) (rest : Bag) (F : Mem 64 → Prop),
    let Rkeep := bagAdd (v2BagOfOptPtr ngPfx) rest
    let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
    nparams.toNat ≤ 16 ∧ nctors.toNat = lkIt.ctors.length ∧
    lkIt.ctors.length ≤ 64 ∧ params0.length = 16 ∧ ta.length = 32 ∧
    seen0.length = 64 ∧ added0.length = 68 ∧ idx0.length = 16 ∧ min0.length = 64 ∧
    ngIdx0.toNat + 5000032 ≤ 0xFFFFFFFF ∧
    LiveLpsIn H0 lparams lps ∧ HeapReach H0 (rcSupp Rkeep) lparams ∧
    LkInductiveType.Realizes H0 LkPersistMap.empty lkIt indType ∧
    HeapReach H0 (rcSupp Rkeep) indType ∧
    LiveNameIn H0 indName lkIt.name ∧ HeapReach H0 (rcSupp rest) indName ∧
    UpNameAt m0 indName lkIt.name ∧
    LiveExprIn H0 origTy lkIt.type ∧ HeapReach H0 (rcSupp Rkeep) origTy ∧
    LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors ∧ HeapReach H0 (rcSupp Rkeep) ctors ∧
    LiveNameIn H0 ngPfx pfxNm ∧
    v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H0 ext0 envData td0 []
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆ F36))) m0 ∧
    V2IndObsEnvTableAligned m0 envData lkenv ∧
    V2IndObsHookGuard env lkenv lps nparams.toNat lkIt

/-- Honest Stage-1 post-state invariant `V2IndObsSt1` immediately after `lk_v2_ind_check_type`
returns `0#32`: retains the FULL Stage-3-ready `v2IndTcPre` + `v2ObsStage36TailMem` state
(`envData`, `lctx`, `ngen` with `+ 5000000`, `parFids`/`Δpar`/`V2IndObsParLctxOk`,
`v2ObsLctxFreshAt`/`v2ObsLctxNoDup`, exact `ic' = .const ...`, `lvls`, `rnm`, `TrExprS ...
lkIt.type`, `V2IndObsEnvTableAligned`, `V2IndObsHookGuard`). -/
@[expose] def V2IndObsSt1 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (_okInd : List Nat → Prop)
    (m1 : Mem 64) : Prop :=
  lps.Nodup ∧
  v2ObsIsPiSort lkIt.type = true ∧
  ∃ (envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx' : BitVec 64)
    (lh' ln' ic' nindices lv' rl' rn' : BitVec 64)
    (isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr' : BitVec 32)
    (par' ta seen0 added0 idx0 min0 : List (BitVec 64))
    (H1 : LkHeapMap) (ext1 : AllocMap) (envData : LkDecodeEnvData) (td1 : LkDecodeTcStateData)
    (lctxN' : List (BitVec 64)) (pfxNm : LkName) (uRes : LkLevel) (parFids : List LkName)
    (Δpar : VLCtx) (rest : Bag) (F : Mem 64 → Prop),
    let Rown := bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest
    let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
    let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
    nparams.toNat ≤ 16 ∧ nparams.toNat = params.length ∧
    nctors.toNat = lkIt.ctors.length ∧ lkIt.ctors.length ≤ 64 ∧
    nindices.toNat = indices.length ∧ nindices.toNat ≤ 16 ∧
    par'.length = 16 ∧ ta.length = 32 ∧ seen0.length = 64 ∧ added0.length = 68 ∧
    idx0.length = 16 ∧ min0.length = 64 ∧ ngIdx'.toNat + 5000000 ≤ 0xFFFFFFFF ∧
    parFids.length = nparams.toNat ∧
    Δpar.toVCtx = params.reverse ∧
    (∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k))) ∧
    (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) ∧
    LiveLpsIn H1 lparams lps ∧ HeapReach H1 (rcSupp Rkeep) lparams ∧
    LkInductiveType.Realizes H1 LkPersistMap.empty lkIt indType ∧
    HeapReach H1 (rcSupp Rkeep) indType ∧
    LiveNameIn H1 indName lkIt.name ∧ HeapReach H1 (rcSupp Rkeep) indName ∧
    LiveExprIn H1 origTy lkIt.type ∧ HeapReach H1 (rcSupp Rkeep) origTy ∧
    LkListRealizes H1 LkPersistMap.empty (LkConstructor.Realizes H1 LkPersistMap.empty)
      lkIt.ctors ctors ∧ HeapReach H1 (rcSupp Rkeep) ctors ∧
    LiveNameIn H1 ngPfx pfxNm ∧
    rn' ≠ 0#64 ∧ LiveNameIn H1 rn' (LkName.str lkIt.name "rec".toUTF8.toList) ∧
    lv' ≠ 0#64 ∧ LiveLevelsIn H1 lv' (lps.map LkLevel.param) ∧
    rl' ≠ 0#64 ∧ LiveLevelIn H1 rl' uRes ∧ HeapReach H1 (rcSupp Rkeep) rl' ∧
    lkLevelToVLevel lps uRes = some resLvl ∧
    ic' ≠ 0#64 ∧ LiveExprIn H1 ic' (.const lkIt.name (lps.map LkLevel.param)) ∧
    (∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length) (hkf : k < parFids.length),
      LiveExprIn H1 (par'[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H1 lctxN' (parFids[k]'hkf)) ∧
    V2IndObsParLctxOk env lkenv lps params H1 lctxN' par' ∧
    v2ObsLctxFreshAt pfxNm ngIdx' H1 lctxN' ∧ v2ObsLctxNoDup H1 lctxN' ∧
    (isNz ≠ 0#32 → resLvl.IsNotZero) ∧
    TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H1 ext1 envData td1 lctxN' Rown
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆ F36))) m1 ∧
    V2IndObsEnvTableAligned m1 envData lkenv ∧
    V2IndObsHookGuard env lkenv lps nparams.toNat lkIt

/-- Honest Stage-2 post-state invariant `V2IndObsSt2` immediately after
`lk_v2_ind_check_flags_and_elim` returns `0#32`: retains ALL of `V2IndObsSt1`'s Stage-3-ready
`v2IndTcPre` + `v2ObsStage36TailMem` + `V2IndObsParLctxOk` + `v2ObsLctxFreshAt` + `v2ObsLctxNoDup`
state, PLUS exact Stage-2 flags, `isK` arity, `isRec = false` domain non-occ, `isImpred →
resLvl.IsZero`, and fresh `elimLvl'` (matching `V2IndObsFullSt2` 1-to-1!). -/
@[expose] def V2IndObsSt2 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (_okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (m2 : Mem 64) : Prop :=
  lps.Nodup ∧
  v2ObsIsPiSort lkIt.type = true ∧
  ∃ (envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx' : BitVec 64)
    (lh' ln' ic' nindices lv' rl' rn' elimLvl' : BitVec 64)
    (isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32)
    (par' ta seen0 added0 idx0 min0 : List (BitVec 64))
    (H2 : LkHeapMap) (ext1 : AllocMap) (envData : LkDecodeEnvData) (td1 : LkDecodeTcStateData)
    (lctxN' : List (BitVec 64)) (pfxNm : LkName) (uRes : LkLevel) (parFids : List LkName)
    (Δpar : VLCtx) (rest : Bag) (F : Mem 64 → Prop),
    let Rown := bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)
    let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
    let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
    nparams.toNat ≤ 16 ∧ nparams.toNat = params.length ∧
    nctors.toNat = lkIt.ctors.length ∧ lkIt.ctors.length ≤ 64 ∧
    nindices.toNat = indices.length ∧ nindices.toNat ≤ 16 ∧
    par'.length = 16 ∧ ta.length = 32 ∧ seen0.length = 64 ∧ added0.length = 68 ∧
    idx0.length = 16 ∧ min0.length = 64 ∧ ngIdx'.toNat + 5000000 ≤ 0xFFFFFFFF ∧
    parFids.length = nparams.toNat ∧
    Δpar.toVCtx = params.reverse ∧
    (∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k))) ∧
    (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) ∧
    LiveLpsIn H2 lparams lps ∧ HeapReach H2 (rcSupp Rkeep) lparams ∧
    LkInductiveType.Realizes H2 LkPersistMap.empty lkIt indType ∧
    HeapReach H2 (rcSupp Rkeep) indType ∧
    LiveNameIn H2 indName lkIt.name ∧ HeapReach H2 (rcSupp Rkeep) indName ∧
    LiveExprIn H2 origTy lkIt.type ∧ HeapReach H2 (rcSupp Rkeep) origTy ∧
    LkListRealizes H2 LkPersistMap.empty (LkConstructor.Realizes H2 LkPersistMap.empty)
      lkIt.ctors ctors ∧ HeapReach H2 (rcSupp Rkeep) ctors ∧
    LiveNameIn H2 ngPfx pfxNm ∧
    rn' ≠ 0#64 ∧ LiveNameIn H2 rn' (LkName.str lkIt.name "rec".toUTF8.toList) ∧
    lv' ≠ 0#64 ∧ LiveLevelsIn H2 lv' (lps.map LkLevel.param) ∧
    rl' ≠ 0#64 ∧ LiveLevelIn H2 rl' uRes ∧ HeapReach H2 (rcSupp Rkeep) rl' ∧
    lkLevelToVLevel lps uRes = some resLvl ∧
    ic' ≠ 0#64 ∧ LiveExprIn H2 ic' (.const lkIt.name (lps.map LkLevel.param)) ∧
    (∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length) (hkf : k < parFids.length),
      LiveExprIn H2 (par'[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H2 lctxN' (parFids[k]'hkf)) ∧
    V2IndObsParLctxOk env lkenv lps params H2 lctxN' par' ∧
    v2ObsLctxFreshAt pfxNm ngIdx' H2 lctxN' ∧ v2ObsLctxNoDup H2 lctxN' ∧
    elimLvl' ≠ 0#64 ∧
    ((hasLEB = false ∧ elimLvl' = 1#64 ∧ LiveLevelIn H2 elimLvl' .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H2 elimLvl' (.param uNm))) ∧
    ((isRec' ≠ 0#32) ↔ isRecB = true) ∧
    ((isImp' ≠ 0#32) ↔ isImpredB = true) ∧
    ((isK' ≠ 0#32) ↔ isKB = true) ∧
    ((hasPrj' ≠ 0#32) ↔ hasProjsB = true) ∧
    ((hasEta' ≠ 0#32) ↔ hasEtaB = true) ∧
    ((hasLE' ≠ 0#32) ↔ hasLEB = true) ∧
    ((isNz ≠ 0#32) ↔ isNotZeroB = true) ∧
    isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
    isImpredB = lkIt.isImpredicative ∧ hasProjsB = lkIt.hasProjections ∧ hasEtaB = lkIt.hasEta ∧
    (isKB = true → ∀ c ∈ lkIt.ctors, v2ForallArity c.type ≤ nparams.toNat) ∧
    (isRecB = false → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
      v2Obs_lkExprHasOcc lkIt.name dom = false) ∧
    (isImpredB = true → resLvl.IsZero) ∧
    (isNotZeroB = true → resLvl.IsNotZero) ∧
    TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H2 ext1 envData td1 lctxN' Rown
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
           cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
           cell (t := i32) (st + 160#64) isRec' ⋆ F36))) m2 ∧
    V2IndObsEnvTableAligned m2 envData lkenv ∧
    V2IndObsHookGuard env lkenv lps nparams.toNat lkIt

/-- Spatial permutation bridging `v2IndTcSliceMem` (with `v2IndPosExtraMem` + `v2CtExtraMem` +
Stage-2 flag cells) and `v2CfSliceMem` (exposing the 18 Stage-2 cells while framing all Stage-3
`envData`/`td`/`lctx`/`ngen`/`params`/`indConst` state cleanly in `F_cf`). -/
theorem v2Obs_tcPre_to_cfSlice_eq {st rt pool envRaw stRaw lh ln ic ngPfx ngIdx nindices lv rl rn
    lparams nparams indType indName origTy ctors nctors elimLvl : BitVec 64}
    {tmpErr isNz isImp isK hasPrj hasEta hasLE isRec : BitVec 32}
    {par ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop} :
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H ext envData td
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CtExtraMem st lparams origTy lv rl rn isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
           cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
           cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
           cell (t := i32) (st + 160#64) isRec ⋆ F))) =
    v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      rl elimLvl isNz isImp isK hasPrj hasEta hasLE isRec nindices
      (td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
       cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lv ⋆
       cell64 (st + 128#64) rn ⋆ cell64 (st + 208#64) nparams ⋆ F) := by
  funext m; apply propext
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem v2CfSliceMem
  constructor <;> intro h <;> fperm h

/-! ## 4. Formal Obstruction Lemma for Unguarded `v2IndHeaderObs` -/

/-- Formal obstruction lemma showing why unguarded `v2IndHeaderObs` (`UnivV2SimpleIndExtractTop`)
forces `∃ lps, lps.Nodup ∧ LpsOk 1#64 lps` from empty memory `∅` alone whenever the 4 entry
pointers are non-null (since `lk_v2_ind_check_dup_lparams` returns `0#32` on scalar `nil = 1#64`
without touching memory). -/
theorem v2IndHeaderObs_nil_forces_lpsOk
    {Γc : Env} {tc_ctx rt pool envPtr declPtr : BitVec 64}
    {LpsOk : BitVec 64 → List LkName → Prop}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    (hTc : tc_ctx ≠ 0#64) (hRt : rt ≠ 0#64) (hEnv : envPtr ≠ 0#64) (hDecl : declPtr ≠ 0#64)
    (hNilRun : Γc "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (pool, 1#64, ()) ∅
      (fun r m' => r.1 = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False))
    (hObs : v2IndHeaderObs Γc tc_ctx rt pool envPtr declPtr LpsOk St0) :
    Γc "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (pool, 1#64, ()) ∅
      (fun r m' => (r.1 = 0#32 ∧ m' = ∅) ∧
        (r.1 = 0#32 → ∃ lps : List LkName, lps.Nodup ∧ LpsOk 1#64 lps))
      (fun _ _ _ _ => False) :=
  hObs.1 1#64 ∅ _ hTc hRt hEnv hDecl hNilRun

end

#assert_std3 v2ObsEnvPostMono
#assert_std3 v2ObsEnvXMono
#assert_std3 v2ObsEnvAll
#assert_std3 v2ObsEnvConj
#assert_std3 v2ObsCodeSpecMono
#assert_std3 v2ObsCodeSpecAll
#assert_std3 v2ObsEnvAll_to_conj
#assert_std3 v2Obs_envXFree_to_xMono
#assert_std3 v2Obs_func_wpRoInd_all
#assert_std3 v2Obs_foldFnEnv_postMono
#assert_std3 v2Obs_foldFnEnv_all
#assert_std3 v2Obs_extendSemEnv_postMono
#assert_std3 v2Obs_extendSemEnv_all
#assert_std3 sfBotCodeSpec_mono
#assert_std3 sfBotCodeSpec_all
#assert_std3 sfV2IndPreFns_wf
#assert_std3 sfCanonΓL1_postMono
#assert_std3 sfCanonΓL1_all
#assert_std3 sfCanonΓL1_rtLive_all
#assert_std3 sfCanonΓ1bPlain_postMono
#assert_std3 sfCanonΓ1bPlain_all
#assert_std3 sfV2IndPreEnv_postMono
#assert_std3 sfV2IndPreEnv_xMono
#assert_std3 sfV2IndPreEnv_all
#assert_std3 sfV2IndPreEnv_conj
#assert_std3 sfV2IndCanonPreEnv
#assert_std3 sfV2IndCanonPreEnv_postMono
#assert_std3 sfV2IndCanonPreEnv_all
#assert_std3 sfV2IndCanonPreEnv_conj
#assert_std3 sfV2IndPreEnv_l1l2_le_canon
#assert_std3 sfV2IndCanonΓ_has_ad_add_inductive_canon
#assert_std3 lkLevel_isNeverZero_to_vLevel
#assert_std3 lkLevel_isAlwaysZero_to_vLevel
#assert_std3 lkMkRecName_eq_vNameMkRec
#assert_std3 V2IndObsEnvTableAligned
#assert_std3 V2IndObsHookGuard
#assert_std3 V2IndObsTeleWFCastB
#assert_std3 v2IndObsTeleWFCastB_to_teleWFB
#assert_std3 V2IndObsEnsureSortSound
#assert_std3 V2IndObsTcFamily
#assert_std3 v2IndObsTcFamily_of_mr123
#assert_std3 v2ObsIsPiSort
#assert_std3 v2Obs_isPiSort_instPure
#assert_std3 v2Obs_lkExprHasOcc
#assert_std3 v2Obs_inForallDom
#assert_std3 v2ObsHasOccValSpec
#assert_std3 v2ObsLctxFvarTy
#assert_std3 v2ObsLctxFreshAt
#assert_std3 v2ObsLctxNoDup
#assert_std3 v2ObsLctxFvarTy_mono
#assert_std3 v2ObsLctxFreshAt_mono
#assert_std3 v2ObsLctxNoDup_mono
#assert_std3 V2IndObsParLctxOk
#assert_std3 v2Obs_parLctxOk_mono
#assert_std3 v2ObsRecScratchMem
#assert_std3 v2ObsStage36TailMem
#assert_std3 v2ObsMkLocalForValSpec
#assert_std3 v2ObsWhnfEasySpec
#assert_std3 v2ObsEnsureSortEasySpec
#assert_std3 V2IndObsEntryInv
#assert_std3 V2IndObsSt0
#assert_std3 V2IndObsSt1
#assert_std3 V2IndObsSt2
#assert_std3 v2Obs_tcPre_to_cfSlice_eq
#assert_std3 v2IndHeaderObs_nil_forces_lpsOk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase
