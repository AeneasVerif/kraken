/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.Spec.Std3CleanCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete Stream Policy Proofs, P0 Vacuity Fix, & C0 Mode-V Enforcement Bridge
(`SingleFile/UnivPolicyEnforceWpAll`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
Wave-E Track `SF-E2c` assembly building on `SingleFile/UnivPolicyEnforceWpBase`:

1. **Concrete `0`-Hyp Policy Proofs & Milestone-2 `sfDecodeFilePure` Parity (`bs_kissat`,
   `bs_kissat_cic`, `sfStreamDefP0`, `bs_cec`, `bs_cec_cic`, `bs_arisca`, `bs_arisca_cic`):**
   - Exact `sfDecodeFilePure` parity for `bs_cec`, `bs_cec_cic`, `bs_arisca`, `bs_arisca_cic`.
   - Unconditional (`0` hyps!) `sfCheckStreamPolicyBool = true` and step-indexed
     `SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty` on ALL `7` streams, plus
     `sfUnivStreamPolicyOk LkAxiomIsCanonStd3 sfStreamDefP0`.
   - Negative witnesses (`0` hyps): `sfCheckStreamPolicyBool bs_kissat_sorry = false`,
     `sfCheckStreamPolicyBool bs_kissat_bad_hdr = false`, and adversarial rejections (`axiom evil`,
     spoofed `propext`, spoofed `False | mk`, `Sort 7`, `.quotDecl` before `Eq`).
   - **Formal P0 Obstruction Theorems (`0` hyps):** proves that the stateless universal
     `sfUnivStreamPolicyOk` (`∀ d ∈ ds, ∀ env1 lkenv1, ...`) is **provably FALSE** on every stream
     declaring a kernel hook inductive (`False`, `Eq`, `Iff`, `Nonempty`) or `.quotDecl` —
     specifically `¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs` for all `6` Kissat/CEC/ARiSCA
     streams!
2. **Non-Vacuous 19-Rule CastB Step-Indexed Policy (`SfStreamPolicyOnCastB`,
   `sfUnivStepStreamPolicyOk`) & Loop/Mode-V Bridges:**
   - Defines step-indexed 19-rule `SfStreamPolicyOnCastB` + `sfUnivStepStreamPolicyOk`, proves
     soundness of `sfCheckStreamPolicyBool`, and discharges `sfUnivStepStreamPolicyOk` with **`0`
     hypotheses** on ALL `7` streams (`bs_kissat`..`bs_arisca_cic` + `sfStreamDefP0`)!
   - Preserves `DeclAddOutcomeCastB` in `SfLoopStepSoundCastBStep` (from
     `lkSfCheckDeclHooksSpec_castB_sound_bounded`, with ZERO `SfTcStateFrameOk` obstruction!) to
     eliminate the vacuity of stateless `sfUnivStreamPolicyOk` in `lkSfCheckDeclsHooksSpec` (and
     completed end-to-end through `lkSfCheckFileFromEmptySpec`, `lkSfCheckFileModeVSpec`,
     `lk_sf_check_arena_native`, and `SF-E2b` total safety in `UnivPolicyEnforceWpArena.lean`)!
3. **Zero-Mock Compiled-C0 `lk_sf_check_expr_std3` Lifter, Mode-V Axiom Enforcement Components,
   & C0 Dynamic-Enforcement Audit:**
   - Lifts REAL `lk_env_find_entry_state`, `lk_env_is_entry_clean`, `lk_sf_seen_find`,
     `lk_sf_dfs_push_deps`, `lk_sf_dfs_scan_cinfo`, and **`lk_sf_check_expr_std3`** (wired to REAL
     `SF-1a` `lkSfCheckCanonStd3AxiomRoSpec`, REAL `lkWpHookMod`, and REAL `Std3CleanCacheWp` —
     ZERO mocks!) directly into `sfCanonΓL1 lkSfRtLiveMod ro`, plugging straight into `SF-D2`'s
     `sfNativeBinPlainΓ_has_native_bin_cb_realStd3`!
   - Proves the `4` Mode-V enforcement components matching `SfC0EnforcementAudit`: (i) zero-mock L1
     lifters for `lk_sf_check_expr_std3`, `lk_sf_check_canon_std3_axiom`, and
     `lk_sf_verify_env_pinned`; (ii) single-axiom enforcement
     (`sfCanonΓL1_check_canon_std3_axiom_enforces_policy`); (iii) clean-cache transitive axiom
     enforcement under `Std3CleanInv` (`std3CleanInv_enforces_canonStd3_axioms`); and (iv) gate
     sequencing (`lkSfNbCbGates_realStd3_enforces_std3_and_pins`: `lk_sf_check_expr_std3` +
     `lk_sf_verify_env_pinned` before native-bin dispatch), plus the full `SfC0EnforcementAudit`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Std3CleanCache
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon hiding sfCanonΓ_of_L1
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivPolicyEnforceWpAll leaked arch imports: {arch.toList}"

/-! ## 1. Milestone-2 `sfDecodeFilePure` Parity, Concrete `0`-Hyp Proofs & P0 Obstructions -/

private theorem pe_u8_eq : UnivDecodeSpec.sfDecU8 = ConcreteWitnesses.sfDecU8 := by
  funext bs; cases bs <;> rfl

private theorem pe_u32_eq : UnivDecodeSpec.sfDecU32 = ConcreteWitnesses.sfDecU32 := by
  funext bs; rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

private theorem pe_u64_eq : UnivDecodeSpec.sfDecU64 = ConcreteWitnesses.sfDecU64 := by
  funext bs
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem pe_bytes_eq :
    ∀ k bs, UnivDecodeSpec.sfDecBytesExact k bs = ConcreteWitnesses.sfDecBytesExact k bs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: r => by
      simp only [UnivDecodeSpec.sfDecBytesExact, ConcreteWitnesses.sfDecBytesExact, pe_bytes_eq k r]

private theorem pe_bind_opt {α β : Type} (x : Option α) (f : α → Option β) :
    (x >>= f) = x.bind f := rfl

private theorem pe_map_eq_bind {α β : Type} (x : Option α) (f : α → β) :
    x.map f = x.bind (fun a => some (f a)) := by cases x <;> rfl

private theorem pe_bind_eq {α β : Type} {x y : Option α} {f g : α → Option β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) : x.bind f = y.bind g := by
  rw [hxy]; cases y with | none => rfl | some a => exact hfg a

private theorem pe_string_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecString bs = ConcreteWitnesses.sfDecString bs := by
  unfold UnivDecodeSpec.sfDecString ConcreteWitnesses.sfDecString sfMaxStrLen
  simp only [pe_bind_opt, pe_u32_eq]
  exact pe_bind_eq rfl fun p => by split <;> simp [pe_bytes_eq]

private theorem pe_idxListAux_eq {α : Type} (tbl : Array α) :
    ∀ k bs, UnivDecodeSpec.sfDecIdxListAux tbl k bs = ConcreteWitnesses.sfDecIdxListAux tbl k bs
  | 0, _ => rfl
  | k + 1, bs => by
      unfold UnivDecodeSpec.sfDecIdxListAux ConcreteWitnesses.sfDecIdxListAux
      simp only [pe_bind_opt, pe_u32_eq]
      exact pe_bind_eq rfl fun p => pe_bind_eq rfl fun _ => by
        rw [pe_map_eq_bind, pe_idxListAux_eq tbl k p.2]

private theorem pe_idxList_eq {α : Type} (tbl : Array α) (bs : List UInt8) :
    UnivDecodeSpec.sfDecIdxList tbl bs = ConcreteWitnesses.sfDecIdxList tbl bs := by
  unfold UnivDecodeSpec.sfDecIdxList ConcreteWitnesses.sfDecIdxList sfMaxListLen
  simp only [pe_bind_opt, pe_u32_eq]
  exact pe_bind_eq rfl fun p => by split <;> simp [pe_idxListAux_eq]

private theorem pe_bi_eq (n : Nat) :
    UnivDecodeSpec.sfDecBinderInfo n = ConcreteWitnesses.sfDecBinderInfo n := by
  match n with | 0 | 1 | 2 | _ + 3 => rfl

private theorem pe_limbsAux_eq :
    ∀ k bs, UnivDecodeSpec.sfDecLimbsAux k bs = ConcreteWitnesses.sfDecLimbsAux k bs
  | 0, _ => rfl
  | k + 1, bs => by
      unfold UnivDecodeSpec.sfDecLimbsAux ConcreteWitnesses.sfDecLimbsAux
      simp only [pe_bind_opt, pe_u64_eq]
      exact pe_bind_eq rfl fun p => by rw [pe_map_eq_bind, pe_limbsAux_eq k p.2]

private theorem pe_limbsNat_eq :
    ∀ ws, UnivDecodeSpec.sfLimbsToNat ws = ConcreteWitnesses.sfLimbsToNat ws
  | [] => rfl
  | w :: ws => by
      simp only [UnivDecodeSpec.sfLimbsToNat, ConcreteWitnesses.sfLimbsToNat, pe_limbsNat_eq ws]

private theorem pe_names_eq :
    ∀ k acc bs, sfDecodeNamesPure k acc bs = ConcreteWitnesses.sfDecNamesAux k acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
      unfold sfDecodeNamesPure sfDecodeNamePure ConcreteWitnesses.sfDecNamesAux
      simp only [pe_bind_opt, pe_u8_eq, pe_u32_eq, pe_u64_eq, pe_string_eq]
      cases ConcreteWitnesses.sfDecU8 bs with
      | none => rfl
      | some p =>
        rcases p with ⟨tag, bs1⟩; simp only [Option.bind_some]
        by_cases h0 : tag == 0
        · simp only [h0, ↓reduceIte, Option.bind_some, pe_names_eq k]
        by_cases h1 : tag == 1
        · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
          cases ConcreteWitnesses.sfDecU32 bs1 with
          | none => rfl
          | some q =>
            simp only [Option.bind_some]
            cases acc[q.1]? with
            | none => cases ConcreteWitnesses.sfDecString q.2 <;> rfl
            | some _ =>
              simp only [Option.bind_some]
              cases ConcreteWitnesses.sfDecString q.2 with
              | none => rfl | some _ => simp only [Option.map_some, Option.bind_some, pe_names_eq k]
        by_cases h2 : tag == 2
        · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
          cases ConcreteWitnesses.sfDecU32 bs1 with
          | none => rfl
          | some q =>
            simp only [Option.bind_some]
            cases ConcreteWitnesses.sfDecU64 q.2 with
            | none => rfl
            | some _ =>
              simp only [Option.bind_some]
              cases acc[q.1]? with
              | none => rfl | some _ => simp only [Option.map_some, Option.bind_some, pe_names_eq k]
        simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.bind_none]

private theorem pe_levels_sub (names : Array LkName) :
    ∀ {k' a1 a2 b1 b2}, ConcreteWitnesses.sfDecLevelsAux names k' a1 b1 = some (a2, b2) →
      ∀ x ∈ a1.toList, x ∈ a2.toList
  | 0, _, _, _, _, hs, x, hx => by
      simp only [ConcreteWitnesses.sfDecLevelsAux, Option.some.injEq, Prod.mk.injEq] at hs
      exact hs.1 ▸ hx
  | k'' + 1, a1, a2, b1, b2, hs, x, hx => by
      unfold ConcreteWitnesses.sfDecLevelsAux at hs; simp only [pe_bind_opt] at hs
      obtain ⟨⟨tag, bs1⟩, _, h1⟩ := Option.bind_eq_some_iff.mp hs
      by_cases h0 : tag == 0
      · simp only [h0, ↓reduceIte] at h1; exact pe_levels_sub names h1 x (by simp [hx])
      by_cases h1t : tag == 1
      · simp only [h0, h1t, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨_, _, _, _, h2⟩; exact pe_levels_sub names h2 x (by simp [hx])
      by_cases h2t : (tag == 2 || tag == 3) = true
      · simp only [h0, h1t, h2t, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨_, _, _, _, _, _, _, _, h2⟩; exact pe_levels_sub names h2 x (by simp [hx])
      by_cases h4t : tag == 4
      · simp only [h0, h1t, h2t, h4t, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨_, _, _, _, h2⟩; exact pe_levels_sub names h2 x (by simp [hx])
      simp only [h0, h1t, h2t, h4t, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

private theorem pe_levels_of_dec (names : Array LkName) :
    ∀ {k acc ls bs rem},
      ConcreteWitnesses.sfDecLevelsAux names k acc bs = some (ls, rem) →
      (∀ lv ∈ ls.toList, lv.structDepth ≤ lkLevelMaxDepth) →
      sfDecodeLevelsPure names k acc bs = some (ls, rem)
  | 0, _, _, _, _, h, _ => h
  | k + 1, acc, ls, bs, rem, h, hdep => by
      unfold sfDecodeLevelsPure sfDecodeLevelPure; unfold ConcreteWitnesses.sfDecLevelsAux at h
      simp only [pe_bind_opt, pe_u8_eq, pe_u32_eq] at h ⊢
      obtain ⟨⟨tag, bs1⟩, hu, h1⟩ := Option.bind_eq_some_iff.mp h
      rw [hu, Option.bind_some]
      by_cases h0 : tag == 0
      · simp only [h0, ↓reduceIte, Option.bind_some] at h1 ⊢; exact pe_levels_of_dec names h1 hdep
      by_cases h1t : tag == 1
      · simp only [h0, h1t, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨⟨u, bs2⟩, hq, lu, hlu, h2⟩
        have hd := hdep (.succ lu) (pe_levels_sub names h2 _ (by simp))
        simp only [h0, h1t, Bool.false_eq_true, ↓reduceIte, hq, hlu, Option.bind_some,
          LkLevel.structDepth] at hd ⊢
        rw [ite_eq_right (by omega : ¬ (lu.structDepth + 1 > lkLevelMaxDepth)), Option.bind_some]
        exact pe_levels_of_dec names h2 hdep
      by_cases h2t : (tag == 2 || tag == 3) = true
      · simp only [h0, h1t, h2t, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨⟨u, bs2⟩, hq, ⟨v, bs3⟩, hr, lu, hlu, lv, hlv, h2⟩
        have hd := hdep (if tag == 2 then .max lu lv else .imax lu lv)
          (pe_levels_sub names h2 _ (by simp))
        have hd' : Nat.max lu.structDepth lv.structDepth + 1 ≤ lkLevelMaxDepth := by
          split at hd <;> simpa [LkLevel.structDepth] using hd
        have hng : ¬ (Nat.max lu.structDepth lv.structDepth + 1 > lkLevelMaxDepth) := by omega
        simp only [h0, h1t, h2t, Bool.false_eq_true, ↓reduceIte, hq, hr, hlu, hlv, Option.bind_some]
        rw [ite_eq_right hng, Option.bind_some]; exact pe_levels_of_dec names h2 hdep
      by_cases h4t : tag == 4
      · simp only [h0, h1t, h2t, h4t, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨⟨ni, bs2⟩, hq, nm, hnm, h2⟩
        simp only [h0, h1t, h2t, h4t, Bool.false_eq_true, ↓reduceIte, hq, hnm, Option.bind_some,
          Option.map_some]
        exact pe_levels_of_dec names h2 hdep
      simp only [h0, h1t, h2t, h4t, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

private theorem pe_cval_eq (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    UnivDecodeSpec.sfDecCVal names exprs bs = ConcreteWitnesses.sfDecCval names exprs bs := by
  unfold UnivDecodeSpec.sfDecCVal ConcreteWitnesses.sfDecCval
  simp only [pe_bind_opt, pe_u32_eq]
  exact pe_bind_eq rfl fun p => pe_bind_eq rfl fun _ =>
    pe_bind_eq (pe_idxList_eq names p.2) fun _ => pe_bind_eq rfl fun _ => pe_map_eq_bind _ _

private theorem pe_ctors_eq (names : Array LkName) (exprs : Array LkExpr) :
    ∀ k bs, sfDecCtorsPure names exprs k bs = ConcreteWitnesses.sfDecCtorsAux names exprs k bs
  | 0, _ => rfl
  | k + 1, bs => by
      unfold sfDecCtorsPure ConcreteWitnesses.sfDecCtorsAux
      simp only [pe_bind_opt, pe_u32_eq]
      exact pe_bind_eq rfl fun _ => pe_bind_eq rfl fun q => pe_bind_eq rfl fun _ =>
        pe_bind_eq rfl fun _ => by rw [pe_map_eq_bind, pe_ctors_eq names exprs k q.2]

private theorem pe_indTypes_eq (names : Array LkName) (exprs : Array LkExpr) :
    ∀ k bs, sfDecIndTypesPure names exprs k bs = ConcreteWitnesses.sfDecIndTypesAux names exprs k bs
  | 0, _ => rfl
  | k + 1, bs => by
      have hOne : UnivDecodeSpec.sfDecIndType names exprs bs =
          ConcreteWitnesses.sfDecIndType names exprs bs := by
        unfold UnivDecodeSpec.sfDecIndType ConcreteWitnesses.sfDecIndType sfMaxListLen
        simp only [pe_bind_opt, pe_u32_eq]
        exact pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_bind_eq rfl fun r => by
          by_cases hgt : r.1 > 256; · simp [hgt]
          simp only [hgt, ↓reduceIte]
          exact pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => by
            rw [pe_map_eq_bind, pe_ctors_eq]
      unfold sfDecIndTypesPure ConcreteWitnesses.sfDecIndTypesAux
      simp only [pe_bind_opt]
      exact pe_bind_eq hOne fun p => by rw [pe_map_eq_bind, pe_indTypes_eq names exprs k p.2]

private theorem pe_declOne_of_dec (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8)
    {d : LkDecl} {rem : List UInt8}
    (h : ConcreteWitnesses.sfDecDeclOne names exprs bs = some (d, rem)) :
    sfDecodeDeclPure names exprs bs = some (d, rem) := by
  have hHints : UnivDecodeSpec.sfDecHints = ConcreteWitnesses.sfDecHints := by
    funext b; unfold UnivDecodeSpec.sfDecHints ConcreteWitnesses.sfDecHints
    simp only [pe_bind_opt, pe_u8_eq, pe_u32_eq]
  unfold sfDecodeDeclPure; unfold ConcreteWitnesses.sfDecDeclOne at h
  simp only [pe_bind_opt, pe_u8_eq, pe_u32_eq, pe_u64_eq, pe_cval_eq, hHints, pe_idxList_eq,
    pe_indTypes_eq, sfMaxIndTypes] at h ⊢
  obtain ⟨⟨tag, bs1⟩, hu, h1⟩ := Option.bind_eq_some_iff.mp h
  rw [hu, Option.bind_some]
  by_cases h4 : tag == 4; · simp only [h4, ↓reduceIte] at h1 ⊢; exact h1
  by_cases h0 : tag == 0
  · simp only [h4, h0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    exact (pe_bind_eq rfl fun _ => pe_map_eq_bind _ _).trans h1
  by_cases h1t : tag == 1
  · simp only [h4, h0, h1t, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h1
    rcases h1 with ⟨⟨cv, bs2⟩, hcv, ⟨vi, bs3⟩, hvi, val, hv, ⟨ht, bs4⟩, hht, ⟨saf, bs5⟩, hsaf,
      safety, hs, hfin⟩
    have hcl : sfDecSafetyClamp saf = safety := by
      cases saf with
      | zero => cases hs; rfl
      | succ n => cases n with
        | zero => cases hs; rfl
        | succ m => cases m with | zero => cases hs; rfl | succ _ => cases hs
    simp only [h4, h0, h1t, Bool.false_eq_true, ↓reduceIte, hcv, hvi, hv, hht, hsaf,
      Option.bind_some, Option.map_some, hcl]; exact hfin
  by_cases h2 : tag == 2
  · simp only [h4, h0, h1t, h2, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    exact (pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_map_eq_bind _ _).trans h1
  by_cases h6 : tag == 6
  · simp only [h4, h0, h1t, h2, h6, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    refine (pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ =>
      pe_bind_eq rfl fun t => ?_).trans h1
    cases hb : (t.1 == 0 || decide (t.1 > 64)) <;> simp [hb, pe_map_eq_bind]
  simp only [h4, h0, h1t, h2, h6, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

private theorem pe_decls_of_dec (names : Array LkName) (exprs : Array LkExpr) :
    ∀ {k ds bs rem}, ConcreteWitnesses.sfDecDeclsAux names exprs k bs = some (ds, rem) →
      sfDecodeDeclsPure names exprs k bs = some (ds, rem)
  | 0, _, _, _, h => h
  | k + 1, _, bs, _, h => by
      unfold sfDecodeDeclsPure; unfold ConcreteWitnesses.sfDecDeclsAux at h
      simp only [pe_bind_opt, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨d0, bs1⟩, h1, ⟨ds0, bs2⟩, h2, h3⟩
      dsimp only at h2 h3
      rw [pe_declOne_of_dec names exprs bs h1, Option.bind_some]
      dsimp only; rw [pe_decls_of_dec names exprs h2]; exact h3

private theorem pe_exprOne_of_dec (names : Array LkName) (levels : Array LkLevel)
    (acc : Array LkExpr) (bs : List UInt8) {ex : LkExpr} {rem : List UInt8}
    (h : ConcreteWitnesses.sfDecExprOne names levels acc bs = some (ex, rem))
    (hbv : ∀ bv, ex = .bvar bv → bv < lkExprMaxBvr) :
    sfDecodeExprPure names levels acc bs = some (ex, rem) := by
  unfold sfDecodeExprPure; unfold ConcreteWitnesses.sfDecExprOne at h
  simp only [pe_bind_opt, pe_u8_eq, pe_u32_eq, pe_u64_eq, pe_string_eq, pe_idxList_eq,
    pe_limbsAux_eq, pe_limbsNat_eq, pe_bi_eq, sfMaxLimbs] at h ⊢
  rw [Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨tag, bs1⟩, hu, h1⟩ := h; refine ⟨⟨tag, bs1⟩, hu, ?_⟩
  by_cases h0 : tag == 0
  · simp only [h0, ↓reduceIte] at h1 ⊢
    rw [Option.bind_eq_some_iff] at h1 ⊢
    obtain ⟨⟨idx, bs2⟩, hq, hr⟩ := h1; injection hr with hr'
    have hlt := hbv idx (congrArg Prod.fst hr').symm
    exact ⟨⟨idx, bs2⟩, hq, by simp [show ¬ (idx ≥ lkExprMaxBvr) by omega, hr']⟩
  have hRest : ∀ (e1 e2 : Option (LkExpr × List UInt8)), e1 = e2 → e2 = some (ex, rem) →
      e1 = some (ex, rem) := fun _ _ heq h2 => heq.trans h2
  refine hRest _ _ ?_ h1
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : tag == 3
  · simp only [h3, ↓reduceIte]; exact pe_bind_eq rfl fun _ => pe_map_eq_bind _ _
  by_cases h4 : tag == 4
  · simp only [h3, h4, ↓reduceIte]
    exact pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_map_eq_bind _ _
  by_cases h5 : tag == 5
  · simp only [h3, h4, h5, ↓reduceIte]
    exact pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_map_eq_bind _ _
  by_cases h67 : (tag == 6 || tag == 7) = true
  · simp only [h3, h4, h5, h67, ↓reduceIte]
    exact pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ =>
      pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_map_eq_bind _ _
  by_cases h8 : tag == 8
  · simp only [h3, h4, h5, h67, h8, ↓reduceIte]
    exact pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ =>
      pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ =>
      pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_map_eq_bind _ _
  by_cases h9 : tag == 9; · simp only [h3, h4, h5, h67, h8, h9, ↓reduceIte, pe_map_eq_bind]
  by_cases h10 : tag == 10; · simp only [h3, h4, h5, h67, h8, h9, h10, ↓reduceIte, pe_map_eq_bind]
  by_cases h11 : tag == 11
  · simp only [h3, h4, h5, h67, h8, h9, h10, h11, ↓reduceIte]
    exact pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ => pe_bind_eq rfl fun _ =>
      pe_bind_eq rfl fun _ => pe_map_eq_bind _ _
  by_cases h12 : tag == 12
  · simp only [h3, h4, h5, h67, h8, h9, h10, h11, h12, ↓reduceIte]
    exact pe_bind_eq rfl fun _ => by split <;> simp [pe_map_eq_bind]
  by_cases h13 : tag == 13
  · simp only [h3, h4, h5, h67, h8, h9, h10, h11, h12, h13, ↓reduceIte]
    exact pe_bind_eq rfl fun _ => pe_map_eq_bind _ _
  simp only [h3, h4, h5, h67, h8, h9, h10, h11, h12, h13, Bool.false_eq_true, ↓reduceIte]

private theorem pe_exprs_of_dec (names : Array LkName) (levels : Array LkLevel) :
    ∀ {k : Nat} {acc es : Array LkExpr} {bs rem : List UInt8},
      ConcreteWitnesses.sfDecExprsAux names levels k acc bs = some (es, rem) →
      (∀ e ∈ es.toList, ∀ bv, e = .bvar bv → bv < lkExprMaxBvr) →
      sfDecodeExprsPure names levels k acc bs = some (es, rem)
  | 0, _, _, _, _, h, _ => h
  | k + 1, acc, es, bs, rem, h, hbv => by
      have hSub : ∀ {k' : Nat} {a1 a2 : Array LkExpr} {b1 b2 : List UInt8},
          ConcreteWitnesses.sfDecExprsAux names levels k' a1 b1 = some (a2, b2) →
          ∀ x ∈ a1.toList, x ∈ a2.toList := by
        intro k'; induction k' with
        | zero =>
          intro a1 a2 b1 b2 hs x hx
          simp only [ConcreteWitnesses.sfDecExprsAux, Option.some.injEq, Prod.mk.injEq] at hs
          exact hs.1 ▸ hx
        | succ k'' ih =>
          intro a1 a2 b1 b2 hs x hx
          unfold ConcreteWitnesses.sfDecExprsAux at hs; simp only [pe_bind_opt] at hs
          cases h1 : ConcreteWitnesses.sfDecExprOne names levels a1 b1 with
          | none => rw [h1] at hs; cases hs
          | some p =>
            rw [h1] at hs; simp only [Option.bind_some] at hs
            exact ih hs x (by simp [hx])
      unfold sfDecodeExprsPure; unfold ConcreteWitnesses.sfDecExprsAux at h
      simp only [pe_bind_opt] at h
      cases h1 : ConcreteWitnesses.sfDecExprOne names levels acc bs with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h; simp only [Option.bind_some] at h
        have hpMem : p.1 ∈ es.toList := hSub h p.1 (by simp)
        rw [pe_exprOne_of_dec names levels acc bs h1 (fun bv he => hbv p.1 hpMem bv he)]
        simp only [Option.bind_some]
        exact pe_exprs_of_dec names levels h hbv

private theorem pe_kwEvalExprs_bvar_lt (names : Array LkName) (levels : Array LkLevel) :
    ∀ (es : List KwExprEnc) (acc out : Array LkExpr),
      (∀ e ∈ acc.toList, ∀ bv, e = .bvar bv → bv < lkExprMaxBvr) →
      (es.all fun e => match e with | .base (.bvar k) => decide (k < lkExprMaxBvr) | _ => true) =
        true →
      kwEvalExprsAux names levels es acc = some out →
      ∀ e ∈ out.toList, ∀ bv, e = .bvar bv → bv < lkExprMaxBvr
  | [], _, _, hacc, _, hev => by
      simp only [kwEvalExprsAux, Option.some.injEq] at hev; subst hev; exact hacc
  | .litStr s :: rest, acc, out, hacc, hall, hev => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [kwEvalExprsAux] at hev
      refine pe_kwEvalExprs_bvar_lt names levels rest _ out (fun e he bv hEq => ?_) hall.2 hev
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
      rcases he with hm | rfl
      · exact hacc e hm bv hEq
      · cases hEq
  | .base b :: rest, acc, out, hacc, hall, hev => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [kwEvalExprsAux, pe_bind_opt] at hev
      obtain ⟨acc1, h1, h2⟩ := Option.bind_eq_some_iff.mp hev
      have hstep : ∀ e ∈ acc1.toList, ∀ bv, e = .bvar bv → bv < lkExprMaxBvr := by
        intro e he bv hEq
        have hpush : ∀ ex, (ex = .bvar bv → bv < lkExprMaxBvr) → acc1 = acc.push ex →
            bv < lkExprMaxBvr := by
          intro ex hex heqA; subst heqA
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
          rcases he with hm | rfl
          · exact hacc e hm bv hEq
          · exact hex hEq
        cases b with
        | bvar k =>
          simp only [sfEvalExprsAux, Option.some.injEq] at h1
          exact hpush (.bvar k) (fun h => by cases h; exact of_decide_eq_true hall.1) h1.symm
        | sort li =>
          simp only [sfEvalExprsAux, pe_bind_opt, Option.bind_eq_some_iff, Option.some.injEq] at h1
          rcases h1 with ⟨lv, _, rfl⟩; exact hpush (.sort lv) (fun h => by cases h) rfl
        | const ni lvs =>
          simp only [sfEvalExprsAux, pe_bind_opt, Option.bind_eq_some_iff, Option.some.injEq] at h1
          rcases h1 with ⟨nm, _, ls, _, rfl⟩; exact hpush (.const nm ls) (fun h => by cases h) rfl
        | app fi ai =>
          simp only [sfEvalExprsAux, pe_bind_opt, Option.bind_eq_some_iff, Option.some.injEq] at h1
          rcases h1 with ⟨fe, _, ae, _, rfl⟩; exact hpush (.app fe ae) (fun h => by cases h) rfl
        | lam ni ti bi _ =>
          simp only [sfEvalExprsAux, pe_bind_opt, Option.bind_eq_some_iff, Option.some.injEq] at h1
          rcases h1 with ⟨nm, _, te, _, be, _, rfl⟩
          exact hpush (.lam nm te be _) (fun h => by cases h) rfl
        | forallE ni ti bi _ =>
          simp only [sfEvalExprsAux, pe_bind_opt, Option.bind_eq_some_iff, Option.some.injEq] at h1
          rcases h1 with ⟨nm, _, te, _, be, _, rfl⟩
          exact hpush (.forallE nm te be _) (fun h => by cases h) rfl
        | litNat n | litNatBig n =>
          simp only [sfEvalExprsAux, Option.some.injEq] at h1
          exact hpush (.lit (.natVal n)) (fun h => by cases h) h1.symm
      exact pe_kwEvalExprs_bvar_lt names levels rest acc1 out hstep hall.2 h2

private theorem pe_sfDecExprsAux_kwEnc (names : Array LkName) (levels : Array LkLevel) :
    ∀ (es : List KwExprEnc) (acc : Array LkExpr) (r : List UInt8),
      es.all kwExprEncOkB = true →
      ConcreteWitnesses.sfDecExprsAux names levels es.length acc (es.flatMap kwEncExpr ++ r) =
        (kwEvalExprsAux names levels es acc).map (fun out => (out, r))
  | [], _, _, _ => rfl
  | .base b :: rest, acc, r, hok => by
      simp only [List.all_cons, Bool.and_eq_true] at hok
      have hbOk : ∀ x ∈ [b], match x with
          | .bvar i => i < 2 ^ 64 | .sort li => li < 2 ^ 32
          | .const ni lvs => ni < 2 ^ 32 ∧ lvs.length < 2 ^ 32 ∧ ∀ u ∈ lvs, u < 2 ^ 32
          | .app fi ai => fi < 2 ^ 32 ∧ ai < 2 ^ 32
          | .lam ni ti bi _ | .forallE ni ti bi _ => ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32
          | .litNat n => n < 2 ^ 64 | .litNatBig n => n < (2 ^ 64) ^ 64 := by
        intro x hx; rcases List.mem_singleton.mp hx with rfl
        cases x with
        | bvar _ | sort _ | litNat _ | litNatBig _ => simpa [kwExprEncOkB, sfExprEncOkB] using hok.1
        | const _ _ =>
          have h1 := hok.1
          simp only [kwExprEncOkB, sfExprEncOkB, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true] at h1
          exact ⟨h1.1.1, h1.1.2, fun u hu => h1.2 u hu⟩
        | app _ _ => simpa [kwExprEncOkB, sfExprEncOkB] using hok.1
        | lam _ _ _ _ | forallE _ _ _ _ =>
          have h1 := hok.1; simp only [kwExprEncOkB, sfExprEncOkB, decide_eq_true_eq] at h1
          exact ⟨h1.1, h1.2.1, h1.2.2⟩
      have h1 := sfDecExprsAux_enc names levels [b] hbOk acc (rest.flatMap kwEncExpr ++ r)
      simp only [List.length_singleton, List.flatMap_singleton] at h1
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, kwEncExpr,
        ConcreteWitnesses.sfDecExprsAux, kwEvalExprsAux, pe_bind_opt]
      cases hstep : ConcreteWitnesses.sfDecExprOne names levels acc
          (sfEncExpr b ++ (rest.flatMap kwEncExpr ++ r)) with
      | none =>
        rw [ConcreteWitnesses.sfDecExprsAux.eq_def] at h1; dsimp only at h1
        rw [pe_bind_opt, hstep] at h1
        cases hev : sfEvalExprsAux names levels [b] acc with
        | none => rfl | some _ => rw [hev] at h1; cases h1
      | some p =>
        rcases p with ⟨ex0, bs0⟩
        rw [ConcreteWitnesses.sfDecExprsAux.eq_def] at h1; dsimp only at h1
        rw [pe_bind_opt, hstep, Option.bind_some, ConcreteWitnesses.sfDecExprsAux.eq_def] at h1
        dsimp only at h1
        cases hev : sfEvalExprsAux names levels [b] acc with
        | none => rw [hev] at h1; cases h1
        | some acc1 =>
          rw [hev] at h1; injection h1 with hp; injection hp with hacc hrem
          subst hacc; subst hrem; simp only [Option.bind_some]
          exact pe_sfDecExprsAux_kwEnc names levels rest (acc.push ex0) r hok.2
  | .litStr s :: rest, acc, r, hok => by
      simp only [List.all_cons, Bool.and_eq_true, kwExprEncOkB, decide_eq_true_eq] at hok
      have hlt : s.toUTF8.data.toList.length < 2 ^ 32 := by omega
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, kwEncExpr,
        ConcreteWitnesses.sfDecExprsAux, ConcreteWitnesses.sfDecExprOne, sfDecU8_pu8, pe_bind_opt,
        Option.bind_some, kwEvalExprsAux]
      have hstr := sfDecString_pstr s hlt (rest.flatMap kwEncExpr ++ r)
      have hle65 : ¬ (s.toUTF8.data.toList.length > 65536) := by omega
      simp only [hle65, ↓reduceIte] at hstr
      rw [show (10 % 256 == 0) = false from rfl, show (10 % 256 == 3) = false from rfl,
        show (10 % 256 == 4) = false from rfl, show (10 % 256 == 5) = false from rfl,
        show (10 % 256 == 6 || 10 % 256 == 7) = false from rfl,
        show (10 % 256 == 8) = false from rfl, show (10 % 256 == 9) = false from rfl,
        show (10 % 256 == 10) = true from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, hstr, Option.bind_some]
      exact pe_sfDecExprsAux_kwEnc names levels rest _ r hok.2

private theorem pe_sfDecodeFilePure_of_kwEnc
    {names : List SfNameEnc} {levels : List SfLevelEnc}
    {exprs : List KwExprEnc} {decls : List SfDeclEnc} {ds : List LkDecl}
    (hNmOk : names.all sfNameEncOkB = true) (hLvOk : levels.all sfLevelEncOkB = true)
    (hExOk : exprs.all kwExprEncOkB = true)
    (hLvDep : ∀ nArr lArr, sfEvalLevelsAux nArr levels #[] = some lArr →
      ∀ lv ∈ lArr.toList, lv.structDepth ≤ lkLevelMaxDepth)
    (hExBv : (exprs.all fun e => match e with
        | .base (.bvar k) => decide (k < lkExprMaxBvr) | _ => true) = true)
    (hLens : names.length ≤ 65536 ∧ levels.length ≤ 65536 ∧ exprs.length ≤ 65536 ∧
      decls.length ≤ 65536)
    (hDec : decodeLksfStream (kwEncLksfStream names levels exprs decls) = some ds) :
    sfDecodeFilePure (kwEncLksfStream names levels exprs decls) = some ds := by
  have h1 := hDec
  have hlen20 : ¬ (kwEncLksfStream names levels exprs decls).length < 20 := by
    unfold kwEncLksfStream
    have h4 : ∀ n, (sfPu32 n).length = 4 := fun _ => rfl
    simp only [List.length_append, h4]; omega
  unfold decodeLksfStream at h1; unfold sfDecodeFilePure sfMaxTableItems sfHdrSize
  rw [ite_eq_right hlen20] at h1 ⊢
  unfold kwEncLksfStream lkSfMagic at h1 ⊢
  unfold sfMagic
  simp only [pe_bind_opt, pe_u32_eq, List.append_assoc] at h1 ⊢
  rw [sfDecU32_pu32 _ (by decide : 0x46534B4C < 2 ^ 32), Option.bind_some,
    sfDecU32_pu32 _ (by omega : names.length < 2 ^ 32), Option.bind_some,
    sfDecU32_pu32 _ (by omega : levels.length < 2 ^ 32), Option.bind_some,
    sfDecU32_pu32 _ (by omega : exprs.length < 2 ^ 32), Option.bind_some,
    sfDecU32_pu32 _ (by omega : decls.length < 2 ^ 32), Option.bind_some] at h1 ⊢
  have hlim : (names.length > 65536 || levels.length > 65536 ||
      exprs.length > 65536 || decls.length > 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [bne_self_eq_false, Bool.false_or, hlim, Bool.false_eq_true, ↓reduceIte,
    pe_names_eq] at h1 ⊢
  have hNmR := sfDecNamesAux_enc names
    (fun x hx => by
      have hx' := List.all_eq_true.mp hNmOk x hx
      cases x with
      | anon => trivial
      | str _ _ | num _ _ => simp only [sfNameEncOkB, decide_eq_true_eq] at hx'; exact hx')
    #[] (levels.flatMap sfEncLevel ++ (exprs.flatMap kwEncExpr ++ decls.flatMap sfEncDecl))
  rw [hNmR] at h1 ⊢
  obtain ⟨⟨nArr, bsN⟩, hns, h1⟩ := Option.bind_eq_some_iff.mp h1
  rw [hns, Option.bind_some]
  obtain ⟨nArr', _, hnp⟩ := Option.map_eq_some_iff.mp hns
  injection hnp with h1n h2n; subst h1n; subst h2n
  have hLvR := sfDecLevelsAux_enc nArr' levels
    (fun x hx => by
      have hx' := List.all_eq_true.mp hLvOk x hx
      cases x with
      | zero => trivial
      | succ _ | param _ => simpa [sfLevelEncOkB] using hx')
    #[] (exprs.flatMap kwEncExpr ++ decls.flatMap sfEncDecl)
  obtain ⟨⟨lArr, bsL⟩, hls, h1⟩ := Option.bind_eq_some_iff.mp h1
  have hls' := hls; rw [hLvR] at hls'
  obtain ⟨lArr', hlvEv, hlp⟩ := Option.map_eq_some_iff.mp hls'
  injection hlp with h1l h2l; subst h1l; subst h2l
  rw [pe_levels_of_dec nArr' hls (hLvDep nArr' lArr' hlvEv), Option.bind_some]
  have hExR := pe_sfDecExprsAux_kwEnc nArr' lArr' exprs #[] (decls.flatMap sfEncDecl) hExOk
  obtain ⟨⟨eArr, bsE⟩, hes, h1⟩ := Option.bind_eq_some_iff.mp h1
  have hes' := hes; rw [hExR] at hes'
  obtain ⟨eArr', hexEv, hep⟩ := Option.map_eq_some_iff.mp hes'
  injection hep with h1e h2e; subst h1e; subst h2e
  have hbvAll := pe_kwEvalExprs_bvar_lt nArr' lArr' exprs #[] eArr'
    (fun _ h => by cases h) hExBv hexEv
  rw [pe_exprs_of_dec nArr' lArr' hes hbvAll, Option.bind_some]
  obtain ⟨⟨ds', bsD⟩, hds, hfin⟩ := Option.bind_eq_some_iff.mp h1
  rw [pe_decls_of_dec nArr' eArr' hds, Option.bind_some]; exact hfin

private theorem pe_encodeBytes_lt {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  unfold encodeBytes
  have hlt := littleEndian_lt bs
  have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
    rw [Nat.pow_succ]; omega
  have hmul : ∀ a b : Nat, 8 * bs.length + 1 < a * b →
      2 ^ (8 * bs.length + 1) < (2 ^ a) ^ b := fun a b hab => by
    rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) hab
  exact Nat.lt_trans h1 (hmul 64 64 (by omega))

public section

/-- Decoded 10-declaration list for `bs_cec_cic`. -/
@[expose] def bs_cec_cic_decls : List LkDecl :=
  mkNativeBinDecls "cec_check_bytes" cecMiterNat cecHintsNat cecWorkCap
    "mk_cec_equiv" "cec_equiv_ok" 20 20

/-- Decoded 10-declaration list for `bs_arisca_cic`. -/
@[expose] def bs_arisca_cic_decls : List LkDecl :=
  mkNativeBinDecls "arisca_check_bytes" ariscaAigNat ariscaPolyNat ariscaWorkCap
    "mk_arisca_mul2" "arisca_mul2_ok" 20 20

/-- Exact `sfDecodeFilePure` theorem for ANY `mkNativeBinLksfStream` instance (`0` assumptions!). -/
theorem sfDecodeFilePure_mkNativeBinLksfStream (sym : String) (b0Nat b1Nat workCap : Nat)
    (ctorNm thmNm : String) (stubRet claimRet : Nat)
    (hsym : sym.toUTF8.data.toList.length ≤ 65536)
    (hctor : ctorNm.toUTF8.data.toList.length ≤ 65536)
    (hthm : thmNm.toUTF8.data.toList.length ≤ 65536)
    (hb0 : b0Nat < (2 ^ 64) ^ 64) (hb1 : b1Nat < (2 ^ 64) ^ 64)
    (hw : workCap < 2 ^ 64) (hs : stubRet < 2 ^ 64) (hc : claimRet < 2 ^ 64) :
    sfDecodeFilePure (mkNativeBinLksfStream sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet) =
      some (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet) := by
  have hDec := decodeLksfStream_mkNativeBinLksfStream sym b0Nat b1Nat workCap ctorNm thmNm
    stubRet claimRet hsym hctor hthm hb0 hb1 hw hs hc
  unfold mkNativeBinLksfStream at hDec ⊢
  have hNmOk : (kwBaseNames ctorNm thmNm).all sfNameEncOkB = true := by
    have hct : ctorNm.toUTF8.data.toList.length < 2 ^ 32 := by omega
    have htt : thmNm.toUTF8.data.toList.length < 2 ^ 32 := by omega
    simp only [kwBaseNames, List.all_cons, List.all_nil, sfNameEncOkB, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨trivial, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, hct⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, htt⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hExOk : (kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet).all kwExprEncOkB = true := by
    simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
      decide_eq_true hsym, decide_eq_true hb0, decide_eq_true hb1,
      decide_eq_true hw, decide_eq_true hs, decide_eq_true hc]
    decide
  have hExBv : ((kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet).all fun e =>
      match e with | .base (.bvar k) => decide (k < lkExprMaxBvr) | _ => true) = true := by
    simp [kwBaseExprs, lkExprMaxBvr]
  have hLvDep : ∀ nArr lArr, sfEvalLevelsAux nArr kwBaseLevels #[] = some lArr →
      ∀ lv ∈ lArr.toList, lv.structDepth ≤ lkLevelMaxDepth := by
    intro nArr lArr hlv lv hmem
    simp only [kwBaseLevels, sfEvalLevelsAux, pe_bind_opt] at hlv
    cases h24 : nArr[24]? with
    | none => rw [h24] at hlv; cases hlv
    | some uNm =>
      have h0 : ((#[] : Array LkLevel).push .zero)[0]? = some .zero := rfl
      simp only [h24, h0, Option.bind_some, Option.some.injEq] at hlv; subst hlv
      rcases List.mem_cons.mp hmem with rfl | h1
      · decide
      rcases List.mem_cons.mp h1 with rfl | h2
      · decide
      rcases List.mem_cons.mp h2 with rfl | h3
      · simp [LkLevel.structDepth, lkLevelMaxDepth]
      cases h3
  exact pe_sfDecodeFilePure_of_kwEnc hNmOk (by decide) hExOk hLvDep hExBv
    ⟨by simp [kwBaseNames], by decide, by simp [kwBaseExprs], by decide⟩ hDec

theorem sfDecodeFilePure_bs_cec : sfDecodeFilePure bs_cec = some bs_cec_decls :=
  sfDecodeFilePure_mkNativeBinLksfStream "cec_check_bytes" cecMiterNat cecHintsNat cecWorkCap
    "mk_cec_equiv" "cec_equiv_ok" 0 20 (by decide) (by decide) (by decide)
    (pe_encodeBytes_lt (by decide)) (pe_encodeBytes_lt (by decide))
    (by decide) (by decide) (by decide)

theorem sfDecodeFilePure_bs_cec_cic : sfDecodeFilePure bs_cec_cic = some bs_cec_cic_decls :=
  sfDecodeFilePure_mkNativeBinLksfStream "cec_check_bytes" cecMiterNat cecHintsNat cecWorkCap
    "mk_cec_equiv" "cec_equiv_ok" 20 20 (by decide) (by decide) (by decide)
    (pe_encodeBytes_lt (by decide)) (pe_encodeBytes_lt (by decide))
    (by decide) (by decide) (by decide)

theorem sfDecodeFilePure_bs_arisca : sfDecodeFilePure bs_arisca = some bs_arisca_decls :=
  sfDecodeFilePure_mkNativeBinLksfStream "arisca_check_bytes" ariscaAigNat ariscaPolyNat
    ariscaWorkCap "mk_arisca_mul2" "arisca_mul2_ok" 0 20 (by decide) (by decide) (by decide)
    (pe_encodeBytes_lt (by rw [ariscaAigBytes_length]; decide))
    (pe_encodeBytes_lt (by rw [ariscaPolyBytes_length]; decide))
    (by decide) (by decide) (by decide)

theorem sfDecodeFilePure_bs_arisca_cic :
    sfDecodeFilePure bs_arisca_cic = some bs_arisca_cic_decls :=
  sfDecodeFilePure_mkNativeBinLksfStream "arisca_check_bytes" ariscaAigNat ariscaPolyNat
    ariscaWorkCap "mk_arisca_mul2" "arisca_mul2_ok" 20 20 (by decide) (by decide) (by decide)
    (pe_encodeBytes_lt (by rw [ariscaAigBytes_length]; decide))
    (pe_encodeBytes_lt (by rw [ariscaPolyBytes_length]; decide))
    (by decide) (by decide) (by decide)

/-- **Parametric Policy Check on ALL `mkNativeBinDecls` Streams** (`0` flat-byte blowup!):
every `mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet` whose theorem name
`thmNm` is not a kernel hook name passes `sfCheckDeclsPolicyBool`! -/
private theorem pe_lkStr1_beq_false {a b : String}
    (h : a.toUTF8.data.toList ≠ b.toUTF8.data.toList) :
    (lkStrName1 a == lkStrName1 b) = false :=
  beq_false_of_ne fun heq => h (by
    unfold lkStrName1 at heq; injection heq with _ hs
    simpa [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList] using hs)

private theorem pe_lkStr1_beq_str2_false (a b c : String) :
    (lkStrName1 a == lkStrName2 b c) = false :=
  beq_false_of_ne fun heq => by unfold lkStrName1 lkStrName2 at heq; cases heq

theorem sfCheckDeclsPolicyBool_mkNativeBinDecls (sym : String) (b0Nat b1Nat workCap : Nat)
    (ctorNm thmNm : String) (stubRet claimRet : Nat)
    (hThm : sfCheckNameNotStdHook (lkStrName1 thmNm) = true) :
    sfCheckDeclsPolicyBool
      (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet) = true := by
  have hCtorNh : sfCheckNameNotStdHook (lkStrName2 "NativeBinWp" ctorNm) = true := by
    unfold sfCheckNameNotStdHook lkStdHookNames lkNameToVName lkStrName2 lkStrName1
      vNameEq vNameIff vNameNonempty vNameQuot vNameQuotMk stdFalseName VName.mkStr1 VName.mkStr2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_cons, List.not_mem_nil, or_false,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
    rintro (h | h | h | h | h | h)
    · cases h
    · cases h
    · cases h
    · cases h
    · injection h with h1 _; injection h1 with _ h2
      simp only [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList] at h2
      exact absurd h2 (by decide)
    · cases h
  have hWpNoShad : ∀ (ty ct : LkExpr),
      sfCheckInductNoHookShadowBool
        [{ name := lkStrName1 "NativeBinWp", type := ty
         , ctors := [{ name := lkStrName2 "NativeBinWp" ctorNm, type := ct }] }] = true := by
    intro ty ct; unfold sfCheckInductNoHookShadowBool
    refine List.all_eq_true.mpr fun nm hnm => ?_
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      lkInductDeclaredNames, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl)
    · exact (by simp only [lkStdHookNames, lkNameToVName, lkStrName1, vNameEq, vNameIff,
        vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide :
        lkNameToVName (lkStrName1 "NativeBinWp") ∉ lkStdHookNames) hnm
    · have hC : lkNameToVName (lkStrName2 "NativeBinWp" ctorNm) ∉ lkStdHookNames := by
        simpa only [sfCheckNameNotStdHook, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] using hCtorNh
      exact hC hnm
    · exact (by simp only [lkStdHookNames, lkNameToVName, lkStrName1, vNameEq, vNameIff,
        vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2,
        VName.mkRec, LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide :
        (lkNameToVName (lkStrName1 "NativeBinWp")).mkRec ∉ lkStdHookNames) hnm
  have hPre : ∀ (dec : List VName) (eqC : Bool),
      sfCheckDeclsPolicyAux dec eqC
        (List.drop 6 (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet)) =
        true := by
    intro dec eqC
    have hE1 : sfCheckNameNotStdHook (lkStrName1 "evalNativeBinRc") = true := by
      simp only [sfCheckNameNotStdHook, lkStdHookNames, lkNameToVName, lkStrName1, vNameEq,
        vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    have hE2 : sfCheckNameNotStdHook (lkStrName1 "bvSolveRc") = true := by
      simp only [sfCheckNameNotStdHook, lkStdHookNames, lkNameToVName, lkStrName1, vNameEq,
        vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    simp only [mkNativeBinDecls, mkNativeBinPreludeDecls, List.cons_append, List.nil_append,
      List.drop_succ_cons, List.drop_zero]
    simp only [sfCheckDeclsPolicyAux, sfCheckDeclLevelsLe6Bool, sfCheckExprLevelsLe6Bool,
      hWpNoShad, hE1, hE2, hThm, lkInductPhase1NonNested, lkExprMentionsAny,
      lkExprPhase1NonNested, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, beq_self_eq_true, Bool.and_true,
      Bool.or_false, Bool.not_false, ↓reduceIte,
      pe_lkStr1_beq_false (a := "NativeBinWp") (b := "String") (by decide),
      pe_lkStr1_beq_false (a := "NativeBinWp") (b := "ByteArray") (by decide),
      pe_lkStr1_beq_false (a := "NativeBinWp") (b := "UInt64") (by decide),
      pe_lkStr1_beq_str2_false "NativeBinWp" "ByteArray" "mk"]
  have hGo : ∀ (xs ys : List LkDecl) (dec : List VName) (eqC : Bool),
      sfCheckDeclsPolicyAux dec eqC xs = true →
      (∀ dec' eqC', sfCheckDeclsPolicyAux dec' eqC' ys = true) →
      sfCheckDeclsPolicyAux dec eqC (xs ++ ys) = true := by
    intro xs ys; induction xs with
    | nil => intro dec eqC _ hY; exact hY dec eqC
    | cons hd tl ih =>
      intro dec eqC hX hY
      unfold sfCheckDeclsPolicyAux at hX ⊢; simp only [List.cons_append, Bool.and_eq_true] at hX ⊢
      refine ⟨hX.1, ?_⟩
      cases hd with
      | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ =>
        simp only [Bool.and_eq_true] at hX ⊢; exact ⟨hX.2.1, ih _ _ hX.2.2 hY⟩
      | inductDecl lps np tys isU =>
        simp only [Bool.and_eq_true] at hX ⊢; refine ⟨hX.2.1, ?_⟩
        have hbr := hX.2.2
        by_cases c0 : sfCheckInductNoHookShadowBool tys = true
        · rw [ite_eq_left c0] at hbr ⊢; exact ih _ _ hbr hY
        rw [ite_eq_right c0] at hbr ⊢
        by_cases c1 : sfCheckCanonFalseInductBool lps np tys = true ∧
            canonFalseDecl.allDeclaredNames.all (fun nm => !dec.contains nm) = true
        · rw [ite_eq_left c1] at hbr ⊢; exact ih _ _ hbr hY
        rw [ite_eq_right c1] at hbr ⊢
        by_cases c2 : sfCheckCanonEqInductBool lps np tys = true ∧
            canonEqDecl.allDeclaredNames.all (fun nm => !dec.contains nm) = true
        · rw [ite_eq_left c2] at hbr ⊢; exact ih _ _ hbr hY
        rw [ite_eq_right c2] at hbr ⊢
        by_cases c3 : sfCheckCanonIffInductBool lps np tys = true ∧
            canonIffDecl.allDeclaredNames.all (fun nm => !dec.contains nm) = true
        · rw [ite_eq_left c3] at hbr ⊢; exact ih _ _ hbr hY
        rw [ite_eq_right c3] at hbr ⊢
        by_cases c4 : sfCheckCanonNonemptyInductBool lps np tys = true ∧
            canonNonemptyDecl.allDeclaredNames.all (fun nm => !dec.contains nm) = true
        · rw [ite_eq_left c4] at hbr ⊢; exact ih _ _ hbr hY
        rw [ite_eq_right c4] at hbr; cases hbr
  have h6 : sfCheckDeclsPolicyAux [] false
      (List.take 6 (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet)) =
      true := by
    let d1Tys : List LkInductiveType :=
      [{ name := lkStrName1 "Nat", type := .sort (.succ .zero)
       , ctors := [{ name := lkStrName2 "Nat" "zero", type := .const (lkStrName1 "Nat") [] }
                 , { name := lkStrName2 "Nat" "succ"
                   , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                       (.const (lkStrName1 "Nat") []) .default }] }]
    let d2Tys : List LkInductiveType :=
      [{ name := lkStrName1 "String", type := .sort (.succ .zero)
       , ctors := [{ name := lkStrName2 "String" "mk"
                   , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                       (.const (lkStrName1 "String") []) .default }] }]
    let d4Tys : List LkInductiveType :=
      [{ name := lkStrName1 "ByteArray", type := .sort (.succ .zero)
       , ctors := [{ name := lkStrName2 "ByteArray" "mk"
                   , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                       (.const (lkStrName1 "ByteArray") []) .default }] }]
    let eqIt : LkInductiveType :=
      { name := lkStrName1 "Eq"
      , type := .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
          (.forallE (lkStrName1 "a") (.bvar 0)
            (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
      , ctors := [{ name := lkStrName2 "Eq" "refl"
                  , type := .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
                      (.forallE (lkStrName1 "a") (.bvar 0)
                        (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")])
                          (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default }] }
    have hD0 : sfCheckInductNoHookShadowBool
        [{ name := lkStrName1 "False", type := .sort .zero, ctors := [] }] = false := by
      simp only [sfCheckInductNoHookShadowBool, lkInductDeclaredNames, lkStdHookNames,
        lkStrName1, vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName,
        VName.mkStr1, VName.mkStr2, VName.mkRec,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    have hD0F : sfCheckCanonFalseInductBool [] 0
        [{ name := lkStrName1 "False", type := .sort .zero, ctors := [] }] = true := by
      simp [sfCheckCanonFalseInductBool, LkExpr.eqv, LkExpr.eqWith]
    have hD1 : sfCheckInductNoHookShadowBool d1Tys = true := by
      simp only [d1Tys, sfCheckInductNoHookShadowBool, lkInductDeclaredNames, lkStdHookNames,
        lkStrName1, lkStrName2, vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk,
        stdFalseName, VName.mkStr1, VName.mkStr2, VName.mkRec,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    have hD2 : sfCheckInductNoHookShadowBool d2Tys = true := by
      simp only [d2Tys, sfCheckInductNoHookShadowBool, lkInductDeclaredNames, lkStdHookNames,
        lkStrName1, lkStrName2, vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk,
        stdFalseName, VName.mkStr1, VName.mkStr2, VName.mkRec,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    have hD3 : sfCheckNameNotStdHook (lkStrName1 "UInt64") = true := by
      simp only [sfCheckNameNotStdHook, lkStdHookNames, lkNameToVName, lkStrName1, vNameEq,
        vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    have hD4 : sfCheckInductNoHookShadowBool d4Tys = true := by
      simp only [d4Tys, sfCheckInductNoHookShadowBool, lkInductDeclaredNames, lkStdHookNames,
        lkStrName1, lkStrName2, vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk,
        stdFalseName, VName.mkStr1, VName.mkStr2, VName.mkRec,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    have hD5N : sfCheckInductNoHookShadowBool [eqIt] = false := by
      simp only [eqIt, sfCheckInductNoHookShadowBool, lkInductDeclaredNames, lkStdHookNames,
        lkStrName1, lkStrName2, vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk,
        stdFalseName, VName.mkStr1, VName.mkStr2, VName.mkRec,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    have hD5E : sfCheckCanonEqInductBool [lkStrName1 "u"] 2 [eqIt] = true := by
      simp [eqIt, sfCheckCanonEqInductBool, LkExpr.eqv, LkExpr.eqWith]
    have hD5F : sfCheckCanonFalseInductBool [lkStrName1 "u"] 2 [eqIt] = false := rfl
    have hDec0 : canonFalseDecl.allDeclaredNames.all (fun nm => !([] : List VName).contains nm) =
        true := by simp [canonFalseDecl, VInductDecl.allDeclaredNames]
    let dec5 : List VName :=
      lkInductDeclaredNames d4Tys ++
        lkNameToVName (lkStrName1 "UInt64") ::
          (lkInductDeclaredNames d2Tys ++
            (lkInductDeclaredNames d1Tys ++ (canonFalseDecl.allDeclaredNames ++ [])))
    have hDec5 : canonEqDecl.allDeclaredNames.all (fun nm => !dec5.contains nm) = true := by
      simp only [dec5, d1Tys, d2Tys, d4Tys, canonEqDecl, canonFalseDecl, lkInductDeclaredNames,
        VInductDecl.allDeclaredNames, lkNameToVName, lkStrName1, lkStrName2, vNameEq, vNameEqRefl,
        VName.mkStr1, VName.mkStr2, VName.mkRec,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
      decide
    dsimp only [d1Tys, d2Tys, d4Tys, eqIt, dec5] at hD1 hD2 hD4 hD5N hD5E hD5F hDec5
    simp only [mkNativeBinDecls, mkNativeBinPreludeDecls, List.cons_append, List.take_succ_cons,
      List.take_zero]
    simp only [sfCheckDeclsPolicyAux, sfCheckDeclLevelsLe6Bool, sfCheckExprLevelsLe6Bool,
      lkLevelMaxEval, Option.map_some, hD0, hD0F, hDec0, hD1, hD2, hD3, hD4, hD5N, hD5E, hD5F,
      hDec5, lkInductPhase1NonNested, lkExprMentionsAny, lkExprPhase1NonNested, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, beq_self_eq_true, Bool.and_true, Bool.true_and,
      Bool.or_false, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    decide
  unfold sfCheckDeclsPolicyBool
  rw [← List.take_append_drop 6
    (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet)]
  exact hGo _ _ [] false h6 hPre

private theorem pe_checkStream_mkNativeBin {bs : List UInt8} {sym ctorNm thmNm : String}
    {b0 b1 wc sr cr : Nat}
    (hdec : sfDecodeFilePure bs = some (mkNativeBinDecls sym b0 b1 wc ctorNm thmNm sr cr))
    (hnh : (![VName.mkStr1 "Eq", VName.mkStr1 "Iff", VName.mkStr1 "Nonempty", VName.mkStr1 "Quot",
      VName.mkStr2 "Quot" "mk", VName.mkStr1 "False"].contains
      (VName.anonymous.str thmNm.toUTF8.data.toList)) = true) :
    sfCheckStreamPolicyBool bs = true := by
  unfold sfCheckStreamPolicyBool; rw [hdec]
  refine sfCheckDeclsPolicyBool_mkNativeBinDecls _ _ _ _ _ _ _ _ ?_
  simpa only [sfCheckNameNotStdHook, lkStdHookNames, lkNameToVName, lkStrName1, vNameEq, vNameIff,
    vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2,
    LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList] using hnh

theorem sfCheckStreamPolicyBool_bs_kissat : sfCheckStreamPolicyBool bs_kissat = true :=
  pe_checkStream_mkNativeBin sfDecodeFilePure_bs_kissat.1
    (by simp only [VName.mkStr1, VName.mkStr2,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide)

theorem sfCheckStreamPolicyBool_bs_kissat_cic : sfCheckStreamPolicyBool bs_kissat_cic = true :=
  pe_checkStream_mkNativeBin sfDecodeFilePure_bs_kissat_cic
    (by simp only [VName.mkStr1, VName.mkStr2,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide)

theorem sfCheckStreamPolicyBool_bs_cec : sfCheckStreamPolicyBool bs_cec = true :=
  pe_checkStream_mkNativeBin sfDecodeFilePure_bs_cec
    (by simp only [VName.mkStr1, VName.mkStr2,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide)

theorem sfCheckStreamPolicyBool_bs_cec_cic : sfCheckStreamPolicyBool bs_cec_cic = true :=
  pe_checkStream_mkNativeBin sfDecodeFilePure_bs_cec_cic
    (by simp only [VName.mkStr1, VName.mkStr2,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide)

theorem sfCheckStreamPolicyBool_bs_arisca : sfCheckStreamPolicyBool bs_arisca = true :=
  pe_checkStream_mkNativeBin sfDecodeFilePure_bs_arisca
    (by simp only [VName.mkStr1, VName.mkStr2,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide)

theorem sfCheckStreamPolicyBool_bs_arisca_cic : sfCheckStreamPolicyBool bs_arisca_cic = true :=
  pe_checkStream_mkNativeBin sfDecodeFilePure_bs_arisca_cic
    (by simp only [VName.mkStr1, VName.mkStr2,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide)

/-- **`0`-Hyp Unconditional `SfStreamPolicyOn` on ALL `6` Kissat/CEC/ARiSCA Streams!** -/
theorem sfStreamPolicyOn_bs_kissat :
    ∀ ds, sfDecodeFilePure bs_kissat = some ds →
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds :=
  sfStreamPolicyOn_of_checked sfCheckStreamPolicyBool_bs_kissat
theorem sfStreamPolicyOn_bs_kissat_cic :
    ∀ ds, sfDecodeFilePure bs_kissat_cic = some ds →
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds :=
  sfStreamPolicyOn_of_checked sfCheckStreamPolicyBool_bs_kissat_cic
theorem sfStreamPolicyOn_bs_cec :
    ∀ ds, sfDecodeFilePure bs_cec = some ds →
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds :=
  sfStreamPolicyOn_of_checked sfCheckStreamPolicyBool_bs_cec
theorem sfStreamPolicyOn_bs_cec_cic :
    ∀ ds, sfDecodeFilePure bs_cec_cic = some ds →
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds :=
  sfStreamPolicyOn_of_checked sfCheckStreamPolicyBool_bs_cec_cic
theorem sfStreamPolicyOn_bs_arisca :
    ∀ ds, sfDecodeFilePure bs_arisca = some ds →
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds :=
  sfStreamPolicyOn_of_checked sfCheckStreamPolicyBool_bs_arisca
theorem sfStreamPolicyOn_bs_arisca_cic :
    ∀ ds, sfDecodeFilePure bs_arisca_cic = some ds →
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds :=
  sfStreamPolicyOn_of_checked sfCheckStreamPolicyBool_bs_arisca_cic

private theorem pe_checkDeclsAux_false_of_bad_ax :
    ∀ {ds : List LkDecl} {declared : List VName} {eqC : Bool},
      (∃ av : LkAxiomVal, LkDecl.axDecl av ∈ ds ∧ ¬ LkAxiomIsCanonStd3 av) →
      sfCheckDeclsPolicyAux declared eqC ds = false
  | [], _, _, ⟨_, hm, _⟩ => by cases hm
  | d :: rest, declared, eqC, ⟨av, hm, hbad⟩ => by
      cases hchk : sfCheckDeclsPolicyAux declared eqC (d :: rest) with
      | false => rfl
      | true =>
        exfalso
        rcases List.mem_cons.mp hm with rfl | hmr
        · unfold sfCheckDeclsPolicyAux at hchk
          simp only [Bool.and_eq_true] at hchk
          exact hbad ((sfCheckAxiomCanonStd3Bool_iff av).mp hchk.2.1)
        · obtain ⟨_, dec', eqC', hrest, _, _⟩ := sfCheckDeclsPolicyAux_step_sound hchk
          rw [pe_checkDeclsAux_false_of_bad_ax ⟨av, hmr, hbad⟩] at hrest; cases hrest

/-- Negative witness (`0` hyps): `bs_kissat_sorry` (non-`std3` `axiom sorryAx`) is REJECTED! -/
theorem sfCheckStreamPolicyBool_bs_kissat_sorry :
    sfCheckStreamPolicyBool bs_kissat_sorry = false := by
  obtain ⟨ds, hdec, _, hany⟩ := sfDecodeFilePure_bs_kissat_sorry
  obtain ⟨d, hdMem, hdAx⟩ := List.any_eq_true.mp hany
  unfold sfCheckStreamPolicyBool sfCheckDeclsPolicyBool; rw [hdec]
  cases d with
  | axDecl av =>
    simp only [beq_iff_eq] at hdAx
    exact pe_checkDeclsAux_false_of_bad_ax
      ⟨av, hdMem, sf_kissat_sorryAx_rejected_by_canonStd3 av hdAx⟩
  | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ =>
    cases hdAx

/-- Negative witness (`0` hyps): malformed magic header `bs_kissat_bad_hdr` is REJECTED! -/
theorem sfCheckStreamPolicyBool_bs_kissat_bad_hdr :
    sfCheckStreamPolicyBool bs_kissat_bad_hdr = false := by
  unfold sfCheckStreamPolicyBool; rw [sfDecodeFilePure_bs_kissat_bad_hdr]

private theorem pe_not_sfUniv_mkNativeBin {bs : List UInt8} {sym ctorNm thmNm : String}
    {b0 b1 wc sr cr : Nat}
    (hdec : sfDecodeFilePure bs =
      some (mkNativeBinDecls sym b0 b1 wc ctorNm thmNm sr cr)) :
    ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs :=
  not_sfUnivStreamPolicyOk_of_hook_induct
    (lps := []) (np := 0)
    (tys := [{ name := lkStrName1 "False", type := .sort .zero, ctors := [] }])
    (isU := false) (nm := stdFalseName) hdec
    (by simp [mkNativeBinDecls, mkNativeBinPreludeDecls])
    (by simp [lkStdHookNames])
    (by simp [lkInductDeclaredNames, lkNameToVName, lkStrName1, stdFalseName, VName.mkStr1])

theorem not_sfUnivStreamPolicyOk_bs_kissat :
    ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat :=
  pe_not_sfUniv_mkNativeBin sfDecodeFilePure_bs_kissat.1
theorem not_sfUnivStreamPolicyOk_bs_kissat_cic :
    ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat_cic :=
  pe_not_sfUniv_mkNativeBin sfDecodeFilePure_bs_kissat_cic
theorem not_sfUnivStreamPolicyOk_bs_cec :
    ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_cec :=
  pe_not_sfUniv_mkNativeBin sfDecodeFilePure_bs_cec
theorem not_sfUnivStreamPolicyOk_bs_cec_cic :
    ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_cec_cic :=
  pe_not_sfUniv_mkNativeBin sfDecodeFilePure_bs_cec_cic
theorem not_sfUnivStreamPolicyOk_bs_arisca :
    ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_arisca :=
  pe_not_sfUniv_mkNativeBin sfDecodeFilePure_bs_arisca
theorem not_sfUnivStreamPolicyOk_bs_arisca_cic :
    ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_arisca_cic :=
  pe_not_sfUniv_mkNativeBin sfDecodeFilePure_bs_arisca_cic

/-! ## 2. Non-Vacuous 19-Rule CastB Step-Indexed Concrete Proofs & Loop/Mode-V Bridges -/

/-- **`0`-Hyp Unconditional 19-Rule CastB `sfUnivStepStreamPolicyOk` on ALL `6` Streams!** -/
theorem sfUnivStepStreamPolicyOk_bs_kissat :
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat :=
  (sfCheckStreamPolicyBool_sound_castB sfCheckStreamPolicyBool_bs_kissat).1
theorem sfUnivStepStreamPolicyOk_bs_kissat_cic :
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat_cic :=
  (sfCheckStreamPolicyBool_sound_castB sfCheckStreamPolicyBool_bs_kissat_cic).1
theorem sfUnivStepStreamPolicyOk_bs_cec :
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_cec :=
  (sfCheckStreamPolicyBool_sound_castB sfCheckStreamPolicyBool_bs_cec).1
theorem sfUnivStepStreamPolicyOk_bs_cec_cic :
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_cec_cic :=
  (sfCheckStreamPolicyBool_sound_castB sfCheckStreamPolicyBool_bs_cec_cic).1
theorem sfUnivStepStreamPolicyOk_bs_arisca :
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_arisca :=
  (sfCheckStreamPolicyBool_sound_castB sfCheckStreamPolicyBool_bs_arisca).1
theorem sfUnivStepStreamPolicyOk_bs_arisca_cic :
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_arisca_cic :=
  (sfCheckStreamPolicyBool_sound_castB sfCheckStreamPolicyBool_bs_arisca_cic).1

/-- **Step-Indexed 19-Rule CastB Loop-Step Transformer (`SfLoopStepSoundCastBStep`)**:
fixes `SfLoopStepSoundCastB` by retaining `DeclAddOutcomeCastB` from
`lkSfCheckDeclHooksSpec_castB_sound_bounded` so the decl loop uses NON-VACUOUS
`SfStreamPolicyOnCastB`! -/
@[expose] def SfLoopStepSoundCastBStep (CanonAxOk : LkAxiomVal → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame KeepMeta : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H m →
    SfSupportedDecl d →
    SfDeclPolicyOn CanonAxOk env lkenv d →
    SfDeclsLiveIn (p :: ps) (d :: ds) H →
    KeepMeta m →
    (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆
     SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
          SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          KeepMeta m' ∧
          env.LE env' ∧
          DeclAddOutcomeCastB budSub bud lkenv env oc d budSub' bud' lkenv' env' oc' ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆
           SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

/-- Directly instantiates `SfLoopStepSoundCastBStep` from
`lkSfCheckDeclHooksSpec_castB_sound_bounded` using ONLY the `StInitMem` 3-word header projection
(ZERO `SfTcStateFrameOk` / `stDest_pres` obstruction!). -/
theorem sfLoopStepSoundCastBStep_of_checkDeclHooks {CanonAxOk : LkAxiomVal → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hStHdr : ∀ {stRaw pool envPtr : BitVec 64} {m : Mem 64}, StInitMem stRaw rt pool envPtr m →
      ∃ R : Mem 64 → Prop,
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    (hProv : ∀ d : LkDecl, SfSupportedDecl d →
      SfAddDeclStepProviderCastB Γext Ψ ro rt pool envPtr StInitMem ScratchPad ScratchOwn d) :
    SfLoopStepSoundCastBStep CanonAxOk StInitMem KeepFrame (SfScratchOwned ScratchOwn kept)
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hSup hPolOn hLiveArr hOwn hMem hPre
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆
      (SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ KeepFrame) ⋆
      (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_used)) m := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
    fperm (sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
      SfDeclsArrayMem declsPtr (idx + 1) ps) (fun _ ha => sfDeclsArrayMem_cons_split ha) t1)
  have hTcHdr : SfTcStateFrameOk rt (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      StInitMem ScratchOwn :=
    { stInit_mono := fun _ _ _ _ _ _ h _ => False.elim h
      stDest_mono := fun _ _ _ _ _ _ h _ => False.elim h
      stInit_header := hStHdr
      stInit_pres := fun _ _ _ h => False.elim h
      stDest_pres := fun _ _ h => False.elim h }
  have hStep := lkSfCheckDeclHooksSpec_castB_sound_bounded
    (Roots := fun q => q ∈ (p :: ps)) (RoFrame := SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ KeepFrame)
    (F0 := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_used) hΨm hcs hMh hTcHdr
    (hProv d hSup) hInv hArrSplit hOwn hSup (sfDeclPolicyOn_to_phase1 hPolOn)
    (sfDeclsLiveIn_head hLiveArr) List.mem_cons_self hPre
  refine lkCps_mono
    (lkSfCheckDeclHooksSpec_mono hMh.mal_mono hMh.free_mono (lkAddDeclFullBodySpec_mono Γext Ψ ro))
    hStep fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hCore', hOwn', hLe', hEnvLe', hOutC⟩ :=
    hres hrc
  exact ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hOwn', hEnvLe', hOutC,
    sfDeclsLiveIn_tail_mono_on hLiveArr hLe', by fperm hCore'⟩

end

private theorem pe_declLoop_castB_stepPolicy_aux {CanonAxOk : LkAxiomVal → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : SfLoopStepSoundCastBStep CanonAxOk StInitMem KeepFrame KeepMeta S_declIn S_declOut
      rt pool st envPtr declsPtr hooks) :
    ∀ (idx : Nat) (dsP ptrs : List (BitVec 64)) (ds : List LkDecl)
      (budSub0 bud0 : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv0 : LkEnv) (env0 : Spec.VEnv) (H0 : LkHeapMap)
      (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
      dsP.length = ds.length →
      (∀ d ∈ ds, SfSupportedDecl d) →
      SfStreamPolicyOnCastB CanonAxOk budSub0 bud0 oc0 lkenv0 env0 ds →
      SfDeclLoopInvCastB rt envPtr budSub0 bud0 oc0 lkenv0 env0 H0 m →
      SfDeclsLiveIn ptrs ds H0 →
      KeepMeta m →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
       StInitMem st rt pool envPtr ⋆
       SfDeclsArrayMem declsPtr idx ptrs ⋆
       KeepFrame ⋆ F_used) m →
      lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q →
      lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_end : Mem 64 → Prop),
              SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
              KeepMeta m' ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_end) m' ∧
              env0.LE env' ∧
              (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
                ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                  (.const stdFalseName []))))
  | idx, [], ptrs, ds, budSub0, bud0, oc0, lkenv0, env0, H0, F_used, m, Q,
      hlen, _, _, hInv, hLive, hMeta, hMem, hPre => by
    cases ds with
    | cons _ _ => simp at hlen
    | nil =>
      cases ptrs with
      | cons _ _ => exact absurd hLive.1 (by simp)
      | nil =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        refine ⟨hPre, fun _ => ⟨budSub0, bud0, oc0, lkenv0, env0, H0,
          SfDeclsArrayMem declsPtr idx [] ⋆ F_used, hInv, hMeta, by fperm hMem,
          Spec.VEnv.le_refl _, fun hF => sfDeclLoopInvCastB_consistent_bounded hInv hF⟩⟩
  | idx, p0 :: restP, ptrs, ds, budSub0, bud0, oc0, lkenv0, env0, H0, F_used, m, Q,
      hlen, hSup, hPol, hInv, hLive, hMeta, hMem, hPre => by
    cases ds with
    | nil => simp at hlen
    | cons d restD =>
      cases ptrs with
      | nil => exact absurd hLive.1 (by simp)
      | cons p restPtr =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        rcases hPre with ⟨⟨Rp, hmCell⟩, hStepPre⟩
        have hEqP : p0 = p := by
          have t1 : (SfDeclsArrayMem declsPtr idx (p :: restPtr) ⋆
              (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
          have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
              SfDeclsArrayMem declsPtr (idx + 1) restPtr)
            (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
          have h1 := loadVal_cell64 hmCell
          have h2 := loadVal_cell64 (by fperm t2 : (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8))
            p ⋆ _) m)
          rw [h1] at h2; exact Option.some.inj h2
        subst hEqP
        refine ⟨⟨Rp, hmCell⟩, ?_⟩
        have hPolD := hPol.1 hInv.1 hInv.2.1 hInv.2.2.1
        have hStepOut := hStep idx p0 restPtr d restD budSub0 bud0 oc0 lkenv0 env0 H0 F_used m _
          hInv (hSup d List.mem_cons_self) hPolD hLive hMeta hMem hStepPre
        refine hOutM _ _ _ _ _ _ hStepOut fun ⟨rc, ⟨⟩⟩ m1 ⟨hNext, hRes1⟩ => ?_
        dsimp only at hNext ⊢
        by_cases hrc : rc ≠ 0#32
        · rw [ite_eq_left hrc] at hNext ⊢; exact ⟨hNext, fun h0 => absurd h0 hrc⟩
        · rw [ite_eq_right hrc] at hNext ⊢
          have hrc0 : rc = 0#32 := Decidable.of_not_not hrc
          obtain ⟨budSub1, bud1, oc1, lkenv1, env1, H1, F1, hInv1, hMeta1, hLe1, hOut1, hLive1,
            hMem1⟩ := hRes1 hrc0
          have hih := pe_declLoop_castB_stepPolicy_aux hOutM hStep (idx + 1) restP restPtr restD
            budSub1 bud1 oc1 lkenv1 env1 H1 F1 m1 Q (by simpa using hlen)
            (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
            (hPol.2 budSub1 bud1 oc1 lkenv1 env1 hOut1)
            hInv1 hLive1 hMeta1 hMem1 hNext
          refine lkSfDeclLoopSpec_mono hOutM hih fun ⟨rcF, ⟨⟩⟩ mF ⟨hqF, hResF⟩ =>
            ⟨hqF, fun hrcF => ?_⟩
          obtain ⟨budSub', bud', oc', lkenv', env', H', F_end, hInv', hMeta', hCore', hLe',
            hCons'⟩ := hResF hrcF
          exact ⟨budSub', bud', oc', lkenv', env', H', F_end, hInv', hMeta', hCore',
            Spec.VEnv.le_trans hLe1 hLe', hCons'⟩

public section

/-- **Non-Vacuous 19-Rule `lkSfCheckDeclsHooksSpec` Soundness** over step-indexed
`SfStreamPolicyOnCastB` with ZERO `SfTcStateFrameOk` / `stDest_pres` obstruction — works with
`lkTcStateInitExtSpec` AND real freeing `lkTcStateDestroyExtSpec` (any `SpecMono S_stDest`)! -/
theorem lkSfCheckDeclsHooksSpec_castB_stepPolicy_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hStIM : SpecMono S_stInit) (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hStInitPres : ∀ {stRaw : BitVec 64} {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
      {m : Mem 64} {K : Post [i32]}, stRaw ≠ 0#64 →
      (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆ P) m → SfScratchOwned ScratchOwn kept m →
      S_stInit (stRaw, rt, pool, envPtr, ()) m K (fun _ _ _ _ => False) →
      S_stInit (stRaw, rt, pool, envPtr, ()) m (fun (ok, ()) m' => K (ok, ()) m' ∧
        (ok ≠ 0#32 → (LkLiveHeapInvCore rt H0 ⋆ StInitMem stRaw rt pool envPtr ⋆ P) m' ∧
          SfScratchOwned ScratchOwn kept m')) (fun _ _ _ _ => False))
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundCastBStep CanonAxOk StInitMem (ScratchPad 216#64 stRaw)
        (SfScratchOwned ScratchOwn [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB8) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨upEnv, R0, hm0, hbr⟩
  refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64; · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (kept := []) (by decide) (by fperm hEmptyMem :
      (LkLiveHeapInvCore rt H0 ⋆ (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        F0)) m0) (fun _ h => by cases h) hbr) fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hs : stRaw = 0#64; · rw [ite_eq_left hs] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hs] at h1 ⊢; obtain ⟨hm1a, hOwnSt1, _, _⟩ := hSt1 hs
  have hOwn1 : SfScratchOwned ScratchOwn [(216#64, stRaw)] m1 := fun bp hbp => by
    simp only [List.mem_singleton] at hbp; subst hbp; exact hOwnSt1
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆
      (ScratchPad 216#64 stRaw ⋆ lkEnvLiveMem H0 envPtr {} ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine hStIM _ _ _ _ _ _ (hStInitPres hs hm1 hOwn1 h1) fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢; obtain ⟨hm2a, hOwn2⟩ := hOk2 hok
  have hm2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆ StInitMem stRaw rt pool envPtr ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ ScratchPad 216#64 stRaw ⋆ F0) m2 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm2a
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hdsLen : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    have hle := (sfDecodeFilePure_supported hDec).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold sfMaxTableItems at hle; omega)]
  refine ⟨dsP, hlenP, hfitP, ?_⟩
  have hInv2 : SfDeclLoopInvCastB rt envPtr VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m2 :=
    sfDeclLoopInvCastB_empty (by dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm2; fperm hm2)
  have hLpOut := pe_declLoop_castB_stepPolicy_aux hOutM (hStep stRaw) 0 dsP ptrs ds
    VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 F0 m2
    (fun (rc, ()) m3 => lkCps S_stDest (stRaw, ()) (fun () m4 =>
      lkCps S_free (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3)
    (hlenP.trans hdsLen) (sfDecodeFilePure_supported hDec).2 hPol hInv2 hLive0 hOwn2 hm2 hlp2
  refine lkSfDeclLoopSpec_mono hOutM hLpOut fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  refine hStDM _ _ _ _ _ _ h3 fun () _ h4 =>
    hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', _, _, hInv3, _, _, hLe', hCons'⟩ := hRes3 hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hInv3.1, hInv3.2.1, hInv3.2.2.1, hLe', hCons'⟩

/-- **Non-Vacuous Zero-Policy-Hypothesis Mode-V `hbodySpec` Bridge (`#[bs_kissat, mv_kissat]` &
ANY `sfUnivModeVArenaDomChecked` + `sfCheckStreamPolicyBool` Input!):**
plugs `sfUnivModeVArenaDomChecked` (discharging `hsz`, `hMv8`, `hMvTl` automatically!) AND
`sfCheckStreamPolicyBool_sound_streamPolicyOn` directly into `SF-D2`'s
`lk_sf_check_arena_native_modeV_hbody_bridge`! -/
theorem lk_sf_check_arena_native_modeV_hbody_checked_bridge
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomChecked ins = true)
    (hPolBool : sfCheckStreamPolicyBool ins[0]! = true)
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : Array (List UInt8),
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          LkSingleFileNativePostStd3 (fun xs => (sfDecodeFilePure xs[0]!).getD []) ins
            ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundB8 ins[0]! ∧
            ((inBufs[1]!).1 ≠ 0#64 → ∃ mvM, univDecodeModeVBlobPure ins[1]! = some mvM)))
      (fun _ _ _ _ => False) := by
  obtain ⟨hsz, hMv8, hMvTl⟩ := sfUnivModeVArenaDomChecked_extract_guards hDom
  exact lk_sf_check_arena_native_modeV_hbody_bridge deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    (by decide) hStDM hStDXf hStD hOutM hDeclOut hsz hin hscr hnwi
    (fun _ => hMv8) (fun _ => hMvTl) hm (sfStreamPolicyOn_of_checked hPolBool) hStep hPre

/-- **Concrete `#[bs_kissat, mv_kissat]` Mode-V `hbodySpec` Bridge (`0` Domain Hyps, `0` Policy
Hyps!)**: discharges BOTH `sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true` AND
`sfCheckStreamPolicyBool bs_kissat = true` unconditionally! -/
theorem lk_sf_check_arena_native_modeV_hbody_kissat_zeroPolicyHyp
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : Array (List UInt8),
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          LkSingleFileNativePostStd3 (fun xs => (sfDecodeFilePure xs[0]!).getD [])
            #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundB8 bs_kissat ∧
            ((inBufs[1]!).1 ≠ 0#64 → ∃ mvM, univDecodeModeVBlobPure mv_kissat = some mvM)))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_checked_bridge deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut sfUnivModeVArenaDomChecked_bs_mv_kissat
    sfCheckStreamPolicyBool_bs_kissat hin hscr hnwi hm hStep hPre

/-! ## 3. Zero-Mock Compiled-C0 `lk_sf_check_expr_std3`, Mode-V Axiom Enforcement, & Audit -/

end

attribute [local irreducible] sfCanonΓL1 sfCanonΓplain sfNativeBinPlainΓ

private theorem pe_sublist_filter {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem pe_lkNameMod_sub_core : List.Sublist lkNameMod.fns lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, Core.ExprEq.lkExprEqMod, Core.Expr.lkExprMod, Core.Level.lkLevelMod]
  exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)

private theorem pe_rtCoreEnv_sub6 {c dl e sc wp dec : List Fn}
    (hC : List.Sublist c lkCoreFullMod.fns) (hDl : List.Sublist dl Env.Decl.lkDecl_fns)
    (hE : List.Sublist e lkSfEnvLocalCore_fns) (hS : List.Sublist sc lkStd3CleanCache_fns)
    (hW : List.Sublist wp lkWpHookMod.fns) (hD : List.Sublist dec lkSfDecodeLayer1_fns) :
    List.Sublist (c ++ dl ++ e ++ sc ++ wp ++ dec) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1 := ((hC.append hDl).append hE).append (List.nil_sublist lkSfEnvLocalRt_fns)
  have h2 := ((((h1.append hS).append (List.nil_sublist lkWhnfCore_fns)).append
    (List.nil_sublist lkC0pp1Util_fns)).append (List.nil_sublist lkRbMap_fns)).append
    (List.nil_sublist lkSfBufferCore_fns)
  have h3 := ((((h2.append (List.nil_sublist Core.ExprMap.lkExprMap_fns)).append
    (List.nil_sublist TypeChecker.LocalCtx.lkLocalCtx_fns)).append
    (List.nil_sublist Env.Quot.lkQuot_fns)).append hW).append hD
  simpa only [List.append_nil, List.nil_append, List.append_assoc] using h3

private theorem pe_wpHook_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) {S : Spec f.as f.rs} (hf : f ∈ lkWpHookMod.fns) (hlive : sfIsLiveName f.name = true)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_wpHook ro hnd f hf hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hspec rfl xs m Q X hs)

private theorem pe_wpHook_codec (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns) (hl : sfIsLiveName f.name = true)
    (hs : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkHookCodecSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  pe_wpHook_has ro hnd f hf hl (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hs)))))

private theorem pe_wpHook_env (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns) (hl : sfIsLiveName f.name = true)
    (hs : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkHookEnvSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  pe_wpHook_has ro hnd f hf hl (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hs)))))

private theorem pe_wpHook_pg (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns) (hl : sfIsLiveName f.name = true)
    (hs : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkHookProofGateSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  pe_wpHook_has ro hnd f hf hl (List.mem_append_left _ (List.mem_append_right _ hs))

private theorem pe_roExprIsGroundSpec_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, a, b, c, d, hq⟩ | ⟨hdr, d, R, a, b, c, e, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, a, b, c, e, hi _ _ hq⟩)

private theorem pe_roNameEqSpec_mono : SpecMono lkRoNameEqSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, na, nb, R, h1, h2, h3, hq⟩ hi =>
    ⟨m_ro, na, nb, R, h1, h2, h3, fun r a b c => hi _ _ (hq r a b c)⟩

private theorem pe_roNameIsStdQuotSpec_mono : SpecMono lkRoNameIsStdQuotSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, nm, R, h1, h2, hq⟩ hi => ⟨m_ro, nm, R, h1, h2, hi _ _ hq⟩

private theorem pe_roCinfoIsSafeDeclSpec_mono : SpecMono lkRoCinfoIsSafeDeclSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, ci, qk, R, h1, h2, h3, hq⟩ hi => ⟨m_ro, ci, qk, R, h1, h2, h3, hi _ _ hq⟩

private theorem pe_roEnqueueCinfoNamesSpec_mono : SpecMono lkRoEnqueueCinfoNamesSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, ci, vw, vl, vn, R, h1, h2, h3, h4, h5, h6, hq⟩ hi =>
    ⟨m_ro, ci, vw, vl, vn, R, h1, h2, h3, h4, h5, h6,
      fun r vw' vl' vn' m' a b c d e f => hi _ _ (hq r vw' vl' vn' m' a b c d e f)⟩

private theorem pe_roPushCinfoExprsSpec_mono : SpecMono lkRoPushCinfoExprsSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, ci, tv, ws, sp, R, h1, h2, h3, h4, h5, h6, hq⟩ hi =>
    ⟨m_ro, ci, tv, ws, sp, R, h1, h2, h3, h4, h5, h6,
      fun r ws' sp' m' a b c d => hi _ _ (hq r ws' sp' m' a b c d)⟩

private theorem pe_roScanExprStkSpec_mono : SpecMono lkRoScanExprStkSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ws1, ws2, ws3, es, vn, R,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hq⟩ hi =>
    ⟨m_ro, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ws1, ws2, ws3, es, vn, R,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      fun b1 b2 b3 c1 c2 c3 d1 m' p1 p2 p3 p4 p5 p6 p7 p8 p9 =>
        hi _ _ (hq b1 b2 b3 c1 c2 c3 d1 m' p1 p2 p3 p4 p5 p6 p7 p8 p9)⟩

private theorem pe_cinfoNameSpec_mono : SpecMono (lkCinfoCValFieldSpec 0) :=
  fun _ _ _ _ _ _ ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩

private theorem pe_canonAxRoSpec_mono : SpecMono lkSfCheckCanonStd3AxiomRoSpec := by
  rintro ⟨ciO, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨m_ro, hdr, R, a, b, c, d, e, hq⟩ | ⟨m_ro, cv, isU, R, h1, h2, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨m_ro, hdr, R, a, b, c, d, e, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨m_ro, cv, isU, R, h1, h2, fun r a b c => hi _ _ (hq r a b c)⟩)

private theorem pe_seenFindSpec_mono : SpecMono (lkSfSeenFindSpec lkRoNameEqSpec) := by
  have hlp : ∀ (seen nm sl : BitVec 64) (idx : Nat) (xs : List (BitVec 64)) (m : Mem 64)
      (K1 K2 : Post [i64]), (∀ r m', K1 r m' → K2 r m') →
      lkSfSeenFindLoopSpec lkRoNameEqSpec seen nm sl idx xs m K1 →
      lkSfSeenFindLoopSpec lkRoNameEqSpec seen nm sl idx xs m K2 := by
    intro seen nm sl idx xs; induction xs generalizing idx with
    | nil => intro m K1 K2 hi h; exact hi _ _ h
    | cons x rest ih =>
      intro m K1 K2 hi ⟨hcell, hbr⟩
      refine ⟨hcell, ?_⟩
      by_cases hx : x = nm
      · rw [ite_eq_left hx] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hx] at hbr ⊢
        refine pe_roNameEqSpec_mono _ _ _ _ _ _ hbr fun ⟨eq, ⟨⟩⟩ m' h' => ?_; dsimp only at h' ⊢
        by_cases he : eq ≠ 0#32
        · rw [ite_eq_left he] at h' ⊢; exact hi _ _ h'
        · rw [ite_eq_right he] at h' ⊢; exact ih (idx + 1) m' K1 K2 hi h'
  rintro ⟨seen, sl, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨xs, h1, h2, h3⟩ hi
  exact ⟨xs, h1, h2, hlp seen nm sl 0 xs m Q1 Q2 hi h3⟩

private theorem pe_dfsPushDepsSpec_mono :
    SpecMono (lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSpec)) := by
  have hlp : ∀ (raw vl : BitVec 64) (fuel : Nat) (sl ds k : BitVec 64) (m : Mem 64)
      (K1 K2 : Post [i32]), (∀ r m', K1 r m' → K2 r m') →
      lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSpec) raw vl fuel sl ds k m K1 →
      lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSpec) raw vl fuel sl ds k m K2 := by
    intro raw vl fuel; induction fuel with
    | zero =>
      intro sl ds k m K1 K2 hi ⟨h1, oS, oD, R, hm, hk⟩
      exact ⟨h1, oS, oD, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
    | succ f ih =>
      intro sl ds k m K1 K2 hi h; dsimp only [lkSfDfsPushLoopSpec] at h ⊢
      by_cases hult : k.ult vl = false
      · rw [ite_eq_left hult] at h ⊢; rcases h with ⟨oS, oD, R, hm, hk⟩
        exact ⟨oS, oD, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
      rw [ite_eq_right hult] at h ⊢; rcases h with ⟨dep, Rd, hmd, hsf⟩
      refine ⟨dep, Rd, hmd, pe_seenFindSpec_mono _ _ _ _ _ _ hsf fun ⟨j, ⟨⟩⟩ m1 h1 => ?_⟩
      dsimp only at h1 ⊢
      by_cases hj : j.ult sl = true
      · rw [ite_eq_left hj] at h1 ⊢; rcases h1 with ⟨st, Rs, hms, hbr⟩
        refine ⟨st, Rs, hms, ?_⟩
        by_cases hs1 : st = 1#64; · rw [ite_eq_left hs1] at hbr ⊢; exact hi _ _ hbr
        rw [ite_eq_right hs1] at hbr ⊢
        by_cases hs0 : st = 0#64
        · rw [ite_eq_left hs0] at hbr ⊢
          by_cases hc : (512#64 : BitVec 64).ule ds = true
          · rw [ite_eq_left hc] at hbr ⊢; exact hi _ _ hbr
          rw [ite_eq_right hc] at hbr ⊢; rcases hbr with ⟨os, Rk, hmk, hk2⟩
          exact ⟨os, Rk, hmk, fun m2 hm2 => ih _ _ _ m2 K1 K2 hi (hk2 m2 hm2)⟩
        rw [ite_eq_right hs0] at hbr ⊢; exact ih _ _ _ m1 K1 K2 hi hbr
      rw [ite_eq_right hj] at h1 ⊢
      by_cases hc : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
      · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right hc] at h1 ⊢; rcases h1 with ⟨o1, o2, o3, Rn, hmn, hk2⟩
      exact ⟨o1, o2, o3, Rn, hmn, fun m2 hm2 => ih _ _ _ m2 K1 K2 hi (hk2 m2 hm2)⟩
  rintro ⟨raw, vl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨sl, ds, R0, fuel, hm, h⟩ hi
  exact ⟨sl, ds, R0, fuel, hm, hlp raw vl fuel sl ds 0#64 m Q1 Q2 hi h⟩

public section

/-- Zero-mock `LkSfDfsScanSpecs` bundle inside `sfCanonΓL1`. -/
@[expose] def lkSfDfsScanRealSpecs : LkSfDfsScanSpecs where
  S_enq := lkRoEnqueueCinfoNamesSpec
  S_push := lkRoPushCinfoExprsSpec
  S_cget := lkRoCtorGetSpec
  S_scan := lkRoScanExprStkSpec
  S_pdeps := lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSpec)

/-- Zero-mock `lk_sf_dfs_scan_cinfo` spec inside `sfCanonΓL1`. -/
abbrev lkSfDfsScanCinfoRealSpec : Spec [i64, i64, i64] [i64] :=
  lkSfDfsScanCinfoSpec lkSfDfsScanRealSpecs

/-- Zero-mock `LkSfStd3Specs` bundle wired directly to `SF-1a`'s `lkSfCheckCanonStd3AxiomRoSpec`,
`lkWpHookMod`, and `Std3CleanCacheWp` (`0` mocks!). -/
@[expose] def lkSfStd3RealSpecs : LkSfStd3Specs where
  S_isPtr := lkRoIsPtrSpec
  S_isGnd := lkRoExprIsGroundSpec
  S_cleanValid := lkEnvCleanValidSpec
  S_cget := lkRoCtorGetSpec
  S_isClean := lkEnvIsEntryCleanSpec
  S_mal := c0MheapMallocSpec
  S_free := c0MheapFreeSpec
  S_scan := lkRoScanExprStkSpec
  S_find := lkSfEnvFindLocalSpec
  S_safe := lkRoCinfoIsSafeDeclSpec
  S_cinm := lkCinfoCValFieldSpec 0
  S_neq := lkRoNameEqSpec
  S_tag := lkRoObjTagSpec
  S_canonAx := lkSfCheckCanonStd3AxiomRoSpec
  S_quot := lkRoNameIsStdQuotSpec
  S_scanCi := lkSfDfsScanCinfoRealSpec

/-- Zero-mock real compiled `lk_sf_check_expr_std3` spec inside `sfCanonΓL1`! -/
@[expose] def lkSfCheckExprStd3RealSpec : Spec [i64, i64, i64] [i32] :=
  lkSfCheckExprStd3Spec lkSfStd3RealSpecs

end

private theorem pe_dfsScanCinfoRealSpec_mono : SpecMono lkSfDfsScanCinfoRealSpec := by
  rintro ⟨raw, ci, steps, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ov, Rvl, hmv, hk1⟩ hi
  dsimp only [lkSfDfsScanCinfoRealSpec, lkSfDfsScanCinfoSpec, lkSfDfsScanRealSpecs, lkCps] at hk1 ⊢
  refine ⟨ov, Rvl, hmv, fun mC1 hmC1 =>
    pe_roEnqueueCinfoNamesSpec_mono _ _ _ _ _ _ (hk1 mC1 hmC1) fun ⟨eok, ⟨⟩⟩ mE hE => ?_⟩
  dsimp only at hE ⊢; by_cases he : eok = 0#32; · rw [ite_eq_left he] at hE ⊢; exact hi _ _ hE
  rw [ite_eq_right he] at hE ⊢; rcases hE with ⟨osp, Rsp, hms, hkE1⟩
  refine ⟨osp, Rsp, hms, fun mE1 hmE1 =>
    pe_roPushCinfoExprsSpec_mono _ _ _ _ _ _ (hkE1 mE1 hmE1) fun ⟨pok, ⟨⟩⟩ mP hP => ?_⟩
  dsimp only at hP ⊢; by_cases hp : pok = 0#32; · rw [ite_eq_left hp] at hP ⊢; exact hi _ _ hP
  rw [ite_eq_right hp] at hP ⊢
  refine lkRoCtorGetSpec_mono _ _ _ _ _ _ hP fun ⟨v, ⟨⟩⟩ _ hV =>
    lkRoCtorGetSpec_mono _ _ _ _ _ _ hV fun ⟨cv, ⟨⟩⟩ _ hCv =>
    lkRoCtorGetSpec_mono _ _ _ _ _ _ hCv fun ⟨lps, ⟨⟩⟩ _ hLp =>
    pe_roScanExprStkSpec_mono _ _ _ _ _ _ hLp fun ⟨st2, ⟨⟩⟩ mSc ⟨esp2, Re2, hme2, hSc⟩ =>
    ⟨esp2, Re2, hme2, ?_⟩
  dsimp only at hSc ⊢; by_cases he2 : esp2 ≠ 0#64
  · rw [ite_eq_left he2] at hSc ⊢; exact hi _ _ hSc
  rw [ite_eq_right he2] at hSc ⊢; rcases hSc with ⟨vl2, Rvl2, hmv2, hPd⟩
  refine ⟨vl2, Rvl2, hmv2, pe_dfsPushDepsSpec_mono _ _ _ _ _ _ hPd fun ⟨dok, ⟨⟩⟩ mD hD => ?_⟩
  dsimp only at hD ⊢; by_cases hd : dok = 0#32
  · rw [ite_eq_left hd] at hD ⊢; exact hi _ _ hD
  · rw [ite_eq_right hd] at hD ⊢; exact hi _ _ hD

public section

theorem lkSfCheckExprStd3RealSpec_mono : SpecMono lkSfCheckExprStd3RealSpec := by
  have hSeedM : ∀ raw sf sl ds k0 m (Kf1 Kf2 : Mem 64 → Prop)
      (Kd1 Kd2 : BitVec 64 → BitVec 64 → Mem 64 → Prop),
      (∀ m', Kf1 m' → Kf2 m') → (∀ a b m', Kd1 a b m' → Kd2 a b m') →
      lkSfSeedLoopSpec raw sf sl ds k0 m Kf1 Kd1 →
      lkSfSeedLoopSpec raw sf sl ds k0 m Kf2 Kd2 := by
    intro raw sf; induction sf with
    | zero =>
      intro sl ds k0 m Kf1 Kf2 Kd1 Kd2 _ hkd ⟨vl, Rv, hmv, hult, hdone⟩
      exact ⟨vl, Rv, hmv, hult, hkd _ _ _ hdone⟩
    | succ f ih =>
      intro sl ds k0 m Kf1 Kf2 Kd1 Kd2 hkf hkd ⟨vl, Rv, hmv, hbr⟩
      refine ⟨vl, Rv, hmv, ?_⟩
      by_cases hu : k0.ult vl = false
      · rw [ite_eq_left hu] at hbr ⊢; exact hkd _ _ _ hbr
      rw [ite_eq_right hu] at hbr ⊢
      by_cases hc : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
      · rw [ite_eq_left hc] at hbr ⊢; exact hkf _ hbr
      rw [ite_eq_right hc] at hbr ⊢; rcases hbr with ⟨dep, o1, o2, o3, Rd, hmd, hk1⟩
      exact ⟨dep, o1, o2, o3, Rd, hmd, fun m1 hm1 =>
        ih _ _ _ m1 Kf1 Kf2 Kd1 Kd2 hkf hkd (hk1 m1 hm1)⟩
  have hAfterColM : ∀ raw st1 sl ds2 ci m (K1 K2 : Post [i32])
      (N1 N2 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop),
      (∀ r m', K1 r m' → K2 r m') → (∀ a b c m', N1 a b c m' → N2 a b c m') →
      lkSfDfsAfterColorSpec lkSfStd3RealSpecs raw st1 sl ds2 ci m K1 N1 →
      lkSfDfsAfterColorSpec lkSfStd3RealSpecs raw st1 sl ds2 ci m K2 N2 := by
    intro raw st1 sl ds2 ci m K1 K2 N1 N2 hk hn ⟨oS, oD, Rpd, hm, hkPd⟩
    dsimp only [lkSfDfsAfterColorSpec, lkSfStd3RealSpecs, lkCps] at hkPd ⊢
    refine ⟨oS, oD, Rpd, hm, fun mPd hmPd =>
      pe_dfsScanCinfoRealSpec_mono _ _ _ _ _ _ (hkPd mPd hmPd) fun ⟨st2, ⟨⟩⟩ mD hD => ?_⟩
    dsimp only at hD ⊢; by_cases hb : st2 = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hb] at hD ⊢; exact hk _ _ hD
    rw [ite_eq_right hb] at hD ⊢; rcases hD with ⟨sl', ds', Rr, hmr, hN⟩
    exact ⟨sl', ds', Rr, hmr, hn _ _ _ _ hN⟩
  have hAfterTagM : ∀ raw st1 sl ds1 item ci ciTag m (K1 K2 : Post [i32])
      (N1 N2 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop),
      (∀ r m', K1 r m' → K2 r m') → (∀ a b c m', N1 a b c m' → N2 a b c m') →
      lkSfDfsAfterTagSpec lkSfStd3RealSpecs raw st1 sl ds1 item ci ciTag m K1 N1 →
      lkSfDfsAfterTagSpec lkSfStd3RealSpecs raw st1 sl ds1 item ci ciTag m K2 N2 := by
    intro raw st1 sl ds1 item ci ciTag m K1 K2 N1 N2 hk hn h
    dsimp only [lkSfDfsAfterTagSpec] at h ⊢
    by_cases hdt : ciTag = 1#32 ∨ ciTag = 2#32
    · rw [ite_eq_left hdt] at h ⊢
      by_cases hc : (512#64 : BitVec 64).ule ds1 = true
      · rw [ite_eq_left hc] at h ⊢; exact hk _ _ h
      rw [ite_eq_right hc] at h ⊢; rcases h with ⟨o1, o2, Rg, hmg, hkC⟩
      exact ⟨o1, o2, Rg, hmg, fun mC hmC => hAfterColM _ _ _ _ _ mC K1 K2 N1 N2 hk hn (hkC mC hmC)⟩
    rw [ite_eq_right hdt] at h ⊢; rcases h with ⟨o1, Rb, hmb, hkC⟩
    exact ⟨o1, Rb, hmb, fun mC hmC => hAfterColM _ _ _ _ _ mC K1 K2 N1 N2 hk hn (hkC mC hmC)⟩
  have hDfsM : ∀ env raw df stp sl ds m (K1 K2 : Post [i32]), (∀ r m', K1 r m' → K2 r m') →
      lkSfDfsLoopSpec lkSfStd3RealSpecs env raw df stp sl ds m K1 →
      lkSfDfsLoopSpec lkSfStd3RealSpecs env raw df stp sl ds m K2 := by
    intro env raw df; induction df with
    | zero => intro stp sl ds m K1 K2 hk ⟨h1, h2⟩; exact ⟨h1, hk _ _ h2⟩
    | succ f ih =>
      intro stp sl ds m K1 K2 hk h; dsimp only [lkSfDfsLoopSpec] at h ⊢
      by_cases hd0 : ds = 0#64; · rw [ite_eq_left hd0] at h ⊢; exact hk _ _ h
      rw [ite_eq_right hd0] at h ⊢
      by_cases hlim : (65536#64 : BitVec 64).ule stp = true
      · rw [ite_eq_left hlim] at h ⊢; exact hk _ _ h
      rw [ite_eq_right hlim] at h ⊢; rcases h with ⟨item, Ri, hmi, hbr⟩; refine ⟨item, Ri, hmi, ?_⟩
      by_cases hhi : (item &&& 0x8000000000000000#64) ≠ 0#64
      · rw [ite_eq_left hhi] at hbr ⊢; rcases hbr with ⟨os, Rc, hmc, hk1⟩
        exact ⟨os, Rc, hmc, fun m1 hm1 => ih _ _ _ m1 K1 K2 hk (hk1 m1 hm1)⟩
      rw [ite_eq_right hhi] at hbr ⊢; rcases hbr with ⟨st, Rst, hms, hbrSt⟩
      refine ⟨st, Rst, hms, ?_⟩
      by_cases hs2 : st = 2#64; · rw [ite_eq_left hs2] at hbrSt ⊢; exact ih _ _ _ m K1 K2 hk hbrSt
      rw [ite_eq_right hs2] at hbrSt ⊢
      by_cases hs1 : st = 1#64; · rw [ite_eq_left hs1] at hbrSt ⊢; exact hk _ _ hbrSt
      rw [ite_eq_right hs1] at hbrSt ⊢; rcases hbrSt with ⟨nm, Rnm, hmn, hcl⟩
      dsimp only [lkSfStd3RealSpecs, lkCps] at hcl ⊢
      refine ⟨nm, Rnm, hmn, lkEnvIsEntryCleanSpec_mono _ _ _ _ _ _ hcl fun ⟨icl, ⟨⟩⟩ mCl hCl => ?_⟩
      dsimp only at hCl ⊢; by_cases hic : icl ≠ 0#32
      · rw [ite_eq_left hic] at hCl ⊢; rcases hCl with ⟨os, Rcl, hmcl, hkCl⟩
        exact ⟨os, Rcl, hmcl, fun m2 hm2 => ih _ _ _ m2 K1 K2 hk (hkCl m2 hm2)⟩
      rw [ite_eq_right hic] at hCl ⊢
      refine lkSfEnvFindLocalSpec_mono _ _ _ _ _ _ hCl fun ⟨ci, ⟨⟩⟩ mF hF => ?_; dsimp only at hF ⊢
      by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at hF ⊢; exact hk _ _ hF
      rw [ite_eq_right hci] at hF ⊢
      refine pe_roCinfoIsSafeDeclSpec_mono _ _ _ _ _ _ hF fun ⟨sf, ⟨⟩⟩ mS hS => ?_
      dsimp only at hS ⊢; by_cases hsf : sf = 0#32; · rw [ite_eq_left hsf] at hS ⊢; exact hk _ _ hS
      rw [ite_eq_right hsf] at hS ⊢
      refine pe_cinfoNameSpec_mono _ _ _ _ _ _ hS fun ⟨cnm, ⟨⟩⟩ _ hCn =>
        pe_roNameEqSpec_mono _ _ _ _ _ _ hCn fun ⟨neq, ⟨⟩⟩ mEq hEq => ?_
      dsimp only at hEq ⊢; by_cases hnq : neq = 0#32
      · rw [ite_eq_left hnq] at hEq ⊢; exact hk _ _ hEq
      rw [ite_eq_right hnq] at hEq ⊢
      refine lkRoObjTagSpec_mono _ _ _ _ _ _ hEq fun ⟨ciTag, ⟨⟩⟩ mT hT => ?_; dsimp only at hT ⊢
      have hAT := fun mTag h => hAfterTagM raw (stp + 1#64) sl (ds - 1#64) item ci ciTag mTag
        K1 K2 _ _ hk (fun a b c mN hN => ih a b c mN K1 K2 hk hN) h
      by_cases hax : ciTag = 0#32
      · rw [ite_eq_left hax] at hT ⊢
        refine pe_canonAxRoSpec_mono _ _ _ _ _ _ hT fun ⟨axOk, ⟨⟩⟩ mA hA => ?_; dsimp only at hA ⊢
        by_cases ha : axOk = 0#32; · rw [ite_eq_left ha] at hA ⊢; exact hk _ _ hA
        · rw [ite_eq_right ha] at hA ⊢; exact hAT mA hA
      rw [ite_eq_right hax] at hT ⊢
      by_cases hqt : ciTag = 4#32
      · rw [ite_eq_left hqt] at hT ⊢
        refine pe_roNameIsStdQuotSpec_mono _ _ _ _ _ _ hT fun ⟨qOk, ⟨⟩⟩ mQ hQ => ?_
        dsimp only at hQ ⊢; by_cases hq : qOk = 0#32; · rw [ite_eq_left hq] at hQ ⊢; exact hk _ _ hQ
        · rw [ite_eq_right hq] at hQ ⊢; exact hAT mQ hQ
      rw [ite_eq_right hqt] at hT ⊢
      refine pe_roNameIsStdQuotSpec_mono _ _ _ _ _ _ hT fun ⟨isQ, ⟨⟩⟩ mQ hQ => ?_
      dsimp only at hQ ⊢; by_cases hq : isQ ≠ 0#32; · rw [ite_eq_left hq] at hQ ⊢; exact hk _ _ hQ
      · rw [ite_eq_right hq] at hQ ⊢; exact hAT mQ hQ
  rintro ⟨rt, env, proofO, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfCheckExprStd3RealSpec, lkSfCheckExprStd3Spec, lkSfStd3RealSpecs, lkCps] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, R0, hm0, hbr⟩; refine ⟨up, R0, hm0, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢
  refine lkRoIsPtrSpec_mono _ _ _ _ _ _ hbr fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hip] at h1 ⊢
  refine pe_roExprIsGroundSpec_mono _ _ _ _ _ _ h1 fun ⟨ig, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hig : ig = 0#32; · rw [ite_eq_left hig] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hig] at h2 ⊢
  let slowBody (Q : Post [i32]) (mS : Mem 64) : Prop :=
    lkCps c0MheapMallocSpec (rt, 13408#64, ()) (fun (raw, ()) m3 =>
      if raw = 0#64 then Q (0#32, ()) m3
      else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
        (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆ cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
        ∀ m4, (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
            65536#64 (raw + 3152#64) 128#64 65536#64 ⋆ cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
          lkCps lkRoScanExprStkSpec (raw, 0x00000F0000000000#64, 0#64, ()) (fun (st0, ()) m5 =>
            ∃ (esp : BitVec 64) (R5 : Mem 64 → Prop), (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
              let kFreeF := fun mF =>
                lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (0#32, ()) m6) mF
              let kFin : Post [i32] := fun (ok, ()) mF =>
                lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m7 => Q (ok, ()) m7) mF
              if esp ≠ 0#64 then kFreeF m5
              else ∃ sf, lkSfSeedLoopSpec raw sf 0#64 0#64 0#64 m5 kFreeF (fun sl0 ds0 m6 =>
                ∃ df, lkSfDfsLoopSpec lkSfStd3RealSpecs env raw df st0 sl0 ds0 m6 kFin)) m4) mS
  have hSlow : ∀ mS, slowBody Q1 mS → slowBody Q2 mS := by
    intro mS hS
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hS fun ⟨raw, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hr : raw = 0#64; · rw [ite_eq_left hr] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hr] at h3 ⊢
    rcases h3 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0, Rs, hms, hk4⟩
    refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0, Rs, hms, fun m4 hm4 =>
      pe_roScanExprStkSpec_mono _ _ _ _ _ _ (hk4 m4 hm4) fun ⟨st0, ⟨⟩⟩ m5 ⟨esp, R5, hm5, h5⟩ =>
        ⟨esp, R5, hm5, ?_⟩⟩
    dsimp only at h5 ⊢; by_cases hesp : esp ≠ 0#64
    · rw [ite_eq_left hesp] at h5 ⊢
      exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h5 fun () m6 => hi _ m6
    rw [ite_eq_right hesp] at h5 ⊢; rcases h5 with ⟨sf, hseed⟩
    exact ⟨sf, hSeedM raw sf 0#64 0#64 0#64 m5 _ _ _ _
      (fun mF hf => c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hf fun () m6 => hi _ m6)
      (fun sl0 ds0 m6 ⟨df, hdfs⟩ => ⟨df, hDfsM env raw df st0 sl0 ds0 m6 _ _
        (fun ⟨ok, ⟨⟩⟩ mF hf => c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hf fun () m7 => hi _ m7) hdfs⟩)
      hseed⟩
  refine lkEnvCleanValidSpec_mono _ _ _ _ _ _ h2 fun ⟨cv, ⟨⟩⟩ m2a h2a => ?_; dsimp only at h2a ⊢
  by_cases hcv : cv = 0#32; · rw [ite_eq_left hcv] at h2a ⊢; exact hSlow m2a h2a
  rw [ite_eq_right hcv] at h2a ⊢
  refine lkRoObjTagSpec_mono _ _ _ _ _ _ h2a fun ⟨ptg, ⟨⟩⟩ m2b h2b => ?_; dsimp only at h2b ⊢
  by_cases hpt : ptg ≠ 4#32; · rw [ite_eq_left hpt] at h2b ⊢; exact hSlow m2b h2b
  rw [ite_eq_right hpt] at h2b ⊢
  refine lkRoCtorGetSpec_mono _ _ _ _ _ _ h2b fun ⟨pus, ⟨⟩⟩ m2c h2c => ?_; dsimp only at h2c ⊢
  by_cases hpu : pus ≠ 1#64; · rw [ite_eq_left hpu] at h2c ⊢; exact hSlow m2c h2c
  rw [ite_eq_right hpu] at h2c ⊢
  refine lkRoCtorGetSpec_mono _ _ _ _ _ _ h2c fun ⟨pnm, ⟨⟩⟩ m2d h2d =>
    lkEnvIsEntryCleanSpec_mono _ _ _ _ _ _ h2d fun ⟨icl, ⟨⟩⟩ m2e h2e => ?_
  dsimp only at h2e ⊢; by_cases hic : icl ≠ 0#32
  · rw [ite_eq_left hic] at h2e ⊢; exact hi _ _ h2e
  · rw [ite_eq_right hic] at h2e ⊢; exact hSlow m2e h2e

/-- Lift `lk_env_find_entry_state` into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks!). -/
theorem sfCanonΓL1_has_env_find_entry_state (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_find_entry_state" lkEnvFindEntryStateSpec := by
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    pe_sublist_filter (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns :=
    ((List.nil_sublist lkMpzBridgeMod.fns).append hNm).trans pe_lkNameMod_sub_core
  have hScF : List.Sublist [lk_env_find_entry_state] lkStd3CleanFlags_fns :=
    pe_sublist_filter (·.name == "lk_env_find_entry_state") rfl
  have hSc : List.Sublist [lk_env_find_entry_state] lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := lk_env_find_entry_state)
    (by have h := pe_rtCoreEnv_sub6 hCore (List.nil_sublist _) (List.nil_sublist _) hSc
          (List.nil_sublist _) (List.nil_sublist _)
        simpa only [List.append_nil, List.nil_append] using h)
    (by t_kernel_rfl) lk_env_find_entry_state_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_find_entry_state_wp _
      (sfCanonΓL1_has_name_hash ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd) xs m Q _ hs)

/-- Lift `lk_env_is_entry_clean` into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks!). -/
theorem sfCanonΓL1_has_env_is_entry_clean (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec := by
  have hScF : List.Sublist [lk_env_clean_valid, lk_env_find_entry_state, lk_env_is_entry_clean]
      lkStd3CleanFlags_fns :=
    pe_sublist_filter (fun f => f.name == "lk_env_clean_valid" ||
      f.name == "lk_env_find_entry_state" || f.name == "lk_env_is_entry_clean") rfl
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_find_entry_state, lk_env_is_entry_clean]
      lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_clean_valid, lk_env_find_entry_state])
    (f := lk_env_is_entry_clean)
    (by have h := pe_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
          hSc (List.nil_sublist _) (List.nil_sublist _)
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_env_is_entry_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_is_entry_clean_wp _
      (sfCanonΓL1_has_env_clean_valid_full ro hnd)
      (sfCanonΓL1_has_env_find_entry_state ro hnd) xs m Q _ hs)

/-- Lift `lk_sf_seen_find` into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks!). -/
theorem sfCanonΓL1_has_seen_find (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_seen_find" (lkSfSeenFindSpec lkRoNameEqSpec) := by
  have hWp : List.Sublist [lk_ro_name_eq] lkWpHookMod.fns :=
    pe_sublist_filter (·.name == "lk_ro_name_eq") rfl
  have hG : List.Sublist [lk_sf_seen_find] lkSfGateSrc_fns :=
    pe_sublist_filter (·.name == "lk_sf_seen_find") rfl
  have hDec : List.Sublist [lk_sf_seen_find] lkSfDecodeLayer1_fns :=
    ((List.nil_sublist _).append hG).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hNeq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_eq" lkRoNameEqSpec :=
    pe_wpHook_has ro hnd lk_ro_name_eq (hWp.subset List.mem_cons_self) (by t_kernel_rfl)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_right _
          (by dsimp only [lk_ro_name_eq]; simp [lkHookEnvSpecs]))))))
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_name_eq]) (f := lk_sf_seen_find)
    (by have h := pe_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) hWp hDec
        simpa only [List.append_nil, List.nil_append] using h)
    (by t_kernel_rfl) lk_sf_seen_find_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_seen_find_wp _ pe_roNameEqSpec_mono hNeq xs m Q _ hs)

/-- Lift `lk_sf_dfs_push_deps` into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks!). -/
theorem sfCanonΓL1_has_dfs_push_deps (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dfs_push_deps"
      (lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSpec)) := by
  have hG : List.Sublist [lk_sf_seen_find, lk_sf_dfs_push_deps] lkSfGateSrc_fns :=
    pe_sublist_filter (fun f => f.name == "lk_sf_seen_find" || f.name == "lk_sf_dfs_push_deps") rfl
  have hDec : List.Sublist [lk_sf_seen_find, lk_sf_dfs_push_deps] lkSfDecodeLayer1_fns :=
    ((List.nil_sublist _).append hG).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_sf_seen_find]) (f := lk_sf_dfs_push_deps)
    (by have h := pe_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) hDec
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_sf_dfs_push_deps_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_dfs_push_deps_wp _ pe_seenFindSpec_mono
      (sfCanonΓL1_has_seen_find ro hnd) xs m Q _ hs)

/-- Lift `lk_sf_dfs_scan_cinfo` into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks!). -/
theorem sfCanonΓL1_has_dfs_scan_cinfo (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dfs_scan_cinfo" lkSfDfsScanCinfoRealSpec := by
  have hWp : List.Sublist [lk_ro_ctor_get, lk_ro_enqueue_cinfo_names, lk_ro_push_cinfo_exprs,
      lk_ro_scan_expr_stk] lkWpHookMod.fns :=
    pe_sublist_filter (fun f => f.name == "lk_ro_ctor_get" ||
      f.name == "lk_ro_enqueue_cinfo_names" || f.name == "lk_ro_push_cinfo_exprs" ||
      f.name == "lk_ro_scan_expr_stk") rfl
  have hG : List.Sublist [lk_sf_dfs_push_deps, lk_sf_dfs_scan_cinfo] lkSfGateSrc_fns :=
    pe_sublist_filter (fun f =>
      f.name == "lk_sf_dfs_push_deps" || f.name == "lk_sf_dfs_scan_cinfo") rfl
  have hDec : List.Sublist [lk_sf_dfs_push_deps, lk_sf_dfs_scan_cinfo] lkSfDecodeLayer1_fns :=
    ((List.nil_sublist _).append hG).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hCget := pe_wpHook_codec ro hnd lk_ro_ctor_get lkRoCtorGetSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (by dsimp only [lk_ro_ctor_get]; simp [lkHookCodecSpecs])
  have hEnq := pe_wpHook_pg ro hnd lk_ro_enqueue_cinfo_names lkRoEnqueueCinfoNamesSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_enqueue_cinfo_names]; simp [lkHookProofGateSpecs])
  have hPush := pe_wpHook_pg ro hnd lk_ro_push_cinfo_exprs lkRoPushCinfoExprsSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_push_cinfo_exprs]; simp [lkHookProofGateSpecs])
  have hScan := pe_wpHook_pg ro hnd lk_ro_scan_expr_stk lkRoScanExprStkSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_scan_expr_stk]; simp [lkHookProofGateSpecs])
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_ro_ctor_get, lk_ro_enqueue_cinfo_names, lk_ro_push_cinfo_exprs,
      lk_ro_scan_expr_stk, lk_sf_dfs_push_deps])
    (f := lk_sf_dfs_scan_cinfo)
    (by have h := pe_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) hWp hDec
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_sf_dfs_scan_cinfo_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_dfs_scan_cinfo_wp _ lkSfDfsScanRealSpecs
      ⟨pe_roEnqueueCinfoNamesSpec_mono, pe_roPushCinfoExprsSpec_mono, lkRoCtorGetSpec_mono,
       pe_roScanExprStkSpec_mono, pe_dfsPushDepsSpec_mono, hEnq, hPush, hCget, hScan,
       sfCanonΓL1_has_dfs_push_deps ro hnd⟩ xs m Q _ hs)

/-- **Master Zero-Mock Compiled-C0 `lk_sf_check_expr_std3` Lifter into `sfCanonΓL1`**:
wires REAL `SF-1a` `lkSfCheckCanonStd3AxiomRoSpec`, REAL `lkWpHookMod`, REAL `Std3CleanCacheWp`,
REAL `lk_sf_env_find_local`, REAL `lk_cinfo_name`, and REAL `c0_mheap_{malloc,free}`! -/
theorem sfCanonΓL1_has_check_expr_std3 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RealSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    pe_sublist_filter (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free] lkCoreFullMod.fns :=
    ((hM.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
      pe_lkNameMod_sub_core
  have hDl : List.Sublist [lk_cinfo_name] Env.Decl.lkDecl_fns :=
    pe_sublist_filter (·.name == "lk_cinfo_name") rfl
  have hEnv : List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
    pe_sublist_filter (·.name == "lk_sf_env_find_local") rfl
  have hScF : List.Sublist [lk_env_clean_valid, lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
    pe_sublist_filter (fun f =>
      f.name == "lk_env_clean_valid" || f.name == "lk_env_is_entry_clean") rfl
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_is_entry_clean] lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hWp : List.Sublist [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_name_eq,
      lk_ro_expr_is_ground, lk_ro_name_is_std_quot, lk_ro_cinfo_is_safe_decl, lk_ro_scan_expr_stk]
      lkWpHookMod.fns :=
    pe_sublist_filter (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
      f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_eq" || f.name == "lk_ro_expr_is_ground" ||
      f.name == "lk_ro_name_is_std_quot" || f.name == "lk_ro_cinfo_is_safe_decl" ||
      f.name == "lk_ro_scan_expr_stk") rfl
  have hAx : List.Sublist [lk_sf_check_canon_std3_axiom] lkSfCanonAxiomSrc_fns :=
    pe_sublist_filter (·.name == "lk_sf_check_canon_std3_axiom") rfl
  have hGt : List.Sublist [lk_sf_dfs_scan_cinfo, lk_sf_check_expr_std3] lkSfGateSrc_fns :=
    pe_sublist_filter (fun f =>
      f.name == "lk_sf_dfs_scan_cinfo" || f.name == "lk_sf_check_expr_std3") rfl
  have hDec : List.Sublist
      [lk_sf_check_canon_std3_axiom, lk_sf_dfs_scan_cinfo, lk_sf_check_expr_std3]
      lkSfDecodeLayer1_fns :=
    (hAx.append hGt).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hIsPtr := pe_wpHook_codec ro hnd lk_ro_is_ptr lkRoIsPtrSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (by dsimp only [lk_ro_is_ptr]; simp [lkHookCodecSpecs])
  have hTag := pe_wpHook_codec ro hnd lk_ro_obj_tag lkRoObjTagSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (by dsimp only [lk_ro_obj_tag]; simp [lkHookCodecSpecs])
  have hCget := pe_wpHook_codec ro hnd lk_ro_ctor_get lkRoCtorGetSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (by dsimp only [lk_ro_ctor_get]; simp [lkHookCodecSpecs])
  have hNeq := pe_wpHook_env ro hnd lk_ro_name_eq lkRoNameEqSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (by dsimp only [lk_ro_name_eq]; simp [lkHookEnvSpecs])
  have hGnd := pe_wpHook_env ro hnd lk_ro_expr_is_ground lkRoExprIsGroundSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_expr_is_ground]; simp [lkHookEnvSpecs])
  have hQuot := pe_wpHook_pg ro hnd lk_ro_name_is_std_quot lkRoNameIsStdQuotSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_name_is_std_quot]; simp [lkHookProofGateSpecs])
  have hSafe := pe_wpHook_pg ro hnd lk_ro_cinfo_is_safe_decl lkRoCinfoIsSafeDeclSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_cinfo_is_safe_decl]; simp [lkHookProofGateSpecs])
  have hScan := pe_wpHook_pg ro hnd lk_ro_scan_expr_stk lkRoScanExprStkSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_scan_expr_stk]; simp [lkHookProofGateSpecs])
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_cinfo_name, lk_sf_env_find_local,
      lk_env_clean_valid, lk_env_is_entry_clean, lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_name_eq, lk_ro_expr_is_ground, lk_ro_name_is_std_quot, lk_ro_cinfo_is_safe_decl,
      lk_ro_scan_expr_stk, lk_sf_check_canon_std3_axiom, lk_sf_dfs_scan_cinfo])
    (f := lk_sf_check_expr_std3)
    (by have h := pe_rtCoreEnv_sub6 hCore hDl hEnv hSc hWp hDec
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_sf_check_expr_std3_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_check_expr_std3_wp _ lkSfStd3RealSpecs
      ⟨lkRoIsPtrSpec_mono, pe_roExprIsGroundSpec_mono, lkEnvCleanValidSpec_mono,
       lkRoCtorGetSpec_mono, lkEnvIsEntryCleanSpec_mono, c0MheapMallocSpec_mono_d2,
       c0MheapFreeSpec_mono_d2, pe_roScanExprStkSpec_mono, lkSfEnvFindLocalSpec_mono,
       pe_roCinfoIsSafeDeclSpec_mono, pe_cinfoNameSpec_mono, pe_roNameEqSpec_mono,
       lkRoObjTagSpec_mono, pe_canonAxRoSpec_mono, pe_roNameIsStdQuotSpec_mono,
       pe_dfsScanCinfoRealSpec_mono,
       hIsPtr, hGnd, sfCanonΓL1_has_env_clean_valid_full ro hnd, hCget,
       sfCanonΓL1_has_env_is_entry_clean ro hnd, sfCanonΓL1_has_mheap_malloc ro hnd,
       sfCanonΓL1_has_mheap_free ro hnd, hScan, sfCanonΓL1_has_sf_env_find_local ro hnd,
       hSafe, FullWpL1Env.sfCanonΓL1_has_cinfo_name ro hnd, hNeq, hTag,
       sfCanonΓL1_has_check_canon_std3_axiom_ro ro hnd, hQuot,
       sfCanonΓL1_has_dfs_scan_cinfo ro hnd⟩ xs m Q _ hs)

/-- **Zero-Mock `lk_sf_native_bin_cb` Lifter Wired to REAL `lk_sf_check_expr_std3` + REAL
`lk_sf_verify_env_pinned`!** Eliminates the `hStd3` assumption from `SF-D2`'s
`sfNativeBinPlainΓ_has_native_bin_cb`! -/
theorem sfNativeBinPlainΓ_has_native_bin_cb_realStd3 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_chkPrf : Spec [i64, i64, i64] [i32]}
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_mkU64 : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hCpM : SpecMono S_chkPrf)
    (hAcM : SpecMono S_allocCp) (hU6M : SpecMono S_mkU64)
    (hRecog : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreNativeBinCb).Has
      "lk_sf_nb_recognize_trigger" S_recog)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    (hAllocCp : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreRunBin).Has
      "lk_sf_nb_alloc_copy_buf" S_allocCp)
    (hMkU64 : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreRunBin).Has
      "lk_sf_nb_mk_u64_expr" S_mkU64) :
    (sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins).Has
      "lk_sf_native_bin_cb"
      (lkSfNativeBinCbSpec S_recog
        (lkSfNbCbGatesSpec lkSfCheckExprStd3RealSpec lkSfVerifyEnvPinnedRealSpec S_chkPrf
          (lkSfNbRunBinSpec ro (lkSfNativeBinsCodeSpec ro bins)
            S_allocCp (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
            c0MheapFreeSpec S_mkU64))) :=
  sfNativeBinPlainΓ_has_native_bin_cb deps ro bins hL1Le hndRt hRcM lkSfCheckExprStd3RealSpec_mono
    hCpM hAcM hU6M hRecog
    (sfCanonΓplain_of_L1 deps ro hL1Le (sfCanonΓL1_has_check_expr_std3 ro hndRt))
    hChkPrf hAllocCp hMkU64

/-- **Dynamic Canonical-`std3` Axiom Enforcement via Clean-Cache Pruning (`Std3CleanInv`):**
whenever the clean-cache invariant `Std3CleanInv lkenv clean` holds (with strict canonical-axiom
marking on clean axioms, as maintained by `lk_sf_check_canon_std3_axiom`), EVERY axiom `av`
transitively reachable from any clean root `root` dynamically satisfies BOTH `LkAxiomIsCanonStd3 av`
AND `∀ env0 lkenv0, Std3DeclPolicy env0 lkenv0 (.axDecl av)`! -/
theorem std3CleanInv_enforces_canonStd3_axioms {lkenv : LkEnv} {clean : LkName → Bool}
    (hinv : Std3CleanInv lkenv clean)
    (hStrictAx : ∀ nm av, clean nm = true → lkenv.find? nm = some (.axInfo av) →
      LkAxiomIsCanonStd3 av)
    {root nm : LkName} {av : LkAxiomVal}
    (hclean : clean root = true) (hreach : LkConstReach lkenv root nm)
    (hfind : lkenv.find? nm = some (.axInfo av)) :
    LkAxiomIsCanonStd3 av ∧
    ∀ (env0 : Spec.VEnv) (lkenv0 : LkEnv), Std3DeclPolicy env0 lkenv0 (.axDecl av) := by
  have hclNm : clean nm = true := std3CleanInv_reaches_clean hinv hclean nm hreach
  have hav : LkAxiomIsCanonStd3 av := hStrictAx nm av hclNm hfind
  exact ⟨hav, lkAxiomIsCanonStd3_implies_std3DeclPolicy hav⟩

/-- **Dynamic Single-Axiom Gate Enforcement of Compiled `lk_sf_check_canon_std3_axiom`**:
in `sfCanonΓL1 lkSfRtLiveMod ro`, calling compiled `lk_sf_check_canon_std3_axiom` on any heap-live
`LkConstInfo` `ci` returns `1#32` ONLY IF `ci = .axInfo av` with **`LkAxiomIsCanonStd3 av`** AND
**`∀ env0 lkenv0, Std3DeclPolicy env0 lkenv0 (.axDecl av)`**! -/
theorem sfCanonΓL1_check_canon_std3_axiom_enforces_policy (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt ciO : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {F : Mem 64 → Prop}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkTwoZoneInv rt H P ⋆ F) m) (hfits : LkPersistFits P) (hmpz : LkMpzSignedOk H P)
    (hci : ci.Realizes H P ciO)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ av : LkAxiomVal, ci = .axInfo av ∧ LkAxiomIsCanonStd3 av ∧
        ∀ (env0 : Spec.VEnv) (lkenv0 : LkEnv), Std3DeclPolicy env0 lkenv0 (.axDecl av)) →
      Q (r, ()) m) :
    sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_check_canon_std3_axiom" [i64] [i32] (ciO, ()) m Q X := by
  apply sfCanonΓL1_has_check_canon_std3_axiom_ro ro hnd
  obtain ⟨m_ro, mF, hu, hd, hinv, hF⟩ := sep_iff.mp hm
  have hmRo : (Eq m_ro ⋆ F) m := sep_iff.mpr ⟨m_ro, mF, hu, hd, rfl, hF⟩
  cases ci with
  | axInfo av =>
    refine Or.inr (Or.inr ⟨m_ro, lkConstValToRo av.toConstantVal, if av.isUnsafe then 1#8 else 0#8,
      F, lkConstInfo_axInfo_realizes_to_roConstInfo hinv hfits hmpz hci, hmRo,
      fun r h01 hs _ => hQ r h01 fun hr =>
        let hav := (roConstInfoIsCanonStd3Axiom_lkAxiomVal_iff av).mp (hs hr)
        ⟨av, rfl, hav, lkAxiomIsCanonStd3_implies_std3DeclPolicy hav⟩⟩)
  | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    obtain ⟨hdr, hne, hev, htag, hcH⟩ := lkConstInfo_nonAx_roHdr hinv hfits
      (by intro _ h; cases h) hci
    exact Or.inr (Or.inl ⟨m_ro, hdr, F, hne, hev, htag, hcH, hmRo,
      hQ 0#32 (Or.inl rfl) (fun h => by cases h)⟩)

/-- **Dynamic Mode-V `lk_sf_native_bin_cb` Gate Enforcement Theorem**:
whenever compiled `lk_sf_native_bin_cb` (in `sfNativeBinPlainΓ`) takes the live gate path, it
MUST execute REAL `lk_sf_check_expr_std3` (`lkSfCheckExprStd3RealSpec`, calling REAL `SF-1a`
`lkSfCheckCanonStd3AxiomRoSpec` on every live DFS axiom node) AND REAL `lk_sf_verify_env_pinned`
(`lkSfVerifyEnvPinnedRealSpec`, checking every `LKMV` pin entry via `lk_ro_check_pin_entry`) BEFORE
invoking any verified native binary `bin`! -/
theorem lkSfNbCbGates_realStd3_enforces_std3_and_pins
    {S_chkPrf : Spec [i64, i64, i64] [i32]} {S_runBin : Spec [i64, i64, i64] [i64]}
    {rt wctx nctx : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (hGates : lkSfNbCbGatesSpec lkSfCheckExprStd3RealSpec lkSfVerifyEnvPinnedRealSpec
      S_chkPrf S_runBin (rt, wctx, nctx, ()) m Q (fun _ _ _ _ => False)) :
    ∃ (env trBuf proofE : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 (nctx + 40#64) trBuf ⋆ cell64 (trBuf + 48#64) proofE ⋆ R0) m ∧
      lkCps lkSfCheckExprStd3RealSpec (rt, env, proofE, ()) (fun (stdOk, ()) m1 =>
        (stdOk = 0#32 → Q (0#64, ()) m1) ∧
        (stdOk ≠ 0#32 →
          ∃ (pins numPins : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) numPins ⋆ R1) m1 ∧
            lkCps lkSfVerifyEnvPinnedRealSpec (rt, env, pins, numPins, ()) (fun (pinOk, ()) m2 =>
              (pinOk = 0#32 → Q (0#64, ()) m2) ∧
              (pinOk ≠ 0#32 →
                lkCps S_chkPrf (rt, wctx, nctx, ()) (fun (prfOk, ()) m3 =>
                  if prfOk = 0#32 then Q (0#64, ()) m3
                  else lkCps S_runBin (rt, wctx, nctx, ()) Q m3) m2)) m1)) m := by
  dsimp only [lkSfNbCbGatesSpec, lkCps] at hGates
  rcases hGates with ⟨env, trBuf, proofE, R0, hm0, hStd⟩
  refine ⟨env, trBuf, proofE, R0, hm0,
    lkSfCheckExprStd3RealSpec_mono _ _ _ _ _ _ hStd fun ⟨stdOk, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hso : stdOk = 0#32
  · rw [ite_eq_left hso] at h1; exact ⟨fun _ => h1, fun hne => absurd hso hne⟩
  rw [ite_eq_right hso] at h1; rcases h1 with ⟨pins, np, R1, hm1, hPin⟩
  dsimp only [lkCps] at hPin ⊢
  refine ⟨fun h0 => absurd h0 hso, fun _ => ⟨pins, np, R1, hm1,
    lkSfVerifyEnvPinnedRealSpec_mono _ _ _ _ _ _ hPin fun ⟨pinOk, ⟨⟩⟩ m2 h2 => ?_⟩⟩
  dsimp only at h2 ⊢
  by_cases hpo : pinOk = 0#32
  · rw [ite_eq_left hpo] at h2; exact ⟨fun _ => h2, fun hne => absurd hpo hne⟩
  rw [ite_eq_right hpo] at h2; exact ⟨fun h0 => absurd h0 hpo, fun _ => h2⟩

/-- **Machine-Checked C0 Dynamic-Enforcement Audit (`SfC0EnforcementAudit`)**:
summarizes the exact formal boundary between what compiled C0 (`SingleFile/Kernel.lean` +
`SingleFile/Decode.lean` + `Env/AddDecl.lean`) enforces dynamically at runtime vs what remains an
input-stream policy discharged upfront by `sfCheckStreamPolicyBool`:
1. **Mode-V C0 Dynamic Enforcement (`lk_sf_native_bin_cb`)**:
   - `lk_sf_check_expr_std3` + `SF-1a` `lk_sf_check_canon_std3_axiom` dynamically enforces
     `LkAxiomIsCanonStd3` (`Std3DeclPolicy`) on EVERY axiom transitively referenced by `hwp`.
   - `lk_sf_verify_env_pinned` dynamically enforces all `LKMV` pin entries via
     `lk_ro_check_pin_entry`.
2. **Plain/Mode-V C0 Decoder Enforcement (`lk_sf_decode_file`)**:
   - Dynamically enforces `SfSupportedDecl` (rejects `.opaqueDecl` and `.mutualDefnDecl`) and
     `ds.length ≤ sfMaxTableItems`.
3. **Input-Stream Policy Checked Upfront by `sfCheckStreamPolicyBool`** (NOT checked by Plain C0
   `lk_env_add_decl` for declarations unreferenced by Mode-V proofs):
   - Top-level `.axDecl` canonical `std3` policy (`LkAxiomIsCanonStd3`), `.defnDecl` `.safeDef`,
     unpinned hook non-shadowing (`RespectsStdHooks`/`LkInductHookSafe`), Phase-1 non-nestedness
     (`lkInductPhase1NonNested`), and universe ceiling `LkDeclLevelsBound (· ≤ 8)` (`Sort 0..6`).
   - Crucially, `sfCheckStreamPolicyBool` is unconditionally proved `= true` on ALL `7` concrete
     streams (`bs_kissat`, `bs_kissat_cic`, `sfStreamDefP0`, `bs_cec`, `bs_cec_cic`, `bs_arisca`,
     `bs_arisca_cic`) and `= false` on `bs_kissat_sorry` & `bs_kissat_bad_hdr`! -/
@[expose] def SfC0EnforcementAudit (ro : RoState) : Prop :=
  -- (A) Compiled C0 L1 has REAL zero-mock `lk_sf_check_expr_std3`, `lk_sf_check_canon_std3_axiom`,
  --     and `lk_sf_verify_env_pinned`:
  ((lkSfRtLiveMod.fns.map Fn.name).Nodup →
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RealSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_canon_std3_axiom"
      lkSfCheckCanonStd3AxiomRoSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec) ∧
  -- (B) `sfDecodeFilePure` dynamically enforces `SfSupportedDecl`:
  (∀ bs ds, sfDecodeFilePure bs = some ds → ds.length ≤ sfMaxTableItems ∧
    ∀ d ∈ ds, SfSupportedDecl d) ∧
  -- (C) `sfCheckStreamPolicyBool` soundly discharges BOTH 19-rule CastB `sfUnivStepStreamPolicyOk`
  --     and 13-rule `SfStreamPolicyOn`, plus `Sort 0..6` ceiling:
  (∀ bs, sfCheckStreamPolicyBool bs = true →
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs ∧
    ∃ ds, sfDecodeFilePure bs = some ds ∧
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds ∧
      ∀ d ∈ ds, sfCheckDeclLevelsLe6Bool 6 d = true) ∧
  -- (D) All 7 concrete streams pass unconditionally (`0` hyps!), `#[bs_kissat, mv_kissat]` passes
  --     safe Mode-V arena domain, and negative streams fail closed:
  (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
   sfCheckStreamPolicyBool sfStreamDefP0 = true ∧
   sfCheckStreamPolicyBool bs_kissat = true ∧
   sfCheckStreamPolicyBool bs_kissat_cic = true ∧
   sfCheckStreamPolicyBool bs_cec = true ∧
   sfCheckStreamPolicyBool bs_cec_cic = true ∧
   sfCheckStreamPolicyBool bs_arisca = true ∧
   sfCheckStreamPolicyBool bs_arisca_cic = true ∧
   sfCheckStreamPolicyBool bs_kissat_sorry = false ∧
   sfCheckStreamPolicyBool bs_kissat_bad_hdr = false) ∧
  -- (E) Formal P0 vacuity audit: stateless `sfUnivStreamPolicyOk` holds on `sfStreamDefP0` but is
  --     PROVABLY FALSE on every hook-declaring stream (`bs_kissat`..`bs_arisca_cic`):
  (sfUnivStreamPolicyOk LkAxiomIsCanonStd3 sfStreamDefP0 ∧
   ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
   ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_cec ∧
   ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_arisca)

theorem sfC0EnforcementAudit_proved (ro : RoState) : SfC0EnforcementAudit ro :=
  ⟨fun hnd => ⟨sfCanonΓL1_has_check_expr_std3 ro hnd,
     sfCanonΓL1_has_check_canon_std3_axiom_ro ro hnd,
     sfCanonΓL1_has_verify_env_pinned ro hnd⟩,
   fun _ _ hdec => sfDecodeFilePure_supported hdec,
   fun _ h => sfCheckStreamPolicyBool_sound_castB h,
   ⟨sfUnivModeVArenaDomChecked_bs_mv_kissat,
    sfCheckStreamPolicyBool_sfStreamDefP0,
    sfCheckStreamPolicyBool_bs_kissat,
    sfCheckStreamPolicyBool_bs_kissat_cic,
    sfCheckStreamPolicyBool_bs_cec,
    sfCheckStreamPolicyBool_bs_cec_cic,
    sfCheckStreamPolicyBool_bs_arisca,
    sfCheckStreamPolicyBool_bs_arisca_cic,
    sfCheckStreamPolicyBool_bs_kissat_sorry,
    sfCheckStreamPolicyBool_bs_kissat_bad_hdr⟩,
   ⟨sfUnivStreamPolicyOk_sfStreamDefP0,
    not_sfUnivStreamPolicyOk_bs_kissat,
    not_sfUnivStreamPolicyOk_bs_cec,
    not_sfUnivStreamPolicyOk_bs_arisca⟩⟩

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 bs_cec_cic_decls
#assert_std3 bs_arisca_cic_decls
#assert_std3 sfDecodeFilePure_mkNativeBinLksfStream
#assert_std3 sfDecodeFilePure_bs_cec
#assert_std3 sfDecodeFilePure_bs_cec_cic
#assert_std3 sfDecodeFilePure_bs_arisca
#assert_std3 sfDecodeFilePure_bs_arisca_cic
#assert_std3 sfCheckDeclsPolicyBool_mkNativeBinDecls
#assert_std3 sfCheckStreamPolicyBool_bs_kissat
#assert_std3 sfCheckStreamPolicyBool_bs_kissat_cic
#assert_std3 sfCheckStreamPolicyBool_bs_cec
#assert_std3 sfCheckStreamPolicyBool_bs_cec_cic
#assert_std3 sfCheckStreamPolicyBool_bs_arisca
#assert_std3 sfCheckStreamPolicyBool_bs_arisca_cic
#assert_std3 sfStreamPolicyOn_bs_kissat
#assert_std3 sfStreamPolicyOn_bs_kissat_cic
#assert_std3 sfStreamPolicyOn_bs_cec
#assert_std3 sfStreamPolicyOn_bs_cec_cic
#assert_std3 sfStreamPolicyOn_bs_arisca
#assert_std3 sfStreamPolicyOn_bs_arisca_cic
#assert_std3 sfCheckStreamPolicyBool_bs_kissat_sorry
#assert_std3 sfCheckStreamPolicyBool_bs_kissat_bad_hdr
#assert_std3 not_sfUnivStreamPolicyOk_bs_kissat
#assert_std3 not_sfUnivStreamPolicyOk_bs_kissat_cic
#assert_std3 not_sfUnivStreamPolicyOk_bs_cec
#assert_std3 not_sfUnivStreamPolicyOk_bs_cec_cic
#assert_std3 not_sfUnivStreamPolicyOk_bs_arisca
#assert_std3 not_sfUnivStreamPolicyOk_bs_arisca_cic
#assert_std3 sfUnivStepStreamPolicyOk_bs_kissat
#assert_std3 sfUnivStepStreamPolicyOk_bs_kissat_cic
#assert_std3 sfUnivStepStreamPolicyOk_bs_cec
#assert_std3 sfUnivStepStreamPolicyOk_bs_cec_cic
#assert_std3 sfUnivStepStreamPolicyOk_bs_arisca
#assert_std3 sfUnivStepStreamPolicyOk_bs_arisca_cic
#assert_std3 SfLoopStepSoundCastBStep
#assert_std3 sfLoopStepSoundCastBStep_of_checkDeclHooks
#assert_std3 lkSfCheckDeclsHooksSpec_castB_stepPolicy_sound_bounded
#assert_std3 lk_sf_check_arena_native_modeV_hbody_checked_bridge
#assert_std3 lk_sf_check_arena_native_modeV_hbody_kissat_zeroPolicyHyp
#assert_std3 lkSfDfsScanRealSpecs
#assert_std3 lkSfDfsScanCinfoRealSpec
#assert_std3 lkSfStd3RealSpecs
#assert_std3 lkSfCheckExprStd3RealSpec
#assert_std3 lkSfCheckExprStd3RealSpec_mono
#assert_std3 sfCanonΓL1_has_env_find_entry_state
#assert_std3 sfCanonΓL1_has_env_is_entry_clean
#assert_std3 sfCanonΓL1_has_seen_find
#assert_std3 sfCanonΓL1_has_dfs_push_deps
#assert_std3 sfCanonΓL1_has_dfs_scan_cinfo
#assert_std3 sfCanonΓL1_has_check_expr_std3
#assert_std3 sfNativeBinPlainΓ_has_native_bin_cb_realStd3
#assert_std3 std3CleanInv_enforces_canonStd3_axioms
#assert_std3 sfCanonΓL1_check_canon_std3_axiom_enforces_policy
#assert_std3 lkSfNbCbGates_realStd3_enforces_std3_and_pins
#assert_std3 SfC0EnforcementAudit
#assert_std3 sfC0EnforcementAudit_proved

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
