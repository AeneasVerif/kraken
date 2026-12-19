/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
public import LeanQbe.T.Det.InlineDet
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Entry-Wrapper & Boundary-Chaining Relocation (`UnivNativeBinSlabIndepBoundary`)

Proves placement-invariance for `.hdr`-only entry/wrapper functions (`zsFnRelocCheckEntry`)
across ANY two zero-slack valid placements (`ZSValidPair` — ZERO `ZSGoodPair` required!):
- **`ZSCalleeBoundaryReloc`:** Multi-signature per-callee boundary summary threaded with
  `Env.ofModule M Γ` so every callee receives its unary precondition on run 1.
- **`zsCalleeBoundary_of_fn` / `zsCalleeBoundary_of_phase`:** Lifts any checked phase function
  (`ZSFnLockstepGood` + unary precondition relocation `hmove`) into `ZSCalleeBoundaryReloc` via
  `ZSFnLockstepGood.to_validPair_mid`.
- **`zsFnRelocCheckEntry_exec` / `zsFnRelocCheckEntry_cal`:** Structural induction over `TFlat` +
  `Closed` continuations advancing `wp` on run 1 and `interpFlat` on both runs with NO `ZSGoodPair`.
- **`zs_contiguous_in_top_region_fwd` / `zs_contiguous_in_top_region_bwd`:** 10-line topological
  barrier lemmas showing any contiguous mapped array starting/ending in the top data region `R_data`
  (disjoint from the adjacent header barrier `R_hdr`) lies 100% inside `R_data`.
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepBoundary leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep

public section

/-! ## 1. `ZSCalleeBoundaryReloc` & Combinators -/

/-- Callee relocation summary for boundary calls inside a `hdrOnly = true` entry wrapper, threaded
with `Env.ofModule M Γ` so every callee's unary precondition on run 1 is available. -/
@[expose] def ZSCalleeBoundaryReloc (cfg : ZSCfg) (ρ₁ ρ₂ : Placement)
    (Γ : Env) (M : Module) (sigs : ZSSigLookup) : Prop :=
  ∀ (g : Sym) (as bs : List Ty) (sig : ZSSig),
    sig ∈ sigs g →
    ∀ (xs₁ xs₂ : Tup Val as) (m₁ m₂ : Mem 64) (Q₁ : Post bs),
      Env.ofModule M Γ g as bs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds as xs₁ xs₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      ∃ body : Func as bs, lookupFn M g as bs = some body ∧
        ∀ fuel₁ r₁ m₁',
          interpFunc M fuel₁ body xs₁ m₁ = .ok r₁ m₁' →
          ∃ fuel₂ r₂ m₂',
            interpFunc M fuel₂ body xs₂ m₂ = .ok r₂ m₂' ∧
            ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds bs r₁ r₂ ∧
            ZSMemRel cfg ρ₁ ρ₂ m₁' m₂'

theorem ZSCalleeBoundaryReloc.empty {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module} :
    ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun _ => []) :=
  fun _ _ _ _ h => by cases h

theorem ZSCalleeBoundaryReloc.append {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module}
    {sigs₁ sigs₂ : ZSSigLookup}
    (h1 : ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs₁)
    (h2 : ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs₂) :
    ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => sigs₁ g ++ sigs₂ g) := by
  intro g as bs sig hsig
  rcases List.mem_append.mp hsig with h | h
  · exact h1 g as bs sig h
  · exact h2 g as bs sig h

theorem ZSCalleeBoundaryReloc.consTbl {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module}
    {nm : Sym} {sig : ZSSig} {tbl : ZSSigTable}
    (hhead : ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => if g == nm then [sig] else []))
    (htail : ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (zsSigTableLookup tbl)) :
    ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (zsSigTableLookup ((nm, sig) :: tbl)) := by
  intro g as bs s hs
  dsimp only [zsSigTableLookup, List.filterMap_cons] at hs
  cases heq : (nm == g) with
  | true =>
    rw [heq] at hs; simp only [↓reduceIte, List.mem_cons] at hs
    rcases hs with rfl | htl
    · exact hhead g as bs s (by dsimp only; simp [beq_iff_eq.mp heq])
    · exact htail g as bs s htl
  | false =>
    rw [heq] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
    exact htail g as bs s hs

theorem zsCalleeBoundary_of_fn {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module}
    (hnd : M.namesNodup) {fn : Fn} (hfn : fn ∈ M.fns) {sig : ZSSig}
    (hrel : ∀ (xs₁ xs₂ : Tup Val fn.as) (m₁ m₂ : Mem 64) (Q₁ : Post fn.rs),
      Γ fn.name fn.as fn.rs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as xs₁ xs₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      ∀ fuel₁ r₁ m₁',
        interpFn M fuel₁ fn xs₁ m₁ = .ok r₁ m₁' →
        ∃ fuel₂ r₂ m₂',
          interpFn M fuel₂ fn xs₂ m₂ = .ok r₂ m₂' ∧
          ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
          ZSMemRel cfg ρ₁ ρ₂ m₁' m₂') :
    ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => if g == fn.name then [sig] else []) := by
  intro g as bs sig' hsig xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm
  dsimp only at hsig
  by_cases hgn : g = fn.name
  · simp only [hgn, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hsig
    subst hgn; subst hsig
    by_cases hty : (as, bs) = (fn.as, fn.rs)
    · rcases Prod.mk.inj hty with ⟨rfl, rfl⟩
      exact ⟨fn.body, lookupFn_of_mem hnd hfn, hrel xs₁ xs₂ m₁ m₂ Q₁ hΓ.2 hargs hm⟩
    · exact False.elim (Env.ofModule_empty_off_sig hnd Γ hfn hty xs₁ m₁ Q₁ _ hΓ)
  · simp only [beq_false_of_ne hgn, Bool.false_eq_true, ↓reduceIte] at hsig; cases hsig

/-- One-line constructor lifting any `ZSFnLockstepGood` phase function + unary precondition
relocation `hmove` into `ZSCalleeBoundaryReloc` via `ZSFnLockstepGood.to_validPair_mid`. -/
theorem zsCalleeBoundary_of_phase {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hN : cfg.numRegions ≤ 16) (hfrs : cfg.fieldRangesScalar = true)
    (hNoOpt : cfg.noOptPtrOff = true)
    (hShMem : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40)
    (hvp : ZSValidPair cfg ρ₁ ρ₂)
    {fn : Fn} (hfn : fn ∈ M.fns) {sig : ZSSig}
    (hlock : ZSFnLockstepGood cfg M fn sig)
    (hShArg : ∀ k ∈ sig.argKinds, zsShOk k)
    (hCapArg : ∀ k ∈ sig.argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True)
    (hTrArg : ∀ k ∈ sig.argKinds, ZSRKind.isTransitive k = true)
    (hTrRet : ∀ k ∈ sig.retKinds, ZSRKind.isTransitive k = true)
    (hmove : ∀ xs₁ m₁ Q₁,
      Γ fn.name fn.as fn.rs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      ∀ ρ xs m, ZSValidPlacement cfg ρ → (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
        ZSTupValRel cfg ρ₁ ρ sig.argKinds fn.as xs₁ xs → ZSMemRel cfg ρ₁ ρ m₁ m →
        ∃ Q, Γ fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => if g == fn.name then [sig] else []) := by
  refine zsCalleeBoundary_of_fn hM.nodup hfn fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm fuel₁ r₁ m₁' h1 => ?_
  obtain ⟨r₂, m₂', h2, hret, hm'⟩ :=
    hlock.to_validPair_mid hN hfrs hNoOpt hShMem hShArg hCapArg hTrArg hTrRet hvp hargs hm h1
      (fun ρ xs m hV hsz' ha' hm' => by
        obtain ⟨Q, hQ⟩ := hmove xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' ha' hm'
        exact zs_moduleOk_interpFn_not_ub hM hext hfn hQ fuel₁)
  exact ⟨fuel₁, r₂, m₂', h2, hret, hm'⟩

/-! ## 2. Run-2 Argument & Operation Progress -/

private theorem zs_castTy_refl : ∀ (t : Ty) (x : Val t), castTy t t x = some x
  | .bool, _ => rfl
  | .bits _, _ => by simp [castTy]
  | .float _, _ => by simp [castTy]
  | .pair a b, x => by
    dsimp only [castTy]
    cases h1 : tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      cases h2 : tyDecEq b b with
      | isFalse h => exact absurd rfl h
      | isTrue _ => rfl

private theorem zs_castTy_eq_some_ty : ∀ {t₁ t₂ : Ty} {x : Val t₁} {y : Val t₂},
    castTy t₁ t₂ x = some y → t₁ = t₂
  | .bool, .bool, _, _, _ => rfl
  | .bits n₁, .bits n₂, _, _, h => by
    simp only [castTy] at h
    split at h
    · next hn => exact congrArg Ty.bits hn
    · cases h
  | .float f₁, .float f₂, _, _, h => by
    simp only [castTy] at h
    split at h
    · next hf => exact congrArg Ty.float hf
    · cases h
  | .pair a₁ b₁, .pair a₂ b₂, _, _, h => by
    dsimp only [castTy] at h
    cases h1 : tyDecEq a₁ a₂ with
    | isFalse _ => rw [h1] at h; cases h
    | isTrue ha =>
      cases h2 : tyDecEq b₁ b₂ with
      | isFalse _ => rw [h1, h2] at h; cases h
      | isTrue hb => rw [ha, hb]
  | .bool, .bits _, _, _, h | .bool, .float _, _, _, h | .bool, .pair _ _, _, _, h
  | .bits _, .bool, _, _, h | .bits _, .float _, _, _, h | .bits _, .pair _ _, _, _, h
  | .float _, .bool, _, _, h | .float _, .bits _, _, _, h | .float _, .pair _ _, _, _, h
  | .pair _ _, .bool, _, _, h | .pair _ _, .bits _, _, _, h | .pair _ _, .float _, _, _, h => by
    cases h

private theorem zs_evalArg_some_of_argInfo {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {t : Ty} {a : Arg K t} {vi : ZSVarInfo}
    (hai : zsArgInfo nv env t a = some vi) {v₁ : Val t} (he₁ : evalArg vs₁ a = some v₁) :
    ∃ v₂, evalArg vs₂ a = some v₂ := by
  cases a with
  | imm c => exact ⟨c, rfl⟩
  | var idx =>
    dsimp only [zsArgInfo] at hai
    split at hai
    · next hlt =>
      have hj : ∀ a b : Nat, a < b → b - 1 - a < b ∧ b - 1 - (b - 1 - a) = a :=
        fun _ _ _ => by omega
      obtain ⟨hlv, hsub⟩ := hj idx nv hlt
      obtain ⟨t', x₁, x₂, hg1, hg2, _⟩ := henv.entries (nv - 1 - idx) vi hlv hai
      rw [hsub] at hg1 hg2
      dsimp only [evalArg, lookupV] at he₁ ⊢
      rw [hg1] at he₁; rw [hg2]
      obtain rfl := zs_castTy_eq_some_ty he₁
      exact ⟨x₂, zs_castTy_refl t' x₂⟩
    · cases hai

private theorem zs_evalArgs_some_of_allScal {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {xs₁ : Tup Val ts},
      zsCheckAllScalArgs nv env args = true → evalArgs vs₁ args = some xs₁ →
      ∃ xs₂, evalArgs vs₂ args = some xs₂
  | [], (), (), _, _ => ⟨(), rfl⟩
  | t :: ts, (a, rest), (x₁, r₁), hsc, he₁ => by
      dsimp only [zsCheckAllScalArgs] at hsc
      cases hai : zsArgInfo nv env t a with
      | none => rw [hai] at hsc; cases hsc
      | some vi =>
        rw [hai] at hsc; simp only [Bool.and_eq_true] at hsc
        dsimp only [evalArgs] at he₁ ⊢
        peel1 he₁ => a₁ ha1; peel1 he₁ => rest₁ hr1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
        obtain ⟨rest₂, hr2⟩ := zs_evalArgs_some_of_allScal henv hsc.2 hr1
        exact ⟨(a₂, rest₂), by rw [ha2, hr2]⟩

private theorem zs_evalArgs_some_of_subtypes {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {ks : List ZSRKind} {xs₁ : Tup Val ts},
      zsCheckArgSubtypes cfg nv env args ks = true → evalArgs vs₁ args = some xs₁ →
      ∃ xs₂, evalArgs vs₂ args = some xs₂
  | [], (), [], (), _, _ => ⟨(), rfl⟩
  | [], (), _ :: _, (), h, _ | _ :: _, _, [], _, h, _ => by cases h
  | t :: ts, (a, rest), k :: ks, (x₁, r₁), hsub, he₁ => by
      dsimp only [zsCheckArgSubtypes] at hsub
      cases hai : zsArgInfo nv env t a with
      | none => rw [hai] at hsub; cases hsub
      | some vi =>
        rw [hai] at hsub; simp only [Bool.and_eq_true] at hsub
        dsimp only [evalArgs] at he₁ ⊢
        peel1 he₁ => a₁ ha1; peel1 he₁ => rest₁ hr1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
        obtain ⟨rest₂, hr2⟩ := zs_evalArgs_some_of_subtypes henv hsub.2 hr1
        exact ⟨(a₂, rest₂), by rw [ha2, hr2]⟩

private theorem zs_evalOp_some_of_checkOp {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {rs : List Ty} (op : Op K rs)
    {vis : List ZSVarInfo} (hchk : zsCheckOp cfg nv env op = some vis)
    {r₁ : Tup Val rs} (he₁ : evalOp vs₁ op = some r₁) :
    ∃ r₂, evalOp vs₂ op = some r₂ := by
  unfold zsCheckOp at hchk
  split at hchk
  · cases hchk
  · rcases op with ⟨code, args⟩
    dsimp only at hchk he₁ ⊢
    have hfallChk : (if zsCheckAllScalArgs nv env args then
        some (rs.map fun _ => .ofKind (.scal .any)) else none) = some vis →
        ∃ r₂, evalOp vs₂ ⟨code, args⟩ = some r₂ := by
      intro hc
      cases hsc : zsCheckAllScalArgs nv env args <;> rw [hsc] at hc
      · cases hc
      · dsimp only [evalOp] at he₁ ⊢
        cases ha1 : evalArgs vs₁ args with
        | none => rw [ha1] at he₁; cases he₁
        | some va1 =>
          rw [ha1] at he₁; simp only [Option.bind_eq_bind, Option.bind_some] at he₁
          obtain ⟨va2, ha2⟩ := zs_evalArgs_some_of_allScal henv hsc ha1
          have heq := zsCheckAllScalArgs_sound henv hsc ha1 ha2; subst heq
          exact ⟨r₁, by rw [ha2]; exact he₁⟩
    cases code with
    | copy t | declassify t =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
      dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
      exact ⟨(a₂, ()), by rw [ha2]; rfl⟩
    | prefetch _ =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
      dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
      exact ⟨(), by rw [ha2]; rfl⟩
    | not t =>
      cases t with
      | bool =>
        rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
        exact ⟨(!a₂, ()), by rw [ha2]; rfl⟩
      | bits n =>
        rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
        exact ⟨(~~~a₂, ()), by rw [ha2]; dsimp only [OpCode.eval?, lift1]⟩
      | float _ | pair _ _ => dsimp only [zsCheckOpCode] at hchk; exact hfallChk hchk
    | select t =>
      rcases args with ⟨c, a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
      peel1 hchk => _ hci; peel1 hchk => _ hai; peel1 hchk => _ hbi
      dsimp only [evalOp, evalArgs] at he₁ ⊢
      peel1 he₁ => _ hc1; peel1 he₁ => _ ha1; peel1 he₁ => _ hb1
      obtain ⟨c₂, hc2⟩ := zs_evalArg_some_of_argInfo henv hci hc1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
      obtain ⟨b₂, hb2⟩ := zs_evalArg_some_of_argInfo henv hbi hb1
      exact ⟨(if c₂ then a₂ else b₂, ()), by rw [hc2, ha2, hb2]; rfl⟩
    | zext m n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
      split at hchk <;> try cases hchk
      peel1 hchk => _ hai; dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
      exact ⟨(a₂.setWidth n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
    | sext m n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
      split at hchk <;> try cases hchk
      peel1 hchk => _ hai; dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
      exact ⟨(a₂.signExtend n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
    | trunc m n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
      split at hchk <;> try cases hchk
      peel1 hchk => _ hai; dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
      exact ⟨(a₂.setWidth n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
    | ofBool n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
      dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
      exact ⟨(BitVec.ofNat n a₂.toNat, ()), by rw [ha2]; rfl⟩
    | shl t | lshr t | mul t | and t | xor t | add t | sub t =>
      cases t with
      | bits n =>
        rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
        peel1 hchk => _ hai; peel1 hchk => _ hbi
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1; peel1 he₁ => _ hb1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
        obtain ⟨b₂, hb2⟩ := zs_evalArg_some_of_argInfo henv hbi hb1
        exact ⟨_, by rw [ha2, hb2]; dsimp only [OpCode.eval?, Ty.hasFloat, lift2]⟩
      | bool | float _ | pair _ _ => dsimp only [zsCheckOpCode] at hchk; exact hfallChk hchk
    | cmp o t _ hm =>
      subst hm
      cases t with
      | bits n =>
        rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
        peel1 hchk => _ hai; peel1 hchk => _ hbi
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1; peel1 he₁ => _ hb1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
        obtain ⟨b₂, hb2⟩ := zs_evalArg_some_of_argInfo henv hbi hb1
        exact ⟨(o.evalBits a₂ b₂, ()), by rw [ha2, hb2]; dsimp only [OpCode.eval?, liftCmp]; rfl⟩
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
        peel1 hchk => _ hai; peel1 hchk => _ hbi
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1; peel1 he₁ => _ hb1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
        obtain ⟨b₂, hb2⟩ := zs_evalArg_some_of_argInfo henv hbi hb1
        exact ⟨(o.evalBool a₂ b₂, ()), by rw [ha2, hb2]; dsimp only [OpCode.eval?, liftCmp]; rfl⟩
      | float _ | pair _ _ => dsimp only [zsCheckOpCode] at hchk; exact hfallChk hchk
    | neg _ | or _ | ternlog _ _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
    | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | blend _ _ _
    | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _
    | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _ | unpair _ _ | bitcast _ _ _
    | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
    | pcmpMask _ _ | vmovemask _ | splat _ _ | insertLane _ _ _
    | extractLane _ _ _ | perm128 _ _ | permd _ _
    | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
    | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
      dsimp only [zsCheckOpCode] at hchk; exact hfallChk hchk

/-! ## 3. Structural `TFlat` Entry-Wrapper Soundness (ZERO `ZSGoodPair`) -/

private def ZSEntryRelocOk (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (M : Module) {rs : List Ty}
    (retKinds : List ZSRKind) (Q₁ : Post rs)
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m₁ m₂ : Mem 64) : Prop :=
  ∃ fuel₁ fuel₂ r₁ m₁' r₂ m₂',
    interpFlat M fuel₁ ls₁ vs₁ tf m₁ = .ok r₁ m₁' ∧
    interpFlat M fuel₂ ls₂ vs₂ tf m₂ = .ok r₂ m₂' ∧
    Q₁ r₁ m₁' ∧
    ZSTupValRel cfg ρ₁ ρ₂ retKinds rs r₁ r₂ ∧
    ZSMemRel cfg ρ₁ ρ₂ m₁' m₂'

private def zsEntryCont (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (M : Module) {rs : List Ty}
    (retKinds : List ZSRKind) (Q₁ : Post rs)
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t))
    {ts : List Ty} (ks : List ZSRKind) (b : TFlat rs) : Cont ts :=
  fun xs₁ m₁ =>
    ∀ (xs₂ : Tup Val ts) (m₂ : Mem 64),
      ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      ZSEntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂

private def zsEntryJs (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (M : Module) {rs : List Ty}
    (retKinds : List ZSRKind) (Q₁ : Post rs)
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t))
    (hints : ZSBlockHints) (hid : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Tup Cont sig
  | [], .nil => ()
  | ts :: _, .cons b bs =>
      let ks := match hints.find? hid with
        | some ks => ks
        | none => ts.map fun _ => .scal .any
      (zsEntryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b,
       zsEntryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hid + 1) bs)

private inductive ZSEntryEntriesRel (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (M : Module)
    {rs : List Ty} (retKinds : List ZSRKind) (Q₁ : Post rs)
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) →
      List ZSLabelSpec → Prop
  | nil : ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ [] [] []
  | cons {ts : List Ty} (b : TFlat rs) (j : Cont ts) (ks : List ZSRKind)
      {es : List ((_ts : List Ty) × TFlat rs)}
      {ds : List ((ts : List Ty) × Cont ts)} {ss : List ZSLabelSpec} :
      (∀ xs₁ xs₂ m₁ m₂, j xs₁ m₁ →
        ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
        ZSEntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂)
          →
      ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ es ds ss →
      ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂
        (⟨ts, b⟩ :: es) (⟨ts, j⟩ :: ds) ((ts, ks) :: ss)

private inductive ZSEntryFramesRel (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (M : Module)
    {rs : List Ty} (retKinds : List ZSRKind) (Q₁ : Post rs) :
    List (GroupFrame rs) → List (GroupFrame rs) →
      List ((ts : List Ty) × Cont ts) → List (List ZSLabelSpec) → Prop
  | nil : ZSEntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ [] [] [] []
  | cons (entries : List ((_ts : List Ty) × TFlat rs))
      (vs₁ vs₂ : List ((t : Ty) × Val t))
      (rest₁ rest₂ : List (GroupFrame rs))
      (ds_head ds_tail : List ((ts : List Ty) × Cont ts))
      (specs : List ZSLabelSpec) (rest_chk : List (List ZSLabelSpec)) :
      ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂) vs₁ vs₂ entries ds_head specs →
      ZSEntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ rest₁ rest₂ ds_tail rest_chk →
      ZSEntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂)
        (ds_head ++ ds_tail) (specs :: rest_chk)

private theorem ZSEntryEntriesRel.lengths {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List ZSRKind} {Q₁ : Post rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {es : List ((_ts : List Ty) × TFlat rs)} {ds : List ((ts : List Ty) × Cont ts)}
    {ss : List ZSLabelSpec}
    (h : ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ es ds ss) :
    es.length = ss.length ∧ ds.length = ss.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ ih => exact ⟨Nat.succ_inj.mpr ih.1, Nat.succ_inj.mpr ih.2⟩

private theorem ZSEntryEntriesRel.append {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List ZSRKind} {Q₁ : Post rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {d1 d2 : List ((ts : List Ty) × Cont ts)}
    {s1 s2 : List ZSLabelSpec}
    (h1 : ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ e1 d1 s1)
    (h2 : ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ e2 d2 s2) :
    ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ (e1 ++ e2) (d1 ++ d2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b j ks hstep _ ih => exact .cons b j ks hstep ih

private theorem ZSEntryEntriesRel.listGet? {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List ZSRKind} {Q₁ : Post rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {es : List ((_ts : List Ty) × TFlat rs)} {ds : List ((ts : List Ty) × Cont ts)}
    {ss : List ZSLabelSpec}
    (h : ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ es ds ss) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List ZSRKind} {j' : Cont ts},
      listGet? ss idx = some (ts, ks) → lookupL ds ts idx = some j' →
      ∃ b : TFlat rs, listGet? es idx = some ⟨ts, b⟩ ∧
        ∀ xs₁ xs₂ m₁ m₂, j' xs₁ m₁ →
          ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
          ZSEntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂
            (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂ := by
  induction h with
  | nil => intro idx _ _ _ hg _; cases idx <;> cases hg
  | cons b j ks hstep _ ih =>
    intro idx ts' ks' j' hg hlk
    cases idx with
    | zero =>
      dsimp only [LeanQbe.T.listGet?, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      dsimp only [lookupL, LeanQbe.T.listGet?, castListTy] at hlk
      cases hdec : listTyDecEq _ _ with
      | isFalse hne => exact absurd rfl hne
      | isTrue heq => rw [hdec] at hlk; cases heq; cases hlk; exact ⟨b, rfl, hstep⟩
    | succ k => exact ih hg hlk

private theorem zs_lookupL_append_left :
    ∀ (ds₁ ds₂ : List ((ts : List Ty) × Cont ts)) (ts : List Ty) (idx : Nat),
      idx < ds₁.length → lookupL (ds₁ ++ ds₂) ts idx = lookupL ds₁ ts idx
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: ds₁, ds₂, ts, idx + 1, h =>
    zs_lookupL_append_left ds₁ ds₂ ts idx (Nat.lt_of_succ_lt_succ h)

private theorem zs_lookupL_append_right :
    ∀ (ds₁ ds₂ : List ((ts : List Ty) × Cont ts)) (ts : List Ty) (idx : Nat),
      ds₁.length ≤ idx → lookupL (ds₁ ++ ds₂) ts idx = lookupL ds₂ ts (idx - ds₁.length)
  | [], _, _, _, _ => rfl
  | _ :: ds₁, ds₂, ts, idx + 1, h => by
      dsimp only [List.cons_append, lookupL, List.length_cons]
      rw [show idx + 1 - (ds₁.length + 1) = idx - ds₁.length by omega]
      exact zs_lookupL_append_right ds₁ ds₂ ts idx (Nat.le_of_succ_le_succ h)

private theorem ZSEntryFramesRel.lookup {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List ZSRKind} {Q₁ : Post rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    {ls_chk : List (List ZSLabelSpec)}
    (hfr : ZSEntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ ls_d ls_chk) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List ZSRKind} {j' : Cont ts},
      zsLookupLabelSpec ls_chk idx = some (ts, ks) → lookupL ls_d ts idx = some j' →
      ∃ (b : TFlat rs) (vs_t₁ vs_t₂ : List ((t : Ty) × Val t))
        (ls_t₁ ls_t₂ : List (GroupFrame rs)),
        lookupLabel ls₁ idx = some ⟨ts, b, vs_t₁, ls_t₁⟩ ∧
        lookupLabel ls₂ idx = some ⟨ts, b, vs_t₂, ls_t₂⟩ ∧
        ∀ xs₁ xs₂ m₁ m₂, j' xs₁ m₁ →
          ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
          ZSEntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls_t₁ ls_t₂
            (pushTup xs₁ vs_t₁) (pushTup xs₂ vs_t₂) b m₁ m₂ := by
  induction hfr with
  | nil => intro _ _ _ _ hlk _; cases hlk
  | cons entries vs₁ vs₂ rest₁ rest₂ ds_head ds_tail specs rest_chk hent _ ih =>
    intro idx ts ks j' hlk hld
    obtain ⟨helen, hdlen⟩ := hent.lengths
    dsimp only [zsLookupLabelSpec] at hlk; dsimp only [lookupLabel]; rw [helen]
    by_cases hlt : idx < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      rw [zs_lookupL_append_left ds_head ds_tail ts idx (by omega)] at hld
      obtain ⟨b, hget, hstep⟩ := hent.listGet? hlk hld
      rw [hget]
      exact ⟨b, vs₁, vs₂, ⟨entries, vs₁⟩ :: rest₁, ⟨entries, vs₂⟩ :: rest₂, rfl, rfl, hstep⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      rw [zs_lookupL_append_right ds_head ds_tail ts idx (by omega), hdlen] at hld
      exact ih hlk hld

private theorem zsPushLabelSpecs_acc_b (hints : ZSBlockHints) :
    ∀ (sig : List (List Ty)) (hid : Nat) (acc : List ZSLabelSpec),
      zsPushLabelSpecs hints sig hid acc = (zsPushLabelSpecs hints sig hid []).map (· ++ acc)
  | [], _, _ => rfl
  | ts :: rest, hid, acc => by
      dsimp only [zsPushLabelSpecs]
      cases hints.find? hid <;> (dsimp only; split <;> try rfl) <;> (
        rw [zsPushLabelSpecs_acc_b hints rest (hid + 1) (_ :: acc),
          zsPushLabelSpecs_acc_b hints rest (hid + 1) [_]]
        cases zsPushLabelSpecs hints rest (hid + 1) [] <;> simp [List.append_assoc])

private theorem zsEntryEntriesRel_ofTBlocks {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List ZSRKind} {Q₁ : Post rs}
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t)) (hints : ZSBlockHints) :
    ∀ {sig : List (List Ty)} (bodies : TBlocks rs sig) {hid : Nat} {frame : List ZSLabelSpec},
      zsPushLabelSpecs hints sig hid [] = some frame →
      ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂
        (pushTBlocks bodies [])
        (pushTup (zsEntryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints hid bodies) [])
        frame
  | [], .nil, _, _, hps => by dsimp only [zsPushLabelSpecs] at hps; cases hps; exact .nil
  | ts :: rest, .cons b bs, hid, frame, hps => by
      dsimp only [zsPushLabelSpecs] at hps
      have hstep : ∀ (ks : List ZSRKind),
          (if (ks.length == ts.length) = true then
            zsPushLabelSpecs hints rest (hid + 1) [(ts, ks)] else none) = some frame →
          ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂
            (pushTBlocks (TBlocks.cons (ts := ts) b bs) [])
            (pushTup (as := ts :: rest) (zsEntryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b,
              zsEntryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hid + 1) bs) [])
            frame := by
        intro ks hps'
        peel1 hps'
        rw [zsPushLabelSpecs_acc_b hints rest (hid + 1) [(ts, ks)]] at hps'
        peel1 hps' => frame0 hps0; rcases hps' with ⟨rfl⟩
        have hih := zsEntryEntriesRel_ofTBlocks (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M)
          (retKinds := retKinds) (Q₁ := Q₁) ls₁ ls₂ vs₁ vs₂ hints bs hps0
        change ZSEntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂
          (pushTBlocks bs [⟨ts, b⟩])
          (pushTup (zsEntryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hid + 1) bs)
            [⟨ts, zsEntryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b⟩])
          (frame0 ++ [(ts, ks)])
        rw [pushTBlocks_append bs [⟨ts, b⟩],
          pushTup_append (zsEntryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hid + 1) bs)
            [⟨ts, zsEntryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b⟩]]
        exact hih.append (.cons b _ ks (fun xs₁ xs₂ m₁ m₂ hj ha hm => hj xs₂ m₂ ha hm) .nil)
      rw [zsEntryJs]
      cases hfd : hints.find? hid <;> rw [hfd] at hps <;> exact hstep _ hps

private theorem zs_env_ofModule_zero_exit {M : Module} {Γ : Env} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {P : Post bs} {E : XPost}
    (hG : Env.ofModule M Γ f as bs xs m P E) (hE : ∀ s ts xs' m', E s ts xs' m' → False) :
    Env.ofModule M Γ f as bs xs m P (fun _ _ _ _ => False) := by
  have heq : E = fun _ _ _ _ => False := by
    funext s ts xs' m'; exact propext ⟨hE s ts xs' m', False.elim⟩
  exact heq ▸ hG

mutual
private theorem zsEntryReloc_flat {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
    {Γ : Env} {M : Module} (hEnv : EnvTerminates M (Env.ofModule M Γ))
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair cfg ρ₁ ρ₂)
    (hcal : ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {rs : List Ty} (retKinds : List ZSRKind) (Q₁ : Post rs) :
    (tf : TFlat rs) →
    ∀ {ls_chk : List (List ZSLabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
      {ls_d : List ((ts : List Ty) × Cont ts)}
      {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
      {hid hid' : Nat} {m₁ m₂ : Mem 64},
      ZSEntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ ls_d ls_chk →
      ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk nv env hid tf true = some hid' →
      wp (Env.ofModule M Γ) Q₁ (fun _ _ _ _ => False) (denote Val Cont tf vs₁ ls_d) m₁ →
      ZSEntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ tf m₁ m₂
  | .let_ op k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dargs hargs
      rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r₁, hev1, hwp_k⟩
      have hop1 : evalOp vs₁ op = some r₁ := by
        dsimp only [evalOp]; rw [evalArgs_of_denoteArgs hargs]; exact hev1
      dsimp only [zsRelocCheckFlatAux] at hchk; peel1 hchk => vis hcop
      split at hchk
      · obtain ⟨r₂, hop2⟩ := zs_evalOp_some_of_checkOp henv op hcop hop1
        obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hcop hop1 hop2
        obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
          zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr henv' hm hchk hwp_k
        refine ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
        · dsimp only [interpFlat]; rw [hop1]; exact hr1
        · dsimp only [interpFlat]; rw [hop2]; exact hr2
      · cases hchk
  | .load t a k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => da ha; rcases hwp with ⟨v₁, hl1, hwp_k⟩
      have ha1 : evalArg vs₁ a = some da.val := evalArg_of_denoteArg ha
      dsimp only [zsRelocCheckFlatAux] at hchk; peel1 hchk => ai hai
      simp only [↓reduceIte] at hchk; peel1 hchk => resK hld
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
      have ha_rel := (zsArgInfo_sound henv hai ha1 ha2).1
      obtain ⟨v₂, hl2⟩ := zs_loadVal_hdr_isSome hvp hm hld ha_rel hl1
      have hv_rel := zs_load_reloc_hdr_sound hvp hm hld ha_rel hl1 hl2
      obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
        zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr (henv.push_ofKind hv_rel) hm hchk hwp_k
      refine ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
      · dsimp only [interpFlat]; rw [ha1]; dsimp only; rw [hl1]; exact hr1
      · dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hl2]; exact hr2
  | .store (t := t) v a k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dv hv; peel1 hwp => da ha
      rcases hwp with ⟨⟨i₁, hs1⟩, hwp_k⟩
      have hv1 := evalArg_of_denoteArg hv; have ha1 := evalArg_of_denoteArg ha
      dsimp only [zsRelocCheckFlatAux] at hchk; peel1 hchk => vi hvi; peel1 hchk => ai hai
      simp only [↓reduceIte] at hchk; split at hchk <;> try cases hchk
      next hst =>
        obtain ⟨v₂, hv2⟩ := zs_evalArg_some_of_argInfo henv hvi hv1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_of_argInfo henv hai ha1
        have hv_rel := (zsArgInfo_sound henv hvi hv1 hv2).1
        have ha_rel := (zsArgInfo_sound henv hai ha1 ha2).1
        obtain ⟨i₂, hs2⟩ := zs_loadInt_hdr_isSome hvp hm hst ha_rel hs1
        have hm_st := zs_store_reloc_hdr_sound hvp hm hst hv_rel ha_rel hs1 hs2
        obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
          zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr henv hm_st hchk hwp_k
        refine ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
        · dsimp only [interpFlat]; rw [hv1, ha1]; dsimp only; rw [hs1]; exact hr1
        · dsimp only [interpFlat]; rw [hv2, ha2]; dsimp only; rw [hs2]; exact hr2
  | .call f bs args k _, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dargs hargs
      rcases hwp with ⟨P, E, hΓ, hP, hE⟩
      have ha1 := evalArgs_of_denoteArgs hargs
      have hΓ0 := zs_env_ofModule_zero_exit hΓ (fun s ts xs' m' h => hE s ts xs' m' h)
      dsimp only [zsRelocCheckFlatAux] at hchk
      cases hfd : (sigs f).find? fun sig =>
          sig.retKinds.length == bs.length && zsCheckArgSubtypes cfg nv env args sig.argKinds with
      | none => rw [hfd] at hchk; cases hchk
      | some sig =>
        rw [hfd] at hchk
        have hsig_mem : sig ∈ sigs f := List.mem_of_find?_eq_some hfd
        have hpred := List.find?_some hfd
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨vargs₂, ha2⟩ := zs_evalArgs_some_of_subtypes henv hpred.2 ha1
        have hargs_rel := zsCheckArgSubtypes_sound hvp henv hpred.2 ha1 ha2
        obtain ⟨calleeBody, hlook_e, fc1, res_c1, hrun_c1, hne_c1, hok_c1⟩ :=
          hEnv f _ bs (vals dargs) m₁ P (fun _ _ _ _ => False) hΓ0
        cases res_c1 with
        | outOfFuel => exact False.elim (hne_c1 rfl)
        | ub => exact False.elim hok_c1
        | exit _ _ _ => exact False.elim hok_c1
        | ok rets₁ m_mid₁ =>
          obtain ⟨body2, hlook2, hstep2⟩ :=
            hcal f _ bs sig hsig_mem (vals dargs) vargs₂ m₁ m₂ P hΓ0 hargs_rel hm
          rw [hlook_e, Option.some.injEq] at hlook2; subst hlook2
          obtain ⟨fc2, rets₂, m_mid₂, hrun_c2, hrets_rel, hm_mid⟩ :=
            hstep2 fc1 rets₁ m_mid₁ hrun_c1
          have henv' := ZSEnvRel.pushRKinds henv hrets_rel
          obtain ⟨fk1, fk2, rv1, m1', rv2, m2', hrk1, hrk2, hq1, hrv, hm'⟩ :=
            zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr henv' hm_mid hchk
              (hP rets₁ m_mid₁ hok_c1)
          let F1 := Nat.max fc1 fk1
          let F2 := Nat.max fc2 fk2
          have hc1' : interpFlat M F1 [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m₁ =
              .ok rets₁ m_mid₁ := by
            rw [← hrun_c1]
            exact interpFlat_mono (Nat.le_max_left fc1 fk1) (by rw [hrun_c1]; intro h; cases h)
          have hk1' : interpFlat M F1 ls₁ (pushTup rets₁ vs₁) k m_mid₁ = .ok rv1 m1' := by
            rw [← hrk1]
            exact interpFlat_mono (Nat.le_max_right fc1 fk1) (by rw [hrk1]; intro h; cases h)
          have hc2' : interpFlat M F2 [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ =
              .ok rets₂ m_mid₂ := by
            dsimp only [interpFunc] at hrun_c2; rw [← hrun_c2]
            exact interpFlat_mono (Nat.le_max_left fc2 fk2) (by rw [hrun_c2]; intro h; cases h)
          have hk2' : interpFlat M F2 ls₂ (pushTup rets₂ vs₂) k m_mid₂ = .ok rv2 m2' := by
            rw [← hrk2]
            exact interpFlat_mono (Nat.le_max_right fc2 fk2) (by rw [hrk2]; intro h; cases h)
          refine ⟨F1 + 1, F2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
          · dsimp only [interpFlat]; rw [ha1, hlook_e]; dsimp only; rw [hc1']; exact hk1'
          · dsimp only [interpFlat]; rw [ha2, hlook_e]; dsimp only; rw [hc2']; exact hk2'
  | .jnz c t e, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dc hc; dsimp only [wp] at hwp
      have hc1 := evalArg_of_denoteArg hc
      dsimp only [zsRelocCheckFlatAux] at hchk; peel1 hchk => ci hci; peel1 hchk => _ hsc
      obtain ⟨b₂, hc2⟩ := zs_evalArg_some_of_argInfo henv hci hc1
      obtain ⟨hcv, hcb, _⟩ := zsArgInfo_sound henv hci hc1 hc2
      have hb_eq : dc.val = b₂ := by
        cases hk : ci.kind <;> rw [hk] at hsc hcv
        · exact hcv.1
        all_goals cases hsc
      subst hb_eq
      obtain ⟨ht_refs, hf_refs, hkb⟩ := hcb rfl
      simp only [cast_eq] at ht_refs hf_refs hkb
      cases hkn : ci.knownBool with
      | some b =>
        rw [hkn] at hchk
        have hb_val : dc.val = b := hkb b hkn
        cases hb_b : dc.val <;> (
          rw [hb_b] at hb_val; subst hb_val; dsimp only at hchk; peel1 hchk
          first
          | (obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
               zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ t hfr
                 (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs hb_b))
                 hm hchk (hwp.1 hb_b)
             exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2',
               by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
               by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hrv, hm'⟩)
          | (obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
               zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ e hfr
                 (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs hb_b))
                 hm hchk (hwp.2 hb_b)
             exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2',
               by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
               by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hrv, hm'⟩))
      | none =>
        rw [hkn] at hchk; dsimp only at hchk; peel1 hchk => hid1 ht
        cases hb_b : dc.val
        · obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
            zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ e hfr
              (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs hb_b))
              hm hchk (hwp.2 hb_b)
          exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2',
            by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
            by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hrv, hm'⟩
        · obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
            zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ t hfr
              (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs hb_b))
              hm ht (hwp.1 hb_b)
          exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2',
            by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
            by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hrv, hm'⟩
  | .jump j args, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => j' hj; peel1 hwp => dargs hargs
      dsimp only [wp] at hwp; have ha1 := evalArgs_of_denoteArgs hargs
      dsimp only [zsRelocCheckFlatAux] at hchk; peel1 hchk => spec hlk; rcases spec with ⟨ts', ks⟩
      peel1 hchk => _ hcond; simp only [Bool.and_eq_true, Ty.listBeq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hsub⟩
      obtain ⟨vargs₂, ha2⟩ := zs_evalArgs_some_of_subtypes henv hsub ha1
      have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
      obtain ⟨b, vs_t₁, vs_t₂, ls_t₁, ls_t₂, hll1, hll2, hstep⟩ := hfr.lookup hlk hj
      obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
        hstep (vals dargs) vargs₂ m₁ m₂ hwp hargs_rel hm
      refine ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
      · dsimp only [interpFlat]; rw [ha1, hll1]; dsimp only
        cases listTyDecEq _ _ with
        | isFalse hne => exact absurd rfl hne
        | isTrue heq => cases heq; exact hr1
      · dsimp only [interpFlat]; rw [ha2, hll2]; dsimp only
        cases listTyDecEq _ _ with
        | isFalse hne => exact absurd rfl hne
        | isTrue heq => cases heq; exact hr2
  | .ret vs', ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      _, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dargs hvs'; dsimp only [wp] at hwp
      have ha1 := evalArgs_of_denoteArgs hvs'
      dsimp only [zsRelocCheckFlatAux] at hchk; peel1 hchk => _ hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨rets₂, ha2⟩ := zs_evalArgs_some_of_subtypes henv hcond.2 ha1
      exact ⟨1, 1, vals dargs, m₁, rets₂, m₂, by dsimp only [interpFlat]; rw [ha1],
        by dsimp only [interpFlat]; rw [ha2], hwp,
        zsCheckArgSubtypes_sound hvp henv hcond.2 ha1 ha2, hm⟩
  | .group bodies k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote, wp] at hwp
      dsimp only [zsRelocCheckFlatAux] at hchk; peel1 hchk => frame hps; peel1 hchk => hid2 hb
      let f₁ := GroupFrame.ofTBlocks bodies vs₁
      let f₂ := GroupFrame.ofTBlocks bodies vs₂
      let Js := zsEntryJs cfg ρ₁ ρ₂ M retKinds Q₁ (f₁ :: ls₁) (f₂ :: ls₂) vs₁ vs₂ hints hid bodies
      have hent := zsEntryEntriesRel_ofTBlocks (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M)
        (retKinds := retKinds) (Q₁ := Q₁) (f₁ :: ls₁) (f₂ :: ls₂) vs₁ vs₂ hints bodies hps
      have hfr' : ZSEntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ (f₁ :: ls₁) (f₂ :: ls₂)
          (pushTup Js ls_d) (frame :: ls_chk) := by
        rw [pushTup_append Js ls_d]
        exact .cons (pushTBlocks bodies []) vs₁ vs₂ ls₁ ls₂ (pushTup Js []) ls_d frame ls_chk
          hent hfr
      have hclosed := zsEntryReloc_closed hEnv hvp hcal retKinds Q₁ (frame :: ls_chk)
        (f₁ :: ls₁) (f₂ :: ls₂) (pushTup Js ls_d) nv env vs₁ vs₂ hfr' henv bodies hb
      obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
        zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr' henv hm hchk (hwp Js hclosed)
      exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .callTable _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _ => by cases hchk
  | .exit _ args, _, _, _, _, _, _, vs₁, _, _, _, _, _, _, _, _, _, hwp => by
      dsimp only [denote] at hwp; cases hargs : denoteArgs vs₁ args <;> rw [hargs] at hwp <;>
        exact hwp.elim
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => False.elim hwp

private theorem zsEntryReloc_closed {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
    {Γ : Env} {M : Module} (hEnv : EnvTerminates M (Env.ofModule M Γ))
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair cfg ρ₁ ρ₂)
    (hcal : ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {rs : List Ty} (retKinds : List ZSRKind) (Q₁ : Post rs)
    (ls_chk : List (List ZSLabelSpec)) (ls₁ ls₂ : List (GroupFrame rs))
    (ls_d_new : List ((ts : List Ty) × Cont ts))
    (nv : Nat) (env : Trie ZSVarInfo) (vs₁ vs₂ : List ((t : Ty) × Val t))
    (hfr : ZSEntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ ls_d_new ls_chk)
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    {hintId curHid hid' : Nat} →
    zsRelocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env
      hintId curHid bodies true = some hid' →
    Closed (Env.ofModule M Γ) Q₁ (fun _ _ _ _ => False)
      (denoteB Val Cont bodies vs₁ ls_d_new)
      (zsEntryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints hintId bodies)
  | [], .nil, _, _, _, _ => trivial
  | ts :: _, .cons b bs, hintId, curHid, hid', hb => by
      rw [zsRelocCheckBlocksAux] at hb; rw [zsEntryJs]; dsimp only [Closed, denoteB]
      have hbody : ∀ (ks : List ZSRKind),
          (if (ks.length == ts.length) = true then
            match zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
                (zsInsertRKinds env nv ks) curHid b true with
            | some nextHid =>
              zsRelocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env
                (hintId + 1) nextHid bs true
            | none => none
          else none) = some hid' →
          (∀ (xs₁ : Tup Val ts) m₁, wp (Env.ofModule M Γ) Q₁ (fun _ _ _ _ => False)
              (denote Val Cont b (pushTup xs₁ vs₁) ls_d_new) m₁ →
              zsEntryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b xs₁ m₁) ∧
          Closed (Env.ofModule M Γ) Q₁ (fun _ _ _ _ => False)
            (denoteB Val Cont bs vs₁ ls_d_new)
            (zsEntryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hintId + 1) bs) := by
        intro ks hbk
        split at hbk
        · cases hb1 : zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
              (zsInsertRKinds env nv ks) curHid b true with
          | none => rw [hb1] at hbk; cases hbk
          | some nextHid =>
            rw [hb1] at hbk; dsimp only at hbk
            refine ⟨fun xs₁ m₁ hwp_b xs₂ m₂ hargs hm => ?_,
              zsEntryReloc_closed hEnv hvp hcal retKinds Q₁ ls_chk ls₁ ls₂ ls_d_new nv env vs₁ vs₂
                hfr henv bs hbk⟩
            exact zsEntryReloc_flat hEnv hvp hcal retKinds Q₁ b hfr
              (ZSEnvRel.pushRKinds henv hargs) hm hb1 hwp_b
        · cases hbk
      exact hbody (match hints.find? hintId with
        | some ks => ks | none => ts.map fun _ => .scal .any) hb
end

/-- Core entry-wrapper relocation soundness (ZERO `ZSGoodPair`, arbitrary `ZSValidPair`). -/
theorem zsFnRelocCheckEntry_exec {cfg : ZSCfg} {sigs : ZSSigLookup} {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair cfg ρ₁ ρ₂)
    (hcal : ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {fn : Fn} (hfn : fn ∈ M.fns) {hints : ZSBlockHints} {sig : ZSSig}
    (hchk : zsFnRelocCheckEntry cfg sigs hints sig fn = true)
    {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64} {Q₁ : Post fn.rs}
    (hwp₁ : Γ fn.name fn.as fn.rs args₁ m₁ Q₁ (fun _ _ _ _ => False))
    (hargs : ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂) :
    ∃ fuel₁ fuel₂ r₁ m₁' r₂ m₂',
      interpFn M fuel₁ fn args₁ m₁ = .ok r₁ m₁' ∧
      interpFn M fuel₂ fn args₂ m₂ = .ok r₂ m₂' ∧
      Q₁ r₁ m₁' ∧
      ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
      ZSMemRel cfg ρ₁ ρ₂ m₁' m₂' := by
  dsimp only [zsFnRelocCheckEntry, zsFuncRelocCheckEntry, zsRelocCheckFlat] at hchk
  split at hchk
  · obtain ⟨hid', haux⟩ := Option.isSome_iff_exists.mp hchk
    have hwp_mod : Func.wp (Env.ofModule M Γ) fn.body args₁ m₁ Q₁ (fun _ _ _ _ => False) :=
      hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp₁⟩
    have hrenorm := Func.renorm_spec (hM.wf_mem hfn) hwp_mod
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
    exact zsEntryReloc_flat (envTerminates_of_moduleOk hM hext) hvp hcal sig.retKinds Q₁
      (reifyFunc fn.body) .nil (ZSEnvRel.init hargs) hm haux hrenorm
  · cases hchk

/-- Lift a checked entry wrapper itself into `ZSCalleeBoundaryReloc` for multi-layer entry chaining.
-/
theorem zsFnRelocCheckEntry_cal {cfg : ZSCfg} {sigs : ZSSigLookup} {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair cfg ρ₁ ρ₂)
    (hcal : ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {fn : Fn} (hfn : fn ∈ M.fns) {hints : ZSBlockHints} {sig : ZSSig}
    (hchk : zsFnRelocCheckEntry cfg sigs hints sig fn = true) :
    ZSCalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => if g == fn.name then [sig] else []) := by
  refine zsCalleeBoundary_of_fn hM.nodup hfn fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm fuel₁ r₁ m₁' h1 => ?_
  obtain ⟨f1', f2', r1', m1'', r2', m2'', hrun1', hrun2', _, hret, hm'⟩ :=
    zsFnRelocCheckEntry_exec hM hext hvp hcal hfn hchk hΓ hargs hm
  have heq1 : (r₁, m₁') = (r1', m1'') := by
    rw [← detOutcome_eq_of_interpFn h1, detOutcome_eq_of_interpFn hrun1']
  rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
  exact ⟨f2', r2', m2'', hrun2', hret, hm'⟩

/-! ## 4. Topological Barrier Lemmas (`zs_contiguous_in_top_region_{fwd,bwd}`) -/

/-- Forward topological barrier: if `rTop` is the highest-address region in `ρ₁` (every region
`r < N` satisfies `(ρ₁.base r).toNat + ρ₁.size r ≤ (ρ₁.base rTop).toNat + ρ₁.size rTop`) and a
contiguous mapped slice `[ρ₁.base rTop + off, ρ₁.base rTop + off + len)` (`off ≤ ρ₁.size rTop`)
lies in `dom(m₁) ⊆ zsInDom cfg ρ₁`, then `off + len ≤ ρ₁.size rTop`! -/
theorem zs_contiguous_in_top_region_fwd {cfg : ZSCfg} {ρ₁ : Placement} {m₁ : Mem 64}
    (hV₁ : ZSValidPlacement cfg ρ₁) {rTop : RegionId} (hrTop : rTop < cfg.numRegions)
    (htop : ∀ r < cfg.numRegions, (ρ₁.base r).toNat + ρ₁.size r ≤
      (ρ₁.base rTop).toNat + ρ₁.size rTop)
    (hdom : ∀ p, (m₁.get? p).isSome = true → zsInDom cfg ρ₁ p)
    {off len : Nat} (hoff : off ≤ ρ₁.size rTop)
    (hmapped : ∀ i < len, (m₁.get? (ρ₁.base rTop + BitVec.ofNat 64 off +
      BitVec.ofNat 64 i)).isSome = true) :
    off + len ≤ ρ₁.size rTop := by
  by_cases hle : off + len ≤ ρ₁.size rTop
  · exact hle
  · exfalso
    have hi : ρ₁.size rTop - off < len := by omega
    have hmap := hmapped (ρ₁.size rTop - off) hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hoff] at hmap
    obtain ⟨r, hr, o, ho, heq⟩ := hdom _ hmap
    have htop_r := htop r hr
    have hfTop := hV₁.fits rTop hrTop
    have hfR := hV₁.fits r hr
    have hnat := congrArg BitVec.toNat heq
    rw [hV₁.add_ofNat_toNat hrTop (Nat.le_refl _), hV₁.add_ofNat_toNat hr (Nat.le_of_lt ho)] at hnat
    omega

/-- Backward topological barrier: if region `rHdr` sits immediately below `rTop`
(`ρ₁.base rTop = ρ₁.base rHdr + BitVec.ofNat 64 (ρ₁.size rHdr)` with `0 < ρ₁.size rHdr`), and a
contiguous mapped slice `[pEnd - len, pEnd)` ending at `pEnd = ρ₁.base rTop + off`
(`off ≤ ρ₁.size rTop`) is completely disjoint from `rHdr`, then `len ≤ off`! -/
theorem zs_contiguous_in_top_region_bwd {cfg : ZSCfg} {ρ₁ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {rHdr rTop : RegionId}
    (hrHdr : rHdr < cfg.numRegions) (hrTop : rTop < cfg.numRegions)
    (hpos : 0 < ρ₁.size rHdr)
    (hadj : (ρ₁.base rHdr).toNat + ρ₁.size rHdr = (ρ₁.base rTop).toNat)
    {off len : Nat} (hoff : off ≤ ρ₁.size rTop) (hlen : len ≤ (ρ₁.base rTop).toNat + off)
    (hdisj_hdr : ∀ i < len,
      let a := (ρ₁.base rTop + BitVec.ofNat 64 off) - BitVec.ofNat 64 len + BitVec.ofNat 64 i
      ¬ inRegion ρ₁ rHdr a) :
    len ≤ off := by
  by_cases hle' : len ≤ off
  · exact hle'
  · exfalso
    have hj : len - 1 - off < len := by omega
    apply hdisj_hdr (len - 1 - off) hj
    refine ⟨ρ₁.size rHdr - 1, by omega, ?_⟩
    have hfTop := hV₁.fits rTop hrTop
    have hfHdr := hV₁.fits rHdr hrHdr
    apply BitVec.eq_of_toNat_eq
    have hpEnd : (ρ₁.base rTop + BitVec.ofNat 64 off).toNat = (ρ₁.base rTop).toNat + off :=
      hV₁.add_ofNat_toNat hrTop hoff
    have hle : BitVec.ofNat 64 len ≤ ρ₁.base rTop + BitVec.ofNat 64 off :=
      BitVec.le_def.mpr (by rw [hpEnd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen)
    have hsub : ((ρ₁.base rTop + BitVec.ofNat 64 off) - BitVec.ofNat 64 len).toNat =
        (ρ₁.base rTop).toNat + off - len := by
      rw [BitVec.toNat_sub_of_le hle, hpEnd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), hV₁.add_ofNat_toNat hrHdr (by omega)]
    omega

end

#assert_std3 ZSCalleeBoundaryReloc
#assert_std3 ZSCalleeBoundaryReloc.empty
#assert_std3 ZSCalleeBoundaryReloc.append
#assert_std3 ZSCalleeBoundaryReloc.consTbl
#assert_std3 zsCalleeBoundary_of_fn
#assert_std3 zsCalleeBoundary_of_phase
#assert_std3 zsFnRelocCheckEntry_exec
#assert_std3 zsFnRelocCheckEntry_cal
#assert_std3 zs_contiguous_in_top_region_fwd
#assert_std3 zs_contiguous_in_top_region_bwd

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
