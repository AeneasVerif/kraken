/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
public import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Lock-Step Simulation & `V_mid` Chaining (`UnivNativeBinSlabIndepLockstep`)

Proves the unified lock-step soundness metatheorem for `zsRelocCheckFlatAux` in both modes:
- **`hdrOnly = false`:** Full zero-slack 8B-aligned lock-step simulation across any `ZSGoodPair`,
  supporting multi-signature `ZSSigLookup` and mixed checked + boundary-proved callees.
- **`hdrOnly = true`:** Header-only lock-step simulation directly across any `ZSValidPair` (zero
  `ZSGoodPair`, zero `V_mid` needed — used for contiguous multi-region driver/entry wrappers).
- **`ZSFnLockstepGood.to_validPair_mid`:** Constructive `V_mid` chaining via `ZSGoodPair.exists_mid`
  lifting any `ZSFnLockstepGood` function to arbitrary zero-slack `ZSValidPair` placements.
-/

-- Compile-time guard: strictly arch-free (0 ISA imports).
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepLockstep leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp

public section

/-! ## 1. Label-Frame Stack Invariant (`ZSEntriesRel`, `ZSFramesRel`) -/

inductive ZSEntriesRel (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    (retKinds : List ZSRKind) (hdrOnly : Bool) {rs : List Ty}
    (ls_chk : List (List ZSLabelSpec)) (nv_f : Nat) (env_f : Trie ZSVarInfo) :
    List ((_ts : List Ty) × TFlat rs) → List ZSLabelSpec → Prop
  | nil : ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f [] []
  | cons {ts : List Ty} (b : TFlat rs) (ks : List ZSRKind)
      {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List ZSLabelSpec} :
      ks.length = ts.length →
      (∃ hid_b hid_b',
        zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk (nv_f + ts.length)
          (zsInsertRKinds env_f nv_f ks) hid_b b hdrOnly = some hid_b') →
      ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f entries specs →
      ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f
        (⟨ts, b⟩ :: entries) ((ts, ks) :: specs)

inductive ZSFramesRel (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    (retKinds : List ZSRKind) (hdrOnly : Bool) (ρ₁ ρ₂ : Placement) {rs : List Ty} :
    List (GroupFrame rs) → List (GroupFrame rs) → List (List ZSLabelSpec) → Prop
  | nil : ZSFramesRel cfg sigs hints retKinds hdrOnly ρ₁ ρ₂ [] [] []
  | cons (entries : List ((_ts : List Ty) × TFlat rs))
      (vs₁ vs₂ : List ((t : Ty) × Val t))
      (specs : List ZSLabelSpec)
      (rest₁ rest₂ : List (GroupFrame rs)) (rest_chk : List (List ZSLabelSpec))
      (nv_f : Nat) (env_f : Trie ZSVarInfo) :
      ZSEnvRel cfg ρ₁ ρ₂ nv_f env_f vs₁ vs₂ →
      ZSEntriesRel cfg sigs hints retKinds hdrOnly (specs :: rest_chk) nv_f env_f entries specs →
      ZSFramesRel cfg sigs hints retKinds hdrOnly ρ₁ ρ₂ rest₁ rest₂ rest_chk →
      ZSFramesRel cfg sigs hints retKinds hdrOnly ρ₁ ρ₂
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂) (specs :: rest_chk)

private theorem ZSEntriesRel.length {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
    {retKinds : List ZSRKind} {hdrOnly : Bool} {rs : List Ty}
    {ls_chk : List (List ZSLabelSpec)} {nv_f : Nat} {env_f : Trie ZSVarInfo}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List ZSLabelSpec}
    (h : ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f entries specs) :
    entries.length = specs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

private theorem ZSEntriesRel.append {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
    {retKinds : List ZSRKind} {hdrOnly : Bool} {rs : List Ty}
    {ls_chk : List (List ZSLabelSpec)} {nv_f : Nat} {env_f : Trie ZSVarInfo}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List ZSLabelSpec}
    (h1 : ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f e1 s1)
    (h2 : ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f e2 s2) :
    ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f (e1 ++ e2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b ks hlen hchk _ ih =>
    simp only [List.cons_append]; exact .cons b ks hlen hchk ih

private theorem ZSEntriesRel.listGet? {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
    {retKinds : List ZSRKind} {hdrOnly : Bool} {rs : List Ty}
    {ls_chk : List (List ZSLabelSpec)} {nv_f : Nat} {env_f : Trie ZSVarInfo}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List ZSLabelSpec}
    (h : ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f entries specs) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List ZSRKind},
      listGet? specs idx = some (ts, ks) →
      ∃ b : TFlat rs, listGet? entries idx = some ⟨ts, b⟩ ∧
        ks.length = ts.length ∧
        ∃ hid_b hid_b',
          zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk (nv_f + ts.length)
            (zsInsertRKinds env_f nv_f ks) hid_b b hdrOnly = some hid_b' := by
  induction h with
  | nil => intro idx _ _ hg; cases idx <;> cases hg
  | cons b ks hlen hchk _ ih =>
    intro idx ts' ks' hg
    cases idx with
    | zero =>
      dsimp only [LeanQbe.T.listGet?, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩; exact ⟨b, rfl, hlen, hchk⟩
    | succ j => exact ih hg

private theorem zsPushLabelSpecs_acc (hints : ZSBlockHints) :
    ∀ (sig : List (List Ty)) (hid : Nat) (acc : List ZSLabelSpec),
      zsPushLabelSpecs hints sig hid acc = (zsPushLabelSpecs hints sig hid []).map (· ++ acc)
  | [], _, _ => rfl
  | ts :: rest, hid, acc => by
      dsimp only [zsPushLabelSpecs]
      cases hints.find? hid <;> (dsimp only; split <;> try rfl) <;> (
        rw [zsPushLabelSpecs_acc hints rest (hid + 1) (_ :: acc),
          zsPushLabelSpecs_acc hints rest (hid + 1) [_]]
        cases zsPushLabelSpecs hints rest (hid + 1) [] <;> simp [List.append_assoc])

private theorem zsRelocCheckBlocksAux_entriesRel {cfg : ZSCfg} {sigs : ZSSigLookup}
    {hints : ZSBlockHints} {retKinds : List ZSRKind} {hdrOnly : Bool} {rs : List Ty}
    {ls_chk : List (List ZSLabelSpec)} {nv : Nat} {env : Trie ZSVarInfo} :
    ∀ {sig : List (List Ty)} {bodies : TBlocks rs sig}
      {frame : List ZSLabelSpec} {hid curHid hid' : Nat},
      zsPushLabelSpecs hints sig hid [] = some frame →
      zsRelocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env hid curHid bodies hdrOnly =
        some hid' →
      ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv env (pushTBlocks bodies []) frame
  | [], .nil, _, _, _, _, hps, _ => by
      dsimp only [zsPushLabelSpecs] at hps; cases hps; exact .nil
  | ts :: rest, .cons b bs, frame, hid, curHid, hid', hps, hb => by
      dsimp only [zsPushLabelSpecs] at hps
      simp only [zsRelocCheckBlocksAux] at hb
      have hstep : ∀ (ks : List ZSRKind),
          (if (ks.length == ts.length) = true then
            zsPushLabelSpecs hints rest (hid + 1) [(ts, ks)] else none) = some frame →
          (if (ks.length == ts.length) = true then
            match zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
                (zsInsertRKinds env nv ks) curHid b hdrOnly with
            | some nextHid =>
                zsRelocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env
                  (hid + 1) nextHid bs hdrOnly
            | none => none
          else none) = some hid' →
          ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv env
            (pushTBlocks (TBlocks.cons (ts := ts) b bs) []) frame := by
        intro ks hps' hb'
        split at hps'
        · next hlen =>
          simp only [hlen, ↓reduceIte] at hb'
          rw [zsPushLabelSpecs_acc hints rest (hid + 1) [(ts, ks)]] at hps'
          cases hps0 : zsPushLabelSpecs hints rest (hid + 1) [] with
          | none => rw [hps0] at hps'; cases hps'
          | some frame0 =>
            rw [hps0] at hps'
            simp only [Option.map_some, Option.some.injEq] at hps'; subst hps'
            cases hb1 : zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
                (zsInsertRKinds env nv ks) curHid b hdrOnly with
            | none => rw [hb1] at hb'; cases hb'
            | some nextHid =>
              rw [hb1] at hb'
              have hih := zsRelocCheckBlocksAux_entriesRel hps0 hb'
              change ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv env
                (pushTBlocks bs [⟨ts, b⟩]) (frame0 ++ [(ts, ks)])
              rw [pushTBlocks_append bs [⟨ts, b⟩]]
              exact hih.append (.cons b ks (beq_iff_eq.mp hlen) ⟨curHid, nextHid, hb1⟩ .nil)
        · cases hps'
      cases hfd : hints.find? hid with
      | some ks => rw [hfd] at hps hb; exact hstep ks hps hb
      | none => rw [hfd] at hps hb; exact hstep (ts.map fun _ => .scal .any) hps hb

private theorem ZSFramesRel.lookup {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
    {retKinds : List ZSRKind} {hdrOnly : Bool} {ρ₁ ρ₂ : Placement} {rs : List Ty}
    {ls₁ ls₂ : List (GroupFrame rs)} {ls_chk : List (List ZSLabelSpec)}
    (hfr : ZSFramesRel cfg sigs hints retKinds hdrOnly ρ₁ ρ₂ ls₁ ls₂ ls_chk) :
    ∀ {j : Nat} {ts : List Ty} {ks : List ZSRKind},
      zsLookupLabelSpec ls_chk j = some (ts, ks) →
      ∃ (b : TFlat rs) (vs_tgt₁ vs_tgt₂ : List ((t : Ty) × Val t))
        (ls_tgt₁ ls_tgt₂ : List (GroupFrame rs)) (ls_tgt_chk : List (List ZSLabelSpec))
        (nv_f : Nat) (env_f : Trie ZSVarInfo) (hid_b hid_b' : Nat),
        lookupLabel ls₁ j = some ⟨ts, b, vs_tgt₁, ls_tgt₁⟩ ∧
        lookupLabel ls₂ j = some ⟨ts, b, vs_tgt₂, ls_tgt₂⟩ ∧
        ks.length = ts.length ∧
        ZSEnvRel cfg ρ₁ ρ₂ nv_f env_f vs_tgt₁ vs_tgt₂ ∧
        ZSFramesRel cfg sigs hints retKinds hdrOnly ρ₁ ρ₂ ls_tgt₁ ls_tgt₂ ls_tgt_chk ∧
        zsRelocCheckFlatAux cfg sigs hints retKinds ls_tgt_chk (nv_f + ts.length)
          (zsInsertRKinds env_f nv_f ks) hid_b b hdrOnly = some hid_b' := by
  induction hfr with
  | nil => intro j _ _ hlk; cases hlk
  | cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f henv_f hent hrest ih =>
    intro j ts ks hlk
    have hlen := hent.length
    dsimp only [zsLookupLabelSpec] at hlk
    dsimp only [lookupLabel]; rw [hlen]
    by_cases hlt : j < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      obtain ⟨b, hget, hklen, hid_b, hid_b', hbchk⟩ := hent.listGet? hlk
      rw [hget]
      exact ⟨b, vs₁, vs₂, ⟨entries, vs₁⟩ :: rest₁, ⟨entries, vs₂⟩ :: rest₂, specs :: rest_chk,
        nv_f, env_f, hid_b, hid_b', rfl, rfl, hklen, henv_f,
        .cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f henv_f hent hrest, hbchk⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢; exact ih hlk

/-! ## 2. Unified Callee Contract & Same-Fuel Lock-Step Theorem -/

/-- Unified callee contract for `zsRelocCheckFlatAux_lockstep`: every callable function `f` in `M`
with signature `sig ∈ sigs f` either passes `zsRelocCheckFlat` (same `hdrOnly` mode) for some
untrusted `ZSBlockHints` OR directly satisfies same-fuel lock-step simulation. -/
@[expose] def ZSCalleeSpec (cfg : ZSCfg) (sigs : ZSSigLookup) (M : Module)
    (hdrOnly : Bool) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (body : Func as bs) (sig : ZSSig),
    lookupFn M f as bs = some body →
    sig ∈ sigs f →
    (∃ hints, zsRelocCheckFlat cfg sigs hints (as := as) sig (reifyFunc body) hdrOnly = true) ∨
    (∀ (ρ₁ ρ₂ : Placement), ZSValidPair cfg ρ₁ ρ₂ → (hdrOnly = false → ZSGoodPair cfg ρ₁ ρ₂) →
      ∀ (fuel : Nat) (args₁ args₂ : Tup Val as) (m₁ m₂ : Mem 64)
        (r₁ : Tup Val bs) (m₁' : Mem 64),
        ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds as args₁ args₂ →
        ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
        interpFlat M fuel [] (pushTup args₁ []) (reifyFunc body) m₁ = .ok r₁ m₁' →
        interpFlat M fuel [] (pushTup args₂ []) (reifyFunc body) m₂ ≠ .ub →
        ∃ r₂ m₂',
          interpFlat M fuel [] (pushTup args₂ []) (reifyFunc body) m₂ = .ok r₂ m₂' ∧
          ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds bs r₁ r₂ ∧
          ZSMemRel cfg ρ₁ ρ₂ m₁' m₂')

/-- Compose sharded `zsFnsRelocChecked` certificates into `ZSCalleeSpec cfg (zsSigTableLookup tbl) M
false` without re-running `t_kernel_rfl`. -/
theorem ZSCalleeSpec.of_fnSubsets {cfg : ZSCfg} {tbl : ZSSigTable} {M : Module}
    {subsets : List (List Fn)}
    (hcov : ∀ fn ∈ M.fns, zsSigTableLookup tbl fn.name ≠ [] → ∃ s ∈ subsets, fn ∈ s)
    (hchk : ∀ s ∈ subsets, ∃ hintsOf, zsFnsRelocChecked cfg tbl hintsOf s = true) :
    ZSCalleeSpec cfg (zsSigTableLookup tbl) M false := by
  intro f as bs body sig hlook hsig
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
  have hne : zsSigTableLookup tbl fn.name ≠ [] := by intro he; rw [he] at hsig; cases hsig
  obtain ⟨s, hs_mem, hfn_s⟩ := hcov fn hmem hne
  obtain ⟨hintsOf, hshard⟩ := hchk s hs_mem
  have hall := List.all_eq_true.mp hshard fn hfn_s
  dsimp only [zsFnRelocCheckTbl] at hall
  have hfn_ok := List.all_eq_true.mp hall sig hsig
  exact Or.inl ⟨hintsOf fn.name, hfn_ok⟩

/-- Same-fuel lock-step simulation for `zsRelocCheckFlatAux` in BOTH modes:
- `hdrOnly = false`: under any `ZSGoodPair`
- `hdrOnly = true`: directly under any `ZSValidPair` (zero `ZSGoodPair` needed!). -/
theorem zsRelocCheckFlatAux_lockstep {cfg : ZSCfg} {sigs : ZSSigLookup} {M : Module}
    {hdrOnly : Bool} (hcal : ZSCalleeSpec cfg sigs M hdrOnly)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair cfg ρ₁ ρ₂)
    (hgood : hdrOnly = false → ZSGoodPair cfg ρ₁ ρ₂) :
    ∀ (fuel : Nat) {rs : List Ty} {retKinds : List ZSRKind} {hints : ZSBlockHints}
      {ls_chk : List (List ZSLabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
      {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
      {hid hid' : Nat} {tf : TFlat rs} {m₁ m₂ : Mem 64}
      {r₁ : Tup Val rs} {m₁' : Mem 64},
      ZSFramesRel cfg sigs hints retKinds hdrOnly ρ₁ ρ₂ ls₁ ls₂ ls_chk →
      ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk nv env hid tf hdrOnly = some hid' →
      interpFlat M fuel ls₁ vs₁ tf m₁ = .ok r₁ m₁' →
      interpFlat M fuel ls₂ vs₂ tf m₂ ≠ .ub →
      ∃ r₂ m₂', interpFlat M fuel ls₂ vs₂ tf m₂ = .ok r₂ m₂' ∧
        ZSTupValRel cfg ρ₁ ρ₂ retKinds rs r₁ r₂ ∧
        ZSMemRel cfg ρ₁ ρ₂ m₁' m₂'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _ => by cases h1
  | fuel + 1, rs, retKinds, hints, ls_chk, ls₁, ls₂, nv, env, vs₁, vs₂, hid, hid', tf, m₁, m₂,
      r₁, m₁', hfr, henv, hm, hchk, h1, hne2 => by
      cases tf with
      | let_ op k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => opR₁ hop1
        peel1 hne2 => opR₂ hop2
        peel1 hchk => vis hcop
        split at hchk
        · obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hcop hop1 hop2
          exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr henv' hm hchk h1 hne2
        · cases hchk
      | load t a k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => a₁ ha1; peel1 h1 => v₁ hl1
        peel1 hne2 => a₂ ha2; peel1 hne2 => v₂ hl2
        peel1 hchk => ai hai
        have ha_rel := (zsArgInfo_sound henv hai ha1 ha2).1
        cases hdrOnly with
        | true =>
          simp only [↓reduceIte] at hchk
          peel1 hchk => resK hld
          have hv_rel := zs_load_reloc_hdr_sound hvp hm hld ha_rel hl1 hl2
          exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr
            (henv.push_ofKind hv_rel) hm hchk h1 hne2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          peel1 hchk => p hld
          rcases p with ⟨resK, refK?⟩
          obtain ⟨hv_rel, href⟩ := zs_load_reloc_sound (hgood rfl) hm hld ha_rel hl1 hl2
          have henv1 := zs_applyAddrRef_sound henv ha1 ha2 href
          exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr
            (henv1.push_ofKind hv_rel) hm hchk h1 hne2
      | store v a k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => v₁ hv1; peel1 h1 => a₁ ha1; peel1 h1 => m₁_s hs1
        peel1 hne2 => v₂ hv2; peel1 hne2 => a₂ ha2; peel1 hne2 => m₂_s hs2
        peel1 hchk => vi hvi; peel1 hchk => ai hai
        have hv_rel := (zsArgInfo_sound henv hvi hv1 hv2).1
        have ha_rel := (zsArgInfo_sound henv hai ha1 ha2).1
        cases hdrOnly with
        | true =>
          simp only [↓reduceIte] at hchk
          split at hchk <;> try cases hchk
          next hst =>
            have hm' := zs_store_reloc_hdr_sound hvp hm hst hv_rel ha_rel hs1 hs2
            exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr henv hm' hchk h1 hne2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          peel1 hchk => refK? hst
          obtain ⟨hm', href⟩ := zs_store_reloc_sound (hgood rfl) hm hst hv_rel ha_rel hs1 hs2
          have henv' := zs_applyAddrRef_sound henv ha1 ha2 href
          exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr henv' hm' hchk h1 hne2
      | call f bs args k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => vargs₁ ha1
        peel1 h1 => calleeBody hlook
        cases hc1 : interpFlat M fuel [] (pushTup vargs₁ []) (reifyFunc calleeBody) m₁ with
        | outOfFuel => rw [hc1] at h1; cases h1
        | ub => rw [hc1] at h1; cases h1
        | exit _ _ _ => rw [hc1] at h1; cases h1
        | ok rets₁ m_mid₁ =>
          rw [hc1] at h1
          peel1 hne2 => vargs₂ ha2
          rw [hlook] at hne2; dsimp only at hne2 ⊢
          cases hfd : (sigs f).find? fun sig =>
              sig.retKinds.length == bs.length &&
                zsCheckArgSubtypes cfg nv env args sig.argKinds with
          | none => rw [hfd] at hchk; cases hchk
          | some sig =>
            rw [hfd] at hchk
            have hsig_mem : sig ∈ sigs f := List.mem_of_find?_eq_some hfd
            have hpred := List.find?_some hfd
            simp only [Bool.and_eq_true, beq_iff_eq] at hpred
            have hargs_rel := zsCheckArgSubtypes_sound hvp henv hpred.2 ha1 ha2
            have hne_c2 :
                interpFlat M fuel [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ ≠ .ub := by
              intro hub; rw [hub] at hne2; exact hne2 rfl
            have hcall_res : ∃ rets₂ m_mid₂,
                interpFlat M fuel [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ =
                  .ok rets₂ m_mid₂ ∧
                ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds bs rets₁ rets₂ ∧
                ZSMemRel cfg ρ₁ ρ₂ m_mid₁ m_mid₂ := by
              rcases hcal f _ bs calleeBody sig hlook hsig_mem with ⟨hints_c, hc_chk⟩ | hsem
              · dsimp only [zsRelocCheckFlat] at hc_chk
                split at hc_chk
                · obtain ⟨hid_c', hc_aux⟩ := Option.isSome_iff_exists.mp hc_chk
                  exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel .nil
                    (ZSEnvRel.init hargs_rel) hm hc_aux hc1 hne_c2
                · cases hc_chk
              · exact hsem ρ₁ ρ₂ hvp hgood fuel vargs₁ vargs₂ m₁ m₂ rets₁ m_mid₁
                  hargs_rel hm hc1 hne_c2
            obtain ⟨rets₂, m_mid₂, hc2, hrets_rel, hm_mid⟩ := hcall_res
            rw [hc2] at hne2 ⊢
            have henv' := ZSEnvRel.pushRKinds henv hrets_rel
            exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr henv' hm_mid hchk h1 hne2
      | jnz c t e =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => b₁ hc1; peel1 hne2 => b₂ hc2
        peel1 hchk => ci hci
        split at hchk
        · next hsc =>
          obtain ⟨hcv, hcb, _⟩ := zsArgInfo_sound henv hci hc1 hc2
          have hb_eq : b₁ = b₂ := by
            cases hk : ci.kind <;> rw [hk] at hsc hcv
            · exact hcv.1
            all_goals cases hsc
          subst hb_eq
          obtain ⟨ht_refs, hf_refs, hkb⟩ := hcb rfl
          simp only [cast_eq] at ht_refs hf_refs hkb
          cases hkn : ci.knownBool with
          | some b =>
            rw [hkn] at hchk
            have hb_val : b₁ = b := hkb b hkn; subst hb_val
            cases b₁ with
            | true =>
              dsimp only at hchk h1 hne2 ⊢
              split at hchk
              · exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr
                  (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs rfl))
                  hm hchk h1 hne2
              · cases hchk
            | false =>
              dsimp only at hchk h1 hne2 ⊢
              split at hchk
              · exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr
                  (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs rfl))
                  hm hchk h1 hne2
              · cases hchk
          | none =>
            rw [hkn] at hchk; dsimp only at hchk
            peel1 hchk => hid1 ht
            cases b₁ with
            | true =>
              dsimp only at h1 hne2 ⊢
              exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr
                (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs rfl))
                hm ht h1 hne2
            | false =>
              dsimp only at h1 hne2 ⊢
              exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr
                (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs rfl))
                hm hchk h1 hne2
        · cases hchk
      | jump j args =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => vargs₁ ha1; peel1 hne2 => vargs₂ ha2
        peel1 hchk => spec hlk; rcases spec with ⟨ts', ks⟩
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, Ty.listBeq_iff_eq] at hcond
          rcases hcond with ⟨rfl, hsub⟩
          obtain ⟨b, vs_tgt₁, vs_tgt₂, ls_tgt₁, ls_tgt₂, ls_tgt_chk, nv_f, env_f,
            hid_b, hid_b', hll1, hll2, _, henv_f, hfr_tgt, hbchk⟩ := hfr.lookup hlk
          rw [hll1] at h1; rw [hll2] at hne2 ⊢; dsimp only at h1 hne2 ⊢
          cases hdec : listTyDecEq _ _ with
          | isFalse hne => exact False.elim (hne rfl)
          | isTrue heq =>
            rw [hdec] at h1 hne2; dsimp only at h1 hne2 ⊢
            have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
            have henv_tgt := ZSEnvRel.pushRKinds henv_f hargs_rel
            exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr_tgt henv_tgt hm hbchk h1 hne2
        · cases hchk
      | ret vs' =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => rets₁ ha1; cases h1
        peel1 hne2 => rets₂ ha2
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          exact ⟨rets₂, m₂, rfl, zsCheckArgSubtypes_sound hvp henv hcond.2 ha1 ha2, hm⟩
        · cases hchk
      | group bodies k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 hchk => frame hps; peel1 hchk => hid2 hb
        have hent := zsRelocCheckBlocksAux_entriesRel hps hb
        have hfr' := ZSFramesRel.cons (pushTBlocks bodies []) vs₁ vs₂ frame ls₁ ls₂
          ls_chk nv env henv hent hfr
        exact zsRelocCheckFlatAux_lockstep hcal hvp hgood fuel hfr' henv hm hchk h1 hne2
      | roAddr _ _ | fnAddr _ _ | callTable _ _ _ _ _ | callInd _ _ _ _
      | stackalloc _ _ _ _ _ => cases hchk
      | exit _ args =>
        dsimp only [interpFlat] at h1
        cases he : evalArgs vs₁ args <;> rw [he] at h1 <;> cases h1
      | hlt => dsimp only [interpFlat] at h1; cases h1

/-! ## 3. Function-Level Lock-Step & Constructive `V_mid` Chaining -/

/-- Same-fuel lock-step relocation property across any `ZSGoodPair`. -/
@[expose] def ZSFnLockstepGood (cfg : ZSCfg) (M : Module) (fn : Fn) (sig : ZSSig) : Prop :=
  ∀ (ρ₁ ρ₂ : Placement), ZSGoodPair cfg ρ₁ ρ₂ →
    ∀ (fuel : Nat) (args₁ args₂ : Tup Val fn.as) (m₁ m₂ : Mem 64)
      (r₁ : Tup Val fn.rs) (m₁' : Mem 64),
      ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      interpFn M fuel fn args₁ m₁ = .ok r₁ m₁' →
      interpFn M fuel fn args₂ m₂ ≠ .ub →
      ∃ r₂ m₂', interpFn M fuel fn args₂ m₂ = .ok r₂ m₂' ∧
        ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
        ZSMemRel cfg ρ₁ ρ₂ m₁' m₂'

/-- Same-fuel lock-step relocation property directly across ANY `ZSValidPair` (zero `ZSGoodPair`).
-/
@[expose] def ZSFnLockstepValid (cfg : ZSCfg) (M : Module) (fn : Fn) (sig : ZSSig) : Prop :=
  ∀ (ρ₁ ρ₂ : Placement), ZSValidPair cfg ρ₁ ρ₂ →
    ∀ (fuel : Nat) (args₁ args₂ : Tup Val fn.as) (m₁ m₂ : Mem 64)
      (r₁ : Tup Val fn.rs) (m₁' : Mem 64),
      ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      interpFn M fuel fn args₁ m₁ = .ok r₁ m₁' →
      interpFn M fuel fn args₂ m₂ ≠ .ub →
      ∃ r₂ m₂', interpFn M fuel fn args₂ m₂ = .ok r₂ m₂' ∧
        ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
        ZSMemRel cfg ρ₁ ρ₂ m₁' m₂'

theorem zsFnRelocCheck_lockstep {cfg : ZSCfg} {sigs : ZSSigLookup} {M : Module}
    (hcal : ZSCalleeSpec cfg sigs M false) {fn : Fn} {hints : ZSBlockHints} {sig : ZSSig}
    (hchk : zsFnRelocCheck cfg sigs hints sig fn = true) :
    ZSFnLockstepGood cfg M fn sig := by
  intro ρ₁ ρ₂ hg fuel args₁ args₂ m₁ m₂ r₁ m₁' hargs hm h1 hne2
  dsimp only [zsFnRelocCheck, zsFuncRelocCheck, zsRelocCheckFlat] at hchk
  split at hchk
  · obtain ⟨hid', haux⟩ := Option.isSome_iff_exists.mp hchk
    exact zsRelocCheckFlatAux_lockstep hcal hg.toValidPair (fun _ => hg) fuel .nil
      (ZSEnvRel.init hargs) hm haux h1 hne2
  · cases hchk

theorem zsFnRelocCheckEntry_lockstep {cfg : ZSCfg} {sigs : ZSSigLookup} {M : Module}
    (hcal : ZSCalleeSpec cfg sigs M true) {fn : Fn} {hints : ZSBlockHints} {sig : ZSSig}
    (hchk : zsFnRelocCheckEntry cfg sigs hints sig fn = true) :
    ZSFnLockstepValid cfg M fn sig := by
  intro ρ₁ ρ₂ hvp fuel args₁ args₂ m₁ m₂ r₁ m₁' hargs hm h1 hne2
  dsimp only [zsFnRelocCheckEntry, zsFuncRelocCheckEntry, zsRelocCheckFlat] at hchk
  split at hchk
  · obtain ⟨hid', haux⟩ := Option.isSome_iff_exists.mp hchk
    exact zsRelocCheckFlatAux_lockstep hcal hvp (fun h => by cases h) fuel .nil
      (ZSEnvRel.init hargs) hm haux h1 hne2
  · cases hchk

/-- Scalar return tuples are bit-exact equal across placements. -/
theorem ZSTupValRel.eq_of_all_scal {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} :
    ∀ {ks : List ZSRKind} {ts : List Ty} {r₁ r₂ : Tup Val ts},
      ks.all ZSRKind.isScal = true →
      ZSTupValRel cfg ρ₁ ρ₂ ks ts r₁ r₂ →
      r₁ = r₂
  | [], [], (), (), _, _ => rfl
  | k :: ks, t :: ts, (v₁, xs₁), (v₂, xs₂), hsc, ⟨hv, htl⟩ => by
      simp only [List.all_cons, Bool.and_eq_true] at hsc
      have hv_eq : v₁ = v₂ := by cases k <;> simp [ZSRKind.isScal] at hsc; exact hv.1
      rw [hv_eq, ZSTupValRel.eq_of_all_scal hsc.2 htl]

/-- `zsRelocTup` preserves `ZSTupValRel` when every argument kind satisfies `zsShOk` & `zsValCapOk`.
-/
theorem zsRelocTup_rel {cfg : ZSCfg} {ρ₁ ρ₂ ρm : Placement}
    (hge40 : ∀ r < cfg.numRegions, 2 ^ 40 ≤ (ρm.base r).toNat)
    (hfitM : ∀ r < cfg.numRegions, (ρm.base r).toNat + zsTotalSize cfg ρm + 2 ^ 40 < 2 ^ 64) :
    ∀ {ks : List ZSRKind} {ts : List Ty} {args₁ args₂ : Tup Val ts},
      ZSTupValRel cfg ρ₁ ρ₂ ks ts args₁ args₂ →
      (∀ k ∈ ks, zsShOk k) →
      (∀ k ∈ ks, match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True) →
      ZSTupValRel cfg ρ₁ ρm ks ts args₁ (zsRelocTup ρ₁ ρm ks ts args₁)
  | [], [], (), (), _, _, _ => trivial
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => False.elim h
  | k :: ks, t :: ts, (v₁, xs₁), (v₂, xs₂), ⟨hv, hxs⟩, hsh, hcap => by
      have hsh0 := hsh k List.mem_cons_self
      have hcap0 : zsValCapOk cfg ρm k t v₁ := by
        have hc := hcap k List.mem_cons_self
        cases k with
        | scal s =>
          cases s with
          | baseCap _ _ | invBaseCap _ => exact False.elim hc
          | _ => exact trivial
        | _ => exact trivial
      exact ⟨zsRelocVal_rel hge40 hfitM hv hsh0 hcap0,
        zsRelocTup_rel hge40 hfitM hxs
          (fun k' hk' => hsh k' (List.mem_cons_of_mem _ hk'))
          (fun k' hk' => hcap k' (List.mem_cons_of_mem _ hk'))⟩

/-- **Zero-Slack Constructive `V_mid` Chaining Theorem:**
Lifts ANY `ZSFnLockstepGood cfg M fn sig` to arbitrary zero-slack `ZSValidPair cfg ρ₁ ρ₂`
(zero `ZSGoodPair`, zero slack, 8-byte alignment!). -/
theorem ZSFnLockstepGood.to_validPair_mid {cfg : ZSCfg} {M : Module} {fn : Fn} {sig : ZSSig}
    (hlock : ZSFnLockstepGood cfg M fn sig)
    (hN : cfg.numRegions ≤ 16)
    (hfrs : cfg.fieldRangesScalar = true)
    (hNoOpt : cfg.noOptPtrOff = true)
    (hShMem : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40)
    (hShArg : ∀ k ∈ sig.argKinds, zsShOk k)
    (hCapArg : ∀ k ∈ sig.argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True)
    (hTrArg : ∀ k ∈ sig.argKinds, ZSRKind.isTransitive k = true)
    (hTrRet : ∀ k ∈ sig.retKinds, ZSRKind.isTransitive k = true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair cfg ρ₁ ρ₂)
    {fuel : Nat} {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fn.rs} {m₁' : Mem 64}
    (hargs : ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn M fuel fn args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fn.as) (m : Mem 64),
      ZSValidPlacement cfg ρ →
      (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
      ZSTupValRel cfg ρ₁ ρ sig.argKinds fn.as args₁ args →
      ZSMemRel cfg ρ₁ ρ m₁ m →
      interpFn M fuel fn args m ≠ .ub) :
    ∃ r₂ m₂',
      interpFn M fuel fn args₂ m₂ = .ok r₂ m₂' ∧
      ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
      ZSMemRel cfg ρ₁ ρ₂ m₁' m₂' := by
  obtain ⟨ρm, hVm, hsz_m1, _, hge40, hfitM, _, _, hG1, hG2⟩ :=
    ZSGoodPair.exists_mid hN hvp.valid₁ hvp.valid₂ hvp.sameSize
  have hsz_1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r := fun r hr => (hsz_m1 r hr).symm
  let args_m := zsRelocTup ρ₁ ρm sig.argKinds fn.as args₁
  let m_m := zsRelocMem cfg ρ₁ ρm m₁
  have hargs_1m : ZSTupValRel cfg ρ₁ ρm sig.argKinds fn.as args₁ args_m :=
    zsRelocTup_rel hge40 hfitM hargs hShArg hCapArg
  have hm_1m : ZSMemRel cfg ρ₁ ρm m₁ m_m :=
    zsRelocMem_rel hvp.valid₁ hVm hge40 hfitM hsz_1m hfrs hShMem hm
  have hno_opt : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
      ∀ q r', sd.slotKind q ≠ .optPtrOff r' := fun _ hr _ hsd q r' =>
    ZSCfg.noOptPtrOff_sound hNoOpt hr hsd q r'
  have hargs_m2 : ZSTupValRel cfg ρm ρ₂ sig.argKinds fn.as args_m args₂ :=
    ZSTupValRel.trans hvp.valid₁ hsz_m1 (List.all_eq_true.mpr hTrArg)
      (ZSTupValRel.symm hsz_1m hargs_1m) hargs
  have hm_m2 : ZSMemRel cfg ρm ρ₂ m_m m₂ :=
    ZSMemRel.trans hvp.valid₁ hsz_m1 hno_opt (ZSMemRel.symm hsz_1m hm_1m) hm
  have hne_m : interpFn M fuel fn args_m m_m ≠ .ub :=
    hno_ub ρm args_m m_m hVm hsz_1m hargs_1m hm_1m
  have hne_2 : interpFn M fuel fn args₂ m₂ ≠ .ub :=
    hno_ub ρ₂ args₂ m₂ hvp.valid₂ hvp.sameSize hargs hm
  obtain ⟨rm, mm', hrun_m, hr_1m, hm'_1m⟩ :=
    hlock ρ₁ ρm hG1 fuel args₁ args_m m₁ m_m r₁ m₁' hargs_1m hm_1m h1 hne_m
  obtain ⟨r₂, m₂', hrun_2, hr_m2, hm'_m2⟩ :=
    hlock ρm ρ₂ hG2 fuel args_m args₂ m_m m₂ rm mm' hargs_m2 hm_m2 hrun_m hne_2
  exact ⟨r₂, m₂', hrun_2,
    ZSTupValRel.trans hVm hsz_1m (List.all_eq_true.mpr hTrRet) hr_1m hr_m2,
    ZSMemRel.trans hVm hsz_1m hno_opt hm'_1m hm'_m2⟩

/-- Return-only `V_mid` chaining supporting `.optPtrOff` struct slots that start at `0#64`
in `m₁` and `m₂` (does not require `ZSMemRel.trans` on post-execution memory). -/
theorem ZSFnLockstepGood.to_validPair_mid_ret {cfg : ZSCfg} {M : Module} {fn : Fn} {sig : ZSSig}
    (hlock : ZSFnLockstepGood cfg M fn sig)
    (hN : cfg.numRegions ≤ 16)
    (hfrs : cfg.fieldRangesScalar = true)
    (hShMem : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40)
    (hShArg : ∀ k ∈ sig.argKinds, zsShOk k)
    (hCapArg : ∀ k ∈ sig.argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True)
    (hTrArg : ∀ k ∈ sig.argKinds, ZSRKind.isTransitive k = true)
    (hTrRet : ∀ k ∈ sig.retKinds, ZSRKind.isTransitive k = true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair cfg ρ₁ ρ₂)
    {fuel : Nat} {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fn.rs} {m₁' : Mem 64}
    (hargs : ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    (hInitOpt : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → ∀ q r',
      sd.slotKind q = .optPtrOff r' →
      loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some 0#64 ∧
      loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some 0#64)
    (h1 : interpFn M fuel fn args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fn.as) (m : Mem 64),
      ZSValidPlacement cfg ρ →
      (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
      ZSTupValRel cfg ρ₁ ρ sig.argKinds fn.as args₁ args →
      ZSMemRel cfg ρ₁ ρ m₁ m →
      interpFn M fuel fn args m ≠ .ub) :
    ∃ r₂ m₂',
      interpFn M fuel fn args₂ m₂ = .ok r₂ m₂' ∧
      ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ := by
  obtain ⟨ρm, hVm, hsz_m1, _, hge40, hfitM, _, _, hG1, hG2⟩ :=
    ZSGoodPair.exists_mid hN hvp.valid₁ hvp.valid₂ hvp.sameSize
  have hsz_1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r := fun r hr => (hsz_m1 r hr).symm
  let args_m := zsRelocTup ρ₁ ρm sig.argKinds fn.as args₁
  let m_m := zsRelocMem cfg ρ₁ ρm m₁
  have hargs_1m : ZSTupValRel cfg ρ₁ ρm sig.argKinds fn.as args₁ args_m :=
    zsRelocTup_rel hge40 hfitM hargs hShArg hCapArg
  obtain ⟨hm_1m, hopt_m⟩ := zsRelocMem_rel_opt hvp.valid₁ hVm hge40 hfitM hsz_1m hfrs hShMem hm
  have hargs_m2 : ZSTupValRel cfg ρm ρ₂ sig.argKinds fn.as args_m args₂ :=
    ZSTupValRel.trans hvp.valid₁ hsz_m1 (List.all_eq_true.mpr hTrArg)
      (ZSTupValRel.symm hsz_1m hargs_1m) hargs
  have hm_m2 : ZSMemRel cfg ρm ρ₂ m_m m₂ :=
    ZSMemRel.trans_opt hvp.valid₁ hsz_m1 (ZSMemRel.symm hsz_1m hm_1m) hm
      fun r hr sd hsd q r' hck => by
        obtain ⟨h01, h02⟩ := hInitOpt r hr sd hsd q r' hck
        exact ⟨0#64, hopt_m r hr sd hsd q r' hck h01, h01, h02⟩
  have hne_m : interpFn M fuel fn args_m m_m ≠ .ub :=
    hno_ub ρm args_m m_m hVm hsz_1m hargs_1m hm_1m
  have hne_2 : interpFn M fuel fn args₂ m₂ ≠ .ub :=
    hno_ub ρ₂ args₂ m₂ hvp.valid₂ hvp.sameSize hargs hm
  obtain ⟨rm, mm', hrun_m, hr_1m, _⟩ :=
    hlock ρ₁ ρm hG1 fuel args₁ args_m m₁ m_m r₁ m₁' hargs_1m hm_1m h1 hne_m
  obtain ⟨r₂, m₂', hrun_2, hr_m2, _⟩ :=
    hlock ρm ρ₂ hG2 fuel args_m args₂ m_m m₂ rm mm' hargs_m2 hm_m2 hrun_m hne_2
  exact ⟨r₂, m₂', hrun_2, ZSTupValRel.trans hVm hsz_1m (List.all_eq_true.mpr hTrRet) hr_1m hr_m2⟩

/-- Bridge from `ModuleOk Γ M` (`M.externs = []`) to `interpFn ≠ .ub` for all fuels. -/
theorem zs_moduleOk_interpFn_not_ub {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : Γ fn.name fn.as fn.rs args m Q (fun _ _ _ _ => False)) (fuel : Nat) :
    interpFn M fuel fn args m ≠ .ub := by
  intro hub
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  have ⟨hwf, _, _⟩ := hM.fnsOk pre fn post hsplit
  have hwp := hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hspec⟩
  have hok := interpFn_sound M (Env.ofModule M Γ) (hM.env_sound hext) fn args m Q _ hwf hwp fuel
  rw [hub] at hok; exact hok

end

#assert_std3 ZSEntriesRel
#assert_std3 ZSFramesRel
#assert_std3 ZSCalleeSpec
#assert_std3 ZSCalleeSpec.of_fnSubsets
#assert_std3 zsRelocCheckFlatAux_lockstep
#assert_std3 ZSFnLockstepGood
#assert_std3 ZSFnLockstepValid
#assert_std3 zsFnRelocCheck_lockstep
#assert_std3 zsFnRelocCheckEntry_lockstep
#assert_std3 ZSTupValRel.eq_of_all_scal
#assert_std3 zsRelocTup_rel
#assert_std3 ZSFnLockstepGood.to_validPair_mid
#assert_std3 ZSFnLockstepGood.to_validPair_mid_ret
#assert_std3 zs_moduleOk_interpFn_not_ub

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
