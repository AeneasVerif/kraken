/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Existential-Fuel Zero-Slack Relocation Lock-Step (`SingleFile/UnivNativeBinSlabIndepAnyFuel`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- `ZSCalleeSpecAny`: relaxed callee contract allowing semantic callees to return an existential
  fuel `∃ fuel₂, interpFlat M fuel₂ ... = .ok r₂ m₂'` (directly accommodating
  `kissat_init_workspace`,
  `kissat_solve_bytes`, and WP-proved leaf wrappers without matching exact fuel counts!).
- `zsRelocCheckFlatAux_anyFuel`: existential-fuel lock-step soundness via `interpFlat_mono`,
  reusing `zsCheckOp_sound`, `zs_load_reloc_sound`, `zs_store_reloc_sound`, and `ZSFramesRel`.
- `ZSFnLockstepGoodAny`, `zsFnRelocCheck_anyFuel`, `ZSFnLockstepGoodAny.to_validPair_mid_ret`.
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
    throwError "UnivNativeBinSlabIndepAnyFuel leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep

/-! ## 1. Local Label-Frame Helpers (Reusing `ZSEntriesRel` / `ZSFramesRel`) -/

private theorem zsEntriesRel_len {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
    {retKinds : List ZSRKind} {hdrOnly : Bool} {rs : List Ty}
    {ls_chk : List (List ZSLabelSpec)} {nv_f : Nat} {env_f : Trie ZSVarInfo}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List ZSLabelSpec}
    (h : ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv_f env_f entries specs) :
    entries.length = specs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

private theorem zsEntriesRel_append {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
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

private theorem zsEntriesRel_listGet? {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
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

private theorem zsPushLabelSpecs_acc_af (hints : ZSBlockHints) :
    ∀ (sig : List (List Ty)) (hid : Nat) (acc : List ZSLabelSpec),
      zsPushLabelSpecs hints sig hid acc = (zsPushLabelSpecs hints sig hid []).map (· ++ acc)
  | [], _, _ => rfl
  | ts :: rest, hid, acc => by
      dsimp only [zsPushLabelSpecs]
      cases hints.find? hid <;> (dsimp only; split <;> try rfl) <;> (
        rw [zsPushLabelSpecs_acc_af hints rest (hid + 1) (_ :: acc),
          zsPushLabelSpecs_acc_af hints rest (hid + 1) [_]]
        cases zsPushLabelSpecs hints rest (hid + 1) [] <;> simp [List.append_assoc])

private theorem zsRelocCheckBlocksAux_entriesRel_af {cfg : ZSCfg} {sigs : ZSSigLookup}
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
          rw [zsPushLabelSpecs_acc_af hints rest (hid + 1) [(ts, ks)]] at hps'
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
              have hih := zsRelocCheckBlocksAux_entriesRel_af hps0 hb'
              change ZSEntriesRel cfg sigs hints retKinds hdrOnly ls_chk nv env
                (pushTBlocks bs [⟨ts, b⟩]) (frame0 ++ [(ts, ks)])
              rw [pushTBlocks_append bs [⟨ts, b⟩]]
              exact zsEntriesRel_append hih
                (.cons b ks (beq_iff_eq.mp hlen) ⟨curHid, nextHid, hb1⟩ .nil)
        · cases hps'
      cases hfd : hints.find? hid with
      | some ks => rw [hfd] at hps hb; exact hstep ks hps hb
      | none => rw [hfd] at hps hb; exact hstep (ts.map fun _ => .scal .any) hps hb

private theorem zsFramesRel_lookup_af {cfg : ZSCfg} {sigs : ZSSigLookup} {hints : ZSBlockHints}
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
    have hlen := zsEntriesRel_len hent
    dsimp only [zsLookupLabelSpec] at hlk
    dsimp only [lookupLabel]; rw [hlen]
    by_cases hlt : j < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      obtain ⟨b, hget, hklen, hid_b, hid_b', hbchk⟩ := zsEntriesRel_listGet? hent hlk
      rw [hget]
      exact ⟨b, vs₁, vs₂, ⟨entries, vs₁⟩ :: rest₁, ⟨entries, vs₂⟩ :: rest₂, specs :: rest_chk,
        nv_f, env_f, hid_b, hid_b', rfl, rfl, hklen, henv_f,
        .cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f henv_f hent hrest, hbchk⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢; exact ih hlk

public section

/-! ## 2. Existential-Fuel Callee Contract & Lock-Step Theorem -/

/-- Existential-fuel callee contract: every callable function either passes `zsRelocCheckFlat`
OR directly satisfies existential-fuel lock-step simulation across `ZSGoodPair`. -/
@[expose] def ZSCalleeSpecAny (cfg : ZSCfg) (sigs : ZSSigLookup) (M : Module) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (body : Func as bs) (sig : ZSSig),
    lookupFn M f as bs = some body →
    sig ∈ sigs f →
    (∃ hints, zsRelocCheckFlat cfg sigs hints (as := as) sig (reifyFunc body) false = true) ∨
    (∀ (ρ₁ ρ₂ : Placement), ZSGoodPair cfg ρ₁ ρ₂ →
      ∀ (fuel₁ : Nat) (args₁ args₂ : Tup Val as) (m₁ m₂ : Mem 64)
        (r₁ : Tup Val bs) (m₁' : Mem 64),
        ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds as args₁ args₂ →
        ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
        interpFlat M fuel₁ [] (pushTup args₁ []) (reifyFunc body) m₁ = .ok r₁ m₁' →
        (∀ f₂, interpFlat M f₂ [] (pushTup args₂ []) (reifyFunc body) m₂ ≠ .ub) →
        ∃ fuel₂ r₂ m₂',
          interpFlat M fuel₂ [] (pushTup args₂ []) (reifyFunc body) m₂ = .ok r₂ m₂' ∧
          ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds bs r₁ r₂ ∧
          ZSMemRel cfg ρ₁ ρ₂ m₁' m₂')

/-- Existential-fuel lock-step simulation for `zsRelocCheckFlatAux` under any `ZSGoodPair`. -/
theorem zsRelocCheckFlatAux_anyFuel {cfg : ZSCfg} {sigs : ZSSigLookup} {M : Module}
    (hcal : ZSCalleeSpecAny cfg sigs M)
    {ρ₁ ρ₂ : Placement} (hgood : ZSGoodPair cfg ρ₁ ρ₂) :
    ∀ (fuel₁ : Nat) {rs : List Ty} {retKinds : List ZSRKind} {hints : ZSBlockHints}
      {ls_chk : List (List ZSLabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
      {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
      {hid hid' : Nat} {tf : TFlat rs} {m₁ m₂ : Mem 64}
      {r₁ : Tup Val rs} {m₁' : Mem 64},
      ZSFramesRel cfg sigs hints retKinds false ρ₁ ρ₂ ls₁ ls₂ ls_chk →
      ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk nv env hid tf false = some hid' →
      interpFlat M fuel₁ ls₁ vs₁ tf m₁ = .ok r₁ m₁' →
      (∀ f₂, interpFlat M f₂ ls₂ vs₂ tf m₂ ≠ .ub) →
      ∃ fuel₂ r₂ m₂', interpFlat M fuel₂ ls₂ vs₂ tf m₂ = .ok r₂ m₂' ∧
        ZSTupValRel cfg ρ₁ ρ₂ retKinds rs r₁ r₂ ∧
        ZSMemRel cfg ρ₁ ρ₂ m₁' m₂'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _ => by cases h1
  | fuel₁ + 1, rs, retKinds, hints, ls_chk, ls₁, ls₂, nv, env, vs₁, vs₂, hid, hid', tf, m₁, m₂,
      r₁, m₁', hfr, henv, hm, hchk, h1, hne2 => by
      have hvp := hgood.toValidPair
      cases tf with
      | let_ op k =>
        dsimp only [interpFlat] at h1
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => opR₁ hop1
        have hne_step : ∀ f₂, (match evalOp vs₂ op with
            | some opR₂ => interpFlat M f₂ ls₂ (pushTup opR₂ vs₂) k m₂
            | none => .ub) ≠ .ub := fun f₂ => hne2 (f₂ + 1)
        cases hop2 : evalOp vs₂ op with
        | none => exact absurd rfl (by have := hne_step 0; rwa [hop2] at this)
        | some opR₂ =>
          peel1 hchk => vis hcop
          split at hchk
          · obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hcop hop1 hop2
            obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'⟩ :=
              zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr henv' hm hchk h1
                (fun f => by have := hne_step f; rwa [hop2] at this)
            exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hop2]; exact hr₂, hret, hm'⟩
          · cases hchk
      | load t a k =>
        dsimp only [interpFlat] at h1
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => a₁ ha1; peel1 h1 => v₁ hl1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => a₂ ha2; peel1 hne0 => v₂ hl2
        peel1 hchk => ai hai
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        peel1 hchk => p hld
        rcases p with ⟨resK, refK?⟩
        have ha_rel := (zsArgInfo_sound henv hai ha1 ha2).1
        obtain ⟨hv_rel, href⟩ := zs_load_reloc_sound hgood hm hld ha_rel hl1 hl2
        have henv1 := zs_applyAddrRef_sound henv ha1 ha2 href
        obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'⟩ :=
          zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr (henv1.push_ofKind hv_rel) hm hchk h1
            (fun f => by
              have h := hne2 (f + 1); dsimp only [interpFlat] at h
              rw [ha2] at h; dsimp only at h; rwa [hl2] at h)
        exact ⟨f₂ + 1, r₂, m₂',
          by dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hl2]; exact hr₂, hret, hm'⟩
      | store v a k =>
        dsimp only [interpFlat] at h1
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => v₁ hv1; peel1 h1 => a₁ ha1; peel1 h1 => m₁_s hs1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => v₂ hv2; peel1 hne0 => a₂ ha2; peel1 hne0 => m₂_s hs2
        peel1 hchk => vi hvi; peel1 hchk => ai hai
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        peel1 hchk => refK? hst
        have hv_rel := (zsArgInfo_sound henv hvi hv1 hv2).1
        have ha_rel := (zsArgInfo_sound henv hai ha1 ha2).1
        obtain ⟨hm', href⟩ := zs_store_reloc_sound hgood hm hst hv_rel ha_rel hs1 hs2
        have henv' := zs_applyAddrRef_sound henv ha1 ha2 href
        obtain ⟨f₂, r₂, m₂', hr₂, hret, hm''⟩ :=
          zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr henv' hm' hchk h1
            (fun f => by
              have h := hne2 (f + 1); dsimp only [interpFlat] at h
              rw [hv2, ha2] at h; dsimp only at h; rwa [hs2] at h)
        exact ⟨f₂ + 1, r₂, m₂',
          by dsimp only [interpFlat]; rw [hv2, ha2]; dsimp only; rw [hs2]; exact hr₂, hret, hm''⟩
      | call f bs args k =>
        dsimp only [interpFlat] at h1
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => vargs₁ ha1
        peel1 h1 => calleeBody hlook
        cases hc1 : interpFlat M fuel₁ [] (pushTup vargs₁ []) (reifyFunc calleeBody) m₁ with
        | outOfFuel => rw [hc1] at h1; cases h1
        | ub => rw [hc1] at h1; cases h1
        | exit _ _ _ => rw [hc1] at h1; cases h1
        | ok rets₁ m_mid₁ =>
          rw [hc1] at h1
          have hne0 := hne2 1; dsimp only [interpFlat] at hne0
          peel1 hne0 => vargs₂ ha2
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
            have hne_c2 : ∀ fc,
                interpFlat M fc [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ ≠ .ub := by
              intro fc hub
              have h := hne2 (fc + 1); dsimp only [interpFlat] at h
              rw [ha2] at h; dsimp only at h; rw [hlook] at h; dsimp only at h
              rw [hub] at h; exact h rfl
            have hcall_res : ∃ fc₂ rets₂ m_mid₂,
                interpFlat M fc₂ [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ =
                  .ok rets₂ m_mid₂ ∧
                ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds bs rets₁ rets₂ ∧
                ZSMemRel cfg ρ₁ ρ₂ m_mid₁ m_mid₂ := by
              rcases hcal f _ bs calleeBody sig hlook hsig_mem with ⟨hints_c, hc_chk⟩ | hsem
              · dsimp only [zsRelocCheckFlat] at hc_chk
                split at hc_chk
                · obtain ⟨_, hc_aux⟩ := Option.isSome_iff_exists.mp hc_chk
                  exact zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ .nil
                    (ZSEnvRel.init hargs_rel) hm hc_aux hc1 hne_c2
                · cases hc_chk
              · exact hsem ρ₁ ρ₂ hgood fuel₁ vargs₁ vargs₂ m₁ m₂ rets₁ m_mid₁
                  hargs_rel hm hc1 hne_c2
            obtain ⟨fc₂, rets₂, m_mid₂, hc2, hrets_rel, hm_mid⟩ := hcall_res
            have hne_k2 : ∀ fk, interpFlat M fk ls₂ (pushTup rets₂ vs₂) k m_mid₂ ≠ .ub := by
              intro fk hub
              let fm := max fc₂ fk
              have hc2m : interpFlat M fm [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ =
                  .ok rets₂ m_mid₂ := by
                rw [interpFlat_mono (Nat.le_max_left fc₂ fk) (by rw [hc2]; intro h; cases h), hc2]
              have hk2m : interpFlat M fm ls₂ (pushTup rets₂ vs₂) k m_mid₂ = .ub := by
                rw [interpFlat_mono (Nat.le_max_right fc₂ fk) (by rw [hub]; intro h; cases h), hub]
              have h := hne2 (fm + 1); dsimp only [interpFlat] at h
              rw [ha2] at h; dsimp only at h; rw [hlook] at h; dsimp only at h
              rw [hc2m] at h; dsimp only at h; rw [hk2m] at h; exact h rfl
            have henv' := ZSEnvRel.pushRKinds henv hrets_rel
            obtain ⟨fk₂, r₂, m₂', hk2, hret, hm'⟩ :=
              zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr henv' hm_mid hchk h1 hne_k2
            let fm := max fc₂ fk₂
            have hc2m : interpFlat M fm [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ =
                .ok rets₂ m_mid₂ := by
              rw [interpFlat_mono (Nat.le_max_left fc₂ fk₂) (by rw [hc2]; intro h; cases h), hc2]
            have hk2m : interpFlat M fm ls₂ (pushTup rets₂ vs₂) k m_mid₂ = .ok r₂ m₂' := by
              rw [interpFlat_mono (Nat.le_max_right fc₂ fk₂) (by rw [hk2]; intro h; cases h), hk2]
            exact ⟨fm + 1, r₂, m₂', by
              dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hlook]; dsimp only
              rw [hc2m]; exact hk2m, hret, hm'⟩
      | jnz c t e =>
        dsimp only [interpFlat] at h1
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => b₁ hc1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => b₂ hc2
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
              dsimp only at hchk h1
              split at hchk
              · obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'⟩ :=
                  zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr
                    (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs rfl))
                    hm hchk h1
                    (fun f => by
                      have h := hne2 (f + 1)
                      dsimp only [interpFlat] at h; rwa [hc2] at h)
                exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr₂, hret, hm'⟩
              · cases hchk
            | false =>
              dsimp only at hchk h1
              split at hchk
              · obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'⟩ :=
                  zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr
                    (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs rfl))
                    hm hchk h1
                    (fun f => by
                      have h := hne2 (f + 1)
                      dsimp only [interpFlat] at h; rwa [hc2] at h)
                exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr₂, hret, hm'⟩
              · cases hchk
          | none =>
            rw [hkn] at hchk; dsimp only at hchk
            peel1 hchk => hid1 ht
            cases b₁ with
            | true =>
              dsimp only at h1
              obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'⟩ :=
                zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr
                  (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs rfl))
                  hm ht h1
                  (fun f => by have h := hne2 (f + 1); dsimp only [interpFlat] at h; rwa [hc2] at h)
              exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr₂, hret, hm'⟩
            | false =>
              dsimp only at h1
              obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'⟩ :=
                zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr
                  (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs rfl))
                  hm hchk h1
                  (fun f => by have h := hne2 (f + 1); dsimp only [interpFlat] at h; rwa [hc2] at h)
              exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr₂, hret, hm'⟩
        · cases hchk
      | jump j args =>
        rename_i ts
        dsimp only [interpFlat] at h1
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => vargs₁ ha1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => vargs₂ ha2
        peel1 hchk => spec hlk; rcases spec with ⟨ts', ks⟩
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, Ty.listBeq_iff_eq] at hcond
          rcases hcond with ⟨rfl, hsub⟩
          obtain ⟨b, vs_tgt₁, vs_tgt₂, ls_tgt₁, ls_tgt₂, ls_tgt_chk, nv_f, env_f,
            hid_b, hid_b', hll1, hll2, _, henv_f, hfr_tgt, hbchk⟩ := zsFramesRel_lookup_af hfr hlk
          rw [hll1] at h1; dsimp only at h1
          cases hdec : listTyDecEq ts ts with
          | isFalse hne => exact False.elim (hne rfl)
          | isTrue heq =>
            rw [hdec] at h1; dsimp only at h1
            have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
            have henv_tgt := ZSEnvRel.pushRKinds henv_f hargs_rel
            obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'⟩ :=
              zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr_tgt henv_tgt hm hbchk h1
                (fun f => by
                  have h := hne2 (f + 1); dsimp only [interpFlat] at h
                  rw [ha2] at h; dsimp only at h; rw [hll2] at h; dsimp only at h
                  rwa [hdec] at h)
            exact ⟨f₂ + 1, r₂, m₂', by
              dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hll2]; dsimp only
              rw [hdec]; exact hr₂, hret, hm'⟩
        · cases hchk
      | ret vs' =>
        dsimp only [interpFlat] at h1
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => rets₁ ha1; cases h1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => rets₂ ha2
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          exact ⟨1, rets₂, m₂, by dsimp only [interpFlat]; rw [ha2],
            zsCheckArgSubtypes_sound hvp henv hcond.2 ha1 ha2, hm⟩
        · cases hchk
      | group bodies k =>
        dsimp only [interpFlat] at h1
        dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 hchk => frame hps; peel1 hchk => hid2 hb
        have hent := zsRelocCheckBlocksAux_entriesRel_af hps hb
        have hfr' := ZSFramesRel.cons (pushTBlocks bodies []) vs₁ vs₂ frame ls₁ ls₂
          ls_chk nv env henv hent hfr
        obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'⟩ :=
          zsRelocCheckFlatAux_anyFuel hcal hgood fuel₁ hfr' henv hm hchk h1
            (fun f => hne2 (f + 1))
        exact ⟨f₂ + 1, r₂, m₂', hr₂, hret, hm'⟩
      | roAddr _ _ | fnAddr _ _ | callTable _ _ _ _ _ | callInd _ _ _ _
      | stackalloc _ _ _ _ _ => cases hchk
      | exit _ args =>
        dsimp only [interpFlat] at h1
        cases he : evalArgs vs₁ args <;> rw [he] at h1 <;> cases h1
      | hlt => dsimp only [interpFlat] at h1; cases h1

/-- Existential-fuel function-level lock-step relocation across any `ZSGoodPair`. -/
@[expose] def ZSFnLockstepGoodAny (cfg : ZSCfg) (M : Module) (fn : Fn) (sig : ZSSig) : Prop :=
  ∀ (ρ₁ ρ₂ : Placement), ZSGoodPair cfg ρ₁ ρ₂ →
    ∀ (fuel₁ : Nat) (args₁ args₂ : Tup Val fn.as) (m₁ m₂ : Mem 64)
      (r₁ : Tup Val fn.rs) (m₁' : Mem 64),
      ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      interpFn M fuel₁ fn args₁ m₁ = .ok r₁ m₁' →
      (∀ f₂, interpFn M f₂ fn args₂ m₂ ≠ .ub) →
      ∃ fuel₂ r₂ m₂', interpFn M fuel₂ fn args₂ m₂ = .ok r₂ m₂' ∧
        ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
        ZSMemRel cfg ρ₁ ρ₂ m₁' m₂'

theorem zsFnRelocCheck_anyFuel {cfg : ZSCfg} {sigs : ZSSigLookup} {M : Module}
    (hcal : ZSCalleeSpecAny cfg sigs M) {fn : Fn} {hints : ZSBlockHints} {sig : ZSSig}
    (hchk : zsFnRelocCheck cfg sigs hints sig fn = true) :
    ZSFnLockstepGoodAny cfg M fn sig := by
  intro ρ₁ ρ₂ hg fuel₁ args₁ args₂ m₁ m₂ r₁ m₁' hargs hm h1 hne2
  dsimp only [zsFnRelocCheck, zsFuncRelocCheck, zsRelocCheckFlat] at hchk
  split at hchk
  · obtain ⟨_, haux⟩ := Option.isSome_iff_exists.mp hchk
    exact zsRelocCheckFlatAux_anyFuel hcal hg fuel₁ .nil (ZSEnvRel.init hargs) hm haux h1 hne2
  · cases hchk

/-- Return-only existential-fuel `V_mid` chaining (supports `.optPtrOff` struct slots initialized
to `0#64` as well as arbitrary existential-fuel semantic callees!). -/
theorem ZSFnLockstepGoodAny.to_validPair_mid_ret {cfg : ZSCfg} {M : Module} {fn : Fn} {sig : ZSSig}
    (hlock : ZSFnLockstepGoodAny cfg M fn sig)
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
    {fuel₁ : Nat} {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fn.rs} {m₁' : Mem 64}
    (hargs : ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    (hInitOpt : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → ∀ q r',
      sd.slotKind q = .optPtrOff r' →
      loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some 0#64 ∧
      loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some 0#64)
    (h1 : interpFn M fuel₁ fn args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fn.as) (m : Mem 64),
      ZSValidPlacement cfg ρ →
      (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
      ZSTupValRel cfg ρ₁ ρ sig.argKinds fn.as args₁ args →
      ZSMemRel cfg ρ₁ ρ m₁ m →
      ∀ f, interpFn M f fn args m ≠ .ub) :
    ∃ fuel₂ r₂ m₂',
      interpFn M fuel₂ fn args₂ m₂ = .ok r₂ m₂' ∧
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
  have hne_m : ∀ f, interpFn M f fn args_m m_m ≠ .ub :=
    hno_ub ρm args_m m_m hVm hsz_1m hargs_1m hm_1m
  have hne_2 : ∀ f, interpFn M f fn args₂ m₂ ≠ .ub :=
    hno_ub ρ₂ args₂ m₂ hvp.valid₂ hvp.sameSize hargs hm
  obtain ⟨fm, rm, mm', hrun_m, hr_1m, _⟩ :=
    hlock ρ₁ ρm hG1 fuel₁ args₁ args_m m₁ m_m r₁ m₁' hargs_1m hm_1m h1 hne_m
  obtain ⟨f₂, r₂, m₂', hrun_2, hr_m2, _⟩ :=
    hlock ρm ρ₂ hG2 fm args_m args₂ m_m m₂ rm mm' hargs_m2 hm_m2 hrun_m hne_2
  exact ⟨f₂, r₂, m₂', hrun_2,
    ZSTupValRel.trans hVm hsz_1m (List.all_eq_true.mpr hTrRet) hr_1m hr_m2⟩

/-- Full existential-fuel `V_mid` chaining (when `cfg.noOptPtrOff = true`, also returning
`ZSMemRel cfg ρ₁ ρ₂ m₁' m₂'`). -/
theorem ZSFnLockstepGoodAny.to_validPair_mid {cfg : ZSCfg} {M : Module} {fn : Fn} {sig : ZSSig}
    (hlock : ZSFnLockstepGoodAny cfg M fn sig)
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
    {fuel₁ : Nat} {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fn.rs} {m₁' : Mem 64}
    (hargs : ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn M fuel₁ fn args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fn.as) (m : Mem 64),
      ZSValidPlacement cfg ρ →
      (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
      ZSTupValRel cfg ρ₁ ρ sig.argKinds fn.as args₁ args →
      ZSMemRel cfg ρ₁ ρ m₁ m →
      ∀ f, interpFn M f fn args m ≠ .ub) :
    ∃ fuel₂ r₂ m₂',
      interpFn M fuel₂ fn args₂ m₂ = .ok r₂ m₂' ∧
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
  have hne_m : ∀ f, interpFn M f fn args_m m_m ≠ .ub :=
    hno_ub ρm args_m m_m hVm hsz_1m hargs_1m hm_1m
  have hne_2 : ∀ f, interpFn M f fn args₂ m₂ ≠ .ub :=
    hno_ub ρ₂ args₂ m₂ hvp.valid₂ hvp.sameSize hargs hm
  obtain ⟨fm, rm, mm', hrun_m, hr_1m, hm'_1m⟩ :=
    hlock ρ₁ ρm hG1 fuel₁ args₁ args_m m₁ m_m r₁ m₁' hargs_1m hm_1m h1 hne_m
  obtain ⟨f₂, r₂, m₂', hrun_2, hr_m2, hm'_m2⟩ :=
    hlock ρm ρ₂ hG2 fm args_m args₂ m_m m₂ rm mm' hargs_m2 hm_m2 hrun_m hne_2
  exact ⟨f₂, r₂, m₂', hrun_2,
    ZSTupValRel.trans hVm hsz_1m (List.all_eq_true.mpr hTrRet) hr_1m hr_m2,
    ZSMemRel.trans hVm hsz_1m hno_opt hm'_1m hm'_m2⟩

end

private theorem univNativeBinSlabIndepAnyFuel_std3_bundle : True := by
  let _ := @zsRelocCheckFlatAux_anyFuel
  let _ := @zsFnRelocCheck_anyFuel
  let _ := @ZSFnLockstepGoodAny.to_validPair_mid_ret
  let _ := @ZSFnLockstepGoodAny.to_validPair_mid
  trivial

#assert_std3 univNativeBinSlabIndepAnyFuel_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel
