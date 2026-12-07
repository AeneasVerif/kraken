/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_simplify`
(`Proofs.Search.kissat_simplify`)

Verifies `kissat_simplify_body` against `Spec.Search.simplifySpec` (`SearchPrepMem` over `39`
arrays + `M6HdrExt` + `swpSchedRegion`), using `set_option framecalc.check true` and zero
`Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Src.Search

private theorem simpFrame_set_hdr
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    {hp : BitVec 64} (h h' : FullHdr) {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hc : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆
      swpSchedRegion h ⋆ F hp h ⋆ R) m) :
    (SearchPrepMem hp h' ext vs ⋆ F hp h' ⋆ R) m := by
  have hm1 : (SearchPrepMem hp h' ext vs ⋆ (F hp h ⋆ R)) m := by
    unfold SearchPrepMem
    rw [← ArrSet.congr_hdr hc, swpSchedRegion_cfgEq hc]
    exact sep_cast hm (by ac_rfl)
  exact sep_cast (sep_mono_r (P := SearchPrepMem hp h' ext vs) (Q := F hp h ⋆ R)
    (Q' := F hp h' ⋆ R) (fun _ hx => sep_mono (fun _ hy => hF hp h h' (.of_cfgEq hc) _ hy) hx)
    hm1) (by ac_rfl)

private def SimpInv (dp : Bool) (F0 : CNF Nat) (hp : BitVec 64) (h0 h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  M6Geom hp ext ∧ CompactCfgCompat h0 h ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
    SearchSparseInv F0 h vs ∧ (dp = true → h.cur_level = 0#64) ∧ h.fuel.toNat ≤ h0.fuel.toNat

/-- Frame-parameterized WP soundness proof for `kissat_simplify`. -/
public theorem kissat_simplify_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactCfgFrame F)
    (hBack : Γ.Has "kissat_backtrack" (backtrackSpecWith F))
    (hProbe : Γ.Has "kissat_probe" (probeSpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (prepHasElimCandsSpecWith F))
    (hElim : Γ.Has "kissat_eliminate" (eliminateSpecWith F)) :
    ∀ xs m Q X, simplifySpecWith F xs m Q X → Func.wp Γ kissat_simplify_body xs m Q X := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X
    ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm0, hQ⟩
  unfold Func.wp kissat_simplify_body
  let mkPost := fun (r : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (m' : Mem 64) (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h)
      (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
      (hr : r = 0#64 ∨ r = 1#64 ∨ r = 20#64) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
      (h20 : r = 20#64 → F0.Unsat)
      (h1 : r = 1#64 → SearchSparseInv F0 h vs ∧ (dp = true → h.cur_level = 0#64))
      (hm' : (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m') =>
    hQ r h ext vs m' hm6 hc hb hl hr hfl h20 h1 hm'
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Join 1: after `if (do_probe) { ... }`
      refine wp_join0 (fun m2 => ∃ h2 ext2 vs2,
          M6Geom hp ext2 ∧ CompactCfgCompat h0 h2 ∧ SearchHdrBounds h2 ∧
            ArrLensOk h2 preprocessArrs vs2 ∧ (h2.inconsistent ≠ 0#64 → F0.Unsat) ∧
            (h2.oom = 0#64 →
              SearchSparseInv F0 h2 vs2 ∧ (dp = true → h2.cur_level = 0#64)) ∧
            h2.fuel.toNat ≤ h0.fuel.toNat ∧
            (SearchPrepMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) m2) ?_ ?_
      · intro _ m2 ⟨h2, ext2, vs2, hm62, hc2, hb2, hl2, hinc2, hoom2, hfl2, hm2⟩
        have hm2_pre := hm2
        unfold SearchPrepMem at hm2
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact mkPost 0#64 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 (.inl rfl) hfl2
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm2_pre
          · ftactic =>
              exact mkPost 0#64 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 (.inl rfl) hfl2
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm2_pre
          · ftactic =>
              obtain ⟨hsp2, hcl2⟩ := hoom2 (by assumption)
              -- Join 2: after `if (do_elim && kissat_has_elim_candidates(h)) { ... }`
              refine wp_join0 (fun m3 => ∃ h3 ext3 vs3,
                  M6Geom hp ext3 ∧ CompactCfgCompat h0 h3 ∧ SearchHdrBounds h3 ∧
                    ArrLensOk h3 preprocessArrs vs3 ∧ (h3.inconsistent ≠ 0#64 → F0.Unsat) ∧
                    (h3.oom = 0#64 →
                      SearchSparseInv F0 h3 vs3 ∧ (dp = true → h3.cur_level = 0#64)) ∧
                    h3.fuel.toNat ≤ h0.fuel.toNat ∧
                    (SearchPrepMem hp h3 ext3 vs3 ⋆ F hp h3 ⋆ R) m3) ?_ ?_
              · intro _ m3 ⟨h3, ext3, vs3, hm63, hc3, hb3, hl3, hinc3, hoom3, hfl3, hm3⟩
                have hm3_pre := hm3
                unfold SearchPrepMem at hm3
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact mkPost 20#64 h3 ext3 vs3 m3 hm63 hc3 hb3 hl3 (.inr (.inr rfl))
                        hfl3 (fun _ => hinc3 (by assumption))
                        (fun h => absurd h (by decide)) hm3_pre
                  · ftactic =>
                      exact mkPost 0#64 h3 ext3 vs3 m3 hm63 hc3 hb3 hl3 (.inl rfl) hfl3
                        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm3_pre
                  · ftactic =>
                      exact mkPost 1#64 h3 ext3 vs3 m3 hm63 hc3 hb3 hl3 (.inr (.inl rfl))
                        hfl3 (fun h => absurd h (by decide))
                        (fun _ => hoom3 (by assumption)) hm3_pre
              · intro J2 hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [vals, Arg.val]
                      apply hHasElim
                      refine ⟨h2, ext2, vs2, R, hb2, hl2, hm2_pre, fun b m_c hm_c => ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            -- Join 2a: after `if (h->cur_level > 0ULL) kissat_backtrack(h, 0ULL)`
                            refine wp_join0 (fun m2b => ∃ h2b ext2b vs2b,
                                SimpInv true F0 hp h0 h2b ext2b vs2b ∧
                                  (SearchPrepMem hp h2b ext2b vs2b ⋆ F hp h2b ⋆ R) m2b) ?_ ?_
                            · intro _ m2b ⟨h2b, ext2b, vs2b,
                                  ⟨hm62b, hc2b, hb2b, hl2b, hsp2b, hcl2b, hfl2b⟩, hm2b⟩
                              refine wp_call_of_spec _ _ ?_
                              dsimp only [vals, Arg.val]
                              apply hElim
                              refine ⟨F0, h2b, ext2b, vs2b, R, hm62b, hb2b, hl2b, hsp2b,
                                hcl2b rfl, hm2b,
                                fun re he exte vse me hm6e hce hbe hle hfle hre he20 hince he1
                                  hme => ?_⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact mkPost 20#64 he exte vse me hm6e
                                      (hc2b.trans (.of_cfgEq hce)) hbe hle (.inr (.inr rfl))
                                      (Nat.le_trans hfle hfl2b) (fun _ => he20 (by assumption))
                                      (fun h => absurd h (by decide)) hme
                                · ftactic =>
                                    have hre1 : re = 1#64 := Or.resolve_right hre (by assumption)
                                    exact ⟨he, exte, vse, hm6e, hc2b.trans (.of_cfgEq hce), hbe,
                                      hle, hince,
                                      fun hoom0 => let ⟨hspe, hcle⟩ := he1 hre1 hoom0
                                        ⟨hspe, fun _ => hcle⟩,
                                      Nat.le_trans hfle hfl2b, hme⟩
                            · intro J2a hJ2a
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_call_of_spec _ _ ?_
                                    dsimp only [vals, Arg.val]
                                    apply hBack
                                    refine ⟨F0, h2, ext2, vs2, R, Nat.zero_le _, hm62, hb2, hl2,
                                      hsp2, hm_c,
                                      fun hb' extb vsb mb hm6b hcb hbb hlb hspb hclb_nat hflb _ _
                                        hmb => ?_⟩
                                    have hclb : hb'.cur_level = 0#64 := by
                                      apply BitVec.eq_of_toNat_eq
                                      simpa using hclb_nat
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact ⟨hb', extb, vsb,
                                          ⟨hm6b, hc2.trans (.of_cfgEq hcb), hbb, hlb, hspb,
                                            fun _ => hclb, hflb ▸ hfl2⟩, hmb⟩
                                · ftactic =>
                                    have hcl2z : h2.cur_level = 0#64 := by bv_omega
                                    exact ⟨h2, ext2, vs2,
                                      ⟨hm62, hc2, hb2, hl2, hsp2, fun _ => hcl2z, hfl2⟩, hm_c⟩
                        · ftactic =>
                            exact ⟨h2, ext2, vs2, hm62, hc2, hb2, hl2,
                              hinc2, fun _ => ⟨hsp2, hcl2⟩, hfl2, hm_c⟩
                  · ftactic =>
                      exact ⟨h2, ext2, vs2, hm62, hc2, hb2, hl2,
                        hinc2, fun _ => ⟨hsp2, hcl2⟩, hfl2, hm2_pre⟩
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              -- Join 1a: after `if (h->cur_level > 0ULL) { sp = h->probing; h->probing = 1; ... }`
              refine wp_join0 (fun m1 => ∃ h1 ext1 vs1,
                  SimpInv true F0 hp h0 h1 ext1 vs1 ∧
                    (SearchPrepMem hp h1 ext1 vs1 ⋆ F hp h1 ⋆ R) m1) ?_ ?_
              · intro _ m1 ⟨h1, ext1, vs1, ⟨hm61, hc1, hb1, hl1, hsp1, hcl1, hfl1⟩, hm1⟩
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                apply hProbe
                refine ⟨F0, h1, ext1, vs1, R, hm61, hb1, hl1, hsp1, hcl1 rfl, hm1,
                  fun rp hp' extp vsp mp hm6p hcp hbp hlp hflp hrp hp20 hpinc hp1 hmp => ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact mkPost 20#64 hp' extp vsp mp hm6p (hc1.trans (.of_cfgEq hcp)) hbp
                        hlp (.inr (.inr rfl)) (Nat.le_trans hflp hfl1)
                        (fun _ => hp20 (by assumption)) (fun h => absurd h (by decide)) hmp
                  · ftactic =>
                      have hr1 : rp = 1#64 := Or.resolve_right hrp (by assumption)
                      exact ⟨hp', extp, vsp, hm6p, hc1.trans (.of_cfgEq hcp), hbp, hlp,
                        hpinc hr1,
                        fun hoomp => let ⟨hspp, hclp⟩ := hp1 hr1 hoomp; ⟨hspp, fun _ => hclp⟩,
                        Nat.le_trans hflp hfl1, hmp⟩
              · intro J1a hJ1a
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let h0p := h0.set_probing 1#64
                      have hv0p : searchView h0p = searchView h0 := rfl
                      have hb0p := searchHdrBounds_of_view hv0p hb0
                      have hl0p := arrLensOk_of_cfgEq rfl hl0
                      have hsp0p := searchSparseInv_of_view hv0p hsp0
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [vals, Arg.val]
                      apply hBack
                      refine ⟨F0, h0p, ext0, vs0, R, Nat.zero_le _, hm60, hb0p, hl0p, hsp0p,
                        simpFrame_set_hdr hF h0 h0p rfl (by framecalc),
                        fun h1 ext1 vs1 m1 hm61 hc1 hb1 hl1 hsp1 hcl1_nat hfl1 _ _ hm1 => ?_⟩
                      have hcl1 : h1.cur_level = 0#64 := by
                        apply BitVec.eq_of_toNat_eq
                        simpa using hcl1_nat
                      unfold SearchPrepMem at hm1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let h1r := h1.set_probing h0.probing
                          have hv1r : searchView h1r = searchView h1 := rfl
                          refine ⟨h1r, ext1, vs1,
                            ⟨hm61, .of_cfgEq hc1, searchHdrBounds_of_view hv1r hb1,
                              arrLensOk_of_cfgEq rfl hl1, searchSparseInv_of_view hv1r hsp1,
                              fun _ => hcl1,
                              by rw [show h1r.fuel = h1.fuel from rfl, hfl1]; exact Nat.le_refl _⟩,
                            simpFrame_set_hdr hF h1 h1r rfl (by framecalc)⟩
                  · ftactic =>
                      have hcl0 : h0.cur_level = 0#64 := by bv_omega
                      exact ⟨h0, ext0, vs0,
                        ⟨hm60, .refl h0, hb0, hl0, hsp0, fun _ => hcl0, Nat.le_refl _⟩, hm0⟩
          · ftactic =>
              exact ⟨h0, ext0, vs0, hm60, .refl h0, hb0, hl0,
                searchSparseInv_inconsistent_unsat hsp0, fun _ => ⟨hsp0, fun h => by simp_all⟩,
                Nat.le_refl _, hm0⟩

/-- WP soundness proof for `kissat_simplify` against `Spec.Search.simplifySpec`. -/
public theorem kissat_simplify_wp (Γ : Env)
    (hBack : Γ.Has "kissat_backtrack" backtrackSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec)
    (hHasElim : Γ.Has "kissat_has_elim_candidates" Spec.Eliminate.hasElimCandidatesSpec)
    (hElim : Γ.Has "kissat_eliminate" eliminateSpec) :
    ∀ xs m Q X, simplifySpec xs m Q X → Func.wp Γ kissat_simplify_body xs m Q X := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm0, hQ⟩
  have hm_e : (SearchPrepMem hp h0 ext0 vs0 ⋆ empHdrFrame hp h0 ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm0
  refine kissat_simplify_wp_framed Γ empHdrFrame empHdrFrame_ok
    (hBack.of_le (backtrackSpecWith_of_spec empHdrFrame_ok))
    (hProbe.of_le (probeSpecWith_of_spec empHdrFrame_ok))
    (hHasElim.of_le prepHasElimCandsSpecWith_of_spec)
    (hElim.of_le (eliminateSpecWith_of_spec empHdrFrame_ok))
    (hp, dp, de, ()) m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm_e, ?_⟩
  intro r h' ext' vs' m' hm6' hc' hb' hl' hr hfl h20 h1 hm'
  unfold empHdrFrame at hm'
  rw [sep_emp] at hm'
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hr hfl h20 h1 hm'

end LeanQbe.T.Examples.Kissat.Proofs.Search
