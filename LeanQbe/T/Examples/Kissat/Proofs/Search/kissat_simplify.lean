/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.CompactCall
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_simplify`
(`Proofs.Search.kissat_simplify`)

Verifies `kissat_simplify_body` against `Spec.Search.simplifySpec` (`SearchPrepMem` over `39`
arrays + `M6HdrExt`), using `set_option framecalc.check true` and zero `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Src.Search

private def SimpInv (F0 : CNF Nat) (hp : BitVec 64) (h0 h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  M6Geom hp ext ∧ CompactCfgCompat h0 h ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
    SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧ h.fuel.toNat ≤ h0.fuel.toNat

/-- Frame-parameterized WP soundness proof for `kissat_simplify`. -/
public theorem kissat_simplify_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hBack : Γ.Has "kissat_backtrack" (backtrackSpecWith F))
    (hProbe : Γ.Has "kissat_probe" (probeSpecWith F))
    (hElim : Γ.Has "kissat_eliminate" (eliminateSpecWith F))
    (hCompacting : Γ.Has "kissat_compacting" (prepCompactNeededSpecWith F))
    (hCompact : Γ.Has "kissat_compact" (prepCompactSpecWith F)) :
    ∀ xs m Q X, simplifySpecWith F xs m Q X → Func.wp Γ kissat_simplify_body xs m Q X := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X
    ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm0, hQ⟩
  unfold Func.wp kissat_simplify_body
  let mkPost := fun (r : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (m' : Mem 64) (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h)
      (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
      (hr : r = 0#64 ∨ r = 1#64 ∨ r = 20#64) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
      (h20 : r = 20#64 → F0.Unsat) (h1 : r = 1#64 → SearchSparseInv F0 h vs ∧ h.cur_level = 0#64)
      (hm' : (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m') =>
    hQ r h ext vs m' hm6 hc hb hl hr hfl h20 h1 hm'
  unfold SearchPrepMem at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Join 1: after `if (h->cur_level > 0ULL) { kissat_backtrack(h, 0ULL); }`
      refine wp_join0 (fun m1 => ∃ h1 ext1 vs1,
          SimpInv F0 hp h0 h1 ext1 vs1 ∧ (SearchPrepMem hp h1 ext1 vs1 ⋆ F hp h1 ⋆ R) m1) ?_ ?_
      · intro _ m1 ⟨h1, ext1, vs1, ⟨hm61, hc1, hb1, hl1, hsp1, hcl1, hfl1⟩, hm1⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            -- Join 2: after `if (do_probe && kissat_probe(h, false) == 20ULL)`
            refine wp_join0 (fun m2 => ∃ h2 ext2 vs2,
                SimpInv F0 hp h0 h2 ext2 vs2 ∧
                  (SearchPrepMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) m2) ?_ ?_
            · intro _ m2 ⟨h2, ext2, vs2, ⟨hm62, hc2, hb2, hl2, hsp2, hcl2, hfl2⟩, hm2⟩
              unfold SearchPrepMem at hm2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact mkPost 0#64 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 (.inl rfl) hfl2
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm2
                · ftactic =>
                    exact mkPost 0#64 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 (.inl rfl) hfl2
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm2
                · ftactic =>
                    -- Join 3: after `if (do_elim && kissat_eliminate(h, false) == 20ULL)`
                    refine wp_join0 (fun m3 => ∃ h3 ext3 vs3,
                        SimpInv F0 hp h0 h3 ext3 vs3 ∧
                          (SearchPrepMem hp h3 ext3 vs3 ⋆ F hp h3 ⋆ R) m3) ?_ ?_
                    · intro _ m3 ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm3⟩
                      unfold SearchPrepMem at hm3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact mkPost 20#64 h3 ext3 vs3 m3 hm63 hc3 hb3 hl3 (.inr (.inr rfl))
                              hfl3 (fun _ =>
                                searchSparseInv_inconsistent_unsat hsp3 (by assumption))
                              (fun h => absurd h (by decide)) hm3
                        · ftactic =>
                            exact mkPost 0#64 h3 ext3 vs3 m3 hm63 hc3 hb3 hl3 (.inl rfl) hfl3
                              (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm3
                        · ftactic =>
                            -- Join 4: after `if (kissat_compacting(h)) { ... }`
                            refine wp_join0 (fun m4 => ∃ h4 ext4 vs4,
                                SimpInv F0 hp h0 h4 ext4 vs4 ∧
                                  (SearchPrepMem hp h4 ext4 vs4 ⋆ F hp h4 ⋆ R) m4) ?_ ?_
                            · intro _ m4 ⟨h4, ext4, vs4,
                                  ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩, hm4⟩
                              unfold SearchPrepMem at hm4
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact mkPost 20#64 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4
                                      (.inr (.inr rfl)) hfl4
                                      (fun _ => searchSparseInv_inconsistent_unsat hsp4
                                        (by assumption))
                                      (fun h => absurd h (by decide)) hm4
                                · ftactic =>
                                    exact mkPost 0#64 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4 (.inl rfl)
                                      hfl4 (fun h => absurd h (by decide))
                                      (fun h => absurd h (by decide)) hm4
                                · ftactic =>
                                    exact mkPost 1#64 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4
                                      (.inr (.inl rfl)) hfl4 (fun h => absurd h (by decide))
                                      (fun _ => ⟨hsp4, hcl4⟩) hm4
                            · intro J4 hJ4
                              c0_hcall hCompacting
                              refine ⟨h3, ext3, vs3, R, hb3, hl3, hm3, fun b m_c hm_c => ?_⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    c0_hcall hCompact
                                    refine ⟨F0, h3, ext3, vs3, R, hm63, hb3, hl3, hsp3, hm_c,
                                      fun rc hc' extc vsc mc hm6c hcc hbc hlc hrc hflc hc20 hc1
                                        hmc => ?_⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact mkPost 20#64 hc' extc vsc mc hm6c (hc3.trans hcc)
                                            hbc hlc (.inr (.inr rfl)) (Nat.le_trans hflc hfl3)
                                            (fun _ => hc20 (by assumption))
                                            (fun h => absurd h (by decide)) hmc
                                      · ftactic =>
                                          exact mkPost 0#64 hc' extc vsc mc hm6c (hc3.trans hcc)
                                            hbc hlc (.inl rfl) (Nat.le_trans hflc hfl3)
                                            (fun h => absurd h (by decide))
                                            (fun h => absurd h (by decide)) hmc
                                      · ftactic =>
                                          have hc1eq : rc = 1#64 := by assumption
                                          have ⟨hspc, hclc⟩ := hc1 hc1eq
                                          exact ⟨hc', extc, vsc,
                                            ⟨hm6c, hc3.trans hcc, hbc, hlc, hspc, hclc,
                                              Nat.le_trans hflc hfl3⟩, hmc⟩
                                · ftactic =>
                                    exact ⟨h3, ext3, vs3,
                                      ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm_c⟩
                    · intro J3 hJ3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            c0_hcall hElim
                            refine ⟨F0, h2, ext2, vs2, R, hm62, hb2, hl2, hsp2, hcl2, hm2,
                              fun re he exte vse me hm6e hce hbe hle hspe hcle hfle hre he20
                                hme => ?_⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact mkPost 20#64 he exte vse me hm6e
                                    (hc2.trans (.of_cfgEq hce)) hbe hle (.inr (.inr rfl))
                                    (Nat.le_trans hfle hfl2) (fun _ => he20 (by assumption))
                                    (fun h => absurd h (by decide)) hme
                              · ftactic =>
                                  exact ⟨he, exte, vse,
                                    ⟨hm6e, hc2.trans (.of_cfgEq hce), hbe, hle, hspe, hcle,
                                      Nat.le_trans hfle hfl2⟩, hme⟩
                        · ftactic =>
                            exact ⟨h2, ext2, vs2, ⟨hm62, hc2, hb2, hl2, hsp2, hcl2, hfl2⟩, hm2⟩
            · intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    c0_hcall hProbe
                    refine ⟨F0, h1, ext1, vs1, R, hm61, hb1, hl1, hsp1, hcl1, hm1,
                      fun rp hp' extp vsp mp hm6p hcp hbp hlp hflp hrp hp20 hp1 hmp => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact mkPost 20#64 hp' extp vsp mp hm6p (hc1.trans (.of_cfgEq hcp)) hbp
                            hlp (.inr (.inr rfl)) (Nat.le_trans hflp hfl1)
                            (fun _ => hp20 (by assumption)) (fun h => absurd h (by decide)) hmp
                      · ftactic =>
                          have hr1 : rp = 1#64 := Or.resolve_right hrp (by assumption)
                          have ⟨hspp, hclp⟩ := hp1 hr1
                          exact ⟨hp', extp, vsp,
                            ⟨hm6p, hc1.trans (.of_cfgEq hcp), hbp, hlp, hspp, hclp,
                              Nat.le_trans hflp hfl1⟩, hmp⟩
                · ftactic =>
                    exact ⟨h1, ext1, vs1, ⟨hm61, hc1, hb1, hl1, hsp1, hcl1, hfl1⟩, hm1⟩
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              c0_hcall hBack
              refine ⟨F0, h0, ext0, vs0, R, Nat.zero_le _, hm60, hb0, hl0, hsp0, hm0,
                fun h1 ext1 vs1 m1 hm61 hc1 hb1 hl1 hsp1 hcl1_nat hfl1 _ _ hm1 => ?_⟩
              have hcl1 : h1.cur_level = 0#64 := by
                apply BitVec.eq_of_toNat_eq
                simpa using hcl1_nat
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨h1, ext1, vs1,
                    ⟨hm61, .of_cfgEq hc1, hb1, hl1, hsp1, hcl1,
                      by rw [hfl1]; exact Nat.le_refl _⟩, hm1⟩
          · ftactic =>
              have hcl0 : h0.cur_level = 0#64 := by bv_omega
              exact ⟨h0, ext0, vs0,
                ⟨hm60, .refl h0, hb0, hl0, hsp0, hcl0, Nat.le_refl _⟩, hm0⟩

/-- WP soundness proof for `kissat_simplify` against `Spec.Search.simplifySpec`. -/
public theorem kissat_simplify_wp (Γ : Env)
    (hBack : Γ.Has "kissat_backtrack" backtrackSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec)
    (hElim : Γ.Has "kissat_eliminate" eliminateSpec)
    (hCompacting : Γ.Has "kissat_compacting" compactNeededSpec)
    (hCompact : Γ.Has "kissat_compact" compactSpec) :
    ∀ xs m Q X, simplifySpec xs m Q X → Func.wp Γ kissat_simplify_body xs m Q X := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm0, hQ⟩
  have hm_e : (SearchPrepMem hp h0 ext0 vs0 ⋆ empHdrFrame hp h0 ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm0
  refine kissat_simplify_wp_framed Γ empHdrFrame
    (hBack.of_le (backtrackSpecWith_of_spec empHdrFrame_ok))
    (hProbe.of_le (probeSpecWith_of_spec empHdrFrame_ok))
    (hElim.of_le (eliminateSpecWith_of_spec empHdrFrame_ok))
    (hCompacting.of_le prepCompactNeededSpecWith_of_spec)
    (hCompact.of_le (prepCompactSpecWith_of_spec empHdrFrame_ok))
    (hp, dp, de, ()) m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm_e, ?_⟩
  intro r h' ext' vs' m' hm6' hc' hb' hl' hr hfl h20 h1 hm'
  unfold empHdrFrame at hm'
  rw [sep_emp] at hm'
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hr hfl h20 h1 hm'

end LeanQbe.T.Examples.Kissat.Proofs.Search