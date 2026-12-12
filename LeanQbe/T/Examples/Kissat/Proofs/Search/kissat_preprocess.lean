/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_preprocess
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.CompactCall
import LeanQbe.T.Examples.Kissat.Proofs.Search.SearchCalls
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_preprocess`
(`Proofs.Search.kissat_preprocess`)

Verifies `kissat_preprocess_body` against `Spec.Search.preprocessSpec` (`SearchPrepMem` over `39`
arrays + `M6HdrExt` + `swpSchedRegion`), using `set_option framecalc.check true` and zero
`Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Src.Search

private theorem prepFrame_set_hdr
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

@[expose] public def PrepInv (F0 : CNF Nat) (hp : BitVec 64) (h0 h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  M6Geom hp ext ∧ CompactCfgCompat h0 h ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
    SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧ h.fuel.toNat ≤ h0.fuel.toNat

private structure PrepLoopSt where
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals

public abbrev PrepPostQ (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    M6Geom hp ext' → CompactCfgCompat h0 h' → SearchHdrBounds h' →
    ArrLensOk h' preprocessArrs vs' →
    (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h0.fuel.toNat →
    (r = 20#64 → F0.Unsat) →
    (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
    (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
    (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

private theorem prepRet0 {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : PrepPostQ F F0 hp h0 R Q)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hm' : (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m') : Q (0#64, ()) m' :=
  hQ 0#64 h ext vs m' hm6 hc hb hl (.inl rfl) hfl (fun x => absurd x (by decide))
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) hm'

private theorem prepRet20 {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : PrepPostQ F F0 hp h0 R Q)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hu : F0.Unsat) (hm' : (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m') : Q (20#64, ()) m' :=
  hQ 20#64 h ext vs m' hm6 hc hb hl (.inr (.inr (.inr rfl))) hfl (fun _ => hu)
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) hm'

private theorem prepRet10 {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : PrepPostQ F F0 hp h0 R Q)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hex : h.extend_len.toNat ≤ h.extend_cap.toNat)
    (hm' : (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m') : Q (10#64, ()) m' :=
  hQ 10#64 h ext vs m' hm6 hc hb hl (.inr (.inr (.inl rfl))) hfl
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) (fun _ => hex) hm'

public noncomputable abbrev prepSweepExpr (hp iu : Val i64) (J3 : Cont []) :
    Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 512)) fun p =>
          .store (t := i64) (Arg.imm 0) (Arg.var p.fst) (.jump J3 ())) .nil)
        (fun Js =>
          .group (sig := [[]]) (fun Js_2 => Blocks.cons (fun _ =>
            .jnz (Arg.imm true)
              (.call (as := [i64]) (bs := [i64]) "kissat_sparse_collect" (Arg.var hp, ()) fun p =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 2, ())) fun p1 =>
                  .jnz (Arg.var p1.fst) (.ret (Arg.imm 20, ()))
                    (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 3, ())) fun p2 =>
                      .jnz (Arg.var p2.fst) (.jump Js.fst ())
                        (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p3 =>
                          .load i64 (Arg.var p3.fst) fun ld =>
                            .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                              fun p4 =>
                              .jnz (Arg.var p4.fst) (.jump Js.fst ())
                                (.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                                  (Arg.var hp, ()) fun p5 =>
                                  .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                    (Arg.var p5.fst, Arg.imm 1, ())) fun p6 =>
                                    .jnz (Arg.var p6.fst) (.ret (Arg.imm 20, ()))
                                      (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                        (Arg.var p5.fst, Arg.imm 2, ())) fun p7 =>
                                        .jnz (Arg.var p7.fst) (.jump Js.fst ())
                                          (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                            (Arg.var p.fst, Arg.imm 0, ())) fun p8 =>
                                            .jnz (Arg.var p8.fst)
                                              (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 152))
                                                fun p9 =>
                                                .load i64 (Arg.var p9.fst) fun ld =>
                                                  .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144))
                                                    fun q =>
                                                    .load i64 (Arg.var q.fst) fun ld1 =>
                                                      .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                                                        (Arg.var ld, Arg.var ld1, ())) fun c =>
                                                        .jnz (Arg.var c.fst) (.jump Js.fst ())
                                                          (.jump Js_2.fst ()))
                                              (.jump Js_2.fst ())))))))
              (.jump Js.fst ())) .nil)
            (fun Js_2 => .jump Js_2.fst ()))) .nil)
    (fun Js =>
      .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 512)) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst ())
              (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p =>
                .load i64 (Arg.var p.fst) fun ld =>
                  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
                    .jnz (Arg.var p.fst) (.jump Js.fst ())
                      (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var iu, Arg.imm 0, ())) fun p =>
                        .jnz (Arg.var p.fst) (.jump Js.fst ()) (.jump J3 ()))))

public noncomputable abbrev prepScaleLimitsExpr (hp : Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
    (Arg.var hp, Arg.imm 100, ()) fun p =>
    .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 976)) fun p1 =>
      .store (t := i64) (Arg.var p.fst) (Arg.var p1.fst)
        (.call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
          (Arg.var hp, Arg.imm 500, ()) fun p =>
          .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 992)) fun p1 =>
            .store (t := i64) (Arg.var p.fst) (Arg.var p1.fst) k)

public noncomputable abbrev prepPostProbeExpr (hp : Val i64) : Expr Val Cont [i64] :=
  .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1024)) fun p =>
    .load i64 (Arg.var p.fst) fun ld =>
      .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst) (.ret (Arg.imm 20, ()))
          (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p =>
            .load i64 (Arg.var p.fst) fun ld =>
              .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
                .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
                  (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 168)) fun p =>
                    .load i64 (Arg.var p.fst) fun ld =>
                      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
                        .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
                          (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1024)) fun p =>
                            .load i64 (Arg.var p.fst) fun ld =>
                              .let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                (Arg.var ld, Arg.imm 0, ())) fun p =>
                                .jnz (Arg.var p.fst) (.ret (Arg.imm 20, ()))
                                  (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p =>
                                    .load i64 (Arg.var p.fst) fun ld =>
                                      .let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                        (Arg.var ld, Arg.imm 0, ())) fun p =>
                                        .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
                                          (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 792))
                                            fun p =>
                                            .load i64 (Arg.var p.fst) fun ld =>
                                              .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                                (Arg.var ld, Arg.imm 0, ())) fun p =>
                                                .jnz (Arg.var p.fst) (.ret (Arg.imm 10, ()))
                                                  (prepScaleLimitsExpr hp
                                                    (.ret (Arg.imm 1, ()))))))))

public noncomputable abbrev prepScaleProbeTailExpr (hp : Val i64) : Expr Val Cont [i64] :=
  prepScaleLimitsExpr hp
    (.call (as := [i64, .bool]) (bs := [i64]) "kissat_probe"
      (Arg.var hp, Arg.imm true, ()) fun p =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl)
        (Arg.var p.fst, Arg.imm 20, ())) fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 20, ()))
          (prepPostProbeExpr hp))

private noncomputable abbrev prepPostCompactExpr (hp : Val i64) : Expr Val Cont [i64] :=
  .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1024)) fun p =>
    .load i64 (Arg.var p.fst) fun ld =>
      .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst) (.ret (Arg.imm 20, ()))
          (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p =>
            .load i64 (Arg.var p.fst) fun ld =>
              .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
                .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
                  (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 792)) fun p =>
                    .load i64 (Arg.var p.fst) fun ld =>
                      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
                        .jnz (Arg.var p.fst) (.ret (Arg.imm 10, ()))
                          (prepScaleProbeTailExpr hp)))

public theorem prepScaleProbeTail_wp {Γ : Env}
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactCfgFrame F)
    (hScale : Γ.Has "kissat_scale_delta_probe" (prepScaleDeltaSpecWith F))
    (hProbe : Γ.Has "kissat_probe" (probeSpecWith F))
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h4 : FullHdr} {ext4 : List (BitVec 64)}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : PrepPostQ F F0 hp h0 R Q)
    (hinv4 : PrepInv F0 hp h0 h4 ext4 vs4)
    (hm4 : (SearchPrepMem hp h4 ext4 vs4 ⋆ F hp h4 ⋆ R) m4) :
    wp Γ Q X (prepScaleProbeTailExpr hp) m4 := by
  obtain ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩ := hinv4
  let ret0 := prepRet0 hQ
  let ret20 := prepRet20 hQ
  let ret10 := prepRet10 hQ
  dsimp only [prepScaleProbeTailExpr]
  unfold SearchPrepMem at hm4
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hScale
  refine ⟨h4, ext4, vs4, R, hb4, hl4, hm4, fun d1 => ?_⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [vals, Arg.val]
      apply hScale
      have hce4d : h4.CfgEq (h4.set_probe_limit d1) := rfl
      have hv4d : searchView (h4.set_probe_limit d1) = searchView h4 := rfl
      refine ⟨h4.set_probe_limit d1, ext4, vs4, R,
        searchHdrBounds_of_view hv4d hb4, arrLensOk_of_cfgEq rfl hl4,
        prepFrame_set_hdr hF h4 (h4.set_probe_limit d1) hce4d (by framecalc),
        fun d2 => ?_⟩
      let h4p := (h4.set_probe_limit d1).set_elim_limit d2
      have hv4 : searchView h4p = searchView h4 := rfl
      have hb4p := searchHdrBounds_of_view hv4 hb4
      have hl4p := arrLensOk_of_cfgEq rfl hl4
      have hsp4p := searchSparseInv_of_view hv4 hsp4
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          apply hProbe
          refine ⟨F0, h4p, ext4, vs4, R, hm64, hb4p, hl4p, hsp4p, hcl4,
            prepFrame_set_hdr hF h4 h4p rfl (by framecalc),
            fun rp hp' extp vsp mp hm6p hcp hbp hlp hflp hrp hp20 hpinc hp1 hmp => ?_⟩
          have hc_p := hc4.trans (.of_cfgEq hcp)
          have hflp_le := Nat.le_trans hflp hfl4
          unfold SearchPrepMem at hmp
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact ret20 hp' extp vsp mp hm6p hc_p hbp hlp hflp_le
                  (hp20 (by assumption)) hmp
            · ftactic =>
                have hr1p : rp = 1#64 := Or.resolve_right hrp (by assumption)
                exact ret20 hp' extp vsp mp hm6p hc_p hbp hlp hflp_le
                  (hpinc hr1p (by assumption)) hmp
            · ftactic => exact ret0 hp' extp vsp mp hm6p hc_p hbp hlp hflp_le hmp
            · ftactic => exact ret0 hp' extp vsp mp hm6p hc_p hbp hlp hflp_le hmp
            · ftactic =>
                have hr1p : rp = 1#64 := Or.resolve_right hrp (by assumption)
                have ⟨hspp, _⟩ := hp1 hr1p (by assumption)
                obtain ⟨_, hwp⟩ := hspp
                exact ret10 hp' extp vsp mp hm6p hc_p hbp hlp hflp_le hwp.extend_len_le hmp
            · ftactic =>
                have hr1p : rp = 1#64 := Or.resolve_right hrp (by assumption)
                have ⟨hspp, hclp⟩ := hp1 hr1p (by assumption)
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                apply hScale
                refine ⟨hp', extp, vsp, R, hbp, hlp, hmp, fun e1 => ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ ?_
                    dsimp only [vals, Arg.val]
                    apply hScale
                    have hce5d : hp'.CfgEq (hp'.set_probe_limit e1) := rfl
                    have hv5d : searchView (hp'.set_probe_limit e1) = searchView hp' := rfl
                    refine ⟨hp'.set_probe_limit e1, extp, vsp, R,
                      searchHdrBounds_of_view hv5d hbp, arrLensOk_of_cfgEq rfl hlp,
                      prepFrame_set_hdr hF hp' (hp'.set_probe_limit e1) hce5d (by framecalc),
                      fun e2 => ?_⟩
                    let h5p := (hp'.set_probe_limit e1).set_elim_limit e2
                    have hv5 : searchView h5p = searchView hp' := rfl
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hQ 1#64 h5p extp vsp _ hm6p (hc_p.trans (.of_cfgEq rfl))
                          (searchHdrBounds_of_view hv5 hbp) (arrLensOk_of_cfgEq rfl hlp)
                          (.inr (.inl rfl)) hflp_le
                          (fun x => absurd x (by decide))
                          (fun _ => ⟨searchSparseInv_of_view hv5 hspp, hclp⟩)
                          (fun x => absurd x (by decide))
                          (prepFrame_set_hdr hF hp' h5p rfl (by framecalc))

private theorem prepPostCompact_wp {Γ : Env}
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactCfgFrame F)
    (hScale : Γ.Has "kissat_scale_delta_probe" (prepScaleDeltaSpecWith F))
    (hProbe : Γ.Has "kissat_probe" (probeSpecWith F))
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h4 : FullHdr} {ext4 : List (BitVec 64)}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : PrepPostQ F F0 hp h0 R Q)
    (hinv4 : PrepInv F0 hp h0 h4 ext4 vs4)
    (hm4 : (SearchPrepMem hp h4 ext4 vs4 ⋆ F hp h4 ⋆ R) m4) :
    wp Γ Q X (prepPostCompactExpr hp) m4 := by
  obtain ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩ := hinv4
  let ret0 := prepRet0 hQ
  let ret20 := prepRet20 hQ
  let ret10 := prepRet10 hQ
  dsimp only [prepPostCompactExpr]
  have hm4_pre := hm4
  unfold SearchPrepMem at hm4
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact ret20 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4 hfl4
          (searchSparseInv_inconsistent_unsat hsp4 (by assumption)) hm4
    · ftactic => exact ret0 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4 hfl4 hm4
    · ftactic =>
        obtain ⟨_, hw4⟩ := hsp4
        exact ret10 h4 ext4 vs4 m4 hm64 hc4 hb4 hl4 hfl4 hw4.extend_len_le hm4
    · ftactic =>
        exact prepScaleProbeTail_wp F hF hScale hProbe hQ
          ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩ hm4_pre

public theorem prepSweep_wp {Γ : Env}
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactCfgFrame F)
    (hSparse : Γ.Has "kissat_sparse_collect" (sparseCollectSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateSpecWith F))
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)}
    {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : PrepPostQ F F0 hp h0 R Q)
    {iu : BitVec 64} {J3 : Cont []}
    (hJ3 : ∀ m3, (∃ h3 ext3 vs3, PrepInv F0 hp h0 h3 ext3 vs3 ∧
        (SearchPrepMem hp h3 ext3 vs3 ⋆ F hp h3 ⋆ R) m3) → J3 () m3)
    (hinv2 : PrepInv F0 hp h0 h2 ext2 vs2)
    (hm2 : (SearchPrepMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) m2) :
    wp Γ Q X (prepSweepExpr hp iu J3) m2 := by
  dsimp only [prepSweepExpr]
  refine wp_join0 (fun ms => PrepInv F0 hp h0 h2 ext2 vs2 ∧
      (SearchPrepMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) ms) ?_ ?_
  · intro _ ms ⟨hinv_s, hms⟩
    refine wp_join0 (fun mb => ∃ hb_s extb vsb,
        PrepInv F0 hp h0 hb_s extb vsb ∧
          (SearchPrepMem hp hb_s extb vsb ⋆ F hp hb_s ⋆ R) mb) ?_ ?_
    · intro _ mb ⟨hb_s, extb, vsb, ⟨hm6b, hcb, hbb, hlb, hspb, hclb, hflb⟩, hmb⟩
      unfold SearchPrepMem at hmb
      sym =>
        fsteps_nogrp
        ftactic =>
          let hbf := hb_s.set_unflushed 0#64
          have hvb : searchView hbf = searchView hb_s := rfl
          refine ⟨hbf, extb, vsb,
            ⟨hm6b, hcb.trans (.of_cfgEq rfl), searchHdrBounds_of_view hvb hbb,
              arrLensOk_of_cfgEq rfl hlb, searchSparseInv_of_view hvb hspb, hclb, hflb⟩, ?_⟩
          refine prepFrame_set_hdr hF hb_s hbf rfl ?_
          framecalc
    · intro Jb hJb
      refine wp_while_state0
        (fun st : PrepLoopSt =>
          2 * st.h.cur_vars.toNat - searchAssignedLitCount (2 * st.h.cur_vars.toNat) st.vs.values)
        (fun st ma => PrepInv F0 hp h0 st.h st.ext st.vs ∧
          (SearchPrepMem hp st.h st.ext st.vs ⋆ F hp st.h ⋆ R) ma)
        (fun Jw hJw => hJw ⟨h2, ext2, vs2⟩ _ ⟨hinv_s, hms⟩)
        (fun _ ⟨ha, exta, vsa⟩ ma ⟨⟨hm6a, hca, hba, hla, hspa, hcla, hfla⟩, hma⟩ ih => ?_)
      refine wp_jnz_true rfl ?_
      refine wp_call_of_spec _ _ ?_
      dsimp only [vals, Arg.val]
      apply hSparse
      refine ⟨F0, ha, exta, vsa, R, hm6a, hba, hla, hspa, hcla, hma,
        fun r_s hs exts vss ms' hm6s hcfs hbs hls hsps hcvs hcls hfls hrs _ hvp_s h1u_s h20s _
          hms' => ?_⟩
      have hcs := hca.trans (.of_cfgEq hcfs)
      have hfls_le := hfls ▸ hfla
      unfold SearchPrepMem at hms'
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact prepRet20 hQ hs exts vss ms' hm6s hcs hbs hls hfls_le
              (h20s (by assumption)) hms'
        · ftactic => exact ⟨hs, exts, vss, ⟨hm6s, hcs, hbs, hls, hsps, hcls, hfls_le⟩, hms'⟩
        · ftactic =>
            obtain ⟨Fcs, hws⟩ := hsps
            refine wp_call_of_spec _ _ ?_
            dsimp only [vals, Arg.val]
            apply hProp
            refine ⟨F0, Fcs, hs, exts, vss, R, hm6s, hbs, hls, hws, hms',
              fun r_p hp_s extp vsp mp hm6p hcfp hbp hlp hwp hcvp hclp hflp _htep hvp_p hrp h0p h1p
                _
                hmp => ?_⟩
            have hcp := hcs.trans (.of_cfgEq hcfp)
            have hclp' := hclp.trans hcls
            have hflp_le := Nat.le_trans hflp hfls_le
            have hspp : SearchSparseInv F0 hp_s vsp := ⟨Fcs, hwp⟩
            unfold SearchPrepMem at hmp
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hconfl := (h1p (by assumption)).2.2
                  exact prepRet20 hQ hp_s extp vsp mp hm6p hcp hbp hlp hflp_le
                    (level0_unsat_of_conflict hwp hclp' hconfl) hmp
              · ftactic => exact ⟨hp_s, extp, vsp, ⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩, hmp⟩
              · ftactic => exact ⟨hp_s, extp, vsp, ⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩, hmp⟩
              · ftactic =>
                  have hr1s : r_s = 1#64 := by
                    rcases hrs with rfl | rfl | rfl | rfl
                    · exact absurd rfl (by assumption)
                    · rfl
                    · exact absurd rfl (by assumption)
                    · exact absurd rfl (by assumption)
                  obtain ⟨l_u, hl_u_lt, hv_u1, hv_u0⟩ := h1u_s hr1s
                  have hcv_p_s : hp_s.cur_vars.toNat = hs.cur_vars.toNat := by rw [hcvp]
                  have hcv_s_a : hs.cur_vars.toNat = ha.cur_vars.toNat := by rw [hcvs]
                  have hvp_s' : ∀ l < 2 * hs.cur_vars.toNat,
                      vsa.values[l]?.getD 0#8 ≠ 0#8 → vss.values[l]? = vsa.values[l]? := by
                    simpa [hcv_s_a] using hvp_s
                  have hvp_p' : ∀ l < 2 * hs.cur_vars.toNat,
                      vss.values[l]?.getD 0#8 ≠ 0#8 → vsp.values[l]? = vss.values[l]? := hvp_p
                  have hlt_s := searchAssignedLitCount_lt hvp_s' hl_u_lt hv_u0
                    (by rw [hv_u1]; decide)
                  have hle_p := searchAssignedLitCount_mono hvp_p'
                  have hcnt_le := searchAssignedLitCount_le (2 * hp_s.cur_vars.toNat) vsp.values
                  have hmeas :
                      2 * hp_s.cur_vars.toNat -
                          searchAssignedLitCount (2 * hp_s.cur_vars.toNat) vsp.values <
                        2 * ha.cur_vars.toNat -
                          searchAssignedLitCount (2 * ha.cur_vars.toNat) vsa.values := by
                    rw [hcv_p_s] at hcnt_le ⊢
                    rw [hcv_s_a] at hlt_s hle_p hcnt_le ⊢
                    omega
                  exact ih ⟨hp_s, extp, vsp⟩ mp hmeas
                    ⟨⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩, hmp⟩
  · intro Js hJs
    obtain ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ := hinv2
    unfold SearchPrepMem at hm2
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩
      · ftactic => exact ⟨⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩
      · ftactic => exact ⟨⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩
      · ftactic => exact ⟨h2, ext2, vs2, ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩

private noncomputable abbrev prepPostPropExpr (hp fv flvl : Val i64) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun Js => Blocks.cons (fun p =>
      .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 776)) fun p1 =>
        .load i64 (Arg.var p1.fst) fun ld =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.snd.fst, Arg.var ld, ())) fun p2 =>
            .jnz (Arg.var p2.fst)
              (.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun p3 =>
                  .let_ (op2 (.add i64) (Arg.var p.snd.fst) (Arg.imm 1)) fun p4 =>
                    .jump Js.fst (Arg.var p3.fst, Arg.var p4.fst, ())) .nil)
                (fun Js1 =>
                  .let_ (op2 (.mul i64) (Arg.var p.snd.fst) (Arg.imm 4)) fun p3 =>
                    .let_ (op2 (.add i64) (Arg.var flvl) (Arg.var p3.fst)) fun p4 =>
                      .load i32 (Arg.var p4.fst) fun ld =>
                        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p5 =>
                          .jnz (Arg.var p5.fst)
                            (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p6 =>
                              .let_ (op2 (.shl i64) (Arg.var p.snd.fst) (Arg.var p6.fst)) fun p7 =>
                                .let_ (op2 (.add i64) (Arg.var fv) (Arg.var p7.fst)) fun p8 =>
                                  .load i8 (Arg.var p8.fst) fun ld =>
                                    .let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun p9 =>
                                      .let_ (Op.mk (.sext 8 32) (Arg.var ld, ())) fun p10 =>
                                        .let_ (Op.mk (.sext 8 32) (Arg.var p9.fst, ())) fun p11 =>
                                          .let_ (Op.mk (.cmp .ne i32 .bool rfl)
                                            (Arg.var p10.fst, Arg.var p11.fst, ())) fun p12 =>
                                            .jnz (Arg.var p12.fst)
                                              (.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 1))
                                                fun p13 => .jump Js1.fst (Arg.var p13.fst, ()))
                                              (.jump Js1.fst (Arg.var p.fst, ())))
                            (.jump Js1.fst (Arg.var p.fst, ()))))
              (.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ =>
                  .group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ => prepPostCompactExpr hp) .nil)
                    (fun Js4 =>
                      .group (sig := [[]])
                        (fun _ => Blocks.cons (fun _ =>
                          .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 792)) fun p1 =>
                            .load i64 (Arg.var p1.fst) fun ld =>
                              .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                (Arg.var ld, Arg.imm 0, ())) fun p2 =>
                                .jnz (Arg.var p2.fst)
                                  (.call (as := [i64]) (bs := [i64]) "kissat_compact"
                                    (Arg.var hp, ()) fun p3 =>
                                    .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                      (Arg.var p3.fst, Arg.imm 20, ())) fun p4 =>
                                      .jnz (Arg.var p4.fst) (.ret (Arg.imm 20, ()))
                                        (.let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                          (Arg.var p3.fst, Arg.imm 1, ())) fun p5 =>
                                          .jnz (Arg.var p5.fst) (.ret (Arg.imm 0, ()))
                                            (.jump Js4.fst ())))
                                  (.jump Js4.fst ())) .nil)
                        (fun Js4a =>
                          .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p1 =>
                            .load i64 (Arg.var p1.fst) fun ld =>
                              .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                (Arg.var ld, Arg.imm 0, ())) fun p2 =>
                                .jnz (Arg.var p2.fst) (.jump Js4a.fst ())
                                  (.let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                    (Arg.var p.fst, Arg.imm 0, ())) fun p3 =>
                                    .jnz (Arg.var p3.fst) (.jump Js4a.fst ())
                                      (.jump Js4.fst ()))))) .nil)
                (fun J3 => prepSweepExpr hp p.fst J3.fst))) .nil)
    (fun Js => .jump Js.fst (Arg.imm 0, Arg.imm 0, ()))

private theorem prepPostProp_wp {Γ : Env}
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactCfgFrame F)
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateSpecWith F))
    (hSparse : Γ.Has "kissat_sparse_collect" (sparseCollectSpecWith F))
    (hCompact : Γ.Has "kissat_compact" (prepCompactSpecWith F))
    (hScale : Γ.Has "kissat_scale_delta_probe" (prepScaleDeltaSpecWith F))
    (hProbe : Γ.Has "kissat_probe" (probeSpecWith F))
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)}
    {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : PrepPostQ F F0 hp h0 R Q)
    (hinv2 : PrepInv F0 hp h0 h2 ext2 vs2)
    (hm2 : (SearchPrepMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) m2) :
    wp Γ Q X (prepPostPropExpr hp h2.values h2.level) m2 := by
  obtain ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ := hinv2
  have hcv2_lt := searchHdrBounds_cur_vars_lt_2p60 hb2
  have hlv2_len : vs2.level.length = h2.max_vars.toNat := hl2 .level (by decide)
  have hv2_len : vs2.values.length = 2 * h2.max_vars.toNat := hl2 .values (by decide)
  have hcv2_le := hb2.dense.cur_vars_le
  dsimp only [prepPostPropExpr]
  refine wp_while_state (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
    (fun st => h2.cur_vars.toNat - st.2.toNat)
    (fun st m' => m' = m2 ∧ st.2.toNat ≤ h2.cur_vars.toNat)
    (fun _ hJw => hJw (0#64, 0#64) m2 ⟨rfl, Nat.zero_le _⟩)
    (fun _ ⟨iu, fi⟩ m_fi ⟨hm_eq, hfi_le⟩ ih => ?_)
  subst m_fi
  dsimp only [Blocks.get] at hfi_le ⊢
  have hm2_pre := hm2
  unfold SearchPrepMem at hm2
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hfi_lt : fi.toNat < h2.cur_vars.toNat := by bv_omega
        refine wp_join_state (fun iu' : BitVec 64 => (iu', ()))
          (fun _ m' => m' = m2) ?_ ?_
        · intro _ iu' m' hm'
          subst m'
          sym =>
            fsteps_nogrp
            ftactic =>
              have hfi1 : (fi + 1#64).toNat = fi.toNat + 1 := by bv_omega
              exact ih (iu', fi + 1#64) m2 (by dsimp only; omega) ⟨rfl, by dsimp only; omega⟩
        · intro _ _
          have hm2_lv :
              (Eq (h2.At hp) ⋆ array (t := i32) h2.level vs2.level ⋆
                array (t := i8) h2.values vs2.values ⋆
                (array64 (hp - 2304#64) ext2 ⋆
                  ArrSet h2 (preprocessArrs.filter (· ∉ [.level, .values])) vs2 ⋆
                  swpSchedRegion h2 ⋆ F hp h2 ⋆ R)) m2 := by
            have hm2' := hm2
            rw [ArrSet.carve [.level, .values] (by decide) preprocessArrs_nodup (by decide)] at hm2'
            simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm2'
            framecalc using hm2'
          clear hm2 hm2_pre
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic => rfl
            · ftactic => rfl
    · ftactic =>
        refine wp_join0 (fun m3 => ∃ h3 ext3 vs3,
            PrepInv F0 hp h0 h3 ext3 vs3 ∧
              (SearchPrepMem hp h3 ext3 vs3 ⋆ F hp h3 ⋆ R) m3) ?_ ?_
        · intro _ m3 ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm3⟩
          have hm3_pre := hm3
          unfold SearchPrepMem at hm3
          refine wp_join0 (fun m4 => ∃ h4 ext4 vs4,
              PrepInv F0 hp h0 h4 ext4 vs4 ∧
                (SearchPrepMem hp h4 ext4 vs4 ⋆ F hp h4 ⋆ R) m4) ?_ ?_
          · intro _ m4 ⟨h4, ext4, vs4, hinv4, hm4⟩
            exact prepPostCompact_wp F hF hScale hProbe hQ hinv4 hm4
          · intro J4 hJ4
            refine wp_join0 (fun m' => m' = m3) ?_ ?_
            · intro _ m' hm'
              subst m'
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_call_of_spec _ _ ?_
                    dsimp only [vals, Arg.val]
                    apply hCompact
                    refine ⟨F0, h3, ext3, vs3, R, hm63, hb3, hl3, hsp3, hm3_pre,
                      fun rc hc' extc vsc mc hm6c hcc hbc hlc hrc hflc hc20 hc1 hmc => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact prepRet20 hQ hc' extc vsc mc hm6c (hc3.trans hcc) hbc hlc
                            (Nat.le_trans hflc hfl3) (hc20 (by assumption)) hmc
                      · ftactic =>
                          exact prepRet0 hQ hc' extc vsc mc hm6c (hc3.trans hcc) hbc hlc
                            (Nat.le_trans hflc hfl3) hmc
                      · ftactic =>
                          have ⟨hspc, hcl_le⟩ := hc1 (by assumption)
                          have hclc : hc'.cur_level = 0#64 := by
                            apply BitVec.eq_of_toNat_eq
                            rw [hcl3] at hcl_le
                            simpa using hcl_le
                          exact ⟨hc', extc, vsc,
                            ⟨hm6c, hc3.trans hcc, hbc, hlc, hspc, hclc,
                              Nat.le_trans hflc hfl3⟩, hmc⟩
                · ftactic =>
                    exact ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm3_pre⟩
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => rfl
                · ftactic => rfl
                · ftactic =>
                    exact ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm3_pre⟩
        · intro J3 hJ3
          exact prepSweep_wp F hF hSparse hProp hQ hJ3
            ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ hm2_pre

/-- Frame-parameterized WP soundness proof for `kissat_preprocess`. -/
public theorem kissat_preprocess_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactCfgFrame F)
    (hLucky : Γ.Has "kissat_lucky" (prepLuckySpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateSpecWith F))
    (hSparse : Γ.Has "kissat_sparse_collect" (sparseCollectSpecWith F))
    (hCompact : Γ.Has "kissat_compact" (prepCompactSpecWith F))
    (hScale : Γ.Has "kissat_scale_delta_probe" (prepScaleDeltaSpecWith F))
    (hProbe : Γ.Has "kissat_probe" (probeSpecWith F)) :
    ∀ xs m Q X, preprocessSpecWith F xs m Q X → Func.wp Γ kissat_preprocess_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm0, hQ⟩
  unfold Func.wp kissat_preprocess_body
  let ret0 := prepRet0 hQ
  let ret20 := prepRet20 hQ
  let ret10 := prepRet10 hQ
  unfold SearchPrepMem at hm0
  sym =>
    fsteps_nogrp
    · ftactic => exact ret0 h0 ext0 vs0 m hm60 (.refl h0) hb0 hl0 (Nat.le_refl _) hm0
    · ftactic => exact ret0 h0 ext0 vs0 m hm60 (.refl h0) hb0 hl0 (Nat.le_refl _) hm0
    · ftactic =>
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        apply hLucky
        refine ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm0,
          fun r1 h1 ext1 vs1 m1 hm61 hcfg1 hb1 hl1 hr1 hfl1 h20_1 h02_1 hex1 hm1 => ?_⟩
        unfold SearchPrepMem at hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hr1_eq : r1 = 20#64 := by assumption
              rw [hr1_eq]
              let h1s := h1.set_search_ticks h0.search_ticks
              have hv1 : searchView h1s = searchView h1 := rfl
              refine ret20 h1s ext1 vs1 _ hm61 (.of_cfgEq hcfg1)
                (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1) hfl1
                (h20_1 hr1_eq) (prepFrame_set_hdr hF h1 h1s rfl ?_)
              framecalc
          · ftactic =>
              have hr1_eq : r1 = 10#64 := by assumption
              rw [hr1_eq]
              let h1s := h1.set_search_ticks h0.search_ticks
              have hv1 : searchView h1s = searchView h1 := rfl
              refine ret10 h1s ext1 vs1 _ hm61 (.of_cfgEq hcfg1)
                (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1) hfl1
                (hex1 hr1_eq) (prepFrame_set_hdr hF h1 h1s rfl ?_)
              framecalc
          · ftactic =>
              have hr02 : r1 = 0#64 ∨ r1 = 2#64 := by
                rcases hr1 with rfl | rfl | rfl | rfl
                · exact .inl rfl
                · exact .inr rfl
                · exact absurd rfl (by assumption)
                · exact absurd rfl (by assumption)
              have ⟨hsp1, _⟩ := h02_1 hr02
              let h1s := h1.set_search_ticks h0.search_ticks
              have hv1 : searchView h1s = searchView h1 := rfl
              have hsp1s := searchSparseInv_of_view hv1 hsp1
              refine ret20 h1s ext1 vs1 _ hm61 (.of_cfgEq hcfg1)
                (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1) hfl1
                (searchSparseInv_inconsistent_unsat hsp1s (by assumption))
                (prepFrame_set_hdr hF h1 h1s rfl ?_)
              framecalc
          · ftactic =>
              have hr02 : r1 = 0#64 ∨ r1 = 2#64 := by
                rcases hr1 with rfl | rfl | rfl | rfl
                · exact .inl rfl
                · exact .inr rfl
                · exact absurd rfl (by assumption)
                · exact absurd rfl (by assumption)
              have ⟨hsp1, hcl1⟩ := h02_1 hr02
              let h1s := h1.set_search_ticks h0.search_ticks
              have hv1 : searchView h1s = searchView h1 := rfl
              have hb1s := searchHdrBounds_of_view hv1 hb1
              have hl1s := arrLensOk_of_cfgEq rfl hl1
              have hsp1s := searchSparseInv_of_view hv1 hsp1
              have hc1s : CompactCfgCompat h0 h1s := .of_cfgEq hcfg1
              obtain ⟨F_cur1, hw1s⟩ := hsp1s
              refine wp_call_of_spec _ _ ?_
              dsimp only [vals, Arg.val]
              apply hProp
              refine ⟨F0, F_cur1, h1s, ext1, vs1, R, hm61, hb1s, hl1s, hw1s, ?_,
                fun r2 h2 ext2 vs2 m2 hm62 hcfg2 hb2 hl2 hw2 _ hcl2 hfl2 _ _ hr2 h0_2 h1_2 _
                  hm2 => ?_⟩
              · refine prepFrame_set_hdr hF h1 h1s rfl ?_
                framecalc
              have hcl2s : h2.cur_level = 0#64 := hcl2.trans hcl1
              have hc2 : CompactCfgCompat h0 h2 := hc1s.trans (.of_cfgEq hcfg2)
              have hfl2_le : h2.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hfl2 hfl1
              have hsp2 : SearchSparseInv F0 h2 vs2 := ⟨F_cur1, hw2⟩
              have hm2_pre := hm2
              unfold SearchPrepMem at hm2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hconfl := (h1_2 (by assumption)).2.2
                    exact ret20 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 hfl2_le
                      (level0_unsat_of_conflict hw2 hcl2s hconfl) hm2_pre
                · ftactic => exact ret0 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 hfl2_le hm2_pre
                · ftactic => exact ret0 h2 ext2 vs2 m2 hm62 hc2 hb2 hl2 hfl2_le hm2_pre
                · ftactic =>
                    exact prepPostProp_wp F hF hProp hSparse hCompact hScale hProbe hQ
                      ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ hm2_pre

/-- WP soundness proof for `kissat_preprocess` against `Spec.Search.preprocessSpec`. -/
public theorem kissat_preprocess_wp (Γ : Env)
    (hLucky : Γ.Has "kissat_lucky" luckySpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hSparse : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hCompact : Γ.Has "kissat_compact" compactSpec)
    (hScale : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec) :
    ∀ xs m Q X, preprocessSpec xs m Q X → Func.wp Γ kissat_preprocess_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm0, hQ⟩
  have hm_e : (SearchPrepMem hp h0 ext0 vs0 ⋆ empHdrFrame hp h0 ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm0
  refine kissat_preprocess_wp_framed Γ empHdrFrame empHdrFrame_ok
    (hLucky.of_le (prepLuckySpecWith_of_spec empHdrFrame_ok))
    (hProp.of_le (searchPropagateSpecWith_of_spec empHdrFrame_ok))
    (hSparse.of_le (sparseCollectSpecWith_of_spec empHdrFrame_ok))
    (hCompact.of_le (prepCompactSpecWith_of_spec empHdrFrame_ok))
    (hScale.of_le prepScaleDeltaSpecWith_of_spec)
    (hProbe.of_le (probeSpecWith_of_spec empHdrFrame_ok))
    (hp, ()) m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm_e, ?_⟩
  intro r h' ext' vs' m' hm6' hc' hb' hl' hr hfl h20 h1 h10 hm'
  unfold empHdrFrame at hm'
  rw [sep_emp] at hm'
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hr hfl h20 h1 h10 hm'

end LeanQbe.T.Examples.Kissat.Proofs.Search
