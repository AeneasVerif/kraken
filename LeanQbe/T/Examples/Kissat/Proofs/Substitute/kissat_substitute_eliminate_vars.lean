/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_eliminate_vars
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_substitute_eliminate_vars`
(`Proofs.Substitute.kissat_substitute_eliminate_vars`)

Verifies `kissat_substitute_eliminate_vars_body` against `substElimVarsSpecWith F` and
`Spec.Substitute.substElimVarsSpec` (`set_option framecalc.check true`, zero `Proof.*` imports,
zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private abbrev ElimRestShrink : List ArrayFieldTag :=
  substElimArrs.filter (· ∉ ([.shrink_stk] : List ArrayFieldTag))

private abbrev ElimRestFlRepr : List ArrayFieldTag :=
  substElimArrs.filter (· ∉ ([.flags, .repr] : List ArrayFieldTag))

private theorem elim_carve_shrink {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstM6Mem hp h ext substElimArrs vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.shrink_stk vs.shrink_stk ⋆
      ArrSet h ElimRestShrink vs ⋆ array64 (hp - 2304#64) ext ⋆ F hp h ⋆ R) m := by
  have hm1 := substM6Mem_carve_sub substElimArrs_nodup (sub := [.shrink_stk])
    (by decide) (by decide) hp h ext vs (F hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  simp only [SubstM6Mem, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm1
  framecalc using hm1

private theorem elim_uncarve_shrink {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.shrink_stk vs.shrink_stk ⋆
      ArrSet h ElimRestShrink vs ⋆ array64 (hp - 2304#64) ext ⋆ F hp h ⋆ R) m) :
    (SubstM6Mem hp h ext substElimArrs vs ⋆ F hp h ⋆ R) m := by
  have hm1 : (SubstM6Mem hp h ext [.shrink_stk] vs ⋆ ArrSet h ElimRestShrink vs ⋆
      (F hp h ⋆ R)) m := by
    simp only [SubstM6Mem, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
    framecalc using hm
  have hm2 := substM6Mem_merge_sub substElimArrs_nodup (sub := [.shrink_stk])
    (by decide) (by decide) hp (h := h) (h' := h) rfl (vs := vs) (vs' := vs) hm1
  have hvs : mergeArrVals [.shrink_stk] vs vs = vs := by cases vs; rfl
  rw [hvs] at hm2; framecalc using hm2

private theorem elim_carve_fl_repr {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstM6Mem hp h ext substElimArrs vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      ArrSet h ElimRestFlRepr vs ⋆ array64 (hp - 2304#64) ext ⋆ F hp h ⋆ R) m := by
  have hm1 := substM6Mem_carve_sub substElimArrs_nodup (sub := [.flags, .repr])
    (by decide) (by decide) hp h ext vs (F hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  simp only [SubstM6Mem, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm1
  framecalc using hm1

private theorem elim_uncarve_fl_repr {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      ArrSet h ElimRestFlRepr vs ⋆ array64 (hp - 2304#64) ext ⋆ F hp h ⋆ R) m) :
    (SubstM6Mem hp h ext substElimArrs vs ⋆ F hp h ⋆ R) m := by
  have hm1 : (SubstM6Mem hp h ext [.flags, .repr] vs ⋆ ArrSet h ElimRestFlRepr vs ⋆
      (F hp h ⋆ R)) m := by
    simp only [SubstM6Mem, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
    framecalc using hm
  have hm2 := substM6Mem_merge_sub substElimArrs_nodup (sub := [.flags, .repr])
    (by decide) (by decide) hp (h := h) (h' := h) rfl (vs := vs) (vs' := vs) hm1
  have hvs : mergeArrVals [.flags, .repr] vs vs = vs := by cases vs; rfl
  rw [hvs] at hm2; framecalc using hm2

private theorem elim_arrSet_congr_repr {h : FullHdr} {vs : ArrVals} {repr' : List (BitVec 32)} :
    ArrSet h ElimRestFlRepr { vs with repr := repr' } = ArrSet h ElimRestFlRepr vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)

private structure ElimUnitsPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs0 vs : ArrVals) (ucnt k : Nat) : Prop where
  fr : SubstHdrFrame h0 h
  hb : SubstHdrBounds h
  len : ArrLensOk h substElimArrs vs
  inv : SubstCoreInvW F0 F_cur h vs
  wat : DenseWatchLargeOk h vs
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat
  alen_eq : h.arena_len = h0.arena_len
  fred_eq : h.first_reducible = h0.first_reducible
  ar_eq : vs.arena = vs0.arena
  repr_eq : vs.repr = vs0.repr
  sh_eq : vs.shrink_stk = vs0.shrink_stk
  gu_eq : vs.glue_used = vs0.glue_used
  nol_pres :
    (∀ l < 2 * h0.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs0.watch_stk
        (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l) = []) →
    ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []
  k_le : k ≤ ucnt

private structure ElimVarsPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs0 vs : ArrVals) (v : Nat) : Prop where
  fr : SubstHdrFrame h0 h
  hb : SubstHdrBounds h
  len : ArrLensOk h substElimArrs vs
  inv : SubstCoreInvW F0 F_cur h vs
  wat : DenseWatchLargeOk h vs
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat
  alen_eq : h.arena_len = h0.arena_len
  fred_eq : h.first_reducible = h0.first_reducible
  refs_eq : arenaClauseRefs vs.arena h.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  repr_ok : ReprEquiv F_cur h.cur_vars.toNat vs.repr
  gu_eq : vs.glue_used[23]? = vs0.glue_used[23]?
  nol_pres :
    (∀ l < 2 * h0.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs0.watch_stk
        (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l) = []) →
    ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []
  v_le : v ≤ h0.cur_vars.toNat

private theorem elim_core_inv_of_pres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hinv : SubstCoreInvW F0 F_cur h vs)
    (hfr : SubstHdrFrame h h')
    (hinc : h'.inconsistent = h.inconsistent) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hwv : vs'.watch_vec = vs.watch_vec) (har : vs'.arena = vs.arena)
    (hws : vs'.watch_stk = vs.watch_stk) :
    SubstCoreInvW F0 F_cur h' vs' := by
  have hw := coreWitnessInv_congr_vals hva hlv hrs htr htp hft hwv har hws hinv.witness
  exact
    { witness := coreWitnessInv_congr_hdr hfr.cur_vars hinc hal hwl hdm hcl hte hw
      cur_level_zero := hcl.trans hinv.cur_level_zero
      arena_nodup := by rw [hal, har]; exact hinv.arena_nodup
      dense_zero := hdm.trans hinv.dense_zero }

private theorem elim_wp_call {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    (P : Post bs) (hcall : Γ f as bs (vals args) m P X)
    (hcont : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (Expr.call f args k) m :=
  ⟨P, X, hcall, hcont, fun _ _ _ _ h => h⟩

private theorem elim_weaken_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hv hp1 : FullHdr} {vs0 vsv vsp1 : ArrVals} {v : Nat}
    (hpv : ElimVarsPure F0 F_cur h0 hv vs0 vsv v)
    (hfr1 : SubstHdrFrame hv hp1) (hb1 : SubstHdrBounds hp1)
    (hlen1 : ArrLensOk hp1 substElimArrs vsp1)
    (hinc1 : hp1.inconsistent = hv.inconsistent) (hal1 : hp1.arena_len = hv.arena_len)
    (hfrd1 : hp1.first_reducible = hv.first_reducible)
    (hwl1 : hp1.wlen = hv.wlen) (hdm1 : hp1.dense_mode = hv.dense_mode)
    (hcl1 : hp1.cur_level = hv.cur_level) (hte1 : hp1.trail_end = hv.trail_end)
    (hfl1 : hp1.fuel = hv.fuel) (hoom1 : hp1.oom = hv.oom)
    (hva1 : vsp1.values = vsv.values) (hlv1 : vsp1.level = vsv.level)
    (hrs1 : vsp1.reason = vsv.reason) (htr1 : vsp1.trail = vsv.trail)
    (htp1 : vsp1.trail_pos = vsv.trail_pos) (hft1 : vsp1.frame_trail = vsv.frame_trail)
    (hwv1 : vsp1.watch_vec = vsv.watch_vec) (har1 : vsp1.arena = vsv.arena)
    (hws1 : vsp1.watch_stk = vsv.watch_stk) (hrp1 : vsp1.repr = vsv.repr)
    (hgu1 : vsp1.glue_used = vsv.glue_used) :
    ElimVarsPure F0 F_cur h0 hp1 vs0 vsp1 v :=
  ⟨substHdrFrame_trans hpv.fr hfr1, hb1, hlen1,
   elim_core_inv_of_pres hpv.inv hfr1 hinc1 hal1 hwl1 hdm1 hcl1 hte1 hva1 hlv1 hrs1 htr1 htp1 hft1
     hwv1 har1 hws1,
   denseWatchLargeOk_congr hpv.wat hdm1 hfr1.cur_vars hal1 hoom1 har1 hwv1 hws1,
   by rw [hfl1]; exact hpv.fuel_le, hal1.trans hpv.alen_eq, hfrd1.trans hpv.fred_eq,
   by rw [hal1, har1]; exact hpv.refs_eq, by rw [hfr1.cur_vars, hrp1]; exact hpv.repr_ok,
   (congrArg (·[23]?) hgu1).trans hpv.gu_eq,
   fun hpre l hl => by rw [hwv1, hws1]; exact hpv.nol_pres hpre l (hfr1.cur_vars ▸ hl),
   hpv.v_le⟩

private c0_subexpr! elimMode2Sub from kissat_substitute_eliminate_vars_body at [to_jnz, jnzT]

private c0_subexpr! elimCountSub from kissat_substitute_eliminate_vars_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_call "kissat_search_propagate", callSkip, to_jnz, jnzF, to_jnz, jnzF]

private theorem elim_mode2_wp (Γ : Env) (F : SubstExtraFrame) (hF : SubstExtraFrameOk F)
    (hExtPush2 : Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith F))
    (hSetInact : Γ.Has "kissat_deactivate_variable" (deactivateVarSpecWith F))
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (_hgeom0 : M6Geom hp ext0) (hb0 : SubstHdrBounds h0) (hlen0 : ArrLensOk h0 substElimArrs vs0)
    (hinv0 : SubstCoreInvW F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (hm0 : (SubstM6Mem hp h0 ext0 substElimArrs vs0 ⋆ F hp h0 ⋆ R) m0)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubstHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substElimArrs vs' →
      SubstCoreInvW F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      h'.fuel.toNat ≤ h0.fuel.toNat → h'.arena_len = h0.arena_len →
      h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ReprEquiv F_cur h'.cur_vars.toNat vs'.repr →
      ((∀ l < 2 * h0.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs0.watch_stk
          (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l) = []) →
        ∀ l < 2 * h'.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs vs'.watch_stk
            (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext0 substElimArrs vs' ⋆ F hp h' ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (elimMode2Sub hp h0.repr h0.flags h0.cur_vars) m0 := by
  have hmx := hb0.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.dense.cur_vars_le
  have hpv0 : ElimVarsPure F0 F_cur h0 h0 vs0 vs0 0 :=
    ⟨substHdrFrame_refl h0, hb0, hlen0, hinv0, hwat0, Nat.le_refl _, rfl, rfl, rfl, hrepr0, rfl,
     fun hpre => hpre, Nat.zero_le _⟩
  unfold elimMode2Sub
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) mv => ∃ hv vsv,
      ElimVarsPure F0 F_cur h0 hv vs0 vsv v.toNat ∧
      (SubstM6Mem hp hv ext0 substElimArrs vsv ⋆ F hp hv ⋆ R) mv)
    (fun (v, ()) _ => h0.cur_vars.toNat - v.toNat) ?_ ?_
  · intro _ hJ2
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨h0, vs0, hpv0, hm0⟩
  rintro _ ⟨v, ⟨⟩⟩ mv ⟨hv, vsv, hpv, hmv⟩ hJ2
  clear hm0 hpv0
  have hmv_eq : hv.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hpv.fr.cfg
  have hfl_p : hv.flags = h0.flags := congrArg FullHdrCfg.flags hpv.fr.cfg
  have hrp_p : hv.repr = h0.repr := congrArg FullHdrCfg.repr hpv.fr.cfg
  have hfl_l : vsv.flags.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hpv.len .flags (by decide)
  have hrp_l : vsv.repr.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hpv.len .repr (by decide)
  have hmv_o := elim_carve_fl_repr hmv
  rw [hfl_p, hrp_p] at hmv_o
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hv_lt : v.toNat < h0.cur_vars.toNat := BitVec.lt_def.mp (by assumption)
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat (by omega)
        have h2v_32 : BitVec.setWidth 32 (v <<< 1#64) =
            BitVec.ofNat 32 (2 * v.toNat) := BitVec.eq_of_toNat_eq (by grind)
        have h2v1_32 : BitVec.setWidth 32 (v <<< 1#64) ^^^ 1#32 =
            BitVec.ofNat 32 (2 * v.toNat + 1) :=
          BitVec.eq_of_toNat_eq (by have := nat_two_mul_xor_one v.toNat; grind)
        have h2v_z : (BitVec.setWidth 64 (BitVec.setWidth 32 (v <<< 1#64)) *
            4#64).toNat / 4 = 2 * v.toNat := by grind
        have h2v1_z : (BitVec.setWidth 64 (BitVec.setWidth 32 (v <<< 1#64) ^^^
            1#32) * 4#64).toNat / 4 = 2 * v.toNat + 1 := by grind
        refine wp_join0
          (fun mj => ∃ h' vs', ElimVarsPure F0 F_cur h0 h' vs0 vs' v.toNat ∧
            (SubstM6Mem hp h' ext0 substElimArrs vs' ⋆ F hp h' ⋆ R) mj) ?_ ?_
        · rintro _ mj ⟨h', vs', hpv', hmj⟩
          clear hmv hmv_o hpv
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => rw [show (v + 1).toNat = v.toNat + 1 from hv1]; omega
            · ftactic =>
                exact ⟨h', vs',
                  { hpv' with
                    v_le := by change (v + 1#64).toNat ≤ _; rw [hv1]; omega },
                  hmj⟩
        intro _ hJv
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join0
                (fun mj => ∃ h' vs',
                  ElimVarsPure F0 F_cur h0 h' vs0 vs' v.toNat ∧
                  (SubstM6Mem hp h' ext0 substElimArrs vs' ⋆ F hp h' ⋆ R) mj)
                ?_ ?_
              · rintro _ mj hpost
                rw [Blocks.get_here]; dsimp only; exact hJv mj hpost
              intro _ hJr
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join0
                      (fun mj => ∃ h' vs',
                        ElimVarsPure F0 F_cur h0 h' vs0 vs' v.toNat ∧
                        (SubstM6Mem hp h' ext0 substElimArrs vs' ⋆ F hp h' ⋆ R)
                          mj) ?_ ?_
                    · rintro _ mj hpost
                      rw [Blocks.get_here]; dsimp only; exact hJr mj hpost
                    intro _ hJe
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hmv_u : (SubstMem hp hv substElimArrs vsv ⋆
                              F hp hv ⋆ (array64 (hp - 2304#64) ext0 ⋆ R)) mv :=
                            by unfold SubstM6Mem at hmv; unfold SubstMem
                               framecalc using hmv
                          refine elim_wp_call
                            (fun _ mp1 => ∃ hp1 vsp1,
                              ElimVarsPure F0 F_cur h0 hp1 vs0 vsp1 v.toNat ∧
                              (SubstMem hp hp1 substElimArrs vsp1 ⋆ F hp hp1 ⋆
                                (array64 (hp - 2304#64) ext0 ⋆ R)) mp1)
                            (hExtPush2 _ _ _ _ ?_)
                            (fun _ mp1 ⟨hp1, vsp1, hpv_p1, hm_p1⟩ => ?_)
                          · dsimp only [vals, Arg.val]
                            refine ⟨hv, vsv, array64 (hp - 2304#64) ext0 ⋆ R,
                              hpv.hb, hpv.len, hmv_u, ?_⟩
                            intro _ hp1 vsp1 mp1 hfr1 hb1 hlen1 hinc1 hal1 hfrd1 hwl1
                              hdm1 hcl1 hte1 hfl1 hoom1 hva1 hlv1 hrs1 htr1 htp1
                              hft1 hwv1 har1 hws1 hrp1 hgu1 hm1'
                            exact ⟨hp1, vsp1,
                              elim_weaken_post hpv hfr1 hb1 hlen1 hinc1 hal1 hfrd1 hwl1
                                hdm1 hcl1 hte1 hfl1 hoom1 hva1 hlv1 hrs1 htr1 htp1
                                hft1 hwv1 har1 hws1 hrp1 hgu1, hm1'⟩
                          · sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine elim_wp_call
                                  (fun _ mp2 => ∃ hp2 vsp2,
                                    ElimVarsPure F0 F_cur h0 hp2 vs0 vsp2
                                      v.toNat ∧
                                    (SubstMem hp hp2 substElimArrs vsp2 ⋆
                                      F hp hp2 ⋆
                                      (array64 (hp - 2304#64) ext0 ⋆ R)) mp2)
                                  (hExtPush2 _ _ _ _ ?_)
                                  (fun _ mp2 ⟨hp2, vsp2, hpv_p2, hm_p2⟩ => ?_)
                                · dsimp only [vals, Arg.val]
                                  refine ⟨hp1, vsp1,
                                    array64 (hp - 2304#64) ext0 ⋆ R,
                                    hpv_p1.hb, hpv_p1.len, hm_p1, ?_⟩
                                  intro _ hp2 vsp2 mp2 hfr2 hb2 hlen2 hinc2
                                    hal2 hfrd2 hwl2 hdm2 hcl2 hte2 hfl2 hoom2 hva2 hlv2
                                    hrs2 htr2 htp2 hft2 hwv2 har2 hws2 hrp2 hgu2
                                    hm2'
                                  exact ⟨hp2, vsp2,
                                    elim_weaken_post hpv_p1 hfr2 hb2 hlen2
                                      hinc2 hal2 hfrd2 hwl2 hdm2 hcl2 hte2 hfl2
                                      hoom2 hva2 hlv2 hrs2 htr2 htp2 hft2
                                      hwv2 har2 hws2 hrp2 hgu2, hm2'⟩
                                · sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine elim_wp_call
                                        (fun _ ms => ∃ hs vss,
                                          ElimVarsPure F0 F_cur h0 hs vs0 vss
                                            v.toNat ∧
                                          (SubstM6Mem hp hs ext0 substElimArrs vss
                                            ⋆ F hp hs ⋆ R) ms)
                                        (hSetInact _ _ _ _ ?_)
                                        (fun _ ms ⟨hs, vss, hpv_s, hm_s⟩ => ?_)
                                      · dsimp only [vals, Arg.val]
                                        have htrunc_v :
                                            (BitVec.setWidth 32 v).toNat =
                                              v.toNat := by grind
                                        refine ⟨hp2, vsp2,
                                          array64 (hp - 2304#64) ext0 ⋆ R,
                                          hpv_p2.hb, hpv_p2.len,
                                          by rw [htrunc_v, hpv_p2.fr.cur_vars]
                                             exact hv_lt, hm_p2, ?_⟩
                                        intro hs vss ms hfr_s hb_s hlen_s
                                          hinc_s hal_s hfrd_s hwl_s hdm_s hcl_s hte_s
                                          hfl_s hoom_s hva_s hlv_s hrs_s htr_s
                                          htp_s hft_s hwv_s har_s hws_s hrp_s
                                          hgu_s hm_s
                                        have hm_s' : (SubstM6Mem hp hs ext0
                                            substElimArrs vss ⋆ F hp hs ⋆ R) ms :=
                                          by unfold SubstMem at hm_s
                                             unfold SubstM6Mem
                                             framecalc using hm_s
                                        exact ⟨hs, vss,
                                          elim_weaken_post hpv_p2 hfr_s hb_s
                                            hlen_s hinc_s hal_s hfrd_s hwl_s hdm_s hcl_s
                                            hte_s hfl_s hoom_s hva_s hlv_s hrs_s
                                            htr_s htp_s hft_s hwv_s har_s hws_s
                                            hrp_s hgu_s, hm_s'⟩
                                      · clear hmv hmv_o hpv hpv_p1 hpv_p2 hm_p1
                                          hm_p2
                                        unfold SubstM6Mem at hm_s
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i _ hm_f
                                            let hf := hs.set_subst_cnt
                                              (hs.subst_cnt + 1#64)
                                            have hfr_sc : DenseHdrFrame hs hf :=
                                              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                               rfl⟩
                                            have hF_sc : F hp hs = F hp hf :=
                                              hF hp hs hf hfr_sc
                                            refine ⟨hf, vss,
                                              ⟨substHdrFrame_trans hpv_s.fr
                                                (substHdrFrame_of_dense hfr_sc),
                                               substHdrBounds_of_denseFrame hfr_sc
                                                { hpv_s.hb.dense with } hpv_s.hb,
                                               hpv_s.len,
                                               ⟨coreWitnessInv_congr_hdr
                                                  (h₁ := hs) (h₂ := hf) rfl rfl
                                                  rfl rfl rfl rfl rfl
                                                  hpv_s.inv.witness,
                                                hpv_s.inv.cur_level_zero,
                                                hpv_s.inv.arena_nodup,
                                                hpv_s.inv.dense_zero⟩,
                                               hpv_s.wat,
                                               hpv_s.fuel_le, hpv_s.alen_eq, hpv_s.fred_eq,
                                               hpv_s.refs_eq, hpv_s.repr_ok,
                                               hpv_s.gu_eq,
                                               fun hpre l hl =>
                                                 hpv_s.nol_pres hpre l
                                                   (hfr_sc.cur_vars ▸ hl),
                                               hpv_s.v_le⟩, ?_⟩
                                            unfold SubstM6Mem; rw [← hF_sc]
                                            have ha_eq :
                                                ArrSet hf substElimArrs vss =
                                                ArrSet hs substElimArrs vss :=
                                              ArrSet.congr_hdr rfl
                                            rw [ha_eq]; framecalc using hm_f
                      · ftactic =>
                          rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ hm2
                          have h2v_32' : BitVec.setWidth 32 (v <<< (1 : Nat)) =
                              BitVec.ofNat 32 (2 * v.toNat) := h2v_32
                          have h2v1_32' :
                              BitVec.setWidth 32 (v <<< (1 : Nat)) ^^^ 1#32 =
                              BitVec.ofNat 32 (2 * v.toNat + 1) := h2v1_32
                          have hpk1 : pk1 = vsv.repr.set (2 * v.toNat)
                              (BitVec.ofNat 32 (2 * v.toNat)) := by
                            rw [pk1_h, h2v_32', BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega)]
                          have hpk2 : pk2 = (vsv.repr.set (2 * v.toNat)
                              (BitVec.ofNat 32 (2 * v.toNat))).set
                              (2 * v.toNat + 1)
                              (BitVec.ofNat 32 (2 * v.toNat + 1)) := by
                            rw [pk2_h, hpk1, h2v1_32', BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega)]
                          subst hpk1 hpk2; clear pk1_h pk2_h hmv hmv_o
                          let vsr : ArrVals :=
                            { vsv with
                              repr := (vsv.repr.set (2 * v.toNat)
                                (BitVec.ofNat 32 (2 * v.toNat))).set
                                (2 * v.toNat + 1)
                                (BitVec.ofNat 32 (2 * v.toNat + 1)) }
                          have hlen_r : ArrLensOk hv substElimArrs vsr :=
                            fun a ha => by
                              cases a with
                              | repr =>
                                change ((vsv.repr.set _ _).set _ _).length =
                                  2 * hv.max_vars.toNat
                                rw [List.length_set, List.length_set, hrp_l,
                                  hmv_eq]
                              | _ => exact hpv.len _ ha
                          have hrepr_r :
                              ReprEquiv F_cur hv.cur_vars.toNat vsr.repr :=
                            reprEquiv_reset_pair hpv.repr_ok
                              (by rw [hpv.fr.cur_vars, hrp_l]; omega)
                              (by rw [hpv.fr.cur_vars]; exact hv_lt)
                              (by rw [hpv.fr.cur_vars]; omega)
                          refine ⟨hv, vsr,
                            ⟨hpv.fr, hpv.hb, hlen_r,
                             ⟨coreWitnessInv_congr_vals (vs₁ := vsv) (vs₂ := vsr)
                                rfl rfl rfl rfl rfl rfl rfl rfl rfl
                                hpv.inv.witness,
                              hpv.inv.cur_level_zero, hpv.inv.arena_nodup,
                              hpv.inv.dense_zero⟩,
                             hpv.wat,
                             hpv.fuel_le, hpv.alen_eq, hpv.fred_eq, hpv.refs_eq, hrepr_r,
                             hpv.gu_eq,
                             (fun hpre l hl => by
                               change Spec.Arena.arenaWatchLargePairs
                                 vsv.watch_stk (watchOff vsv.watch_vec l)
                                 (watchSize vsv.watch_vec l) = []
                               exact hpv.nol_pres hpre l hl),
                             hpv.v_le⟩, ?_⟩
                          refine elim_uncarve_fl_repr ?_
                          rw [elim_arrSet_congr_repr, hfl_p, hrp_p]
                          framecalc using hm2
                · ftactic => exact ⟨hv, vsv, hpv, hmv⟩
          · ftactic => exact ⟨hv, vsv, hpv, hmv⟩
    · ftactic =>
        exact hQ hv vsv mv hpv.fr hpv.hb hpv.len hpv.inv hpv.wat hpv.fuel_le hpv.alen_eq
          hpv.fred_eq hpv.refs_eq hpv.repr_ok hpv.nol_pres hpv.gu_eq hmv

private theorem elim_count_wp (Γ : Env) (F : SubstExtraFrame) (hF : SubstExtraFrameOk F)
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs0 vs1 : ArrVals}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hb0 : SubstHdrBounds h0)
    (hpv1 : ElimVarsPure F0 F_cur h0 h1 vs0 vs1 0)
    (hm1 : (SubstM6Mem hp h1 ext1 substElimArrs vs1 ⋆ F hp h1 ⋆ R) m1)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubstHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substElimArrs vs' →
      SubstCoreInvW F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      h'.fuel.toNat ≤ h0.fuel.toNat → h'.arena_len = h0.arena_len →
      h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ReprEquiv F_cur h'.cur_vars.toNat vs'.repr →
      ((∀ l < 2 * h0.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs0.watch_stk
          (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l) = []) →
        ∀ l < 2 * h'.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs vs'.watch_stk
            (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext1 substElimArrs vs' ⋆ F hp h' ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (elimCountSub hp h0.repr h0.flags h0.cur_vars) m1 := by
  have hmx := hb0.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.dense.cur_vars_le
  have hmv_eq : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hpv1.fr.cfg
  have hfl_p : h1.flags = h0.flags := congrArg FullHdrCfg.flags hpv1.fr.cfg
  have hrp_p : h1.repr = h0.repr := congrArg FullHdrCfg.repr hpv1.fr.cfg
  have hm1_u : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 substElimArrs vs1 ⋆ F hp h1 ⋆ R) m1 := by
    unfold SubstM6Mem at hm1; framecalc using hm1
  dsimp only [FullHdr.At] at hm1_u
  unfold elimCountSub
  refine wp_join_group (ts := [i64]) (fun (_rem, ()) mr => mr = m1)
    (fun _ ⟨rem0, ⟨⟩⟩ mr hmr => ?_) (fun _ _ => ?_)
  · subst mr; rw [Blocks.get_here]; dsimp only
    refine wp_loop_inv (ts := [i64, i64, i64])
      (fun (_rem, _eqc, v, ()) mv => ∃ vsv,
        ElimVarsPure F0 F_cur h0 h1 vs0 vsv v.toNat ∧
        (SubstM6Mem hp h1 ext1 substElimArrs vsv ⋆ F hp h1 ⋆ R) mv)
      (fun (_, _, v, ()) _ => h0.cur_vars.toNat - v.toNat) ?_ ?_
    · intro _ hJ2
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs1, hpv1, hm1⟩
    rintro _ ⟨rem, eqc, v, ⟨⟩⟩ mv ⟨vsv, hpv, hmv⟩ hJ2
    clear hm1 hm1_u hpv1
    have hfl_l : vsv.flags.length = h0.max_vars.toNat := by
      rw [← hmv_eq]; exact hpv.len .flags (by decide)
    have hrp_l : vsv.repr.length = 2 * h0.max_vars.toNat := by
      rw [← hmv_eq]; exact hpv.len .repr (by decide)
    have hmv_o := elim_carve_fl_repr hmv
    rw [hfl_p, hrp_p] at hmv_o
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hv_lt : v.toNat < h0.cur_vars.toNat := BitVec.lt_def.mp (by assumption)
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat (by omega)
          have h2v_32 : BitVec.setWidth 32 (v <<< 1#64) =
              BitVec.ofNat 32 (2 * v.toNat) := BitVec.eq_of_toNat_eq (by grind)
          have h2v1_32 : BitVec.setWidth 32 (v <<< 1#64) ^^^ 1#32 =
              BitVec.ofNat 32 (2 * v.toNat + 1) :=
            BitVec.eq_of_toNat_eq (by have := nat_two_mul_xor_one v.toNat; grind)
          have h2v_z : (BitVec.setWidth 64 (BitVec.setWidth 32 (v <<< 1#64)) *
              4#64).toNat / 4 = 2 * v.toNat := by grind
          have h2v1_z : (BitVec.setWidth 64 (BitVec.setWidth 32 (v <<< 1#64) ^^^
              1#32) * 4#64).toNat / 4 = 2 * v.toNat + 1 := by grind
          refine wp_join_group (ts := [i64, i64])
            (fun (_rem', _eqc', ()) mj => ∃ vs', ElimVarsPure F0 F_cur h0 h1 vs0 vs' v.toNat ∧
              (SubstM6Mem hp h1 ext1 substElimArrs vs' ⋆ F hp h1 ⋆ R) mj) ?_ ?_
          · rintro _ ⟨rem', eqc', ⟨⟩⟩ mj ⟨vs', hpv', hmj⟩
            clear hmv hmv_o hpv
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic => rw [show (v + 1).toNat = v.toNat + 1 from hv1]; omega
              · ftactic =>
                  exact ⟨vs',
                    { hpv' with
                      v_le := by change (v + 1#64).toNat ≤ _; rw [hv1]; omega },
                    hmj⟩
          intro _ hJv
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := [i64, i64])
                  (fun (_rem', _eqc', ()) mj => ∃ vs',
                    ElimVarsPure F0 F_cur h0 h1 vs0 vs' v.toNat ∧
                    (SubstM6Mem hp h1 ext1 substElimArrs vs' ⋆ F hp h1 ⋆ R) mj) ?_ ?_
                · rintro _ ⟨rem', eqc', ⟨⟩⟩ mj hpost
                  rw [Blocks.get_here]; dsimp only; exact hJv (rem', eqc', ()) mj hpost
                intro _ hJr
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_group (ts := [i64, i64])
                        (fun (_rem', _eqc', ()) mj => ∃ vs',
                          ElimVarsPure F0 F_cur h0 h1 vs0 vs' v.toNat ∧
                          (SubstM6Mem hp h1 ext1 substElimArrs vs' ⋆ F hp h1 ⋆ R) mj) ?_ ?_
                      · rintro _ ⟨rem', eqc', ⟨⟩⟩ mj hpost
                        rw [Blocks.get_here]; dsimp only; exact hJr (rem', eqc', ()) mj hpost
                      intro _ hJe
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨vsv, hpv, hmv⟩
                        · ftactic =>
                            rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ hm2
                            have h2v_32' : BitVec.setWidth 32 (v <<< (1 : Nat)) =
                                BitVec.ofNat 32 (2 * v.toNat) := h2v_32
                            have h2v1_32' :
                                BitVec.setWidth 32 (v <<< (1 : Nat)) ^^^ 1#32 =
                                BitVec.ofNat 32 (2 * v.toNat + 1) := h2v1_32
                            have hpk1 : pk1 = vsv.repr.set (2 * v.toNat)
                                (BitVec.ofNat 32 (2 * v.toNat)) := by
                              rw [pk1_h, h2v_32', BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega)]
                            have hpk2 : pk2 = (vsv.repr.set (2 * v.toNat)
                                (BitVec.ofNat 32 (2 * v.toNat))).set
                                (2 * v.toNat + 1)
                                (BitVec.ofNat 32 (2 * v.toNat + 1)) := by
                              rw [pk2_h, hpk1, h2v1_32', BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega)]
                            subst hpk1 hpk2; clear pk1_h pk2_h hmv hmv_o
                            let vsr : ArrVals :=
                              { vsv with
                                repr := (vsv.repr.set (2 * v.toNat)
                                  (BitVec.ofNat 32 (2 * v.toNat))).set
                                  (2 * v.toNat + 1)
                                  (BitVec.ofNat 32 (2 * v.toNat + 1)) }
                            have hlen_r : ArrLensOk h1 substElimArrs vsr :=
                              fun a ha => by
                                cases a with
                                | repr =>
                                  change ((vsv.repr.set _ _).set _ _).length =
                                    2 * h1.max_vars.toNat
                                  rw [List.length_set, List.length_set, hrp_l, hmv_eq]
                                | _ => exact hpv.len _ ha
                            have hrepr_r :
                                ReprEquiv F_cur h1.cur_vars.toNat vsr.repr :=
                              reprEquiv_reset_pair hpv.repr_ok
                                (by rw [hpv.fr.cur_vars, hrp_l]; omega)
                                (by rw [hpv.fr.cur_vars]; exact hv_lt)
                                (by rw [hpv.fr.cur_vars]; omega)
                            refine ⟨vsr,
                              ⟨hpv.fr, hpv.hb, hlen_r,
                               ⟨coreWitnessInv_congr_vals (vs₁ := vsv) (vs₂ := vsr)
                                  rfl rfl rfl rfl rfl rfl rfl rfl rfl hpv.inv.witness,
                                hpv.inv.cur_level_zero, hpv.inv.arena_nodup,
                                hpv.inv.dense_zero⟩,
                               hpv.wat, hpv.fuel_le, hpv.alen_eq, hpv.fred_eq, hpv.refs_eq, hrepr_r,
                               hpv.gu_eq,
                               (fun hpre l hl => by
                                 change Spec.Arena.arenaWatchLargePairs
                                   vsv.watch_stk (watchOff vsv.watch_vec l)
                                   (watchSize vsv.watch_vec l) = []
                                 exact hpv.nol_pres hpre l hl),
                               hpv.v_le⟩, ?_⟩
                            refine elim_uncarve_fl_repr ?_
                            rw [elim_arrSet_congr_repr, hfl_p, hrp_p]
                            framecalc using hm2
                  · ftactic => exact ⟨vsv, hpv, hmv⟩
            · ftactic => exact ⟨vsv, hpv, hmv⟩
      · ftactic =>
          clear hmv_o
          unfold SubstM6Mem at hmv
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ hm_f
              let hf := h1.set_res_sz eqc
              have hfr_rs : DenseHdrFrame h1 hf := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hF_rs : F hp h1 = F hp hf := hF hp h1 hf hfr_rs
              refine hQ hf vsv _ (substHdrFrame_trans hpv.fr (substHdrFrame_of_dense hfr_rs))
                (substHdrBounds_of_denseFrame hfr_rs { hpv.hb.dense with } hpv.hb)
                hpv.len
                ⟨coreWitnessInv_congr_hdr (h₁ := h1) (h₂ := hf) rfl rfl rfl rfl rfl rfl rfl
                  hpv.inv.witness, hpv.inv.cur_level_zero, hpv.inv.arena_nodup,
                  hpv.inv.dense_zero⟩
                hpv.wat hpv.fuel_le hpv.alen_eq hpv.fred_eq hpv.refs_eq hpv.repr_ok
                (fun hpre l hl => hpv.nol_pres hpre l (hfr_rs.cur_vars ▸ hl)) hpv.gu_eq ?_
              refine elim_uncarve_fl_repr (h := hf) ?_
              have ha_eq : ArrSet hf ElimRestFlRepr vsv = ArrSet h1 ElimRestFlRepr vsv :=
                ArrSet.congr_hdr rfl
              rw [← hF_rs, ha_eq, show hf.flags = h0.flags from hfl_p,
                show hf.repr = h0.repr from hrp_p]
              framecalc using hm_f
  · sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic => rfl

/-- Framed WP soundness proof for `kissat_substitute_eliminate_vars`. -/
public theorem kissat_substitute_eliminate_vars_wp_framed (Γ : Env) (F : SubstExtraFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop) (hExt_refl : ∀ ext, ExtRel ext ext)
    (hF : SubstExtraFrameOk F)
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substElimArrs F))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substElimArrs F ExtRel))
    (hExtPush2 : Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith F))
    (hSetInact : Γ.Has "kissat_deactivate_variable" (deactivateVarSpecWith F)) :
    ∀ args m Q X, substElimVarsSpecWith F ExtRel args m Q X →
      Func.wp Γ kissat_substitute_eliminate_vars_body args m Q X := by
  rintro ⟨hp, ucnt, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext0, vs0, R, hgeom0, hb0, hlen0, hinv0, hwat0, hrepr0, huc_cond, hm0, hQ⟩
  have hmx := hb0.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.dense.cur_vars_le
  have hm0_o := elim_carve_shrink hm0
  unfold Func.wp kissat_substitute_eliminate_vars_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hm0_o
        exact elim_mode2_wp Γ F hF hExtPush2 hSetInact hgeom0 hb0 hlen0 hinv0 hwat0 hrepr0 hm0
          (fun h' vs' m' hfr hb hlen hinv hwat hfl hal hfred hrefs hrep hnol hgu hm' =>
            hQ true h' ext0 vs' m' hgeom0 (hExt_refl ext0) hfr hb hlen hinv hwat hfl hal hfred
              hrefs hrep (fun h => by cases h) hnol hgu hm')
    · ftactic =>
        obtain ⟨huc_le, hus0⟩ := huc_cond (by assumption)
        clear hm0
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64])
              (fun (k, ()) ml => ∃ h vs,
                ElimUnitsPure F0 F_cur h0 h vs0 vs ucnt.toNat k.toNat ∧
                (SubstM6Mem hp h ext0 substElimArrs vs ⋆ F hp h ⋆ R) ml)
              (fun (k, ()) _ => ucnt.toNat - k.toNat) ?_ ?_
            · intro _ hJ1
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨h0, vs0,
                    ⟨substHdrFrame_refl h0, hb0, hlen0, hinv0, hwat0, Nat.le_refl _, rfl, rfl, rfl,
                     rfl, rfl, rfl, fun hpre => hpre, Nat.zero_le _⟩, elim_uncarve_shrink hm0_o⟩
            rintro _ ⟨k, ⟨⟩⟩ ml ⟨h, vs, hpu, hml⟩ hJ1
            clear hm0_o
            have hmv_eq : h.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hpu.fr.cfg
            have hsh_eq : h.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hpu.fr.cfg
            have hsh_l : vs.shrink_stk.length = h0.max_vars.toNat := by
              rw [← hmv_eq]; exact hpu.len .shrink_stk (by decide)
            have hml_o := elim_carve_shrink hml
            rw [hsh_eq] at hml_o
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hk_lt : k.toNat < ucnt.toNat := BitVec.lt_def.mp (by assumption)
                  have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_toNat (by omega)
                  have hk_i : (k * 4#64).toNat / 4 = k.toNat := bv64_mul4_div4 k (by omega)
                  have hlit_i : vs.shrink_stk[(k * 4#64).toNat / 4]'(by rw [hk_i]; omega) =
                      vs0.shrink_stk[k.toNat]?.getD 0#32 := by
                    rw [← hpu.sh_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
                    exact getElem_congr_idx _ _ hk_i
                  have hml_u : (SubstMem hp h substElimArrs vs ⋆ F hp h ⋆
                      (array64 (hp - 2304#64) ext0 ⋆ R)) ml := by
                    have h1 : (SubstM6Mem hp h ext0 substElimArrs vs ⋆ F hp h ⋆ R) ml := hml
                    unfold SubstM6Mem at h1; unfold SubstMem; framecalc using h1
                  refine elim_wp_call
                    (fun (ok1, ()) m1 => ∃ h1 vs1,
                      ElimUnitsPure F0 F_cur h0 h1 vs0 vs1 ucnt.toNat k.toNat ∧
                      (ok1 = false → F0.Unsat) ∧
                      (SubstM6Mem hp h1 ext0 substElimArrs vs1 ⋆ F hp h1 ⋆ R) m1)
                    (hAddUnit _ _ _ _ ?_) (fun ⟨ok1, ⟨⟩⟩ m1 ⟨h1, vs1, hpu1, hfail1, hm1⟩ => ?_)
                  · dsimp only [vals, Arg.val]
                    refine ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext0 ⋆ R,
                      hpu.hb, hpu.len, hpu.inv.witness, denseWatchLargeOk_set_oom hpu.wat,
                      hpu.inv.cur_level_zero, hpu.inv.dense_zero,
                      fun _ => by rw [hlit_i]; exact (hus0 k.toNat hk_lt).2, hml_u, ?_⟩
                    intro ok1 h1 vs1 m1 hfr1 hb1 hlen1 hw1 hwat_fn1 _ hl01 hdm1 hfl1 hal1 hfrd1 har1
                      hpres1 hfail1 hm1
                    have hinv1 : SubstCoreInvW F0 F_cur h1 vs1 :=
                      ⟨hw1, hl01, by rw [hal1, har1]; exact hpu.inv.arena_nodup, hdm1⟩
                    have hpu1 : ElimUnitsPure F0 F_cur h0 h1 vs0 vs1 ucnt.toNat k.toNat :=
                      ⟨substHdrFrame_trans hpu.fr (substHdrFrame_of_dense hfr1), hb1, hlen1, hinv1,
                       hwat_fn1 hpu.wat, by rw [hfl1]; exact hpu.fuel_le, hal1.trans hpu.alen_eq,
                       hfrd1.trans hpu.fred_eq, har1.trans hpu.ar_eq,
                       (hpres1 .repr (by decide) (by decide)).trans hpu.repr_eq,
                       (hpres1 .shrink_stk (by decide) (by decide)).trans hpu.sh_eq,
                       (hpres1 .glue_used (by decide) (by decide)).trans hpu.gu_eq,
                       (fun hpre l hl => by
                         have hws : vs1.watch_stk = vs.watch_stk :=
                           hpres1 .watch_stk (by decide) (by decide)
                         have hwv : vs1.watch_vec = vs.watch_vec :=
                           hpres1 .watch_vec (by decide) (by decide)
                         rw [hws, hwv]; exact hpu.nol_pres hpre l (hfr1.cur_vars ▸ hl)),
                       hpu.k_le⟩
                    have hlit_lt :
                        (vs.shrink_stk[(k * 4#64).toNat / 4]'(by rw [hk_i]; omega)).toNat <
                        2 * h.cur_vars.toNat := by
                      rw [hlit_i, hpu.fr.cur_vars]; exact (hus0 k.toNat hk_lt).1
                    have hm1' : (SubstM6Mem hp h1 ext0 substElimArrs vs1 ⋆ F hp h1 ⋆ R) m1 := by
                      unfold SubstMem at hm1; unfold SubstM6Mem; framecalc using hm1
                    exact ⟨h1, vs1, hpu1, fun hf => (hfail1 hlit_lt hf).1, hm1'⟩
                  · clear hml hml_o hpu
                    cases ok1
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hQ false h1 ext0 vs1 m1 hgeom0 (hExt_refl ext0)
                            hpu1.fr hpu1.hb hpu1.len hpu1.inv hpu1.wat hpu1.fuel_le hpu1.alen_eq
                            hpu1.fred_eq (by rw [hpu1.alen_eq, hpu1.ar_eq])
                            (by rw [hpu1.fr.cur_vars, hpu1.repr_eq]; exact hrepr0)
                            (fun _ => hfail1 rfl) hpu1.nol_pres
                            (congrArg (·[23]?) hpu1.gu_eq) hm1
                    · sym =>
                        fsteps_nogrp
                        · ftactic => rw [show (k + 1).toNat = k.toNat + 1 from hk1]; omega
                        · ftactic =>
                            exact ⟨h1, vs1,
                              { hpu1 with k_le := by change (k + 1#64).toNat ≤ _; rw [hk1]; omega },
                              hm1⟩
              · ftactic =>
                  clear hml_o hJ1
                  refine elim_wp_call
                    (fun (pr, ()) m1 => ∃ h1 ext1 vs1,
                      M6Geom hp ext1 ∧ ExtRel ext0 ext1 ∧
                      ElimVarsPure F0 F_cur h0 h1 vs0 vs1 0 ∧
                      (pr = 1#64 → F0.Unsat) ∧
                      (SubstM6Mem hp h1 ext1 substElimArrs vs1 ⋆ F hp h1 ⋆ R) m1)
                    (hProp _ _ _ _ ?_)
                    (fun ⟨pr, ⟨⟩⟩ m1 ⟨h1, ext1, vs1, hgeom1, hext1, hpv1, hpr1, hm1⟩ => ?_)
                  · dsimp only [vals, Arg.val]
                    refine ⟨F0, F_cur, h, ext0, vs, R, hgeom0, hpu.hb, hpu.len, hpu.inv.witness,
                      hpu.wat, hpu.inv.arena_nodup, hpu.inv.cur_level_zero, hpu.inv.dense_zero,
                      hml, ?_⟩
                    intro pr h1 ext1 vs1 m1 hgeom1 hext1 hfr1 hb1 hlen1 hw1 hwat1 hl01 hdm1 hal1
                      hfrd1 hperm1 hrp1 _ _ hgu1 hfl1 _ hpr1 hnol1 hm1
                    have hinv1 : SubstCoreInvW F0 F_cur h1 vs1 :=
                      ⟨hw1, hl01,
                       (by rw [hal1]; exact arenaPermEq_pres_nodup hperm1 hpu.inv.arena_nodup),
                       hdm1⟩
                    have hfr_tot := substHdrFrame_trans hpu.fr (substHdrFrame_of_dense hfr1)
                    have hrefs1 : arenaClauseRefs vs1.arena h1.arena_len.toNat =
                        arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                      rw [hal1, hperm1.1, hpu.alen_eq, hpu.ar_eq]
                    have hr1 : vs1.repr = vs.repr := hrp1 (by decide)
                    have hrepr1 : ReprEquiv F_cur h1.cur_vars.toNat vs1.repr := by
                      rw [hfr_tot.cur_vars, hr1, hpu.repr_eq]; exact hrepr0
                    exact ⟨h1, ext1, vs1, hgeom1, hext1,
                      ⟨hfr_tot, hb1, hlen1, hinv1, hwat1, Nat.le_trans hfl1 hpu.fuel_le,
                       hal1.trans hpu.alen_eq, hfrd1.trans hpu.fred_eq, hrefs1, hrepr1,
                       (hgu1 (by decide)).trans (congrArg (·[23]?) hpu.gu_eq),
                       (fun hpre l hl => hnol1 (hpu.nol_pres hpre) l hl), Nat.zero_le _⟩, hpr1, hm1⟩
                  · clear hml hpu
                    have hm1_o := elim_carve_fl_repr hm1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hQ false h1 ext1 vs1 m1 hgeom1 hext1 hpv1.fr hpv1.hb hpv1.len
                            hpv1.inv hpv1.wat hpv1.fuel_le hpv1.alen_eq hpv1.fred_eq hpv1.refs_eq
                            hpv1.repr_ok (fun _ => hpr1 (by assumption)) hpv1.nol_pres
                            hpv1.gu_eq hm1
                      · ftactic =>
                          have hinc_nz : h1.inconsistent ≠ 0#64 := by assumption
                          exact hQ false h1 ext1 vs1 m1 hgeom1 hext1 hpv1.fr hpv1.hb hpv1.len
                            hpv1.inv hpv1.wat hpv1.fuel_le hpv1.alen_eq hpv1.fred_eq hpv1.refs_eq
                            hpv1.repr_ok (fun _ => hpv1.inv.witness.ext_sound.2
                              (hpv1.inv.witness.inconsistent_sound hinc_nz)) hpv1.nol_pres
                            hpv1.gu_eq hm1
                      · ftactic =>
                          clear hm1_o
                          exact elim_count_wp Γ F hF hb0 hpv1 hm1
                            (fun h' vs' m' hfr hb hlen hinv hwat hfl hal hfred hrefs hrep hnol hgu
                                hm' =>
                              hQ true h' ext1 vs' m' hgeom1 hext1 hfr hb hlen hinv hwat hfl hal
                                hfred hrefs hrep (fun h => by cases h) hnol hgu hm')

/-- Canonical FrameCalc WP soundness proof for `kissat_substitute_eliminate_vars`. -/
public theorem kissat_substitute_eliminate_vars_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hProp : Γ.Has "kissat_search_propagate" Spec.PropSearch.searchPropagateSpec)
    (hExtPush2 : Γ.Has "kissat_weaken_binary" Spec.Extend.weakenBinarySpec)
    (hSetInact : Γ.Has "kissat_deactivate_variable" Spec.Backtrack.kissatDeactivateVariableSpec) :
    ∀ args m Q X, substElimVarsSpec args m Q X →
      Func.wp Γ kissat_substitute_eliminate_vars_body args m Q X := by
  rintro ⟨hp, ucnt, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext0, vs0, R, hgeom0, hb0, hlen0, hinv0, hwat0, hrepr0, huc_cond, hm0, hQ⟩
  refine kissat_substitute_eliminate_vars_wp_framed Γ substEmpFrame M6ExtW2aRel m6ExtW2aRel_refl
    substEmpFrame_ok
    (fun a m' Q' X' hs => hAddUnit a m' Q' X'
      (assignUnitSpecWith_of_spec substElimArrs_nodup assignUnit_sub_substElim a m' Q' X' hs))
    (fun a m' Q' X' hs => hProp a m' Q' X'
      (propSearchSpecWith_of_spec substElimArrs_nodup propSearch_sub_substElim (by decide)
        a m' Q' X' hs))
    (fun a m' Q' X' hs => hExtPush2 a m' Q' X' (weakenBinarySpecWith_of_spec a m' Q' X' hs))
    (fun a m' Q' X' hs => hSetInact a m' Q' X' (deactivateVarSpecWith_of_spec a m' Q' X' hs))
    (hp, ucnt, ()) m Q X
    ⟨F0, F_cur, h0, ext0, vs0, R, hgeom0, hb0, hlen0, hinv0, hwat0, hrepr0, huc_cond,
      (by dsimp only [substEmpFrame]; framecalc using hm0),
      fun ok h' ext' vs' m' hg he hfr hb hl hi hwat' hfl hal hfred href hr hok hnol hgu hm' =>
        hQ ok h' ext' vs' m' hg he hfr hb hl hi hwat' hfl hal hfred href hr hok hnol hgu
          (by dsimp only [substEmpFrame] at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
