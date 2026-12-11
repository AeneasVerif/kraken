/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArHelpers
import LeanQbe.T.Examples.Kissat.Src.Substitute
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Factored Inner-Loop WP Proofs for `kissat_substitute_clauses`
(`Proofs.Substitute.RewriteArLoops`)

Extracts the `chg = true` clause-rewrite sub-ASTs directly from `kissat_substitute_clauses_body` via
`c0_subexpr!` and proves `ra_rewrite_clause` using `StateLens` (`c0_arr_set_lens!`), `LoopTactic`,
`normIdx`/`foldPk`, and `c0_grind` (`set_option framecalc.check true`, zero `Proof.*` imports,
zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 1. Sub-AST Extraction, `StateLens` Workspace & Call Helper -/

public abbrev raOp1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t) : Op Val [u] :=
  { sig := [t], code := c, args := (a, ()) }

public abbrev raOp2 {t u : Ty} (c : OpCode [t, t] [u]) (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

c0_arr_set_lens!

c0_subexpr! computable raRewriteSub from kissat_substitute_clauses_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzT, to_call, callSkip,
   to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0]

private c0_subexpr! raPostClearSub from raRewriteSub at
  [body 0, group, body 0, to_jnz, jnzF]

private c0_subexpr! raGarbBodySub from raPostClearSub at
  [entry, group, body 0]

private c0_subexpr! raMarkOrigSub from raGarbBodySub at
  [entry]

private c0_subexpr! raGarbCntSub from raGarbBodySub at
  [body 0, to_group, entry]

/-- AST for the `chg = true` clause-rewrite body (Loop 2 value/dedup/taut + Loop 3 + post-clear). -/
public abbrev raRewriteAst (J : Cont [i64, i64])
    (hp ar_ptr rp_ptr lm_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv ustk_ptr tmk_ptr
      p un ucap : BitVec 64)
    (hdr sz : BitVec 32) (np : BitVec 64) (saved : Bool) : Expr Val Cont [.bool] :=
  raRewriteSub hp ar_ptr rp_ptr vals_ptr fl_ptr lvl_ptr cv orig_ptr lm_ptr ustk_ptr ucap tmk_ptr
    (J, ()) un p hdr sz np saved

private abbrev raLens (h0 : FullHdr) :=
  arrSetLens h0 substClausesArrs substClausesArrs_nodup

private def RaWsMem (F : SubstExtraFrame) (hp : BitVec 64) (h0 h_out h1 : FullHdr)
    (vs1 : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ Ws.At (raLens h0).toStateLens vs1 ⋆ F hp h_out ⋆ R

private theorem ra_scanMem0_to_ws {F : SubstExtraFrame} {hp : BitVec 64}
    {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    RaWsMem F hp h0 h_out h1 vs R m := by
  unfold RaWsMem; rw [wsAt_eq_arrSet]
  rw [ArrSet.carve (as := substClausesArrs) raScanArrs (by decide) substClausesArrs_nodup
    (by decide)]
  unfold RaScanMem0 at hm; rw [ArrSet.congr_hdr hfr0.cfg.symm] at hm
  simpa only [raScanArrs, raScanRest, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    sep_assoc] using hm

local macro "ra_focus " t:term " at " h:ident : tactic =>
  `(tactic| (unfold RaWsMem at $h:ident; dsimp only [FullHdr.At] at $h:ident;
             focus_slice $t at $h:ident; dsimp only [ArrVals.get] at $h:ident))

local macro "ra_unfocus " "at " h:ident : tactic =>
  `(tactic| (try fold_pk at $h:ident; try fold_pk at $h:ident;
             try fold_pk at $h:ident; try fold_pk at $h:ident;
             unfocus_slice at $h:ident;
             dsimp only [SetLens.set, ArrVals.set, id] at $h:ident))

private theorem ra_ws_to_substMem {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h0 h_out h1 : FullHdr}
    (hfr0 : DenseHdrFrame h0 h_out) (hfr1 : DenseHdrFrame h_out h1)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RaWsMem F hp h0 h_out h1 vs R m) :
    (SubstMem hp h1 substClausesArrs vs ⋆ F hp h1 ⋆ R) m := by
  unfold RaWsMem at hm
  rw [wsAt_eq_arrSet, ArrSet.congr_hdr (DenseHdrFrame.trans hfr0 hfr1).cfg,
    hF hp h_out h1 hfr1] at hm
  unfold SubstMem; simpa only [sep_assoc] using hm

private theorem ra_wp_call' {Γ : Env} {rs ps rets : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) ps} {k : Tup Val rets → Expr Val Cont rs}
    {m : Mem 64} {S : Spec ps rets}
    (hf : Γ.Has f S) (hcall : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hf (vals args) m _ X hcall,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem ra_set_num_irred_self (h : FullHdr) : h.set_num_irred h.num_irred = h := by
  cases h; rfl

private theorem ra_set_num_redundant_self (h : FullHdr) :
    h.set_num_redundant h.num_redundant = h := by
  cases h; rfl

/-! ## 2. Garbage / Unit / Binary Post-Clear Branch (`ra_garb_cnt` & `ra_garb_body`) -/

private theorem ra_garb_cnt {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp p un : BitVec 64} {hdr sz : BitVec 32}
    {nsz : Nat} {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals}
    {R : Mem 64 → Prop} {m_ag : Mem 64} {Js_cnt : Cont []}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hclr : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz nsz)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_out : ∀ i, i < p.toNat + 3 ∨ p.toNat + 3 + sz.toNat ≤ i →
      vs3.arena[i]? = vs_out.arena[i]?)
    (hm_ag : RaWsMem F hp h0 h_out
      (h_out.set_arena_garbage (h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz))
      { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 524288#32) } R m_ag)
    (hJcnt : ∀ m' : Mem 64,
      (∃ nr4 ni4,
        let h4 := ((h_out.set_arena_garbage
          (h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz)).set_num_redundant
            nr4).set_num_irred ni4
        let vs4 := { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 524288#32) }
        RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un.toNat ∧
        RaWsMem F hp h0 h_out h4 vs4 R m') →
      Js_cnt () m') :
    wp Γ Q X (raGarbCntSub hp hdr (Js_cnt, ())) m_ag := by
  let ag4 : BitVec 64 := h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz
  let h_ag : FullHdr := h_out.set_arena_garbage ag4
  let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 524288#32) }
  change RaWsMem F hp h0 h_out h_ag vs4 R m_ag at hm_ag
  unfold RaWsMem at hm_ag; dsimp only [FullHdr.At] at hm_ag
  sym =>
    fsteps_nogrp
    · fjoin0! (fun mr => ∃ nr4, RaWsMem F hp h0 h_out (h_ag.set_num_redundant nr4) vs4 R mr)
      · ftactic =>
          rename_i mr nr4 hmr
          obtain ⟨_, _, hd4⟩ := ra_garb_step (nr4 := nr4) (ni4 := h_out.num_irred)
            ho hp_ref hsz_eq hhdr_eq hclr hlm3_zero har3_out
          refine ⟨nr4, h_out.num_irred, hd4, ?_⟩
          have h_eq : ((h_out.set_arena_garbage ag4).set_num_redundant nr4).set_num_irred
              h_out.num_irred = h_ag.set_num_redundant nr4 :=
            ra_set_num_irred_self (h_ag.set_num_redundant nr4)
          change RaWsMem F hp h0 h_out _ vs4 R mr; rwa [h_eq]
      · fsteps_nogrp
        · ftactic =>
            rename_i mr hm_r
            exact ⟨h_ag.num_redundant - 1#64, by unfold RaWsMem; framecalc using hm_r⟩
        · ftactic =>
            refine ⟨h_ag.num_redundant, ?_⟩
            rw [ra_set_num_redundant_self]; unfold RaWsMem; framecalc using hm_ag
    · fjoin0! (fun mi => ∃ ni4, RaWsMem F hp h0 h_out (h_ag.set_num_irred ni4) vs4 R mi)
      · ftactic =>
          rename_i mi ni4 hmi
          obtain ⟨_, _, hd4⟩ := ra_garb_step (nr4 := h_out.num_redundant) (ni4 := ni4)
            ho hp_ref hsz_eq hhdr_eq hclr hlm3_zero har3_out
          refine ⟨h_out.num_redundant, ni4, hd4, ?_⟩
          have h_eq : ((h_out.set_arena_garbage ag4).set_num_redundant
              h_out.num_redundant).set_num_irred ni4 = h_ag.set_num_irred ni4 := by
            rw [show h_out.num_redundant = h_ag.num_redundant from rfl, ra_set_num_redundant_self]
          change RaWsMem F hp h0 h_out _ vs4 R mi; rwa [h_eq]
      · fsteps_nogrp
        · ftactic =>
            rename_i mi hm_i
            exact ⟨h_ag.num_irred - 1#64, by unfold RaWsMem; framecalc using hm_i⟩
        · ftactic =>
            refine ⟨h_ag.num_irred, ?_⟩
            rw [ra_set_num_irred_self]; unfold RaWsMem; framecalc using hm_ag

private theorem ra_mark_orig_wp {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp p : BitVec 64} {hdr sz : BitVec 32} {saved : Bool}
    {h0 h_out : FullHdr} {vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Jm : Cont []}
    (hfr0 : DenseHdrFrame h0 h_out) (hb : SubstHdrBounds h_out)
    (hlen3 : ArrLensOk h_out substClausesArrs vs3)
    (hp_blk : p.toNat + 3 + sz.toNat ≤ vs3.arena.length)
    (hsaved : saved = true → sz.toNat ≤ vs3.scratch_buf.length)
    (hm3 : RaWsMem F hp h0 h_out h_out vs3 R m3)
    (hJm : ∀ fl' m', fl'.length = vs3.flags.length →
      RaWsMem F hp h0 h_out h_out { vs3 with flags := fl' } R m' → Jm () m') :
    wp Γ Q X (raMarkOrigSub h0.arena h0.values h0.flags h0.level h0.cur_vars h0.scratch_buf
      p hdr sz saved (Jm, ())) m3 := by
  have hcv_out : h_out.cur_vars = h0.cur_vars := hfr0.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv_out, ← hmv_out]; exact hb.dense.cur_vars_le
  have _hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv_out ▸ hb.dense.max_vars_lt
  have hac0 : h_out.arena_cap.toNat < 2 * dimacsBound := hb.dense.arena_cap_lt
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hlen3 .arena (by decide)
  have hval3 : vs3.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_out]; exact hlen3 .values (by decide)
  have hlvl3 : vs3.level.length = h0.max_vars.toNat := by
    rw [← hmv_out]; exact hlen3 .level (by decide)
  have hfl3 : vs3.flags.length = h0.max_vars.toNat := by
    rw [← hmv_out]; exact hlen3 .flags (by decide)
  unfold dimacsBound at _hmx0 hac0
  sym =>
    fsteps_nogrp
    · ftactic =>
        floop_inv (fun (oi, ()) mM => ∃ flM, oi.toNat ≤ sz.toNat ∧ flM.length = vs3.flags.length ∧
          RaWsMem F hp h0 h_out h_out { vs3 with flags := flM } R mM)
          (fun (oi, ()) _ => sz.toNat - oi.toNat)
        · sym =>
            fsteps_nogrp
            ftactic => exact ⟨vs3.flags, Nat.zero_le _, rfl, by cases vs3; exact hm3⟩
        · rename_i mM hMLoop flM hoi_le hflM hmM
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hoi_lt : oi.toNat < sz.toNat := by assumption
                have hoi1 : (oi + 1).toNat = oi.toNat + 1 :=
                  ra_bv32_add1_toNat (by have := sz.isLt; omega)
                fjoin! (fun (ol, ()) m_ol => m_ol = mM)
                · rename_i m_ol rfl
                  sym =>
                    fsteps_nogrp
                    fjoin0! (fun mJ => ∃ flJ, flJ.length = vs3.flags.length ∧
                      RaWsMem F hp h0 h_out h_out { vs3 with flags := flJ } R mJ)
                    · ftactic =>
                        rename_i mJ flJ hflJ hmJ
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hoi1]; omega
                          · ftactic => exact ⟨flJ, by rw [hoi1]; omega, hflJ, hmJ⟩
                    · fsteps_nogrp
                      · ftactic =>
                          have hov_lt : (ol >>> 1#32).toNat < h0.cur_vars.toNat := by c0_grind
                          have hov_mv : (ol >>> 1#32).toNat < h0.max_vars.toNat := by omega
                          have hol_lt_va : ol.toNat < vs3.values.length := by
                            rw [hval3]; c0_grind
                          have hov_fl : (ol >>> 1#32).toNat < flM.length := by
                            rw [hflM, hfl3]; exact hov_mv
                          have hov_lv : (ol >>> 1#32).toNat < vs3.level.length := by
                            rw [hlvl3]; exact hov_mv
                          fjoin0! (fun m_b => m_b = mM)
                          · have hmM_f := hmM
                            ra_focus .flags at hmM_f
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i m_b' pk _ hpk hm_b'
                                ra_unfocus at hm_b'
                                refine ⟨pk, hpk.trans hflM, ?_⟩
                                unfold RaWsMem; framecalc using hm_b'
                          · have hmM_vl := hmM
                            ra_focus [.values, .level] at hmM_vl
                            sym =>
                              fsteps_nogrp
                              · ftactic => rfl
                              · ftactic => rfl
                              · ftactic => exact ⟨flM, hflM, hmM⟩
                      · ftactic => exact ⟨flM, hflM, hmM⟩
                · cases hs : saved
                  · have hmM_ar := hmM
                    ra_focus .arena at hmM_ar
                    sym => fsteps_nogrp; ftactic => rfl
                  · have hoi_sb : oi.toNat < vs3.scratch_buf.length :=
                      Nat.lt_of_lt_of_le hoi_lt (hsaved hs)
                    have hmM_sb := hmM
                    ra_focus .scratch_buf at hmM_sb
                    sym => fsteps_nogrp; ftactic => rfl
            · ftactic => exact hJm flM mM hflM hmM
    · ftactic => exact hJm vs3.flags m3 rfl (by cases vs3; exact hm3)

private theorem ra_garb_body {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un ucap : BitVec 64} {hdr sz nsz : BitVec 32} {saved taut : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3_0 : ArrVals} {R : Mem 64 → Prop} {m3_0 : Mem 64}
    {Js_done : Cont [i64]}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hucap : ucap.toNat = 2 * h_out.max_vars.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hsaved : saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)
    (hbrk : RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat)
    (hclr_0 : RaClear3Pure h_out vs_out vs2 vs3_0 p.toNat nsz.toNat nsz.toNat)
    (hm3_0 : RaWsMem F hp h0 h_out h_out vs3_0 R m3_0)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      RaNoLargePres h0 h' vs0 vs' →
      h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.repr = vs0.repr →
      (ok = false → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hDone : ∀ un' : BitVec 64, ∀ h5 vs5 m5,
      RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → Js_done (un', ()) m5) :
    wp Γ Q X (raGarbBodySub hp h0.arena h0.values h0.flags h0.level h0.cur_vars
      h0.scratch_buf h0.work_stk1 ucap h0.tarjan_mark un p hdr sz saved taut nsz (Js_done, ()))
      m3_0 := by
  have harl3_0 : vs3_0.arena.length = h_out.arena_cap.toNat := hclr_0.len .arena (by decide)
  have hwf0 := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hale_0 := ho.hb.dense.arena_len_le
  have hsb_len : vs3_0.scratch_buf.length = h_out.scratch_cap.toNat :=
    hclr_0.len .scratch_buf (by decide)
  refine wp_join0
    (fun m3 => ∃ fl', fl'.length = vs3_0.flags.length ∧
      RaWsMem F hp h0 h_out h_out { vs3_0 with flags := fl' } R m3)
    (fun _ m3 ⟨fl', hfl'_len, hm3⟩ => ?_)
    (fun _ hJm => ra_mark_orig_wp ho.fr ho.hb hclr_0.len
      (by rw [harl3_0, hsz_eq]; have := hwf0.2.2; omega)
      (fun hs => by rw [hsb_len]; exact hsaved hs) hm3_0
      (fun fl' m' hfl' hm' => hJm m' ⟨fl', hfl', hm'⟩))
  rw [Blocks.get_here]
  let vs3 : ArrVals := { vs3_0 with flags := fl' }
  have hclr : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat nsz.toNat :=
    ra_clear3_set_flags hclr_0 hfl'_len
  clear hm3_0 hclr_0
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv_out ▸ ho.hb.dense.max_vars_lt
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := hac_out ▸ ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hsz3 : 3 ≤ sz.toNat := hsz_eq ▸ hwf.2.1
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hclr.len .arena (by decide)
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have htmkl3 : vs3.tarjan_mark.length = 2 * h_out.max_vars.toNat :=
    hclr.len .tarjan_mark (by decide)
  have hws1l3 : vs3.work_stk1.length = 2 * h_out.max_vars.toNat :=
    hclr.len .work_stk1 (by decide)
  unfold dimacsBound at hmx0 hac0
  obtain ⟨hlm3_zero, har3_lt, _, har3_out, _, hcov3⟩ := ra_clear3_done hbrk hclr (Nat.lt_irrefl _)
  let ag4 : BitVec 64 := h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz
  let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 0x00080000#32) }
  let h_ag := h_out.set_arena_garbage ag4
  have hp_lt3 : p.toNat < vs3.arena.length := by rw [harl3]; omega
  ra_focus .arena at hm3
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_ag hm_ag_raw
      ra_unfocus at hm_ag_raw
      have hm_ag : RaWsMem F hp h0 h_out h_ag vs4 R m_ag := by
        unfold RaWsMem; framecalc using hm_ag_raw
      clear hm_ag_raw
      refine wp_join0
        (fun m4 => ∃ nr4 ni4,
          let h4 := ((h_out.set_arena_garbage ag4).set_num_redundant nr4).set_num_irred ni4
          RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un.toNat ∧
          RaWsMem F hp h0 h_out h4 vs4 R m4)
        (fun _ m4 ⟨nr4, ni4, hd4, hm4⟩ => ?_)
        (fun _ hJcnt => ra_garb_cnt ho hp_ref hsz_eq hhdr_eq hclr hlm3_zero har3_out hm_ag hJcnt)
      rw [Blocks.get_here]
      let h4 := ((h_out.set_arena_garbage ag4).set_num_redundant nr4).set_num_irred ni4
      have hfr4 : DenseHdrFrame h_out h4 :=
        raHdrEq_denseFrame (raHdrEq_set_num_irred
          (raHdrEq_set_num_redundant (raHdrEq_set_ag (raHdrEq_refl h_out) ag4) nr4) ni4)
      fjoin0_same
      · fjoin! (fun (un', ()) mu => ∃ vs5,
          RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs5 un'.toNat ∧
          (taut = false ∧ nsz.toNat = 2 → un' = un ∧ vs5 = vs4 ∧ mu = m4) ∧
          RaWsMem F hp h0 h_out h4 vs5 R mu)
        · rename_i mu vs5 hd5 h5_eq4 hmu
          fjoin0 (fun mb => ∃ h6 vs6, RaDonePure F0 F_cur h0 h_out h6 vs0 vs_out vs6 un'.toNat ∧
            (SubstMem hp h6 substClausesArrs vs6 ⋆ F hp h6 ⋆ R) mb)
          · rename_i mb h6 vs6 hd6 hmb
            exact hDone un' h6 vs6 mb hd6 hmb
          · rename_i hJb
            cases ht : taut
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnsz2 : nsz.toNat = 2 := by c0_grind
                    obtain ⟨rfl, rfl, rfl⟩ := h5_eq4 ⟨ht, hnsz2⟩
                    obtain ⟨hp3_lt4, hp4_lt4, hent_bin⟩ := ra_addbin_prep ho hp_ref hng hsz_eq
                      harl3 (vs5 := vs4) rfl rfl (by rw [← hnsz2]; exact hcov3 ht)
                    have hm4_closed := ra_ws_to_substMem hF ho.fr hfr4 hm4
                    ra_focus .arena at hm4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hm4
                        have hla : vs4.arena[p.toNat + 3]'hp3_lt4 =
                            vs4.arena[p.toNat + 3]?.getD 0#32 := by flist
                        have hlb : vs4.arena[p.toNat + 4]'hp4_lt4 =
                            vs4.arena[p.toNat + 4]?.getD 0#32 := by flist
                        have hmw4 := hd4.inv.core.witness.watches
                        have hlay4 : WatchStackLayout h4.cur_vars.toNat h4.wlen.toNat
                            vs4.watch_vec vs4.watch_stk := by
                          unfold ModeWatchesInv at hmw4
                          simp only [hd4.inv.core.dense_zero, ↓reduceIte] at hmw4
                          exact hmw4.layout
                        refine ra_wp_call' hAddBin ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨F_cur, h4, vs4, R, hd4.hb, hd4.len, ⟨F_cur, h4.arena_len.toNat,
                          vs4.arena, hmw4⟩, hlay4, fun _ _ => by rw [hla, hlb]; exact hent_bin,
                          hm4_closed, ?_⟩
                        intro br h6 vs6 m6 hfr6 hb6 hlen6 hpost6 hhdr6 hpres6 hm6
                        have hd6 := ra_after_binRaw hd4 hfr6 hb6 hlen6 hpost6 hhdr6 hpres6
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hbr20 : br = 20#64 := by assumption
                              rcases hpost6.ret with rfl | rfl | rfl <;> cases hbr20
                          · fjoin0! (fun mo =>
                              (SubstMem hp h6 substClausesArrs vs6 ⋆ F hp h6 ⋆ R) mo)
                            · ftactic =>
                                rename_i mo hmo
                                have hmo' : (Eq (h6.At hp) ⋆ ArrSet h6 substClausesArrs vs6 ⋆
                                    F hp h6 ⋆ R) mo := by
                                  unfold SubstMem at hmo; framecalc using hmo
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i hmo_s
                                    obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ :=
                                      ra_set_oom_inv hd6.hb hd6.len hd6.inv 1#64
                                    have hnol_o : RaNoLargePres h0 (h6.set_oom 1#64) vs0 vs6 :=
                                      raNoLargePres_trans hd6.nol
                                        (raNoLargePres_congr_wv_ws (raNoLargePres_refl h6 vs6)
                                          rfl rfl rfl)
                                    exact hQ true (h6.set_oom 1#64) vs6 _
                                      (DenseHdrFrame.trans hd6.fr hfr_o) hb_o hlen_o hinv_o
                                      (denseWatchLargeOk_set_oom_congr hd6.wat rfl rfl rfl rfl rfl)
                                      hnol_o hd6.fuel_eq hd6.alen_eq hd6.fred_eq
                                        (hd6.refs_eq.trans ho.refs_eq)
                                      hd6.repr_eq (fun h => by cases h) (hd6.gu_eq.trans ho.gu_eq)
                                      (ra_set_oom_mem hF 1#64 (by framecalc using hmo_s))
                            · ftactic =>
                                have hm6' : (Eq (h6.At hp) ⋆ ArrSet h6 substClausesArrs vs6 ⋆
                                    F hp h6 ⋆ R) m6 := by
                                  unfold SubstMem at hm6; framecalc using hm6
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hm6
                                  · ftactic => exact hm6
                                  · ftactic => exact ⟨h6, vs6, hd6, hm6⟩
                · ftactic => exact ⟨h4, vs5, hd5, ra_ws_to_substMem hF ho.fr hfr4 hmu⟩
            · sym =>
                fsteps_nogrp
                ftactic => exact ⟨h4, vs5, hd5, ra_ws_to_substMem hF ho.fr hfr4 hmu⟩
        · -- Entry of `Js_unit` (`!taut && nsz == 1`)
          cases ht : taut
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hnsz1 : nsz.toNat = 1 := by c0_grind
                  obtain ⟨hp3_lt4, hlit_lt4, hent_u⟩ := ra_unit_entails ho hd4 hp_ref hng hsz_eq
                    harl3 rfl har3_lt (fun j hj => by simpa [hnsz1] using hcov3 ht j hj)
                  have hm4_u := hm4
                  ra_focus [.arena, .tarjan_mark, .work_stk1] at hm4_u
                  sym =>
                    fsteps_nogrp
                    fjoin_same
                    · fjoin! (fun (un', ()) m_u => ∃ vs5,
                        RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs5 un'.toNat ∧
                        RaWsMem F hp h0 h_out h4 vs5 R m_u)
                      · ftactic =>
                          rename_i m_u vs5 hd5 hm_u
                          exact ⟨vs5, hd5, fun h => by omega, hm_u⟩
                      · fsteps_nogrp
                        · ftactic =>
                            have hun_lt_mv : un.toNat < 2 * h4.max_vars.toNat := by
                              change un.toNat < 2 * h_out.max_vars.toNat; omega
                            have hle := hd4.hb.dense.cur_vars_le
                            have hv_lt : (vs4.arena[p.toNat + 3]'hp3_lt4 >>> 1#32).toNat <
                                vs4.tarjan_mark.length := by
                              change _ < vs3.tarjan_mark.length
                              rw [htmkl3]; c0_grind
                            have hun_lt_ws1 : un.toNat < vs4.work_stk1.length := by
                              change un.toNat < vs3.work_stk1.length; rw [hws1l3]; omega
                            have hun1_eq : (un + 1).toNat = un.toNat + 1 := by c0_grind
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i hm_u'
                                ra_unfocus at hm_u'
                                have hul : (vs3.arena.set p.toNat
                                    (hdr ||| 524288#32))[p.toNat + 3]'hp3_lt4 =
                                    vs4.arena[p.toNat + 3]?.getD 0#32 := by
                                  change vs4.arena[p.toNat + 3]'hp3_lt4 = _; flist
                                have hws1_eq := congrArg (vs4.work_stk1.set un.toNat) hul
                                rw [hws1_eq] at hm_u'
                                refine ⟨{ vs4 with
                                    tarjan_mark := _,
                                    work_stk1 := vs4.work_stk1.set un.toNat
                                      (vs4.arena[p.toNat + 3]?.getD 0#32) },
                                  ?_, by unfold RaWsMem; framecalc using hm_u'⟩
                                rw [hun1_eq]
                                exact ra_push_unit_step hd4 hun_lt_mv hlit_lt4 hent_u _
                                  (by rw [List.length_set]; exact htmkl3)
                        · ftactic => exact ⟨vs4, hd4, hm4⟩
                        · ftactic => exact ⟨vs4, hd4, hm4⟩
                        · ftactic => exact ⟨vs4, hd4, hm4⟩
                    · fsteps_nogrp
              · ftactic => exact ⟨vs4, hd4, fun _ => ⟨rfl, rfl, rfl⟩, hm4⟩
          · sym =>
              fsteps_nogrp
              ftactic => exact ⟨vs4, hd4, (fun h => by rw [ht] at h; cases h.1), hm4⟩
      · -- Entry of `Js_zero` (`!taut && nsz == 0`)
        cases ht : taut
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have hnsz0 : nsz.toNat = 0 := by c0_grind
                have ⟨hcur_unsat, hf0_unsat⟩ := ra_nsz0_unsat ho.inv.core.witness hp_ref hng
                  (by rw [harl_o]; omega) hsz_eq
                  (fun j hj => by simpa [hnsz0] using hcov3 ht j hj)
                floop_inv (fun (zk, ()) mz => ∃ tmk',
                  tmk'.length = 2 * h4.max_vars.toNat ∧
                  zk.toNat ≤ un.toNat ∧
                  RaWsMem F hp h0 h_out h4 { vs4 with tarjan_mark := tmk' } R mz)
                  (fun (zk, ()) _ => un.toNat - zk.toNat)
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨vs4.tarjan_mark, htmkl3, Nat.zero_le _, ?_⟩
                      simpa [show { vs4 with tarjan_mark := vs4.tarjan_mark } = vs4 by
                        cases vs4; rfl] using hm4
                · rename_i mz hLzk tmk' htmk'_len hzk_le hmz
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hzk_lt : zk.toNat < un.toNat := by assumption
                        obtain ⟨hzk_ws1, hshr_tmk, _⟩ := ra_nsz0_tmk_step hd4.hb hd4.len
                          hd4.ustk_ok hd4.un_le hzk_lt htmk'_len
                        have hun_mv : un.toNat ≤ 2 * h4.max_vars.toNat := hd4.un_le
                        have hzk1 : (zk + 1).toNat = zk.toNat + 1 := by
                          change un.toNat ≤ 2 * h_out.max_vars.toNat at hun_mv; c0_grind
                        have htmk_lt : (vs4.work_stk1[zk.toNat]'hzk_ws1 >>> 1#32).toNat <
                            tmk'.length := by c0_grind
                        ra_focus [.work_stk1, .tarjan_mark] at hmz
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hzk1]; omega
                          · ftactic =>
                              rename_i hmz'
                              ra_unfocus at hmz'
                              refine ⟨_, ?_, by rw [hzk1]; omega,
                                by unfold RaWsMem; framecalc using hmz'⟩
                              rw [List.length_set]; exact htmk'_len
                    · ftactic =>
                        unfold RaWsMem at hmz; dsimp only [FullHdr.At] at hmz
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i hm_inc_raw
                            try fold_pk at hm_inc_raw
                            have hfr_inc : DenseHdrFrame h_out (h4.set_inconsistent 1#64) :=
                              DenseHdrFrame.trans hfr4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                            obtain ⟨_, hfr0_inc, hb_inc, hlen_t, hinv_t, hwat_t, hnol_t, hfl_inc,
                              hal_inc, hfrd_inc, hrefs_t⟩ := ra_nsz0_fail_done ho hd4 tmk' htmk'_len
                              hcur_unsat
                            exact hQ false (h4.set_inconsistent 1#64)
                              { vs4 with tarjan_mark := tmk' } _ hfr0_inc hb_inc hlen_t hinv_t
                              hwat_t hnol_t hfl_inc hal_inc hfrd_inc hrefs_t hd4.repr_eq
                              (fun _ => hf0_unsat)
                              (hd4.gu_eq.trans ho.gu_eq)
                              (ra_ws_to_substMem hF ho.fr hfr_inc
                                (by unfold RaWsMem; framecalc using hm_inc_raw))
        · sym => fsteps_nogrp

/-! ## 3. Post-Clear Branch: Garbage vs In-Place Shrink (`ra_post_clear`) -/

private theorem ra_post_clear {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un ucap np : BitVec 64} {hdr sz nsz : BitVec 32} {saved taut : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {J : Cont [i64, i64]}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hucap : ucap.toNat = 2 * h_out.max_vars.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hp2_get : vs_out.arena[p.toNat + 2]? = some sz)
    (hsaved : saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)
    (hbrk : RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat)
    (hclr : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat nsz.toNat)
    (hm3 : RaWsMem F hp h0 h_out h_out vs3 R m3)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      RaNoLargePres h0 h' vs0 vs' →
      h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.repr = vs0.repr →
      (ok = false → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hNext : ∀ un' : BitVec 64, ∀ h5 vs5 m5,
      RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → J (un', np, ()) m5) :
    wp Γ Q X (raPostClearSub hp h0.arena h0.values h0.flags h0.level h0.cur_vars
      h0.scratch_buf h0.work_stk1 ucap h0.tarjan_mark (J, ()) un p hdr sz np saved taut nsz)
      m3 := by
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := hac_out ▸ ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hsz3 : 3 ≤ sz.toNat := hsz_eq ▸ hwf.2.1
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hclr.len .arena (by decide)
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  unfold dimacsBound at hac0
  have hp_blk3 : p.toNat + 3 + sz.toNat ≤ vs3.arena.length := by rw [harl3, hsz_eq]; omega
  obtain ⟨hlm3_zero, har3_lt, har3_pw, har3_out, har3_pad, hcov3⟩ :=
    ra_clear3_done hbrk hclr (Nat.lt_irrefl _)
  fjoin! (fun (un', ()) md => ∃ h5 vs5, RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat ∧
    (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) md)
  · rename_i md h5 vs5 hd5 hmd
    exact hNext un' h5 vs5 md hd5 hmd
  · fjoin0_same
    · rename_i hJdone _
      exact ra_garb_body hF hAddBin ho hucap hp_ref hng hhdr_eq hsz_eq hsaved hbrk hclr hm3 hQ
        (fun un' h5 vs5 m5 hd5 hm5 => hJdone (un', ()) m5 ⟨h5, vs5, hd5, hm5⟩)
    · cases ht : taut
      · sym =>
          fsteps_nogrp
          ftactic =>
            have hnsz3 : 3 ≤ nsz.toNat := by c0_grind
            have hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
                ((List.range nsz.toNat).map fun j =>
                  (vs3.arena[p.toNat + 3 + j]?.getD 0#32).toNat)) := by
              refine ra_cov_entails_slice (by rw [harl_o]; omega)
                (ho.inv.core.witness.arena.entails p.toNat hp_ref hng) hsz_eq (fun j hj => ?_)
              simpa only [← hclr.ar_eq] using hcov3 ht j hj
            fjoin0! (fun ms => ∃ vs4, RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs4 un.toNat ∧
              (SubstMem hp h_out substClausesArrs vs4 ⋆ F hp h_out ⋆ R) ms)
            · rename_i ms vs4 hd4 hms
              exact ⟨h_out, vs4, hd4, hms⟩
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnsz_lt : nsz.toNat < sz.toNat := by assumption
                    let ar4a := (vs3.arena.set (p.toNat + 2) nsz).set (p.toNat + 1) 2#32
                    ra_focus .arena at hm3
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i m4a _ _ _ hm4a_raw
                        ra_unfocus at hm4a_raw
                        have hm4a : RaWsMem F hp h0 h_out h_out { vs3 with arena := ar4a } R m4a :=
                          by unfold RaWsMem; framecalc using hm4a_raw
                        clear hm4a_raw
                        fjoin0! (fun ms => ∃ vs4,
                          RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs4 un.toNat ∧
                          (SubstMem hp h_out substClausesArrs vs4 ⋆ F hp h_out ⋆ R) ms)
                        · rename_i vs4 hd4 hms
                          exact ⟨vs4, hd4, hms⟩
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hshrk_z : (hdr &&& 0x00800000#32) = 0#32 := by assumption
                                have harl4a : ar4a.length = vs3.arena.length := by
                                  dsimp only [ar4a]; simp
                                ra_focus .arena at hm4a
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i hm4b_raw
                                    ra_unfocus at hm4b_raw
                                    let ar4b := (ar4a.set p.toNat (hdr ||| 0x00800000#32)).set
                                      (p.toNat + 3 + sz.toNat - 1) 0xFFFFFFFF#32
                                    have hd4b := ra_shrink_lt_shrk0_step ho hp_ref hng hsz_eq
                                      hhdr_eq hnsz3 hnsz_lt hshrk_z hclr hlm3_zero har3_pad
                                      har3_out har3_lt har3_pw hent_n
                                    refine ⟨{ vs3 with arena := ar4b }, hd4b,
                                      ra_ws_to_substMem hF ho.fr (DenseHdrFrame.refl h_out) ?_⟩
                                    have hidx : p.toNat + sz.toNat + 2 =
                                        p.toNat + 3 + sz.toNat - 1 := by omega
                                    rw [hidx] at hm4b_raw
                                    unfold RaWsMem; framecalc using hm4b_raw
                            · ftactic =>
                                have hshrk_ne : (hdr &&& 0x00800000#32) ≠ 0#32 := by assumption
                                have hd4a := ra_shrink_lt_shrk1_step ho hp_ref hng hsz_eq hhdr_eq
                                  hnsz3 hnsz_lt hshrk_ne hclr hlm3_zero har3_pad har3_out har3_lt
                                  har3_pw hent_n
                                exact ⟨{ vs3 with arena := ar4a }, hd4a,
                                  ra_ws_to_substMem hF ho.fr (DenseHdrFrame.refl h_out) hm4a⟩
                · ftactic =>
                    have hnsz_eq : nsz.toNat = sz.toNat := by have := hbrk.core.nsz_le; omega
                    have hd3 := ra_shrink_eq_step ho hp_ref hng hsz_eq hp2_get hnsz3 hnsz_eq hclr
                      hlm3_zero har3_pad har3_out har3_lt har3_pw hent_n
                    exact ⟨vs3, hd3, ra_ws_to_substMem hF ho.fr (DenseHdrFrame.refl h_out) hm3⟩
      · sym => fsteps_nogrp

/-! ## 4. Full Clause-Rewrite Body (`ra_rewrite_clause`) -/

/-- Soundness proof for `raRewriteAst`. -/
public theorem ra_rewrite_clause {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un ucap np : BitVec 64} {hdr sz : BitVec 32} {saved : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {R : Mem 64 → Prop} {ml : Mem 64}
    {J : Cont [i64, i64]}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hucap : ucap.toNat = 2 * h_out.max_vars.toNat)
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hp2_get : vs_out.arena[p.toNat + 2]? = some sz)
    (hsaved : saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)
    (hml_open : RaScanMem0 F hp h0 h_out h_out vs_out R ml)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      RaNoLargePres h0 h' vs0 vs' →
      h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.repr = vs0.repr →
      (ok = false → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hNext : ∀ un' : BitVec 64, ∀ h5 vs5 m5,
      RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → J (un', np, ()) m5) :
    wp Γ Q X (raRewriteAst J hp h0.arena h0.repr h0.lit_mark h0.values
      h0.flags h0.level h0.scratch_buf h0.cur_vars
      h0.work_stk1 h0.tarjan_mark p un ucap hdr sz np saved) ml := by
  have hml_ws := ra_scanMem0_to_ws ho.fr hml_open; clear hml_open
  have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv_out ▸ ho.hb.dense.max_vars_lt
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := hac_out ▸ ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hp_blk : p.toNat + 3 + sz.toNat ≤ h_out.arena_cap.toNat := by rw [hsz_eq]; omega
  have hsz3 : 3 ≤ sz.toNat := hsz_eq ▸ hwf.2.1
  have hrepr_o : ReprEquiv F_cur h_out.cur_vars.toNat vs_out.repr := by
    rw [hcv_out, ho.repr_eq]; exact hrepr0
  unfold dimacsBound at hmx0 hac0
  -- Outer join `Js_brk`: receives `(k_end, taut, nsz, ())` after Loop 2
  fjoin! (fun (_, taut, nsz, ()) m2 => ∃ vs2,
    RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat ∧
    RaWsMem F hp h0 h_out h_out vs2 R m2)
  · -- Body of `Js_brk`: Loop 3 (`lit_mark` clear) + `ra_post_clear`
    rename_i m2 vs2 hbrk hm2
    floop_inv (fun (k3, ()) m3 => ∃ vs3,
      RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat k3.toNat ∧
      RaWsMem F hp h0 h_out h_out vs3 R m3)
      (fun (k3, ()) _ => nsz.toNat - k3.toNat)
    · sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs2, ra_clear3_init hbrk, hm2⟩
    · rename_i m3 hLc vs3 hc3 hm3
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk3_lt : k3.toNat < nsz.toNat := by assumption
            have hnsz_le := hbrk.core.nsz_le
            obtain ⟨hp3k_lt, hl_lt_lm, hc3'⟩ := ra_clear3_step ho.hb hbrk hc3 hk3_lt hp_blk
            have hk3_1 : (k3 + 1).toNat = k3.toNat + 1 :=
              ra_bv32_add1_toNat (by have := sz.isLt; omega)
            have hp3k_eq3 : p.toNat + 3 + k3.toNat = p.toNat + k3.toNat + 3 := by omega
            have hp3k_lt' : p.toNat + k3.toNat + 3 < vs3.arena.length := hp3k_eq3 ▸ hp3k_lt
            have hl3_eq : vs3.arena[p.toNat + k3.toNat + 3]'hp3k_lt' =
                vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32 := by
              rw [hp3k_eq3]; flist
            have hl3_lt_lm : (vs3.arena[p.toNat + k3.toNat + 3]'hp3k_lt').toNat <
                vs3.lit_mark.length := by rwa [hl3_eq]
            ra_focus [.arena, .lit_mark] at hm3
            sym =>
              fsteps_nogrp
              · ftactic => rw [hk3_1]; omega
              · ftactic =>
                  rename_i m3' hm3'_raw
                  ra_unfocus at hm3'_raw
                  refine ⟨{ vs3 with lit_mark :=
                      vs3.lit_mark.set (vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32).toNat 0#8 },
                    by rw [hk3_1]; exact hc3', ?_⟩
                  have hidx := congrArg BitVec.toNat hl3_eq
                  rw [hidx] at hm3'_raw
                  unfold RaWsMem; framecalc using hm3'_raw
        · ftactic =>
            have hk3_eq : k3.toNat = nsz.toNat := by have := hc3.k3_le; omega
            rw [hk3_eq] at hc3
            exact ra_post_clear hF hAddBin ho hucap hp_ref hng hhdr_eq hsz_eq hp2_get hsaved
              hbrk hc3 hm3 hQ hNext
  · -- Entry of `Js_brk`: Loop 2 (`while (k < sz)`)
    floop_inv (fun (k, nsz, ()) m2 => ∃ vs2,
      RaLoop2Inv F_cur h_out vs_out vs2 p.toNat sz.toNat k.toNat nsz.toNat ∧
      RaWsMem F hp h0 h_out h_out vs2 R m2)
      (fun (k, _, ()) _ => sz.toNat - k.toNat)
    · sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs_out, ra_loop2_init ho hp_ref hng hsz_eq, hml_ws⟩
    · rename_i m2 hLp vs2 hi hm2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < sz.toNat := by assumption
            have hnsz_k := hi.nsz_k
            obtain ⟨hp3k_lt, _, hl2_rp, hrl2_lt, hrl2_eqv, hneg_lt_lm, hrl2_lt_lm, hrl2_lt_va⟩ :=
              ra_loop2_lit_prep ho.hb hrepr_o hi hk_lt hp_blk
            have hk1 : (k + 1).toNat = k.toNat + 1 :=
              ra_bv32_add1_toNat (by have := sz.isLt; omega)
            have hnsz1 : (nsz + 1).toNat = nsz.toNat + 1 :=
              ra_bv32_add1_toNat (by have := sz.isLt; omega)
            have harl2 : vs2.arena.length = h_out.arena_cap.toNat :=
              hi.core.len .arena (by decide)
            have hp3k_eq2 : p.toNat + 3 + k.toNat = p.toNat + k.toNat + 3 := by omega
            have hp3k_lt' : p.toNat + k.toNat + 3 < vs2.arena.length := hp3k_eq2 ▸ hp3k_lt
            let l2 := vs2.arena[p.toNat + k.toNat + 3]'hp3k_lt'
            have hl2_eq : vs2.arena[p.toNat + 3 + k.toNat]?.getD 0#32 = l2 := by
              dsimp only [l2]; rw [hp3k_eq2]; flist
            have hl2_orig : vs2.arena[p.toNat + 3 + k.toNat]? = some l2 := by
              rw [hp3k_eq2, List.getElem?_eq_getElem hp3k_lt']
            have hl2_rp' : l2.toNat < vs2.repr.length := by rwa [← hl2_eq]
            let rl2 := vs2.repr[l2.toNat]'hl2_rp'
            have hrl2_eq : vs2.repr[l2.toNat]?.getD 0#32 = rl2 := by dsimp only [rl2]; flist
            have hrl2_lt' : rl2.toNat < 2 * h_out.cur_vars.toNat := by
              rwa [← hrl2_eq, ← hl2_eq]
            have hrl2_eqv' : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat := by
              rwa [← hrl2_eq, ← hl2_eq]
            have hneg_lm' : (rl2 ^^^ 1#32).toNat < vs2.lit_mark.length := by
              simpa only [ra_bv32_xor1_toNat, ← hrl2_eq, ← hl2_eq] using hneg_lt_lm
            have hrl2_lm' : rl2.toNat < vs2.lit_mark.length := by rwa [← hrl2_eq, ← hl2_eq]
            have hrl2_va' : rl2.toNat < vs2.values.length := by rwa [← hrl2_eq, ← hl2_eq]
            have hm2_f := hm2
            ra_focus [.arena, .repr, .values, .lit_mark] at hm2_f
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨vs2, ⟨hi.core, fun h => by cases h⟩, hm2⟩
              · ftactic => exact ⟨vs2, ⟨hi.core, fun h => by cases h⟩, hm2⟩
              · ftactic =>
                  have hnsgt : ¬ BitVec.slt 0#32
                      (BitVec.signExtend 32 (vs2.values[rl2.toNat]?.getD 0#8)) := by
                    fbox_ctx; dsimp only [rl2, l2] at *; c0_grind
                  have hneg_z8 : vs2.lit_mark[rl2.toNat ^^^ 1]?.getD 0#8 = 0#8 := by
                    fbox_ctx; dsimp only [rl2, l2] at *; c0_grind
                  fjoin! (fun (nsz', ()) m2' => ∃ vs2',
                    RaLoop2Inv F_cur h_out vs_out vs2' p.toNat sz.toNat (k.toNat + 1)
                      nsz'.toNat ∧
                    RaWsMem F hp h0 h_out h_out vs2' R m2')
                  · rename_i m2' vs2' hi' hm2'
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hk1]; omega
                      · ftactic => exact ⟨vs2', by rw [hk1]; exact hi', hm2'⟩
                  · sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hpos_z8 : vs2.lit_mark[rl2.toNat]?.getD 0#8 = 0#8 := by
                            fbox_ctx; dsimp only [rl2, l2] at *; c0_grind
                          have hp3n_lt : p.toNat + nsz.toNat + 3 < vs2.arena.length := by
                            rw [harl2]; omega
                          clear hm2
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m2' hm2'_raw
                              ra_unfocus at hm2'_raw
                              let vs2' : ArrVals :=
                                { vs2 with
                                  lit_mark := vs2.lit_mark.set rl2.toNat 1#8
                                  arena := vs2.arena.set (p.toNat + 3 + nsz.toNat) rl2 }
                              have hi' := ra_push_step ho.hb hk_lt hi hp_blk hl2_orig
                                hrl2_lt' hrl2_eqv' hneg_z8 hpos_z8
                              refine ⟨vs2', by rw [hnsz1]; exact hi', ?_⟩
                              have hidx : p.toNat + nsz.toNat + 3 =
                                  p.toNat + 3 + nsz.toNat := by omega
                              rw [hidx] at hm2'_raw
                              unfold RaWsMem; framecalc using hm2'_raw
                      · ftactic =>
                          have hpos_nz8 : vs2.lit_mark[rl2.toNat]?.getD 0#8 ≠ 0#8 := by
                            fbox_ctx; dsimp only [rl2, l2] at *; c0_grind
                          exact ⟨vs2, ra_loop2_dup_step ho.hb hi hk_lt hrl2_lt' hl2_orig
                            hrl2_eqv' hpos_nz8, hm2⟩
                      · ftactic =>
                          have hne0 : BitVec.signExtend 32 (vs2.values[rl2.toNat]?.getD 0#8) ≠
                              0#32 := by
                            fbox_ctx; dsimp only [rl2, l2] at *; c0_grind
                          exact ⟨vs2, ra_loop2_false_step ho.inv.core.witness
                            ho.inv.core.cur_level_zero hi hk_lt hrl2_lt' hl2_orig hrl2_eqv'
                            hnsgt hne0, hm2⟩
        · ftactic =>
            have hk_eq : k.toNat = sz.toNat := by have := hi.k_le; omega
            exact ⟨vs2, ⟨hi.core, fun _ j hj => hi.cov j (by omega)⟩, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
