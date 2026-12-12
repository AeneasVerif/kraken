/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_beyond_conflicts
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_propagate_ignore_hot
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfHandle
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushHelpers
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushBase
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.OuterHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_propagate_beyond_conflicts`
(`Proofs.PropSearch.kissat_propagate_beyond_conflicts`)

Verifies `Src.PropSearch.kissat_propagate_beyond_conflicts_body` (with 1-watch-ahead
clause prefetch, unit-assignment watch prefetch, 1-entry-ahead delayed-flush prefetch,
and `clits = ar + (cref + 3)` base hoisting) against `propagateBeyondConflictsSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std Std.ExtHashMap Std.Sat LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64 LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.PropSearch LeanQbe.T.Examples.Kissat.Src.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Common

private noncomputable def postOvfFlushLoopBeyondNewExpr (dynProb hasReplSelf hasIgnoreCheck : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (te unass unfl ticks off ed : BitVec 64)
    (j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]])
    (fun j2 => Blocks.cons (fun b2 =>
      let (te2, ua2, uf2, tk2) := (b2.1, b2.2.1, b2.2.2.1, b2.2.2.2.1)
      let t := b2.2.2.2.2; let (off2, p2, q2, ed2) := (t.1, t.2.1, t.2.2.1, t.2.2.2.1)
      let (di2, ovf2) := (t.2.2.2.2.1, t.2.2.2.2.2.1)
      Expr.jnz (Arg.var ovf2)
        (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32, i64]])
          (fun _ => Blocks.cons (fun b3 =>
            let (te3, ua3, uf3, tk3) := (b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1)
            let t3 := b3.2.2.2.2; let (p3, q3, di3, ovf3) := (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1)
            let t4 := t3.2.2.2.2
            Expr.group (sig := [[i64, i64, i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun b4 =>
              Expr.jump j2.1 (Arg.var te3, Arg.var ua3, Arg.var uf3, Arg.var tk3, Arg.var b4.1,
                Arg.var b4.2.1, Arg.var b4.2.2.1, Arg.var b4.2.2.2.1, Arg.var b4.2.2.2.2.1,
                Arg.var ovf3, ())) Blocks.nil) fun j4 =>
            ovfFlushHandleNewExpr ctx wstkPtr nl64 notLit32 te3 ua3 uf3 tk3 off2 p3 q3 ed2 di3
              (Arg.imm 0) ovf3 t4.1 t4.2.1 t4.2.2.1 t4.2.2.2.1 j4.1 j1) Blocks.nil) fun j3 =>
          innerLoopNewExpr dynProb hasReplSelf hasIgnoreCheck false ignoreArg ctx wstkPtr ed2
            notLit32 nl_lvl ⟨te2, ua2, uf2, tk2, p2, q2, di2⟩
            (fun st => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
              Arg.var st.ticks, Arg.var st.p, Arg.var st.q, Arg.var st.di,
              Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
            (fun _ _ _ _ => Expr.ret (Arg.imm 0, ()))
            (fun _ _ _ _ => Expr.ret (Arg.imm 0, ()))
            (fun st tkL pL oth rep cr ri => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass,
              Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var st.q, Arg.var st.di,
              Arg.imm true, Arg.var rep, Arg.var oth, Arg.var cr, Arg.var ri, ())))
        (Expr.jump j1 (Arg.var te2, Arg.var ua2, Arg.var uf2, Arg.var tk2, Arg.var off2,
          Arg.var p2, Arg.var q2, Arg.var ed2, Arg.var di2, Arg.imm 0, Arg.var ovf2, ())))
      Blocks.nil) fun j2 =>
  Expr.jump j2.1 (Arg.var te, Arg.var unass, Arg.var unfl, Arg.var ticks, Arg.var off,
    Arg.var off, Arg.var off, Arg.var ed, Arg.imm 0, Arg.imm true, ())

private theorem postOvfFlushLoopBeyondNewExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {ctx : PropStaticCtx} {hOuter hMem0 h0 : FullHdr} {vsOuter vs0 : ArrVals}
    {notLit32 nl_lvl : BitVec 32} {wstkPtr nl64 te ua uf tk off ed : BitVec 64}
    {R : Mem 64 → Prop}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hm_ctx : ctx.wvecPtr = hOuter.watch_vec) (hctx_ar : ctx.arenaPtr = hOuter.arena)
    (hwstk : wstkPtr = hOuter.watch_stk) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (hstop : mode.stopOnConfl = false)
    (inv0 : PropInnerInv mode F0 F_cur ctx hOuter vsOuter hMem0 notLit32 off.toNat ed.toNat
      h0 vs0 ⟨te, ua, uf, tk, off, off, 0#64⟩)
    (hpM : PropSearchHdrPres hOuter hMem0)
    (hM_c0 : hMem0.confl_lit0 = hOuter.confl_lit0) (hM_c1 : hMem0.confl_lit1 = hOuter.confl_lit1)
    (hM_st : hMem0.search_ticks = hOuter.search_ticks)
    (hnl_lvl : nl_lvl = vsOuter.level[notLit32.toNat / 2]?.getD 0#32)
    (hnl_on : ∃ k < hOuter.trail_end.toNat,
      (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm0 : (Eq (hMem0.At ctx.hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R) m)
    (hJ1 : ∀ te' ua' uf' tk' off' p' q' ed' di' brk' (ovf' : Bool) hMem' h' vs' m',
      PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        te' ua' uf' tk' off' p' q' ed' di' brk' hMem' h' vs' R m' →
      j1 (te', ua', uf', tk', off', p', q', ed', di', brk', ovf', ()) m') :
    wp Γ Q X (postOvfFlushLoopBeyondNewExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck ignoreArg
      ctx wstkPtr nl64 notLit32 nl_lvl te ua uf tk off ed j1) m := by
  unfold postOvfFlushLoopBeyondNewExpr
  let Inv2 : OvfJ2BeyondSt → Mem 64 → Prop := fun s m' =>
    PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      s.te s.ua s.uf s.tk s.off s.p s.q s.ed s.di 0#64 s.ovf R m'
  refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool])
    OvfJ2BeyondSt.proj (fun s => ovfMeasure s.ed s.p s.ovf) Inv2
    (fun _ hJ => hJ ⟨te, ua, uf, tk, off, off, off, ed, 0#64, true⟩ m (by
      dsimp only [Inv2]
      exact ⟨hnl_on, (fun hf => by cases hf), fun _ => ⟨rfl, hOuter, vsOuter, hMem0, h0, vs0,
        inv0, PropSearchHdrPres.refl hOuter, hpM, inv0.hdr_pres, rfl, rfl, rfl,
        fun _ => by rw [BitVec.sub_self, BitVec.add_zero], by rw [BitVec.sub_self, BitVec.sub_zero],
        hM_c0, hM_c1, rfl, rfl, rfl, hM_st, rfl, rfl, fun _ => rfl,
        ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩, propTrailExt_refl hOuter vsOuter,
        propTrailRsnsPres_refl hOuter vsOuter, propValsLvlPres_refl hOuter vsOuter, id,
        fun _ _ => rfl, hm0⟩⟩))
    (fun _ s2 m2 hinv2 hj2 => by
      rcases s2 with ⟨te2, ua2, uf2, tk2, off2, p2, q2, ed2, di2, ovf2⟩
      rw [Blocks.get_here]; dsimp only [OvfJ2BeyondSt.proj, Inv2] at hinv2 ⊢
      cases ovf2
      · obtain ⟨hMem1, h1, vs1, hj1, _⟩ := hinv2.on_false rfl
        exact ⟨(fun ht => by cases ht), fun _ =>
          hJ1 te2 ua2 uf2 tk2 off2 p2 q2 ed2 di2 0#64 false hMem1 h1 vs1 m2 hj1⟩
      · refine ⟨fun _ => ?_, fun hf => by cases hf⟩
        obtain ⟨_, hSlice0, vsInit0, hMemL, hL, vsL, invL, hpS, _, hpH_L, hSl_al, hSl_cv, hSl_cl,
          hSl_uf, hSl_ua, hM_c0L, hM_c1L, hSl_c0L, hSl_c1L, hSl_stL, _, hSl_ctL, hSl_crL, hI_dz,
          hI_perm, hI_ext, hI_rsn, hI_vlp, hI_nl, hI_un, hmL⟩ := hinv2.on_true rfl
        have hwsL : wstkPtr = hL.watch_stk :=
          hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_L.cfg).symm
        have hendL : ed2.toNat = off2.toNat + watchSize vsL.watch_vec notLit32.toNat := by
          have := invL.split_w.off_eq; have := invL.split_w.sz_eq
          have := invL.split_w.sz_pos; omega
        have hnl_on_sl : ∃ k < hSlice0.trail_end.toNat,
            (vsInit0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
          obtain ⟨k, hk, heq⟩ := hnl_on
          exact ⟨k, Nat.lt_of_lt_of_le hk hI_ext.trail_end_ge,
            trail_getD_congr (hI_ext.trail_pres k hk) heq⟩
        have hnl_lvlL : nl_lvl = vsL.level[notLit32.toNat / 2]?.getD 0#32 := by
          obtain ⟨k, hk, heq⟩ := hnl_on
          have hpres1 := hI_ext.level_pres k hk
          have hpres2 := invL.trail_ext.level_pres k (Nat.lt_of_lt_of_le hk hI_ext.trail_end_ge)
          have heq2 : (vsInit0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
            rw [hI_ext.trail_pres k hk]; exact heq
          rw [heq, nat_xor1_div2] at hpres1; rw [heq2, nat_xor1_div2] at hpres2
          rw [hnl_lvl, ← hpres1, ← hpres2]
        let Inv3 : OvfJ3BeyondSt → Mem 64 → Prop := fun s m3 =>
          if s.ovf then
            ∃ (w0 : BitVec 32) (st_p : PropInnerState) (hM_o h_o : FullHdr) (vs_o : ArrVals),
              p2.toNat ≤ st_p.p.toNat ∧ st_p.p.toNat + 2 ≤ ed2.toNat ∧ s.te = st_p.tend ∧
              s.ua = st_p.unass ∧ s.uf = st_p.unfl ∧ s.p = st_p.p + 2#64 ∧ s.q = st_p.q ∧
              s.di = st_p.di ∧ hM_o.confl_lit0 = hMemL.confl_lit0 ∧
              hM_o.confl_lit1 = hMemL.confl_lit1 ∧ PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0
                hM_o h_o vs_o notLit32 w0 s.cr s.oth s.rep off2.toNat ed2.toNat s.ri
                { st_p with ticks := s.tk, p := st_p.p + 2#64 } R m3
          else p2.toNat ≤ s.p.toNat ∧ s.p.toNat ≤ ed2.toNat ∧
            ∃ hMem' h' vs', PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
              s.te s.ua s.uf s.tk off2 s.p s.q ed2 s.di 0#64 hMem' h' vs' R m3
        refine wp_join_state
          (ts := [i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32, i64])
          OvfJ3BeyondSt.proj Inv3 ?_ ?_
        · intro _ s3 m3 hinv3; rw [Blocks.get_here]
          let Inv4 : OvfJ4St → Mem 64 → Prop := fun s4 m4 =>
            ovfMeasure s4.ed s4.p s3.ovf < ovfMeasure ed2 p2 true ∧
            PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
              s3.te s3.ua s3.uf s3.tk s4.off s4.p s4.q s4.ed s4.di 0#64 s3.ovf R m4
          refine wp_join_state (ts := [i64, i64, i64, i64, i64, i64]) OvfJ4St.proj Inv4
            (fun _ s4 m4 ⟨hmeas4, hinv4⟩ => by
              rw [Blocks.get_here]
              exact hj2 ⟨s3.te, s3.ua, s3.uf, s3.tk, s4.off, s4.p, s4.q, s4.ed, s4.di, s3.ovf⟩
                m4 hmeas4 hinv4)
            (fun _ hJ4 => by
              dsimp only [OvfJ3BeyondSt.proj, Prod.fst, Prod.snd, Inv3] at hinv3 ⊢
              cases hovf3 : s3.ovf <;> rw [hovf3] at hinv3
              · obtain ⟨_, _, hMem', h', vs', hj1'⟩ := hinv3
                unfold ovfFlushHandleNewExpr
                have hlt_m : ovfMeasure ed2 s3.p false < ovfMeasure ed2 p2 true := by
                  simp only [ovfMeasure, Bool.false_eq_true, ↓reduceIte]; omega
                exact ⟨fun h => absurd h (by decide), fun _ =>
                  hJ4 ⟨off2, s3.p, s3.q, ed2, s3.di, 0#64⟩ m3 (by
                    dsimp only [Inv4]; rw [hovf3]
                    exact ⟨hlt_m, ⟨hnl_on, fun _ => ⟨hMem', h', vs', hj1', by decide⟩,
                      fun ht => by cases ht⟩⟩)⟩
              · obtain ⟨w0, st_p, hM_o, h_o, vs_o, hp_ge, hlt2, hte, hua, huf, hp3, hq3, hdi3,
                  hc0_o, hc1_o, hox⟩ := hinv3
                let st3 : PropInnerState := { st_p with ticks := s3.tk, p := st_p.p + 2#64 }
                have hpM_o := hpS.trans hox.inv_ovf.mem_pres
                have hM_st_o := hox.inv_ovf.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL
                have hpH_o := hpS.trans hox.inv_ovf.hdr_pres
                have hp3_eq : (st_p.p + 2#64).toNat = st_p.p.toNat + 2 := by
                  have := propSearchHdrBounds_wcap_lt32 hox.inv_ovf.bounds
                  have := hox.inv_ovf.bounds.dense.wlen_le
                  have := SplitWatchesInv.end_le_wlen hox.inv_ovf.split_w hox.inv_ovf.not_lt
                  exact bv64_add2_toNat (by omega)
                rw [hte, hua, huf, hp3, hq3, hdi3]
                refine ovfFlushHandleNew_of_old (ovfFlushHandleExpr_wp (st := st3) hFlushWatches
                  hPushOvf (hctx_ar.trans (congrArg FullHdrCfg.arena hpH_o.cfg).symm)
                  (hm_ctx.trans (congrArg FullHdrCfg.watch_vec hpH_o.cfg).symm)
                  (hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_o.cfg).symm)
                  hnl64 rfl rfl rfl rfl rfl (fun _ => hox) (fun hf => by cases hf)
                  (fun hM2 h2 vs3 m4 off1 p1 q1 ed1 _ hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3 hte3
                      hrs3 hvlp3 hun3 hdl3 hsub4 hm4 => by
                    have hstep := ovf_j2_step_ok hnl_on hox.inv_ovf hpS hpM_o hpH_o hSl_al hSl_cv
                      hSl_cl hSl_uf hSl_ua (hc0_o.trans hM_c0L) (hc1_o.trans hM_c1L) hSl_c0L hSl_c1L
                      hSl_stL hM_st_o hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl
                      hox.no_large_absurd hI_un hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3 hte3 hrs3
                      hvlp3 hun3 hdl3 hm4
                    have hmeas4 : ovfMeasure ed1 p1 true < ovfMeasure ed2 p2 true := by
                      dsimp only [ovfMeasure, st3] at hsub4 ⊢; rw [hp3_eq] at hsub4; omega
                    exact hJ4 ⟨off1, p1, q1, ed1, 0#64, 0#64⟩ m4 (by
                      dsimp only [Inv4]; rw [hovf3]
                      exact ⟨hmeas4, by rw [hte, hua, huf]; exact hstep⟩))
                  (fun hM2 h2 vs3 m4 off1 p1 q1 ed1 _ heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3 hun3 har3
                      hdl3 htrl3 hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4 =>
                    hJ1 st3.tend st3.unass st3.unfl st3.ticks off1 p1 (q1 + 2#64) ed1 0#64 2#64
                      true hM2 h2 vs3 m4 (ovf_j1_from_oom hox.inv_ovf hpS hpM_o hpH_o hSl_al hSl_cv
                        hSl_cl hSl_uf hSl_ua (hc0_o.trans hM_c0L) (hc1_o.trans hM_c1L) hSl_c0L
                        hSl_c1L hSl_stL hM_st_o hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp
                        hI_nl hox.no_large_absurd hI_un heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3 hun3
                        har3 hdl3 htrl3 hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4))))
        · intro _ hJ3; rw [← hstop]
          refine innerLoopNewExpr_wp hDeact invL hwsL hendL hnl_lvlL hnl_on_sl hign_arg hign_mode
            hno_ign hmL ?_ (fun hc => by rw [hstop] at hc; cases hc)
            (fun hc => by rw [hstop] at hc; cases hc) ?_
          · intro hMem' h' vs' st' m' inv' hc0' hc1' hp_eq hm'
            rw [hstop]
            have hj1_e := ovf_j1_from_inner rfl rfl inv' hpS (hpS.trans inv'.mem_pres)
              (hpS.trans inv'.hdr_pres) hSl_al hSl_cv hSl_cl hSl_uf hSl_ua
              (hc0'.trans hM_c0L) (hc1'.trans hM_c1L) hSl_c0L hSl_c1L hSl_stL
              (inv'.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL) hSl_ctL hSl_crL
              hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un hm'
            exact hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di, false,
              0#32, 0#32, 0#32, 0#64⟩ m' (by
                dsimp only [Inv3]
                exact ⟨hp_eq ▸ invL.split_w.p_le_end, by rw [hp_eq]; exact Nat.le_refl _,
                  hMem', h', vs', hj1_e⟩)
          · intro hM_o h' vs' st_p tk2 w0 other repl cref ri m' hp_ge hlt2 hox hc0_o hc1_o
            exact hJ3 ⟨st_p.tend, st_p.unass, st_p.unfl, tk2, st_p.p + 2#64, st_p.q, st_p.di,
              true, repl, other, cref, ri⟩ m' (by
                dsimp only [Inv3]
                exact ⟨w0, st_p, hM_o, h', vs', hp_ge, hlt2, rfl, rfl, rfl, rfl, rfl, rfl,
                  hc0_o, hc1_o, hox⟩))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem kissat_propagate_beyond_conflicts_body_eq (hp : BitVec 64) :
    @kissat_propagate_beyond_conflicts_body Val Cont (hp, ()) =
      propEntryNewExpr modeBeyond (Arg.imm 0xFFFFFFFF#64)
        (postOvfFlushLoopBeyondNewExpr modeBeyond.dynProb modeBeyond.hasReplSelf true
          (Arg.imm 0xFFFFFFFF#64)) hp := by
  rfl

/-- FrameCalc WP soundness proof for `kissat_propagate_beyond_conflicts`. -/
public theorem kissat_propagate_beyond_conflicts_wp (Γ : Env)
    (hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hAddTicks : Γ.Has "kissat_add_ticks" addTicksSpec)
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec) :
    ∀ a m Q X, propagateBeyondConflictsSpec a m Q X →
      Func.wp Γ kissat_propagate_beyond_conflicts_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hcw, hwat, hnd, hdm, hm, hQ⟩
  unfold Func.wp; rw [kissat_propagate_beyond_conflicts_body_eq]
  exact propEntryNewExpr_wp (mode := modeBeyond) (hasIgnoreCheck := true)
    (ignoreArg := Arg.imm 0xFFFFFFFF#64) (ignoreVal := 0xFFFFFFFF#64)
    hWm (fun _ => hAddTicks) hFlushSlow
    (fun hwv har hws hnl hinv hpM hc0 hc1 hst hnlv hnon him hni hm0 hj1 =>
      postOvfFlushLoopBeyondNewExpr_wp hFlushWatches hPushOvf hDeact hwv har hws hnl rfl hinv hpM
        hc0 hc1 hst hnlv hnon (Or.inr rfl) him hni hm0 hj1)
    hm6 hb hl hcw hwat hnd hdm (fun ht => by cases ht) rfl (Or.inr rfl) (fun _ _ => rfl)
    (fun hf => by cases hf) hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
