/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ResolventPairHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_generate_resolvent_pair_lit`
(`Proofs.Eliminate.kissat_generate_resolvent_pair_lit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat Ref Spec Spec.Dense Spec.Forward Spec.Gates Spec.Limits
open LeanQbe.T.Examples.Kissat.Proofs.Common
  Spec.Eliminate Src.Eliminate Proofs.Dense Proofs.Forward Proofs.Eliminate.ResolventPair

local macro "rh_close" h:ident : tactic =>
  `(tactic| simpa only [RH0, RH, ResHeap, resHdr, hdr_ag, hdr_tl, fhdr_tl_idem,
    FullHdr.set_arena_garbage, FullHdr.set_num_irred, FullHdr.set_num_redundant,
    FullHdr.set_tmp_len, FullHdr.At, g0, sep_assoc] using $h)
local macro "jmp_join" h:ident : tactic =>
  `(tactic| (rintro _ st m' hinv; rw [Blocks.get_here, wp_jump]; exact $h st m' hinv))
local macro "b7a" : tactic => `(tactic| (simp only [bv32_and_7fffffff_toNat] at *; assumption))

/-! ## 2. Large `nc` Positive Literal Garbage Marking & Heap Push (`ng_wp`) -/

section
variable {τ : List Ty} {Γ : Env} {X : XPost} {hp : B64} {F_cur : LLN}
  {h : FullHdr} {vs : ArrVals} {R : M64}
private noncomputable abbrev qZ64 (x : B32) (k : Val i64 → EC τ) : EC τ :=
  qL ⟨OpCode.zext 32 64, (qV x, ())⟩ fun p => k p.fst
private noncomputable abbrev qOp32 (c : OpCode [i32, i32] [i32]) (x imm : B32)
    (k : Val i32 → EC τ) : EC τ := qL ⟨c, (qV x, qI imm, ())⟩ fun p => k p.fst
private noncomputable abbrev qIdx32 (b : B64) (i : B32) (k : Val i64 → EC τ) : EC τ :=
  qZ64 i fun p1 => qL ⟨OpCode.mul i64, (qV p1, qI 4, ())⟩ fun p2 =>
  qL ⟨OpCode.add i64, (qV b, qV p2.fst, ())⟩ fun p3 => k p3.fst
private noncomputable abbrev qLd32 (b : B64) (i : B32) (k : Val i32 → EC τ) : EC τ :=
  qIdx32 b i fun p => Expr.load i32 (qV p) k
private noncomputable abbrev qSt32 (b : B64) (i v : B32) (k : EC τ) : EC τ :=
  qIdx32 b i fun p => Expr.store (@Arg.var Val i32 v) (qV p) k
private noncomputable abbrev qSz32 (ar_p : B64) (c : B32) (k : Val i32 → EC τ) : EC τ :=
  qZ64 c fun p1 => qL ⟨OpCode.add i64, (qV p1, qI 2, ())⟩ fun p2 =>
  qL ⟨OpCode.mul i64, (qV p2.fst, qI 4, ())⟩ fun p3 =>
  qL ⟨OpCode.add i64, (qV ar_p, qV p3.fst, ())⟩ fun p4 => Expr.load i32 (qV p4.fst) k
private noncomputable abbrev qOffLd32 (ar_p : B64) (b i : B32) (k : Val i32 → EC τ) : EC τ :=
  qZ64 b fun p1 => qL ⟨OpCode.add i64, (qV p1, qI 3, ())⟩ fun p2 => qZ64 i fun p3 =>
  qL ⟨OpCode.add i64, (qV p2.fst, qV p3, ())⟩ fun p4 =>
  qL ⟨OpCode.mul i64, (qV p4.fst, qI 4, ())⟩ fun p5 =>
  qL ⟨OpCode.add i64, (qV ar_p, qV p5.fst, ())⟩ fun p6 => Expr.load i32 (qV p6.fst) k
private noncomputable abbrev qIdx8 (b : B64) (i : B32) (k : Val i64 → EC τ) : EC τ :=
  qZ64 i fun p1 => qL ⟨OpCode.add i64, (qV b, qV p1, ())⟩ fun p2 => k p2.fst
private noncomputable abbrev qLd8 (b : B64) (i : B32) (k : Val i8 → EC τ) : EC τ :=
  qIdx8 b i fun p => Expr.load i8 (qV p) k
private noncomputable abbrev qSt8 (b : B64) (i v : B32) (k : EC τ) : EC τ :=
  qIdx8 b i fun p => qL ⟨OpCode.trunc 32 8, (qI v, ())⟩ fun v => Expr.store (qV v.fst) (qV p) k
private noncomputable abbrev qCmp32 (op : CmpOp) (a b : Arg Val i32) (k : Val .bool → EC τ) :
    EC τ := qL ⟨OpCode.cmp op i32 .bool (by decide), (a, b, ())⟩ fun r => k r.fst
private noncomputable abbrev qCmp8 (ext : OpCode [i8] [i32]) (op : CmpOp) (ld : B8) (v : B32)
    (k : Val .bool → EC τ) : EC τ := qL ⟨OpCode.trunc 32 8, (qI v, ())⟩ fun c =>
  qL ⟨ext, (qV ld, ())⟩ fun a => qL ⟨ext, (qV c.fst, ())⟩ fun b => qCmp32 op (qV a.fst) (qV b.fst) k
private noncomputable abbrev qGrp (s : List Ty) (b : Tup Val s → EC τ) (k : Cont s → EC τ) :
    EC τ := Expr.group (sig := [s]) (fun _ => Blocks.cons b Blocks.nil) fun Js => k Js.fst
private noncomputable abbrev qLoop (s : List Ty) (b : Cont s → Tup Val s → EC τ)
    (init : Tup (Arg Val) s) : EC τ :=
  Expr.group (sig := [s]) (fun Js => Blocks.cons (b Js.fst) Blocks.nil) fun Js => qJ Js.fst init
private noncomputable def hpE (hp scr_p : B64) (hidx v : B32) (J : Cont []) : EC τ :=
  qIdx32 scr_p hidx fun dst => qIdx32 scr_p hidx fun src => Expr.load i32 (qV src) fun ld =>
  qZ64 ld fun p38 => Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
    (qV hp, qV p38, qV v, ()) fun p => qL ⟨OpCode.trunc 64 32, (qV p.fst, ())⟩ fun p =>
  Expr.store (qV p.fst) (qV dst) (qJ J ())
private theorem hp_wp {Q : Post τ} (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (ag ni nr : B64) (hidx v : B32) (lm : L8) (fl ar ws1 : L32) (ss : L64) (scr tmp : L32)
    (m0 : Mem 64) (J : Cont []) (ctx : ResCtx F_cur h vs) (hhidx : hidx.toNat = bveHeapIdx h)
    (hws1 : ws1.length = 2 * h.max_vars.toNat) (hss : ss.length = h.max_vars.toNat)
    (hfr : ScrFrame vs.scratch_buf scr (bveHeapIdx h) (bveHeapIdx h + 1))
    (hhlen : (scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm0 : ResHeap hp h vs R ag ni nr h.tmp_len lm fl ar ws1 ss scr tmp m0)
    (hCont : ∀ (ws1' : L32) (ss' : L64) (scr' : L32) (m' : Mem 64),
      ws1'.length = 2 * h.max_vars.toNat → ss'.length = h.max_vars.toNat →
      ScrFrame vs.scratch_buf scr' (bveHeapIdx h) (bveHeapIdx h + 1) →
      (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      ResHeap hp h vs R ag ni nr h.tmp_len lm fl ar ws1' ss' scr' tmp m' → J () m') :
    wp Γ Q X (hpE hp h.scratch_buf hidx v J) m0 := by
  have h1060 := ctx.h1060; have hsc := ctx.sc; have hmx := ctx.mx; have hcv := ctx.cv
  have hidx_lt : hidx.toNat < scr.length := by
    rw [hfr.1, ctx.scr, hhidx]; unfold bveHeapIdx; split <;> omega
  dsimp only [ResHeap] at hm0; unfold hpE; sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _ (hHPush _ _ _ X ?_); dsimp only [elimHeapPushSpec, vals, Arg.val]
    refine ⟨resHdr h ag ni nr h.tmp_len, vs.watch_vec, vs.watch_stk, vs.q_stamp, ws1, vs.score, ss,
      some vs.work_stk2,
      array (t := i8) h.lit_mark lm ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags fl
      ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆ array (t := i32)
      h.tmp_lits tmp ⋆ R, hp_arrs ctx hws1 hss, ctx.ws2, ctx.hwl,
      by dsimp only [bveOccFrame]; exact sep_hpush.mp hm0, fun hlen' ws1' ss' m2
      hws1' hss' hbd hm2 => ?_⟩
    have hbd' : hlen'.toNat ≤ h.cur_vars.toNat := by
      apply hbd; rw [Common.bv32_setWidth64_toNat, ← hhidx, gD_eq hidx_lt] at *; exact hhlen
    dsimp only [bveOccFrame] at hm2
    have hm2_u := sep_hpush.mpr hm2; clear hm0 hm2; sym => fsteps_nogrp; ftactic =>
      rename_i m3 scr' hscr' _ hm3
      have ⟨hfr', hhlen'⟩ := scr_set_hp hfr ctx.scr h1060 (by omega) hbd'
      refine hCont ws1' ss' scr' m3 hws1' hss' (by rw [hscr', hhidx]; exact hfr')
        (by rw [hscr', hhidx]; exact hhlen') (by rh_close hm3)
private noncomputable def ngE (hp vals_p fl_p ar_p scr_p cv : B64) (nc hidx nsz l nhdr : B32)
    (JJ : Cont []) : EC τ :=
  qOp32 (OpCode.and i32) nhdr 524288 fun p => qCmp32 CmpOp.eq (qV p) (qI 0) fun p =>
  qB (qV p) (Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count" (qV hp, qV nhdr, ())
    fun _ => qIdx32 ar_p nc fun p_ar => qOp32 (OpCode.or i32) nhdr 524288 fun p1 =>
    Expr.store (qV p1) (qV p_ar) (qL ⟨OpCode.add i64, (qV hp, qI 472, ())⟩ fun p =>
    Expr.load i64 (qV p.fst) fun ld => qL ⟨OpCode.add i64, (qV ld, qI 3, ())⟩ fun p =>
    qZ64 nsz fun p2 => qL ⟨OpCode.add i64, (qV p.fst, qV p2, ())⟩ fun p =>
    qL ⟨OpCode.add i64, (qV hp, qI 472, ())⟩ fun p3 => Expr.store (qV p.fst) (qV p3.fst)
      (qLoop [i32] (fun Js1 p => qCmp32 CmpOp.ult (qV p.fst) (qV nsz) fun p4 => qB (qV p4)
        (qOffLd32 ar_p nc p.fst fun ld => qGrp [] (fun _ => qOp32 (OpCode.add i32) p.fst 1
          fun p => qJ Js1 (qV p, ())) fun Js => qCmp32 CmpOp.ne (qV ld) (qV l) fun p =>
          qB (qV p) (qOp32 (OpCode.lshr i32) ld 1 fun p => qGrp [] (fun _ => qJ Js ())
            fun Js => qZ64 p fun p11 => qL ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
              (qV p11, qV cv, ())⟩ fun p12 => qB (qV p12.fst) (qLd32 fl_p p fun ld =>
              qOp32 (OpCode.and i32) ld 1 fun p16 => qCmp32 CmpOp.ne (qV p16) (qI 0) fun p17 =>
              qB (qV p17) (qLd32 fl_p p fun ld => qOp32 (OpCode.and i32) ld 2 fun p21 =>
                qCmp32 CmpOp.eq (qV p21) (qI 0) fun p22 => qB (qV p22) (qZ64 p fun p23 =>
                  qL ⟨OpCode.sext 32 64, (qI 1, ())⟩ fun p24 => qL ⟨OpCode.shl i64,
                    (qV p23, qV p24.fst, ())⟩ fun p25 => qL ⟨OpCode.add i64, (qV vals_p,
                    qV p25.fst, ())⟩ fun p26 => Expr.load i8 (qV p26.fst) fun ld => qCmp8
                    (OpCode.sext 8 32) CmpOp.eq ld 0 fun b30 => qB (qV b30) (qGrp [] (fun _ =>
                    hpE hp scr_p hidx p Js) fun Js => qOp32 (OpCode.and i32) nhdr 4194304 fun p31 =>
                    qCmp32 CmpOp.eq (qV p31) (qI 0) fun p32 => qB (qV p32) (qIdx32 fl_p p fun dst =>
                      qLd32 fl_p p fun ld => qOp32 (OpCode.or i32) ld 16 fun v =>
                      Expr.store (qV v) (qV dst) (qJ Js ())) (qJ Js ())) (qJ Js ())) (qJ Js ()))
                (qJ Js ())) (qJ Js ())) (qJ Js ())) (qJ JJ ())) (qI 0, ())))) (qJ JJ ())
private theorem ng_wp {Q : Post τ} (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) (nc hidx l : B32) (lm : L8)
    (tmp : L32) (m0 : Mem 64) (JJ : Cont []) (ctx : ResCtx F_cur h vs)
    (hcr2 : nc.toNat + 2 < vs.arena.length) (hhidx : hidx.toNat = bveHeapIdx h)
    (hnc_nb : (nc &&& 0x80000000#32) = 0#32) (hnc_ar : nc.toNat < vs.arena.length)
    (hsz_bd : nc.toNat + 3 + (vs.arena[nc.toNat + 2]'hcr2).toNat ≤ vs.arena.length)
    (hhlen : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm0 : RH0 hp h vs R lm tmp m0) (hCont : ∀ g' m', GInv hp h vs R nc lm tmp g' m' → JJ () m') :
    wp Γ Q X (ngE hp h.values h.flags h.arena h.scratch_buf h.cur_vars nc hidx
      (vs.arena[nc.toNat + 2]'hcr2) l (vs.arena[nc.toNat]'hnc_ar) JJ) m0 := by
  have hmx := ctx.mx; have hac := ctx.ac; have hsc := ctx.sc; have hcv := ctx.cv
  have hva := ctx.va; have hg0 := g0_ok h vs ctx.ws1 ctx.ss hhlen nc
  dsimp only [RH0, RH, ResHeap] at hm0; unfold ngE; sym =>
   fsteps_nogrp
   · ftactic =>
      refine wp_call_of_spec _ _ (hDec _ _ _ X ?_); dsimp only [decClauseCountSpec, vals, Arg.val]
      refine ⟨h, _, by dsimp only [FullHdr.At] at hm0 ⊢; simpa only [hdr_self, FullHdr.At,
        sep_assoc] using hm0, fun m1 hm1 => ?_⟩
      obtain ⟨ni1, nr1, hdec_eq⟩ := resHdr_dec h h.arena_garbage h.num_irred h.num_redundant
        h.tmp_len (vs.arena[nc.toNat]'hnc_ar)
      rw [hdr_self] at hdec_eq; rw [hdec_eq] at hm1; clear hm0; sym => fsteps_nogrp; ftactic =>
        rename_i _ ar1 har1 _ _ m2 hm2; let nsz := vs.arena[nc.toNat + 2]'hcr2
        let nhdr := vs.arena[nc.toNat]'hnc_ar; have har1_eq : ar1 = vs.arena.set nc.toNat
          (nhdr ||| 0x00080000#32) := har1
        have har1_len : ar1.length = h.arena_cap.toNat := by
          rw [har1_eq, List.length_set]; exact ctx.ar
        have hgarb1 : GateClausesMarkedGarb (fun i => (nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat)
            vs.arena ar1 := by
          rw [har1_eq]; refine ⟨List.length_set, fun i hi => ?_⟩
          by_cases hin : i = nc.toNat
          · subst hin; rw [List.getElem?_set_self hnc_ar]
            exact Or.inr ⟨⟨hnc_nb, rfl⟩, by rw [gD_eq hnc_ar]⟩
          · rw [List.getElem?_set_ne (Ne.symm hin)]; exact Or.inl rfl
        have hsz_bd1 : nc.toNat + 3 + nsz.toNat ≤ ar1.length := by
          dsimp only [nsz]; rw [har1_len]; omega
        let ag1 := h.arena_garbage + 3#64 + nsz.setWidth 64
        have hm2' : ResHeap hp h vs R ag1 ni1 nr1 h.tmp_len lm vs.flags ar1 vs.work_stk1 vs.sim_sig
            vs.scratch_buf tmp m2 := by
          rw [ResHeap, ← hdr_ag h h.arena_garbage ag1 ni1 nr1 h.tmp_len]
          dsimp only [FullHdr.At]; simpa only [ag1, nsz, FullHdr.At, sep_assoc] using hm2
        clear hm2; let KSt := B32 × L32 × L32 × L64 × L32
        let KInv : KSt → M64 := fun (qk, flK, ws1K, ssK, scrK) mK => qk.toNat ≤ nsz.toNat ∧
          flK.length = h.max_vars.toNat ∧
          GInv hp h vs R nc lm tmp ⟨ag1, ni1, nr1, flK, ar1, ws1K, ssK, scrK⟩ mK
        refine wp_while_state1 (t := i32) (α := KSt) (fun s => s.1)
          (fun s => nsz.toNat - s.1.toNat) KInv ?_ ?_
        · intro _ hK; sym => fsteps_nogrp; ftactic =>
            exact hK (0#32, vs.flags, vs.work_stk1, vs.sim_sig, vs.scratch_buf) m2
              ⟨by simp, ctx.fl, ⟨hg0.fl_rel, hgarb1, hg0.scr_fr, hhlen, ctx.ws1, ctx.ss⟩, hm2'⟩
        rintro _ ⟨qk, flK, ws1K, ssK, scrK⟩ mK ⟨hqk_le, hflK, hokK, hmK⟩ hK
        rw [Blocks.get_here]; dsimp only [RH, ResHeap] at hmK ⊢; sym =>
         fsteps_nogrp
         · ftactic =>
            have hqk_lt : qk.toNat < nsz.toNat := by assumption
            have hqk1_n := bv1_add hqk_lt (BitVec.isLt nsz); let SSt := L32 × L32 × L64 × L32
            let S0 : SSt := (flK, ws1K, ssK, scrK); let SInv : SSt → M64 :=
              fun (flS, ws1S, ssS, scrS) mS => flS.length = h.max_vars.toNat ∧
                GInv hp h vs R nc lm tmp ⟨ag1, ni1, nr1, flS, ar1, ws1S, ssS, scrS⟩ mS
            have hS0 : SInv S0 mK := ⟨hflK, hokK, hmK⟩
            refine wp_join_state (ts := []) (α := SSt) (fun _ => ()) SInv (by
              rintro _ ⟨flS, ws1S, ssS, scrS⟩ mS hS; rw [Blocks.get_here]
              sym => fsteps_nogrp; ftactic =>
                exact hK (qk + 1#32, flS, ws1S, ssS, scrS) mS
                  (by dsimp only; rw [hqk1_n]; omega) ⟨by rw [hqk1_n]; omega, hS⟩) ?_
            intro _ hJs; sym =>
             fsteps_nogrp
             · ftactic =>
                refine wp_join_state (ts := []) (α := SSt) (fun _ => ()) SInv (by jmp_join hJs) ?_
                intro _ hJu; sym =>
                 fsteps_nogrp
                 · ftactic =>
                    refine wp_join_state (ts := []) (α := L32) (fun _ => ())
                      (fun flF mF => flF.length = h.max_vars.toNat ∧ BveFlagsRel vs.values vs.flags
                        flF ∧ ResHeap hp h vs R ag1 ni1 nr1 h.tmp_len lm flF ar1 ws1K ssK scrK tmp
                        mF) (by
                      rintro _ flF mF ⟨hflF, hfrelF, hmF⟩; rw [Blocks.get_here]; dsimp only
                      exact hp_wp hHPush ag1 ni1 nr1 hidx _ lm flF ar1 ws1K ssK scrK tmp mF _ ctx
                        hhidx hokK.ws1_l hokK.ss_l hokK.scr_fr hokK.hlen hmF
                        fun ws1' ss' scr' m' h1'
                        h2' h3' h4' h5' => hJu (flF, ws1', ss', scr') m'
                        ⟨hflF, ⟨hfrelF, hokK.garb, h3', h4', h1', h2'⟩, h5'⟩) ?_
                    intro _ hJf; sym =>
                     fsteps_nogrp
                     · ftactic =>
                        rename_i mF flF hflF _ hmF
                        let uv := (ar1[nc.toNat + qk.toNat + 3]'(by omega)).toNat / 2
                        have huv_lt : uv < h.cur_vars.toNat := by assumption
                        have h2_lt : 2 * uv < vs.values.length := by omega
                        have hval0 : vs.values[2 * uv]?.getD 0#8 = 0#8 := by
                          rw [gD_eq h2_lt]; exact sx32_z (by assumption)
                        refine hJf flF mF ⟨by rw [hflF, List.length_set]; exact hflK, by
                          rw [hflF]; exact fl_rel_set hokK.fl_rel
                            (by rw [hflK]; exact Nat.lt_of_lt_of_le huv_lt hcv) hval0,
                          by simpa only [sep_assoc] using hmF⟩
                     · ftactic => exact hJf flK mK ⟨hflK, hokK.fl_rel, hmK⟩
                 · ftactic => exact hJu S0 mK hS0
                 · ftactic => exact hJu S0 mK hS0
                 · ftactic => exact hJu S0 mK hS0
                 · ftactic => exact hJu S0 mK hS0
             · ftactic => exact hJs S0 mK hS0
         · ftactic => exact hCont ⟨ag1, ni1, nr1, flK, ar1, ws1K, ssK, scrK⟩ mK ⟨hokK, hmK⟩
   · ftactic => exact hCont (g0 h vs) m0 ⟨hg0, hm0⟩

/-! ## 3. Phase 1 (`p1_wp`) and Phase 3 + Cleanup (`p3_cln_wp`) -/

private noncomputable def p1LgE (vals_p lm_p ar_p : B64) (l0 pc : B32) (J1 : Cont []) : EC τ :=
  qSz32 ar_p pc fun ld7 => qLoop [i32] (fun Js1 p => qCmp32 CmpOp.ult (qV p.fst) (qV ld7) fun p2 =>
    qB (qV p2) (qOffLd32 ar_p pc p.fst fun ld => qGrp [] (fun _ => qOp32 (OpCode.add i32)
      p.fst 1 fun p => qJ Js1 (qV p, ())) fun Js => qCmp32 CmpOp.ne (qV ld) (qV l0) fun p =>
      qB (qV p) (qLd8 vals_p ld fun ld8 => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld8 0 fun b =>
        qB (qV b) (qSt8 lm_p ld 1 (qJ Js ())) (qJ Js ())) (qJ Js ())) (qJ J1 ())) (qI 0, ())
private noncomputable def p1E (vals_p lm_p ar_p : B64) (l0 pc : B32) (J1 : Cont []) : EC τ :=
  qOp32 (OpCode.and i32) pc 2147483648 fun p => qCmp32 CmpOp.ne (qV p) (qI 0) fun p =>
  qB (qV p) (qOp32 (OpCode.and i32) pc 2147483647 fun p => qGrp [] (fun _ => qJ J1 ()) fun Js =>
    qLd8 vals_p p fun ld => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld 0 fun b =>
    qB (qV b) (qSt8 lm_p p 1 (qJ Js ())) (qJ Js ())) (p1LgE vals_p lm_p ar_p l0 pc J1)
private theorem p1_lg_wp {Q : Post τ} (l0 pc : B32) (m : Mem 64) (J1 : Cont [])
    (ctx : ResCtx F_cur h vs) (hclr : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hpc_nb : (pc &&& 0x80000000#32) = 0#32)
    (hnsat : ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat → vs.values[l]?.getD 0#8 ≠ 1#8)
    (hm0 : RH0 hp h vs R vs.lit_mark vs.tmp_lits m)
    (hJ1 : ∀ lm1 m1, P1Inv hp F_cur h vs R l0 pc lm1 m1 → J1 () m1) :
    wp Γ Q X (p1LgE h.values h.lit_mark h.arena l0 pc J1) m := by
  have ha := ctx.ha; have hvals := ctx.hvals; have hva_len := ctx.va; have har_len := ctx.ar
  have hmx := ctx.mx; have hac := ctx.ac; have hcv := ctx.cv; have hal := ctx.al
  have hst0 : RLS h vs l0 pc 0 vs.lit_mark vs.tmp_lits := rls_init ctx.lm ctx.tmp hclr
  have h1ok0 : P1Ok h vs l0 pc vs.lit_mark := fun x hx h1 => by
    rw [hclr x hx] at h1; exact absurd h1 (by decide)
  obtain ⟨hC1_eq, _, hpc_ll, hcr2_lt, hbd⟩ := pc_lg_bd (by omega) ha hpc_ok hpc_nb
  have hsz_pc : arenaClauseSize vs.arena pc.toNat = (vs.arena[pc.toNat + 2]'hcr2_lt).toNat := by
    unfold arenaClauseSize; rw [gD_eq hcr2_lt]
  let P1L : Nat → L8 → Mem 64 → Prop := fun n lmJ mJ => RLS h vs l0 pc 0 lmJ vs.tmp_lits ∧
    P1Ok h vs l0 pc lmJ ∧ (∀ j < n, let x := (vs.arena[pc.toNat + 3 + j]?.getD 0#32).toNat
      x ≠ l0.toNat → vs.values[x]?.getD 0#8 = 0#8 → lmJ[x]?.getD 0#8 = 1#8) ∧
    (∀ j < n, cov F_cur l0.toNat lmJ vs.tmp_lits 0 (vs.arena[pc.toNat + 3 + j]?.getD 0#32).toNat) ∧
    RH0 hp h vs R lmJ vs.tmp_lits mJ
  dsimp only [RH0, RH, ResHeap] at hm0; unfold p1LgE; sym => fsteps_nogrp; ftactic =>
    refine wp_while_state1 (t := i32) (α := B32 × L8) (fun s => s.1)
      (fun s => (vs.arena[pc.toNat + 2]'hcr2_lt).toNat - s.1.toNat)
      (fun (iL, lmL) mL => iL.toNat ≤ (vs.arena[pc.toNat + 2]'hcr2_lt).toNat ∧ P1L iL.toNat lmL mL)
      ?_ ?_
    · intro _ hL; sym => fsteps_nogrp; ftactic =>
        exact hL (0#32, vs.lit_mark) m
          ⟨by simp, hst0, h1ok0, fun _ hj => by simp at hj, fun _ hj => by simp at hj, hm0⟩
    rintro _ ⟨iL, lmL⟩ mL ⟨hi_le, hstL, h1okL, hmkL, hcovL, hmL⟩ hL
    rw [Blocks.get_here]; dsimp only
    have hlmL_len := hstL.lm_len; sym =>
     fsteps_nogrp
     · ftactic =>
        have hi_lt : iL.toNat < (vs.arena[pc.toNat + 2]'hcr2_lt).toNat := by assumption
        obtain ⟨hcr3i, hi1_n, hl_lt, hl_va, hl_lm, _, _, hl_get⟩ :=
          lg_it_bd hcv hva_len hlmL_len hpc_ll hcr2_lt hbd hi_lt
        let nl := vs.arena[pc.toNat + iL.toNat + 3]'hcr3i
        have hl_mem : nl.toNat ∈ arenaClauseLits vs.arena pc.toNat := by
          rw [arenaClauseLits_mem_iff (by rw [hsz_pc]; exact hbd)]
          exact ⟨iL.toNat, by rw [hsz_pc]; exact hi_lt, by rw [hl_get]⟩
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state (ts := []) (α := L8) (fun _ => ()) (P1L (iL.toNat + 1)) (by
            rintro _ lmJ mJ ⟨hstJ, h1okJ, hmkJ, hcovJ, hmJ⟩; rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic =>
              exact hL (iL + 1#32, lmJ) mJ (by dsimp only; rw [hi1_n]; omega)
                ⟨by rw [hi1_n]; omega, hstJ, h1okJ, by rw [hi1_n]; exact hmkJ,
                 by rw [hi1_n]; exact hcovJ, hmJ⟩) ?_
          intro _ hJ; sym =>
           fsteps_nogrp
           · ftactic =>
              rename_i m2 lm2 hlm2 _ hm2; have hne_l0 := bv_ne_nat (by assumption : nl ≠ l0)
              obtain ⟨hst2', h1ok2'⟩ := p1_mark hstL h1okL (by omega) hl_va (by assumption)
                ((pLits_nb hpc_nb).symm ▸ hl_mem) (fun _ => hne_l0)
              refine hJ lm2 m2 ⟨hlm2 ▸ hst2', hlm2 ▸ h1ok2', ?_, ?_, by rh_close hm2⟩
              · rw [hlm2]; exact step_j_lm (fun x b => x ≠ l0.toNat → vs.values[x]?.getD 0#8 = 0#8 →
                  b = 1#8) hl_lm hl_get (fun _ _ => rfl) hmkL
              · exact step_j_lt (cov F_cur l0.toNat lm2 vs.tmp_lits 0)
                  (fun j hj => hlm2 ▸ cov_m1 hl_lm (hcovL j hj)) hl_get
                  (by unfold cov; rw [hlm2, gD_ss hl_lm]; exact Or.inr (Or.inl rfl))
           · ftactic =>
              have hfals := vals_f_ne1 hvals hl_lt hl_va
                (hnsat _ hl_mem (bv_ne_nat (by assumption : nl ≠ l0))) (by assumption)
              have hv_nz := sx32_ne0 hl_va (by assumption)
              exact hJ lmL mL ⟨hstL, h1okL,
                step_j_lt (fun x => x ≠ l0.toNat → vs.values[x]?.getD 0#8 = 0#8 →
                  lmL[x]?.getD 0#8 = 1#8) hmkL hl_get (fun _ hv0 => absurd hv0 hv_nz),
                step_j_lt (cov F_cur l0.toNat lmL vs.tmp_lits 0) hcovL hl_get
                  (Or.inr (Or.inr (Or.inr hfals))), hmL⟩
           · ftactic =>
              have hl_eq0 : nl = l0 := by assumption
              exact hJ lmL mL ⟨hstL, h1okL,
                step_j_lt (fun x => x ≠ l0.toNat → vs.values[x]?.getD 0#8 = 0#8 →
                  lmL[x]?.getD 0#8 = 1#8) hmkL hl_get
                  (fun hne _ => absurd (congrArg BitVec.toNat hl_eq0) hne),
                step_j_lt (cov F_cur l0.toNat lmL vs.tmp_lits 0) hcovL hl_get
                  (Or.inl (congrArg BitVec.toNat hl_eq0)), hmL⟩
     · ftactic =>
        have hi_eq : iL.toNat = (vs.arena[pc.toNat + 2]'hcr2_lt).toNat := by omega
        refine hJ1 lmL mL ⟨hstL, h1okL, fun l hl hv0 => ?_, fun l hl => ?_, hmL⟩
        · rw [pOth_nb hpc_nb, arenaClauseLits_mem_iff (by rw [hsz_pc]; exact hbd)] at hl
          obtain ⟨j, hj, rfl⟩ := hl.1; exact hmkL j (by rw [hi_eq, ← hsz_pc]; exact hj) hl.2 hv0
        · rw [hC1_eq, arenaClauseLits_mem_iff (by rw [hsz_pc]; exact hbd)] at hl
          obtain ⟨j, hj, rfl⟩ := hl; exact hcovL j (by rw [hi_eq, ← hsz_pc]; exact hj)
private theorem p1_wp {Q : Post τ} (l0 pc : B32) (m : Mem 64) (J1 : Cont [])
    (ctx : ResCtx F_cur h vs) (hclr : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hpc_nsat : if (pc &&& 0x80000000#32) ≠ 0#32 then
        vs.values[(pc &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8
      else ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat → vs.values[l]?.getD 0#8 ≠ 1#8)
    (hm0 : RH0 hp h vs R vs.lit_mark vs.tmp_lits m)
    (hJ1 : ∀ lm1 m1, P1Inv hp F_cur h vs R l0 pc lm1 m1 → J1 () m1) :
    wp Γ Q X (p1E h.values h.lit_mark h.arena l0 pc J1) m := by
  have hvals := ctx.hvals; have hmx := ctx.mx; have hcv := ctx.cv
  have hva_len := ctx.va; have hlm_len := ctx.lm; have htmp_len := ctx.tmp
  have hst0 : RLS h vs l0 pc 0 vs.lit_mark vs.tmp_lits := rls_init hlm_len htmp_len hclr
  have h1ok0 : P1Ok h vs l0 pc vs.lit_mark := fun x hx h1 => by
    rw [hclr x hx] at h1; exact absurd h1 (by decide)
  dsimp only [RH0, RH, ResHeap] at hm0; unfold p1E; sym =>
   fsteps_nogrp
   · ftactic =>
      have hpc_bin : (pc &&& 0x80000000#32) ≠ 0#32 := by assumption
      let ot := pc &&& 0x7FFFFFFF#32
      obtain ⟨hC1_eq, hl_lt, hl_va, hl_lm⟩ := pc_bin_bd hcv hva_len hlm_len hpc_ok hpc_bin
      have hnsat : vs.values[ot.toNat]?.getD 0#8 ≠ 1#8 := by
        rw [ite_eq_left hpc_bin] at hpc_nsat; exact hpc_nsat
      refine wp_join_state (ts := []) (α := L8) (fun _ => ()) (P1Inv hp F_cur h vs R l0 pc)
        (by rintro _ lm' m' hinv; rw [Blocks.get_here, wp_jump]; exact hJ1 lm' m' hinv) ?_
      intro _ hJb; sym =>
       fsteps_nogrp
       · ftactic =>
          rename_i m1 lm1 hlm1 _ hm1
          have hlm1' : lm1 = vs.lit_mark.set ot.toNat 1#8 := by
            simpa only [ot, bv32_and_7fffffff_toNat] using hlm1
          obtain ⟨hst1', h1ok1'⟩ := p1_mark hst0 h1ok0 (by omega) hl_va (by b7a)
            ((pLits_bin hpc_bin).symm ▸ List.mem_singleton.mpr rfl) (fun hn => absurd hn hpc_bin)
          refine hJb lm1 m1 ⟨hlm1' ▸ hst1', hlm1' ▸ h1ok1', fun x hx _ => ?_, fun x hx => ?_,
            by rh_close hm1⟩
          · rw [pOth_bin hpc_bin] at hx; subst hx; rw [hlm1', gD_ss hl_lm]
          · rw [hC1_eq] at hx; rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl
            rw [List.mem_singleton.mp hx', hlm1']; unfold cov
            rw [gD_ss hl_lm]; exact Or.inr (Or.inl rfl)
       · ftactic =>
          have hfals := vals_f_ne1 hvals hl_lt hl_va hnsat (by b7a)
          have hv_nz := sx32_ne0 (l := pc.toNat % 2 ^ 31)
            (by simpa only [← bv32_and_7fffffff_toNat] using hl_va) (by assumption)
          rw [← bv32_and_7fffffff_toNat] at hv_nz
          refine hJb vs.lit_mark m ⟨hst0, h1ok0, fun x hx hv0 => ?_, fun x hx => ?_, hm0⟩
          · rw [pOth_bin hpc_bin] at hx; subst hx; exact absurd hv0 hv_nz
          · rw [hC1_eq] at hx; rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl
            rw [List.mem_singleton.mp hx']; exact Or.inr (Or.inr (Or.inr hfals))
   · ftactic =>
      have hpc_nb : (pc &&& 0x80000000#32) = 0#32 := by assumption
      have hnsat : ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
          vs.values[l]?.getD 0#8 ≠ 1#8 := by
        rw [ite_eq_right (fun hn => hn hpc_nb)] at hpc_nsat; exact hpc_nsat
      exact p1_lg_wp l0 pc m J1 ctx hclr hpc_ok hpc_nb hnsat hm0 hJ1
private noncomputable def p3RetE (hp lm_p tmp_p : B64) (rl3 : B32) (taut ul : Bool) : EC [i32] :=
  qLoop [i32] (fun Js p3 => qCmp32 CmpOp.ult (qV p3.fst) (qV rl3) fun p4 => qB (qV p4)
    (qLd32 tmp_p p3.fst fun ld => qSt8 lm_p ld 0
      (qOp32 (OpCode.add i32) p3.fst 1 fun p => qJ Js (qV p, ())))
    (qZ64 rl3 fun p => qL ⟨OpCode.add i64, (qV hp, qI 192, ())⟩ fun p5 =>
      Expr.store (qV p) (qV p5.fst) (qB (qV taut) (Expr.ret (qI 0, ()))
        (qGrp [i32] (fun p => Expr.ret (qV p.fst, ()))
          fun Js => qB (qV ul) (qJ Js (qI 2, ())) (qJ Js (qI 1, ())))))) (qI 0, ())
private noncomputable def p3C1E (ar_p lm_p : B64) (pc : B32) (Jc : Cont []) : EC τ :=
  qOp32 (OpCode.and i32) pc 2147483648 fun p => qCmp32 CmpOp.ne (qV p) (qI 0) fun p =>
  qB (qV p) (qOp32 (OpCode.and i32) pc 2147483647 fun p => qSt8 lm_p p 0 (qJ Jc ()))
    (qSz32 ar_p pc fun ld => qLoop [i32] (fun Js1 p => qCmp32 CmpOp.ult (qV p.fst) (qV ld)
      fun p2 => qB (qV p2) (qOffLd32 ar_p pc p.fst fun ld => qSt8 lm_p ld 0
        (qOp32 (OpCode.add i32) p.fst 1 fun p => qJ Js1 (qV p, ()))) (qJ Jc ())) (qI 0, ()))
private noncomputable def p3PcE (vals_p ar_p lm_p tmp_p : B64) (l0 pc rl : B32)
    (JsOut : Cont [i32]) : EC τ := qSz32 ar_p pc fun ld => qLoop [i32, i32] (fun Js1 p =>
  qCmp32 CmpOp.ult (qV p.snd.fst) (qV ld) fun p1 => qB (qV p1) (qOffLd32 ar_p pc p.snd.fst
    fun ld => qGrp [i32] (fun p8 => qOp32 (OpCode.add i32) p.snd.fst 1 fun q => qJ Js1 (qV p8.fst,
      qV q, ())) fun Js => qCmp32 CmpOp.ne (qV ld) (qV l0) fun p8 => qB (qV p8) (qLd8 vals_p ld
      fun ld1 => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld1 0 fun p14 => qB (qV p14) (qLd8 lm_p ld
        fun ld2 => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld2 1 fun p20 => qB (qV p20) (qSt8 lm_p ld 3
          (qSt32 tmp_p p.fst ld (qOp32 (OpCode.add i32) p.fst 1 fun q => qJ Js (qV q, ()))))
          (qJ Js (qV p.fst, ()))) (qJ Js (qV p.fst, ()))) (qJ Js (qV p.fst, ())))
    (qJ JsOut (qV p.fst, ()))) (qV rl, qI 0, ())
private noncomputable def p3ClnE (hp vals_p ar_p lm_p tmp_p : B64) (l0 pc rl : B32) (taut : Bool) :
    EC [i32] := qGrp [i32] (fun p => qGrp [.bool] (fun p1 => qGrp [] (fun _ =>
  p3RetE hp lm_p tmp_p p.fst taut p1.fst) fun Js => p3C1E ar_p lm_p pc Js) fun Js => qB (qV taut)
  (qJ Js (qI false, ())) (qCmp32 CmpOp.eq (qV p.fst) (qI 1) fun p => qB (qV p)
    (qL ⟨OpCode.sext 32 64, (qI 0, ())⟩ fun p => qL ⟨OpCode.mul i64, (qV p.fst, qI 4, ())⟩ fun p =>
      qL ⟨OpCode.add i64, (qV tmp_p, qV p.fst, ())⟩ fun p => Expr.load i32 (qV p.fst) fun ld =>
      qLd8 lm_p ld fun ld => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld 3 fun b => qB (qV b)
        (qJ Js (qI true, ())) (qJ Js (qI false, ()))) (qJ Js (qI false, ())))) fun Js =>
  qB (qV taut) (qJ Js (qV rl, ())) (qGrp [i32] (fun p => qJ Js (qV p.fst, ())) fun Js =>
    qOp32 (OpCode.and i32) pc 2147483648 fun p => qCmp32 CmpOp.ne (qV p) (qI 0) fun p => qB (qV p)
      (qOp32 (OpCode.and i32) pc 2147483647 fun p => qGrp [i32] (fun p => qJ Js (qV p.fst, ()))
        fun Js => qLd8 vals_p p fun ld => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld 0 fun b =>
        qB (qV b) (qLd8 lm_p p fun ld => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld 1 fun b =>
          qB (qV b) (qSt8 lm_p p 3 (qSt32 tmp_p rl p (qOp32 (OpCode.add i32) rl 1 fun p =>
            qJ Js (qV p, ())))) (qJ Js (qV rl, ()))) (qJ Js (qV rl, ())))
      (p3PcE vals_p ar_p lm_p tmp_p l0 pc rl Js))
private theorem u8_ne1 {b : B8} (hn : ¬ BitVec.setWidth 32 b = 1#32) : b ≠ 1#8 :=
  fun hb => hn (by rw [hb]; rfl)
private theorem recC_lt {cv al lit : Nat} {ar : L32} {w : B32} (ha : ArenaClausesInv F_cur cv al ar)
    (hb : BveEntryOk F_cur cv al ar lit w) (hlit : lit < 2 * cv) :
    ∀ x ∈ recC ar lit w, x < 2 * cv := by
  unfold BveEntryOk at hb; unfold recC; split at hb <;> rename_i hc
  · rw [ite_eq_left hc]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hlit
    rw [List.mem_singleton.mp hx']; exact hb.1
  · rw [ite_eq_right hc]; exact ha.lits_lt w.toNat hb.1 hb.2
private theorem entails_no1 {mv cv al l0 : Nat} {ar : L32} {pc nc : B32} {lm : L8} {tmp : L32}
    {rl : Nat} (hcv : cv ≤ mv) (ha : ArenaClausesInv F_cur cv al ar) (hl0 : l0 < 2 * cv)
    (hpc : PcOk F_cur cv al ar l0 pc) (hnc : BveEntryOk F_cur cv al ar (l0 ^^^ 1) nc)
    (hc1 : ∀ x ∈ recC ar l0 pc, cov F_cur l0 lm tmp rl x)
    (hc2 : ∀ x ∈ recC ar (l0 ^^^ 1) nc, cov F_cur (l0 ^^^ 1) lm tmp rl x)
    (hno1 : ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 1#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (tLits tmp rl)) := by
  have hlt1 := pcEnt_lt hpc hl0; have hlt2 := recC_lt ha hnc (elim_nat_xor1_lt_two_mul hl0)
  refine @resolve_lit _ l0 _ _ _ (pcEnt_ent hpc) (recC_ent ha hnc) (fun x hx => ?_) (fun x hx => ?_)
  · rcases hc1 x hx with h1 | h2 | h3 | h4; exact Or.inl h1
    exact absurd h2 (hno1 x (by have := hlt1 x hx; omega))
    exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h4)
  · rcases hc2 x hx with h1 | h2 | h3 | h4; exact Or.inl h1
    exact absurd h2 (hno1 x (by have := hlt2 x hx; omega))
    exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h4)
private theorem p3_exit {Q : Post [i32]} (l0 pc nc rl3 r : B32) (g : GOut) (lmK : L8) (tmp3 : L32)
    (mF : Mem 64) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (hlmK_l : lmK.length = 2 * h.max_vars.toNat) (htmp3_l : tmp3.length = h.max_vars.toNat)
    (hrl3_le : rl3.toNat ≤ h.cur_vars.toNat) (hclrK : LitMarksClear h.max_vars.toNat lmK)
    (hr : r = 0#32 ∨ r = 1#32 ∨ r = 2#32)
    (hnp : r = 1#32 → rl3.toNat = 1 → ¬pOth vs.arena l0.toNat pc (tmp3[0]?.getD 0#32).toNat)
    (hnz : r ≠ 0#32 → (∀ k < rl3.toNat, (tmp3[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      ((tmp3.take rl3.toNat).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp3.take rl3.toNat).map BitVec.toNat)))
    (hmF : ResHeap hp h vs R g.ag g.ni g.nr (rl3.setWidth 64) lmK g.fl g.ar g.ws1 g.ss g.scr
      tmp3 mF) (hQ : ResPostQ hp F_cur h vs R l0 pc nc Q) : Q (r, ()) mF := by
  have hcv := ctx.cv; have hmx := ctx.mx
  have htl_eq : (rl3.setWidth 64).toNat = rl3.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := BitVec.isLt rl3; omega)]
  let vs' : ArrVals :=
    { vs with lit_mark := lmK, flags := g.fl, arena := g.ar, work_stk1 := g.ws1,
              sim_sig := g.ss, scratch_buf := g.scr, tmp_lits := tmp3 }
  have hvs'_def := arrLens_upd ctx.hlens hlmK_l (hg.fl_rel.1.trans ctx.fl)
    (hg.garb.1.trans ctx.ar) hg.ws1_l hg.ss_l (hg.scr_fr.1.trans ctx.scr) htmp3_l
    (ag := g.ag) (ni := g.ni) (nr := g.nr) (tl := rl3.setWidth 64)
  have hF : (Eq ((resHdr h g.ag g.ni g.nr (rl3.setWidth 64)).At hp) ⋆
      ArrSet (resHdr h g.ag g.ni g.nr (rl3.setWidth 64)) bveResolvePairArrs vs' ⋆ R) mF := by
    dsimp only [vs']; rw [arrSet_unp]; simp only [resHdr, FullHdr.set_arena_garbage,
      FullHdr.set_num_irred, FullHdr.set_num_redundant, FullHdr.set_tmp_len]; rh_close hmF
  exact hQ r g.ag g.ni g.nr (rl3.setWidth 64) _ mF hvs'_def rfl rfl rfl rfl rfl hclrK hg.fl_rel
    hg.garb hg.scr_fr hg.hlen (by rw [htl_eq]; exact hrl3_le) hr (fun hr1 htl1 => by
      have hn := hnp hr1 (by rw [← htl_eq, htl1]; rfl)
      by_cases hbin : (pc &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin]; exact fun heq => hn (by simp [pOth, hbin, heq])
      · rw [ite_eq_right hbin]; exact fun l hl hne heq =>
          hn (by unfold pOth; rw [ite_eq_right hbin]; exact ⟨heq ▸ hl, heq ▸ hne⟩))
    (by rw [htl_eq]; exact hnz) hF
private theorem p3_ret_wp {Q : Post [i32]} (l0 pc nc rl3 : B32) (taut ul : Bool) (g : GOut)
    (lmC : L8) (tmp3 : L32) (mC : Mem 64) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (htmp3_l : tmp3.length = h.max_vars.toNat) (hrl3_le : rl3.toNat ≤ h.cur_vars.toNat)
    (hlits3 : ∀ k < rl3.toNat, (tmp3[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hnd3 : ((tmp3.take rl3.toNat).map fun x => x.toNat / 2).Nodup)
    (hent3 : taut = false → (cnfOfClauses F_cur).EntailsClause (cnfClause (tLits tmp3 rl3.toNat)))
    (hno_pc1 : taut = false → rl3.toNat = 1 → ul = false →
      ¬pOth vs.arena l0.toNat pc (tmp3[0]?.getD 0#32).toNat)
    (hlmC_l : lmC.length = 2 * h.max_vars.toNat) (hmC : RH hp h vs R g lmC tmp3 mC)
    (hsuppC : ∀ x < 2 * h.max_vars.toNat, lmC[x]?.getD 0#8 ≠ 0#8 → x ∈ tLits tmp3 rl3.toNat)
    (hQ : ResPostQ hp F_cur h vs R l0 pc nc Q) :
    wp Γ Q X (p3RetE hp h.lit_mark h.tmp_lits rl3 taut ul) mC := by
  have hcv := ctx.cv; have hmx := ctx.mx
  let KInv : B32 × L8 → M64 := fun (k, lmK) mK => k.toNat ≤ rl3.toNat ∧
    lmK.length = 2 * h.max_vars.toNat ∧ (∀ x < 2 * h.max_vars.toNat, lmK[x]?.getD 0#8 ≠ 0#8 →
      ∃ j, k.toNat ≤ j ∧ j < rl3.toNat ∧ x = (tmp3[j]?.getD 0#32).toNat) ∧
    RH hp h vs R g lmK tmp3 mK
  unfold p3RetE; refine wp_while_state1 (t := i32) (α := B32 × L8) (fun s => s.1)
    (fun s => rl3.toNat - s.1.toNat) KInv ?_ ?_
  · intro _ hK; sym => fsteps_nogrp; ftactic =>
      exact hK (0#32, lmC) mC ⟨by simp, hlmC_l, fun x hx hnz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hsuppC x hx hnz)
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hy
        have hj_lt : j < rl3.toNat := by simp [List.length_take] at hj; omega
        refine ⟨j, Nat.zero_le _, hj_lt, ?_⟩; rw [gD_eq (by omega), ← hget, List.getElem_take], hmC⟩
  rintro _ ⟨k, lmK⟩ mK ⟨hk_le, hlmK_l, hsuppK, hmK⟩ hK
  rw [Blocks.get_here]; dsimp only [RH, ResHeap] at hmK ⊢; sym =>
   fsteps_nogrp
   · ftactic =>
      have hk_lt : k.toNat < rl3.toNat := by assumption
      have hlit_lt := hlits3 k.toNat hk_lt; have hk_tmp : k.toNat < tmp3.length := by omega
      have hget_k : tmp3[k.toNat]?.getD 0#32 = tmp3[k.toNat]'hk_tmp := by rw [gD_eq hk_tmp]
      have hlit_mv : (tmp3[k.toNat]'hk_tmp).toNat < 2 * h.max_vars.toNat := by
        rw [← hget_k]; omega
      sym => fsteps_nogrp; ftactic =>
        rename_i mK' lmK' hlmK' _ hmK'; have hk1_n := bv1_add hk_lt (BitVec.isLt rl3)
        obtain ⟨hlen', hsupp'⟩ := clr_tmp hlmK_l (congrArg BitVec.toNat hget_k).symm hsuppK
        exact hK (k + 1#32, lmK') mK' (by dsimp only; rw [hk1_n]; omega)
          ⟨by rw [hk1_n]; omega, by rw [hlmK']; exact hlen', fun x hx hnz => by
            rw [hlmK'] at hnz; obtain ⟨j, hj1, hj2, hxj⟩ := hsupp' x hx hnz
            exact ⟨j, by rw [hk1_n]; exact hj1, hj2, hxj⟩, by rh_close hmK'⟩
   · ftactic =>
      rename_i mF hmF; have hk_eq : k.toNat = rl3.toNat := (by omega)
      exact p3_exit l0 pc nc rl3 0#32 g lmK tmp3 mF ctx hg hlmK_l htmp3_l hrl3_le (fun x hx =>
        Classical.byContradiction fun hnz => by obtain ⟨j, _⟩ := hsuppK x hx hnz; omega)
        (Or.inl rfl) (fun hn => absurd hn (by decide)) (fun hn => absurd hn (by decide))
        (by rh_close hmF) hQ
   · ftactic =>
      rename_i mF hmF; have hk_eq : k.toNat = rl3.toNat := (by omega)
      have hclrK : LitMarksClear h.max_vars.toNat lmK := fun x hx =>
        Classical.byContradiction fun hnz => by obtain ⟨j, _⟩ := hsuppK x hx hnz; omega
      have hntaut : taut = false := by assumption
      have hmF' : ResHeap hp h vs R g.ag g.ni g.nr (rl3.setWidth 64) lmK g.fl g.ar g.ws1 g.ss
          g.scr tmp3 mF := by rh_close hmF
      sym =>
       fsteps
       · ftactic =>
          exact p3_exit l0 pc nc rl3 2#32 g lmK tmp3 mF ctx hg hlmK_l htmp3_l hrl3_le hclrK
            (Or.inr (Or.inr rfl)) (fun hn => absurd hn (by decide))
            (fun _ => ⟨hlits3, hnd3, hent3 hntaut⟩) hmF' hQ
       · ftactic =>
          exact p3_exit l0 pc nc rl3 1#32 g lmK tmp3 mF ctx hg hlmK_l htmp3_l hrl3_le hclrK
            (Or.inr (Or.inl rfl)) (fun _ h1 => hno_pc1 hntaut h1 (by assumption))
            (fun _ => ⟨hlits3, hnd3, hent3 hntaut⟩) hmF' hQ
private theorem p3_c1_wp {Q : Post τ} (l0 pc nc rl3 : B32) (g : GOut) (lm3 : L8) (tmp3 : L32)
    (m3 : Mem 64) (Jc : Cont []) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hst3 : RLS h vs l0 pc rl3.toNat lm3 tmp3) (hm3 : RH hp h vs R g lm3 tmp3 m3)
    (hCont : ∀ lmC mC, lmC.length = 2 * h.max_vars.toNat →
      (∀ x < 2 * h.max_vars.toNat, lmC[x]?.getD 0#8 ≠ 0#8 → x ∈ tLits tmp3 rl3.toNat) →
      RH hp h vs R g lmC tmp3 mC → Jc () mC) : wp Γ Q X (p3C1E h.arena h.lit_mark pc Jc) m3 := by
  have ha := ctx.ha; have hmx := ctx.mx; have hac := ctx.ac; have hcv := ctx.cv; have hal := ctx.al
  have hlm3_l := hst3.lm_len
  have hclr_base : ∀ x < 2 * h.max_vars.toNat, lm3[x]?.getD 0#8 ≠ 0#8 →
      (lm3[x]?.getD 0#8 = 1#8 ∧ x ∈ pLits vs.arena pc) ∨ x ∈ tLits tmp3 rl3.toNat :=
    fun x hx hnz => by
      rcases hst3.lm_supp x hx hnz with h1 | hm; exact Or.inl ⟨h1, hst3.lm_one_pc x hx h1⟩
      exact Or.inr hm
  dsimp only [RH, ResHeap] at hm3; unfold p3C1E; sym =>
   fsteps_nogrp
   · ftactic =>
      have hpc_bin : (pc &&& 0x80000000#32) ≠ 0#32 := by assumption
      let ot := pc &&& 0x7FFFFFFF#32; have hlt := pLits_lt hpc_ok
      have hpc_m : ot.toNat ∈ pLits vs.arena pc := by
        rw [pLits_bin hpc_bin]; exact List.mem_singleton.mpr rfl
      have hl_mv : ot.toNat < lm3.length := by rw [hlm3_l]; have := hlt _ hpc_m; omega
      sym => fsteps_nogrp; ftactic =>
        rename_i mC lmC hlmC _ hmC
        obtain ⟨hlen', hsupp'⟩ := clr_lm (pcLits := pLits vs.arena pc) (rl := rl3.toNat)
          (l := ot.toNat) hlm3_l hclr_base
        have hlmC' : lmC = lm3.set ot.toNat 0#8 := by
          simpa only [ot, bv32_and_7fffffff_toNat] using hlmC
        refine hCont lmC mC (by rw [hlmC']; exact hlen') (fun x hx hnz => ?_) (by rh_close hmC)
        rw [hlmC'] at hnz; rcases hsupp' x hx hnz with ⟨_, hmem⟩ | htmp
        · rw [pLits_bin hpc_bin, List.mem_singleton] at hmem
          rw [hmem, gD_ss hl_mv] at hnz; exact absurd rfl hnz
        · exact htmp
   · ftactic =>
      have hpc_nb : (pc &&& 0x80000000#32) = 0#32 := by assumption
      obtain ⟨hcr2_0, hpc2_ar2, hpc_ref, hpc_ll, har0, har2, hbd_0, hsz_eq, hsz_pc, h3eq⟩ :=
        pc_garb_bd ctx hpc_ok hnc_ok hg.garb hpc_nb
      sym => fsteps_nogrp; ftactic =>
        let LpInv : B32 × L8 → M64 := fun (iL, lmL) mL =>
          iL.toNat ≤ (g.ar[pc.toNat + 2]'hpc2_ar2).toNat ∧ lmL.length = 2 * h.max_vars.toNat ∧
          (∀ j < iL.toNat, lmL[(g.ar[pc.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 = 0#8) ∧
          (∀ x < 2 * h.max_vars.toNat, lmL[x]?.getD 0#8 ≠ 0#8 → (lm3[x]?.getD 0#8 = 1#8 ∧
            x ∈ pLits vs.arena pc) ∨ x ∈ tLits tmp3 rl3.toNat) ∧ RH hp h vs R g lmL tmp3 mL
        refine wp_while_state1 (t := i32) (α := B32 × L8) (fun s => s.1)
          (fun s => (g.ar[pc.toNat + 2]'hpc2_ar2).toNat - s.1.toNat) LpInv ?_ ?_
        · intro _ hL; sym => fsteps_nogrp; ftactic =>
            exact hL (0#32, lm3) _ ⟨by simp, hlm3_l, fun _ hj => by simp at hj, hclr_base, hm3⟩
        rintro _ ⟨iL, lmL⟩ mL ⟨hi_le, hlmL_l, hclrL, hsuppL, hmL⟩ hL
        dsimp only [RH, ResHeap] at hmL; rw [Blocks.get_here]; dsimp only; sym =>
         fsteps_nogrp
         · ftactic =>
            have hi_lt : iL.toNat < (g.ar[pc.toNat + 2]'hpc2_ar2).toNat := by assumption
            obtain ⟨hcr3i, hi1_n, _, hl_mv, hl_get⟩ := lg_it_bdg (2 * h.max_vars.toNat) hcv hpc_ll
              hcr2_0 hbd_0 (by omega) hpc2_ar2 hsz_eq h3eq hi_lt rfl
            let nl := g.ar[pc.toNat + iL.toNat + 3]'hcr3i
            have hlm_idx : nl.toNat < lmL.length := by rw [hlmL_l]; exact hl_mv
            sym => fsteps_nogrp; ftactic =>
              rename_i mL' lmL' hlmL' _ hmL'
              obtain ⟨hlen', hsupp'⟩ := clr_lm hlmL_l hsuppL (l := nl.toNat)
              refine hL (iL + 1#32, lmL') mL' (by dsimp only; rw [hi1_n]; omega)
                ⟨by rw [hi1_n]; omega, by rw [hlmL']; exact hlen', ?_,
                 by rw [hlmL']; exact hsupp', by rh_close hmL'⟩
              rw [hlmL', hi1_n]; exact step_j_lm (fun _ b => b = 0#8) hlm_idx hl_get rfl hclrL
         · ftactic =>
            have hi_eq : iL.toNat = (g.ar[pc.toNat + 2]'hpc2_ar2).toNat := by omega
            refine hCont lmL mL hlmL_l (fun x hx hnz => ?_) hmL
            rcases hsuppL x hx hnz with ⟨_, hmem⟩ | htmp
            · rw [pLits_nb hpc_nb, arenaClauseLits_mem_iff (by rw [hsz_pc]; exact hbd_0)] at hmem
              obtain ⟨j, hj, rfl⟩ := hmem; have h3 := h3eq j (by rw [← hsz_pc]; exact hj)
              have hclr_j := hclrL j (by rw [hi_eq, hsz_eq, ← hsz_pc]; exact hj)
              rw [h3] at hclr_j; exact absurd hclr_j hnz
            · exact htmp
private theorem pc_push {l0 pc nc rl lit : B32} {lm : L8} {tmp : L32}
    (hst : RLS h vs l0 pc rl.toNat lm tmp) (h1ok : P1Ok h vs l0 pc lm)
    (hpc_c : PCov F_cur vs l0 pc rl.toNat lm tmp) (hnc_c : NCov F_cur vs l0 nc rl.toNat lm tmp)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 ^ 29)
    (hl_lt : lit.toNat < 2 * h.cur_vars.toNat) (hpc_nd : ((pLits vs.arena pc).map (· / 2)).Nodup)
    (hl_lm : lit.toNat < lm.length) (h1 : BitVec.setWidth 32 (lm[lit.toNat]'hl_lm) = 1#32) :
    let lm' := lm.set lit.toNat 3#8; let tmp' := tmp.set rl.toNat lit
    rl.toNat < tmp.length ∧ (rl + 1#32).toNat = rl.toNat + 1 ∧
    RLS h vs l0 pc (rl + 1#32).toNat lm' tmp' ∧ P1Ok h vs l0 pc lm' ∧
    PCov F_cur vs l0 pc (rl + 1#32).toNat lm' tmp' ∧
    NCov F_cur vs l0 nc (rl + 1#32).toNat lm' tmp' := by
  have hmk1 := lm_o hl_lm h1; obtain ⟨hrl_lt, hst3, hpush3⟩ := rls_ppc hst hcv hl_lt hpc_nd hmk1
  have hrl1 := bv1_add hrl_lt (by omega)
  refine ⟨by rw [hst.tmp_len]; omega, hrl1, hrl1 ▸ hst3, lm1_set h1ok (by decide) hl_lm,
    fun x hx => hrl1 ▸ cov_ppc (hpc_c x hx) hpush3, fun x hx => hrl1 ▸ cov_ppc (hnc_c x hx) hpush3⟩
private theorem p3_pc_wp {Q : Post τ} (l0 pc nc rl : B32) (g : GOut) (lm2 : L8) (tmp2 : L32)
    (m2 : Mem 64) (Js : Cont [i32]) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (hl0 : l0.toNat < 2 * h.cur_vars.toNat)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hpc_nb : (pc &&& 0x80000000#32) = 0#32) (hst2 : RLS h vs l0 pc rl.toNat lm2 tmp2)
    (h1ok2 : P1Ok h vs l0 pc lm2) (hpc_c : PCov F_cur vs l0 pc rl.toNat lm2 tmp2)
    (hnc_c : NCov F_cur vs l0 nc rl.toNat lm2 tmp2) (hm2 : RH hp h vs R g lm2 tmp2 m2)
    (hJb : ∀ rl3 lm3 tmp3 m3, RLS h vs l0 pc rl3.toNat lm3 tmp3 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (tLits tmp3 rl3.toNat)) →
      RH hp h vs R g lm3 tmp3 m3 → Js (rl3, ()) m3) :
    wp Γ Q X (p3PcE h.values h.arena h.lit_mark h.tmp_lits l0 pc rl Js) m2 := by
  have ha := ctx.ha; have hmx := ctx.mx; have hac := ctx.ac; have hcv := ctx.cv; have hal := ctx.al
  have hva_len := ctx.va; have hpc_nd := pLits_nd hpc_ok
  obtain ⟨hcr2_0, hpc2_ar2, hpc_ref, hpc_ll, har0, har2, hbd_0, hsz_eq, hsz_pc, h3eq⟩ :=
    pc_garb_bd ctx hpc_ok hnc_ok hg.garb hpc_nb
  let P3L : Nat → B32 → L8 → L32 → Mem 64 → Prop := fun n rlL lmL tmpL mL =>
    RLS h vs l0 pc rlL.toNat lmL tmpL ∧ P1Ok h vs l0 pc lmL ∧ PCov F_cur vs l0 pc rlL.toNat lmL tmpL
    ∧ NCov F_cur vs l0 nc rlL.toNat lmL tmpL ∧ (∀ j < n, lmL[(g.ar[pc.toNat + 3 + j]?.getD
      0#32).toNat]?.getD 0#8 ≠ 1#8) ∧ RH hp h vs R g lmL tmpL mL
  dsimp only [RH, ResHeap] at hm2; unfold p3PcE; sym => fsteps_nogrp; ftactic =>
    refine wp_while_state (α := B32 × B32 × L8 × L32) (fun s => (s.1, s.2.1, ()))
      (fun s => (g.ar[pc.toNat + 2]'hpc2_ar2).toNat - s.2.1.toNat) (fun (rlL, iL, lmL, tmpL)
        mL => iL.toNat ≤ (g.ar[pc.toNat + 2]'hpc2_ar2).toNat ∧ P3L iL.toNat rlL lmL tmpL mL) ?_ ?_
    · intro _ hL; sym => fsteps_nogrp; ftactic =>
        exact hL (rl, 0#32, lm2, tmp2) m2
          ⟨by simp, hst2, h1ok2, hpc_c, hnc_c, fun _ hj => by simp at hj, hm2⟩
    rintro _ ⟨rlL, iL, lmL, tmpL⟩ mL ⟨hi_le, hstL, h1okL, hpcL, hncL, hno1L, hmL⟩ hL
    rw [Blocks.get_here]; dsimp only; sym =>
     fsteps_nogrp
     · ftactic =>
        have hi_lt : iL.toNat < (g.ar[pc.toNat + 2]'hpc2_ar2).toNat := by assumption
        obtain ⟨hcr3i, hi1_n, hl_lt, _, hl_get⟩ := lg_it_bdg (2 * h.max_vars.toNat) hcv hpc_ll
          hcr2_0 hbd_0 (by omega) hpc2_ar2 hsz_eq h3eq hi_lt rfl
        let nl := g.ar[pc.toNat + iL.toNat + 3]'hcr3i
        have hl_va : nl.toNat < vs.values.length := by dsimp only [nl]; omega
        have hlmL_l := hstL.lm_len; have hl_lm : nl.toNat < lmL.length := by omega
        refine wp_join_state1 (t := i32) (α := B32 × L8 × L32) (fun s => s.1)
          (fun (rlJ, lmJ, tmpJ) mJ => P3L (iL.toNat + 1) rlJ lmJ tmpJ mJ) (by
            rintro _ ⟨rlJ, lmJ, tmpJ⟩ mJ ⟨h1', h2', h3', h4', h5', h6'⟩
            rw [Blocks.get_here]; dsimp only; sym => fsteps_nogrp; ftactic =>
              exact hL (rlJ, iL + 1#32, lmJ, tmpJ) mJ (by dsimp only; rw [hi1_n]; omega)
                ⟨by rw [hi1_n]; omega, h1', h2', h3', h4', by rw [hi1_n]; exact h5', h6'⟩) ?_
        intro _ hJ; sym =>
         fsteps_nogrp
         · ftactic =>
            rename_i lm3 hlm3 _ _
            obtain ⟨hrl_tmp, _, hst3, h1ok3, hpc3, hnc3⟩ := pc_push hstL h1okL hpcL hncL hcv
              hmx hl_lt hpc_nd hl_lm (by assumption)
            sym => fsteps_nogrp; ftactic =>
              rename_i m3 tmp3 htmp3 _ hm3
              have hlm3' : lm3 = lmL.set nl.toNat 3#8 := hlm3
              have htmp3' : tmp3 = tmpL.set rlL.toNat nl := htmp3
              refine hJ (rlL + 1#32, lm3, tmp3) m3 ⟨hlm3' ▸ htmp3' ▸ hst3, hlm3' ▸ h1ok3,
                hlm3' ▸ htmp3' ▸ hpc3, hlm3' ▸ htmp3' ▸ hnc3, ?_, by rh_close hm3⟩
              rw [hlm3']; exact step_j_lm (fun _ b => b ≠ 1#8) hl_lm hl_get (by decide) hno1L
         · ftactic =>
            have hne1 : lmL[nl.toNat]?.getD 0#8 ≠ 1#8 := by
              rw [gD_eq hl_lm]; exact u8_ne1 (by assumption)
            exact hJ (rlL, lmL, tmpL) mL ⟨hstL, h1okL, hpcL, hncL,
              step_j_lt (fun l => lmL[l]?.getD 0#8 ≠ 1#8) hno1L hl_get hne1, hmL⟩
         · ftactic =>
            have hnz0 := sx32_ne0 hl_va (by assumption)
            exact hJ (rlL, lmL, tmpL) mL ⟨hstL, h1okL, hpcL, hncL, step_j_lt
              (fun l => lmL[l]?.getD 0#8 ≠ 1#8) hno1L hl_get
              (fun h1 => hnz0 (h1okL _ (by omega) h1).1), hmL⟩
         · ftactic =>
            have hl_eq0 := congrArg BitVec.toNat (by assumption : nl = l0)
            exact hJ (rlL, lmL, tmpL) mL ⟨hstL, h1okL, hpcL, hncL, step_j_lt
              (fun l => lmL[l]?.getD 0#8 ≠ 1#8) hno1L hl_get
              (fun h1 => (h1okL _ (by omega) h1).2 hpc_nb hl_eq0), hmL⟩
     · ftactic =>
        have hi_eq : iL.toNat = (g.ar[pc.toNat + 2]'hpc2_ar2).toNat := by omega
        have hno1 : ∀ x < 2 * h.max_vars.toNat, lmL[x]?.getD 0#8 ≠ 1#8 := fun x hx h1 => by
          have hmem := hstL.lm_one_pc x hx h1
          rw [pLits_nb hpc_nb, arenaClauseLits_mem_iff (by rw [hsz_pc]; exact hbd_0)] at hmem
          obtain ⟨j, hj, rfl⟩ := hmem; have h3 := h3eq j (by rw [← hsz_pc]; exact hj)
          have hno := hno1L j (by rw [hi_eq, hsz_eq, ← hsz_pc]; exact hj)
          rw [h3] at hno; exact hno h1
        exact hJb rlL lmL tmpL mL hstL (entails_no1 hcv ha hl0 hpc_ok hnc_ok hpcL hncL hno1) hmL
private theorem bin_no1 {mv : Nat} {ar : L32} {pc : B32} {lm : L8}
    (h1pc : ∀ x < 2 * mv, lm[x]?.getD 0#8 = 1#8 → x ∈ pLits ar pc)
    (hbin : (pc &&& 0x80000000#32) ≠ 0#32)
    (hne1 : lm[(pc &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8) :
    ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 1#8 := fun x hx h1 => by
  have hpc_m := h1pc x hx h1
  rw [pLits_bin hbin, List.mem_singleton] at hpc_m; exact hne1 (hpc_m ▸ h1)
private theorem p3_cln_wp {Q : Post [i32]} (l0 pc nc rl : B32) (taut : Bool) (g : GOut) (lm2 : L8)
    (tmp2 : L32) (m2 : Mem 64) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (hl0 : l0.toNat < 2 * h.cur_vars.toNat)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hst2 : RLS h vs l0 pc rl.toNat lm2 tmp2) (h1ok2 : P1Ok h vs l0 pc lm2) (hcov2 : taut = false →
      PCov F_cur vs l0 pc rl.toNat lm2 tmp2 ∧ NCov F_cur vs l0 nc rl.toNat lm2 tmp2)
    (hm2 : RH hp h vs R g lm2 tmp2 m2) (hQ : ResPostQ hp F_cur h vs R l0 pc nc Q) :
    wp Γ Q X (p3ClnE hp h.values h.arena h.lit_mark h.tmp_lits l0 pc rl taut) m2 := by
  have ha := ctx.ha; have hmx := ctx.mx; have hac := ctx.ac; have hcv := ctx.cv; have hal := ctx.al
  have hva_len := ctx.va; have hpc_nd := pLits_nd hpc_ok; let P3St := B32 × L8 × L32
  let P3Inv : P3St → M64 := fun (rl3, lm3, tmp3) m3 => RLS h vs l0 pc rl3.toNat lm3 tmp3 ∧
    (taut = false → (cnfOfClauses F_cur).EntailsClause (cnfClause (tLits tmp3 rl3.toNat))) ∧
    RH hp h vs R g lm3 tmp3 m3
  unfold p3ClnE; refine wp_join_state1 (t := i32) (α := P3St) (fun s => s.1) P3Inv ?_ ?_
  · rintro _ ⟨rl3, lm3, tmp3⟩ m3 ⟨hst3, hent3, hm3⟩; rw [Blocks.get_here]; dsimp only
    refine wp_join_state1 (t := .bool) (α := Bool) (fun s => s)
      (fun ul m' => (taut = false → rl3 = 1#32 → ul = false →
        lm3[(tmp3[0]?.getD 0#32).toNat]?.getD 0#8 ≠ 3#8) ∧ m' = m3) ?_ ?_
    · rintro _ ul _ ⟨hul, rfl⟩; rw [Blocks.get_here]; dsimp only
      let C1Inv : L8 → M64 := fun lmC mC => lmC.length = 2 * h.max_vars.toNat ∧
        (∀ x < 2 * h.max_vars.toNat, lmC[x]?.getD 0#8 ≠ 0#8 → x ∈ tLits tmp3 rl3.toNat) ∧
        RH hp h vs R g lmC tmp3 mC
      have hno_pc1 : taut = false → rl3.toNat = 1 → ul = false →
          ¬pOth vs.arena l0.toNat pc (tmp3[0]?.getD 0#32).toNat := fun ht h1 huf hpo => by
        have h0_tmp : 0 < tmp3.length := by have := hst3.n_le; have := hst3.tmp_len; omega
        have hmem : (tmp3[0]?.getD 0#32).toNat ∈ tLits tmp3 rl3.toNat := by
          unfold tLits
          refine List.mem_map.mpr
            ⟨tmp3[0]'h0_tmp, ?_, congrArg BitVec.toNat (gD_eq h0_tmp 0#32).symm⟩
          rw [List.mem_iff_getElem]; exact ⟨0, by simp [hst3.tmp_len]; omega, List.getElem_take⟩
        exact hul ht (BitVec.eq_of_toNat_eq h1) huf (hst3.tmp_pc3 _ hmem hpo)
      refine wp_join_state (ts := []) (α := L8) (fun _ => ()) C1Inv (by
        rintro _ lmC mC ⟨hlmC_l, hsuppC, hmC⟩; rw [Blocks.get_here]
        exact p3_ret_wp l0 pc nc rl3 taut ul g lmC tmp3 mC ctx hg hst3.tmp_len hst3.n_le
          hst3.lits_lt hst3.vars_nodup hent3 hno_pc1 hlmC_l hmC hsuppC hQ)
        fun _ hJc1 => p3_c1_wp l0 pc nc rl3 g lm3 tmp3 _ _ ctx hg hpc_ok hnc_ok hst3 hm3
          fun lmC mC h1 h2 h3 => hJc1 lmC mC ⟨h1, h2, h3⟩
    intro _ hJul; sym =>
     fsteps_nogrp
     · ftactic => exact ⟨fun ht => absurd (by assumption : taut = true) (by rw [ht]; decide), rfl⟩
     · ftactic =>
        have hrl1 : rl3 = 1#32 := by assumption
        have h0_lt : 0 < rl3.toNat := by rw [hrl1]; decide
        have h0_tmp : 0 < tmp3.length := by have := hst3.n_le; have := hst3.tmp_len; omega
        have h0_lit := hst3.lits_lt 0 h0_lt
        have h0_lm : (tmp3[0]'h0_tmp).toNat < lm3.length := by
          rw [hst3.lm_len]; rw [gD_eq h0_tmp] at h0_lit; omega
        sym =>
         fsteps_nogrp
         · ftactic => exact ⟨fun _ _ hf => absurd hf (by decide), rfl⟩
         · ftactic =>
            refine ⟨fun _ _ _ => ?_, rfl⟩
            rw [gD_eq h0_tmp, gD_eq h0_lm]; exact u8_ne3 (by assumption)
     · ftactic => exact ⟨fun _ h1 => absurd h1 (by assumption), rfl⟩
  intro _ hJp3; dsimp only [RH, ResHeap] at hm2; sym =>
   fsteps_nogrp
   · ftactic =>
      have ht : taut = true := by assumption
      exact hJp3 (rl, lm2, tmp2) m2 ⟨hst2, fun hf => absurd (ht.symm.trans hf) (by decide), hm2⟩
   · ftactic =>
      have hntaut : taut = false := by assumption
      obtain ⟨hpc_c, hnc_c⟩ := hcov2 hntaut
      refine wp_join_state1 (t := i32) (α := P3St) (fun s => s.1) P3Inv (by jmp_join hJp3) ?_
      intro _ hJb; sym =>
       fsteps_nogrp
       · ftactic =>
          have hpc_bin : (pc &&& 0x80000000#32) ≠ 0#32 := by assumption
          let ot := pc &&& 0x7FFFFFFF#32; have hlm2_l := hst2.lm_len
          obtain ⟨hC1_eq, hl_lt, hl_va, hl_lm⟩ := pc_bin_bd hcv hva_len hlm2_l hpc_ok hpc_bin
          refine wp_join_state1 (t := i32) (α := P3St) (fun s => s.1) P3Inv (by jmp_join hJb) ?_
          intro _ hJb2; sym =>
           fsteps_nogrp
           · ftactic =>
              rename_i lm3 hlm3 _ _
              obtain ⟨hrl_tmp, _, hst3, h1ok3, hpc3, hnc3⟩ := pc_push hst2 h1ok2 hpc_c hnc_c hcv
                hmx hl_lt hpc_nd hl_lm (by b7a)
              sym => fsteps_nogrp; ftactic =>
                rename_i m3 tmp3 htmp3 _ hm3
                have hlm3' : lm3 = lm2.set ot.toNat 3#8 := by
                  simpa only [ot, bv32_and_7fffffff_toNat] using hlm3
                have htmp3' : tmp3 = tmp2.set rl.toNat ot := by
                  simpa only [ot, bv32_and_7fffffff_toNat] using htmp3
                have hno1 : ∀ x < 2 * h.max_vars.toNat, lm3[x]?.getD 0#8 ≠ 1#8 := fun x hx h1 => by
                  have hpc_m := hst3.lm_one_pc x hx (hlm3' ▸ h1)
                  rw [pLits_bin hpc_bin, List.mem_singleton] at hpc_m
                  rw [hpc_m, hlm3', gD_ss hl_lm] at h1; exact absurd h1 (by decide)
                refine hJb2 (rl + 1#32, lm3, tmp3) m3 ⟨hlm3' ▸ htmp3' ▸ hst3, fun _ =>
                  entails_no1 hcv ha hl0 hpc_ok hnc_ok (hlm3' ▸ htmp3' ▸ hpc3)
                    (hlm3' ▸ htmp3' ▸ hnc3) hno1, by rh_close hm3⟩
           · ftactic =>
              have hne1 : lm2[ot.toNat]?.getD 0#8 ≠ 1#8 := by
                rw [gD_eq hl_lm]; exact u8_ne1 (by b7a)
              exact hJb2 (rl, lm2, tmp2) m2 ⟨hst2, fun _ => entails_no1 hcv ha hl0 hpc_ok hnc_ok
                hpc_c hnc_c (bin_no1 hst2.lm_one_pc hpc_bin hne1), hm2⟩
           · ftactic =>
              have hnz0 := sx32_ne0 (l := pc.toNat % 2 ^ 31)
                (by simpa only [← bv32_and_7fffffff_toNat] using hl_va) (by assumption)
              rw [← bv32_and_7fffffff_toNat] at hnz0
              exact hJb2 (rl, lm2, tmp2) m2 ⟨hst2, fun _ => entails_no1 hcv ha hl0 hpc_ok hnc_ok
                hpc_c hnc_c
                (bin_no1 hst2.lm_one_pc hpc_bin fun h1 => hnz0 (h1ok2 _ (by omega) h1).1),
                hm2⟩
       · ftactic =>
          have hpc_nb : (pc &&& 0x80000000#32) = 0#32 := by assumption
          exact p3_pc_wp l0 pc nc rl g lm2 tmp2 m2 _ ctx hg hl0 hpc_ok hnc_ok hpc_nb hst2 h1ok2
            hpc_c hnc_c hm2
            fun rl3 lm3 tmp3 m3 h1 h2 h3 => hJb (rl3, lm3, tmp3) m3 ⟨h1, fun _ => h2, h3⟩
private noncomputable def p2LgE (hp vals_p fl_p ar_p lm_p scr_p tmp_p cv : B64)
    (l1 nc hidx : B32) (J2 : Cont [i32, .bool]) : EC τ :=
  Expr.load i32 (qV (ar_p + (BitVec.setWidth 64 nc + 2#64) * 4#64)) fun ld7 =>
  qGrp [i32, .bool, i32] (fun p => qJ J2 (qV p.fst, qV p.snd.fst, ())) fun Js => qLoop [i32, i32]
    (fun Js1 p9 => qCmp32 CmpOp.ult (qV p9.snd.fst) (qV ld7) fun p10 => qB (qV p10)
      (qOffLd32 ar_p nc p9.snd.fst fun ld8 => qGrp [i32, .bool] (fun p => qOp32 (OpCode.add i32)
        p9.snd.fst 1 fun p17 => qJ Js1 (qV p.fst, qV p17, ())) fun Js2 => qCmp32 CmpOp.ne (qV ld8)
        (qV l1) fun p17 => qB (qV p17) (qLd8 vals_p ld8 fun ld9 => qCmp8 (OpCode.sext 8 32)
          CmpOp.sgt ld9 0 fun b23 => qB (qV b23) (qLd32 ar_p nc fun ld10 => qGrp [] (fun _ =>
            qJ Js (qV p9.fst, qI true, qV p9.snd.fst, ())) fun Js => ngE hp vals_p fl_p ar_p
            scr_p cv nc hidx ld7 ld8 ld10 Js) (qGrp [i32, .bool] (fun p => qJ Js2 (qV p.fst,
            qV p.snd.fst, ())) fun Js3 => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld9 0 fun b => qB (qV b)
            (qLd8 lm_p ld8 fun ld => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld 0 fun b => qB (qV b)
              (qOp32 (OpCode.xor i32) ld8 1 fun p => qLd8 lm_p p fun ld => qCmp8 (OpCode.zext 8 32)
                CmpOp.ne ld 0 fun b => qB (qV b) (qJ Js (qV p9.fst, qI true, qV p9.snd.fst, ()))
                (qSt8 lm_p ld8 2 (qSt32 tmp_p p9.fst ld8 (qOp32 (OpCode.add i32) p9.fst 1 fun p =>
                  qJ Js3 (qV p, qI false, ()))))) (qJ Js3 (qV p9.fst, qI false, ())))
            (qJ Js3 (qV p9.fst, qI false, ())))) (qJ Js2 (qV p9.fst, qI false, ())))
      (qJ Js (qV p9.fst, qI false, qV p9.snd.fst, ()))) (qI 0, qI 0, ())
private structure P2St where
  rl : B32
  taut : Bool
  g : GOut
  lm : L8
  tmp : L32
private def P2Inv (hp : B64) (F_cur : LLN) (h : FullHdr) (vs : ArrVals) (R : M64)
    (l0 pc nc : B32) (s : P2St) (m : Mem 64) : Prop :=
  RLS h vs l0 pc s.rl.toNat s.lm s.tmp ∧ P1Ok h vs l0 pc s.lm ∧ GOk h vs nc s.g ∧
  (s.taut = false →
    PCov F_cur vs l0 pc s.rl.toNat s.lm s.tmp ∧ NCov F_cur vs l0 nc s.rl.toNat s.lm s.tmp) ∧
  RH hp h vs R s.g s.lm s.tmp m
private def P2SInv (hp : B64) (F_cur : LLN) (h : FullHdr) (vs : ArrVals) (R : M64)
    (l0 pc nc : B32) (n : Nat) (s : B32 × L8 × L32) (m : Mem 64) : Prop :=
  RLS h vs l0 pc s.1.toNat s.2.1 s.2.2 ∧ P1Ok h vs l0 pc s.2.1 ∧
  PMrk vs.values vs.arena l0.toNat pc s.2.1 ∧ PCov F_cur vs l0 pc s.1.toNat s.2.1 s.2.2 ∧
  (∀ j < n, cov F_cur (l0.toNat ^^^ 1) s.2.1 s.2.2 s.1.toNat
    (vs.arena[nc.toNat + 3 + j]?.getD 0#32).toNat) ∧ RH0 hp h vs R s.2.1 s.2.2 m
private theorem nc_push {l0 pc rl lit : B32} {lm : L8} {tmp : L32}
    (hst : RLS h vs l0 pc rl.toNat lm tmp) (h1ok : P1Ok h vs l0 pc lm)
    (hpm : PMrk vs.values vs.arena l0.toNat pc lm) (hpc : PCov F_cur vs l0 pc rl.toNat lm tmp)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 ^ 29)
    (hl_lt : lit.toNat < 2 * h.cur_vars.toNat) (hl_va : lit.toNat < vs.values.length)
    (hl_lm : lit.toNat < lm.length) (hln_n : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1)
    (hln_lm : (lit ^^^ 1#32).toNat < lm.length)
    (h0 : BitVec.setWidth 32 (lm[lit.toNat]'hl_lm) = 0#32)
    (h1 : BitVec.setWidth 32 (lm[(lit ^^^ 1#32).toNat]'hln_lm) = 0#32)
    (hv : (vs.values[lit.toNat]'hl_va).signExtend 32 = 0#32) :
    let lm' := lm.set lit.toNat 2#8; let tmp' := tmp.set rl.toNat lit
    rl.toNat < tmp.length ∧ (rl + 1#32).toNat = rl.toNat + 1 ∧
    RLS h vs l0 pc (rl + 1#32).toNat lm' tmp' ∧ P1Ok h vs l0 pc lm' ∧
    PMrk vs.values vs.arena l0.toNat pc lm' ∧ PCov F_cur vs l0 pc (rl + 1#32).toNat lm' tmp' ∧
    (∀ {piv x}, cov F_cur piv lm tmp rl.toNat x → cov F_cur piv lm' tmp' (rl + 1#32).toNat x) ∧
    lit.toNat ∈ tLits tmp' (rl + 1#32).toNat := by
  have hmk0 := lm_z hl_lm h0
  have hmk1 : lm[lit.toNat ^^^ 1]?.getD 0#8 = 0#8 := hln_n ▸ lm_z hln_lm h1
  have hv0 : vs.values[lit.toNat]?.getD 0#8 = 0#8 := by rw [gD_eq hl_va]; exact sx32_z hv
  obtain ⟨hn_lt, hst', hpush⟩ := rls_pnc hst hcv hl_lt hmk0 hmk1 (npc_mk0 hpm hmk0 hv0)
  have hrl1 := bv1_add hn_lt (by omega)
  have hmono : ∀ {piv x}, cov F_cur piv lm tmp rl.toNat x →
      cov F_cur piv (lm.set lit.toNat 2#8) (tmp.set rl.toNat lit) (rl + 1#32).toNat x := by
    intro piv x hx; rw [hrl1]
    exact cov_pnc hx hmk0 fun y hy => by rw [hpush]; exact List.mem_append.mpr (Or.inl hy)
  refine ⟨by rw [hst.tmp_len]; omega, hrl1, hrl1 ▸ hst', lm1_set h1ok (by decide) hl_lm,
    pm_set_nc hpm hmk0, fun x hx => hmono (hpc x hx), hmono, ?_⟩
  rw [hrl1, hpush]; exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
private theorem bin_ncov {l0 nc : B32} {rl : Nat} {lm : L8} {tmp : L32}
    (hC2 : recC vs.arena (l0.toNat ^^^ 1) nc = [l0.toNat ^^^ 1, (nc &&& 0x7FFFFFFF#32).toNat])
    (hcov : cov F_cur (l0.toNat ^^^ 1) lm tmp rl (nc &&& 0x7FFFFFFF#32).toNat) :
    NCov F_cur vs l0 nc rl lm tmp := fun x hx => by
  rw [hC2] at hx; rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl
  rw [List.mem_singleton.mp hx']; exact hcov
private theorem p2_lg_wp {Q : Post τ} (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) (l0 pc nc hidx : B32) (lm1 : L8)
    (m1 : Mem 64) (J2 : Cont [i32, .bool]) (ctx : ResCtx F_cur h vs)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hnc_nb : (nc &&& 0x80000000#32) = 0#32)
    (hhlen : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hst1 : RLS h vs l0 pc 0 lm1 vs.tmp_lits) (h1ok1 : P1Ok h vs l0 pc lm1)
    (hpm1 : PMrk vs.values vs.arena l0.toNat pc lm1)
    (hpc_cov1 : PCov F_cur vs l0 pc 0 lm1 vs.tmp_lits) (hm1 : RH0 hp h vs R lm1 vs.tmp_lits m1)
    (hJ2 : ∀ st m2, P2Inv hp F_cur h vs R l0 pc nc st m2 → J2 (st.rl, st.taut, ()) m2) :
    wp Γ Q X (p2LgE hp h.values h.flags h.arena h.lit_mark h.scratch_buf h.tmp_lits h.cur_vars
      (l0 ^^^ 1#32) nc hidx J2) m1 := by
  have ha := ctx.ha; have hvals := ctx.hvals; have hva_len := ctx.va; have har_len := ctx.ar
  have hg0 := g0_ok h vs ctx.ws1 ctx.ss hhlen nc; have hmx := ctx.mx; have hac := ctx.ac
  have hcv := ctx.cv; have hal := ctx.al
  obtain ⟨hC2_eq, hnc1, hnc2, hcr2_lt, hbd⟩ := lg_ent_bd (by omega) ha hnc_ok hnc_nb
  have hnc_ar : nc.toNat < vs.arena.length := by omega
  have hsz_nc : arenaClauseSize vs.arena nc.toNat = (vs.arena[nc.toNat + 2]'hcr2_lt).toNat := by
    unfold arenaClauseSize; rw [gD_eq hcr2_lt]
  dsimp only [RH0, RH, ResHeap] at hm1; unfold p2LgE; sym => fsteps_nogrp; ftactic =>
    refine wp_join_state (ts := [i32, .bool, i32]) (α := P2St × B32)
      (fun s => (s.1.rl, s.1.taut, s.2, ())) (fun s m => P2Inv hp F_cur h vs R l0 pc nc s.1 m)
      (by rintro _ ⟨st, _⟩ m2 hinv2; rw [Blocks.get_here, wp_jump]; exact hJ2 st m2 hinv2) ?_
    intro _ hB; refine wp_while_state (α := B32 × B32 × L8 × L32) (fun s => (s.1, s.2.1, ()))
      (fun s => (vs.arena[nc.toNat + 2]'hcr2_lt).toNat - s.2.1.toNat) (fun (rlL, iL, lmL, tmpL) m =>
        iL.toNat ≤ (vs.arena[nc.toNat + 2]'hcr2_lt).toNat ∧
        P2SInv hp F_cur h vs R l0 pc nc iL.toNat (rlL, lmL, tmpL) m) ?_ ?_
    · intro _ hL; sym => fsteps_nogrp; ftactic =>
        exact hL (0#32, 0#32, lm1, vs.tmp_lits) m1
          ⟨by simp, hst1, h1ok1, hpm1, hpc_cov1, fun _ hj => by simp at hj, hm1⟩
    rintro _ ⟨rlL, iL, lmL, tmpL⟩ mL ⟨hi_le, hstL, h1okL, hpmL, hpcL, hncL, hmL⟩ hL
    dsimp only [RH0, RH, ResHeap] at hmL; dsimp only at hi_le hstL h1okL hpmL hpcL hncL hL
    rw [Blocks.get_here]; dsimp only; have hlmL_len := hstL.lm_len; have htmpL_len := hstL.tmp_len
    sym =>
     fsteps_nogrp
     · ftactic =>
        have hi_lt : iL.toNat < (vs.arena[nc.toNat + 2]'hcr2_lt).toNat := by assumption
        obtain ⟨hcr3i, hi1_n, hl_lt, hl_va, hl_lm, hln_n, hln_lm, hl_get⟩ :=
          lg_it_bd hcv hva_len hlmL_len (ha.lits_lt _ hnc1 hnc2) hcr2_lt hbd hi_lt
        let nl := vs.arena[nc.toNat + iL.toNat + 3]'hcr3i
        refine wp_join_state (ts := [i32, .bool]) (α := B32 × L8 × L32) (fun s => (s.1, false, ()))
          (P2SInv hp F_cur h vs R l0 pc nc (iL.toNat + 1)) (by
            rintro _ ⟨rlJ, lmJ, tmpJ⟩ mJ ⟨hstJ, h1okJ, hpmJ, hpcJ, hncJ, hmJ⟩
            rw [Blocks.get_here]; dsimp only; sym => fsteps_nogrp; ftactic =>
              exact hL (rlJ, iL + 1#32, lmJ, tmpJ) mJ (by dsimp only; rw [hi1_n]; omega)
                ⟨by rw [hi1_n]; omega, hstJ, h1okJ, hpmJ, hpcJ, by rw [hi1_n]; exact hncJ, hmJ⟩) ?_
        intro _ hJ; sym =>
         fsteps_nogrp
         · ftactic =>
            refine wp_join_state (ts := []) (α := GOut) (fun _ => ()) (GInv hp h vs R nc lmL tmpL)
              (by rintro _ st m' ⟨hok, hm'⟩; rw [Blocks.get_here, wp_jump]
                  exact hB (⟨rlL, true, st, lmL, tmpL⟩, iL) m'
                    ⟨hstL, h1okL, hok, fun hf => Bool.noConfusion hf, hm'⟩)
              fun _ hJg => ng_wp hDec hHPush nc hidx nl lmL tmpL mL _ ctx hcr2_lt hhidx hnc_nb
                hnc_ar
                hbd hhlen (by rh_close hmL) hJg
         · ftactic =>
            refine wp_join_state (ts := [i32, .bool]) (α := B32 × L8 × L32) (fun s => (s.1, false,
              ())) (P2SInv hp F_cur h vs R l0 pc nc (iL.toNat + 1)) (by jmp_join hJ) ?_
            intro _ hJi; sym =>
             fsteps_nogrp
             · ftactic =>
                exact hB (⟨rlL, true, g0 h vs, lmL, tmpL⟩, iL) mL
                  ⟨hstL, h1okL, hg0, fun hf => Bool.noConfusion hf, by rh_close hmL⟩
             · ftactic =>
                sym => fsteps_nogrp; ftactic =>
                  rename_i pkd1 pkdh1 pkdl1 hmd1 lm2 hlm2 _ hm2_1
                  obtain ⟨hrl_tmp, _, hst2, h1ok2, hpm2, hpc2, hmono, hmem_lit⟩ :=
                    nc_push hstL h1okL
                    hpmL hpcL hcv hmx hl_lt hl_va hl_lm hln_n hln_lm (by assumption) (by assumption)
                    (by assumption)
                  sym => fsteps_nogrp; ftactic =>
                    rename_i m2 tmp2 htmp2 _ hm2
                    have hlm2' : lm2 = lmL.set nl.toNat 2#8 := by
                      rw [hlm2]; try (congr 1; congr 1; omega)
                    have htmp2' : tmp2 = tmpL.set rlL.toNat nl := by
                      rw [htmp2]; try (congr 1; congr 1; omega)
                    refine hJi (rlL + 1#32, lm2, tmp2) m2 ⟨hlm2' ▸ htmp2' ▸ hst2, hlm2' ▸ h1ok2,
                      hlm2' ▸ hpm2, hlm2' ▸ htmp2' ▸ hpc2, fun j hj => ?_, by rh_close hm2⟩
                    rw [htmp2', hlm2']; dsimp only; by_cases hji : j < iL.toNat
                    · exact hmono (hncL j hji)
                    · have hjeq : j = iL.toNat := (by omega); subst hjeq; rw [hl_get]
                      exact Or.inr (Or.inr (Or.inl hmem_lit))
             · ftactic =>
                have hnz : lmL[nl.toNat]?.getD 0#8 ≠ 0#8 := by
                  rw [gD_eq hl_lm]; exact u8_ne0 (by assumption)
                exact hJi (rlL, lmL, tmpL) mL ⟨hstL, h1okL, hpmL, hpcL, step_j_lt _ hncL hl_get
                  (nc_nz_cov hstL (Nat.lt_of_lt_of_le hl_lt (by omega)) hnz _), by rh_close hmL⟩
             · ftactic =>
                have hfals := vals_f_ent hvals hl_lt hl_va (by assumption) (by assumption)
                exact hJi (rlL, lmL, tmpL) mL ⟨hstL, h1okL, hpmL, hpcL,
                  step_j_lt _ hncL hl_get (Or.inr (Or.inr (Or.inr hfals))), by rh_close hmL⟩
         · ftactic =>
            have hl_eq1 : nl = l0 ^^^ 1#32 := by assumption
            dsimp only [nl] at hl_eq1
            refine hJ (rlL, lmL, tmpL) mL
              ⟨hstL, h1okL, hpmL, hpcL, step_j_lt _ hncL hl_get ?_, by rh_close hmL⟩
            rw [hl_eq1, bv_xor1]; exact Or.inl rfl
     · ftactic =>
        have hi_eq : iL.toNat = (vs.arena[nc.toNat + 2]'hcr2_lt).toNat := by omega
        refine hB (⟨rlL, false, g0 h vs, lmL, tmpL⟩, iL) mL
          ⟨hstL, h1okL, hg0, fun _ => ⟨hpcL, fun l hl => ?_⟩, by rh_close hmL⟩
        rw [hC2_eq, arenaClauseLits_mem_iff (by rw [hsz_nc]; omega)] at hl
        obtain ⟨j, hj, rfl⟩ := hl; exact hncL j (by rw [hi_eq, ← hsz_nc]; exact hj)
end

/-! ## 4. Top-Level WP Theorem (`kissat_generate_resolvent_pair_lit_wp`) -/

public theorem kissat_generate_resolvent_pair_lit_wp (Γ : Env)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) : ∀ a m Q X,
    generateResolventPairLitSpec a m Q X →
    Func.wp Γ kissat_generate_resolvent_pair_lit_body a m Q X := by
  rintro ⟨hp, l0, pc, nc, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hb, h1060, hscap_lt, hlens, ha, hsrch,
    hnd, hvals, hclr, hwl, hl0, hpc_ok, hnc_ok, hpc_nsat, hhlen, hm, hQ⟩
  let ctx : ResCtx F_cur h vs := ⟨hb, h1060, hscap_lt, hlens, ha, hnd, hvals, hwl⟩
  have hcv := ctx.cv; have hva_len := ctx.va; have hg0 := g0_ok h vs ctx.ws1 ctx.ss hhlen nc
  have hm0 : RH0 hp h vs R vs.lit_mark vs.tmp_lits m := by
    dsimp only [RH0, RH, ResHeap]; rw [hdr_self]; rw [arrSet_unp] at hm
    simpa only [sep_assoc] using hm
  clear hm; unfold Func.wp kissat_generate_resolvent_pair_lit_body
  dsimp only [RH0, RH, ResHeap] at hm0; let P2I := P2Inv hp F_cur h vs R l0 pc nc
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (t := i32) (α := B32) (fun s => s)
      (fun hidx m' => hidx.toNat = bveHeapIdx h ∧ m = m') ?_ fun _ _ => by
        sym =>
         fsteps_nogrp
         · ftactic => have hge : 16384 ≤ h.scratch_cap.toNat := by assumption
                      exact ⟨by unfold bveHeapIdx; simp [hge], rfl⟩
         · ftactic => have hlt : ¬(16384 ≤ h.scratch_cap.toNat) := by assumption
                      exact ⟨by unfold bveHeapIdx; simp [hlt], rfl⟩
    rintro _ hidx m' ⟨hhidx, rfl⟩; rw [Blocks.get_here]; dsimp only; sym => fsteps_nogrp; ftactic =>
      refine wp_join_state (ts := []) (α := L8) (fun _ => ()) (P1Inv hp F_cur h vs R l0 pc) ?_
        fun _ hJ1 => p1_wp l0 pc m _ ctx hclr hpc_ok hpc_nsat hm0 hJ1
      rintro _ lm1 m1 ⟨hst1, h1ok1, hpm1, hpc_cov1, hm1⟩; rw [Blocks.get_here]; dsimp only
      refine wp_join_state (ts := [i32, .bool]) (α := P2St) (fun s => (s.rl, s.taut, ())) P2I (by
        rintro _ st m2 hinv2; rw [Blocks.get_here]; dsimp only
        exact p3_cln_wp l0 pc nc st.rl st.taut st.g st.lm st.tmp m2 ctx hinv2.2.2.1 hl0 hpc_ok
          hnc_ok
          hinv2.1 hinv2.2.1 hinv2.2.2.2.1 hinv2.2.2.2.2 hQ) ?_
      intro _ hJ2; dsimp only [RH0, RH, ResHeap] at hm1
      have hlm1_len := hst1.lm_len; have htmp_len := hst1.tmp_len; sym =>
       fsteps_nogrp
       · ftactic =>
          have hnc_bin : (nc &&& 0x80000000#32) ≠ 0#32 := by assumption
          let ot := nc &&& 0x7FFFFFFF#32
          obtain ⟨hC2_eq, hl_lt, hl_va, hl_lm, hln_n, hln_lm⟩ :=
            bin_ent_bd hcv hva_len hlm1_len hnc_ok hnc_bin
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := [i32, .bool]) (α := P2St) (fun s => (s.rl, s.taut, ())) P2I
              (by jmp_join hJ2) ?_
            intro _ hJ2b; sym =>
             fsteps_nogrp
             · ftactic =>
                exact hJ2b ⟨0#32, true, g0 h vs, lm1, vs.tmp_lits⟩ m1
                  ⟨hst1, h1ok1, hg0, fun hf => Bool.noConfusion hf, hm1⟩
             · ftactic =>
                refine wp_join_state (ts := [i32, .bool]) (α := P2St) (fun s => (s.rl, s.taut, ()))
                  P2I (by jmp_join hJ2b) ?_
                intro _ hJ2c; sym =>
                 fsteps_nogrp
                 · ftactic =>
                    refine wp_join_state (ts := [i32, .bool]) (α := P2St)
                      (fun s => (s.rl, s.taut, ())) P2I (by jmp_join hJ2c) ?_
                    intro _ hJ2d; sym =>
                     fsteps_nogrp
                     · ftactic =>
                        exact hJ2d ⟨0#32, true, g0 h vs, lm1, vs.tmp_lits⟩ m1
                          ⟨hst1, h1ok1, hg0, fun hf => Bool.noConfusion hf, hm1⟩
                     · ftactic =>
                        rename_i _ lm2 hlm2 _ _ m2 tmp2 htmp2 _ hm2
                        obtain ⟨_, _, hst2, h1ok2, _, hpc2, _, hmem_lit⟩ :=
                          nc_push (rl := 0#32) hst1
                          h1ok1 hpm1 hpc_cov1 hcv ctx.mx hl_lt hl_va hl_lm hln_n hln_lm (by b7a)
                          (by b7a) (by b7a)
                        have hlm2' : lm2 = lm1.set ot.toNat 2#8 := by
                          simpa only [ot, bv32_and_7fffffff_toNat] using hlm2
                        have htmp2' : tmp2 = vs.tmp_lits.set 0 ot := by
                          simpa only [ot, bv32_and_7fffffff_toNat] using htmp2
                        refine hJ2d ⟨1#32, false, g0 h vs, lm2, tmp2⟩ m2 ⟨hlm2' ▸ htmp2' ▸ hst2,
                          hlm2' ▸ h1ok2, hg0, fun _ => ⟨hlm2' ▸ htmp2' ▸ hpc2, bin_ncov hC2_eq
                            (hlm2' ▸ htmp2' ▸ Or.inr (Or.inr (Or.inl hmem_lit)))⟩, by rh_close hm2⟩
                 · ftactic =>
                    have hnz : lm1[ot.toNat]?.getD 0#8 ≠ 0#8 := by
                      rw [gD_eq hl_lm]; exact u8_ne0 (by b7a)
                    exact hJ2c ⟨0#32, false, g0 h vs, lm1, vs.tmp_lits⟩ m1 ⟨hst1, h1ok1, hg0,
                      fun _ => ⟨hpc_cov1, bin_ncov hC2_eq (nc_nz_cov hst1
                        (Nat.lt_of_lt_of_le hl_lt (by omega)) hnz _)⟩, hm1⟩
                 · ftactic =>
                    have hfals := vals_f_ent hvals hl_lt hl_va (by b7a) (by b7a)
                    exact hJ2c ⟨0#32, false, g0 h vs, lm1, vs.tmp_lits⟩ m1 ⟨hst1, h1ok1, hg0,
                      fun _ => ⟨hpc_cov1, bin_ncov hC2_eq (Or.inr (Or.inr (Or.inr hfals)))⟩, hm1⟩
       · ftactic =>
          have hnc_nb : (nc &&& 0x80000000#32) = 0#32 := by assumption
          exact p2_lg_wp hDec hHPush l0 pc nc hidx lm1 m1 _ ctx hhidx hnc_ok hnc_nb hhlen hst1
            h1ok1 hpm1 hpc_cov1 hm1 hJ2

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
