/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Pure Helpers for `kissat_generate_resolvent_pair_lit`
(`Proofs.Eliminate.ResolventPairHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ResolventPair

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat Ref Spec Spec.Dense Spec.Forward Spec.Gates Spec.Limits
  Spec.Eliminate Src.Eliminate Proofs.Dense Proofs.Forward Proofs.Common
/-! ## 1. Header, Heap, Frame, and Pure Resolution Helpers -/

public abbrev B8 := BitVec 8
public abbrev B32 := BitVec 32
public abbrev B64 := BitVec 64
public abbrev L8 := List B8
public abbrev L32 := List B32
public abbrev L64 := List B64
public abbrev M64 := Mem 64 → Prop
public abbrev LLN := List (List Nat)
public abbrev EC := Expr Val Cont
public abbrev qV := @Arg.var Val
public abbrev qI := @Arg.imm Val
public abbrev qJ {τ s : List Ty} := @Expr.jump Val Cont τ s
public abbrev qL {τ : List Ty} := @Expr.let_ Val Cont τ
public abbrev qB {τ : List Ty} := @Expr.jnz Val Cont τ
public theorem gD_eq {α : Type _} {xs : List α} {i : Nat} (hi : i < xs.length) (d : α) :
    xs[i]?.getD d = xs[i]'hi := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
public theorem gD_ss {α : Type _} {xs : List α} {i : Nat} (hi : i < xs.length) (v d : α) :
    (xs.set i v)[i]?.getD d = v := by rw [List.getElem?_set_self hi, Option.getD_some]
private theorem gD_sn {α : Type _} {xs : List α} {i j : Nat} (h : i ≠ j) (v d : α) :
    (xs.set i v)[j]?.getD d = xs[j]?.getD d := by rw [List.getElem?_set_ne h]
public theorem bv1_add {x : B32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
public theorem bv_ne_nat {a b : B32} (h : a ≠ b) : a.toNat ≠ b.toNat :=
  fun he => h (BitVec.eq_of_toNat_eq he)
public theorem step_j_lt (P : Nat → Prop) {ar : L32} {c i : Nat} {lit : B32}
    (hp : ∀ j < i, P (ar[c + 3 + j]?.getD 0#32).toNat) (hg : ar[c + 3 + i]?.getD 0#32 = lit)
    (hl : P lit.toNat) : ∀ j < i + 1, P (ar[c + 3 + j]?.getD 0#32).toNat := fun j hj => by
  by_cases hji : j < i; · exact hp j hji
  · have hjeq : j = i := (by omega); subst hjeq; rw [hg]; exact hl
public theorem step_j_lm (P : Nat → B8 → Prop) {ar : L32} {c i : Nat} {lit : B32} {lm : L8}
    {v : B8} (hl : lit.toNat < lm.length) (hg : ar[c + 3 + i]?.getD 0#32 = lit) (hv : P lit.toNat v)
    (hp : ∀ j < i, P (ar[c + 3 + j]?.getD 0#32).toNat
      (lm[(ar[c + 3 + j]?.getD 0#32).toNat]?.getD 0#8)) :
    ∀ j < i + 1, P (ar[c + 3 + j]?.getD 0#32).toNat
      ((lm.set lit.toNat v)[(ar[c + 3 + j]?.getD 0#32).toNat]?.getD 0#8) := fun j hj => by
  by_cases hji : j < i
  · by_cases hxe : (ar[c + 3 + j]?.getD 0#32).toNat = lit.toNat
    · rw [hxe, gD_ss hl]; exact hv
    · rw [gD_sn (Ne.symm hxe)]; exact hp j hji
  · have hjeq : j = i := (by omega); subst hjeq; rw [hg, gD_ss hl]; exact hv
public noncomputable abbrev resHdr (h : FullHdr) (ag ni nr tl : B64) : FullHdr :=
  (((h.set_arena_garbage ag).set_num_irred ni).set_num_redundant nr).set_tmp_len tl
public theorem hdr_self (h : FullHdr) :
    resHdr h h.arena_garbage h.num_irred h.num_redundant h.tmp_len = h := by cases h; rfl
public theorem hdr_ag (h : FullHdr) (ag ag' ni nr tl : B64) :
    (resHdr h ag ni nr tl).set_arena_garbage ag' = resHdr h ag' ni nr tl := by cases h; rfl
public theorem hdr_tl (h : FullHdr) (ag ni nr tl tl' : B64) :
    (resHdr h ag ni nr tl).set_tmp_len tl' = resHdr h ag ni nr tl' := by cases h; rfl
public theorem fhdr_tl_idem (h : FullHdr) (a b : B64) :
    (h.set_tmp_len a).set_tmp_len b = h.set_tmp_len b := by cases h; rfl
public theorem resHdr_dec (h : FullHdr) (ag ni nr tl : B64) (hdr : B32) :
    ∃ ni' nr', decClauseCountHdr (resHdr h ag ni nr tl) hdr = resHdr h ag ni' nr' tl := by
  unfold decClauseCountHdr; split; · exact ⟨ni, nr, rfl⟩
  · split <;> split
    · exact ⟨ni, nr - 1#64, by cases h; rfl⟩
    · exact ⟨ni, nr, rfl⟩
    · exact ⟨ni - 1#64, nr, by cases h; rfl⟩
    · exact ⟨ni, nr, rfl⟩
public theorem arrSet_unp (h : FullHdr) (vs : ArrVals) : ArrSet h bveResolvePairArrs vs =
    (array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i8) h.values vs.values ⋆
     array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.arena vs.arena ⋆
     array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
     array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
     array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array64 h.sim_sig vs.sim_sig ⋆
     array (t := i32) h.scratch_buf vs.scratch_buf ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
     array (t := i32) h.work_stk2 vs.work_stk2) := by
  simp only [bveResolvePairArrs, bveGateM8Arrs, bveElimClauseArrs, List.cons_append,
    List.nil_append, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
@[expose] public noncomputable def ResHeap (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (ag ni nr tl : B64) (lm : L8) (fl ar ws1 : L32) (ss : L64) (scr tmp : L32) (m : Mem 64) :
    Prop := (Eq ((resHdr h ag ni nr tl).At hp) ⋆ array (t := i8) h.lit_mark lm ⋆
  array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
  array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
  array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
  array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
  array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.tmp_lits tmp ⋆
  array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R) m
public structure ResCtx (F_cur : LLN) (h : FullHdr) (vs : ArrVals) : Prop where
  hb : DenseHdrBounds h
  h1060 : 1060 ≤ h.scratch_cap.toNat
  hscap_lt : h.scratch_cap.toNat < dimacsBound
  hlens : ArrLensOk h bveResolvePairArrs vs
  ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  hnd : ArenaVarsNodup h.arena_len.toNat vs.arena
  hvals : Level0ValsSound F_cur h.cur_vars.toNat vs.values
  hwl : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
section
variable {F : LLN} {h : FullHdr} {vs : ArrVals}
public theorem ResCtx.va (c : ResCtx F h vs) :
    vs.values.length = 2 * h.max_vars.toNat := c.hlens .values (by decide)
public theorem ResCtx.lm (c : ResCtx F h vs) :
    vs.lit_mark.length = 2 * h.max_vars.toNat := c.hlens .lit_mark (by decide)
public theorem ResCtx.fl (c : ResCtx F h vs) :
    vs.flags.length = h.max_vars.toNat := c.hlens .flags (by decide)
public theorem ResCtx.ar (c : ResCtx F h vs) :
    vs.arena.length = h.arena_cap.toNat := c.hlens .arena (by decide)
public theorem ResCtx.ws1 (c : ResCtx F h vs) :
    vs.work_stk1.length = 2 * h.max_vars.toNat := c.hlens .work_stk1 (by decide)
public theorem ResCtx.ss (c : ResCtx F h vs) :
    vs.sim_sig.length = h.max_vars.toNat := c.hlens .sim_sig (by decide)
public theorem ResCtx.scr (c : ResCtx F h vs) :
    vs.scratch_buf.length = h.scratch_cap.toNat := c.hlens .scratch_buf (by decide)
public theorem ResCtx.tmp (c : ResCtx F h vs) :
    vs.tmp_lits.length = h.max_vars.toNat := c.hlens .tmp_lits (by decide)
public theorem ResCtx.ws2 (c : ResCtx F h vs) :
    vs.work_stk2.length = 2 * h.max_vars.toNat := c.hlens .work_stk2 (by decide)
public theorem ResCtx.mx (c : ResCtx F h vs) : h.max_vars.toNat < 2 ^ 29 := by
  have := c.hb.max_vars_lt; unfold dimacsBound at this; exact this
public theorem ResCtx.ac (c : ResCtx F h vs) : h.arena_cap.toNat < 2 ^ 29 := by
  have := c.hb.arena_cap_lt; unfold dimacsBound at this; exact this
public theorem ResCtx.sc (c : ResCtx F h vs) : h.scratch_cap.toNat < 2 ^ 28 := by
  have := c.hscap_lt; unfold dimacsBound at this; exact this
public theorem ResCtx.cv (c : ResCtx F h vs) :
    h.cur_vars.toNat ≤ h.max_vars.toNat := c.hb.cur_vars_le
public theorem ResCtx.al (c : ResCtx F h vs) :
    h.arena_len.toNat ≤ h.arena_cap.toNat := c.hb.arena_len_le
end
public noncomputable abbrev ResPostQ (hp : B64) (F_cur : LLN) (h : FullHdr) (vs : ArrVals)
    (R : M64) (l0 pc nc : B32) (Q : Post [i32]) : Prop :=
  ∀ (r : B32) (ag' ni' nr' tl' : B64) (vs' : ArrVals) (m' : Mem 64),
    let h' := resHdr h ag' ni' nr' tl'
    ArrLensOk h' bveResolvePairArrs vs' → vs'.values = vs.values → vs'.watch_vec = vs.watch_vec →
    vs'.watch_stk = vs.watch_stk → vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
    LitMarksClear h.max_vars.toNat vs'.lit_mark → BveFlagsRel vs.values vs.flags vs'.flags →
    GateClausesMarkedGarb (fun i => (nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat) vs.arena
      vs'.arena → ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
    (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat → tl'.toNat ≤
    h.cur_vars.toNat → (r = 0#32 ∨ r = 1#32 ∨ r = 2#32) → (r = 1#32 → tl' = 1#64 →
      if (pc &&& 0x80000000#32) ≠ 0#32 then
        (vs'.tmp_lits[0]?.getD 0#32).toNat ≠ (pc &&& 0x7FFFFFFF#32).toNat
      else ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
        l ≠ (vs'.tmp_lits[0]?.getD 0#32).toNat) →
    (r ≠ 0#32 → (∀ k < tl'.toNat, (vs'.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      ((vs'.tmp_lits.take tl'.toNat).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((vs'.tmp_lits.take tl'.toNat).map BitVec.toNat))) →
    (Eq (h'.At hp) ⋆ ArrSet h' bveResolvePairArrs vs' ⋆ R) m' → Q (r, ()) m'
public structure GOut where
  ag : B64
  ni : B64
  nr : B64
  fl : L32
  ar : L32
  ws1 : L32
  ss : L64
  scr : L32
public structure GOk (h : FullHdr) (vs : ArrVals) (nc : B32) (g : GOut) : Prop where
  fl_rel : BveFlagsRel vs.values vs.flags g.fl
  garb : GateClausesMarkedGarb (fun i => (nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat) vs.arena g.ar
  scr_fr : ScrFrame vs.scratch_buf g.scr (bveHeapIdx h) (bveHeapIdx h + 1)
  hlen : (g.scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  ws1_l : g.ws1.length = 2 * h.max_vars.toNat
  ss_l : g.ss.length = h.max_vars.toNat
@[expose] public noncomputable def g0 (h : FullHdr) (vs : ArrVals) : GOut :=
  ⟨h.arena_garbage, h.num_irred, h.num_redundant,
    vs.flags, vs.arena, vs.work_stk1, vs.sim_sig, vs.scratch_buf⟩
public noncomputable abbrev RH (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (g : GOut) (lm : L8) (tmp : L32) (m : Mem 64) : Prop :=
  ResHeap hp h vs R g.ag g.ni g.nr h.tmp_len lm g.fl g.ar g.ws1 g.ss g.scr tmp m
public noncomputable abbrev RH0 (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (lm : L8) (tmp : L32) (m : Mem 64) : Prop := ResHeap hp h vs R h.arena_garbage h.num_irred
  h.num_redundant h.tmp_len lm vs.flags vs.arena vs.work_stk1 vs.sim_sig vs.scratch_buf tmp m
@[expose] public def GInv (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64) (nc : B32) (lm : L8)
    (tmp : L32) (s : GOut) (m : Mem 64) : Prop := GOk h vs nc s ∧ RH hp h vs R s lm tmp m
public theorem sep_hpush {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 : M64}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14) m ↔
    (P0 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P13 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P11 ⋆ P12 ⋆ P14)) m := by
  rw [show (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ P14) =
    (P0 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P13 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P11 ⋆ P12 ⋆ P14)) by ac_rfl]
public theorem hp_arrs {F_cur : LLN} {h : FullHdr} {vs : ArrVals} {ag ni nr tl : B64}
    {ws1 : L32} {ss : L64} (ctx : ResCtx F_cur h vs) (hws1 : ws1.length = 2 * h.max_vars.toNat)
    (hss : ss.length = h.max_vars.toNat) :
    BveHeapPushOk (resHdr h ag ni nr tl) vs.watch_vec vs.watch_stk vs.q_stamp ws1 vs.score ss :=
  have hb := ctx.hb
  ⟨⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le, ctx.hlens .watch_vec (by decide),
    ctx.hlens .watch_stk (by decide), ctx.hlens .q_stamp (by decide), ctx.hlens .score (by decide)⟩,
   ⟨hb.max_vars_lt, hb.cur_vars_le, hws1, hss⟩⟩
public theorem arrLens_upd {h : FullHdr} {vs : ArrVals} {ag ni nr tl : B64} {lm : L8}
    {fl ar ws1 scr tmp : L32} {ss : L64} (hl : ArrLensOk h bveResolvePairArrs vs)
    (hlm : lm.length = 2 * h.max_vars.toNat) (hfl : fl.length = h.max_vars.toNat)
    (har : ar.length = h.arena_cap.toNat) (hws1 : ws1.length = 2 * h.max_vars.toNat)
    (hss : ss.length = h.max_vars.toNat) (hscr : scr.length = h.scratch_cap.toNat)
    (htmp : tmp.length = h.max_vars.toNat) : ArrLensOk (resHdr h ag ni nr tl) bveResolvePairArrs
      { vs with lit_mark := lm, flags := fl, arena := ar, work_stk1 := ws1, sim_sig := ss,
                scratch_buf := scr, tmp_lits := tmp } := by
  have heq :
      { vs with lit_mark := lm, flags := fl, arena := ar, work_stk1 := ws1, sim_sig := ss,
                scratch_buf := scr, tmp_lits := tmp } =
      ((((((vs.set .lit_mark lm).set .flags fl).set .arena ar).set .work_stk1 ws1).set
        .sim_sig ss).set .scratch_buf scr).set .tmp_lits tmp := by cases vs; rfl
  rw [heq]
  exact arrLensOk_congr_hdr (rfl : h.CfgEq (resHdr h ag ni nr tl))
    (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set
      (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set hl .lit_mark lm hlm)
        .flags fl hfl) .arena ar har) .work_stk1 ws1 hws1) .sim_sig ss hss)
        .scratch_buf scr hscr) .tmp_lits tmp htmp)
public theorem sx32_z {b : B8} (h : b.signExtend 32 = 0#32) : b = 0#8 := by revert h b; decide
public theorem fl_rel_set {vals : L8} {fl0 fl : L32} {v : Nat}
    (hrel : BveFlagsRel vals fl0 fl) (hv : v < fl.length) (hval0 : vals[2 * v]?.getD 0#8 = 0#8) :
    BveFlagsRel vals fl0 (fl.set v ((fl[v]'hv) ||| 16#32)) := by
  refine ⟨by rw [List.length_set]; exact hrel.1, fun i hi => ?_⟩
  by_cases hiv : i = v
  · subst hiv; rw [List.getElem?_set_self hv]; refine Or.inr ⟨hval0, ?_⟩
    rcases hrel.2 i hi with heq | ⟨_, heq⟩ <;> rw [List.getElem?_eq_getElem hv] at heq
    · rw [show fl0[i]?.getD 0#32 = fl[i] by rw [← heq, Option.getD_some]]
    · rw [Option.some.inj heq, BitVec.or_assoc]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hiv)]; exact hrel.2 i hi
public theorem scr_set_hp {h : FullHdr} {scr0 scr : L32} {hlen' : B64}
    (hfr : ScrFrame scr0 scr (bveHeapIdx h) (bveHeapIdx h + 1))
    (hlen0 : scr0.length = h.scratch_cap.toNat) (h1060 : 1060 ≤ h.scratch_cap.toNat)
    (hcv : h.cur_vars.toNat < 2 ^ 32) (hbd : hlen'.toNat ≤ h.cur_vars.toNat) :
    let scr' := scr.set (bveHeapIdx h) (hlen'.setWidth 32)
    ScrFrame scr0 scr' (bveHeapIdx h) (bveHeapIdx h + 1) ∧
    (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat := by
  have hidx_lt : bveHeapIdx h < h.scratch_cap.toNat := by unfold bveHeapIdx; split <;> omega
  refine ⟨⟨by rw [List.length_set]; exact hfr.1, fun i hi hor => by
    rw [List.getElem?_set_ne (by omega)]; exact hfr.2 i hi hor⟩, ?_⟩
  rw [gD_ss (by rw [hfr.1, hlen0]; exact hidx_lt), BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega)]; exact hbd
public theorem g0_ok (h : FullHdr) (vs : ArrVals)
    (hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat) (hss : vs.sim_sig.length = h.max_vars.toNat)
    (hhlen : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) (nc : B32) :
    GOk h vs nc (g0 h vs) :=
  ⟨⟨rfl, fun _ _ => Or.inl rfl⟩, ⟨rfl, fun _ _ => Or.inl rfl⟩, ⟨rfl, fun _ _ _ => rfl⟩,
   hhlen, hws1, hss⟩
public theorem resolve_lit {F : CNF Nat} {l0 : Nat} {C1 C2 R : List Nat}
    (h1 : F.EntailsClause (cnfClause C1)) (h2 : F.EntailsClause (cnfClause C2))
    (hc1 : ∀ l ∈ C1, l = l0 ∨ l ∈ R ∨ F.EntailsClause (cnfClause [l ^^^ 1]))
    (hc2 : ∀ l ∈ C2, l = l0 ^^^ 1 ∨ l ∈ R ∨ F.EntailsClause (cnfClause [l ^^^ 1])) :
    F.EntailsClause (cnfClause R) := by
  have hmod := fwd_xor1_mod2 l0; have hdiv := nat_xor1_div2 l0; by_cases heven : l0 % 2 = 0
  · exact bve_resolve_sound (v := l0 / 2) h1 h2
      (by simpa only [show 2 * (l0 / 2) = l0 by omega] using hc1)
      (by simpa only [show 2 * (l0 / 2) + 1 = l0 ^^^ 1 by omega] using hc2)
  · exact bve_resolve_sound (v := l0 / 2) h2 h1
      (by simpa only [show 2 * (l0 / 2) = l0 ^^^ 1 by omega] using hc2)
      (by simpa only [show 2 * (l0 / 2) + 1 = l0 by omega] using hc1)
private theorem nodup_le : ∀ (n : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, _ :: _, _, hlt => absurd (hlt _ (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, xs, hnd, hlt => by
    by_cases hmem : n ∈ xs
    · have hih := nodup_le n (xs.erase n) (hnd.erase n) fun x hx =>
        have := hlt x (List.mem_of_mem_erase hx)
        have : x ≠ n := fun h => hnd.not_mem_erase (h ▸ hx); by omega
      have := List.length_erase_of_mem hmem; have := List.length_pos_of_mem hmem; omega
    · have hih := nodup_le n xs hnd fun x hx =>
        have := hlt x hx; have : x ≠ n := fun h => hmem (h ▸ hx); by omega
      omega
public theorem vals_f_ne1 {F_cur : LLN} {cv : Nat} {vals : L8} {l : Nat}
    (hvs : Level0ValsSound F_cur cv vals) (hl : l < 2 * cv) (hl_va : l < vals.length)
    (hne1 : vals[l]?.getD 0#8 ≠ 1#8) (hnz : ¬(vals[l]'hl_va).signExtend 32 = 0#32) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  have hget := gD_eq hl_va 0#8; have hdom := hvs.domain l hl; rw [hget] at hdom hne1
  rcases hdom with h0 | h1 | hff; exact absurd (by rw [h0]; rfl) hnz; exact absurd h1 hne1
  exact hvs.false_sound l hl (by rw [hget]; exact hff)
public theorem vals_f_ent {F_cur : LLN} {cv : Nat} {vals : L8} {l : Nat}
    (hvs : Level0ValsSound F_cur cv vals) (hl : l < 2 * cv) (hl_va : l < vals.length)
    (hnp : (0#32 : B32).slt ((vals[l]'hl_va).signExtend 32) = false)
    (hnz : ¬(vals[l]'hl_va).signExtend 32 = 0#32) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := vals_f_ne1 hvs hl hl_va
  (fun h1 => by rw [gD_eq hl_va] at h1; rw [h1] at hnp; exact absurd hnp (by decide)) hnz
@[expose] public def recC (ar : L32) (lit : Nat) (w : B32) : List Nat :=
  if (w &&& 0x80000000#32) ≠ 0#32 then [lit, (w &&& 0x7FFFFFFF#32).toNat]
  else arenaClauseLits ar w.toNat
@[expose] public def pLits (ar : L32) (pc : B32) : List Nat :=
  if (pc &&& 0x80000000#32) ≠ 0#32 then [(pc &&& 0x7FFFFFFF#32).toNat]
  else arenaClauseLits ar pc.toNat
public abbrev pOth (ar : L32) (l0 : Nat) (pc : B32) (l : Nat) : Prop :=
  if (pc &&& 0x80000000#32) ≠ 0#32 then l = (pc &&& 0x7FFFFFFF#32).toNat
  else l ∈ arenaClauseLits ar pc.toNat ∧ l ≠ l0
public abbrev PcOk (F_cur : LLN) (cv al : Nat) (ar : L32) (l0 : Nat) (pc : B32) : Prop :=
  if (pc &&& 0x80000000#32) ≠ 0#32 then (pc &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l0, (pc &&& 0x7FFFFFFF#32).toNat])
  else pc.toNat ∈ arenaClauseRefs ar al ∧ (∀ l ∈ arenaClauseLits ar pc.toNat, l < 2 * cv) ∧
    ((arenaClauseLits ar pc.toNat).map (· / 2)).Nodup ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar pc.toNat))
public abbrev PMrk (vals : L8) (ar : L32) (l0 : Nat) (pc : B32) (lm : L8) : Prop :=
  ∀ x, pOth ar l0 pc x → vals[x]?.getD 0#8 = 0#8 → lm[x]?.getD 0#8 = 1#8
section
variable {F_cur : LLN} {cv al l0 : Nat} {ar : L32} {pc w : B32}
public theorem pLits_nb (hn : (pc &&& 0x80000000#32) = 0#32) :
    pLits ar pc = arenaClauseLits ar pc.toNat := by unfold pLits; rw [ite_eq_right (fun h => h hn)]
public theorem pLits_bin (hb : (pc &&& 0x80000000#32) ≠ 0#32) :
    pLits ar pc = [(pc &&& 0x7FFFFFFF#32).toNat] := by unfold pLits; rw [ite_eq_left hb]
public theorem pOth_nb (hn : (pc &&& 0x80000000#32) = 0#32) {l : Nat} :
    pOth ar l0 pc l ↔ l ∈ arenaClauseLits ar pc.toNat ∧ l ≠ l0 := by
  unfold pOth; rw [ite_eq_right (fun h => h hn)]
public theorem pOth_bin (hb : (pc &&& 0x80000000#32) ≠ 0#32) {l : Nat} :
    pOth ar l0 pc l ↔ l = (pc &&& 0x7FFFFFFF#32).toNat := by unfold pOth; rw [ite_eq_left hb]
public theorem recC_ent (ha : ArenaClausesInv F_cur cv al ar)
    (hb : BveEntryOk F_cur cv al ar l0 w) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (recC ar l0 w)) := by
  unfold BveEntryOk at hb; unfold recC; split at hb <;> rename_i hc
  · rw [ite_eq_left hc]; exact hb.2
  · rw [ite_eq_right hc]; exact ha.entails w.toNat hb.1 hb.2
public theorem pcEnt_ent (hb : PcOk F_cur cv al ar l0 pc) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (recC ar l0 pc)) := by
  unfold PcOk at hb; unfold recC; split at hb <;> rename_i hc; · rw [ite_eq_left hc]; exact hb.2
  · rw [ite_eq_right hc]; exact hb.2.2.2
public theorem pLits_nd (hb : PcOk F_cur cv al ar l0 pc) : ((pLits ar pc).map (· / 2)).Nodup := by
  unfold PcOk at hb; unfold pLits; split at hb <;> rename_i hc; · rw [ite_eq_left hc]; simp
  · rw [ite_eq_right hc]; exact hb.2.2.1
public theorem pLits_lt (hb : PcOk F_cur cv al ar l0 pc) : ∀ x ∈ pLits ar pc, x < 2 * cv := by
  unfold PcOk at hb; unfold pLits; split at hb <;> rename_i hc
  · rw [ite_eq_left hc]; intro x hx; rw [List.mem_singleton.mp hx]; exact hb.1
  · rw [ite_eq_right hc]; exact hb.2.1
public theorem pcEnt_lt (hb : PcOk F_cur cv al ar l0 pc) (hl0 : l0 < 2 * cv) :
    ∀ x ∈ recC ar l0 pc, x < 2 * cv := by
  unfold PcOk at hb; unfold recC; split at hb <;> rename_i hc
  · rw [ite_eq_left hc]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    exact hl0; rw [List.mem_singleton.mp hx']; exact hb.1
  · rw [ite_eq_right hc]; exact hb.2.1
end
public abbrev tLits (tmp : L32) (n : Nat) : List Nat := (tmp.take n).map BitVec.toNat
public structure RLSt (mv cv : Nat) (ar : L32) (l0 : Nat) (pc : B32) (pcLits : List Nat) (n : Nat)
    (lm : L8) (tmp : L32) : Prop where
  lm_len : lm.length = 2 * mv
  tmp_len : tmp.length = mv
  n_le : n ≤ cv
  lits_lt : ∀ k < n, (tmp[k]?.getD 0#32).toNat < 2 * cv
  vars_nodup : ((tmp.take n).map fun x => x.toNat / 2).Nodup
  lm_supp : ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 0#8 → lm[x]?.getD 0#8 = 1#8 ∨ x ∈ tLits tmp n
  lm_one_pc : ∀ x < 2 * mv, lm[x]?.getD 0#8 = 1#8 → x ∈ pcLits
  lm_tmp_nz : ∀ x ∈ tLits tmp n, lm[x]?.getD 0#8 = 2#8 ∨ lm[x]?.getD 0#8 = 3#8
  lm_one_disj :
    ∀ x < 2 * mv, lm[x]?.getD 0#8 = 1#8 → x / 2 ∉ ((tmp.take n).map fun y => y.toNat / 2)
  tmp_pc3 : ∀ x ∈ tLits tmp n, pOth ar l0 pc x → lm[x]?.getD 0#8 = 3#8
public noncomputable abbrev RLS (h : FullHdr) (vs : ArrVals) (l0 pc : B32) (n : Nat)
    (lm : L8) (tmp : L32) : Prop :=
  RLSt h.max_vars.toNat h.cur_vars.toNat vs.arena l0.toNat pc (pLits vs.arena pc) n lm tmp
section
variable {mv cv n : Nat} {ar : L32} {l0 : Nat} {pc : B32} {pcLits : List Nat} {lm : L8} {tmp : L32}
public theorem rls_init (hlm : lm.length = 2 * mv) (htmp : tmp.length = mv)
    (hclr : LitMarksClear mv lm) : RLSt mv cv ar l0 pc pcLits 0 lm tmp :=
  ⟨hlm, htmp, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), by simp,
   fun x hx hnz => absurd (hclr x hx) hnz, fun x hx h1 => absurd (hclr x hx) (by rw [h1]; decide),
   fun _ hm => by simp [tLits] at hm, fun _ _ _ => by simp, fun _ hm => by simp [tLits] at hm⟩
private theorem rls_m1 {l : Nat} (hst : RLSt mv cv ar l0 pc pcLits 0 lm tmp) (hl_mv : l < 2 * mv)
    (hl_pc : l ∈ pcLits) : RLSt mv cv ar l0 pc pcLits 0 (lm.set l 1#8) tmp := by
  refine ⟨by rw [List.length_set, hst.lm_len], hst.tmp_len, Nat.zero_le _, hst.lits_lt,
    hst.vars_nodup, fun x hx hnz => ?_, fun x hx h1 => ?_, fun _ hm => by simp [tLits] at hm,
    fun _ _ _ => by simp, fun _ hm => by simp [tLits] at hm⟩
  · by_cases hxl : x = l
    · subst hxl; rw [gD_ss (by rw [hst.lm_len]; exact hl_mv)]; exact Or.inl rfl
    · rw [gD_sn (Ne.symm hxl)] at hnz ⊢; exact hst.lm_supp x hx hnz
  · by_cases hxl : x = l; · subst hxl; exact hl_pc
    · rw [gD_sn (Ne.symm hxl)] at h1; exact hst.lm_one_pc x hx h1
private theorem rls_lt {l : Nat} (hst : RLSt mv cv ar l0 pc pcLits n lm tmp) (hcv : cv ≤ mv)
    (hl : l < 2 * cv) (hnm : l / 2 ∉ ((tmp.take n).map fun x => x.toNat / 2)) : n < cv := by
  have hnd := List.nodup_cons.mpr ⟨hnm, hst.vars_nodup⟩
  have hlt : ∀ v ∈ (l / 2 :: ((tmp.take n).map fun x => x.toNat / 2)), v < cv := fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hrest; · omega
    · obtain ⟨y, hy_mem, rfl⟩ := List.mem_map.mp hrest
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hy_mem
      have hk_n : k < n := by simp [List.length_take, hst.tmp_len] at hk; omega
      have h0 := hst.lits_lt k hk_n; have := hst.n_le; have := hst.tmp_len
      rw [show tmp[k]?.getD 0#32 = y by rw [gD_eq (by omega), ← hget, List.getElem_take]] at h0
      omega
  have hlen := nodup_le cv _ hnd hlt
  have htl : ((tmp.take n).map fun x => x.toNat / 2).length = n := by
    have := hst.n_le; rw [List.length_map, List.length_take, hst.tmp_len]; omega
  rw [List.length_cons, htl] at hlen; omega
private theorem rls_push {l : B32} {tag : B8} (hst : RLSt mv cv ar l0 pc pcLits n lm tmp)
    (hcv : cv ≤ mv) (hl : l.toNat < 2 * cv) (htag : tag = 2#8 ∨ tag = 3#8)
    (hnm : l.toNat / 2 ∉ ((tmp.take n).map fun x => x.toNat / 2))
    (hdisj_new : ∀ x < 2 * mv, x ≠ l.toNat → lm[x]?.getD 0#8 = 1#8 → x / 2 ≠ l.toNat / 2)
    (hpc_new : pOth ar l0 pc l.toNat → tag = 3#8) : n < cv ∧
    RLSt mv cv ar l0 pc pcLits (n + 1) (lm.set l.toNat tag) (tmp.set n l) ∧
    tLits (tmp.set n l) (n + 1) = tLits tmp n ++ [l.toNat] := by
  have hn_lt := rls_lt hst hcv hl hnm; have hn_tmp : n < tmp.length := by rw [hst.tmp_len]; omega
  have htake : (tmp.set n l).take (n + 1) = tmp.take n ++ [l] := by
    refine List.ext_getElem (by simp [List.length_take, List.length_set, hst.tmp_len]; omega)
      fun k hk1 _ => by
        have hlen_t : (tmp.take n).length = n := by rw [List.length_take, hst.tmp_len]; omega
        by_cases hkn : k < n
        · rw [List.getElem_take, List.getElem_append_left (by omega), List.getElem_take,
            List.getElem_set_ne (by omega)]
        · have hke : k = n := by simp [List.length_take, List.length_set, hst.tmp_len] at hk1; omega
          subst hke; rw [List.getElem_take, List.getElem_append_right (by omega)]; simp [hlen_t]
  have hlits_eq : tLits (tmp.set n l) (n + 1) = tLits tmp n ++ [l.toNat] := by
    unfold tLits; rw [htake, List.map_append]; rfl
  have htag_ne1 : tag ≠ 1#8 := by rcases htag with rfl | rfl <;> decide
  have hss : (lm.set l.toNat tag)[l.toNat]?.getD 0#8 = tag := gD_ss (by rw [hst.lm_len]; omega) _ _
  refine ⟨hn_lt, ⟨by rw [List.length_set, hst.lm_len], by rw [List.length_set, hst.tmp_len],
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hlits_eq⟩
  · intro k hk; by_cases hkn : k = n; · subst hkn; rw [gD_ss hn_tmp]; exact hl
    · rw [gD_sn (Ne.symm hkn)]; exact hst.lits_lt k (by omega)
  · rw [htake, List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨hst.vars_nodup, by simp, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst hb; exact hnm (heq ▸ ha)⟩
  · intro x hx hnz; rw [hlits_eq, List.mem_append, List.mem_singleton]
    by_cases hxl : x = l.toNat; · subst hxl; exact Or.inr (Or.inr rfl)
    · rw [gD_sn (Ne.symm hxl)] at hnz ⊢
      rcases hst.lm_supp x hx hnz with h1 | hm; exact Or.inl h1; exact Or.inr (Or.inl hm)
  · intro x hx h1; by_cases hxl : x = l.toNat
    · subst hxl; rw [hss] at h1; exact absurd h1 htag_ne1
    · rw [gD_sn (Ne.symm hxl)] at h1; exact hst.lm_one_pc x hx h1
  · intro x hx; rw [hlits_eq, List.mem_append, List.mem_singleton] at hx
    rcases hx with hprev | rfl
    · by_cases hxl : x = l.toNat; · subst hxl; rw [hss]; exact htag
      · rw [gD_sn (Ne.symm hxl)]; exact hst.lm_tmp_nz x hprev
    · rw [hss]; exact htag
  · intro x hx h1; by_cases hxl : x = l.toNat
    · subst hxl; rw [hss] at h1; exact absurd h1 htag_ne1
    · rw [gD_sn (Ne.symm hxl)] at h1
      rw [htake, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
      rintro (hprev | heq); exact hst.lm_one_disj x hx h1 hprev; exact hdisj_new x hx hxl h1 heq
  · intro x hx hpo; rw [hlits_eq, List.mem_append, List.mem_singleton] at hx
    rcases hx with hprev | rfl
    · by_cases hxl : x = l.toNat; · subst hxl; rw [hss]; exact hpc_new hpo
      · rw [gD_sn (Ne.symm hxl)]; exact hst.tmp_pc3 x hprev hpo
    · rw [hss]; exact hpc_new hpo
public theorem rls_pnc {l : B32} (hst : RLSt mv cv ar l0 pc pcLits n lm tmp) (hcv : cv ≤ mv)
    (hl : l.toNat < 2 * cv) (hmk0 : lm[l.toNat]?.getD 0#8 = 0#8)
    (hmk1 : lm[l.toNat ^^^ 1]?.getD 0#8 = 0#8) (hl_npc : ¬pOth ar l0 pc l.toNat) : n < cv ∧
    RLSt mv cv ar l0 pc pcLits (n + 1) (lm.set l.toNat 2#8) (tmp.set n l) ∧
    tLits (tmp.set n l) (n + 1) = tLits tmp n ++ [l.toNat] := by
  have hxor := fwd_xor1_mod2 l.toNat; have hdiv := nat_xor1_div2 l.toNat
  have hnm : l.toNat / 2 ∉ ((tmp.take n).map fun x => x.toNat / 2) := fun hmem => by
    obtain ⟨y, hy_mem, _⟩ := List.mem_map.mp hmem
    have hnz : lm[y.toNat]?.getD 0#8 ≠ 0#8 := by
      rcases hst.lm_tmp_nz y.toNat (List.mem_map.mpr ⟨y, hy_mem, rfl⟩) with h2 | h3 <;> simp_all
    rcases (by omega : y.toNat = l.toNat ∨ y.toNat = l.toNat ^^^ 1) with h0 | h1
    · exact hnz (h0 ▸ hmk0)
    · exact hnz (h1 ▸ hmk1)
  refine rls_push hst hcv hl (Or.inl rfl) hnm (fun x _ _ h1 _ => ?_) (fun h => absurd h hl_npc)
  have hx1 : x = l.toNat ^^^ 1 := (by omega); rw [hx1, hmk1] at h1; exact absurd h1 (by decide)
public theorem rls_ppc {l : B32} (hst : RLSt mv cv ar l0 pc pcLits n lm tmp) (hcv : cv ≤ mv)
    (hl : l.toNat < 2 * cv) (hpc_nd : (pcLits.map (· / 2)).Nodup)
    (hmk1 : lm[l.toNat]?.getD 0#8 = 1#8) : n < cv ∧
    RLSt mv cv ar l0 pc pcLits (n + 1) (lm.set l.toNat 3#8) (tmp.set n l) ∧
    tLits (tmp.set n l) (n + 1) = tLits tmp n ++ [l.toNat] := by
  refine rls_push hst hcv hl (Or.inr rfl) (hst.lm_one_disj l.toNat (by omega) hmk1)
    (fun x hx hne h1 hdiv => ?_) (fun _ => rfl)
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp (hst.lm_one_pc x hx h1)
  obtain ⟨il, hil, hgetl⟩ := List.mem_iff_getElem.mp (hst.lm_one_pc l.toNat (by omega) hmk1)
  rcases Nat.lt_trichotomy ix il with hlt | h_eq | hgt
  · have hd := List.pairwise_iff_getElem.mp hpc_nd ix il (by rw [List.length_map]; exact hix)
      (by rw [List.length_map]; exact hil) hlt
    exact absurd hdiv (by simpa [List.getElem_map, hgetl] using hd)
  · subst h_eq; exact hne hgetl
  · have hd := List.pairwise_iff_getElem.mp hpc_nd il ix (by rw [List.length_map]; exact hil)
      (by rw [List.length_map]; exact hix) hgt
    exact absurd hdiv.symm (by simpa [List.getElem_map, hgetl] using hd)
end
private theorem u8_eq0 {b : B8} (h : BitVec.setWidth 32 b = 0#32) : b = 0#8 := by revert h b; decide
private theorem u8_eq1 {b : B8} (h : BitVec.setWidth 32 b = 1#32) : b = 1#8 := by revert h b; decide
public theorem u8_ne0 {b : B8} (h : ¬BitVec.setWidth 32 b = 0#32) : b ≠ 0#8 :=
  fun hb => h (hb ▸ rfl)
public theorem u8_ne3 {b : B8} (h : ¬BitVec.setWidth 32 b = 3#32) : b ≠ 3#8 :=
  fun hb => h (hb ▸ rfl)
public theorem bv_xor1 (l : B32) : (l ^^^ 1#32).toNat = l.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor]; rfl
public theorem sx32_ne0 {vals : L8} {l : Nat} (hl : l < vals.length)
    (hne : ¬(vals[l]'hl).signExtend 32 = 0#32) : vals[l]?.getD 0#8 ≠ 0#8 := fun h0 =>
  hne (congrArg (BitVec.signExtend 32) (by simpa only [gD_eq hl] using h0))
public theorem lm_z {lm : L8} {idx : Nat} (hi : idx < lm.length)
    (h : BitVec.setWidth 32 (lm[idx]'hi) = 0#32) : lm[idx]?.getD 0#8 = 0#8 := by
  rw [gD_eq hi]; exact u8_eq0 h
public theorem lm_o {lm : L8} {idx : Nat} (hi : idx < lm.length)
    (h : BitVec.setWidth 32 (lm[idx]'hi) = 1#32) : lm[idx]?.getD 0#8 = 1#8 := by
  rw [gD_eq hi]; exact u8_eq1 h
public theorem lm1_set {mv : Nat} {P : Nat → Prop} {lm : L8} {l : Nat} {v : B8}
    (hpred : ∀ x < 2 * mv, lm[x]?.getD 0#8 = 1#8 → P x) (hv : v ≠ 1#8) (hl : l < lm.length) :
    ∀ x < 2 * mv, (lm.set l v)[x]?.getD 0#8 = 1#8 → P x := fun x hx h1 => by
  by_cases hxl : x = l; · subst hxl; rw [gD_ss hl] at h1; exact absurd h1 hv
  · rw [gD_sn (Ne.symm hxl)] at h1; exact hpred x hx h1
public theorem pm_set_nc {vals : L8} {ar : L32} {l0 : Nat} {pc : B32} {lm : L8} {l : Nat}
    (hpm : PMrk vals ar l0 pc lm) (hmk0 : lm[l]?.getD 0#8 = 0#8) :
    PMrk vals ar l0 pc (lm.set l 2#8) := fun x hpo hv => by
  have h1 := hpm x hpo hv
  have hne : x ≠ l := fun heq => by rw [heq, hmk0] at h1; exact absurd h1 (by decide)
  rw [gD_sn (Ne.symm hne)]; exact h1
public theorem npc_mk0 {vals : L8} {ar : L32} {l0 : Nat} {pc : B32} {lm : L8} {l : Nat}
    (hpm : PMrk vals ar l0 pc lm) (hmk0 : lm[l]?.getD 0#8 = 0#8) (hv0 : vals[l]?.getD 0#8 = 0#8) :
    ¬pOth ar l0 pc l := fun hpo => by
  have h1 := hpm l hpo hv0; rw [hmk0] at h1; exact absurd h1 (by decide)
public theorem lg_ent_bd {F_cur : LLN} {cv al : Nat} {ar : L32} {lit : Nat} {w : B32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hb : BveEntryOk F_cur cv al ar lit w) (hnb : (w &&& 0x80000000#32) = 0#32) :
    recC ar lit w = arenaClauseLits ar w.toNat ∧ w.toNat ∈ arenaClauseRefs ar al ∧
    arenaClauseGarb ar w.toNat = false ∧ ∃ (hcr2 : w.toNat + 2 < ar.length),
      w.toNat + 3 + (ar[w.toNat + 2]'hcr2).toNat ≤ ar.length := by
  unfold BveEntryOk at hb; rw [ite_eq_right (fun h => h hnb)] at hb
  have hwf := ha.refs_wf w.toNat hb.1; have hcr2 : w.toNat + 2 < ar.length := by omega
  have hsz : (ar[w.toNat + 2]'hcr2).toNat = arenaClauseSize ar w.toNat := by
    unfold arenaClauseSize; rw [gD_eq hcr2]
  exact ⟨by unfold recC; rw [ite_eq_right (fun h => h hnb)], hb.1, hb.2, hcr2, by omega⟩
public theorem pc_lg_bd {F_cur : LLN} {cv al : Nat} {ar : L32} {l0 : Nat} {pc : B32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar) (hb : PcOk F_cur cv al ar l0 pc)
    (hnb : (pc &&& 0x80000000#32) = 0#32) : recC ar l0 pc = arenaClauseLits ar pc.toNat ∧
    pc.toNat ∈ arenaClauseRefs ar al ∧ (∀ l ∈ arenaClauseLits ar pc.toNat, l < 2 * cv) ∧
    ∃ (hcr2 : pc.toNat + 2 < ar.length),
      pc.toNat + 3 + (ar[pc.toNat + 2]'hcr2).toNat ≤ ar.length := by
  unfold PcOk at hb; rw [ite_eq_right (fun h => h hnb)] at hb
  have hwf := ha.refs_wf pc.toNat hb.1; have hcr2 : pc.toNat + 2 < ar.length := by omega
  have hsz : (ar[pc.toNat + 2]'hcr2).toNat = arenaClauseSize ar pc.toNat := by
    unfold arenaClauseSize; rw [gD_eq hcr2]
  exact ⟨by unfold recC; rw [ite_eq_right (fun h => h hnb)], hb.1, hb.2.1, hcr2, by omega⟩
private theorem res_large_lit_lt {cv cr i : Nat} {ar : L32}
    (hll : ∀ l ∈ arenaClauseLits ar cr, l < 2 * cv) (hcr2 : cr + 2 < ar.length)
    (hbd : cr + 3 + (ar[cr + 2]'hcr2).toNat ≤ ar.length) (hi : i < (ar[cr + 2]'hcr2).toNat) :
    (ar[cr + 3 + i]'(by omega)).toNat < 2 * cv := by
  have hsz : arenaClauseSize ar cr = (ar[cr + 2]'hcr2).toNat := by
    unfold arenaClauseSize; rw [gD_eq hcr2]
  exact hll _ ((arenaClauseLits_mem_iff (by rw [hsz]; exact hbd)).mpr
    ⟨i, by rw [hsz]; exact hi, by rw [gD_eq (by omega)]⟩)
public theorem pc_bin_bd {F_cur : LLN} {mv cv al : Nat} {ar : L32} {vals lm : L8} {l0 : Nat}
    {pc : B32} (hcv : cv ≤ mv) (hva : vals.length = 2 * mv) (hlm : lm.length = 2 * mv)
    (hb : PcOk F_cur cv al ar l0 pc) (hbin : (pc &&& 0x80000000#32) ≠ 0#32) :
    recC ar l0 pc = [l0, (pc &&& 0x7FFFFFFF#32).toNat] ∧ (pc &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (pc &&& 0x7FFFFFFF#32).toNat < vals.length ∧ (pc &&& 0x7FFFFFFF#32).toNat < lm.length := by
  unfold PcOk at hb; rw [ite_eq_left hbin] at hb
  exact ⟨by unfold recC; rw [ite_eq_left hbin], hb.1, by omega, by omega⟩
public theorem bin_ent_bd {F_cur : LLN} {mv cv al : Nat} {ar : L32} {vals lm : L8} {lit : Nat}
    {w : B32} (hcv : cv ≤ mv) (hva : vals.length = 2 * mv) (hlm : lm.length = 2 * mv)
    (hb : BveEntryOk F_cur cv al ar lit w) (hbin : (w &&& 0x80000000#32) ≠ 0#32) :
    recC ar lit w = [lit, (w &&& 0x7FFFFFFF#32).toNat] ∧ (w &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (w &&& 0x7FFFFFFF#32).toNat < vals.length ∧ (w &&& 0x7FFFFFFF#32).toNat < lm.length ∧
    ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat = (w &&& 0x7FFFFFFF#32).toNat ^^^ 1 ∧
    ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat < lm.length := by
  unfold BveEntryOk at hb; rw [ite_eq_left hbin] at hb
  have hxor := bv_xor1 (w &&& 0x7FFFFFFF#32); have hlt1 := elim_nat_xor1_lt_two_mul hb.1
  exact ⟨by unfold recC; rw [ite_eq_left hbin], hb.1, by omega, by omega, hxor, by omega⟩
public theorem lg_it_bd {mv cv cr : Nat} {ar : L32} {vals lm : L8} {i : B32} (hcv : cv ≤ mv)
    (hva : vals.length = 2 * mv) (hlm : lm.length = 2 * mv)
    (hll : ∀ l ∈ arenaClauseLits ar cr, l < 2 * cv) (hcr2 : cr + 2 < ar.length)
    (hbd : cr + 3 + (ar[cr + 2]'hcr2).toNat ≤ ar.length) (hi : i.toNat < (ar[cr + 2]'hcr2).toNat) :
    ∃ (hcr3i : cr + i.toNat + 3 < ar.length), (i + 1#32).toNat = i.toNat + 1 ∧
      (ar[cr + i.toNat + 3]'hcr3i).toNat < 2 * cv ∧ (ar[cr + i.toNat + 3]'hcr3i).toNat < vals.length
      ∧ (ar[cr + i.toNat + 3]'hcr3i).toNat < lm.length ∧
      ((ar[cr + i.toNat + 3]'hcr3i) ^^^ 1#32).toNat = (ar[cr + i.toNat + 3]'hcr3i).toNat ^^^ 1 ∧
      ((ar[cr + i.toNat + 3]'hcr3i) ^^^ 1#32).toNat < lm.length ∧
      ar[cr + 3 + i.toNat]?.getD 0#32 = ar[cr + i.toNat + 3]'hcr3i := by
  have hcr3i : cr + i.toNat + 3 < ar.length := by omega
  have hl_eq : ar[cr + 3 + i.toNat]'(by omega) = ar[cr + i.toNat + 3]'hcr3i := by congr 1; omega
  have hl_lt : (ar[cr + i.toNat + 3]'hcr3i).toNat < 2 * cv :=
    hl_eq ▸ res_large_lit_lt hll hcr2 hbd hi
  have hlt1 := elim_nat_xor1_lt_two_mul hl_lt
  exact ⟨hcr3i, bv1_add hi (BitVec.isLt _), hl_lt, by omega, by omega, bv_xor1 _,
    by rw [bv_xor1]; omega, by rw [gD_eq (by omega), hl_eq]⟩
public theorem lg_it_bdg {mv cv : Nat} {ar0 ar : L32} {pc i : B32} (hlm : Nat) (hcv : cv ≤ mv)
    (hll : ∀ l ∈ arenaClauseLits ar0 pc.toNat, l < 2 * cv) (hcr2_0 : pc.toNat + 2 < ar0.length)
    (hbd_0 : pc.toNat + 3 + (ar0[pc.toNat + 2]'hcr2_0).toNat ≤ ar0.length)
    (har_len : ar.length = ar0.length) (hcr2 : pc.toNat + 2 < ar.length)
    (hsz_eq : (ar[pc.toNat + 2]'hcr2).toNat = (ar0[pc.toNat + 2]'hcr2_0).toNat)
    (h3eq : ∀ j < (ar0[pc.toNat + 2]'hcr2_0).toNat, ar[pc.toNat + 3 + j]? = ar0[pc.toNat + 3 + j]?)
    (hi : i.toNat < (ar[pc.toNat + 2]'hcr2).toNat) (hlm_eq : hlm = 2 * mv) :
    ∃ (hcr3i : pc.toNat + i.toNat + 3 < ar.length), (i + 1#32).toNat = i.toNat + 1 ∧
      (ar[pc.toNat + i.toNat + 3]'hcr3i).toNat < 2 * cv ∧
      (ar[pc.toNat + i.toNat + 3]'hcr3i).toNat < hlm ∧
      ar[pc.toNat + 3 + i.toNat]?.getD 0#32 = ar[pc.toNat + i.toNat + 3]'hcr3i := by
  have hi0 : i.toNat < (ar0[pc.toNat + 2]'hcr2_0).toNat := hsz_eq ▸ hi
  have hcr3i : pc.toNat + i.toNat + 3 < ar.length := by omega
  have hlt0 := res_large_lit_lt hll hcr2_0 hbd_0 hi0
  have heq_3 : ar[pc.toNat + i.toNat + 3]'hcr3i = ar0[pc.toNat + 3 + i.toNat]'(by omega) := by
    have := h3eq i.toNat hi0; rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at this; rw [← Option.some.inj this]; congr 1; omega
  exact ⟨hcr3i, bv1_add hi (BitVec.isLt _), by rw [heq_3]; exact hlt0, by rw [heq_3]; omega,
    by rw [gD_eq (by omega)]; congr 1; omega⟩
public theorem pc_garb_bd {F_cur : LLN} {h : FullHdr} {vs : ArrVals} {l0 pc nc : B32} {ar : L32}
    (ctx : ResCtx F_cur h vs)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hgarb : GateClausesMarkedGarb (fun i => (nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat)
      vs.arena ar) (hpc_nb : (pc &&& 0x80000000#32) = 0#32) :
    ∃ (hcr2_0 : pc.toNat + 2 < vs.arena.length) (hpc2_ar2 : pc.toNat + 2 < ar.length),
      pc.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (∀ l ∈ arenaClauseLits vs.arena pc.toNat, l < 2 * h.cur_vars.toNat) ∧
      vs.arena.length = h.arena_cap.toNat ∧ ar.length = h.arena_cap.toNat ∧
      pc.toNat + 3 + (vs.arena[pc.toNat + 2]'hcr2_0).toNat ≤ vs.arena.length ∧
      (ar[pc.toNat + 2]'hpc2_ar2).toNat = (vs.arena[pc.toNat + 2]'hcr2_0).toNat ∧
      arenaClauseSize vs.arena pc.toNat = (vs.arena[pc.toNat + 2]'hcr2_0).toNat ∧
      ∀ i < (vs.arena[pc.toNat + 2]'hcr2_0).toNat,
        ar[pc.toNat + 3 + i]? = vs.arena[pc.toNat + 3 + i]? := by
  have har0 := ctx.ar; have hal := ctx.al; have har2 : ar.length = h.arena_cap.toNat :=
    hgarb.1.trans har0
  obtain ⟨_, hpc_ref, hll, hcr2_0, hbd_0⟩ := pc_lg_bd (by omega) ctx.ha hpc_ok hpc_nb
  have hsz_0 : arenaClauseSize vs.arena pc.toNat = (vs.arena[pc.toNat + 2]'hcr2_0).toNat := by
    unfold arenaClauseSize; rw [gD_eq hcr2_0]
  have hwf_pc := ctx.ha.refs_wf pc.toNat hpc_ref
  have hne : ∀ j, pc.toNat + 2 ≤ j → j < pc.toNat + 3 + (vs.arena[pc.toNat + 2]'hcr2_0).toNat →
      ¬ ((nc &&& 0x80000000#32) = 0#32 ∧ j = nc.toNat) := fun j hj1 hj2 ⟨hnc_nb, _⟩ => by
    have ⟨_, hnc_ref, _, _, _⟩ := lg_ent_bd (by omega) ctx.ha hnc_ok hnc_nb
    have := arenaScanRefs_disjoint hpc_ref hnc_ref (by omega)
    have := hwf_pc.2.2.1; have := hwf_pc.2.2.2.1; omega
  have h2eq : ar[pc.toNat + 2]? = vs.arena[pc.toNat + 2]? := by
    rcases hgarb.2 (pc.toNat + 2) (by omega) with h | ⟨hp, _⟩; exact h
    exact absurd hp (hne _ (by omega) (by omega))
  have h3eq : ∀ i < (vs.arena[pc.toNat + 2]'hcr2_0).toNat,
      ar[pc.toNat + 3 + i]? = vs.arena[pc.toNat + 3 + i]? := fun i hi => by
    rcases hgarb.2 (pc.toNat + 3 + i) (by omega) with h | ⟨hp, _⟩; exact h
    exact absurd hp (hne _ (by omega) (by omega))
  have hpc2_ar2 : pc.toNat + 2 < ar.length := by omega
  have hsz_eq : (ar[pc.toNat + 2]'hpc2_ar2).toNat = (vs.arena[pc.toNat + 2]'hcr2_0).toNat := by
    rw [List.getElem?_eq_getElem hpc2_ar2, List.getElem?_eq_getElem hcr2_0] at h2eq
    exact congrArg BitVec.toNat (Option.some.inj h2eq)
  exact ⟨hcr2_0, hpc2_ar2, hpc_ref, hll, har0, har2, hbd_0, hsz_eq, hsz_0, h3eq⟩
public abbrev cov (F_cur : LLN) (piv : Nat) (lm : L8) (tmp : L32) (rlen l : Nat) : Prop :=
  l = piv ∨ lm[l]?.getD 0#8 = 1#8 ∨ l ∈ tLits tmp rlen ∨
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])
public noncomputable abbrev PCov (F_cur : LLN) (vs : ArrVals) (l0 pc : B32) (rl : Nat)
    (lm : L8) (tmp : L32) : Prop :=
  ∀ l ∈ recC vs.arena l0.toNat pc, cov F_cur l0.toNat lm tmp rl l
public noncomputable abbrev NCov (F_cur : LLN) (vs : ArrVals) (l0 nc : B32) (rl : Nat)
    (lm : L8) (tmp : L32) : Prop :=
  ∀ l ∈ recC vs.arena (l0.toNat ^^^ 1) nc, cov F_cur (l0.toNat ^^^ 1) lm tmp rl l
section
variable {F_cur : LLN} {piv rlen : Nat} {lm : L8} {tmp : L32}
public theorem cov_m1 {l : Nat} (hl : l < lm.length) {x : Nat}
    (hcov : cov F_cur piv lm tmp rlen x) : cov F_cur piv (lm.set l 1#8) tmp rlen x := by
  rcases hcov with h1 | h2 | h3 | h4; exact Or.inl h1
  · right; left; by_cases hxl : x = l; · subst hxl; rw [gD_ss hl]
    · rw [gD_sn (Ne.symm hxl)]; exact h2
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))
public theorem cov_pnc {l : B32} {x : Nat} (hcov : cov F_cur piv lm tmp rlen x)
    (hmk0 : lm[l.toNat]?.getD 0#8 = 0#8)
    (hsub : ∀ y ∈ tLits tmp rlen, y ∈ tLits (tmp.set rlen l) (rlen + 1)) :
    cov F_cur piv (lm.set l.toNat 2#8) (tmp.set rlen l) (rlen + 1) x := by
  rcases hcov with h1 | h2 | h3 | h4; exact Or.inl h1
  · right; left; have hne : x ≠ l.toNat := fun heq => by
      rw [heq, hmk0] at h2; exact absurd h2 (by decide)
    rw [gD_sn (Ne.symm hne)]; exact h2
  · exact Or.inr (Or.inr (Or.inl (hsub x h3)))
  · exact Or.inr (Or.inr (Or.inr h4))
public theorem cov_ppc {l : B32} {x : Nat} (hcov : cov F_cur piv lm tmp rlen x)
    (hpush : tLits (tmp.set rlen l) (rlen + 1) = tLits tmp rlen ++ [l.toNat]) :
    cov F_cur piv (lm.set l.toNat 3#8) (tmp.set rlen l) (rlen + 1) x := by
  rcases hcov with h1 | h2 | h3 | h4; exact Or.inl h1
  · by_cases hxl : x = l.toNat
    · subst hxl; right; right; left; rw [hpush]; exact List.mem_append.mpr (Or.inr (by simp))
    · right; left; rw [gD_sn (Ne.symm hxl)]; exact h2
  · right; right; left; rw [hpush]; exact List.mem_append.mpr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inr h4))
end
public theorem nc_nz_cov {F_cur : LLN} {h : FullHdr} {vs : ArrVals} {l0 pc : B32} {rl idx : Nat}
    {lm : L8} {tmp : L32} (hst : RLS h vs l0 pc rl lm tmp) (hidx : idx < 2 * h.max_vars.toNat)
    (hnz : lm[idx]?.getD 0#8 ≠ 0#8) (piv : Nat) : cov F_cur piv lm tmp rl idx := by
  rcases hst.lm_supp idx hidx hnz with h1 | hm
  exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (Or.inl hm))
public theorem clr_lm {mv : Nat} {pcLits : List Nat} {rl l : Nat} {lm0 lm : L8} {tmp : L32}
    (hlen : lm.length = 2 * mv) (hinv : ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 0#8 →
      (lm0[x]?.getD 0#8 = 1#8 ∧ x ∈ pcLits) ∨ x ∈ tLits tmp rl) : (lm.set l 0#8).length = 2 * mv ∧
    ∀ x < 2 * mv, (lm.set l 0#8)[x]?.getD 0#8 ≠ 0#8 →
      (lm0[x]?.getD 0#8 = 1#8 ∧ x ∈ pcLits) ∨ x ∈ tLits tmp rl :=
  ⟨by rw [List.length_set, hlen], fun x hx hnz => by
    by_cases hxl : x = l; · subst hxl; rw [gD_ss (by omega)] at hnz; exact absurd rfl hnz
    · rw [gD_sn (Ne.symm hxl)] at hnz; exact hinv x hx hnz⟩
public theorem clr_tmp {mv rl k l : Nat} {lm : L8} {tmp : L32} (hlen : lm.length = 2 * mv)
    (hl : l = (tmp[k]?.getD 0#32).toNat) (hinv : ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 0#8 →
      ∃ j, k ≤ j ∧ j < rl ∧ x = (tmp[j]?.getD 0#32).toNat) : (lm.set l 0#8).length = 2 * mv ∧
    ∀ x < 2 * mv, (lm.set l 0#8)[x]?.getD 0#8 ≠ 0#8 →
      ∃ j, k + 1 ≤ j ∧ j < rl ∧ x = (tmp[j]?.getD 0#32).toNat :=
  ⟨by rw [List.length_set, hlen], fun x hx hnz => by
    by_cases hxl : x = l; · subst hxl; rw [gD_ss (by omega)] at hnz; exact absurd rfl hnz
    · rw [gD_sn (Ne.symm hxl)] at hnz; obtain ⟨j, hj1, hj2, hj3⟩ := hinv x hx hnz
      exact ⟨j, by have : j ≠ k := fun heq => hxl (by rw [hj3, heq, hl]); omega, hj2, hj3⟩⟩
public noncomputable abbrev P1Ok (h : FullHdr) (vs : ArrVals) (l0 pc : B32)
    (lm : L8) : Prop :=
  ∀ x < 2 * h.max_vars.toNat, lm[x]?.getD 0#8 = 1#8 →
    vs.values[x]?.getD 0#8 = 0#8 ∧ ((pc &&& 0x80000000#32) = 0#32 → x ≠ l0.toNat)
@[expose] public noncomputable def P1Inv (hp : B64) (F_cur : LLN) (h : FullHdr) (vs : ArrVals)
    (R : M64) (l0 pc : B32) (lm1 : L8) (m1 : Mem 64) : Prop := RLS h vs l0 pc 0 lm1 vs.tmp_lits ∧
  P1Ok h vs l0 pc lm1 ∧ PMrk vs.values vs.arena l0.toNat pc lm1 ∧
  PCov F_cur vs l0 pc 0 lm1 vs.tmp_lits ∧ RH0 hp h vs R lm1 vs.tmp_lits m1
public theorem p1_mark {h : FullHdr} {vs : ArrVals} {l0 pc : B32} {lm : L8} {l : Nat}
    (hst : RLS h vs l0 pc 0 lm vs.tmp_lits) (h1ok : P1Ok h vs l0 pc lm)
    (hl_mv : l < 2 * h.max_vars.toNat) (hl_va : l < vs.values.length)
    (hv_sext : (vs.values[l]'hl_va).signExtend 32 = 0#32) (hl_pc : l ∈ pLits vs.arena pc)
    (hne0 : (pc &&& 0x80000000#32) = 0#32 → l ≠ l0.toNat) :
    RLS h vs l0 pc 0 (lm.set l 1#8) vs.tmp_lits ∧ P1Ok h vs l0 pc (lm.set l 1#8) := by
  have hv0 : vs.values[l]?.getD 0#8 = 0#8 := by rw [gD_eq hl_va]; exact sx32_z hv_sext
  refine ⟨rls_m1 hst hl_mv hl_pc, fun x hx h1 => ?_⟩
  by_cases hxl : x = l; · subst hxl; exact ⟨hv0, hne0⟩
  · rw [gD_sn (Ne.symm hxl)] at h1; exact h1ok x hx h1

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ResolventPair
