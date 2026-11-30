/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.BcpWatchHelpers
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.BcpFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.BcpPropHelpers
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.WpOvfFlush
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.WpInnerHelpers
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.WpInnerBin
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.WpInnerLarge
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.WpInnerLoop
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv1
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Logic.C0Step

/-!
# Kissat Canonical Post-Scan & Compaction WP Proofs (`PropSearch.WpPost`)

Plain `public section` (`@[expose]` ONLY on concrete AST `Expr` builders, `0` `@[expose]` on
theorems/lemmas, `0` legacy imports, `<= 100` cols, every theorem `<= 320` lines):
1. `S13Scr`, `S13HQ`, and exit/ticks lemmas (`s13_post_ticks_wp`, `s13_exit_hQ`,
   `s13_outer_flush_ret`, `s13_post_exit_brk2`, `s13_post_exit_brk1`).
2. Parameterized post-scan AST builders (`s13PostTicksExpr`, `s13PostBrkContExpr`,
   `s13PostFlushExpr`, `s13CompactAndPostExpr`).
3. Post-scan WP proofs (`s13_post_brk_cont_wp`, `s13_post_flush_wp`, `s13_compact_post_wp`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.PropSearch

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.C0HeadStep LeanQbe.T.C0Step LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.PropSearch
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
open LeanQbe.T.Examples.Kissat.Proof.PropSearch.BcpPropTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.PropSearch.BcpPropTactics

private theorem fastPropMem_def (s0 sem : FullState) :
    fastPropMem s0 sem =
      { core :=
          { s0.core with
            cur_vars := sem.core.cur_vars, arena_len := sem.core.arena_len,
            wlen := sem.core.wlen, wusable := sem.core.wusable, probing := sem.core.probing,
            propagated := sem.core.propagated, cur_level := sem.core.cur_level,
            fuel := sem.core.fuel, confl_ref := sem.core.confl_ref,
            confl_type := sem.core.confl_type, confl_lit0 := sem.core.confl_lit0,
            confl_lit1 := sem.core.confl_lit1, oom := sem.core.oom,
            vals := sem.core.vals, flags := sem.core.flags, lvl := sem.core.lvl,
            rsns := sem.core.rsns, trl := sem.core.trl, trail_pos := sem.core.trail_pos,
            wvec := sem.core.wvec, arena := sem.core.arena, wstk := sem.core.wstk }
        scratch :=
          { s0.scratch with
            delayed_len := sem.scratch.delayed_len, search_ticks := sem.scratch.search_ticks,
            phases := sem.scratch.phases, wsort := sem.scratch.wsort,
            delayed := sem.scratch.delayed } } := rfl

attribute [local irreducible] fastPropMem

local macro "s13_hsteps" : tactic =>
  `(tactic| ((try (first | change Func.wp _ _ _ _ _ _ | change wp _ _ _ _ _)); c0_hsteps))

local macro "s13_hsteps_nogrp" : tactic =>
  `(tactic| ((try (first | change Func.wp _ _ _ _ _ _ | change wp _ _ _ _ _)); c0_hsteps_nogrp))

local macro "s13_hsplit" : tactic =>
  `(tactic| ((try (first | change Func.wp _ _ _ _ _ _ | change wp _ _ _ _ _)); c0_hsplit))

/-! ## 1. `S13Scr`, `S13HQ` & Exit / Ticks Helpers -/

/-- Step-13 BCP scratch-frame predicate before exit `kissat_add_ticks`: only `search_ticks`,
`wsort`, `phases`, and `delayed` may change from `s0.scratch`. -/
abbrev S13Scr (s0 s1 : FullState) : Prop :=
  s1.scratch = { s0.scratch with
    search_ticks := s1.scratch.search_ticks, wsort := s1.scratch.wsort,
    phases := s1.scratch.phases, delayed := s1.scratch.delayed }

theorem s13_scr_of_pi {s0 s_pi st : FullState}
    (hpi : st.scratch = { s_pi.scratch with
      search_ticks := st.scratch.search_ticks, wsort := st.scratch.wsort,
      phases := st.scratch.phases })
    (h0 : S13Scr s0 s_pi) : S13Scr s0 st := by
  unfold S13Scr at *; rw [hpi, h0]

theorem s13_probePres_of_S13Scr {s st : FullState} (h : S13Scr s st) :
    FullProbeScratchPres { s with scratch := { s.scratch with
      search_ticks := st.scratch.search_ticks, wsort := st.scratch.wsort,
      phases := st.scratch.phases, delayed := st.scratch.delayed } } st := by
  rw [← h]; exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unified postcondition continuation for `kissat_propagate_ignore{_hot}` (`isBeyond = false`)
and `kissat_propagate_beyond_conflicts` (`isBeyond = true`). -/
abbrev S13HQ (isBeyond : Bool) (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ext0 : List (BitVec 64)) (s : FullState) (ignore_ref : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (vals' : List (BitVec 8))
    (flags' lvl' rsns' trl' tp' : List (BitVec 32)) (te' prop' : Nat)
    (unas' unfl' : BitVec 64) (wvec' arena' wstk' : List (BitVec 32)) (wlen' : Nat)
    (wu' fuel' ctype' cref' c0' c1' oom' : BitVec 64) (sc' : FullScratch) (m' : Mem 64),
    let s' : FullState :=
      { s with
        core :=
          { s.core with
            vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl',
            trail_pos := tp', trail_end := te', propagated := prop', unassigned := unas',
            unflushed := unfl', wvec := wvec', arena := arena', wstk := wstk',
            wlen := wlen', wusable := wu', fuel := fuel', confl_type := ctype',
            confl_ref := cref', confl_lit0 := c0', confl_lit1 := c1', oom := oom' }
        scratch := sc' }
    M6HdrExtOk ext' →
    (M6HdrExtInitOk ext0 → M6HdrExtInitOk ext' ∧ M6ExtW2bPres ext0 ext') →
    s'.LengthsOk c → FullWitnessInv c F0 F_cur s'.core →
    FullTrailExt s.core s'.core → FullTrailRsnsPres s.core s'.core →
    FullArenaPermEq s.core s'.core →
    FullProbeScratchPres { s with scratch := { s.scratch with
      search_ticks := sc'.search_ticks, wsort := sc'.wsort,
      phases := sc'.phases, delayed := sc'.delayed } } s' →
    sc'.red_refs = s.scratch.red_refs →
    sc'.delayed_len = s.scratch.delayed_len →
    (s.core.probing = 0#64 → sc' = { s.scratch with
      search_ticks := sc'.search_ticks, wsort := sc'.wsort,
      phases := sc'.phases, delayed := sc'.delayed }) →
    (c.delayed_cap = 0 → sc'.delayed = s.scratch.delayed) →
    fuel'.toNat ≤ s.core.fuel.toNat →
    (if isBeyond then (r = 0#64 ∨ r = 2#64) else (r = 0#64 ∨ r = 1#64 ∨ r = 2#64)) →
    (isBeyond = true → ctype' = s.core.confl_type ∧ cref' = s.core.confl_ref ∧
      c0' = s.core.confl_lit0 ∧ c1' = s.core.confl_lit1) →
    (r = 0#64 → prop' = te' ∧ (isBeyond = false → ctype' = s.core.confl_type) ∧
      (s.core.oom = 0#64 → oom' = 0#64) ∧
      (s.core.propagated < s.core.trail_end → fuel'.toNat < s.core.fuel.toNat)) →
    (isBeyond = false → r = 1#64 →
      fuel'.toNat < s.core.fuel.toNat ∧ oom' = 0#64 ∧ FullConflictOkW F_cur s' ∧
      (ctype' = 2#64 → cref' ≠ ignore_ref)) →
    (r = 2#64 → oom' ≠ 0#64 ∨ fuel' = 0#64) →
    (s.core.propagated = s.core.trail_end → r = 0#64 ∧ ext' = ext0 ∧ s' = s) →
    (FullM6HdrMem c ext' s' ⋆ R) m' → Q (r, ()) m'

theorem s13_exit_hQ {isBeyond : Bool} {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext0 ext' : List (BitVec 64)} {s st : FullState} {ignore_ref r : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : S13HQ isBeyond c F0 F_cur ext0 s ignore_ref R Q)
    (hext' : M6HdrExtOk ext')
    (hw2b : M6HdrExtInitOk ext0 → M6HdrExtInitOk ext' ∧ M6ExtW2bPres ext0 ext')
    (hag : AgreesExcept fidCoreMask s.core st.core)
    (hpres : FullProbeScratchPres { s with scratch := { s.scratch with
      search_ticks := st.scratch.search_ticks, wsort := st.scratch.wsort,
      phases := st.scratch.phases, delayed := st.scratch.delayed } } st)
    (hred : st.scratch.red_refs = s.scratch.red_refs)
    (hdlen : st.scratch.delayed_len = s.scratch.delayed_len)
    (hnp : s.core.probing = 0#64 → st.scratch = { s.scratch with
      search_ticks := st.scratch.search_ticks, wsort := st.scratch.wsort,
      phases := st.scratch.phases, delayed := st.scratch.delayed })
    (hlen : st.LengthsOk c) (hw : FullWitnessInv c F0 F_cur st.core)
    (htr : FullTrailExt s.core st.core) (hrsns : FullTrailRsnsPres s.core st.core)
    (hperm : FullArenaPermEq s.core st.core)
    (hd0 : c.delayed_cap = 0 → st.scratch.delayed = s.scratch.delayed)
    (hfuel : st.core.fuel.toNat ≤ s.core.fuel.toNat)
    (hr : if isBeyond then (r = 0#64 ∨ r = 2#64) else (r = 0#64 ∨ r = 1#64 ∨ r = 2#64))
    (hbcf : isBeyond = true → S13ConflEq s.core st.core)
    (hr0 : r = 0#64 → st.core.propagated = st.core.trail_end ∧
      (isBeyond = false → st.core.confl_type = s.core.confl_type) ∧
      (s.core.oom = 0#64 → st.core.oom = 0#64) ∧
      (s.core.propagated < s.core.trail_end → st.core.fuel.toNat < s.core.fuel.toNat))
    (hr1 : isBeyond = false → r = 1#64 →
      st.core.fuel.toNat < s.core.fuel.toNat ∧ st.core.oom = 0#64 ∧
      FullConflOkW F_cur st.core ∧
      (st.core.confl_type = 2#64 → st.core.confl_ref ≠ ignore_ref))
    (hr2 : r = 2#64 → st.core.oom ≠ 0#64 ∨ st.core.fuel = 0#64)
    (hnoop : s.core.propagated = s.core.trail_end → r = 0#64 ∧ ext' = ext0 ∧ st = s)
    (hm : (FullM6HdrMem c ext' st ⋆ R) m') : Q (r, ()) m' := by
  have hst_eq :
      ({ s with
          core :=
            { s.core with
              vals := st.core.vals, flags := st.core.flags, lvl := st.core.lvl,
              rsns := st.core.rsns, trl := st.core.trl, trail_pos := st.core.trail_pos,
              trail_end := st.core.trail_end, propagated := st.core.propagated,
              unassigned := st.core.unassigned, unflushed := st.core.unflushed,
              wvec := st.core.wvec, arena := st.core.arena, wstk := st.core.wstk,
              wlen := st.core.wlen, wusable := st.core.wusable, fuel := st.core.fuel,
              confl_type := st.core.confl_type, confl_ref := st.core.confl_ref,
              confl_lit0 := st.core.confl_lit0, confl_lit1 := st.core.confl_lit1,
              oom := st.core.oom }
          scratch := st.scratch } : FullState) = st := by
    cases st; dsimp only; congr 1
    exact (fid_core_eq_of_agrees s.core _ hag).symm
  exact hQ r ext' st.core.vals st.core.flags st.core.lvl st.core.rsns st.core.trl
    st.core.trail_pos st.core.trail_end st.core.propagated st.core.unassigned st.core.unflushed
    st.core.wvec st.core.arena st.core.wstk st.core.wlen st.core.wusable st.core.fuel
    st.core.confl_type st.core.confl_ref st.core.confl_lit0 st.core.confl_lit1 st.core.oom
    st.scratch m' hext' hw2b (hst_eq.symm ▸ hlen) (hst_eq.symm ▸ hw)
    (hst_eq.symm ▸ htr) (hst_eq.symm ▸ hrsns) (hst_eq.symm ▸ hperm)
    hpres hred hdlen hnp hd0 hfuel hr hbcf hr0
    (fun hb h1 => by
      obtain ⟨h1a, h1b, h1c, h1d⟩ := hr1 hb h1
      refine ⟨h1a, h1b, ?_, h1d⟩
      rw [hst_eq]; exact fullConflOkW_to_fullConflictOkW h1c)
    hr2 (fun h => by simpa [hst_eq] using hnoop h) (hst_eq.symm ▸ hm)

/-! ## 2. Post-Scan AST Builders -/

/-- `if (h->probing != 0ULL) { kissat_add_ticks(h, ticks); }
else { h->search_ticks = h->search_ticks + ticks; } return brk;` -/
@[expose] def s13PostTicksExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (h_p tk_b brk_c : Val i64) (searchOnly : Bool := false) : Expr Val Cont [i64] :=
  if searchOnly then
    .let_ (Op.mk (.add i64) (.var h_p, (.imm 600, ()))) fun p1 =>
    .load i64 (.var p1.1) fun ld =>
    .let_ (Op.mk (.add i64) (.var ld, (.var tk_b, ()))) fun p2 =>
    .let_ (Op.mk (.add i64) (.var h_p, (.imm 600, ()))) fun p3 =>
    .store (.var p2.1) (.var p3.1) (.ret (.var brk_c, ()))
  else
    .group (sig := [[]])
      (fun _Jt => .cons (fun _ => .ret (.var brk_c, ())) .nil)
      (fun Jt =>
        .let_ (Op.mk (.add i64) (.var h_p, (.imm 520, ()))) fun ppr =>
        .load i64 (.var ppr.1) fun prb =>
        .let_ (Op.mk (.cmp .ne i64) (.var prb, (.imm 0, ()))) fun cpr =>
        .jnz (.var cpr.1)
          (@Expr.call _ _ [i64] "kissat_add_ticks" [i64, i64] [] (.var h_p, (.var tk_b, ()))
            fun _ => .jump Jt.1 ())
          (.let_ (Op.mk (.add i64) (.var h_p, (.imm 600, ()))) fun p1 =>
           .load i64 (.var p1.1) fun ld =>
           .let_ (Op.mk (.add i64) (.var ld, (.var tk_b, ()))) fun p2 =>
           .let_ (Op.mk (.add i64) (.var h_p, (.imm 600, ()))) fun p3 =>
           .store (.var p2.1) (.var p3.1) (.jump Jt.1 ())))

/-- `if (brk != 0) { if (brk == 2) h->oom = 1; h->fuel = fuel; ...; post_ticks; return brk; }`,
else continue with `prop + 1`. -/
@[expose] def s13PostBrkContExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (J_out : Cont [i64, i64, i64, i64, i64, i64, i64])
    (h_p prop_v fuel1 te_b un_b uf_b tk_b wstk_c brk_c : Val i64)
    (searchOnly : Bool := false) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp .ne i64) (.var brk_c, (.imm 0, ()))) fun c0 =>
  .jnz (.var c0.1)
    (.group (sig := [[]])
      (fun _Js_brk => .cons (fun _ =>
        .let_ (Op.mk (.add i64) (.var h_p, (.imm 168, ()))) fun p0 =>
        .store (.var fuel1) (.var p0.1) (
          .let_ (Op.mk (.add i64) (.var prop_v, (.imm 1, ()))) fun p1 =>
          .let_ (Op.mk (.add i64) (.var h_p, (.imm 152, ()))) fun p2 =>
          .store (.var p1.1) (.var p2.1) (
            .let_ (Op.mk (.add i64) (.var h_p, (.imm 144, ()))) fun p3 =>
            .store (.var te_b) (.var p3.1) (
              .let_ (Op.mk (.add i64) (.var h_p, (.imm 792, ()))) fun p4 =>
              .store (.var un_b) (.var p4.1) (
                .let_ (Op.mk (.add i64) (.var h_p, (.imm 512, ()))) fun p5 =>
                .store (.var uf_b) (.var p5.1)
                  (s13PostTicksExpr h_p tk_b brk_c searchOnly)))))) .nil)
      (fun Js_brk =>
        .let_ (Op.mk (.cmp .eq i64) (.var brk_c, (.imm 2, ()))) fun c2 =>
        .jnz (.var c2.1)
          (.let_ (Op.mk (.add i64) (.var h_p, (.imm 760, ()))) fun p6 =>
           .store (t := i64) (.imm 1) (.var p6.1) (.jump Js_brk.1 ()))
          (.jump Js_brk.1 ())))
    (.let_ (Op.mk (.add i64) (.var prop_v, (.imm 1, ()))) fun p7 =>
     .jump J_out (.var p7.1, (.var te_b, (.var wstk_c, (.var fuel1, (.var un_b,
       (.var uf_b, (.var tk_b, ()))))))))

/-- Inlined delayed-watch flush followed by ticks writeback / return / outer loop continue. -/
@[expose] def s13PostFlushExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (J_out : Cont [i64, i64, i64, i64, i64, i64, i64])
    (h_p pWstk pWvec pDel prop_v fuel1 te_b un_b uf_b tk_b di_b brk_b : Val i64)
    (searchOnly : Bool := false) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun _Jfl => .cons (fun fl =>
      s13PostBrkContExpr J_out h_p prop_v fuel1 te_b un_b uf_b tk_b fl.1 fl.2.1 searchOnly)
      .nil)
    (fun Jfl => s13InlinedFlushExpr Jfl.1 h_p pWstk pWvec pDel di_b brk_b)

/-- Watch compaction tail copy, slice-size store, sentinel fill, then final flush / exit. -/
@[expose] def s13CompactAndPostExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (J_out : Cont [i64, i64, i64, i64, i64, i64, i64])
    (h_p pWstk pWvec pDel nl64 prop_v fuel1 te_b un_b uf_b tk_b off_b p_b q_b end_b di_b
      brk_b : Val i64) (searchOnly : Bool := false) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun Jc => .cons (fun pc_qc =>
      .let_ (Op.mk (.cmp .ult i64) (.var pc_qc.1, (.var end_b, ()))) fun c_lt =>
      .jnz (.var c_lt.1)
        (.let_ (Op.mk (.mul i64) (.var pc_qc.2.1, (.imm 4, ()))) fun oq =>
         .let_ (Op.mk (.add i64) (.var pWstk, (.var oq.1, ()))) fun pq =>
         .let_ (Op.mk (.mul i64) (.var pc_qc.1, (.imm 4, ()))) fun op =>
         .let_ (Op.mk (.add i64) (.var pWstk, (.var op.1, ()))) fun pp =>
         .load i32 (.var pp.1) fun ld =>
         .store (.var ld) (.var pq.1) (
           .let_ (Op.mk (.add i64) (.var pc_qc.2.1, (.imm 1, ()))) fun qc1 =>
           .let_ (Op.mk (.add i64) (.var pc_qc.1, (.imm 1, ()))) fun pc1 =>
           .jump Jc.1 (.var pc1.1, (.var qc1.1, ()))))
        (.let_ (Op.mk (.add i64) (.var nl64, (.imm 1, ()))) fun idx1 =>
         .let_ (Op.mk (.mul i64) (.var idx1.1, (.imm 4, ()))) fun off1 =>
         .let_ (Op.mk (.add i64) (.var pWvec, (.var off1.1, ()))) fun ptr1 =>
         .let_ (Op.mk (.sub i64) (.var pc_qc.2.1, (.var off_b, ()))) fun dif =>
         .let_ (Op.mk (.trunc 64 32) (.var dif.1, ())) fun sz32 =>
         .store (.var sz32.1) (.var ptr1.1)
           (.group (sig := [[]])
             (fun _Jfn => .cons (fun _ =>
               s13PostFlushExpr J_out h_p pWstk pWvec pDel prop_v fuel1 te_b un_b uf_b tk_b
                 di_b brk_b searchOnly) .nil)
             (fun Jfn =>
               .let_ (Op.mk (.cmp .ult i64) (.var pc_qc.2.1, (.var end_b, ()))) fun ck =>
               .jnz (.var ck.1)
                 (.let_ (Op.mk (.add i64) (.var h_p, (.imm 464, ()))) fun pwu =>
                  .load i64 (.var pwu.1) fun wu =>
                  .let_ (Op.mk (.sub i64) (.var end_b, (.var pc_qc.2.1, ()))) fun df =>
                  .let_ (Op.mk (.add i64) (.var wu, (.var df.1, ()))) fun wu1 =>
                  .let_ (Op.mk (.add i64) (.var h_p, (.imm 464, ()))) fun pwu2 =>
                  .store (.var wu1.1) (.var pwu2.1)
                    (.group (sig := [[i64]])
                      (fun Jk => .cons (fun k =>
                        .let_ (Op.mk (.cmp .ult i64) (.var k.1, (.var end_b, ()))) fun c_k =>
                        .jnz (.var c_k.1)
                          (.let_ (Op.mk (.mul i64) (.var k.1, (.imm 4, ()))) fun ok =>
                           .let_ (Op.mk (.add i64) (.var pWstk, (.var ok.1, ()))) fun pk =>
                           .store (t := i32) (.imm 0xFFFFFFFF) (.var pk.1) (
                             .let_ (Op.mk (.add i64) (.var k.1, (.imm 1, ()))) fun k1 =>
                             .jump Jk.1 (.var k1.1, ())))
                          (.jump Jfn.1 ())) .nil)
                      (fun Jk => .jump Jk.1 (.var pc_qc.2.1, ()))))
                 (.jump Jfn.1 ()))))) .nil)
    (fun Jc => .jump Jc.1 (.var p_b, (.var q_b, ())))

/-! ## 3. Exit Ticks & Branch WP Helpers -/

private theorem s13_probePres_of_step {s st st2 : FullState}
    (hsc : S13Scr s st) (hp2 : FullProbeScratchPres st st2) :
    FullProbeScratchPres { s with scratch := { s.scratch with
      search_ticks := st2.scratch.search_ticks, wsort := st2.scratch.wsort,
      phases := st2.scratch.phases, delayed := st2.scratch.delayed } } st2 := by
  unfold S13Scr at hsc
  rcases hp2 with ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8, h9⟩
  rw [hsc] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8, h9⟩

theorem s13_post_ticks_wp {Γ : Env} {isBeyond : Bool} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext0 ext1 : List (BitVec 64)} {s st : FullState}
    {ignore_ref tk_b r : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAddTicks : Γ.Has "kissat_add_ticks" m6HdrAddTicksSpec)
    (hQ : S13HQ isBeyond c F0 F_cur ext0 s ignore_ref R Q)
    (hcfg : FullM6HdrCfgOk c) (hext1 : M6HdrExtOk ext1)
    (hw2b1 : M6HdrExtInitOk ext0 → M6HdrExtInitOk ext1 ∧ M6ExtW2bPres ext0 ext1)
    (hag : AgreesExcept fidCoreMask s.core st.core)
    (hsc : S13Scr s st) (hlen : st.LengthsOk c)
    (hw : FullWitnessInv c F0 F_cur st.core)
    (htr : FullTrailExt s.core st.core) (hrsns : FullTrailRsnsPres s.core st.core)
    (hperm : FullArenaPermEq s.core st.core)
    (hd0 : c.delayed_cap = 0 → st.scratch.delayed = s.scratch.delayed)
    (hpr_lt : s.core.propagated < s.core.trail_end)
    (hfuel : st.core.fuel.toNat ≤ s.core.fuel.toNat)
    (hr : if isBeyond then (r = 0#64 ∨ r = 2#64) else (r = 0#64 ∨ r = 1#64 ∨ r = 2#64))
    (hbcf : isBeyond = true → S13ConflEq s.core st.core)
    (hr0 : r = 0#64 → st.core.propagated = st.core.trail_end ∧
      (isBeyond = false → st.core.confl_type = s.core.confl_type) ∧
      (s.core.oom = 0#64 → st.core.oom = 0#64) ∧
      (s.core.propagated < s.core.trail_end → st.core.fuel.toNat < s.core.fuel.toNat))
    (hr1 : isBeyond = false → r = 1#64 →
      st.core.fuel.toNat < s.core.fuel.toNat ∧ st.core.oom = 0#64 ∧
      FullConflOkW F_cur st.core ∧
      (st.core.confl_type = 2#64 → st.core.confl_ref ≠ ignore_ref))
    (hr2 : r = 2#64 → st.core.oom ≠ 0#64 ∨ st.core.fuel = 0#64)
    (hm : (FullM6HdrMem c ext1 st ⋆ R) m)
    (searchOnly : Bool := false) :
    wp Γ Q X (s13PostTicksExpr c.hdr tk_b r searchOnly) m := by
  unfold s13PostTicksExpr
  cases searchOnly
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine wp_join_group (fun _ m2 => ∃ (ext2 : List (BitVec 64)) (st2 : FullState),
        M6HdrExtOk ext2 ∧ (M6HdrExtInitOk ext0 → M6HdrExtInitOk ext2 ∧ M6ExtW2bPres ext0 ext2) ∧
        st2.core = st.core ∧ st2.LengthsOk c ∧
        FullProbeScratchPres { s with scratch := { s.scratch with
          search_ticks := st2.scratch.search_ticks, wsort := st2.scratch.wsort,
          phases := st2.scratch.phases, delayed := st2.scratch.delayed } } st2 ∧
        st2.scratch.red_refs = s.scratch.red_refs ∧
        st2.scratch.delayed_len = s.scratch.delayed_len ∧
        (s.core.probing = 0#64 → st2.scratch = { s.scratch with
          search_ticks := st2.scratch.search_ticks, wsort := st2.scratch.wsort,
          phases := st2.scratch.phases, delayed := st2.scratch.delayed }) ∧
        (c.delayed_cap = 0 → st2.scratch.delayed = s.scratch.delayed) ∧
        (FullM6HdrMem c ext2 st2 ⋆ R) m2) ?_ ?_
    · rintro _ ⟨⟩ m2 ⟨ext2, st2, hext2, hw2b2, hcore2, hlen2, hpres2, hred2, hdlen2,
        hnp2, hd0_2, hm2⟩
      s13_hsteps
      exact s13_exit_hQ hQ hext2 hw2b2 (hcore2 ▸ hag) hpres2 hred2 hdlen2 hnp2 hlen2
        (hcore2 ▸ hw) (hcore2 ▸ htr) (hcore2 ▸ hrsns) (hcore2 ▸ hperm) hd0_2
        (by rw [hcore2]; exact hfuel) hr (fun hb => by rw [hcore2]; exact hbcf hb)
        (fun h => by rw [hcore2]; exact hr0 h) (fun hb h => by rw [hcore2]; exact hr1 hb h)
        (fun h => by rw [hcore2]; exact hr2 h) (fun h => absurd h (Nat.ne_of_lt hpr_lt)) hm2
    · intro Jt hJt
      rw [fullM6HdrMem_iff] at hm; s13_hsteps_nogrp; s13_hsplit
      · have hm_hdr : (FullM6HdrMem c ext1 st ⋆ R) m := (fullM6HdrMem_iff ..).mpr hm
        c0_call hAddTicks
        refine ⟨c, ext1, st, R, rfl, hcfg, hext1, hlen, hm_hdr,
          fun ext2 st2 m2 hcore2 hlen2 hpres2 hred2_in hdlen2_in hext2 hw2b2 hm2 => ?_⟩
        have hpres_s := s13_probePres_of_step hsc hpres2.probePres
        have hprob_ne : s.core.probing ≠ 0#64 := by
          have hpr_st : st.core.probing = s.core.probing := hag.get FullCoreState.probing
          rw [← hpr_st]; exact hc
        have hred2 : st2.scratch.red_refs = s.scratch.red_refs := hred2_in.trans (by rw [hsc])
        have hdlen2 : st2.scratch.delayed_len = s.scratch.delayed_len :=
          hdlen2_in.trans (by rw [hsc])
        have hdel2 : c.delayed_cap = 0 → st2.scratch.delayed = s.scratch.delayed := fun h0 =>
          ((List.eq_nil_of_length_eq_zero
            (by simpa only [h0] using hlen2.scratch_ok.delayed_len_arr)).trans
            (List.eq_nil_of_length_eq_zero
              (by simpa only [h0] using hlen.scratch_ok.delayed_len_arr)).symm).trans (hd0 h0)
        exact hJt () m2 ⟨ext2, st2, hext2,
          fun hi => let ⟨h1, h2⟩ := hw2b1 hi; let ⟨h3, h4⟩ := hw2b2 h1; ⟨h3, h2.trans h4⟩,
          hcore2, hlen2, hpres_s, hred2, hdlen2, fun h0 => absurd h0 hprob_ne, hdel2, hm2⟩
      · s13_hsteps
        let st2 : FullState :=
          { st with scratch := { st.scratch with search_ticks := st.scratch.search_ticks + tk_b } }
        have hsc2 : S13Scr s st2 := by unfold S13Scr at hsc ⊢; dsimp only [st2]; rw [hsc]
        exact hJt () _ ⟨ext1, st2, hext1, hw2b1, rfl, ⟨hlen.core_ok, { hlen.scratch_ok with }⟩,
          s13_probePres_of_S13Scr hsc2, by rw [hsc2], by rw [hsc2], fun _ => hsc2, hd0,
          (fullM6HdrMem_iff ..).mpr (by assumption)⟩
  · simp only [↓reduceIte]
    rw [fullM6HdrMem_iff] at hm; s13_hsteps
    let st2 : FullState :=
      { st with scratch := { st.scratch with search_ticks := st.scratch.search_ticks + tk_b } }
    have hsc2 : S13Scr s st2 := by unfold S13Scr at hsc ⊢; dsimp only [st2]; rw [hsc]
    exact s13_exit_hQ (st := st2) hQ hext1 hw2b1 hag (s13_probePres_of_S13Scr hsc2) (by rw [hsc2])
      (by rw [hsc2]) (fun _ => hsc2) ⟨hlen.core_ok, { hlen.scratch_ok with }⟩
      hw htr hrsns hperm hd0 hfuel hr hbcf hr0 hr1 hr2
      (fun h => absurd h (Nat.ne_of_lt hpr_lt)) ((fullM6HdrMem_iff ..).mpr hm)

theorem s13_outer_flush_ret {Γ : Env} {isBeyond : Bool} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext0 ext1 : List (BitVec 64)} {s sem : FullState}
    {ignore_ref prop_v tend_v fuel_v unass_v unfl_v tk_b r : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAddTicks : Γ.Has "kissat_add_ticks" m6HdrAddTicksSpec)
    (hQ : S13HQ isBeyond c F0 F_cur ext0 s ignore_ref R Q)
    (hcfg : FullM6HdrCfgOk c) (hext1 : M6HdrExtOk ext1)
    (hw2b1 : M6HdrExtInitOk ext0 → M6HdrExtInitOk ext1 ∧ M6ExtW2bPres ext0 ext1)
    (hlen_o : sem.LengthsOk c) (hw_o : FullWitnessInv c F0 F_cur sem.core)
    (htr_o : FullTrailExt s.core sem.core) (hrsns_o : FullTrailRsnsPres s.core sem.core)
    (hperm_o : FullArenaPermEq s.core sem.core)
    (hag_o : AgreesExcept fidCoreMask s.core sem.core) (hsc_o : S13Scr s sem)
    (hd0_o : c.delayed_cap = 0 → sem.scratch.delayed = s.scratch.delayed)
    (hprop_eq : sem.core.propagated = prop_v.toNat) (htend_eq : sem.core.trail_end = tend_v.toNat)
    (hfuel_eq : sem.core.fuel = fuel_v) (hunass_eq : sem.core.unassigned = unass_v)
    (hunfl_eq : sem.core.unflushed = unfl_v)
    (hfuel_le : sem.core.fuel.toNat ≤ s.core.fuel.toNat)
    (hpr_lt : s.core.propagated < s.core.trail_end)
    (hr : if isBeyond then (r = 0#64 ∨ r = 2#64) else (r = 0#64 ∨ r = 1#64 ∨ r = 2#64))
    (hbcf : isBeyond = true → S13ConflEq s.core sem.core)
    (hr0 : r = 0#64 → prop_v.toNat = tend_v.toNat ∧
      (isBeyond = false → sem.core.confl_type = s.core.confl_type) ∧
      (s.core.oom = 0#64 → sem.core.oom = 0#64) ∧
      (s.core.propagated < s.core.trail_end → sem.core.fuel.toNat < s.core.fuel.toNat))
    (hr1 : isBeyond = false → r ≠ 1#64)
    (hr2 : r = 2#64 → sem.core.oom ≠ 0#64 ∨ sem.core.fuel = 0#64)
    (hm : (FullM6HdrMem c ext1
      { sem with core := { sem.core with
        fuel := fuel_v, propagated := prop_v.toNat, trail_end := tend_v.toNat,
        unassigned := unass_v, unflushed := unfl_v } } ⋆ R) m)
    (searchOnly : Bool := false) :
    wp Γ Q X (s13PostTicksExpr c.hdr tk_b r searchOnly) m := by
  let sem_fin : FullState :=
    { sem with core := { sem.core with
      fuel := fuel_v, propagated := prop_v.toNat, trail_end := tend_v.toNat,
      unassigned := unass_v, unflushed := unfl_v } }
  have hfin_core : sem_fin.core = sem.core := by
    dsimp only [sem_fin]; rw [← hfuel_eq, ← hprop_eq, ← htend_eq, ← hunass_eq, ← hunfl_eq]
  have hfin_state : sem_fin = sem := by
    cases sem; dsimp only [sem_fin] at hfin_core ⊢; congr 1
  exact s13_post_ticks_wp hAddTicks hQ hcfg hext1 hw2b1 hag_o
    hsc_o hlen_o hw_o htr_o hrsns_o hperm_o hd0_o hpr_lt hfuel_le hr hbcf
    (by simpa only [← hprop_eq, ← htend_eq] using hr0)
    (fun hb h => absurd h (hr1 hb)) hr2 (hfin_state ▸ hm) searchOnly

theorem s13_post_exit_brk2 {Γ : Env} {isBeyond : Bool} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext0 ext1 : List (BitVec 64)} {s st_c : FullState}
    {ignore_ref te_b un_b uf_b prop_v fuel1 tk_b ticks_fin : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAddTicks : Γ.Has "kissat_add_ticks" m6HdrAddTicksSpec)
    (hQ : S13HQ isBeyond c F0 F_cur ext0 s ignore_ref R Q)
    (hcfg : FullM6HdrCfgOk c) (hext1 : M6HdrExtOk ext1)
    (hw2b1 : M6HdrExtInitOk ext0 → M6HdrExtInitOk ext1 ∧ M6ExtW2bPres ext0 ext1)
    (hlen_c : st_c.LengthsOk c) (hwf_c : FullWitnessInv c F0 F_cur st_c.core)
    (htr_s_c : FullTrailExt s.core st_c.core) (hrsns_s_c : FullTrailRsnsPres s.core st_c.core)
    (hperm_s_c : FullArenaPermEq s.core st_c.core)
    (hag_sc : AgreesExcept fidCoreMask s.core st_c.core) (hdm_c : st_c.core.dense_mode = 0#64)
    (hfuel1 : fuel1.toNat ≤ s.core.fuel.toNat) (hsc_c : S13Scr s st_c)
    (hbcf_c : isBeyond = true → S13ConflEq s.core st_c.core)
    (hd0_c : c.delayed_cap = 0 → st_c.scratch.delayed = s.scratch.delayed)
    (hte_c_eq : te_b.toNat = st_c.core.trail_end)
    (hpr_lt : s.core.propagated < s.core.trail_end) (hpr_lt_teb : prop_v.toNat + 1 ≤ te_b.toNat)
    (hm : (FullM6HdrMem c ext1 { st_c with
      core := { st_c.core with
        oom := 1#64, fuel := fuel1, propagated := prop_v.toNat + 1,
        trail_end := te_b.toNat, unassigned := un_b, unflushed := uf_b }
      scratch := { st_c.scratch with search_ticks := ticks_fin } } ⋆ R) m)
    (searchOnly : Bool := false) :
    wp Γ Q X (s13PostTicksExpr c.hdr tk_b 2#64 searchOnly) m := by
  let st_fin2 : FullState :=
    { st_c with
      core := { st_c.core with
        oom := 1#64, fuel := fuel1, propagated := prop_v.toNat + 1,
        trail_end := te_b.toNat, unassigned := un_b, unflushed := uf_b }
      scratch := { st_c.scratch with search_ticks := ticks_fin } }
  have hlen_f2 : st_fin2.LengthsOk c :=
    ⟨{ hlen_c.core_ok with
        trail_end_le := by dsimp only [st_fin2]; rw [hte_c_eq]; exact hlen_c.core_ok.trail_end_le
        propagated_le := hpr_lt_teb },
     { hlen_c.scratch_ok with }⟩
  have hwf_f2 : FullWitnessInv c F0 F_cur st_fin2.core := by
    have hnw := fullWitnessInv_nw_congr hlen_f2.core_ok.cur_vars_le
      (fullWitnessInv_to_nw hlen_c.core_ok.cur_vars_le hwf_c)
      rfl rfl rfl rfl hte_c_eq rfl rfl rfl rfl rfl rfl rfl rfl
    have hwat_f2 : WatchesInv F_cur st_fin2.core := by
      have hw_sp : ModeWatchesInv F_cur st_fin2.core :=
        hwf_c.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
      simpa only [ModeWatchesInv, st_fin2, hdm_c, ↓reduceIte] using hw_sp
    have hbcp_f2 : FullBcpInv st_fin2.core := by
      refine ⟨hwf_c.bcp_ok.srch_ok, fun _ l hl => ?_⟩
      have hw := hwf_c.bcp_ok.watch_ok hdm_c l hl
      exact ⟨hw.1, fun pr hmem =>
        let ⟨h1, h2, _⟩ := hw.2 pr hmem
        ⟨h1, h2, fun hoom _ => by simp [st_fin2] at hoom⟩⟩
    exact fullWitnessInv_of_nw hnw hdm_c hwat_f2 hbcp_f2
  exact s13_post_ticks_wp (st := st_fin2) hAddTicks hQ hcfg hext1 hw2b1
    (hag_sc.update (fun k => { k with
      oom := 1#64, fuel := fuel1, propagated := prop_v.toNat + 1,
      trail_end := te_b.toNat, unassigned := un_b, unflushed := uf_b }))
    (by unfold S13Scr at hsc_c ⊢; dsimp only [st_fin2]; rw [hsc_c])
    hlen_f2 hwf_f2
    ⟨by simpa [st_fin2, hte_c_eq] using htr_s_c.1,
     by simpa [st_fin2, hte_c_eq] using htr_s_c.2.1,
     by simpa [st_fin2, hte_c_eq] using htr_s_c.2.2⟩
    (fullTrailRsnsPres_congr hrsns_s_c rfl)
    ⟨hperm_s_c.1, hperm_s_c.2.1, fun r hr => hperm_s_c.2.2 r hr⟩ hd0_c hpr_lt hfuel1
    (by cases isBeyond <;> simp) (fun hb => by simp only [st_fin2]; exact hbcf_c hb)
    (fun h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ => Or.inl (by simp [st_fin2])) hm searchOnly

theorem s13_post_exit_brk1 {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext0 ext1 : List (BitVec 64)} {s st_c : FullState}
    {ignore_ref te_b un_b uf_b prop_v fuel1 tk_b ticks_fin : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAddTicks : Γ.Has "kissat_add_ticks" m6HdrAddTicksSpec)
    (hQ : S13HQ false c F0 F_cur ext0 s ignore_ref R Q)
    (hcfg : FullM6HdrCfgOk c) (hext1 : M6HdrExtOk ext1)
    (hw2b1 : M6HdrExtInitOk ext0 → M6HdrExtInitOk ext1 ∧ M6ExtW2bPres ext0 ext1)
    (hlen_c : st_c.LengthsOk c) (hwf_c : FullWitnessInv c F0 F_cur st_c.core)
    (htr_s_c : FullTrailExt s.core st_c.core) (hrsns_s_c : FullTrailRsnsPres s.core st_c.core)
    (hperm_s_c : FullArenaPermEq s.core st_c.core)
    (hag_sc : AgreesExcept fidCoreMask s.core st_c.core) (hdm_c : st_c.core.dense_mode = 0#64)
    (hfuel_lt : fuel1.toNat < s.core.fuel.toNat) (hoom_c : st_c.core.oom = 0#64)
    (hconfl_w : FullConflOkW F_cur st_c.core)
    (hc2_ign : st_c.core.confl_type = 2#64 → st_c.core.confl_ref ≠ ignore_ref)
    (hsc_c : S13Scr s st_c) (hd0_c : c.delayed_cap = 0 → st_c.scratch.delayed = s.scratch.delayed)
    (hte_c_eq : te_b.toNat = st_c.core.trail_end)
    (hpr_lt : s.core.propagated < s.core.trail_end) (hpr_lt_teb : prop_v.toNat + 1 ≤ te_b.toNat)
    (hm : (FullM6HdrMem c ext1 { st_c with
      core := { st_c.core with
        fuel := fuel1, propagated := prop_v.toNat + 1, trail_end := te_b.toNat,
        unassigned := un_b, unflushed := uf_b }
      scratch := { st_c.scratch with search_ticks := ticks_fin } } ⋆ R) m)
    (searchOnly : Bool := false) :
    wp Γ Q X (s13PostTicksExpr c.hdr tk_b 1#64 searchOnly) m := by
  let st_fin1 : FullState :=
    { st_c with
      core := { st_c.core with
        fuel := fuel1, propagated := prop_v.toNat + 1, trail_end := te_b.toNat,
        unassigned := un_b, unflushed := uf_b }
      scratch := { st_c.scratch with search_ticks := ticks_fin } }
  have hlen_f1 : st_fin1.LengthsOk c :=
    ⟨{ hlen_c.core_ok with
        trail_end_le := by dsimp only [st_fin1]; rw [hte_c_eq]; exact hlen_c.core_ok.trail_end_le
        propagated_le := hpr_lt_teb },
     { hlen_c.scratch_ok with }⟩
  have hwf_f1 : FullWitnessInv c F0 F_cur st_fin1.core := by
    have hnw := fullWitnessInv_nw_congr hlen_f1.core_ok.cur_vars_le
      (fullWitnessInv_to_nw hlen_c.core_ok.cur_vars_le hwf_c)
      rfl rfl rfl rfl hte_c_eq rfl rfl rfl rfl rfl rfl rfl rfl
    have hwat_f1 : WatchesInv F_cur st_fin1.core := by
      have hw_sp : ModeWatchesInv F_cur st_fin1.core :=
        hwf_c.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
      simpa only [ModeWatchesInv, st_fin1, hdm_c, ↓reduceIte] using hw_sp
    exact fullWitnessInv_of_nw hnw hdm_c hwat_f1
      ⟨hwf_c.bcp_ok.srch_ok, fun _ l hl => hwf_c.bcp_ok.watch_ok hdm_c l hl⟩
  have hconfl_f1 : FullConflOkW F_cur st_fin1.core :=
    m7_fullConflOkW_of_perm
      (m7_arenaPermEq_congr rfl rfl rfl rfl (fullArenaPermEq_refl st_c.core))
      rfl rfl rfl rfl rfl rfl hconfl_w
  exact s13_post_ticks_wp (st := st_fin1) hAddTicks hQ hcfg hext1 hw2b1
    (hag_sc.update (fun k => { k with
      fuel := fuel1, propagated := prop_v.toNat + 1, trail_end := te_b.toNat,
      unassigned := un_b, unflushed := uf_b }))
    (by unfold S13Scr at hsc_c ⊢; dsimp only [st_fin1]; rw [hsc_c])
    hlen_f1 hwf_f1
    ⟨by simpa [st_fin1, hte_c_eq] using htr_s_c.1,
     by simpa [st_fin1, hte_c_eq] using htr_s_c.2.1,
     by simpa [st_fin1, hte_c_eq] using htr_s_c.2.2⟩
    (fullTrailRsnsPres_congr hrsns_s_c rfl)
    ⟨hperm_s_c.1, hperm_s_c.2.1, fun r hr => hperm_s_c.2.2 r hr⟩ hd0_c hpr_lt
    (Nat.le_of_lt hfuel_lt) (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))
    (fun _ _ => ⟨hfuel_lt, by simp [st_fin1, hoom_c], hconfl_f1,
      fun h2 => by simpa [st_fin1] using hc2_ign h2⟩)
    (fun h => absurd h (by decide)) hm searchOnly

/-! ## 4. Post-Compaction Break/Continue, Final Flush & Compaction -/

theorem s13_post_brk_cont_wp {Γ : Env} {isBeyond : Bool} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext0 ext1 : List (BitVec 64)}
    {s sem s_base s_disk sem_b st_c : FullState}
    {ignore_ref prop_v fuel1 te_b un_b uf_b tk_b wstk_c brk_c : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mc0 : Mem 64}
    {J_out : Cont [i64, i64, i64, i64, i64, i64, i64]}
    (hAddTicks : Γ.Has "kissat_add_ticks" m6HdrAddTicksSpec)
    (hQ : S13HQ isBeyond c F0 F_cur ext0 s ignore_ref R Q)
    (hJ_out : ∀ (sem_next : FullState) (te_mc : Nat) (mc0 : Mem 64),
      sem_next.LengthsOk c → FullWitnessInv c F0 F_cur sem_next.core →
      FullTrailExt s.core sem_next.core → FullTrailRsnsPres s.core sem_next.core →
      FullArenaPermEq s.core sem_next.core →
      AgreesExcept fidCoreMask s.core sem_next.core →
      sem_next.core.propagated = (prop_v + 1#64).toNat →
      sem_next.core.fuel = fuel1 → sem_next.core.trail_end = te_b.toNat →
      sem_next.core.unassigned = un_b → sem_next.core.unflushed = uf_b →
      sem_next.core.oom = 0#64 →
      (isBeyond = false → sem_next.core.confl_type = s.core.confl_type) →
      (isBeyond = true → S13ConflEq s.core sem_next.core) →
      sem_next.core.dense_mode = 0#64 → sem_next.core.cur_vars = s.core.cur_vars →
      sem_next.core.cur_level = s.core.cur_level → sem_next.core.probing = s.core.probing →
      sem_next.core.arena_len = s.core.arena_len →
      sem_next.core.fuel.toNat < sem.core.fuel.toNat →
      sem_next.core.fuel.toNat < s.core.fuel.toNat →
      sem_next.core.fuel.toNat ≤ s.core.fuel.toNat →
      s.core.propagated ≤ sem_next.core.propagated → te_mc ≤ sem_next.core.trail_end →
      s.core.propagated ≤ te_mc → S13Scr s sem_next →
      (c.delayed_cap = 0 → sem_next.scratch.delayed = s.scratch.delayed) →
      (FullM6HdrMem c ext1 (fastPropMem { s with core := { s.core with trail_end := te_mc } }
        { sem_next with core :=
          { sem_next.core with propagated := s.core.propagated, fuel := s.core.fuel } }) ⋆ R) mc0 →
      wp Γ Q X (Expr.jump J_out (.var (prop_v + 1#64), (.var te_b, (.var c.pWstk,
        (.var fuel1, (.var un_b, (.var uf_b, (.var tk_b, ())))))))) mc0)
    (hcfg : FullM6HdrCfgOk c) (hext1 : M6HdrExtOk ext1)
    (hw2b1 : M6HdrExtInitOk ext0 → M6HdrExtInitOk ext1 ∧ M6ExtW2bPres ext0 ext1)
    (hlen0 : s.LengthsOk c) (hpr_lt : s.core.propagated < s.core.trail_end)
    (hs_base : s_base = { sem with core := { sem.core with
      propagated := s.core.propagated, fuel := s.core.fuel } })
    (hfuel1 : fuel1 = sem.core.fuel - 1#64)
    (hs_disk : ∃ te_mem, s_disk = { s with core := { s.core with trail_end := te_mem } } ∧
      te_mem ≤ sem.core.trail_end ∧ s.core.propagated ≤ te_mem)
    (htr_o : FullTrailExt s.core sem.core) (hrsns_o : FullTrailRsnsPres s.core sem.core)
    (hperm_o : FullArenaPermEq s.core sem.core)
    (hag_o : AgreesExcept fidCoreMask s.core sem.core)
    (hcv_o : sem.core.cur_vars = s.core.cur_vars)
    (hcl_o : sem.core.cur_level = s.core.cur_level)
    (hprob_o : sem.core.probing = s.core.probing) (halen_o : sem.core.arena_len = s.core.arena_len)
    (_hsc_o : S13Scr s sem)
    (hfl_rem_dec : (sem.core.fuel - 1#64).toNat < sem.core.fuel.toNat)
    (hfuel_le : sem.core.fuel.toNat ≤ s.core.fuel.toNat)
    (hp1_prop : (prop_v + 1#64).toNat = prop_v.toNat + 1)
    (hp_lt_o : prop_v.toNat < sem.core.trail_end) (_hpr_ge : s.core.propagated ≤ prop_v.toNat)
    (_hpi_b_len : sem_b.LengthsOk c) (hpi_b_cv : sem_b.core.cur_vars = s_base.core.cur_vars)
    (hpi_b_tr : FullTrailExt s_base.core sem_b.core)
    (hdense_b : s_base.core.dense_mode = 0#64) (hte_b : te_b.toNat = sem_b.core.trail_end)
    (hun_b : un_b = sem_b.core.unassigned) (huf_b : uf_b = sem_b.core.unflushed)
    (hwstk_c : wstk_c = c.pWstk)
    (hbr0 : brk_c = 0#64 → sem_b.core.oom = 0#64 ∧
      (isBeyond = false → sem_b.core.confl_type = s.core.confl_type))
    (hbr_cf : isBeyond = true → S13ConflEq s.core sem_b.core)
    (hbr1 : brk_c = 1#64 → isBeyond = false ∧ PropLitConfl F_cur ignore_ref sem_b.core ∧
      sem_b.core.oom = 0#64)
    (hbr_cases : if isBeyond then (brk_c = 0#64 ∨ brk_c = 2#64)
      else (brk_c = 0#64 ∨ brk_c = 1#64 ∨ brk_c = 2#64))
    (hlen_c : st_c.LengthsOk c) (hwf_c : FullWitnessInv c F0 F_cur st_c.core)
    (hag_l : AgreesExcept propLitCoreMask s_base.core st_c.core)
    (htr_l : FullTrailExt s_base.core st_c.core)
    (hrsns_l : FullTrailRsnsPres s_base.core st_c.core)
    (hperm_l : FullArenaPermEq s_base.core st_c.core)
    (hoom_c : st_c.core.oom = sem_b.core.oom)
    (hct_c : st_c.core.confl_type = sem_b.core.confl_type)
    (hcr_c : st_c.core.confl_ref = sem_b.core.confl_ref)
    (hc0_c : st_c.core.confl_lit0 = sem_b.core.confl_lit0)
    (hc1_c : st_c.core.confl_lit1 = sem_b.core.confl_lit1)
    (hcv_c : st_c.core.cur_vars = sem_b.core.cur_vars)
    (hvals_c : st_c.core.vals = sem_b.core.vals)
    (hte_c : st_c.core.trail_end = sem_b.core.trail_end)
    (hun_c : st_c.core.unassigned = sem_b.core.unassigned)
    (huf_c : st_c.core.unflushed = sem_b.core.unflushed)
    (halen_c : st_c.core.arena_len = sem_b.core.arena_len)
    (hcl_c : st_c.core.cur_level = sem_b.core.cur_level)
    (har_c : st_c.core.arena = sem_b.core.arena) (hsc_c : S13Scr s st_c)
    (hd0_c : c.delayed_cap = 0 → st_c.scratch.delayed = s.scratch.delayed)
    (hmc0 : (FullMem c (fastPropMem s_disk st_c) ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) mc0)
    (searchOnly : Bool := false) :
    wp Γ Q X (s13PostBrkContExpr J_out c.hdr prop_v fuel1 te_b un_b uf_b tk_b wstk_c brk_c
      searchOnly) mc0 := by
  obtain ⟨te_mem, rfl, htem_le, hpr_tem⟩ := hs_disk
  have hte_sem_le : sem.core.trail_end ≤ sem_b.core.trail_end := by
    have := hpi_b_tr.1; rw [hs_base] at this; exact this
  have hpr_lt_teb : prop_v.toNat + 1 ≤ te_b.toNat := by
    rw [hte_b]; exact Nat.le_trans hp_lt_o hte_sem_le
  have hfuel1_lt : fuel1.toNat < s.core.fuel.toNat := by
    rw [hfuel1]; exact Nat.lt_of_lt_of_le hfl_rem_dec hfuel_le
  have hag_base : AgreesExcept fidCoreMask s.core s_base.core := by
    unfold AgreesExcept fidCoreMask at hag_o ⊢; rw [hs_base]; exact hag_o
  have hag_sc : AgreesExcept fidCoreMask s.core st_c.core :=
    hag_base.trans_mono hag_l (fun _ => rfl) (fun _ => rfl)
  have hdm_c : st_c.core.dense_mode = 0#64 :=
    (hag_l.get FullCoreState.dense_mode).trans hdense_b
  have hpr_c : st_c.core.propagated = s.core.propagated := by
    simpa [hs_base] using hag_l.get FullCoreState.propagated
  have hfuel_cs : st_c.core.fuel = s.core.fuel := by
    rw [hag_l.get FullCoreState.fuel, hs_base]
  have hprob_c : st_c.core.probing = s.core.probing := by
    rw [hag_l.get FullCoreState.probing, hs_base]; exact hprob_o
  have htemc_le : te_mem ≤ st_c.core.trail_end := hte_c ▸ Nat.le_trans htem_le hte_sem_le
  let s_dmc : FullState := { s with core := { s.core with trail_end := te_mem } }
  have hsdmc_len : s_dmc.LengthsOk c :=
    ⟨{ hlen0.core_ok with
        trail_end_le := by
          dsimp only [s_dmc]
          rw [← hcv_o, show sem.core.cur_vars = st_c.core.cur_vars from by
            rw [hcv_c, hpi_b_cv, hs_base]]
          exact Nat.le_trans htemc_le hlen_c.core_ok.trail_end_le
        propagated_le := hpr_tem }, hlen0.scratch_ok⟩
  have hmem_c_len' := fastPropMem_lengthsOk hsdmc_len hlen_c
    (by simpa [s_dmc, hcv_c, hpi_b_cv, hs_base] using hcv_o.symm)
    (by rw [hpr_c]; exact hpr_tem) rfl
  have hte_c_eq : te_b.toNat = st_c.core.trail_end := hte_b.trans hte_c.symm
  have hun_c_eq : un_b = st_c.core.unassigned := hun_b.trans hun_c.symm
  have huf_c_eq : uf_b = st_c.core.unflushed := huf_b.trans huf_c.symm
  have htr_c' : FullTrailExt sem.core st_c.core := by
    rw [hs_base] at htr_l; exact ⟨htr_l.1, htr_l.2.1, htr_l.2.2⟩
  have hrsns_c' : FullTrailRsnsPres sem.core st_c.core := by
    intro i hi; rw [hs_base] at hrsns_l; exact hrsns_l i hi
  have htr_s_c : FullTrailExt s.core st_c.core := fullTrailExt_trans htr_o htr_c'
  have hrsns_s_c : FullTrailRsnsPres s.core st_c.core :=
    fullTrailRsnsPres_trans htr_o hrsns_o hrsns_c'
  have hperm_c' : FullArenaPermEq sem.core st_c.core := by
    rw [hs_base] at hperm_l
    exact ⟨by rw [hag_l.get FullCoreState.arena_len, hs_base], hperm_l.2.1,
      fun r hr => hperm_l.2.2 r hr⟩
  have hperm_s_c : FullArenaPermEq s.core st_c.core := fullArenaPermEq_trans hperm_o hperm_c'
  have hperm_bc : FullArenaPermEq sem_b.core st_c.core :=
    m7_arenaPermEq_congr rfl rfl har_c halen_c (fullArenaPermEq_refl sem_b.core)
  have hfid_stc := fid_core_eq_of_agrees s.core st_c.core hag_sc
  have hdl_eq_s : st_c.scratch.delayed_len = s.scratch.delayed_len := by
    unfold S13Scr at hsc_c; rw [hsc_c]
  unfold s13PostBrkContExpr
  s13_hsplit
  · have hbrk_ne0 : brk_c ≠ 0#64 := hc
    clear hc
    refine wp_unroll_group fun Js_brk hJs_brk => ?_
    s13_hsplit
    · subst hc; s13_hsteps
      have hmf_brk2 : (FullM6HdrMem c ext1 { st_c with
          core := { st_c.core with
            oom := 1#64, fuel := fuel1, propagated := prop_v.toNat + 1,
            trail_end := te_b.toNat, unassigned := un_b, unflushed := uf_b }
          scratch := { st_c.scratch with search_ticks := st_c.scratch.search_ticks } } ⋆ R) m := by
        refine fullM6HdrMem_unfocus_full (Eq.mp (congrArg
          (fun x => (FullMem c x ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) m) ?_) hm)
        unfold S13Scr at hsc_c; cases st_c; dsimp only at hfid_stc hsc_c hdl_eq_s ⊢
        rw [hfid_stc, hsc_c]; congr 1
        · rw [show (prop_v + 1).toNat = prop_v.toNat + 1 from hp1_prop]
          simp only [fastPropMem_def, hte_c_eq]; rfl
        · simp only [fastPropMem_def]
      exact s13_post_exit_brk2 hAddTicks hQ hcfg hext1 hw2b1 hlen_c hwf_c htr_s_c hrsns_s_c
        hperm_s_c hag_sc hdm_c (Nat.le_of_lt hfuel1_lt) hsc_c
        (fun hb => by
          have ⟨h1, h2, h3, h4⟩ := hbr_cf hb
          exact ⟨hct_c.trans h1, hcr_c.trans h2, hc0_c.trans h3, hc1_c.trans h4⟩)
        hd0_c hte_c_eq hpr_lt hpr_lt_teb hmf_brk2 searchOnly
    · have hbrk1 : isBeyond = false ∧ brk_c = 1#64 := by
        cases isBeyond
        · rcases hbr_cases with rfl | rfl | rfl
          · exact absurd rfl hbrk_ne0
          · exact ⟨rfl, rfl⟩
          · exact absurd rfl hc
        · rcases hbr_cases with rfl | rfl
          · exact absurd rfl hbrk_ne0
          · exact absurd rfl hc
      obtain ⟨rfl, rfl⟩ := hbrk1
      have ⟨_, hconfl_c, hoom_b⟩ := hbr1 rfl
      have hoom_c : st_c.core.oom = 0#64 := hoom_c.trans hoom_b
      have hconfl_w : FullConflOkW F_cur st_c.core :=
        m7_fullConflOkW_of_perm hperm_bc hcv_c hvals_c hct_c hcr_c hc0_c hc1_c hconfl_c.1
      have hc2_ign : st_c.core.confl_type = 2#64 → st_c.core.confl_ref ≠ ignore_ref := by
        intro h2; rw [hct_c] at h2; simpa [hcr_c] using hconfl_c.2 h2
      s13_hsteps
      have hmf_brk1 : (FullM6HdrMem c ext1 { st_c with
          core := { st_c.core with
            fuel := fuel1, propagated := prop_v.toNat + 1, trail_end := te_b.toNat,
            unassigned := un_b, unflushed := uf_b }
          scratch := { st_c.scratch with search_ticks := st_c.scratch.search_ticks } } ⋆ R) m := by
        refine fullM6HdrMem_unfocus_full (Eq.mp (congrArg
          (fun x => (FullMem c x ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) m) ?_) hm)
        unfold S13Scr at hsc_c; cases st_c; dsimp only at hfid_stc hsc_c hdl_eq_s ⊢
        rw [hfid_stc, hsc_c]; congr 1
        · rw [show (prop_v + 1).toNat = prop_v.toNat + 1 from hp1_prop]
          simp only [fastPropMem_def, hte_c_eq]
        · simp only [fastPropMem_def]
      exact s13_post_exit_brk1 hAddTicks hQ hcfg hext1 hw2b1 hlen_c hwf_c htr_s_c hrsns_s_c
        hperm_s_c hag_sc hdm_c hfuel1_lt hoom_c hconfl_w hc2_ign hsc_c hd0_c hte_c_eq hpr_lt
        hpr_lt_teb hmf_brk1 searchOnly
  · have ⟨hoom_b0, hct_b0⟩ := hbr0 hc
    have hoom_c0 : st_c.core.oom = 0#64 := hoom_c.trans hoom_b0
    s13_hsteps
    let sem_next : FullState :=
      { st_c with core := { st_c.core with propagated := prop_v.toNat + 1, fuel := fuel1 } }
    have hlen_next : sem_next.LengthsOk c :=
      ⟨{ hlen_c.core_ok with propagated_le := by rw [← hte_c_eq]; exact hpr_lt_teb },
       hlen_c.scratch_ok⟩
    have hwf_next : FullWitnessInv c F0 F_cur sem_next.core := by
      have hnw := fullWitnessInv_nw_congr hlen_next.core_ok.cur_vars_le
        (fullWitnessInv_to_nw hlen_c.core_ok.cur_vars_le hwf_c)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hwat_next : WatchesInv F_cur sem_next.core := by
        have hw_sp : ModeWatchesInv F_cur sem_next.core :=
          hwf_c.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
        simpa only [ModeWatchesInv, sem_next, hdm_c, ↓reduceIte] using hw_sp
      exact fullWitnessInv_of_nw hnw hdm_c hwat_next
        ⟨hwf_c.bcp_ok.srch_ok, fun _ l hl => hwf_c.bcp_ok.watch_ok hdm_c l hl⟩
    have hcl_sb : sem_b.core.cur_level = s.core.cur_level := by
      have h1 : st_c.core.cur_level = s_base.core.cur_level := hag_l.get FullCoreState.cur_level
      rw [← hcl_c, h1, hs_base]; exact hcl_o
    have halen_sb : sem_b.core.arena_len = s.core.arena_len := by
      have h1 : st_c.core.arena_len = s_base.core.arena_len := hag_l.get FullCoreState.arena_len
      rw [← halen_c, h1, hs_base]; exact halen_o
    subst hwstk_c
    exact hJ_out sem_next te_mem mc0 hlen_next hwf_next
      (fullTrailExt_congr htr_s_c rfl rfl rfl) (fullTrailRsnsPres_congr hrsns_s_c rfl)
      ⟨hperm_s_c.1, hperm_s_c.2.1, fun r hr => hperm_s_c.2.2 r hr⟩
      (hag_sc.update (fun k => { k with propagated := prop_v.toNat + 1, fuel := fuel1 }))
      (by simp [sem_next, hp1_prop]) rfl hte_c_eq.symm hun_c_eq.symm huf_c_eq.symm
      (by simp [sem_next, hoom_c0])
      (fun hb => by simp only [sem_next]; exact hct_c.trans (hct_b0 hb))
      (fun hb => by
        simp only [sem_next]
        have ⟨h1, h2, h3, h4⟩ := hbr_cf hb
        exact ⟨hct_c.trans h1, hcr_c.trans h2, hc0_c.trans h3, hc1_c.trans h4⟩)
      hdm_c
      (by rw [hcv_c, hpi_b_cv, hs_base]; exact hcv_o)
      (by rw [hcl_c]; exact hcl_sb) hprob_c (by rw [halen_c]; exact halen_sb)
      (by dsimp only [sem_next]; rw [hfuel1]; exact hfl_rem_dec)
      hfuel1_lt (Nat.le_of_lt hfuel1_lt) (by simp [sem_next]; omega) htemc_le hpr_tem
      (by unfold S13Scr at hsc_c ⊢; exact hsc_c) hd0_c
      (fullM6HdrMem_unfocus_full (by simpa [sem_next, fastPropMem, hpr_c, hfuel_cs] using hmc0))

theorem s13_post_flush_wp {Γ : Env} {isBeyond : Bool} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext0 ext1 : List (BitVec 64)}
    {s sem s_base s_disk sem_b st_fin : FullState}
    {ignore_ref prop_v fuel1 te_b un_b uf_b tk_b di_b brk_b : BitVec 64}
    {not_lit : BitVec 32} {dlen_b : Nat}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mf : Mem 64}
    {J_out : Cont [i64, i64, i64, i64, i64, i64, i64]}
    (hSlow : Γ.Has "kissat_flush_delayed_slow" fidPropFlushSlowSpec)
    (hAddTicks : Γ.Has "kissat_add_ticks" m6HdrAddTicksSpec)
    (hQ : S13HQ isBeyond c F0 F_cur ext0 s ignore_ref R Q)
    (hJ_out : ∀ (sem_next : FullState) (te_mc : Nat) (mc0 : Mem 64),
      sem_next.LengthsOk c → FullWitnessInv c F0 F_cur sem_next.core →
      FullTrailExt s.core sem_next.core → FullTrailRsnsPres s.core sem_next.core →
      FullArenaPermEq s.core sem_next.core →
      AgreesExcept fidCoreMask s.core sem_next.core →
      sem_next.core.propagated = (prop_v + 1#64).toNat →
      sem_next.core.fuel = fuel1 → sem_next.core.trail_end = te_b.toNat →
      sem_next.core.unassigned = un_b → sem_next.core.unflushed = uf_b →
      sem_next.core.oom = 0#64 →
      (isBeyond = false → sem_next.core.confl_type = s.core.confl_type) →
      (isBeyond = true → S13ConflEq s.core sem_next.core) →
      sem_next.core.dense_mode = 0#64 → sem_next.core.cur_vars = s.core.cur_vars →
      sem_next.core.cur_level = s.core.cur_level → sem_next.core.probing = s.core.probing →
      sem_next.core.arena_len = s.core.arena_len →
      sem_next.core.fuel.toNat < sem.core.fuel.toNat →
      sem_next.core.fuel.toNat < s.core.fuel.toNat →
      sem_next.core.fuel.toNat ≤ s.core.fuel.toNat →
      s.core.propagated ≤ sem_next.core.propagated → te_mc ≤ sem_next.core.trail_end →
      s.core.propagated ≤ te_mc → S13Scr s sem_next →
      (c.delayed_cap = 0 → sem_next.scratch.delayed = s.scratch.delayed) →
      (FullM6HdrMem c ext1 (fastPropMem { s with core := { s.core with trail_end := te_mc } }
        { sem_next with core :=
          { sem_next.core with propagated := s.core.propagated, fuel := s.core.fuel } }) ⋆ R) mc0 →
      wp Γ Q X (Expr.jump J_out (.var (prop_v + 1#64), (.var te_b, (.var c.pWstk,
        (.var fuel1, (.var un_b, (.var uf_b, (.var tk_b, ())))))))) mc0)
    (hcfg : FullM6HdrCfgOk c) (hext1 : M6HdrExtOk ext1)
    (hw2b1 : M6HdrExtInitOk ext0 → M6HdrExtInitOk ext1 ∧ M6ExtW2bPres ext0 ext1)
    (hlen0 : s.LengthsOk c) (hpr_lt : s.core.propagated < s.core.trail_end)
    (hs_base : s_base = { sem with core := { sem.core with
      propagated := s.core.propagated, fuel := s.core.fuel } })
    (hfuel1 : fuel1 = sem.core.fuel - 1#64)
    (hs_disk : ∃ te_mem, s_disk = { s with core := { s.core with trail_end := te_mem } } ∧
      te_mem ≤ sem.core.trail_end ∧ s.core.propagated ≤ te_mem)
    (htr_o : FullTrailExt s.core sem.core) (hrsns_o : FullTrailRsnsPres s.core sem.core)
    (hperm_o : FullArenaPermEq s.core sem.core)
    (hag_o : AgreesExcept fidCoreMask s.core sem.core)
    (hcv_o : sem.core.cur_vars = s.core.cur_vars)
    (hcl_o : sem.core.cur_level = s.core.cur_level)
    (hprob_o : sem.core.probing = s.core.probing) (halen_o : sem.core.arena_len = s.core.arena_len)
    (_hsc_o : S13Scr s sem)
    (hfl_rem_dec : (sem.core.fuel - 1#64).toNat < sem.core.fuel.toNat)
    (hfuel_le : sem.core.fuel.toNat ≤ s.core.fuel.toNat)
    (hp1_prop : (prop_v + 1#64).toNat = prop_v.toNat + 1)
    (hp_lt_o : prop_v.toNat < sem.core.trail_end) (hpr_ge : s.core.propagated ≤ prop_v.toNat)
    (hpi_b_len : sem_b.LengthsOk c) (hpi_b_cv : sem_b.core.cur_vars = s_base.core.cur_vars)
    (hpi_b_tr : FullTrailExt s_base.core sem_b.core)
    (hdense_b : s_base.core.dense_mode = 0#64) (hte_b : te_b.toNat = sem_b.core.trail_end)
    (hun_b : un_b = sem_b.core.unassigned) (huf_b : uf_b = sem_b.core.unflushed)
    (hbr0 : brk_b = 0#64 → sem_b.core.oom = 0#64 ∧
      (isBeyond = false → sem_b.core.confl_type = s.core.confl_type))
    (hbr_cf : isBeyond = true → S13ConflEq s.core sem_b.core)
    (hbr1 : brk_b = 1#64 → isBeyond = false ∧ PropLitConfl F_cur ignore_ref sem_b.core ∧
      sem_b.core.oom = 0#64)
    (hbr_cases : if isBeyond then (brk_b = 0#64 ∨ brk_b = 2#64)
      else (brk_b = 0#64 ∨ brk_b = 1#64 ∨ brk_b = 2#64))
    (hdi_b : di_b.toNat = 3 * dlen_b) (hdlen_b : dlen_b ≤ c.delayed_cap)
    (hnot_lt : not_lit.toNat < 2 * sem.core.cur_vars)
    (hdok_b : DelayedWatchesOk s_base.core st_fin.scratch.delayed dlen_b not_lit.toNat)
    (hdp_b : DelayedWatchesPairsOk st_fin.core st_fin.scratch.delayed 0 dlen_b not_lit.toNat)
    (hwlp_f : ∀ l < 2 * st_fin.core.cur_vars,
      WatchLargePairsOk { st_fin.core with oom := 0#64 } l
        (watchLargePairs st_fin.core.wstk (fullWatchOffCore st_fin.core l)
          (fullWatchSizeCore st_fin.core l)))
    (hlen_f : st_fin.LengthsOk c) (hwf_f : FullWitnessInv c F0 F_cur st_fin.core)
    (hag_f : AgreesExcept propLitCoreMask s_base.core st_fin.core)
    (htr_f : FullTrailExt s_base.core st_fin.core)
    (hrsns_f : FullTrailRsnsPres s_base.core st_fin.core)
    (hperm_f : FullArenaPermEq s_base.core st_fin.core)
    (hoom_f : st_fin.core.oom = sem_b.core.oom)
    (hct_f : st_fin.core.confl_type = sem_b.core.confl_type)
    (hcr_f : st_fin.core.confl_ref = sem_b.core.confl_ref)
    (hc0_f : st_fin.core.confl_lit0 = sem_b.core.confl_lit0)
    (hc1_f : st_fin.core.confl_lit1 = sem_b.core.confl_lit1)
    (hcv_f : st_fin.core.cur_vars = sem_b.core.cur_vars)
    (hvals_f : st_fin.core.vals = sem_b.core.vals)
    (hte_f : st_fin.core.trail_end = sem_b.core.trail_end)
    (hun_f : st_fin.core.unassigned = sem_b.core.unassigned)
    (huf_f : st_fin.core.unflushed = sem_b.core.unflushed)
    (halen_f : st_fin.core.arena_len = sem_b.core.arena_len)
    (hcl_f : st_fin.core.cur_level = sem_b.core.cur_level)
    (har_f : st_fin.core.arena = sem_b.core.arena) (hscr_f : S13Scr s st_fin)
    (hd0_f : c.delayed_cap = 0 → st_fin.scratch.delayed = s.scratch.delayed)
    (hmf : (FullMem c (fastPropMem s_disk st_fin) ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) mf)
    (searchOnly : Bool := false) :
    wp Γ Q X (s13PostFlushExpr J_out c.hdr c.pWstk c.pWvec c.pDelayed prop_v fuel1 te_b un_b
      uf_b tk_b di_b brk_b searchOnly) mf := by
  let P : BitVec 64 → Mem 64 → Prop := fun brk_f mfl =>
    ∃ st_fl : FullState,
      st_fl.LengthsOk c ∧ FullWitnessInv c F0 F_cur st_fl.core ∧
      AgreesExcept propLitCoreMask s_base.core st_fl.core ∧
      FullTrailExt s_base.core st_fl.core ∧ FullTrailRsnsPres s_base.core st_fl.core ∧
      FullArenaPermEq s_base.core st_fl.core ∧
      st_fl.core.oom = sem_b.core.oom ∧ st_fl.core.confl_type = sem_b.core.confl_type ∧
      st_fl.core.confl_ref = sem_b.core.confl_ref ∧
      st_fl.core.confl_lit0 = sem_b.core.confl_lit0 ∧
      st_fl.core.confl_lit1 = sem_b.core.confl_lit1 ∧
      st_fl.core.cur_vars = sem_b.core.cur_vars ∧ st_fl.core.vals = sem_b.core.vals ∧
      st_fl.core.trail_end = sem_b.core.trail_end ∧
      st_fl.core.unassigned = sem_b.core.unassigned ∧
      st_fl.core.unflushed = sem_b.core.unflushed ∧
      st_fl.core.arena_len = sem_b.core.arena_len ∧
      st_fl.core.cur_level = sem_b.core.cur_level ∧ st_fl.core.arena = sem_b.core.arena ∧
      S13Scr s st_fl ∧ (c.delayed_cap = 0 → st_fl.scratch.delayed = s.scratch.delayed) ∧
      (brk_f = 0#64 → brk_b = 0#64) ∧ (brk_f = 1#64 → brk_b = 1#64) ∧
      (if isBeyond then (brk_f = 0#64 ∨ brk_f = 2#64)
        else (brk_f = 0#64 ∨ brk_f = 1#64 ∨ brk_f = 2#64)) ∧
      (FullMem c (fastPropMem s_disk st_fl) ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) mfl
  unfold s13PostFlushExpr
  refine wp_join_group (fun (wstk_f, brk_f, ()) mfl => wstk_f = c.pWstk ∧ P brk_f mfl) ?_ ?_
  · rintro _ ⟨wstk_f, brk_f, ⟨⟩⟩ mfl ⟨hwstk_f, st_fl, hlen_l, hwf_l, hag_l, htr_l, hrsns_l,
      hperm_l, hoom_l, hct_l, hcr_l, hc0_l, hc1_l, hcv_l, hvals_l, hte_l, hun_l, huf_l, halen_l,
      hcl_l, har_l, hscr_l, hd0_l, hb0, hb1, hbc, hmfl⟩
    exact s13_post_brk_cont_wp hAddTicks hQ hJ_out hcfg hext1 hw2b1 hlen0 hpr_lt hs_base hfuel1
      hs_disk htr_o hrsns_o hperm_o hag_o hcv_o hcl_o hprob_o halen_o _hsc_o hfl_rem_dec hfuel_le
      hp1_prop hp_lt_o hpr_ge hpi_b_len hpi_b_cv hpi_b_tr hdense_b hte_b hun_b huf_b hwstk_f
      (fun h => hbr0 (hb0 h)) hbr_cf (fun h => hbr1 (hb1 h)) hbc hlen_l hwf_l hag_l htr_l hrsns_l
      hperm_l hoom_l hct_l hcr_l hc0_l hc1_l hcv_l hvals_l hte_l hun_l huf_l halen_l hcl_l har_l
      hscr_l hd0_l hmfl searchOnly
  · intro Jfl hJfl
    obtain ⟨te_mem, hsd_eq, htem_le, hpr_tem⟩ := hs_disk
    have hdm_f : st_fin.core.dense_mode = 0#64 :=
      (hag_f.get FullCoreState.dense_mode).trans hdense_b
    have hcv_fb : st_fin.core.cur_vars = s_base.core.cur_vars :=
      hag_f.get FullCoreState.cur_vars
    have hsd_len : s_disk.LengthsOk c := by
      rw [hsd_eq]
      exact ⟨{ hlen0.core_ok with
        trail_end_le := by
          have h1 := hpi_b_tr.1; have h2 := hlen_f.core_ok.trail_end_le
          rw [hs_base] at h1; rw [hcv_fb, hs_base] at h2
          dsimp only at h1 h2 ⊢; rw [← hcv_o]; omega
        propagated_le := hpr_tem }, hlen0.scratch_ok⟩
    have hlen_mem : (fastPropMem s_disk st_fin).LengthsOk c :=
      fastPropMem_lengthsOk hsd_len hlen_f
        (by rw [hsd_eq, hcv_fb, hs_base]; exact hcv_o.symm)
        (by rw [hsd_eq, hag_f.get FullCoreState.propagated, hs_base]; exact hpr_tem) rfl
    have hwat_f : WatchesInv F_cur st_fin.core := by
      have hw_sp := hwf_f.watches; simpa only [ModeWatchesInv, hdm_f, ↓reduceIte] using hw_sp
    have hlay_mem : WatchStackLayout (fastPropMem s_disk st_fin).core :=
      fastPropMem_watchLayout hwat_f.layout rfl
    have hdok_mem : DelayedWatchesOk (fastPropMem s_disk st_fin).core
        (fastPropMem s_disk st_fin).scratch.delayed dlen_b not_lit.toNat := by
      rw [fastPropMem_delayed]
      exact delayedWatchesOk_congr hdok_b
        (by rw [fastPropMem_cur_vars]; exact hcv_fb)
        (fun r hr => by
          have hr' : r ∈ fullArenaClauseRefsCore st_fin.core := hperm_f.2.1.symm ▸ hr
          simpa only [fullArenaClauseRefsCore, fastPropMem_arena, fastPropMem_arena_len]
            using hr')
    have hwat_mem : WatchesInv F_cur (fastPropMem s_disk st_fin).core :=
      fid_watches_congr hwat_f (fastPropMem_cur_vars _ _) (fastPropMem_wvec _ _)
        (fastPropMem_wstk _ _) (fastPropMem_wlen _ _)
        (by unfold fullArenaClauseRefsCore; rw [fastPropMem_arena, fastPropMem_arena_len]
            exact fun _ hr => hr)
    have hdp_mem : DelayedWatchesPairsOk (fastPropMem s_disk st_fin).core
        (fastPropMem s_disk st_fin).scratch.delayed 0 dlen_b not_lit.toNat := by
      rw [fastPropMem_delayed]
      exact delayedWatchesPairsOk_congr hdp_b (fastPropMem_cur_vars _ _)
        (fun _ => by unfold fullArenaClauseGarbCore fullArenaHdrCore; rw [fastPropMem_arena])
        (fun _ => by rw [fastPropMem_arena])
        (fastPropMem_wstk _ _) (fastPropMem_wvec _ _)
    refine s13_inlined_flush_wp (F_cur := F_cur) hSlow c.hdel c.hwcap c.hmaxv hlen_mem hlay_mem
      hdi_b hdlen_b hdok_mem hmf ?_
    intro brk_f st_fl' mf' hln' hly' hwat' hwlp' hskip' hco' hsc' hb0 hb1 hbc' hmfl'
    let st_fl : FullState :=
      { st_fin with
        core := { st_fin.core with
          wvec := st_fl'.core.wvec, wstk := st_fl'.core.wstk,
          wlen := st_fl'.core.wlen, wusable := st_fl'.core.wusable }
        scratch := { st_fin.scratch with wsort := st_fl'.scratch.wsort } }
    have hst_fl_eq : fastPropMem s_disk st_fl = st_fl' := by
      cases st_fl'
      dsimp only at hco' hsc'
      rw [hco', hsc']
      simp only [st_fl, fastPropMem]
    have hlen_l : st_fl.LengthsOk c := by
      rw [← hst_fl_eq, fastPropMem_def] at hln'
      exact ⟨{ hlen_f.core_ok with
          wvec_len := hln'.core_ok.wvec_len, wstk_len_arr := hln'.core_ok.wstk_len_arr,
          wlen_le := hln'.core_ok.wlen_le },
        { hlen_f.scratch_ok with wsort_len := hln'.scratch_ok.wsort_len }⟩
    have hwat_l : WatchesInv F_cur st_fl.core :=
      fid_watches_congr (hwat' hwat_mem)
        (by rw [hco', fastPropMem_cur_vars]) rfl rfl rfl
        (by unfold fullArenaClauseRefsCore
            rw [hco', fastPropMem_arena, fastPropMem_arena_len]; exact fun _ hr => hr)
    have hnw_l : FullWitnessInv c F0 F_cur (withEmptyWatchesCore c st_fl.core) :=
      fullWitnessInv_nw_congr hlen_l.core_ok.cur_vars_le
        (fullWitnessInv_to_nw hlen_f.core_ok.cur_vars_le hwf_f)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hbcp_l : FullBcpInv st_fl.core := by
      refine ⟨hnw_l.bcp_ok.srch_ok, fun _ l hl => ?_⟩
      by_cases hnl : l = not_lit.toNat
      · subst l
        have hnot_fin : not_lit.toNat < 2 * (fastPropMem s_disk st_fin).core.cur_vars := by
          rw [fastPropMem_cur_vars, hcv_fb, hs_base]; exact hnot_lt
        have ⟨hsz_sk, hpre_sk⟩ := hskip' hnot_fin
        have hweq : watchLargePairs st_fl.core.wstk (fullWatchOffCore st_fl.core not_lit.toNat)
            (fullWatchSizeCore st_fl.core not_lit.toNat) =
            watchLargePairs st_fin.core.wstk (fullWatchOffCore st_fin.core not_lit.toNat)
              (fullWatchSizeCore st_fin.core not_lit.toNat) := by
          have hsz_e : fullWatchSizeCore st_fl.core not_lit.toNat =
              fullWatchSizeCore st_fin.core not_lit.toNat := by
            simpa only [fullWatchSizeCore, ← hst_fl_eq, fastPropMem_wvec] using hsz_sk
          rw [hsz_e]
          exact watchLargePairs_congr fun idx hidx => by
            have h1 := hpre_sk idx (by simpa only [fullWatchSizeCore, fastPropMem_wvec] using hidx)
            simpa only [fullWatchOffCore, ← hst_fl_eq, fastPropMem_wstk, fastPropMem_wvec]
              using h1
        exact hweq ▸ watchLargePairsOk_drop_oom (hwlp_f not_lit.toNat hl)
      · have hwlp_mem : ∀ l' < 2 * (fastPropMem s_disk st_fin).core.cur_vars, l' ≠ not_lit.toNat →
            WatchLargePairsOk { (fastPropMem s_disk st_fin).core with oom := 0#64 } l'
              (watchLargePairs (fastPropMem s_disk st_fin).core.wstk
                (fullWatchOffCore (fastPropMem s_disk st_fin).core l')
                (fullWatchSizeCore (fastPropMem s_disk st_fin).core l')) := fun l' hl' _ => by
          have hl'' : l' < 2 * st_fin.core.cur_vars := by
            simpa only [fastPropMem_cur_vars] using hl'
          have hw := hwlp_f l' hl''
          have hweq_m : watchLargePairs (fastPropMem s_disk st_fin).core.wstk
              (fullWatchOffCore (fastPropMem s_disk st_fin).core l')
              (fullWatchSizeCore (fastPropMem s_disk st_fin).core l') =
              watchLargePairs st_fin.core.wstk (fullWatchOffCore st_fin.core l')
                (fullWatchSizeCore st_fin.core l') := by
            simp only [fullWatchOffCore, fullWatchSizeCore, fastPropMem_wvec, fastPropMem_wstk]
          rw [hweq_m]
          exact watchLargePairsOk_congr hw (fastPropMem_cur_vars _ _)
            (fun r hr => by
              unfold fullArenaClauseRefsCore
              rw [fastPropMem_arena, fastPropMem_arena_len]; exact hr)
            (fun r _ => by
              unfold fullArenaClauseGarbCore fullArenaHdrCore
              rw [fastPropMem_arena])
            (fun pr hmem hng => by
              simpa only [fastPropMem_arena] using (hw.2 pr hmem).2.2 rfl hng)
        have hw_fl' := hwlp' hdp_mem (fun l' hl' _ => hwat_mem.slices l' hl') hwlp_mem l
          (by rw [← hst_fl_eq, fastPropMem_cur_vars]; exact hl) hnl
        rw [← hst_fl_eq] at hw_fl'
        have hweq_fl : watchLargePairs st_fl.core.wstk (fullWatchOffCore st_fl.core l)
            (fullWatchSizeCore st_fl.core l) =
            watchLargePairs (fastPropMem s_disk st_fl).core.wstk
              (fullWatchOffCore (fastPropMem s_disk st_fl).core l)
              (fullWatchSizeCore (fastPropMem s_disk st_fl).core l) := by
          simp only [fullWatchOffCore, fullWatchSizeCore, fastPropMem_wvec, fastPropMem_wstk]
        rw [hweq_fl]
        exact watchLargePairsOk_drop_oom (watchLargePairsOk_congr hw_fl'
          (fastPropMem_cur_vars _ _).symm
          (fun r hr => by
            unfold fullArenaClauseRefsCore at hr
            rw [fastPropMem_arena, fastPropMem_arena_len] at hr; exact hr)
          (fun r _ => by
            unfold fullArenaClauseGarbCore fullArenaHdrCore
            rw [fastPropMem_arena])
          (fun pr hmem hng => by
            simpa only [fastPropMem_arena] using (hw_fl'.2 pr hmem).2.2 rfl
              (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore, fastPropMem_arena]
                    using hng)))
    have hwf_l : FullWitnessInv c F0 F_cur st_fl.core :=
      fullWitnessInv_of_nw hnw_l hdm_f hwat_l hbcp_l
    have hm_l : (FullMem c (fastPropMem s_disk st_fl) ⋆
        (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) mf' := hst_fl_eq ▸ hmfl'
    have hscr_l : S13Scr s st_fl := by
      unfold S13Scr at hscr_f ⊢; dsimp only [st_fl]; rw [hscr_f]
    have hag_l : AgreesExcept propLitCoreMask s_base.core st_fl.core :=
      hag_f.update (fun k => { k with
        wvec := st_fl'.core.wvec, wstk := st_fl'.core.wstk,
        wlen := st_fl'.core.wlen, wusable := st_fl'.core.wusable })
    have htr_l : FullTrailExt s_base.core st_fl.core := fullTrailExt_congr htr_f rfl rfl rfl
    have hrsns_l : FullTrailRsnsPres s_base.core st_fl.core :=
      fullTrailRsnsPres_congr hrsns_f rfl
    have hperm_l : FullArenaPermEq s_base.core st_fl.core :=
      m7_arenaPermEq_congr rfl rfl rfl rfl hperm_f
    have hbc_ib : if isBeyond then (brk_f = 0#64 ∨ brk_f = 2#64)
        else (brk_f = 0#64 ∨ brk_f = 1#64 ∨ brk_f = 2#64) := by
      rcases hbc' with rfl | rfl
      · exact hbr_cases
      · cases isBeyond <;> simp
    exact hJfl (c.pWstk, brk_f, ()) mf' ⟨rfl, st_fl, hlen_l, hwf_l, hag_l, htr_l, hrsns_l,
      hperm_l, hoom_f, hct_f, hcr_f, hc0_f, hc1_f, hcv_f, hvals_f, hte_f, hun_f, huf_f, halen_f,
      hcl_f, har_f, hscr_l, hd0_f, hb0, hb1, hbc_ib, hm_l⟩

private theorem s13_compact_finish_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s_pi sem_b : FullState} {not_lit : BitVec 32} {off_b p_b q_b qc_v end_b wu_f : BitVec 64}
    {wstk_c wstk_k : List (BitVec 32)}
    (hpi_b : PropLitInv c F0 F_cur s_pi sem_b not_lit.toNat off_b.toNat q_b.toNat p_b.toNat
      end_b.toNat)
    (hdense_b : s_pi.core.dense_mode = 0#64) (hwc : c.wcap < 2 * dimacsBound)
    (hnot_b : not_lit.toNat < 2 * sem_b.core.cur_vars)
    (hwk_len : wstk_k.length = c.wcap)
    (hqc_v_eq : qc_v.toNat = q_b.toNat + (end_b.toNat - p_b.toNat))
    (hpre_c : ∀ k, off_b.toNat ≤ k → k < q_b.toNat → wstk_c[k]? = sem_b.core.wstk[k]?)
    (hsuf_c : ∀ k < end_b.toNat - p_b.toNat,
      wstk_c[q_b.toNat + k]? = sem_b.core.wstk[p_b.toNat + k]?)
    (hout_c : ∀ k, (k < off_b.toNat ∨ end_b.toNat ≤ k) → wstk_c[k]? = sem_b.core.wstk[k]?)
    (hk_keep : ∀ i, (i < qc_v.toNat ∨ end_b.toNat ≤ i) → wstk_k[i]? = wstk_c[i]?) :
    let wvec_f := sem_b.core.wvec.set (2 * not_lit.toNat + 1) ((qc_v - off_b).setWidth 32)
    let st_fin : FullState := { sem_b with core :=
      { sem_b.core with wstk := wstk_k, wvec := wvec_f, wusable := wu_f } }
    st_fin.LengthsOk c ∧ FullWitnessInv c F0 F_cur st_fin.core ∧
    AgreesExcept propLitCoreMask s_pi.core st_fin.core ∧
    FullTrailExt s_pi.core st_fin.core ∧ FullTrailRsnsPres s_pi.core st_fin.core ∧
    FullArenaPermEq s_pi.core st_fin.core ∧
    (∀ l < 2 * st_fin.core.cur_vars,
      WatchLargePairsOk { st_fin.core with oom := 0#64 } l
        (watchLargePairs st_fin.core.wstk (fullWatchOffCore st_fin.core l)
          (fullWatchSizeCore st_fin.core l))) := by
  intro wvec_f st_fin
  unfold dimacsBound at hwc
  have hcv := hpi_b.len.core_ok.cur_vars_le
  have hwv := hpi_b.len.core_ok.wvec_len
  have hdm_b : sem_b.core.dense_mode = 0#64 :=
    (hpi_b.ag.get (fun k => k.dense_mode) (fun _ => rfl)).trans hdense_b
  have hsw := hpi_b.sw
  have hq_ge := hsw.q_ge; have hq_le := hsw.q_le_p; have hp_le := hsw.p_le_end
  have hb := hsw.layout.bounds not_lit.toNat hnot_b
  rw [hsw.off_eq, hsw.sz_eq] at hb
  have hwlen := hpi_b.len.core_ok.wlen_le
  have hqc_le_end : qc_v.toNat ≤ end_b.toNat := by omega
  have hdif32 : (qc_v - off_b).setWidth 32 = BitVec.ofNat 32 (qc_v.toNat - off_b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, bv64_sub_toNat (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : qc_v.toNat - off_b.toNat < 2 ^ 32)]
  have hlen_f : st_fin.LengthsOk c :=
    ⟨{ hpi_b.len.core_ok with wvec_len := by simp [st_fin, wvec_f, hwv], wstk_len_arr := hwk_len },
     hpi_b.len.scratch_ok⟩
  have hnw_f : FullWitnessInv c F0 F_cur (withEmptyWatchesCore c st_fin.core) :=
    fullWitnessInv_nw_congr hlen_f.core_ok.cur_vars_le hpi_b.nw
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hoff_f : ∀ l, fullWatchOffCore st_fin.core l = fullWatchOffCore sem_b.core l := fun l => by
    unfold fullWatchOffCore; dsimp only [st_fin, wvec_f]; rw [List.getElem?_set_ne (by omega)]
  have hsz_not : fullWatchSizeCore st_fin.core not_lit.toNat = qc_v.toNat - off_b.toNat := by
    unfold fullWatchSizeCore; dsimp only [st_fin, wvec_f]; rw [hdif32]
    rw [List.getElem?_set_self (by rw [hwv]; omega), Option.getD_some,
      bv32_ofNat_toNat_lt (by omega)]
  have hsz_oth : ∀ l, l ≠ not_lit.toNat →
      fullWatchSizeCore st_fin.core l = fullWatchSizeCore sem_b.core l := fun l hn => by
    unfold fullWatchSizeCore; dsimp only [st_fin, wvec_f]; rw [List.getElem?_set_ne (by omega)]
  have hwk_out : ∀ k, (k < off_b.toNat ∨ end_b.toNat ≤ k) →
      st_fin.core.wstk[k]? = sem_b.core.wstk[k]? := fun k hk => by
    have hk' : k < qc_v.toNat ∨ end_b.toNat ≤ k := by
      rcases hk with h | h; left; omega; right; exact h
    exact (hk_keep k hk').trans (hout_c k hk)
  have hwat_f : WatchesInv F_cur st_fin.core := by
    refine WatchesInv.of_slices (fun l hl => ?_) (fun l hl hp => ?_)
      (fun l1 l2 h1 h2 hne hp1 hp2 => ?_) (fun l hl => ?_)
    · change fullWatchOffCore st_fin.core l + fullWatchSizeCore st_fin.core l ≤ st_fin.core.wlen
      rw [hoff_f l]
      by_cases hln : l = not_lit.toNat
      · subst hln; rw [hsz_not, hsw.off_eq]
        change off_b.toNat + (qc_v.toNat - off_b.toNat) ≤ sem_b.core.wlen; omega
      · rw [hsz_oth l hln]; exact hsw.layout.bounds l hl
    · change 0 < fullWatchSizeCore st_fin.core l at hp
      change 1 ≤ fullWatchOffCore st_fin.core l
      rw [hoff_f l]; by_cases hln : l = not_lit.toNat
      · subst hln; exact hsw.layout.pos_off not_lit.toNat hl (by rw [hsw.sz_eq]; exact hsw.sz_pos)
      · rw [hsz_oth l hln] at hp; exact hsw.layout.pos_off l hl hp
    · change 0 < fullWatchSizeCore st_fin.core l1 at hp1
      change 0 < fullWatchSizeCore st_fin.core l2 at hp2
      change fullWatchOffCore st_fin.core l1 + fullWatchSizeCore st_fin.core l1 ≤
        fullWatchOffCore st_fin.core l2 ∨
        fullWatchOffCore st_fin.core l2 + fullWatchSizeCore st_fin.core l2 ≤
          fullWatchOffCore st_fin.core l1
      rw [hoff_f l1, hoff_f l2]
      by_cases hn1 : l1 = not_lit.toNat
      · subst hn1; rw [hsz_not, hsw.off_eq]; rw [hsz_oth l2 hne.symm] at hp2 ⊢
        rcases hsw.layout.disjoint not_lit.toNat l2 h1 h2 hne
          (by rw [hsw.sz_eq]; exact hsw.sz_pos) hp2 with ha | hb'
        · left; rw [hsw.off_eq, hsw.sz_eq] at ha; omega
        · right; rw [hsw.off_eq] at hb'; exact hb'
      · by_cases hn2 : l2 = not_lit.toNat
        · subst hn2; rw [hsz_not, hsw.off_eq]; rw [hsz_oth l1 hn1] at hp1 ⊢
          rcases hsw.layout.disjoint l1 not_lit.toNat h1 h2 hne hp1
            (by rw [hsw.sz_eq]; exact hsw.sz_pos) with ha | hb'
          · left; rw [hsw.off_eq] at ha; exact ha
          · right; rw [hsw.off_eq, hsw.sz_eq] at hb'; omega
        · rw [hsz_oth l1 hn1] at hp1 ⊢; rw [hsz_oth l2 hn2] at hp2 ⊢
          exact hsw.layout.disjoint l1 l2 h1 h2 hne hp1 hp2
    · change WatchSliceOk F_cur st_fin.core l (fullWatchOffCore st_fin.core l)
        (fullWatchSizeCore st_fin.core l)
      rw [hoff_f l]; by_cases hln : l = not_lit.toNat
      · subst hln; rw [hsz_not, hsw.off_eq]
        have hlen_sum : qc_v.toNat - off_b.toNat =
            (q_b.toNat - off_b.toNat) + (end_b.toNat - p_b.toNat) := by omega
        rw [hlen_sum]
        refine watchSlice_append ?_ ?_
        · exact watchSlice_relocate (k := sem_b.core) (p := off_b.toNat) (p' := off_b.toNat)
            (by rw [CNF.entails_def]; exact fun _ p => p)
            (Nat.le_refl _) (fun _ r => r) (fun idx hidx =>
              (hk_keep (off_b.toNat + idx) (Or.inl (by omega))).trans
                (hpre_c (off_b.toNat + idx) (by omega) (by omega))) hsw.kept_slice
        · have hqp_eq : off_b.toNat + (q_b.toNat - off_b.toNat) = q_b.toNat := by omega
          rw [hqp_eq]
          exact watchSlice_relocate (k := sem_b.core) (p := p_b.toNat) (p' := q_b.toNat)
            (by rw [CNF.entails_def]; exact fun _ p => p)
            (Nat.le_refl _) (fun _ r => r) (fun idx hidx =>
              (hk_keep (q_b.toNat + idx) (Or.inl (by omega))).trans (hsuf_c idx hidx))
            hsw.rem_slice
      · rw [hsz_oth l hln]
        exact watchSlice_relocate (k := sem_b.core)
          (p := fullWatchOffCore sem_b.core l) (p' := fullWatchOffCore sem_b.core l)
          (by rw [CNF.entails_def]; exact fun _ p => p)
          (Nat.le_refl _) (fun _ r => r) (fun idx hidx => by
            have hd := hsw.layout.disjoint l not_lit.toNat hl hnot_b hln
            have hpos : 0 < fullWatchSizeCore sem_b.core l := by omega
            rcases hd hpos (by rw [hsw.sz_eq]; exact hsw.sz_pos) with ha | hb'
            · rw [hsw.off_eq] at ha
              exact hwk_out (fullWatchOffCore sem_b.core l + idx) (Or.inl (by omega))
            · rw [hsw.off_eq, hsw.sz_eq] at hb'
              exact hwk_out (fullWatchOffCore sem_b.core l + idx) (Or.inr (by omega)))
          (hsw.other_slices l hl hln)
  have hwlp_oom : ∀ l < 2 * st_fin.core.cur_vars,
      WatchLargePairsOk { st_fin.core with oom := 0#64 } l
        (watchLargePairs st_fin.core.wstk (fullWatchOffCore st_fin.core l)
          (fullWatchSizeCore st_fin.core l)) := by
    intro l hl
    have hcongr : ∀ {l' : Nat} {ps : List (BitVec 32 × BitVec 32)},
        WatchLargePairsOk { sem_b.core with oom := 0#64 } l' ps →
        WatchLargePairsOk { st_fin.core with oom := 0#64 } l' ps := fun h0 =>
      watchLargePairsOk_congr h0 rfl (fun _ r => r) (fun _ _ => rfl) fun pr hmem hng =>
        (h0.2 pr hmem).2.2 rfl hng
    by_cases hln : l = not_lit.toNat
    · subst hln
      have hkept_rel : WatchSliceOk F_cur st_fin.core not_lit.toNat off_b.toNat
          (q_b.toNat - off_b.toNat) :=
        watchSlice_relocate (k := sem_b.core) (p := off_b.toNat) (p' := off_b.toNat)
          (by rw [CNF.entails_def]; exact fun _ p => p)
          (Nat.le_refl _) (fun _ r => r) (fun idx hidx =>
            (hk_keep (off_b.toNat + idx) (Or.inl (by omega))).trans
              (hpre_c (off_b.toNat + idx) (by omega) (by omega))) hsw.kept_slice
      have hwlp_eq : watchLargePairs st_fin.core.wstk (fullWatchOffCore st_fin.core not_lit.toNat)
          (fullWatchSizeCore st_fin.core not_lit.toNat) =
          watchLargePairs sem_b.core.wstk off_b.toNat (q_b.toNat - off_b.toNat) ++
          watchLargePairs sem_b.core.wstk p_b.toNat (end_b.toNat - p_b.toNat) := by
        rw [hoff_f not_lit.toNat, hsz_not, hsw.off_eq, show qc_v.toNat - off_b.toNat =
            (q_b.toNat - off_b.toNat) + (end_b.toNat - p_b.toNat) from by omega,
          watchLargePairs_append hkept_rel,
          show off_b.toNat + (q_b.toNat - off_b.toNat) = q_b.toNat by omega]
        congr 1
        · exact watchLargePairs_congr fun idx hidx =>
            (hk_keep (off_b.toNat + idx) (Or.inl (by omega))).trans
              (hpre_c (off_b.toNat + idx) (by omega) (by omega))
        · exact watchLargePairs_congr fun idx hidx =>
            (hk_keep (q_b.toNat + idx) (Or.inl (by omega))).trans (hsuf_c idx hidx)
      rw [hwlp_eq]
      have hpw := hcongr hpi_b.pref_wlp
      have hrw := hcongr hpi_b.rem_wlp
      refine ⟨?_, fun pr hmem => ?_⟩
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨hpw.1, hrw.1, fun x hx1 y hx2 heq => ?_⟩
        subst heq
        rcases List.mem_map.mp hx1 with ⟨pr, hpr, rfl⟩
        exact hpi_b.disj_pr pr hpr hx2
      · rcases List.mem_append.mp hmem with h1 | h2
        · exact hpw.2 pr h1
        · exact hrw.2 pr h2
    · have hweq : watchLargePairs st_fin.core.wstk (fullWatchOffCore st_fin.core l)
          (fullWatchSizeCore st_fin.core l) =
          watchLargePairs sem_b.core.wstk (fullWatchOffCore sem_b.core l)
            (fullWatchSizeCore sem_b.core l) := by
        rw [hoff_f l, hsz_oth l hln]
        exact watchLargePairs_congr fun idx hidx => by
          have hpos : 0 < fullWatchSizeCore sem_b.core l := by omega
          rcases hsw.layout.disjoint l not_lit.toNat hl hnot_b hln hpos
              (by rw [hsw.sz_eq]; exact hsw.sz_pos) with ha | hb'
          · rw [hsw.off_eq] at ha
            exact hwk_out (fullWatchOffCore sem_b.core l + idx) (Or.inl (by omega))
          · rw [hsw.off_eq, hsw.sz_eq] at hb'
            exact hwk_out (fullWatchOffCore sem_b.core l + idx) (Or.inr (by omega))
      exact hweq ▸ hcongr (hpi_b.other_wlp l hl hln)
  have hbcp_f : FullBcpInv st_fin.core :=
    ⟨hpi_b.nw.bcp_ok.srch_ok, fun _ l hl => watchLargePairsOk_drop_oom (hwlp_oom l hl)⟩
  exact ⟨hlen_f, fullWitnessInv_of_nw hnw_f hdm_b hwat_f hbcp_f,
    hpi_b.ag.update (fun k => { k with wstk := wstk_k, wvec := wvec_f, wusable := wu_f }),
    fullTrailExt_congr hpi_b.tr rfl rfl rfl,
    fullTrailRsnsPres_congr hpi_b.rsns_pres rfl,
    ⟨hpi_b.perm.1, hpi_b.perm.2.1, fun r hr => hpi_b.perm.2.2 r hr⟩, hwlp_oom⟩

private theorem s13_compact_dwp {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s_base sem_b : FullState} {not_lit : BitVec 32} {off_b q_b p_b end_b wu_f : BitVec 64}
    {dlen_b : Nat} {wvec_f : List (BitVec 32)} {wstk_k : List (BitVec 32)}
    (hpi_b : PropLitInv c F0 F_cur
      { s_base with scratch := { s_base.scratch with delayed := sem_b.scratch.delayed } }
      sem_b not_lit.toNat off_b.toNat q_b.toNat p_b.toNat end_b.toNat)
    (hnot_b : not_lit.toNat < 2 * sem_b.core.cur_vars)
    (hdok_b : DelayedWatchesOk s_base.core sem_b.scratch.delayed dlen_b not_lit.toNat)
    (hdp_b : DelayedWatchesPairsOk sem_b.core sem_b.scratch.delayed 0 dlen_b not_lit.toNat)
    (hwvec_f : ∀ l, l ≠ not_lit.toNat → wvec_f[2 * l]? = sem_b.core.wvec[2 * l]? ∧
      wvec_f[2 * l + 1]? = sem_b.core.wvec[2 * l + 1]?)
    (hwk_out : ∀ k, (k < off_b.toNat ∨ end_b.toNat ≤ k) → wstk_k[k]? = sem_b.core.wstk[k]?) :
    let st_fin_k : FullState :=
      { sem_b with core :=
        { sem_b.core with wstk := wstk_k, wvec := wvec_f, wusable := wu_f } }
    DelayedWatchesPairsOk st_fin_k.core st_fin_k.scratch.delayed 0 dlen_b not_lit.toNat := by
  intro st_fin_k
  refine ⟨hdp_b.1, fun j hj1 hj2 => ?_⟩
  obtain ⟨hw0_j, hne_j, hnot_j, hslot_j⟩ := hdp_b.2 j hj1 hj2
  have hrl_lt : (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat < 2 * sem_b.core.cur_vars := by
    have h1 := (hdok_b j hj2).1
    rwa [← hpi_b.ag.get FullCoreState.cur_vars] at h1
  have hwv := hwvec_f _ hne_j
  have hoff_j : fullWatchOffCore st_fin_k.core (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat =
      fullWatchOffCore sem_b.core (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat := by
    unfold fullWatchOffCore; dsimp only [st_fin_k]; rw [hwv.1]
  have hsz_j : fullWatchSizeCore st_fin_k.core (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat =
      fullWatchSizeCore sem_b.core (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat := by
    unfold fullWatchSizeCore; dsimp only [st_fin_k]; rw [hwv.2]
  have hweq : watchLargePairs st_fin_k.core.wstk
      (fullWatchOffCore st_fin_k.core (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat)
      (fullWatchSizeCore st_fin_k.core (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat) =
      watchLargePairs sem_b.core.wstk
        (fullWatchOffCore sem_b.core (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat)
        (fullWatchSizeCore sem_b.core (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat) := by
    rw [hoff_j, hsz_j]
    exact watchLargePairs_congr fun idx hidx => by
      have hpos : 0 < fullWatchSizeCore sem_b.core
          (sem_b.scratch.delayed[3 * j]?.getD 0#32).toNat := by omega
      rcases hpi_b.sw.layout.disjoint _ not_lit.toNat hrl_lt hnot_b hne_j hpos
          (by rw [hpi_b.sw.sz_eq]; exact hpi_b.sw.sz_pos) with ha | hb'
      · rw [hpi_b.sw.off_eq] at ha; exact hwk_out _ (Or.inl (by omega))
      · rw [hpi_b.sw.off_eq, hpi_b.sw.sz_eq] at hb'; exact hwk_out _ (Or.inr (by omega))
  exact ⟨hw0_j, hne_j, by simpa only [st_fin_k, hweq] using hnot_j, hslot_j⟩

theorem s13_compact_post_wp {Γ : Env} {isBeyond : Bool} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext0 ext1 : List (BitVec 64)}
    {s sem s_base s_disk sem_b : FullState}
    {ignore_ref nl64 prop_v fuel1 te_b un_b uf_b tk_b off_b p_b q_b end_b di_b brk_b : BitVec 64}
    {not_lit : BitVec 32} {dlen_b : Nat}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mb : Mem 64}
    {J_out : Cont [i64, i64, i64, i64, i64, i64, i64]}
    (hSlow : Γ.Has "kissat_flush_delayed_slow" fidPropFlushSlowSpec)
    (hAddTicks : Γ.Has "kissat_add_ticks" m6HdrAddTicksSpec)
    (hQ : S13HQ isBeyond c F0 F_cur ext0 s ignore_ref R Q)
    (hJ_out : ∀ (sem_next : FullState) (te_mc : Nat) (mc0 : Mem 64),
      sem_next.LengthsOk c → FullWitnessInv c F0 F_cur sem_next.core →
      FullTrailExt s.core sem_next.core → FullTrailRsnsPres s.core sem_next.core →
      FullArenaPermEq s.core sem_next.core →
      AgreesExcept fidCoreMask s.core sem_next.core →
      sem_next.core.propagated = (prop_v + 1#64).toNat →
      sem_next.core.fuel = fuel1 → sem_next.core.trail_end = te_b.toNat →
      sem_next.core.unassigned = un_b → sem_next.core.unflushed = uf_b →
      sem_next.core.oom = 0#64 →
      (isBeyond = false → sem_next.core.confl_type = s.core.confl_type) →
      (isBeyond = true → S13ConflEq s.core sem_next.core) →
      sem_next.core.dense_mode = 0#64 → sem_next.core.cur_vars = s.core.cur_vars →
      sem_next.core.cur_level = s.core.cur_level → sem_next.core.probing = s.core.probing →
      sem_next.core.arena_len = s.core.arena_len →
      sem_next.core.fuel.toNat < sem.core.fuel.toNat →
      sem_next.core.fuel.toNat < s.core.fuel.toNat →
      sem_next.core.fuel.toNat ≤ s.core.fuel.toNat →
      s.core.propagated ≤ sem_next.core.propagated → te_mc ≤ sem_next.core.trail_end →
      s.core.propagated ≤ te_mc → S13Scr s sem_next →
      (c.delayed_cap = 0 → sem_next.scratch.delayed = s.scratch.delayed) →
      (FullM6HdrMem c ext1 (fastPropMem { s with core := { s.core with trail_end := te_mc } }
        { sem_next with core :=
          { sem_next.core with propagated := s.core.propagated, fuel := s.core.fuel } }) ⋆ R) mc0 →
      wp Γ Q X (Expr.jump J_out (.var (prop_v + 1#64), (.var te_b, (.var c.pWstk,
        (.var fuel1, (.var un_b, (.var uf_b, (.var tk_b, ())))))))) mc0)
    (hcfg : FullM6HdrCfgOk c) (hext1 : M6HdrExtOk ext1)
    (hw2b1 : M6HdrExtInitOk ext0 → M6HdrExtInitOk ext1 ∧ M6ExtW2bPres ext0 ext1)
    (hwc : c.wcap < 2 * dimacsBound) (_hmaxv : c.max_vars < 2 * dimacsBound)
    (hlen0 : s.LengthsOk c) (hpr_lt : s.core.propagated < s.core.trail_end)
    (hs_base : s_base = { sem with core := { sem.core with
      propagated := s.core.propagated, fuel := s.core.fuel } })
    (hfuel1 : fuel1 = sem.core.fuel - 1#64)
    (hs_disk : ∃ te_mem, s_disk = { s with core := { s.core with trail_end := te_mem } } ∧
      te_mem ≤ sem.core.trail_end ∧ s.core.propagated ≤ te_mem)
    (htr_o : FullTrailExt s.core sem.core) (hrsns_o : FullTrailRsnsPres s.core sem.core)
    (hperm_o : FullArenaPermEq s.core sem.core)
    (hag_o : AgreesExcept fidCoreMask s.core sem.core)
    (hcv_o : sem.core.cur_vars = s.core.cur_vars)
    (hcl_o : sem.core.cur_level = s.core.cur_level)
    (hprob_o : sem.core.probing = s.core.probing) (halen_o : sem.core.arena_len = s.core.arena_len)
    (hsc_o : S13Scr s sem) (hfl_rem_dec : (sem.core.fuel - 1#64).toNat < sem.core.fuel.toNat)
    (hfuel_le : sem.core.fuel.toNat ≤ s.core.fuel.toNat)
    (hp1_prop : (prop_v + 1#64).toNat = prop_v.toNat + 1)
    (hp_lt_o : prop_v.toNat < sem.core.trail_end) (hpr_ge : s.core.propagated ≤ prop_v.toNat)
    (hnl64 : nl64 = not_lit.setWidth 64 <<< (1 : Nat))
    (hnot_lt : not_lit.toNat < 2 * sem.core.cur_vars) (hdense_b : s_base.core.dense_mode = 0#64)
    (hpi_b : PropLitInv c F0 F_cur
      { s_base with scratch := { s_base.scratch with delayed := sem_b.scratch.delayed } }
      sem_b not_lit.toNat off_b.toNat q_b.toNat p_b.toNat end_b.toNat)
    (hdi_b : di_b.toNat = 3 * dlen_b) (hdlen_b : dlen_b ≤ c.delayed_cap)
    (hdok_b : DelayedWatchesOk s_base.core sem_b.scratch.delayed dlen_b not_lit.toNat)
    (hdp_b : DelayedWatchesPairsOk sem_b.core sem_b.scratch.delayed 0 dlen_b not_lit.toNat)
    (hd0_b : c.delayed_cap = 0 → sem_b.scratch.delayed = s.scratch.delayed)
    (hte_b : te_b.toNat = sem_b.core.trail_end)
    (hun_b : un_b = sem_b.core.unassigned) (huf_b : uf_b = sem_b.core.unflushed)
    (hbr0 : brk_b = 0#64 → sem_b.core.oom = 0#64 ∧
      (isBeyond = false → sem_b.core.confl_type = s.core.confl_type))
    (hbr_cf : isBeyond = true → S13ConflEq s.core sem_b.core)
    (hbr1 : brk_b = 1#64 → isBeyond = false ∧ PropLitConfl F_cur ignore_ref sem_b.core ∧
      sem_b.core.oom = 0#64)
    (hbr_cases : if isBeyond then (brk_b = 0#64 ∨ brk_b = 2#64)
      else (brk_b = 0#64 ∨ brk_b = 1#64 ∨ brk_b = 2#64))
    (hmb : (FullMem c (fastPropMem s_disk sem_b) ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) mb)
    (searchOnly : Bool := false) :
    wp Γ Q X (s13CompactAndPostExpr J_out c.hdr c.pWstk c.pWvec c.pDelayed nl64 prop_v fuel1
      te_b un_b uf_b tk_b off_b p_b q_b end_b di_b brk_b searchOnly) mb := by
  unfold dimacsBound at hwc
  have ⟨te_mem, hs_disk_eq, htem_le, hpr_tem⟩ := hs_disk
  have hsd_len : s_disk.LengthsOk c := by
    rw [hs_disk_eq]
    exact ⟨{ hlen0.core_ok with
      trail_end_le := by
        have h1 := hpi_b.tr.1; have h2 := hpi_b.len.core_ok.trail_end_le
        rw [hpi_b.ag.get FullCoreState.cur_vars, hs_base] at h2; rw [hs_base] at h1
        dsimp only at h1 h2 ⊢; rw [← hcv_o]; omega
      propagated_le := hpr_tem }, hlen0.scratch_ok⟩
  have hnot_b : not_lit.toNat < 2 * sem_b.core.cur_vars := by
    rw [hpi_b.ag.get FullCoreState.cur_vars, hs_base]; exact hnot_lt
  have ⟨_, hwlen_le⟩ := hpi_b.end_lt_wcap hnot_b
  have hq_ge_b := hpi_b.sw.q_ge; have hq_le_b := hpi_b.sw.q_le_p
  have hp_le_b := hpi_b.sw.p_le_end
  have hnot_b_mv : not_lit.toNat < 2 * c.max_vars := by
    have := hpi_b.len.core_ok.cur_vars_le; omega
  have hnl64_1_idx : (nl64 + 1#64).toNat = 2 * not_lit.toNat + 1 := by
    rw [hnl64]; exact m7_bv64_shl1_add1_nat not_lit
  let s_pi_b : FullState :=
    { s_base with scratch := { s_base.scratch with delayed := sem_b.scratch.delayed } }
  have hscr_spi : S13Scr s s_pi_b := by
    unfold S13Scr at hsc_o ⊢; dsimp only [s_pi_b]; rw [hs_base]; dsimp only; rw [hsc_o]
  have hscr_b : S13Scr s sem_b := s13_scr_of_pi hpi_b.sc_eq hscr_spi
  unfold s13CompactAndPostExpr
  refine wp_loop_group (fun rem_c (pc_v, qc_v, ()) mc =>
    ∃ wstk_c : List (BitVec 32),
      rem_c = end_b.toNat - pc_v.toNat ∧ wstk_c.length = c.wcap ∧
      p_b.toNat ≤ pc_v.toNat ∧ pc_v.toNat ≤ end_b.toNat ∧
      qc_v.toNat = q_b.toNat + (pc_v.toNat - p_b.toNat) ∧
      (∀ k, off_b.toNat ≤ k → k < q_b.toNat → wstk_c[k]? = sem_b.core.wstk[k]?) ∧
      (∀ k < pc_v.toNat - p_b.toNat, wstk_c[q_b.toNat + k]? = sem_b.core.wstk[p_b.toNat + k]?) ∧
      (∀ k, pc_v.toNat ≤ k → k < end_b.toNat → wstk_c[k]? = sem_b.core.wstk[k]?) ∧
      (∀ k, (k < off_b.toNat ∨ end_b.toNat ≤ k) → wstk_c[k]? = sem_b.core.wstk[k]?) ∧
      (FullMem c (fastPropMem s_disk { sem_b with core :=
        { sem_b.core with wstk := wstk_c } }) ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) mc) ?_ ?_
  · rintro Jc rem_c ⟨pc_v, qc_v, ⟨⟩⟩ mc ih_c ⟨wstk_c, rfl, hwc_len, hp_pc, hpc_end,
        hqc_n, hpre_c, hsuf_c, hrem_c, hout_c, hmc⟩
    have hmem_c_len : (fastPropMem s_disk
        { sem_b with core := { sem_b.core with wstk := wstk_c } }).LengthsOk c :=
      fastPropMem_lengthsOk hsd_len
        (sem := { sem_b with core := { sem_b.core with wstk := wstk_c } })
        ⟨{ hpi_b.len.core_ok with wstk_len_arr := hwc_len }, hpi_b.len.scratch_ok⟩
        (by rw [hpi_b.ag.get FullCoreState.cur_vars, hs_base, hs_disk_eq]; exact hcv_o.symm)
        (by rw [hs_disk_eq]; dsimp only
            rw [hpi_b.ag.get FullCoreState.propagated, hs_base]; exact hpr_tem) rfl
    have hwc_mem : (fastPropMem s_disk
        { sem_b with core := { sem_b.core with wstk := wstk_c } }).core.wstk.length =
        c.wcap := by rw [fastPropMem_wstk]; exact hwc_len
    s13_hsplit
    · have hpc_lt : pc_v.toNat < end_b.toNat := hc
      have hpc_lt_w : pc_v.toNat < wstk_c.length := by rw [hwc_len]; omega
      have hqc_lt_w : qc_v.toNat < wstk_c.length := by rw [hwc_len]; omega
      have hpc1_n : (pc_v + 1#64).toNat = pc_v.toNat + 1 := m7_bv64_add1_toNat (by omega)
      have hqc1_n : (qc_v + 1#64).toNat = qc_v.toNat + 1 := m7_bv64_add1_toNat (by omega)
      let v_p := wstk_c[pc_v.toNat]'hpc_lt_w
      let wstk_c' := wstk_c.set qc_v.toNat v_p
      have hstep := propLit_loop2_step (wc := c.wcap) hq_ge_b hq_le_b hp_pc hpc_lt hpc_lt_w
        (by rw [← hqc_n]; exact hqc_lt_w) hpre_c hsuf_c hrem_c hout_c
      rw [← hqc_n] at hstep
      s13_hsteps
      exact ih_c _ (pc_v + 1#64, qc_v + 1#64, ()) m (by rw [hpc1_n]; omega)
        ⟨wstk_c', rfl, by simp [wstk_c', hwc_len], by rw [hpc1_n]; omega,
          by rw [hpc1_n]; omega, by rw [hqc1_n, hpc1_n]; omega,
          hstep.1, fun k hk => by rw [hpc1_n] at hk; exact hstep.2.1 k hk,
          fun k hk1 hk2 => by rw [hpc1_n] at hk1; exact hstep.2.2.1 k hk1 hk2,
          hstep.2.2.2, by
            simpa only [wstk_c', v_p, fastPropMem_with_wstk, fastPropMem_wstk] using hm⟩
    · have hpc_eq : pc_v = end_b := BitVec.eq_of_toNat_eq (by omega)
      rw [hpc_eq] at hqc_n hsuf_c
      s13_hsteps_nogrp
      refine wp_store_sep (c0_store_full_wvec
        (BitVec.setWidth 32 (qc_v - off_b)) ?_ hmc) ?_
      next =>
        dsimp only
        rw [show nl64 + 1 = nl64 + 1#64 from rfl, hnl64_1_idx, fastPropMem_wvec,
          hpi_b.len.core_ok.wvec_len]
        change 2 * not_lit.toNat + 1 < 4 * c.max_vars; omega
      intro m hm; dsimp only at hm
      rw [show nl64 + 1 = nl64 + 1#64 from rfl, hnl64_1_idx, fastPropMem_wvec] at hm
      replace hm : (FullMem c (fastPropMem s_disk { sem_b with core :=
        { sem_b.core with
          wstk := wstk_c
          wvec := sem_b.core.wvec.set (2 * not_lit.toNat + 1)
            ((qc_v - off_b).setWidth 32) } }) ⋆
        (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) m := by simpa only [fastPropMem] using hm
      refine wp_join_group (ts := []) (fun () mf => ∃ st_fin : FullState,
        st_fin.LengthsOk c ∧ FullWitnessInv c F0 F_cur st_fin.core ∧
        AgreesExcept propLitCoreMask s_base.core st_fin.core ∧
        FullTrailExt s_base.core st_fin.core ∧
        FullTrailRsnsPres s_base.core st_fin.core ∧
        FullArenaPermEq s_base.core st_fin.core ∧
        st_fin.core.oom = sem_b.core.oom ∧ st_fin.core.confl_type = sem_b.core.confl_type ∧
        st_fin.core.confl_ref = sem_b.core.confl_ref ∧
        st_fin.core.confl_lit0 = sem_b.core.confl_lit0 ∧
        st_fin.core.confl_lit1 = sem_b.core.confl_lit1 ∧
        st_fin.core.cur_vars = sem_b.core.cur_vars ∧ st_fin.core.vals = sem_b.core.vals ∧
        st_fin.core.trail_end = sem_b.core.trail_end ∧
        st_fin.core.unassigned = sem_b.core.unassigned ∧
        st_fin.core.unflushed = sem_b.core.unflushed ∧
        st_fin.core.arena_len = sem_b.core.arena_len ∧
        st_fin.core.cur_level = sem_b.core.cur_level ∧ st_fin.core.arena = sem_b.core.arena ∧
        S13Scr s st_fin ∧ (c.delayed_cap = 0 → st_fin.scratch.delayed = s.scratch.delayed) ∧
        DelayedWatchesOk s_base.core st_fin.scratch.delayed dlen_b not_lit.toNat ∧
        DelayedWatchesPairsOk st_fin.core st_fin.scratch.delayed 0 dlen_b not_lit.toNat ∧
        (∀ l < 2 * st_fin.core.cur_vars,
          WatchLargePairsOk { st_fin.core with oom := 0#64 } l
            (watchLargePairs st_fin.core.wstk (fullWatchOffCore st_fin.core l)
              (fullWatchSizeCore st_fin.core l))) ∧
        (FullMem c (fastPropMem s_disk st_fin) ⋆
          (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) mf) ?_ ?_
      · rintro _ ⟨⟩ mf ⟨st_fin, hlen_f, hwf_f, hag_f, htr_f, hrsns_f, hperm_f, hoom_f, hct_f,
            hcr_f, hc0_f, hc1_f, hcv_f, hvals_f, hte_f, hun_f, huf_f, halen_f, hcl_f, har_f,
            hscr_f, hd0_f, hdok_f, hdp_f, hwlp_f, hmf⟩
        exact s13_post_flush_wp hSlow hAddTicks hQ hJ_out hcfg hext1 hw2b1 hlen0 hpr_lt hs_base
          hfuel1 ⟨te_mem, hs_disk_eq, htem_le, hpr_tem⟩ htr_o hrsns_o hperm_o hag_o hcv_o hcl_o
          hprob_o halen_o hsc_o hfl_rem_dec hfuel_le hp1_prop hp_lt_o hpr_ge hpi_b.len
          (hpi_b.ag.get FullCoreState.cur_vars) hpi_b.tr hdense_b hte_b hun_b huf_b hbr0 hbr_cf hbr1
          hbr_cases hdi_b hdlen_b hnot_lt hdok_f hdp_f hwlp_f hlen_f hwf_f hag_f htr_f hrsns_f
          hperm_f hoom_f hct_f hcr_f hc0_f hc1_f hcv_f hvals_f hte_f hun_f huf_f halen_f hcl_f har_f
          hscr_f hd0_f hmf searchOnly
      · intro Jfn hJfn
        have hqc_v_eq : qc_v.toNat = q_b.toNat + (end_b.toNat - p_b.toNat) := hqc_n
        have hqc_le_end : qc_v.toNat ≤ end_b.toNat := by omega
        let wvec_f := sem_b.core.wvec.set (2 * not_lit.toNat + 1) ((qc_v - off_b).setWidth 32)
        let wu_f := sem_b.core.wusable + (end_b - qc_v)
        s13_hsplit
        · s13_hsteps
          refine wp_loop_group (fun rem_k (k_v, ()) mk => ∃ wstk_k : List (BitVec 32),
            rem_k = end_b.toNat - k_v.toNat ∧ wstk_k.length = c.wcap ∧
            qc_v.toNat ≤ k_v.toNat ∧ k_v.toNat ≤ end_b.toNat ∧
            (∀ i, (i < qc_v.toNat ∨ end_b.toNat ≤ i) → wstk_k[i]? = wstk_c[i]?) ∧
            (FullMem c (fastPropMem s_disk { sem_b with core :=
              { sem_b.core with wstk := wstk_k, wvec := wvec_f, wusable := wu_f } }) ⋆
              (m6ExtMem (m6ExtAddr c.hdr) ext1 ⋆ R)) mk) ?_ ?_
          · rintro Jk rem_k ⟨k_v, ⟨⟩⟩ mk ih_k ⟨wstk_k, rfl, hwk_len, hq_k, hk_end, hk_keep, hmk⟩
            have hmem_k_len : (fastPropMem s_disk { sem_b with core :=
                { sem_b.core with wstk := wstk_k, wvec := wvec_f, wusable := wu_f } }).LengthsOk
                c :=
              fastPropMem_lengthsOk hsd_len
                (sem := { sem_b with core :=
                  { sem_b.core with wstk := wstk_k, wvec := wvec_f, wusable := wu_f } })
                ⟨{ hpi_b.len.core_ok with
                    wvec_len := by simp only [wvec_f, List.length_set, hpi_b.len.core_ok.wvec_len]
                    wstk_len_arr := hwk_len }, hpi_b.len.scratch_ok⟩
                (by rw [hpi_b.ag.get FullCoreState.cur_vars, hs_base, hs_disk_eq]; exact hcv_o.symm)
                (by rw [hs_disk_eq]; dsimp only
                    rw [hpi_b.ag.get FullCoreState.propagated, hs_base]; exact hpr_tem) rfl
            have hwk_mem : (fastPropMem s_disk { sem_b with core :=
                { sem_b.core with wstk := wstk_k, wvec := wvec_f, wusable := wu_f }
                }).core.wstk.length = c.wcap := by rw [fastPropMem_wstk]; exact hwk_len
            s13_hsplit
            · have hk_lt : k_v.toNat < end_b.toNat := hc
              have hk_lt_w : k_v.toNat < wstk_k.length := by rw [hwk_len]; omega
              have hk1_n : (k_v + 1#64).toNat = k_v.toNat + 1 := m7_bv64_add1_toNat (by omega)
              refine wp_store_sep (c0_store_full_wstk 0xFFFFFFFF#32
                (by rw [hwk_mem]; exact Nat.lt_of_lt_of_eq hk_lt_w hwk_len) hmk) ?_
              intro m hm; clear hmk hwk_mem; s13_hsteps; dsimp only [Arg.val] at hm
              exact ih_k (end_b.toNat - (k_v + 1#64).toNat) (k_v + 1#64, ()) m (by omega)
                ⟨wstk_k.set k_v.toNat 0xFFFFFFFF#32, rfl, by rw [List.length_set, hwk_len],
                  by omega, by omega, propLit_loop3_step hq_k hk_lt hk_keep,
                  by simpa only [fastPropMem_with_wstk, fastPropMem_wstk] using hm⟩
            · s13_hsteps
              have hfin := s13_compact_finish_step (wu_f := wu_f) hpi_b hdense_b
                (by unfold dimacsBound; exact hwc) hnot_b hwk_len hqc_v_eq hpre_c hsuf_c
                hout_c hk_keep
              let st_fin_k : FullState :=
                { sem_b with core :=
                  { sem_b.core with wstk := wstk_k, wvec := wvec_f, wusable := wu_f } }
              have hdp_k := s13_compact_dwp (wu_f := wu_f) (wvec_f := wvec_f) hpi_b hnot_b
                hdok_b hdp_b
                (fun l hne => ⟨List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)⟩)
                (fun k hk => (hk_keep k (by
                  rcases hk with h | h; left; omega; right; exact h)).trans (hout_c k hk))
              exact hJfn () mk ⟨st_fin_k, hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1,
                hfin.2.2.2.2.1, hfin.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, hscr_b, hd0_b, hdok_b, hdp_k, hfin.2.2.2.2.2.2, hmk⟩
          · intro Jk hJk
            exact hJk _ (qc_v, ()) m ⟨wstk_c, rfl, hwc_len, Nat.le_refl _, hqc_le_end,
              fun _ _ => rfl,
              by simpa only [wvec_f, wu_f, fastPropMem_wusable, fastPropMem] using hm⟩
        · have hqc_eq_end : qc_v = end_b := BitVec.eq_of_toNat_eq (by omega)
          have hsub0 : end_b - qc_v = 0#64 := by rw [hqc_eq_end]; simp
          have hfin := s13_compact_finish_step
            (wu_f := sem_b.core.wusable + (end_b - qc_v)) hpi_b hdense_b
            (by unfold dimacsBound; exact hwc) hnot_b hwc_len hqc_v_eq hpre_c hsuf_c hout_c
            (fun _ _ => rfl)
          have hwu0 : sem_b.core.wusable + (end_b - qc_v) = sem_b.core.wusable := by
            rw [hsub0]; simp
          let st_fin_0 : FullState :=
            { sem_b with core := { sem_b.core with
              wstk := wstk_c, wvec := wvec_f, wusable := sem_b.core.wusable + (end_b - qc_v) } }
          have hdp_0 := s13_compact_dwp (wu_f := sem_b.core.wusable + (end_b - qc_v))
            (wvec_f := wvec_f) hpi_b hnot_b hdok_b hdp_b
            (fun l hne => ⟨List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)⟩) hout_c
          exact hJfn () m ⟨st_fin_0, hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1,
            hfin.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hscr_b, hd0_b, hdok_b, hdp_0, hfin.2.2.2.2.2.2,
            by simpa only [st_fin_0, wvec_f, hwu0] using hm⟩
  · intro Jc hJc
    s13_hsteps
    exact hJc _ (p_b, q_b, ()) mb ⟨sem_b.core.wstk, rfl, hpi_b.len.core_ok.wstk_len_arr,
      Nat.le_refl _, hp_le_b, by simp, fun _ _ _ => rfl, fun _ hk => absurd hk (by omega),
      fun _ _ _ => rfl, fun _ _ => rfl, hmb⟩

end LeanQbe.T.Examples.Kissat.Proof.PropSearch
