/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_collect
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_schedule
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clear_tier
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.TierHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_tier`
(`Proofs.Vivify.kissat_vivify_tier`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

private abbrev tLet {ts qs rs : List Ty} (op : OpCode ts qs) (args : Tup (Arg Val) ts)
    (k : Tup Val qs → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := ts, code := op, args := args } k

private theorem tier_zeroTr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pTr lim : BitVec 64} {tr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {after : Expr Val Cont rs}
    (hlim : lim.toNat ≤ tr0.length) (_htr_lt : tr0.length < 2 ^ 30)
    (hm : (array (t := i32) pTr tr0 ⋆ R) m)
    (hAfter : ∀ (tr : List (BitVec 32)) (m' : Mem 64),
      tr.length = tr0.length → (array (t := i32) pTr tr ⋆ R) m' →
      wp Γ Q X after m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun i =>
          tLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var i.1, Arg.var lim, ())
            fun cnd =>
          Expr.jnz (Arg.var cnd.1)
            (tLet (OpCode.mul i64) (Arg.var i.1, Arg.imm 4#64, ()) fun o =>
             tLet (OpCode.add i64) (Arg.var pTr, Arg.var o.1, ()) fun p =>
             @Expr.store Val Cont rs i32 (Arg.imm 0#32) (Arg.var p.1)
               (tLet (OpCode.add i64) (Arg.var i.1, Arg.imm 1#64, ()) fun ni =>
                Expr.jump Js.1 (Arg.var ni.1, ())))
            after) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.imm 0#64, ()))) m := by
  let Inv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (_, tr) ml =>
    tr.length = tr0.length ∧ (array (t := i32) pTr tr ⋆ R) ml
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
    (fun st => lim.toNat - st.1.toNat) Inv
    (fun _ hL => by
      sym =>
        fsteps_nogrp
        ftactic => exact hL (0#64, tr0) m ⟨rfl, hm⟩)
    (fun _ st ml ⟨htr_l, hml⟩ hL => by
      rcases st with ⟨i, tr⟩
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hi_lt : i.toNat < lim.toNat := by grind (instances := 0)
            have hi_tr : i.toNat < tr.length := by omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hL (i + 1#64, tr.set i.toNat 0#32) _ (by grind (instances := 0))
                  ⟨by simp [htr_l], by framecalc⟩
        · ftactic => exact hAfter tr ml htr_l hml)

private theorem tier_scanClause_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pAr pTr cr lim : BitVec 64} {sz : BitVec 32}
    {ar : List (BitVec 32)} {tr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Jret : Cont []}
    (hlim : lim.toNat ≤ tr0.length) (_htr_lt : tr0.length < 2 ^ 30)
    (har_bd : cr.toNat + 3 + sz.toNat ≤ ar.length) (_har_lt : ar.length < 2 ^ 30)
    (hm : (array (t := i32) pTr tr0 ⋆ array (t := i32) pAr ar ⋆ R) m)
    (hJret : ∀ (tr : List (BitVec 32)) (m' : Mem 64),
      tr.length = tr0.length →
      (array (t := i32) pTr tr ⋆ array (t := i32) pAr ar ⋆ R) m' →
      Jret () m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Ju => Blocks.cons (fun u =>
          tLet (OpCode.cmp CmpOp.ult i32 Ty.bool rfl) (Arg.var u.1, Arg.var sz, ())
            fun cnd =>
          Expr.jnz (Arg.var cnd.1)
            (tLet (OpCode.add i64) (Arg.var cr, Arg.imm 3#64, ()) fun a1 =>
             tLet (OpCode.zext 32 64) (Arg.var u.1, ()) fun u64 =>
             tLet (OpCode.add i64) (Arg.var a1.1, Arg.var u64.1, ()) fun idx =>
             tLet (OpCode.mul i64) (Arg.var idx.1, Arg.imm 4#64, ()) fun off =>
             tLet (OpCode.add i64) (Arg.var pAr, Arg.var off.1, ()) fun ptr =>
             Expr.load i32 (Arg.var ptr.1) fun lit =>
             Expr.group (sig := [[]])
               (fun _Jn => Blocks.cons (fun _ =>
                 tLet (OpCode.add i32) (Arg.var u.1, Arg.imm 1#32, ()) fun nu =>
                 Expr.jump Ju.1 (Arg.var nu.1, ())) Blocks.nil)
               (fun Jn =>
                 tLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64 =>
                 tLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                     (Arg.var l64.1, Arg.var lim, ()) fun clt =>
                 Expr.jnz (Arg.var clt.1)
                   (tLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64b =>
                    tLet (OpCode.mul i64) (Arg.var l64b.1, Arg.imm 4#64, ()) fun o1 =>
                    tLet (OpCode.add i64) (Arg.var pTr, Arg.var o1.1, ()) fun p1 =>
                    Expr.load i32 (Arg.var p1.1) fun cnt =>
                    tLet (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
                        (Arg.var cnt, Arg.imm 4294967295#32, ()) fun cmax =>
                    Expr.jnz (Arg.var cmax.1)
                      (tLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64c =>
                       tLet (OpCode.mul i64) (Arg.var l64c.1, Arg.imm 4#64, ()) fun o2 =>
                       tLet (OpCode.add i64) (Arg.var pTr, Arg.var o2.1, ()) fun p2 =>
                       tLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64d =>
                       tLet (OpCode.mul i64) (Arg.var l64d.1, Arg.imm 4#64, ()) fun o3 =>
                       tLet (OpCode.add i64) (Arg.var pTr, Arg.var o3.1, ()) fun p3 =>
                       Expr.load i32 (Arg.var p3.1) fun cur =>
                       tLet (OpCode.add i32) (Arg.var cur, Arg.imm 1#32, ()) fun nxt =>
                       @Expr.store Val Cont rs i32 (Arg.var nxt.1) (Arg.var p2.1)
                         (Expr.jump Jn.1 ()))
                      (Expr.jump Jn.1 ()))
                   (Expr.jump Jn.1 ())))
            (Expr.jump Jret ())) Blocks.nil)
        (fun Ju => Expr.jump Ju.1 (Arg.imm 0#32, ()))) m := by
  let Inv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun (_, tr) mk =>
    tr.length = tr0.length ∧ (array (t := i32) pTr tr ⋆ array (t := i32) pAr ar ⋆ R) mk
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
    (fun st => sz.toNat - st.1.toNat) Inv
    (fun _ hLu => by
      sym =>
        fsteps_nogrp
        ftactic => exact hLu (0#32, tr0) m ⟨rfl, hm⟩)
    (fun _ st mk ⟨htr_l, hmk⟩ hLu => by
      rcases st with ⟨u, tr⟩
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hu_lt : u.toNat < sz.toNat := by grind (instances := 0)
            have har_u : cr.toNat + 3 + u.toNat < ar.length := by omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [])
                  (fun () mn => ∃ trn, trn.length = tr0.length ∧
                    (array (t := i32) pTr trn ⋆ array (t := i32) pAr ar ⋆ R) mn)
                  (fun _ () mn ⟨trn, htrn_l, hmn⟩ => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hLu (u + 1#32, trn) mn (by grind (instances := 0)) ⟨htrn_l, hmn⟩)
                  (fun _ hJn => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hl_tr : (ar[cr.toNat + 3 + u.toNat]'har_u).toNat < tr.length := by
                            have : (ar[cr.toNat + 3 + u.toNat]'har_u).toNat < lim.toNat := by
                              grind (instances := 0)
                            omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ⟨tr.set (ar[cr.toNat + 3 + u.toNat]'har_u).toNat
                                  ((tr[(ar[cr.toNat + 3 + u.toNat]'har_u).toNat]'hl_tr) + 1#32),
                                by simp [htr_l], by framecalc⟩
                      · ftactic => exact ⟨tr, htr_l, hmk⟩
                      · ftactic => exact ⟨tr, htr_l, hmk⟩)
        · ftactic => exact hJret tr mk htr_l hmk)

private theorem tier_scanArena_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec)
    {F_cur : List (List Nat)} {hp lim : BitVec 64} {h : FullHdr}
    {ar tr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {after : Expr Val Cont rs}
    (hdb : DenseHdrBounds h) (har : ar.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hlim : lim.toNat ≤ tr0.length) (htr_lt : tr0.length < 2 ^ 30)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach tr0 ⋆ array (t := i32) h.arena ar ⋆ R) m)
    (hAfter : ∀ (tr : List (BitVec 32)) (m' : Mem 64),
      tr.length = tr0.length →
      (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach tr ⋆ array (t := i32) h.arena ar ⋆ R) m' →
      wp Γ Q X after m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun J2 => Blocks.cons (fun cr =>
          tLet (OpCode.add i64) (Arg.var hp, Arg.imm 48#64, ()) fun p =>
          Expr.load i64 (Arg.var p.1) fun alen =>
          tLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var cr.1, Arg.var alen, ())
            fun clt =>
          Expr.jnz (Arg.var clt.1)
            (tLet (OpCode.mul i64) (Arg.var cr.1, Arg.imm 4#64, ()) fun o1 =>
             tLet (OpCode.add i64) (Arg.var h.arena, Arg.var o1.1, ()) fun pa1 =>
             Expr.load i32 (Arg.var pa1.1) fun chdr =>
             tLet (OpCode.add i64) (Arg.var cr.1, Arg.imm 2#64, ()) fun cr2 =>
             tLet (OpCode.mul i64) (Arg.var cr2.1, Arg.imm 4#64, ()) fun o2 =>
             tLet (OpCode.add i64) (Arg.var h.arena, Arg.var o2.1, ()) fun pa2 =>
             Expr.load i32 (Arg.var pa2.1) fun sz =>
             tLet (OpCode.trunc 64 32) (Arg.var cr.1, ()) fun cr32 =>
             @Expr.call Val Cont rs "kissat_arena_next" [i64, i32] [i32]
               (Arg.var hp, Arg.var cr32.1, ()) fun nxt32 =>
             tLet (OpCode.zext 32 64) (Arg.var nxt32.1, ()) fun nxt =>
             Expr.group (sig := [[]])
               (fun _J3 => Blocks.cons (fun _ => Expr.jump J2.1 (Arg.var nxt.1, ())) Blocks.nil)
               (fun J3 =>
                 tLet (OpCode.and i32) (Arg.var chdr, Arg.imm 524288#32, ()) fun g =>
                 tLet (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
                     (Arg.var g.1, Arg.imm 0#32, ()) fun cg =>
                 Expr.jnz (Arg.var cg.1)
                   (tLet (OpCode.cmp CmpOp.uge i32 Ty.bool rfl)
                       (Arg.var sz, Arg.imm 3#32, ()) fun csz =>
                    Expr.jnz (Arg.var csz.1)
                      (Expr.group (sig := [[i32]])
                        (fun Ju => Blocks.cons (fun u =>
                          tLet (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
                              (Arg.var u.1, Arg.var sz, ()) fun cnd =>
                          Expr.jnz (Arg.var cnd.1)
                            (tLet (OpCode.add i64) (Arg.var cr.1, Arg.imm 3#64, ())
                               fun a1 =>
                             tLet (OpCode.zext 32 64) (Arg.var u.1, ()) fun u64 =>
                             tLet (OpCode.add i64) (Arg.var a1.1, Arg.var u64.1, ())
                               fun idx =>
                             tLet (OpCode.mul i64) (Arg.var idx.1, Arg.imm 4#64, ())
                               fun off =>
                             tLet (OpCode.add i64) (Arg.var h.arena, Arg.var off.1, ())
                               fun ptr =>
                             Expr.load i32 (Arg.var ptr.1) fun lit =>
                             Expr.group (sig := [[]])
                               (fun _Jn => Blocks.cons (fun _ =>
                                 tLet (OpCode.add i32) (Arg.var u.1, Arg.imm 1#32, ())
                                   fun nu =>
                                 Expr.jump Ju.1 (Arg.var nu.1, ())) Blocks.nil)
                               (fun Jn =>
                                 tLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64 =>
                                 tLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                                     (Arg.var l64.1, Arg.var lim, ()) fun clt2 =>
                                 Expr.jnz (Arg.var clt2.1)
                                   (tLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64b =>
                                    tLet (OpCode.mul i64) (Arg.var l64b.1,
                                        Arg.imm 4#64, ()) fun o1b =>
                                    tLet (OpCode.add i64) (Arg.var h.tarjan_reach,
                                        Arg.var o1b.1, ()) fun p1b =>
                                    Expr.load i32 (Arg.var p1b.1) fun cnt =>
                                    tLet (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
                                        (Arg.var cnt, Arg.imm 4294967295#32, ()) fun cmax =>
                                    Expr.jnz (Arg.var cmax.1)
                                      (tLet (OpCode.zext 32 64) (Arg.var lit, ())
                                          fun l64c =>
                                       tLet (OpCode.mul i64) (Arg.var l64c.1,
                                           Arg.imm 4#64, ()) fun o2b =>
                                       tLet (OpCode.add i64) (Arg.var h.tarjan_reach,
                                           Arg.var o2b.1, ()) fun p2b =>
                                       tLet (OpCode.zext 32 64) (Arg.var lit, ())
                                           fun l64d =>
                                       tLet (OpCode.mul i64) (Arg.var l64d.1,
                                           Arg.imm 4#64, ()) fun o3b =>
                                       tLet (OpCode.add i64) (Arg.var h.tarjan_reach,
                                           Arg.var o3b.1, ()) fun p3b =>
                                       Expr.load i32 (Arg.var p3b.1) fun cur =>
                                       tLet (OpCode.add i32) (Arg.var cur,
                                           Arg.imm 1#32, ()) fun nxtc =>
                                       @Expr.store Val Cont rs i32 (Arg.var nxtc.1) (Arg.var p2b.1)
                                         (Expr.jump Jn.1 ()))
                                      (Expr.jump Jn.1 ()))
                                   (Expr.jump Jn.1 ())))
                            (Expr.jump J3.1 ())) Blocks.nil)
                        (fun Ju => Expr.jump Ju.1 (Arg.imm 0#32, ())))
                      (Expr.jump J3.1 ()))
                   (Expr.jump J3.1 ())))
            after) Blocks.nil)
        (fun J2 => Expr.jump J2.1 (Arg.imm 0#64, ()))) m := by
  have hlen_le := hdb.arena_len_le
  have hcap_lt := hdb.arena_cap_lt
  unfold dimacsBound at hcap_lt
  let Inv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (pv, tr) ms =>
    (pv.toNat = h.arena_len.toNat ∨ pv.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) ∧
    tr.length = tr0.length ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach tr ⋆ array (t := i32) h.arena ar ⋆ R) ms
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
    (fun st => h.arena_len.toNat - st.1.toNat) Inv
    (fun _ hLs => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine hLs (0#64, tr0) m ⟨?_, rfl, hm⟩
          by_cases ha0 : h.arena_len.toNat = 0
          · exact Or.inl (by simp [ha0])
          · exact Or.inr (Dense.arenaClauseRefs_zero_mem ha (Nat.pos_of_ne_zero ha0)))
    (fun _ st ms ⟨hpv_in, htr_l, hms⟩ hLs => by
      rcases st with ⟨pv, tr⟩
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hpv_lt : pv.toNat < h.arena_len.toNat := by grind (instances := 0)
            have hpv_mem : pv.toNat ∈ arenaClauseRefs ar h.arena_len.toNat :=
              hpv_in.resolve_left (Nat.ne_of_lt hpv_lt)
            have hwf := ha.refs_wf pv.toNat hpv_mem
            have hpv_ar : pv.toNat < ar.length := by rw [har]; omega
            have hpv2_ar : pv.toNat + 2 < ar.length := by rw [har]; omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _
                  (hNext (hp, pv.truncate 32, ()) ms _ X
                    ⟨h, ar, array (t := i32) h.tarjan_reach tr ⋆ R,
                      ⟨hlen_le, har, by omega⟩, by framecalc using hms, ?_⟩)
                dsimp only [Arg.val]
                have hpv32 : (pv.truncate 32).toNat = pv.toNat := by grind (instances := 0)
                have hnxt_b := Dense.arenaNextOff_bounds (ar := ar)
                  (alen := h.arena_len.toNat) (cref := pv.toNat) hwf.1
                have hnxt_mem := Dense.arenaClauseRefs_next_mem ha hpv_mem
                let nxt64 := (BitVec.ofNat 32 (arenaNextOff ar h.arena_len.toNat
                  (pv.truncate 32).toNat)).setWidth 64
                have hnxt_eq : nxt64.toNat = arenaNextOff ar h.arena_len.toNat pv.toNat := by
                  dsimp only [nxt64]; rw [hpv32]; grind (instances := 0)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [])
                      (fun () mj => ∃ tr2, tr2.length = tr0.length ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach tr2 ⋆
                          array (t := i32) h.arena ar ⋆ R) mj)
                      (fun _ () mj ⟨tr2, htr2_l, hmj⟩ => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine hLs (nxt64, tr2) mj (by grind (instances := 0)) ⟨?_, htr2_l, hmj⟩
                            rcases hnxt_mem with hd | hm'
                            · exact Or.inl (hnxt_eq.trans hd)
                            · exact Or.inr (hnxt_eq ▸ hm'))
                      (fun _ hJ3 => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsz_eq : (ar[pv.toNat + 2]'hpv2_ar).toNat =
                                  arenaClauseSize ar pv.toNat := by
                                unfold arenaClauseSize
                                rw [List.getElem?_eq_getElem hpv2_ar, Option.getD_some]
                              have hbd_cl : pv.toNat + 3 +
                                  (ar[pv.toNat + 2]'hpv2_ar).toNat ≤ ar.length := by
                                have := hwf.2.2.1; have := hwf.2.2.2.1; omega
                              refine tier_scanClause_wp (tr0 := tr) (R := Eq (h.At hp) ⋆ R)
                                (by rw [htr_l]; exact hlim) (by rw [htr_l]; exact htr_lt)
                                hbd_cl (by rw [har]; omega) (by framecalc using hms)
                                (fun tr' m' htr' hm' => ?_)
                              exact hJ3 () m' ⟨tr', htr'.trans htr_l, by framecalc using hm'⟩
                          · ftactic => exact ⟨tr, htr_l, hms⟩
                          · ftactic => exact ⟨tr, htr_l, hms⟩)
        · ftactic => exact hAfter tr ms htr_l hms)

private theorem tier_doSort_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSortSift : Γ.Has "kissat_vivify_sort_sift" vivSortSiftSpec)
    (hSortSched : Γ.Has "kissat_vivify_sort_schedule" vivSortScheduleSpec)
    {F0 : CNF Nat} {hp tier_mode bn : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {after : Expr Val Cont rs}
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (hAfter : ∀ (vs' : ArrVals) (m' : Mem 64),
      VivTierInv F0 hp h0 vs0 ext0 bn ext h vs' →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X after m') :
    wp Γ Q X
      (Expr.group (sig := [[.bool]])
        (fun _Js => Blocks.cons (fun b =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => after) Blocks.nil)
            (fun Jafter =>
              Expr.jnz (Arg.var b.1)
                (Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ => Expr.jump Jafter.1 ()) Blocks.nil)
                  (fun Jexit =>
                    Expr.group (sig := [[]])
                      (fun _ => Blocks.cons (fun _ =>
                        Expr.group (sig := [[]])
                          (fun _ => Blocks.cons (fun _ => Expr.jump Jexit.1 ()) Blocks.nil)
                          (fun Jexit2 =>
                            Expr.group (sig := [[]])
                              (fun _ => Blocks.cons (fun _ =>
                                @Expr.call Val Cont rs "kissat_vivify_sort_schedule"
                                  [i64, i64] [] (Arg.var hp, Arg.var bn, ())
                                  fun _ => Expr.jump Jexit2.1 ()) Blocks.nil)
                              (fun Jsched =>
                                tLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                                  (Arg.var tier_mode, Arg.imm 0#64, ()) fun ctm =>
                                Expr.jnz (Arg.var ctm.1)
                                  (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 928#64, ()) fun p =>
                                   Expr.load i64 (Arg.var p.1) fun scap =>
                                   tLet (OpCode.sext 32 64) (Arg.imm 1#32, ()) fun sh =>
                                   tLet (OpCode.lshr i64) (Arg.var scap, Arg.var sh.1, ()) fun hf =>
                                   tLet (OpCode.cmp CmpOp.ule i64 Ty.bool rfl)
                                     (Arg.var bn, Arg.var hf.1, ()) fun cbn =>
                                   Expr.jnz (Arg.var cbn.1)
                                     (@Expr.call Val Cont rs "kissat_vivify_sort_sift"
                                       [i64, i64, i64] []
                                       (Arg.var hp, Arg.var bn, Arg.imm 2#64, ())
                                       fun _ => Expr.jump Jexit2.1 ())
                                     (Expr.jump Jsched.1 ()))
                                  (Expr.jump Jsched.1 ())))) Blocks.nil)
                      (fun Jelse =>
                        tLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                          (Arg.var tier_mode, Arg.imm 0#64, ()) fun ctm =>
                        Expr.jnz (Arg.var ctm.1)
                          (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 440#64, ()) fun p =>
                           Expr.load i64 (Arg.var p.1) fun rcap =>
                           tLet (OpCode.udiv 64) (Arg.var rcap, Arg.imm 3#64, ()) fun th =>
                           tLet (OpCode.cmp CmpOp.ule i64 Ty.bool rfl)
                             (Arg.var bn, Arg.var th.1, ()) fun cbn =>
                           Expr.jnz (Arg.var cbn.1)
                             (@Expr.call Val Cont rs "kissat_vivify_sort_sift"
                               [i64, i64, i64] []
                               (Arg.var hp, Arg.var bn, Arg.imm 1#64, ())
                               fun _ => Expr.jump Jexit.1 ())
                             (Expr.jump Jelse.1 ()))
                          (Expr.jump Jelse.1 ()))))
                (Expr.jump Jafter.1 ()))) Blocks.nil)
        (fun Js =>
          tLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
            (Arg.var tier_mode, Arg.imm 0#64, ()) fun ctm =>
          Expr.jnz (Arg.var ctm.1)
            (Expr.jump Js.1 (Arg.imm true, ()))
            (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 488#64, ()) fun p1 =>
             Expr.load i64 (Arg.var p1.1) fun ni =>
             tLet (OpCode.udiv 64) (Arg.var ni, Arg.imm 10#64, ()) fun q =>
             tLet (OpCode.add i64) (Arg.var hp, Arg.imm 496#64, ()) fun p2 =>
             Expr.load i64 (Arg.var p2.1) fun nr =>
             tLet (OpCode.cmp CmpOp.ule i64 Ty.bool rfl) (Arg.var q.1, Arg.var nr, ()) fun c =>
             Expr.jnz (Arg.var c.1)
               (Expr.jump Js.1 (Arg.imm true, ()))
               (Expr.jump Js.1 (Arg.imm false, ()))))) m := by
  let Inv : ArrVals → Mem 64 → Prop := fun vs' mk =>
    VivTierInv F0 hp h0 vs0 ext0 bn ext h vs' ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs' ⋆ R) mk
  refine wp_join_state_pure (α := Bool) (fun b => (b, ())) (fun _ => True) ?_ ?_
  · intro _ b _
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state0 Inv ?_ ?_
    · intro _ vs' mk ⟨hinv', hm'⟩
      rw [Blocks.get_here]
      exact hAfter vs' mk hinv' hm'
    · intro _ hJafter
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_state0 Inv ?_ ?_
            · intro _ vs' mk ⟨hinv', hm'⟩
              rw [Blocks.get_here]; dsimp only
              exact hJafter vs' mk ⟨hinv', hm'⟩
            · intro _ hJexit
              refine wp_join_state0 Inv ?_ ?_
              · intro _ vs' mk ⟨hinv', hm'⟩
                rw [Blocks.get_here]; dsimp only
                refine wp_join_state0 Inv ?_ ?_
                · intro _ vs'' mk' ⟨hinv'', hm''⟩
                  rw [Blocks.get_here]
                  exact hJexit vs'' mk' ⟨hinv'', hm''⟩
                · intro _ hJexit2
                  refine wp_join_state0 Inv ?_ ?_
                  · intro _ vs'' mk' ⟨hinv'', hm''⟩
                    rw [Blocks.get_here]; dsimp only
                    refine viv_tier_sortSched_call hSortSched hinv'' hm'' _ ?_
                    intro vs3 m3 hinv3 hm3
                    sym =>
                      fsteps_nogrp
                      ftactic => exact hJexit2 vs3 m3 ⟨hinv3, hm3⟩
                  · intro _ hJsched
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hle2 : 2 * bn.toNat ≤ h.scratch_cap.toNat := by
                            have hs1 : (h.scratch_cap >>>
                                BitVec.signExtend 64 1#32).toNat =
                                h.scratch_cap.toNat / 2 := by grind (instances := 0)
                            have hbn_le : bn.toNat ≤
                                (h.scratch_cap >>> BitVec.signExtend 64 1#32).toNat := by
                              grind (instances := 0)
                            omega
                          refine viv_tier_sortSift_call hSortSift hinv'
                            (Or.inr ⟨rfl, hle2⟩) hm' _ ?_
                          intro vs3 m3 hinv3 hm3
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hJexit2 vs3 m3 ⟨hinv3, hm3⟩
                      · ftactic => exact hJsched vs' mk ⟨hinv', hm'⟩
                      · ftactic => exact hJsched vs' mk ⟨hinv', hm'⟩
              · intro _ hJelse
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hle3 : 3 * bn.toNat ≤ h.red_cap.toNat := by
                        have hs3 : (h.red_cap / 3#64).toNat = h.red_cap.toNat / 3 := by
                          grind (instances := 0)
                        have hbn_le : bn.toNat ≤ (h.red_cap / 3#64).toNat := by
                          grind (instances := 0)
                        omega
                      refine viv_tier_sortSift_call hSortSift hinv
                        (Or.inl ⟨rfl, hle3⟩) hm _ ?_
                      intro vs'' m'' hinv'' hm''
                      sym =>
                        fsteps_nogrp
                        ftactic => exact hJexit vs'' m'' ⟨hinv'', hm''⟩
                  · ftactic => exact hJelse vs m ⟨hinv, hm⟩
                  · ftactic => exact hJelse vs m ⟨hinv, hm⟩
        · ftactic => exact hJafter vs m ⟨hinv, hm⟩
  · intro _ hJs
    sym =>
      fsteps_nogrp
      all_goals ftactic => exact trivial

private theorem tier_clauseLoop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec)
    (hClause : Γ.Has "kissat_vivify_clause" vivClauseSpec)
    (hProp : Γ.Has "kissat_search_propagate" vivSearchPropSpec)
    {F0 : CNF Nat} {hp bn budget tick_lim pRR : BitVec 64} {h0 hStart : FullHdr}
    {vsStart : ArrVals} {extStart : List (BitVec 64)}
    {vs0 : ArrVals} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {Jret : Cont [i64, i64, i64]}
    (hpRR : pRR = h0.red_refs)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn extStart hStart vsStart)
    (hm : (Eq (hStart.At hp) ⋆ array64 (hp - 2304#64) extStart ⋆
      ArrSet hStart vivFullArrs vsStart ⋆ R) m)
    (hJret : ∀ (rem' res' bi' : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr)
      (vs' : ArrVals) (m' : Mem 64),
      VivTierInv F0 hp h0 vs0 ext0 bn ext' h' vs' →
      (res' = 1#64 ∨ res' = 20#64) → (res' = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Jret (rem', res', bi', ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun J6 => Blocks.cons (fun p =>
          tLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p.2.1, Arg.var bn, ())
            fun c0 =>
          Expr.jnz (Arg.var c0.1)
            (tLet (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var p.1, Arg.imm 0#64, ())
              fun c1 =>
             Expr.jnz (Arg.var c1.1)
               (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 760#64, ()) fun po =>
                Expr.load i64 (Arg.var po.1) fun oom =>
                tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var oom, Arg.imm 0#64, ())
                  fun c2 =>
                Expr.jnz (Arg.var c2.1)
                  (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 168#64, ()) fun pf =>
                   Expr.load i64 (Arg.var pf.1) fun fl =>
                   tLet (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var fl, Arg.imm 0#64, ())
                     fun c3 =>
                   Expr.jnz (Arg.var c3.1)
                     (@Expr.call Val Cont rs "kissat_get_watermark" [i64, i64] [i64]
                       (Arg.var hp, Arg.imm 5#64, ()) fun wm =>
                      tLet (OpCode.cmp CmpOp.ule i64 Ty.bool rfl)
                        (Arg.var wm.1, Arg.var tick_lim, ()) fun c4 =>
                      Expr.jnz (Arg.var c4.1)
                        (tLet (OpCode.sub i64) (Arg.var bn, Arg.imm 1#64, ()) fun s1 =>
                         tLet (OpCode.sub i64) (Arg.var s1.1, Arg.var p.2.1, ()) fun s2 =>
                         tLet (OpCode.mul i64) (Arg.var s2.1, Arg.imm 4#64, ()) fun o =>
                         tLet (OpCode.add i64) (Arg.var pRR, Arg.var o.1, ()) fun pa =>
                         Expr.load i32 (Arg.var pa.1) fun cr =>
                         tLet (OpCode.sub i64) (Arg.var p.1, Arg.imm 1#64, ()) fun rem1 =>
                         @Expr.call Val Cont rs "kissat_vivify_clause" [i64, i32] [i64]
                           (Arg.var hp, Arg.var cr, ()) fun vc =>
                         tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                           (Arg.var vc.1, Arg.imm 20#64, ()) fun c20 =>
                         Expr.jnz (Arg.var c20.1)
                           (Expr.jump Jret (Arg.var rem1.1, Arg.imm 20#64, Arg.var p.2.1, ()))
                           (tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                              (Arg.var vc.1, Arg.imm 2#64, ()) fun c2b =>
                            Expr.jnz (Arg.var c2b.1)
                              (Expr.jump Jret (Arg.var rem1.1, Arg.imm 1#64, Arg.var p.2.1, ()))
                              (Expr.group (sig := [[]])
                                (fun _ => Blocks.cons (fun _ =>
                                  tLet (OpCode.add i64) (Arg.var p.2.1, Arg.imm 1#64, ())
                                    fun nbi =>
                                  Expr.jump J6.1 (Arg.var rem1.1, Arg.var nbi.1, ())) Blocks.nil)
                                (fun J7 =>
                                  tLet (OpCode.add i64) (Arg.var hp, Arg.imm 160#64, ()) fun pl =>
                                  Expr.load i64 (Arg.var pl.1) fun cl =>
                                  tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                    (Arg.var cl, Arg.imm 0#64, ()) fun ccl =>
                                  Expr.jnz (Arg.var ccl.1)
                                    (@Expr.call Val Cont rs "kissat_search_propagate" [i64] [i64]
                                      (Arg.var hp, ()) fun pr =>
                                     tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                       (Arg.var pr.1, Arg.imm 1#64, ()) fun cpr =>
                                     Expr.jnz (Arg.var cpr.1)
                                       (Expr.jump Jret
                                         (Arg.var rem1.1, Arg.imm 20#64, Arg.var p.2.1, ()))
                                       (Expr.jump J7.1 ()))
                                    (Expr.jump J7.1 ())))))
                        (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ())))
                     (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ())))
                  (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ())))
               (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ())))
            (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ()))) Blocks.nil)
        (fun J6 => Expr.jump J6.1 (Arg.var budget, Arg.imm 0#64, ()))) m := by
  let St := BitVec 64 × BitVec 64 × List (BitVec 64) × FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun st ml =>
    VivTierInv F0 hp h0 vs0 ext0 bn st.2.2.1 st.2.2.2.1 st.2.2.2.2 ∧
      (Eq (st.2.2.2.1.At hp) ⋆ array64 (hp - 2304#64) st.2.2.1 ⋆
        ArrSet st.2.2.2.1 vivFullArrs st.2.2.2.2 ⋆ R) ml
  refine wp_while_state (ts := [i64, i64]) (α := St)
    (fun st => (st.1, st.2.1, ())) (fun st => bn.toNat - st.2.1.toNat) Inv ?_ ?_
  · intro _ hL
    sym =>
      fsteps_nogrp
      ftactic => exact hL (budget, 0#64, extStart, hStart, vsStart) m ⟨hinv, hm⟩
  · intro _ ⟨rem, bi, ext1, h1, vs1⟩ m1 ⟨hinv1, hm1⟩ hL
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbi_nat : bi.toNat < bn.toNat := by grind (instances := 0)
          have hrc_lt : h1.red_cap.toNat < 2 * dimacsBound := hinv1.cap.red_cap_lt
          unfold dimacsBound at hrc_lt
          have hbn_le : bn.toNat ≤ h1.red_cap.toNat := hinv1.bn_le
          have hbi1_lt : bi.toNat + 1 < 2 ^ 64 := by omega
          refine viv_tier_getWm_call hGetWm hinv1 hm1 _ ?_
          intro wm ext2 m2 hinv2 hm2
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hrr_eq : h1.red_refs = pRR :=
                  (congrArg FullHdrCfg.red_refs hinv2.cfg).trans hpRR.symm
                have hrr_len : vs1.red_refs.length = h1.red_cap.toNat := by
                  have := hinv2.lens .red_refs (by decide)
                  dsimp only [ArrVals.get, expectedArrLen] at this
                  exact this
                have hidx_lt :
                    (bn - 1#64 - bi).toNat < vs1.red_refs.length := by
                  grind (instances := 0)
                have hm2_rr := viv_carve_x (sub := [.red_refs]) (by decide)
                  vivFullArrs_nodup (by decide) hm2
                simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm2_rr
                rw [hrr_eq] at hm2_rr
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hm2_rr
                    have hcr_idx : bn.toNat - (bi.toNat + 1) < bn.toNat := by omega
                    have hidx2 : bn.toNat - (bi.toNat + 1) < vs1.red_refs.length := by omega
                    have hcr_mem :
                        (vs1.red_refs[bn.toNat - (bi.toNat + 1)]'hidx2).toNat ∈
                          arenaClauseRefs vs1.arena h1.arena_len.toNat := by
                      have hmem := hinv2.rr_in (bn.toNat - (bi.toNat + 1)) hcr_idx
                      rwa [List.getElem?_eq_getElem hidx2, Option.getD_some] at hmem
                    refine viv_tier_clause_call hClause hinv2 hdw0
                      (by grind (instances := 0) : h1.oom = 0#64) hcr_mem hm2 _ ?_
                    intro vc ext3 h3 vs3 m3 hinv3 hvc huns3 hm3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hJret (rem - 1#64) 20#64 bi ext3 h3 vs3 m3 hinv3
                            (Or.inr rfl)
                            (fun _ => huns3 (by grind (instances := 0))) hm3
                      · ftactic =>
                          exact hJret (rem - 1#64) 1#64 bi ext3 h3 vs3 m3 hinv3
                            (Or.inl rfl) (fun h => by cases h) hm3
                      · ftactic =>
                          let St7 := List (BitVec 64) × FullHdr × ArrVals
                          let Inv7 : St7 → Mem 64 → Prop := fun (ext4, h4, vs4) m4 =>
                            VivTierInv F0 hp h0 vs0 ext0 bn ext4 h4 vs4 ∧
                              (Eq (h4.At hp) ⋆ array64 (hp - 2304#64) ext4 ⋆
                                ArrSet h4 vivFullArrs vs4 ⋆ R) m4
                          refine wp_join_state0 (α := St7) Inv7 ?_ ?_
                          · intro _ (ext4, h4, vs4) m4 ⟨hinv4, hm4⟩
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hL (rem - 1#64, bi + 1#64, ext4, h4, vs4) m4
                                  (by grind (instances := 0)) ⟨hinv4, hm4⟩
                          · intro _ hJ7
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine viv_tier_prop_call hProp hinv3 hdw0 hm3 _ ?_
                                  intro pr ext4 h4 vs4 m4 hinv4 hpr_u hm4
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hJret (rem - 1#64) 20#64 bi ext4 h4 vs4 m4 hinv4
                                          (Or.inr rfl)
                                          (fun _ => hpr_u (by grind (instances := 0))
                                            (by grind (instances := 0))) hm4
                                    · ftactic => exact hJ7 (ext4, h4, vs4) m4 ⟨hinv4, hm4⟩
                              · ftactic => exact hJ7 (ext3, h3, vs3) m3 ⟨hinv3, hm3⟩
            · ftactic =>
                exact hJret rem 1#64 bi ext2 h1 vs1 m2 hinv2 (Or.inl rfl)
                  (fun h => by cases h) hm2
      · ftactic =>
          exact hJret rem 1#64 bi ext1 h1 vs1 m1 hinv1 (Or.inl rfl) (fun h => by cases h) hm1
      · ftactic =>
          exact hJret rem 1#64 bi ext1 h1 vs1 m1 hinv1 (Or.inl rfl) (fun h => by cases h) hm1
      · ftactic =>
          exact hJret rem 1#64 bi ext1 h1 vs1 m1 hinv1 (Or.inl rfl) (fun h => by cases h) hm1
      · ftactic =>
          exact hJret rem 1#64 bi ext1 h1 vs1 m1 hinv1 (Or.inl rfl) (fun h => by cases h) hm1

/-- WP soundness proof for `kissat_vivify_tier` against `vivifyTierSpec`. -/
public theorem kissat_vivify_tier_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hCollect : Γ.Has "kissat_vivify_collect" vivCollectSpec)
    (hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec)
    (hSortSift : Γ.Has "kissat_vivify_sort_sift" vivSortSiftSpec)
    (hSortSched : Γ.Has "kissat_vivify_sort_schedule" vivSortScheduleSpec)
    (hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec)
    (hClause : Γ.Has "kissat_vivify_clause" vivClauseSpec)
    (hProp : Γ.Has "kissat_search_propagate" vivSearchPropSpec)
    (hClear : Γ.Has "kissat_vivify_clear_tier" vivClearTierSpec) :
    ∀ a m Q X, vivifyTierSpec a m Q X →
      Func.wp Γ kissat_vivify_tier_body a m Q X := by
  rintro ⟨hp, tier_mode, budget, tick_lim, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hdb, hcb, hlen, hw, hnd, hdw0, hlm, hmrk, hdm, hm, hQ⟩
  unfold Func.wp kissat_vivify_tier_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 1#64 ext h vs m rfl hm6 (vivM6Rel_refl ext) hdb hlen ⟨F_cur, hw⟩ hnd hlm hmrk
          hdm id rfl (fun hb => absurd ‹_› hb) (Nat.le_refl _) rfl rfl rfl rfl rfl id
          (fun _ _ => rfl) (Or.inl rfl) (fun h20 => by cases h20) hm
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun () m1 => ∃ h1 vs1,
            h.CfgEq h1 ∧ DenseHdrBounds h1 ∧ VivCapBounds h1 ∧ ArrLensOk h1 vivFullArrs vs1 ∧
            CoreWitnessInv F0 F_cur h1 vs1 ∧ ArenaVarsNodup h1.arena_len.toNat vs1.arena ∧
            VivLitMarksClear h1.max_vars.toNat vs1.lit_mark ∧
            VivMrkZero h1.max_vars.toNat vs1.mark ∧ h1.dense_mode = 0#64 ∧
            h1.cur_level = 0#64 ∧ h1.probing = h.probing ∧ h1.fuel = h.fuel ∧
            h1.arena_len = h.arena_len ∧ h1.tmp_len = h.tmp_len ∧
            h1.min_clr_len = h.min_clr_len ∧ h1.extend_len = h.extend_len ∧
            (DenseWatchLargeOk h vs → DenseWatchLargeOk h1 vs1) ∧
            vs1.arena = vs.arena ∧ (∀ a, a ∉ vivFullArrs → vs1 a = vs a) ∧
            (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h1 vivFullArrs vs1 ⋆ R) m1)
          (fun _ () m1 ⟨h1, vs1, hcfg1, hdb1, hcb1, hlen1, hw1, hnd1, hlm1, hmrk1, hdm1, hcl1,
              _hpr1, hfl1, hal1, htl1, hmcl1, hext1, hdw1, har1, hun1, hm1⟩ => by
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m1p hm1p
                clear hm1
                let h2 := h1.set_probing 1#64
                have hcfg12 : h1.CfgEq h2 := by cases h1; rfl
                have hmv2 : h2.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hcfg12
                have hac2 : h2.arena_cap = h1.arena_cap := congrArg FullHdrCfg.arena_cap hcfg12
                have hwc2 : h2.wcap = h1.wcap := congrArg FullHdrCfg.wcap hcfg12
                have hcv2 : h2.cur_vars = h1.cur_vars := by cases h1; rfl
                have hal2 : h2.arena_len = h1.arena_len := by cases h1; rfl
                have hwl2 : h2.wlen = h1.wlen := by cases h1; rfl
                have hte2 : h2.trail_end = h1.trail_end := by cases h1; rfl
                have hpr2 : h2.propagated = h1.propagated := by cases h1; rfl
                have hdm2 : h2.dense_mode = h1.dense_mode := by cases h1; rfl
                have hcl2 : h2.cur_level = h1.cur_level := by cases h1; rfl
                have hinc2 : h2.inconsistent = h1.inconsistent := by cases h1; rfl
                have hfl2 : h2.fuel = h1.fuel := by cases h1; rfl
                have hdb2 : DenseHdrBounds h2 :=
                  { max_vars_lt := by rw [hmv2]; exact hdb1.max_vars_lt
                    arena_cap_lt := by rw [hac2]; exact hdb1.arena_cap_lt
                    wcap_lt := by rw [hwc2]; exact hdb1.wcap_lt
                    cur_vars_le := by rw [hcv2, hmv2]; exact hdb1.cur_vars_le
                    arena_len_le := by rw [hal2, hac2]; exact hdb1.arena_len_le
                    wlen_le := by rw [hwl2, hwc2]; exact hdb1.wlen_le
                    trail_end_le := by rw [hte2, hcv2]; exact hdb1.trail_end_le
                    propagated_le := by rw [hpr2, hte2]; exact hdb1.propagated_le }
                have hcb2 := viv_capBounds_of_cfgEq hcfg12 hcb1
                have hlen2 := viv_arrLensOk_of_cfgEq hcfg12 hlen1
                have hw2 : CoreWitnessInv F0 F_cur h2 vs1 :=
                  { ext_sound := by rw [hcv2]; exact hw1.ext_sound
                    inconsistent_sound := by rw [hinc2]; exact hw1.inconsistent_sound
                    arena := by rw [hcv2, hal2]; exact hw1.arena
                    watches := by rw [hcv2, hal2, hwl2, hdm2]; exact hw1.watches
                    cur_level_le := by rw [hcl2, hte2]; exact hw1.cur_level_le
                    trail_lits_lt := by rw [hte2, hcv2]; exact hw1.trail_lits_lt
                    trail_vars_nodup := by rw [hte2]; exact hw1.trail_vars_nodup
                    vals_domain := by rw [hcv2]; exact hw1.vals_domain
                    vals_true_iff := by rw [hcv2, hte2]; exact hw1.vals_true_iff
                    vals_false_iff := by rw [hcv2, hte2]; exact hw1.vals_false_iff
                    lvl_le := by rw [hte2, hcl2]; exact hw1.lvl_le
                    dec_earliest := by rw [hte2]; exact hw1.dec_earliest
                    levels_inhabited := by rw [hcl2, hte2]; exact hw1.levels_inhabited
                    level0_sound := by rw [hte2]; exact hw1.level0_sound
                    trail_pos_inv := by rw [hte2]; exact hw1.trail_pos_inv
                    level0_rsn_none := by rw [hte2]; exact hw1.level0_rsn_none
                    frame_trail_lt := by rw [hcl2, hte2]; exact hw1.frame_trail_lt
                    frame_trail_mono := by rw [hcl2]; exact hw1.frame_trail_mono
                    frame_trail_before_lt := by rw [hcl2]; exact hw1.frame_trail_before_lt
                    reason_inv := by rw [hte2, hcv2, hal2]; exact hw1.reason_inv
                    reason_lit_mem := by rw [hte2]; exact hw1.reason_lit_mem
                    srch_ok := by rw [hal2]; exact hw1.srch_ok }
                have hm1p' : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                    ArrSet h2 vivFullArrs vs1 ⋆ R) m1p := by
                  rw [← ArrSet.congr_hdr hcfg12]
                  framecalc using hm1p
                clear hm1p
                refine viv_tier_collect_call hCollect hdb2 hcb2 hlen2 hw2
                  (by rw [hal2]; exact hnd1) hm1p' _ ?_
                intro bn ar2 rr2 m2 hbn har2 hrr2 ha2 hnd2 hvp2 hrr_in2 hm2
                have hinv2 := viv_tier_of_collect (FullHdr.CfgEq.trans hcfg1 hcfg12) hm6
                  hdb2 hcb2 hlen2 hw2 (by rw [hmv2]; exact hlm1) (by rw [hmv2]; exact hmrk1)
                  (hdm2.trans hdm1) (by rw [hfl2, hfl1]; exact Nat.le_refl _)
                  (by show h1.tmp_len = h.tmp_len; exact htl1)
                  (by show h1.min_clr_len = h.min_clr_len; exact hmcl1)
                  (by show h1.extend_len = h.extend_len; exact hext1)
                  (hal2.trans hal1) (by rw [hal2, hal1, har1]) hdw1
                  hun1 hbn har2 hrr2 ha2 hnd2 hvp2 hrr_in2
                have hprob2 : h2.set_probing 1#64 = h2 := by cases h1; rfl
                rw [hprob2] at hinv2
                let vs2 := { vs1 with arena := ar2, red_refs := rr2 }
                have hm2c := viv_carve_x (sub := [.tarjan_reach, .arena]) (by decide)
                  vivFullArrs_nodup (by decide) hm2
                clear hm2
                simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm2c
                have hmv2_lt := hdb2.max_vars_lt
                unfold dimacsBound at hmv2_lt
                have hcv2_le := hdb2.cur_vars_le
                have htr2_len : vs2.tarjan_reach.length = 2 * h2.max_vars.toNat := by
                  have := hinv2.lens .tarjan_reach (by decide)
                  dsimp only [ArrVals.get, expectedArrLen] at this
                  exact this
                have hnl_eq : (h2.cur_vars <<< BitVec.signExtend 64 1#32).toNat =
                    2 * h2.cur_vars.toNat := by grind (instances := 0)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine tier_zeroTr_wp (lim := h2.cur_vars <<< BitVec.signExtend 64 1#32)
                      (tr0 := vs2.tarjan_reach)
                      (R := Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar2 ⋆
                        array64 (hp - 2304#64) ext ⋆
                        ArrSet h2 (vivFullArrs.filter (· ∉ [.tarjan_reach, .arena])) vs2 ⋆ R)
                      (by rw [hnl_eq, htr2_len]; omega)
                      (by rw [htr2_len]; omega) (by framecalc using hm2c)
                      (fun tr3 m3 htr3 hm3 => ?_)
                    clear hm2c
                    refine tier_scanArena_wp (h := h2) hNext hdb2 har2 ha2
                      (lim := h2.cur_vars <<< BitVec.signExtend 64 1#32)
                      (R := array64 (hp - 2304#64) ext ⋆
                        ArrSet h2 (vivFullArrs.filter (· ∉ [.tarjan_reach, .arena])) vs2 ⋆ R)
                      (by rw [hnl_eq, htr3, htr2_len]; omega)
                      (by rw [htr3, htr2_len]; omega)
                      (by framecalc using hm3) (fun tr4 m4 htr4 hm4 => ?_)
                    clear hm3
                    let vs4 := { vs2 with tarjan_reach := tr4 }
                    have hm4_full : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                        ArrSet h2 vivFullArrs vs4 ⋆ R) m4 := by
                      refine viv_merge_x (sub := [.tarjan_reach, .arena]) (vs := vs2) (vs' := vs4)
                        (by decide) vivFullArrs_nodup (by decide) rfl
                        (fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl) ?_
                      simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm4
                    have hinv4 := viv_tier_of_tarjan hinv2 (htr4.trans (htr3.trans htr2_len))
                    refine tier_doSort_wp hSortSift hSortSched hinv4 hm4_full
                      fun vs5 m5 hinv5 hm5 => ?_
                    let St5 := BitVec 64 × BitVec 64 × BitVec 64 ×
                      List (BitVec 64) × FullHdr × ArrVals
                    let Inv5 : St5 → Mem 64 → Prop := fun st mk =>
                      VivTierInv F0 hp h vs ext bn st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 ∧
                        (st.2.1 = 1#64 ∨ st.2.1 = 20#64) ∧ (st.2.1 = 20#64 → F0.Unsat) ∧
                        (Eq (st.2.2.2.2.1.At hp) ⋆ array64 (hp - 2304#64) st.2.2.2.1 ⋆
                          ArrSet st.2.2.2.2.1 vivFullArrs st.2.2.2.2.2 ⋆ R) mk
                    refine wp_join_state (ts := [i64, i64, i64]) (α := St5)
                      (fun st => (st.1, st.2.1, st.2.2.1, ())) Inv5 ?_ ?_
                    · intro _ ⟨_remf, resf, bi_f, extf, hf, vsf⟩ mf ⟨hinvf, hresf, hunsf, hmf⟩
                      rw [Blocks.get_here]; dsimp only
                      let InvBt : FullHdr × ArrVals → Mem 64 → Prop := fun (h6, vs6) m6 =>
                        VivTierInv F0 hp h vs ext bn extf h6 vs6 ∧ h6.cur_level = 0#64 ∧
                          (Eq (h6.At hp) ⋆ array64 (hp - 2304#64) extf ⋆
                            ArrSet h6 vivFullArrs vs6 ⋆ R) m6
                      refine wp_join_state0 (α := FullHdr × ArrVals) InvBt ?_ ?_
                      · intro _ (h6, vs6) m6 ⟨hinv6, hcl6, hm6⟩
                        rw [Blocks.get_here]
                        let InvClr : ArrVals → Mem 64 → Prop := fun vs7 m7 =>
                          VivTierInv F0 hp h vs ext bn extf h6 vs7 ∧
                            (Eq (h6.At hp) ⋆ array64 (hp - 2304#64) extf ⋆
                              ArrSet h6 vivFullArrs vs7 ⋆ R) m7
                        refine wp_join_state0 (α := ArrVals) InvClr ?_ ?_
                        · intro _ vs7 m7 ⟨hinv7, hm7⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m_end hm_end
                              rw [_hpr1] at hm_end
                              exact viv_tier_set_res_sz_probing (bi := bi_f) hinv7 hcl6 hresf
                                hunsf Q
                                (fun r ext' h' vs' m' hc hm6 hmrel hdb hlen hw hnd hlm hmrk hdm
                                  hcl0 hprob htr hfl tl mcl extl al arefs dw hun hres huns hm' =>
                                  hQ r ext' h' vs' m' hc hm6 hmrel hdb hlen hw hnd hlm hmrk hdm
                                    hcl0 hprob (fun _ => htr trivial) hfl tl mcl extl al arefs dw
                                    hun hres huns hm')
                                (by framecalc using hm_end)
                        · intro _ hJclr
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine viv_tier_clear_call hClear hinv6 hm6 _ ?_
                                intro vs7 m7 hinv7 hm7
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact hJclr vs7 m7 ⟨hinv7, hm7⟩
                            · ftactic => exact hJclr vs6 m6 ⟨hinv6, hm6⟩
                            · ftactic => exact hJclr vs6 m6 ⟨hinv6, hm6⟩
                            · ftactic => exact hJclr vs6 m6 ⟨hinv6, hm6⟩
                      · intro _ hJbt
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hne_f : hf.cur_level ≠ 0#64 := by grind (instances := 0)
                              obtain ⟨F_cf, hwf⟩ := hinvf.core
                              refine viv_tier_bt0_call hBt hinvf.bounds hinvf.cap hinvf.lens hwf
                                hinvf.nodup hinvf.lm hinvf.mrk hinvf.dm hne_f hmf _ ?_
                              intro h6 vs6 m6 hc6 hdb6 hcb6 hlen6 hw6 hnd6 hlm6 hmrk6 hdm6 hcl6
                                hpr6 hfl6 hal6 htl6 hmcl6 hext6 _ hdw6 har6 hrr6 hun6 hm6
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hJbt (h6, vs6) m6
                                    ⟨viv_tier_of_bt0 hinvf hc6 hdb6 hcb6 hlen6 hw6 hnd6 hlm6 hmrk6
                                      hdm6 hpr6 hfl6 hal6 htl6 hmcl6 hext6 hdw6 har6 hrr6 hun6,
                                      hcl6, hm6⟩
                          · ftactic =>
                              exact hJbt (hf, vsf) mf ⟨hinvf, by grind (instances := 0), hmf⟩
                    · intro _ hJ5
                      exact tier_clauseLoop_wp hGetWm hClause hProp
                        (pRR := h1.red_refs) (congrArg FullHdrCfg.red_refs hcfg1) hdw0 hinv5 hm5
                        fun remf resf bi_f extf hf vsf mf hinvf hresf hunsf hmf =>
                          hJ5 (remf, resf, bi_f, extf, hf, vsf) mf ⟨hinvf, hresf, hunsf, hmf⟩)
          (fun _ hJ1 => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine viv_tier_bt0_call hBt hdb hcb hlen hw hnd hlm hmrk hdm ‹_› hm _ ?_
                  intro h1 vs1 m1 hc1 hdb1 hcb1 hlen1 hw1 hnd1 hlm1 hmrk1 hdm1 hcl1 hpr1 hfl1
                    hal1 htl1 hmcl1 hext1 _ hdw1 har1 _ hun1 hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h1, vs1, hc1, hdb1, hcb1, hlen1, hw1, hnd1, hlm1, hmrk1, hdm1, hcl1,
                        hpr1, hfl1, hal1, htl1, hmcl1, hext1, hdw1, har1, hun1, hm1⟩
              · ftactic =>
                  exact ⟨h, vs, rfl, hdb, hcb, hlen, hw, hnd, hlm, hmrk, hdm, ‹_›, rfl, rfl,
                    rfl, rfl, rfl, rfl, id, rfl, (fun _ _ => rfl), hm⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
