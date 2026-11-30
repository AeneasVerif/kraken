/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpFwdSubsume0
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Inv
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Forward Subsumption WP Proof (`kissat_congruence_forward_subsume`)

Canonical `Func.wp` proof for `kissat_congruence_forward_subsume` (`Spec.fullCongFwdSubsumeSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
open Kraken.Bedrock2.Test

open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Congruence.CongTactics

/-! ## 1. Last-Irredundant Scan & Dense-Prop Tail -/

private def fidFs_last_irred_expr {V : Ty → Type} {L : List Ty → Type} (h pArena : V i64)
    (kExit : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun Jex => .cons kExit .nil) fun Jex =>
  .group (sig := [[i64, i64]]) (fun Jp => .cons (fun pp =>
    .let_ ⟨.add i64, (.var h, (.imm 48, ()))⟩ fun pa => .load i64 (.var pa.1) fun alen =>
    .let_ ⟨.cmp .ult i64, (.var pp.2.1, (.var alen, ()))⟩ fun pc => .jnz (.var pc.1)
      (.let_ ⟨.mul i64, (.var pp.2.1, (.imm 4, ()))⟩ fun p1 =>
       .let_ ⟨.add i64, (.var pArena, (.var p1.1, ()))⟩ fun p2 => .load i32 (.var p2.1) fun hdr =>
       .group (sig := [[i64]]) (fun Jli => .cons (fun pli =>
          .let_ ⟨.trunc 64 32, (.var pp.2.1, ())⟩ fun p32 =>
          .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
            (Arg.var h, (Arg.var p32.1, ())) fun pnp32 =>
          .let_ ⟨.zext 32 64, (.var pnp32.1, ())⟩ fun np =>
          .let_ ⟨.cmp .ule i64, (.var np.1, (.var pp.2.1, ()))⟩ fun pbr =>
          .jnz (.var pbr.1) (.jump Jex.1 (.var pli.1, (.var pp.2.1, ())))
            (.jump Jp.1 (.var pli.1, (.var np.1, ())))) .nil) fun Jli =>
       .let_ ⟨.or i32, (.imm 524288, (.imm 4194304, ()))⟩ fun pm =>
       .let_ ⟨.and i32, (.var hdr, (.var pm.1, ()))⟩ fun pand =>
       .let_ ⟨.cmp .eq i32, (.var pand.1, (.imm 0, ()))⟩ fun peq =>
       .jnz (.var peq.1) (.jump Jli.1 (.var pp.2.1, ())) (.jump Jli.1 (.var pp.1, ())))
      (.jump Jex.1 (.var pp.1, (.var pp.2.1, ())))) .nil)
  fun Jp => .jump Jp.1 (.imm 18446744073709551615, (.imm 0, ()))

private theorem fidFs_last_irred_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s : FullState} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {pArena : Val i64}
    {kExit : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hAr : pArena = c.pArena) (hd : FullDenseInvW c F0 F_cur s) (hm0 : (FullMem c s ⋆ R) m0)
    (hk : ∀ (last_irred p_f : Val i64), wp Γ Q X (kExit (last_irred, p_f, ())) m0) :
    wp Γ Q X (fidFs_last_irred_expr c.hdr pArena kExit) m0 := by
  subst hAr
  have hac := c.harena; unfold dimacsBound at hac
  have har_le := hd.1.core_ok.arena_len_le; have har_arr := hd.1.core_ok.arena_len_arr
  unfold fidFs_last_irred_expr; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64, i64]) (fun _ m => m = m0)
    (fun _ ⟨li, pf, ⟨⟩⟩ m hm => by subst hm; c0_hsteps!; exact hk li pf) ?_
  intro Jex hJex
  refine wp_loop_inv (ts := [i64, i64])
    (fun (_li, p, ()) m => m = m0 ∧ p.toNat ≤ s.core.arena_len ∧
      (p.toNat = s.core.arena_len ∨ p.toNat ∈ fullArenaClauseRefs s))
    (fun (_, p, ()) _ => s.core.arena_len - p.toNat)
    (fun Jp hJp => by
      have h0 : 0 = s.core.arena_len ∨ 0 ∈ fullArenaClauseRefs s :=
        (Nat.eq_zero_or_pos s.core.arena_len).elim (fun hz => Or.inl hz.symm)
          (fun hp => Or.inr (fullArenaClauseRefs_zero_mem hd.2.1 hp))
      c0_hsteps!; exact hJp (0xFFFFFFFFFFFFFFFF#64, 0#64, ()) m0 ⟨rfl, Nat.zero_le _, h0⟩)
    (fun Jp (li, p, ()) mp ⟨hmp, hp_le, hp_mem⟩ ihp => ?_)
  rw [hmp]; c0_hsplit; rotate_left 1; · c0_hsteps!; exact hJex (li, p, ()) m0 rfl
  have hp_lt : p.toNat < s.core.arena_len := by
    have := hc; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  have hp_lt32 : p.toNat < 2 ^ 32 := by omega
  have hp_ref : p.toNat ∈ fullArenaClauseRefs s := hp_mem.resolve_left (by omega)
  have hp_arr : p.toNat < s.core.arena.length := by omega
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64]) (fun _ m => m = m0)
    (fun _ ⟨li', ⟨⟩⟩ m hm => by
      subst m; have hp_32n : (p.setWidth 32).toNat = p.toNat := by bv_omega
      have hp_wf := hd.2.1.arena.refs_wf p.toNat hp_ref
      c0_hsteps!; c0_hcall hNext
      refine ⟨c, s, R, rfl, hd.1, hm0, ?_⟩
      let np_nat := fullArenaNextOff s.core.arena s.core.arena_len p.toNat
      have hnp_bds := fullArenaNextOff_bounds (ar := s.core.arena) (alen := s.core.arena_len)
        (cref := p.toNat) hp_wf.1
      let np := (BitVec.ofNat 32 (fullArenaNextOff s.core.arena
        s.core.arena_len (p.setWidth 32).toNat)).setWidth 64
      have hnp_n : np.toNat = np_nat := by
        dsimp only [np, np_nat]; rw [hp_32n, bv_zext32_toNat, bv32_ofNat_toNat_lt (by omega)]
      have hnp_mem : np_nat = s.core.arena_len ∨ np_nat ∈ fullArenaClauseRefs s :=
        fullArenaClauseRefs_next_or_end hd.2.1 hp_ref
      c0_hsplit
      · c0_hsteps!; exact hJex (li', p, ()) m0 rfl
      · have hnp_lt32 : np_nat < 2 ^ 32 := by omega
        have hgt : p.toNat < np.toNat := by
          have := hc; rw [Nat.mod_eq_of_lt hp_lt32, Nat.mod_eq_of_lt hnp_lt32] at this
          change ¬ np_nat ≤ p.toNat at this; rw [hnp_n]; omega
        clear hc; c0_hsteps!; exact ihp (li', np, ()) m0 (by dsimp only; omega)
          ⟨rfl, by rw [hnp_n]; exact hnp_bds.2, by rw [hnp_n]; exact hnp_mem⟩)
    (fun Jli hJli => by
      c0_hsplit
      · c0_hsteps!; exact hJli (p, ()) m0 rfl
      · c0_hsteps!; exact hJli (li, ()) m0 rfl)

private def fidFs_finish_dense_prop_expr {V : Ty → Type} {L : List Ty → Type} (h : V i64) :
    Expr V L [i64] :=
  .group (sig := [[]]) (fun Jscf => .cons (fun _ =>
     .group (sig := [[i64]]) (fun Jr => .cons (fun r => .ret (.var r.1, ())) .nil) fun Jr =>
     .let_ ⟨.add i64, (.var h, (.imm 1024, ()))⟩ fun pa => .load i64 (.var pa.1) fun ldi =>
     .let_ ⟨.cmp .ne i64, (.var ldi, (.imm 0, ()))⟩ fun pb =>
     .jnz (.var pb.1) (.jump Jr.1 (.imm 20, ())) (.jump Jr.1 (.imm 1, ()))) .nil) fun Jscf =>
  .let_ ⟨.add i64, (.var h, (.imm 152, ()))⟩ fun p1 => .load i64 (.var p1.1) fun pr =>
  .let_ ⟨.add i64, (.var h, (.imm 144, ()))⟩ fun p2 => .load i64 (.var p2.1) fun te =>
  .let_ ⟨.cmp .ult i64, (.var pr, (.var te, ()))⟩ fun pc => .jnz (.var pc.1)
    (.call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (Arg.var h, ()) fun ok =>
     .jnz (.var ok.1) (.jump Jscf.1 ()) (.ret (.imm 20, ())))
    (.jump Jscf.1 ())

private theorem fidFs_finish_dense_prop_wp (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" fullDensePropSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {cv0 : Nat} {fuel0 : BitVec 64}
    {s : FullState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hd : FullDenseInvW c F0 F_cur s) (hcv : s.core.cur_vars = cv0) (hfl : s.core.fuel = fuel0)
    (hrepr : FullCongReprInv F_cur (2 * cv0) s.core.repr) (hm : (FullMem c s ⋆ R) m)
    (hQ : ∀ r s' m', FullDenseInvW c F0 F_cur s' → s'.core.cur_vars = cv0 →
      s'.core.fuel = fuel0 → FullCongReprInv F_cur (2 * cv0) s'.core.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) → (FullMem c s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fidFs_finish_dense_prop_expr c.hdr) m := by
  unfold fidFs_finish_dense_prop_expr; c0_hsteps_nogrp
  refine wp_join_group (ts := []) (fun () mf => ∃ sf : FullState,
      FullDenseInvW c F0 F_cur sf ∧ sf.core.cur_vars = cv0 ∧ sf.core.fuel = fuel0 ∧
      FullCongReprInv F_cur (2 * cv0) sf.core.repr ∧ (FullMem c sf ⋆ R) mf)
    (fun _ ⟨⟩ mf ⟨sf, hdf, hcvf, hflf, hreprf, hmf⟩ => by
      c0_hsteps_nogrp
      refine wp_join_group (ts := [i64])
        (fun (r, ()) mr => mr = mf ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
        (fun _ ⟨r, ⟨⟩⟩ mr ⟨hmr, hr_dom, huns⟩ => by
          c0_hsteps!; exact hQ r sf mr hdf hcvf hflf hreprf hr_dom huns (hmr ▸ hmf))
        (fun Jr hJr => by
          c0_hsplit
          · c0_hsteps!
            exact hJr (20#64, ()) mf ⟨rfl, Or.inr rfl, fun _ => unsat_of_inconsistent_w hdf.2.1 hc⟩
          · c0_hsteps!; exact hJr (1#64, ()) mf ⟨rfl, Or.inl rfl, fun h => by cases h⟩)) ?_
  intro Jscf hJscf; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJscf () m ⟨s, hd, hcv, hfl, hrepr, hm⟩
  clear hc; c0_hsteps!; c0_hcall hDenseProp
  refine ⟨c, F0, F_cur, s, R, rfl, hd, hm, fun ok s' m' => by
    intros
    have hd' : FullDenseInvW c F0 F_cur s' := by assumption
    have hcv' : s'.core.cur_vars = s.core.cur_vars := by assumption
    have hfl' : s'.core.fuel = s.core.fuel := by assumption
    have hrepr' : s'.core.repr = s.core.repr := by assumption
    have hokf : ok = false → F0.Unsat ∧ s'.core.inconsistent ≠ 0#64 := by assumption
    have hm' : (FullMem c s' ⋆ R) m' := by assumption
    c0_hsplit
    · c0_hsteps!; exact hJscf () m' ⟨s', hd', hcv'.trans hcv, hfl'.trans hfl,
        by rw [hrepr']; exact hrepr, hm'⟩
    · have hu := (hokf hc).1
      clear hc; c0_hsteps!; exact hQ 20#64 s' m' hd' (hcv'.trans hcv) (hfl'.trans hfl)
        (by rw [hrepr']; exact hrepr) (Or.inr rfl) (fun _ => hu) hm'⟩

/-! ## 2. Subsumption Check, Flush & Pass-2 -/

private def fidFs_subsumption_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark pTmp pW2 pWvec pWstk tl tk2p1 : V i64)
    (msz cref lr0 lcnt0 : V i32) (cRed : V .bool)
    (kExit : Tup V [i64, i32, i32, i32, .bool] → Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  let ld32u (b : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z => ld32 b z.1 k
  let ld32o (b : V i64) (idx : V i32) (off : Nat) (k : V i32 → Expr V L [i64]) :
      Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
    .let_ ⟨.add i64, (.var z.1, (.imm (BitVec.ofNat 64 off), ()))⟩ fun p => ld32 b p.1 k
  let ldVal (lit : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun z =>
    .let_ ⟨.add i64, (.var pVals, (.var z.1, ()))⟩ fun p => .load i8 (.var p.1) k
  let cmp0 (op : CmpOp) (v : V i8) (t e : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z => .let_ ⟨.sext 8 32, (.var v, ())⟩ fun sv =>
    .let_ ⟨.sext 8 32, (.var z.1, ())⟩ fun sz =>
    .let_ ⟨.cmp op i32, (.var sv.1, (.var sz.1, ()))⟩ fun c => .jnz (.var c.1) t e
  .group (sig := [[i64, i32, i32, i32, .bool]]) (fun Js5 => .cons (fun p72 =>
    .group (sig := [[]]) (fun Js6 => .cons (fun _ => kExit p72) .nil) fun Js6 =>
    .let_ ⟨.cmp .ult i32, (.var p72.2.1, (.var msz, ()))⟩ fun pc1 => .jnz (.var pc1.1)
      (.jnz (.var p72.2.2.2.2.1) (.jump Js6.1 ())
        (.let_ ⟨.cmp .ult i64, (.var p72.1, (.var tl, ()))⟩ fun pc2 => .jnz (.var pc2.1)
           (ld32u pTmp p72.2.1 fun rk => ld32u pW2 rk fun cnt =>
            .group (sig := [[i32, i32]]) (fun Jlr => .cons (fun plr =>
               .group (sig := [[i64, .bool]]) (fun Jcnt => .cons (fun pcnt =>
                  .let_ ⟨.add i32, (.var p72.2.1, (.imm 1, ()))⟩ fun pki1 =>
                  .jump Js5.1 (.var pcnt.1, (.var pki1.1, (.var plr.1, (.var plr.2.1,
                    (.var pcnt.2.1, ())))))) .nil) fun Jcnt =>
               .let_ ⟨.cmp .ugt i32, (.var cnt, (.imm 0, ()))⟩ fun pgz => .jnz (.var pgz.1)
                 (.let_ ⟨.zext 32 64, (.var rk, ())⟩ fun pw1 =>
                  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun pw2 =>
                  .let_ ⟨.shl i64, (.var pw1.1, (.var pw2.1, ()))⟩ fun pw3 =>
                  ld32 pWvec pw3.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
                  .let_ ⟨.zext 32 64, (.var rk, ())⟩ fun pw4 =>
                  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun pw5 =>
                  .let_ ⟨.shl i64, (.var pw4.1, (.var pw5.1, ()))⟩ fun pw6 =>
                  .let_ ⟨.add i64, (.var pw6.1, (.imm 1, ()))⟩ fun pw7 =>
                  ld32 pWvec pw7.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
                  .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
                  .group (sig := [[i64, .bool, i64]]) (fun Jwp_ex => .cons (fun pex =>
                     .jump Jcnt.1 (.var pex.1, (.var pex.2.1, ()))) .nil) fun Jwp_ex =>
                  .group (sig := [[i64, i64]]) (fun Jwp => .cons (fun pwp =>
                     let exFalse := .jump Jwp_ex.1 (.var pwp.1, (.var p72.2.2.2.2.1,
                       (.var pwp.2.1, ())))
                     .let_ ⟨.cmp .ult i64, (.var pwp.2.1, (.var wend.1, ()))⟩ fun pn1 =>
                     .jnz (.var pn1.1)
                       (.let_ ⟨.cmp .ult i64, (.var pwp.1, (.var tl, ()))⟩ fun pn2 =>
                        .jnz (.var pn2.1)
                          (ld32 pWstk pwp.2.1 fun w0 =>
                           .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pb1 =>
                           .let_ ⟨.cmp .ne i32, (.var pb1.1, (.imm 0, ()))⟩ fun pb2 =>
                           .jnz (.var pb2.1)
                             (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1 =>
                              .jump Jwp.1 (.var pwp.1, (.var pwp1.1, ())))
                              (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1 =>
                               .let_ ⟨.cmp .uge i64, (.var pwp1.1, (.var wend.1, ()))⟩ fun pb3 =>
                               .jnz (.var pb3.1) exFalse
                                 (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1b =>
                                  ld32 pWstk pwp1b.1 fun dref =>
                                 .let_ ⟨.add i64, (.var pwp.2.1, (.imm 2, ()))⟩ fun pwp2 =>
                                 .let_ ⟨.add i64, (.var pwp.1, (.imm 1, ()))⟩ fun ptk1 =>
                                 .let_ ⟨.and i32, (.var w0, (.imm 1073741824, ()))⟩ fun pr1 =>
                                 .let_ ⟨.cmp .ne i32, (.var pr1.1, (.imm 0, ()))⟩ fun d_red =>
                                 .let_ ⟨.and i32, (.var w0, (.imm 536870911, ()))⟩ fun d_msz =>
                                 let skipWp := .jump Jwp.1 (.var ptk1.1, (.var pwp2.1, ()))
                                 let body :=
                                   ld32u pArena dref fun dhdr =>
                                   .let_ ⟨.and i32, (.var dhdr, (.imm 524288, ()))⟩ fun pg1 =>
                                   .let_ ⟨.cmp .ne i32, (.var pg1.1, (.imm 0, ()))⟩ fun pg2 =>
                                   .jnz (.var pg2.1) skipWp
                                     (ld32o pArena dref 2 fun dsz =>
                                      .group (sig := [[.bool, i32]])
                                        (fun Jdj_ex => .cons (fun pdj => .jnz (.var pdj.1)
                                          (.jump Jwp_ex.1 (.var ptk1.1, (.imm true,
                                            (.var pwp2.1, ())))) skipWp) .nil) fun Jdj_ex =>
                                      .group (sig := [[i32]]) (fun Jdj => .cons (fun dj =>
                                         .let_ ⟨.cmp .ult i32, (.var dj.1, (.var dsz, ()))⟩
                                           fun pj1 =>
                                         .jnz (.var pj1.1)
                                           (.let_ ⟨.zext 32 64, (.var dref, ())⟩ fun pj2 =>
                                            .let_ ⟨.add i64, (.var pj2.1, (.imm 3, ()))⟩ fun pj3 =>
                                            .let_ ⟨.zext 32 64, (.var dj.1, ())⟩ fun pj4 =>
                                            .let_ ⟨.add i64, (.var pj3.1, (.var pj4.1, ()))⟩
                                              fun pj5 =>
                                            ld32 pArena pj5.1 fun ol => ldVal ol fun ov =>
                                            cmp0 .sgt ov
                                              (.jump Jdj_ex.1 (.imm false, (.var dj.1, ())))
                                              (.group (sig := [[.bool]]) (fun Jdo => .cons (fun _ =>
                                                  .let_ ⟨.add i32, (.var dj.1, (.imm 1, ()))⟩
                                                    fun pdj1 =>
                                                  .jump Jdj.1 (.var pdj1.1, ())) .nil) fun Jdo =>
                                               cmp0 .eq ov
                                                 (fidFs_find_fast_expr pRepr ol fun ro =>
                                                  ldVal ro fun rov => cmp0 .sgt rov
                                                    (.jump Jdj_ex.1 (.imm false, (.var dj.1, ())))
                                                    (cmp0 .eq rov
                                                      (.let_ ⟨.zext 32 64, (.var ro, ())⟩
                                                         fun pj28 =>
                                                       .let_ ⟨.add i64, (.var pLitMark,
                                                         (.var pj28.1, ()))⟩ fun pj29 =>
                                                       .load i8 (.var pj29.1) fun rlm =>
                                                       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pj30 =>
                                                       .let_ ⟨.zext 8 32, (.var rlm, ())⟩
                                                         fun pj31 =>
                                                       .let_ ⟨.zext 8 32, (.var pj30.1, ())⟩
                                                         fun pj32 =>
                                                       .let_ ⟨.cmp .eq i32, (.var pj31.1,
                                                         (.var pj32.1, ()))⟩ fun pj33 =>
                                                       .jnz (.var pj33.1)
                                                         (.jump Jdj_ex.1 (.imm false,
                                                           (.var dj.1, ())))
                                                         (.jump Jdo.1 (.imm true, ())))
                                                      (.jump Jdo.1 (.imm true, ()))))
                                                 (.jump Jdo.1 (.imm true, ()))))
                                           (.jump Jdj_ex.1 (.imm true, (.var dj.1, ())))) .nil)
                                      fun Jdj => .jump Jdj.1 (.imm 0, ()))
                                 .let_ ⟨.cmp .ugt i32, (.var d_msz.1, (.var msz, ()))⟩ fun pc5 =>
                                 .jnz (.var pc5.1) skipWp
                                   (.group (sig := [[]]) (fun Jscf => .cons (fun _ =>
                                      .let_ ⟨.cmp .eq i32, (.var dref, (.var cref, ()))⟩ fun pc6 =>
                                      .jnz (.var pc6.1) skipWp body) .nil) fun Jscf =>
                                    .jnz (.var cRed) (.jump Jscf.1 ())
                                      (.jnz (.var d_red.1) skipWp (.jump Jscf.1 ()))))))
                          exFalse) exFalse) .nil)
                  fun Jwp => .jump Jwp.1 (.var p72.1, (.var woff.1, ())))
                 (.jump Jcnt.1 (.var p72.1, (.var p72.2.2.2.2.1, ())))) .nil)
            fun Jlr => .let_ ⟨.cmp .ult i32, (.var cnt, (.var p72.2.2.2.1, ()))⟩ fun pl1 =>
              .jnz (.var pl1.1) (.jump Jlr.1 (.var rk, (.var cnt, ())))
                (.jump Jlr.1 (.var p72.2.2.1, (.var p72.2.2.2.1, ()))))
           (.jump Js6.1 ())))
      (.jump Js6.1 ())) .nil)
  fun Js5 => .jump Js5.1 (.var tk2p1, (.imm 0, (.var lr0, (.var lcnt0, (.imm false, ())))))

private theorem fidFs_subsumption_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" Spec.fullCongFindSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {cv0 alen0 : Nat} {fuel0 : BitVec 64}
    {refs0 : List Nat} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {s2 sk : FullState}
    {mk : Mem 64} {pRepr pArena pVals pLitMark pTmp pW2 pWvec pWstk tl tk2p1 : Val i64}
    {msz cref lr0 lcnt0 : Val i32} {cRed : Val .bool}
    {kExit : Tup Val [i64, i32, i32, i32, .bool] → Expr Val Cont [i64]}
    (hRepr : pRepr = c.pRepr) (hAr : pArena = c.pArena) (hVals : pVals = c.pVals)
    (hLm : pLitMark = c.pLitMark) (hTmp : pTmp = c.pTmp) (hW2 : pW2 = c.pWorkStk2)
    (hWvec : pWvec = c.pWvec) (hWstk : pWstk = c.pWstk)
    (hb_k : FidFsBaseOk c F0 F_cur cv0 alen0 fuel0 refs0 sk)
    (hark : sk.core.arena = s2.core.arena) (hvlk : sk.core.vals = s2.core.vals)
    (hinck : sk.core.inconsistent = 0#64) (hscrk : sk.scratch = s2.scratch)
    (htkk_le : tk2p1.toNat ≤ tl.toNat) (hlr0_lt : lr0.toNat < 2 * cv0) (hmsz_cv : msz.toNat ≤ cv0)
    (htmp_lt : ∀ j < msz.toNat, (sk.core.tmp[j]?.getD 0#32).toNat < 2 * cv0)
    (hlm_ok : ∀ l < 2 * c.max_vars, sk.core.lit_mark[l]?.getD 0#8 = 0#8 ∨
      (∃ j < msz.toNat, (sk.core.tmp[j]?.getD 0#32).toNat = l ∧ l < 2 * cv0))
    (hm_k : (FullMem c sk ⋆ R) mk)
    (hk : ∀ (tk_k : Val i64) (ki lr lcnt : Val i32) (sub_k : Bool) (s_cl : FullState)
      (m_cl : Mem 64), tk_k.toNat ≤ tl.toNat → lr.toNat < 2 * cv0 →
      FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat s_cl →
      (FullMem c s_cl ⋆ R) m_cl → wp Γ Q X (kExit (tk_k, ki, lr, lcnt, sub_k, ())) m_cl) :
    wp Γ Q X (fidFs_subsumption_expr pRepr pArena pVals pLitMark pTmp pW2 pWvec pWstk
      tl tk2p1 msz cref lr0 lcnt0 cRed kExit) mk := by
  subst hRepr hAr hVals hLm hTmp hW2 hWvec hWstk
  have hmx := c.hmaxv; have hac := c.harena; have hwc := c.hwcap; unfold dimacsBound at hmx hac hwc
  have hcv_le : cv0 ≤ c.max_vars := by rw [← hb_k.hcv]; exact hb_k.hlen.core_ok.cur_vars_le
  unfold fidFs_subsumption_expr
  refine wp_loop_inv (ts := [i64, i32, i32, i32, .bool])
    (fun (tk_k, ki, lr, _lcnt, _sub_k, ()) mk_s => ∃ sk_s : FullState, ki.toNat ≤ msz.toNat ∧
      tk_k.toNat ≤ tl.toNat ∧ lr.toNat < 2 * cv0 ∧
      FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat sk_s ∧
      (FullMem c sk_s ⋆ R) mk_s)
    (fun (_, ki, _, _, _, ()) _ => msz.toNat - ki.toNat)
    (fun Jsub hJsub => by
      c0_hsteps!; exact hJsub (tk2p1, 0#32, lr0, lcnt0, false, ()) mk
        ⟨sk, Nat.zero_le _, htkk_le, hlr0_lt, ⟨hb_k, hark, hvlk, rfl, rfl, hinck, hscrk, hlm_ok⟩,
         hm_k⟩)
    (fun Jsub (tk_k, ki, lr, lcnt, sub_k, ()) mk_s ⟨sk_s, hki_le, htkk_le, hlr_lt, hscan,
      hmks⟩ ihsub => ?_)
  c0_hsteps_nogrp
  refine wp_join_group (ts := []) (fun () m_cl => ∃ s_cl : FullState, tk_k.toNat ≤ tl.toNat ∧
      lr.toNat < 2 * cv0 ∧ FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat s_cl ∧
      (FullMem c s_cl ⋆ R) m_cl)
    (fun _ ⟨⟩ m_cl ⟨s_cl, ht1, ht2, hsc_cl, hm_cl⟩ => by
      c0_hsteps!; exact hk tk_k ki lr lcnt sub_k s_cl m_cl ht1 ht2 hsc_cl hm_cl) ?_
  · intro Js6 hJs6; c0_hstep; c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJs6 () mk_s ⟨sk_s, htkk_le, hlr_lt, hscan, hmks⟩
    have hki_lt : ki.toNat < msz.toNat := hc
    have hki1 : (ki + 1#32).toNat = ki.toNat + 1 := by bv_omega
    clear hc; c0_hsplit; · c0_hsteps!; exact hJs6 () mk_s ⟨sk_s, htkk_le, hlr_lt, hscan, hmks⟩
    clear hc; c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJs6 () mk_s ⟨sk_s, htkk_le, hlr_lt, hscan, hmks⟩
    clear hc
    have hki_tmp : ki.toNat < sk_s.core.tmp.length := by
      have := hscan.hb.hlen.core_ok.tmp_len_arr; omega
    have hki_z : (ki.setWidth 64).toNat = ki.toNat := bv_zext32_toNat ki
    have hki_tmp_z : (ki.setWidth 64).toNat < sk_s.core.tmp.length := by rw [hki_z]; exact hki_tmp
    let rk := sk_s.core.tmp[(ki.setWidth 64).toNat]'hki_tmp_z
    have hrk_lt : rk.toNat < 2 * cv0 := by
      have h := htmp_lt ki.toNat hki_lt; dsimp only [rk]
      rwa [← hscan.htmp, List.getElem?_eq_getElem hki_tmp, Option.getD_some,
        ← list_getElem_congr hki_z hki_tmp_z hki_tmp] at h
    have hrk_z : (rk.setWidth 64).toNat = rk.toNat := bv_zext32_toNat rk
    have hrk_w2 : (rk.setWidth 64).toNat < sk_s.scratch.work_stk2.length := by
      rw [hrk_z, hscan.hb.hlen.scratch_ok.work_stk2_len]; omega
    c0_hsteps_nogrp
    refine wp_join_group (ts := [i32, i32]) (fun (lr', _lcnt', ()) mlr =>
        mlr = mk_s ∧ lr'.toNat < 2 * cv0) ?_ ?_
    rotate_left 1
    · intro Jlr hJlr; c0_hsplit
      · c0_hsteps!; exact hJlr
          (rk, sk_s.scratch.work_stk2[(rk.setWidth 64).toNat]'hrk_w2, ()) mk_s ⟨rfl, hrk_lt⟩
      · c0_hsteps!; exact hJlr (lr, lcnt, ()) mk_s ⟨rfl, hlr_lt⟩
    rintro _ ⟨lr', lcnt', ⟨⟩⟩ mlr ⟨hmlr, hlr'_lt⟩; subst mlr
    c0_hsteps_nogrp
    refine wp_join_group (ts := [i64, .bool]) (fun (tk_n', _sub_n', ()) mcnt => ∃ s_ne : FullState,
        tk_n'.toNat ≤ tl.toNat ∧
        FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat s_ne ∧
        (FullMem c s_ne ⋆ R) mcnt)
      (fun _ ⟨tk_n', sub_n', ⟨⟩⟩ mcnt ⟨s_ne, htkn', hsc_ne, hm_ne⟩ => by
        c0_hsteps!; exact ihsub (tk_n', ki + 1#32, lr', lcnt', sub_n', ()) mcnt
          (by dsimp only; omega) ⟨s_ne, by omega, htkn', hlr'_lt, hsc_ne, hm_ne⟩) ?_
    intro Jcnt hJcnt; c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJcnt (tk_k, sub_k, ()) mk_s ⟨sk_s, htkk_le, hscan, hmks⟩
    clear hc
    have hdw_s : DenseWatchesInv F_cur sk_s.core := by
      have h := hscan.hb.hw.watches; unfold ModeWatchesInv at h; simpa [hscan.hb.hdm] using h
    have hrk_s : rk.toNat < 2 * sk_s.core.cur_vars := hscan.hb.hcv.symm ▸ hrk_lt
    have hbd_s : fullWatchOffCore sk_s.core rk.toNat + fullWatchSizeCore sk_s.core rk.toNat ≤
        c.wcap := by
      have := hdw_s.layout.bounds rk.toNat hrk_s; have := hscan.hb.hlen.core_ok.wlen_le; omega
    have hrk_wv0 : ((rk.setWidth 64) <<< BitVec.signExtend 64 1#32).toNat = 2 * rk.toNat := by
      rw [bv64_shl_s1 _ (by rw [hrk_z]; omega), hrk_z]
    have hrk_wv1 : ((rk.setWidth 64) <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
        2 * rk.toNat + 1 := by
      rw [BitVec.toNat_add, hrk_wv0, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hrk_wv0_len : ((rk.setWidth 64) <<< BitVec.signExtend 64 1#32).toNat <
        sk_s.core.wvec.length := by rw [hrk_wv0, hscan.hb.hlen.core_ok.wvec_len]; omega
    have hrk_wv1_len : ((rk.setWidth 64) <<< BitVec.signExtend 64 1#32 + 1#64).toNat <
        sk_s.core.wvec.length := by rw [hrk_wv1, hscan.hb.hlen.core_ok.wvec_len]; omega
    let woff := BitVec.setWidth 64
      (sk_s.core.wvec[((rk.setWidth 64) <<< BitVec.signExtend 64 1#32).toNat]'hrk_wv0_len)
    let wsz := BitVec.setWidth 64
      (sk_s.core.wvec[((rk.setWidth 64) <<< BitVec.signExtend 64 1#32 + 1#64).toNat]'hrk_wv1_len)
    have hwoff_n : woff.toNat = fullWatchOffCore sk_s.core rk.toNat := by
      dsimp only [woff, fullWatchOffCore]; rw [bv_zext32_toNat]
      rw [List.getElem?_eq_getElem (by rw [← hrk_wv0]; exact hrk_wv0_len), Option.getD_some]
      exact congrArg BitVec.toNat (list_getElem_congr hrk_wv0 _ _)
    have hwsz_n : wsz.toNat = fullWatchSizeCore sk_s.core rk.toNat := by
      dsimp only [wsz, fullWatchSizeCore]; rw [bv_zext32_toNat]
      rw [List.getElem?_eq_getElem (by rw [← hrk_wv1]; exact hrk_wv1_len), Option.getD_some]
      exact congrArg BitVec.toNat (list_getElem_congr hrk_wv1 _ _)
    let wend := woff + wsz
    have hmx := c.hmaxv; unfold dimacsBound at hmx
    have := hscan.hb.hlen.core_ok.cur_vars_le
    have hwend_n : wend.toNat = woff.toNat + wsz.toNat := by
      dsimp only [wend]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hwend_hc := fid_flush_wend_hc (li := rk.setWidth 64) (wend := wend)
      hscan.hb.hlen.core_ok.wvec_len (by omega) (by omega)
      (by rw [hwend_n, hwoff_n, hwsz_n, hrk_z])
      (by rw [hscan.hb.hlen.core_ok.wvec_len]; bv_omega)
      (by rw [hscan.hb.hlen.core_ok.wvec_len]; bv_omega)
    c0_hsteps_nogrp
    refine wp_join_group (ts := [i64, .bool, i64])
      (fun (tk_n', _sub_n', _, ()) mwp_e => ∃ s_ne : FullState, tk_n'.toNat ≤ tl.toNat ∧
        FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat s_ne ∧
        (FullMem c s_ne ⋆ R) mwp_e)
      (fun _ ⟨tk_n', sub_n', _, ⟨⟩⟩ mwp_e h => by
        c0_hsteps!; exact hJcnt (tk_n', sub_n', ()) mwp_e h) ?_
    intro Jwp_ex hJwp_ex
    refine wp_loop_inv (ts := [i64, i64])
      (fun (tk_n, wp, ()) mnd => ∃ s_nd : FullState, tk_n.toNat ≤ tl.toNat ∧
        woff.toNat ≤ wp.toNat ∧ wp.toNat ≤ wend.toNat ∧
        DenseWatchSliceOk F_cur s_nd.core rk.toNat wp.toNat (wend.toNat - wp.toNat) ∧
        FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat s_nd ∧
        (FullMem c s_nd ⋆ R) mnd)
      (fun (_, wp, ()) _ => wend.toNat - wp.toNat)
      (fun Jwp hJwp => by
        c0_hsteps!; exact hJwp (tk_k, woff, ()) mk_s ⟨sk_s, htkk_le, Nat.le_refl _, by omega,
          by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]
             exact hdw_s.slices rk.toNat hrk_s,
          hscan, hmks⟩)
      (fun Jwp (tk_n, wp, ()) mnd ⟨s_nd, htkn_le, hwp_lo, hwp_le, hsl_nd, hsc_nd, hm_nd⟩ ihnd => ?_)
    c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJwp_ex (tk_n, sub_k, wp, ()) mnd ⟨s_nd, htkn_le, hsc_nd, hm_nd⟩
    have hwp_lt : wp.toNat < wend.toNat := hwend_hc ▸ hc
    clear hc; c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJwp_ex (tk_n, sub_k, wp, ()) mnd ⟨s_nd, htkn_le, hsc_nd, hm_nd⟩
    have htkn_lt : tk_n.toNat < tl.toNat := hc
    have htkn1 : (tk_n + 1#64).toNat = tk_n.toNat + 1 := by bv_omega
    have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 := by bv_omega
    have hwp_arr : wp.toNat < s_nd.core.wstk.length := by
      have := hsc_nd.hb.hlen.core_ok.wstk_len_arr; omega
    let w0 := s_nd.core.wstk[wp.toNat]'hwp_arr
    obtain ⟨w0', hw0_eq, hbin_nd, hocc_nd⟩ := fid_denseWatchSlice_step hwp_lt hsl_nd
    have hw0_eq' : w0' = w0 :=
      Option.some.inj (hw0_eq.symm.trans (List.getElem?_eq_getElem hwp_arr))
    subst hw0_eq'
    clear hc; c0_hsplit
    · have hmsb : (w0 &&& 0x80000000#32) ≠ 0#32 := hc
      have hsl_rest := (hbin_nd hmsb).2.2.2
      clear hc; c0_hsteps!; exact ihnd (tk_n, wp + 1#64, ()) mnd (by dsimp only; omega)
        ⟨s_nd, htkn_le, by omega, by omega, by rw [hwp1]; exact hsl_rest, hsc_nd, hm_nd⟩
    have hw0_z : (w0 &&& 0x80000000#32) = 0#32 := hc
    obtain ⟨hwp2_le, ⟨dref', hdref', hdref_ref⟩, hsl_rest⟩ := hocc_nd hw0_z
    clear hc; c0_hsplit
    · have hwend_hc' := hwend_hc; simp only [bv_zext32_toNat] at hwend_hc'
      dsimp only [rk] at hwend_hc'; simp only [hki_z] at hwend_hc'
      rw [← hwend_hc'] at hwp2_le; bv_omega
    have hwp2 : (wp + 2#64).toNat = wp.toNat + 2 := by bv_omega
    have hwp1_arr : (wp + 1#64).toNat < s_nd.core.wstk.length := by
      have := hsc_nd.hb.hlen.core_ok.wstk_len_arr; omega
    let dref := s_nd.core.wstk[(wp + 1#64).toNat]'hwp1_arr
    have hdref_eq' : dref' = dref :=
      Option.some.inj (hdref'.symm.trans (by rw [← hwp1]; exact List.getElem?_eq_getElem hwp1_arr))
    subst hdref_eq'
    have hdref_ref0 : dref.toNat ∈ refs0 := by
      change dref.toNat ∈ fullArenaClauseRefs s_nd at hdref_ref; rwa [hsc_nd.hb.hrefs] at hdref_ref
    have hsl_rest' : DenseWatchSliceOk F_cur s_nd.core rk.toNat (wp + 2#64).toNat
        (wend.toNat - (wp + 2#64).toNat) := by rw [hwp2]; exact hsl_rest
    clear hc; c0_hsteps_nogrp; c0_hsplit
    · c0_hsteps!; exact ihnd (tk_n + 1#64, wp + 2#64, ()) mnd (by dsimp only; omega)
        ⟨s_nd, by omega, by omega, by omega, hsl_rest', hsc_nd, hm_nd⟩
    clear hc; c0_hsteps_nogrp
    refine wp_join_group (ts := []) (fun () md => md = mnd) ?_
      (fun Jscf hJscf => by
        c0_hsplit; · c0_hsteps!; exact hJscf () mnd rfl
        · c0_hsplit
          · c0_hsteps!; exact ihnd (tk_n + 1#64, wp + 2#64, ()) mnd (by dsimp only; omega)
              ⟨s_nd, by omega, by omega, by omega, hsl_rest', hsc_nd, hm_nd⟩
          · c0_hsteps!; exact hJscf () mnd rfl)
    rintro _ ⟨⟩ md hmd; subst md; c0_hsteps_nogrp; c0_hsplit
    · c0_hsteps!; exact ihnd (tk_n + 1#64, wp + 2#64, ()) mnd (by dsimp only; omega)
        ⟨s_nd, by omega, by omega, by omega, hsl_rest', hsc_nd, hm_nd⟩
    clear hc
    obtain ⟨hdr_arr0, hdr_arr2, hdr2_n, hdr_bd0⟩ := hsc_nd.hb.cr_ar hdref_ref0
    have hdr_z : (dref.setWidth 64).toNat = dref.toNat := bv_zext32_toNat dref
    have hdr_arr0_z : (dref.setWidth 64).toNat < s_nd.core.arena.length := by
      rw [hdr_z]; exact hdr_arr0
    let dhdr := s_nd.core.arena[(dref.setWidth 64).toNat]'hdr_arr0_z
    let dsz := s_nd.core.arena[(dref.setWidth 64 + 2#64).toNat]'hdr_arr2
    have hdhdr_eq : dhdr = s_nd.core.arena[dref.toNat]'hdr_arr0 := list_getElem_congr hdr_z _ _
    have hdsz_eq : fullArenaClauseSizeCore s_nd.core dref.toNat = dsz.toNat := by
      unfold fullArenaClauseSizeCore; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact congrArg BitVec.toNat (list_getElem_congr hdr2_n.symm _ _)
    c0_hsteps_nogrp; c0_hsplit
    · c0_hsteps!; exact ihnd (tk_n + 1#64, wp + 2#64, ()) mnd (by dsimp only; omega)
        ⟨s_nd, by omega, by omega, by omega, hsl_rest', hsc_nd, hm_nd⟩
    have hdgarb0 : (dhdr &&& 0x00080000#32) = 0#32 := hc
    have hng_d : fullArenaClauseGarbCore s_nd.core dref.toNat = false := by
      unfold fullArenaClauseGarbCore fullArenaHdrCore
      rw [List.getElem?_eq_getElem hdr_arr0, Option.getD_some, ← hdhdr_eq]
      exact fid_garb_false_of_and hdgarb0
    have hdr_bd : dref.toNat + 3 + dsz.toNat ≤ alen0 := by rw [← hdsz_eq]; exact hdr_bd0
    clear hc; c0_hsteps_nogrp
    refine wp_join_group (ts := [.bool, i32])
      (fun (dok, _dj, ()) mdj => ∃ sd : FullState, sd.core.wstk = s_nd.core.wstk ∧
        FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat sd ∧ (FullMem c sd ⋆ R) mdj)
      (fun _ ⟨dok, _, ⟨⟩⟩ mdj ⟨sd, hwstk_sd, hsd, hmdj⟩ => by
        c0_hsplit
        · c0_hsteps!; exact hJwp_ex (tk_n + 1#64, true, wp + 2#64, ()) mdj ⟨sd, by omega, hsd, hmdj⟩
        · have hsl_sd : DenseWatchSliceOk F_cur sd.core rk.toNat (wp + 2#64).toNat
              (wend.toNat - (wp + 2#64).toNat) :=
            DenseWatchSliceOk.relocate (k := s_nd.core) (k' := sd.core)
              (p := (wp + 2#64).toNat) (p' := (wp + 2#64).toNat)
              (by rw [CNF.entails_def]; exact fun _ h => h)
              (by rw [hsd.hb.hcv, hsc_nd.hb.hcv]; exact Nat.le_refl _)
              (fun r hr => by
                show r ∈ fullArenaClauseRefs sd
                rw [hsd.hb.hrefs, ← hsc_nd.hb.hrefs]; exact hr)
              (fun _ _ => by rw [hwstk_sd]) hsl_rest'
          c0_hsteps!; exact ihnd (tk_n + 1#64, wp + 2#64, ()) mdj (by dsimp only; omega)
            ⟨sd, by omega, by omega, by omega, hsl_sd, hsd, hmdj⟩) ?_
    intro Jdj_ex hJdj_ex
    refine wp_loop_inv (ts := [i32])
      (fun (dj, ()) md => ∃ sd : FullState, dj.toNat ≤ dsz.toNat ∧
        sd.core.wstk = s_nd.core.wstk ∧
        FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat sd ∧ (FullMem c sd ⋆ R) md)
      (fun (dj, ()) _ => dsz.toNat - dj.toNat)
      (fun Jd hJd => by
        c0_hsteps!; exact hJd (0#32, ()) mnd ⟨s_nd, Nat.zero_le _, rfl, hsc_nd, hm_nd⟩)
      (fun Jd (dj, ()) md ⟨sd, hdj_le, hwstk_sd, hsd, hmd⟩ ihd => ?_)
    c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJdj_ex (true, dj, ()) md ⟨sd, hwstk_sd, hsd, hmd⟩
    have hdj_lt : dj.toNat < dsz.toNat := hc
    have hdj1 : (dj + 1#32).toNat = dj.toNat + 1 := by bv_omega
    have har_sd_nd : sd.core.arena = s_nd.core.arena := hsd.har.trans hsc_nd.har.symm
    obtain ⟨hol_arr, hol_lt⟩ := fidFs_k_lit_lt (p := dref.setWidth 64) hsd.hb har_sd_nd
      (by rw [hdr_z]; exact hdref_ref0) (by rw [hdr_z]; exact hng_d)
      (by rw [hdr_z]; exact hdsz_eq) (by rw [hdr_z]; exact hdr_bd) hdj_lt
    let ol := sd.core.arena[(dref.setWidth 64 + 3#64 + dj.setWidth 64).toNat]'hol_arr
    have hol_vl : ol.toNat < sd.core.vals.length := hsd.hb.vals_lt hol_lt
    have hol_z : (ol.setWidth 64).toNat = ol.toNat := bv_zext32_toNat ol
    have hol_vl_z : (ol.setWidth 64).toNat < sd.core.vals.length := by rw [hol_z]; exact hol_vl
    clear hc; c0_hsplit; · c0_hsteps!; exact hJdj_ex (false, dj, ()) md ⟨sd, hwstk_sd, hsd, hmd⟩
    clear hc; c0_hsteps_nogrp
    refine wp_join_group (ts := [.bool])
      (fun (_dok', ()) m1 => ∃ sd1 : FullState, sd1.core.wstk = s_nd.core.wstk ∧
        FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat sd1 ∧ (FullMem c sd1 ⋆ R) m1)
      (fun _ _ m1 ⟨sd1, hwstk1, hsd1, hm1⟩ => by
        c0_hsteps!; exact ihd (dj + 1#32, ()) m1 (by dsimp only; omega)
          ⟨sd1, by omega, hwstk1, hsd1, hm1⟩) ?_
    intro Jdo hJdo; c0_hsplit; rotate_left 1
    · c0_hsteps!; exact hJdo (true, ()) md ⟨sd, hwstk_sd, hsd, hmd⟩
    clear hc; c0_hsteps_nogrp
    refine fidFs_find_fast_wp Γ hFind rfl hsd.hb hol_lt hmd
      fun ro sr mo hb_r har_r hvl_r htmp_r hlm_r hmc_r hinc_r hwv_r hws_r hwl_r hscr_r hro_lt _
        hmo => ?_
    have hsd1 : FidFsScanInv c F0 F_cur cv0 alen0 fuel0 refs0 s2 sk msz.toNat sr :=
      ⟨hb_r, har_r.trans hsd.har, hvl_r.trans hsd.hvl, htmp_r.trans hsd.htmp,
       hlm_r.trans hsd.hlm, hinc_r.trans hsd.hinc, hscr_r.trans hsd.hscr,
       by rw [hlm_r, htmp_r]; exact hsd.hlmok⟩
    have hwstk_sr : sr.core.wstk = s_nd.core.wstk := hws_r.trans hwstk_sd
    have hro_vl : ro.toNat < sr.core.vals.length := hb_r.vals_lt hro_lt
    have hro_lm : ro.toNat < sr.core.lit_mark.length := hb_r.lm_lt hro_lt
    have hro_z : (ro.setWidth 64).toNat = ro.toNat := bv_zext32_toNat ro
    have hro_vl_z : (ro.setWidth 64).toNat < sr.core.vals.length := by rw [hro_z]; exact hro_vl
    have hro_lm_z : (ro.setWidth 64).toNat < sr.core.lit_mark.length := by rw [hro_z]; exact hro_lm
    c0_hsplit; · c0_hsteps!; exact hJdj_ex (false, dj, ()) mo ⟨sr, hwstk_sr, hsd1, hmo⟩
    clear hc; c0_hsplit
    · clear hc; c0_hsplit
      · c0_hsteps!; exact hJdj_ex (false, dj, ()) mo ⟨sr, hwstk_sr, hsd1, hmo⟩
      · c0_hsteps!; exact hJdo (true, ()) mo ⟨sr, hwstk_sr, hsd1, hmo⟩
    · c0_hsteps!; exact hJdo (true, ()) mo ⟨sr, hwstk_sr, hsd1, hmo⟩

private def fidFs_flush_expr {V : Ty → Type} {L : List Ty → Type}
    (h nlits pW2 pWvec pWstk iInit : V i64) (any_pushed : V .bool) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64]]) (fun Jany => .cons (fun _ => fidFs_finish_dense_prop_expr h) .nil)
    fun Jany =>
  .jnz (.var any_pushed)
    (.group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
       .let_ ⟨.cmp .ult i64, (.var pi.1, (.var nlits, ()))⟩ fun pc1 => .jnz (.var pc1.1)
         (.group (sig := [[]]) (fun Jocc => .cons (fun _ =>
            .let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ()))
            .nil) fun Jocc =>
          ld32 pW2 pi.1 fun cnt =>
          .let_ ⟨.cmp .ugt i32, (.var cnt, (.imm 0, ()))⟩ fun pc2 => .jnz (.var pc2.1)
            (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
             .let_ ⟨.shl i64, (.var pi.1, (.var ps1.1, ()))⟩ fun pw1 =>
             ld32 pWvec pw1.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
             .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps2 =>
             .let_ ⟨.shl i64, (.var pi.1, (.var ps2.1, ()))⟩ fun pw2 =>
             .let_ ⟨.add i64, (.var pw2.1, (.imm 1, ()))⟩ fun pw3 =>
             ld32 pWvec pw3.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
             .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
             .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
               .let_ ⟨.cmp .ult i64, (.var pw.1, (.var wend.1, ()))⟩ fun pwc => .jnz (.var pwc.1)
                 (ld32 pWstk pw.1 fun w0 =>
                  .group (sig := [[i64, i64]]) (fun Jwif => .cons (fun pwif =>
                     .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
                  .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
                  .let_ ⟨.cmp .ne i32, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 => .jnz (.var pm2.1)
                    (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
                     .let_ ⟨.add i64, (.var pWstk, (.var pq1.1, ()))⟩ fun pq2 =>
                     .store (t := i32) (.var w0) (.var pq2.1)
                       (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                        .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                        .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
                    (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
                     .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
                 (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun qs1 =>
                  .let_ ⟨.shl i64, (.var pi.1, (.var qs1.1, ()))⟩ fun q1 =>
                  .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
                  .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
                  .let_ ⟨.add i64, (.var pWvec, (.var q3.1, ()))⟩ fun q4 =>
                  .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
                  .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
                  .store (t := i32) (.var q6.1) (.var q4.1)
                    (.group (sig := [[i64]]) (fun Jwu => .cons (fun _ => .jump Jocc.1 ()) .nil)
                     fun Jwu =>
                     .let_ ⟨.cmp .ult i64, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc =>
                     .jnz (.var qc.1)
                       (.let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu1 =>
                        .load i64 (.var pu1.1) fun wus =>
                        .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                        .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                        .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu4 =>
                        .store (t := i64) (.var pu3.1) (.var pu4.1)
                          (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                             .let_ ⟨.cmp .ult i64, (.var pf.1, (.var wend.1, ()))⟩ fun pfc =>
                             .jnz (.var pfc.1)
                               (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                                .let_ ⟨.add i64, (.var pWstk, (.var pf1.1, ()))⟩ fun pf2 =>
                                .store (t := i32) (.imm 4294967295) (.var pf2.1)
                                  (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                                   .jump Jf.1 (.var pf3.1, ())))
                               (.jump Jwu.1 (.var pf.1, ()))) .nil)
                           fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                       (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
             fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ()))) (.jump Jocc.1 ()))
         (.jump Jany.1 (.var pi.1, ()))) .nil) fun Ji => .jump Ji.1 (.imm 0, ()))
    (.jump Jany.1 (.var iInit, ()))

private theorem fidFs_flush_wp (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" fullDensePropSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {cv0 : Nat} {fuel0 : BitVec 64}
    {s : FullState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {nlits pW2 pWvec pWstk iInit : Val i64} {any_pushed : Bool}
    (hnl : nlits = BitVec.ofNat 64 cv0 <<< (1 : Nat))
    (hW2 : pW2 = c.pWorkStk2) (hWvec : pWvec = c.pWvec) (hWstk : pWstk = c.pWstk)
    (hd : FullDenseInvW c F0 F_cur s) (hcv : s.core.cur_vars = cv0) (hfl : s.core.fuel = fuel0)
    (hrepr : FullCongReprInv F_cur (2 * cv0) s.core.repr) (hm : (FullMem c s ⋆ R) m)
    (hQ : ∀ r s' m', FullDenseInvW c F0 F_cur s' → s'.core.cur_vars = cv0 →
      s'.core.fuel = fuel0 → FullCongReprInv F_cur (2 * cv0) s'.core.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) → (FullMem c s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fidFs_flush_expr c.hdr nlits pW2 pWvec pWstk iInit any_pushed) m := by
  subst hnl hW2 hWvec hWstk
  have hmx := c.hmaxv; have hac := c.harena; have hwc := c.hwcap; unfold dimacsBound at hmx hac hwc
  have hcv_le : cv0 ≤ c.max_vars := by rw [← hcv]; exact hd.1.core_ok.cur_vars_le
  have hnlits_n : (BitVec.ofNat 64 cv0 <<< (1 : Nat)).toNat = 2 * cv0 := by bv_omega
  unfold fidFs_flush_expr; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64]) (fun _ mf => ∃ sf : FullState, FullDenseInvW c F0 F_cur sf ∧
      sf.core.cur_vars = cv0 ∧ sf.core.fuel = fuel0 ∧
      FullCongReprInv F_cur (2 * cv0) sf.core.repr ∧ (FullMem c sf ⋆ R) mf)
    (fun _ ⟨_, ⟨⟩⟩ mf ⟨sf, hdf, hcvf, hflf, hreprf, hmf⟩ =>
      fidFs_finish_dense_prop_wp Γ hDenseProp hdf hcvf hflf hreprf hmf hQ) ?_
  intro Jany hJany; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJany (iInit, ()) m ⟨s, hd, hcv, hfl, hrepr, hm⟩
  clear hc; c0_hsteps_nogrp
  refine wp_loop_inv (ts := [i64]) (fun (li, ()) mf => ∃ s_f : FullState, li.toNat ≤ 2 * cv0 ∧
      FullDenseInvW c F0 F_cur s_f ∧ s_f.core.cur_vars = cv0 ∧ s_f.core.fuel = fuel0 ∧
      FullCongReprInv F_cur (2 * cv0) s_f.core.repr ∧ (FullMem c s_f ⋆ R) mf)
    (fun (li, ()) _ => 2 * cv0 - li.toNat)
    (fun Ji hJi => by
      c0_hsteps!; exact hJi (0#64, ()) m ⟨s, Nat.zero_le _, hd, hcv, hfl, hrepr, hm⟩)
    (fun Ji (li, ()) mf ⟨s_f, hli_le, hd_f, hcv_f, hfl_f, hrepr_f, hmf⟩ ihi => ?_)
  c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJany (li, ()) mf ⟨s_f, hd_f, hcv_f, hfl_f, hrepr_f, hmf⟩
  have hli_lt : li.toNat < 2 * cv0 := by
    have h : li.toNat < (BitVec.ofNat 64 cv0 <<< (1 : Nat)).toNat := hc; omega
  have hli1 : (li + 1#64).toNat = li.toNat + 1 := bv64_add1_lt (by omega)
  have hli_w2 : li.toNat < s_f.scratch.work_stk2.length := by
    rw [hd_f.1.scratch_ok.work_stk2_len]; omega
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := []) (fun () mf2 => ∃ s_f2 : FullState, FullDenseInvW c F0 F_cur s_f2 ∧
      s_f2.core.cur_vars = cv0 ∧ s_f2.core.fuel = fuel0 ∧
      FullCongReprInv F_cur (2 * cv0) s_f2.core.repr ∧ (FullMem c s_f2 ⋆ R) mf2)
    (fun _ ⟨⟩ mf2 ⟨s_f2, hd2, hcv2, hfl2, hrepr2, hmf2⟩ => by
      c0_hsteps!; exact ihi (li + 1#64, ()) mf2 (by dsimp only; omega)
        ⟨s_f2, by omega, hd2, hcv2, hfl2, hrepr2, hmf2⟩) ?_
  intro Jocc hJocc; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJocc () mf ⟨s_f, hd_f, hcv_f, hfl_f, hrepr_f, hmf⟩
  clear hc
  have hli_wv0 : (li <<< BitVec.signExtend 64 1#32).toNat = 2 * li.toNat :=
    bv64_shl_s1 li (by omega)
  have hli_wv1 : (li <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * li.toNat + 1 := by
    rw [BitVec.toNat_add, hli_wv0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hli_wv0_len : (li <<< BitVec.signExtend 64 1#32).toNat < s_f.core.wvec.length := by
    rw [hli_wv0, hd_f.1.core_ok.wvec_len]; omega
  have hli_wv1_len : (li <<< BitVec.signExtend 64 1#32 + 1#64).toNat < s_f.core.wvec.length := by
    rw [hli_wv1, hd_f.1.core_ok.wvec_len]; omega
  have hdw_f := fid_denseWatchesInv hd_f
  have hli_f : li.toNat < 2 * s_f.core.cur_vars := hcv_f ▸ hli_lt
  have hbd_f : fullWatchOffCore s_f.core li.toNat + fullWatchSizeCore s_f.core li.toNat ≤
      c.wcap := by
    have := hdw_f.layout.bounds li.toNat hli_f; have := hd_f.1.core_ok.wlen_le; omega
  let woff :=
    BitVec.setWidth 64 (s_f.core.wvec[(li <<< BitVec.signExtend 64 1#32).toNat]'hli_wv0_len)
  let wsz :=
    BitVec.setWidth 64 (s_f.core.wvec[(li <<< BitVec.signExtend 64 1#32 + 1#64).toNat]'hli_wv1_len)
  have hwoff_n : woff.toNat = fullWatchOffCore s_f.core li.toNat := by
    dsimp only [woff, fullWatchOffCore]; rw [bv_zext32_toNat]
    rw [List.getElem?_eq_getElem (by rw [← hli_wv0]; exact hli_wv0_len), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hli_wv0 _ _)
  have hwsz_n : wsz.toNat = fullWatchSizeCore s_f.core li.toNat := by
    dsimp only [wsz, fullWatchSizeCore]; rw [bv_zext32_toNat]
    rw [List.getElem?_eq_getElem (by rw [← hli_wv1]; exact hli_wv1_len), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hli_wv1 _ _)
  let wend := woff + wsz
  have hwend_n : wend.toNat = woff.toNat + wsz.toNat := by
    dsimp only [wend]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have := hd_f.1.core_ok.cur_vars_le
  have hwend_hc := fid_flush_wend_hc (li := li) (wend := wend) hd_f.1.core_ok.wvec_len
    (by omega) (by omega) (by rw [hwend_n, hwoff_n, hwsz_n])
    (by rw [hd_f.1.core_ok.wvec_len]; bv_omega) (by rw [hd_f.1.core_ok.wvec_len]; bv_omega)
  have hwend_bv := fid_flush_wend_bv (li := li) (wend := wend) hd_f.1.core_ok.wvec_len
    (by omega) (by omega) (by rw [hwend_n, hwoff_n, hwsz_n])
    (by rw [hd_f.1.core_ok.wvec_len]; bv_omega) (by rw [hd_f.1.core_ok.wvec_len]; bv_omega)
  c0_hsteps_nogrp
  let FlushInv (wp wq : Val i64) (mw : Mem 64) : Prop :=
    ∃ wstk1 : List (BitVec 32), woff.toNat ≤ wq.toNat ∧ wq.toNat ≤ wp.toNat ∧
      wp.toNat ≤ wend.toNat ∧ wstk1.length = c.wcap ∧
      (∀ idx, idx < woff.toNat ∨ wp.toNat ≤ idx → wstk1[idx]? = s_f.core.wstk[idx]?) ∧
      DenseWatchSliceOk F_cur s_f.core li.toNat wp.toNat (wend.toNat - wp.toNat) ∧
      DenseWatchSliceOk F_cur { s_f.core with wstk := wstk1 } li.toNat woff.toNat
        (wq.toNat - woff.toNat) ∧
      (FullMem c { s_f with core := { s_f.core with wstk := wstk1 } } ⋆ R) mw
  refine wp_loop_inv (ts := [i64, i64]) (fun (wp, wq, ()) mw => FlushInv wp wq mw)
    (fun (wp, _, ()) _ => wend.toNat - wp.toNat)
    (fun Jw hJw => by
      c0_hsteps!; exact hJw (woff, woff, ()) mf ⟨s_f.core.wstk, Nat.le_refl _, Nat.le_refl _,
        by omega, hd_f.1.core_ok.wstk_len_arr, fun _ _ => rfl,
        by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]
           exact hdw_f.slices li.toNat hli_f,
        by rw [Nat.sub_self]; exact .empty, hmf⟩)
    (fun Jw (wp, wq, ()) mw ⟨wstk1, hwq_lo, hwq_wp, hwp_end, hwl1, hkeep1, hsl_rem,
      hsl_pre, hmw⟩ ihw => ?_)
  c0_hsplit
  · have hwp_lt : wp.toNat < wend.toNat := hwend_hc ▸ hc
    have hwp_arr : wp.toNat < wstk1.length := by omega
    have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 := bv64_add1_lt (by omega)
    clear hc; c0_hsteps_nogrp
    refine wp_join_group (ts := [i64, i64])
      (fun (wp', wq', ()) mw' => wp.toNat < wp'.toNat ∧ FlushInv wp' wq' mw')
      (fun _ ⟨wp', wq', ⟨⟩⟩ mw' ⟨_, hinv⟩ => by
        c0_hsteps!; exact ihw (wp', wq', ()) mw' (by dsimp only; omega) hinv) ?_
    intro Jwif hJwif; c0_hsplit
    · have hwq1 : (wq + 1#64).toNat = wq.toNat + 1 := bv64_add1_lt (by omega)
      have hwq_arr : wq.toNat < wstk1.length := by omega
      have hstep := fid_flush_bin_step hwl1 (by rw [← hwoff_n]; exact hwq_lo) hwq_wp hwp_lt
        (by omega) (by simpa only [hwoff_n] using hkeep1) hsl_rem
        (by simpa only [hwoff_n] using hsl_pre) (List.getElem?_eq_getElem hwp_arr) hc
      clear hc; c0_hsteps!; exact hJwif (wp + 1#64, wq + 1#64, ()) _ ⟨by omega,
        _, by omega, by omega, by omega, hstep.1,
        by rw [hwp1]; simpa only [hwoff_n] using hstep.2.1,
        by rw [hwp1]; exact hstep.2.2.1, by rw [hwq1]; simpa only [hwoff_n] using hstep.2.2.2, hm⟩
    · have hw0_z : (wstk1[wp.toNat]'hwp_arr) &&& 0x80000000#32 = 0#32 := hc
      have hw0_s : s_f.core.wstk[wp.toNat]? = some (wstk1[wp.toNat]'hwp_arr) := by
        rw [← List.getElem?_eq_getElem hwp_arr]
        exact (hkeep1 wp.toNat (Or.inr (Nat.le_refl _))).symm
      obtain ⟨w0', hw0', _, hocc⟩ := fid_denseWatchSlice_step hwp_lt hsl_rem
      rw [hw0_s] at hw0'; cases hw0'; obtain ⟨hwp2_le, _, hrest⟩ := hocc hw0_z
      have hwp2 : (wp + 2#64).toNat = wp.toNat + 2 := bv64_add2_lt (by omega)
      clear hc; c0_hsteps!; exact hJwif (wp + 2#64, wq, ()) mw ⟨by omega,
        wstk1, hwq_lo, by omega, by omega, hwl1,
        fun idx hidx => hkeep1 idx (by rw [hwp2] at hidx; omega), by rw [hwp2]; exact hrest,
        hsl_pre, hmw⟩
  have hwp_eq : wp.toNat = wend.toNat := by rw [hwend_hc] at hc; omega
  clear hc Jw ihw hsl_rem
  have hwv1_s :
      (li <<< BitVec.signExtend 64 1#32 + 1#64).toNat < s_f.core.wvec.length := hli_wv1_len
  let new_sz : Nat := wq.toNat - woff.toNat
  have hnsz_le : new_sz ≤ fullWatchSizeCore s_f.core li.toNat := by omega
  have hset_sz' := fun hidx => fid_flush_set_sz hd_f.1.core_ok.wvec_len (by omega) (by omega)
    hwoff_n hwq_lo (by omega) hidx
  clear hwp_eq hwq_wp hwp_end; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64])
    (fun (_wq', ()) mw2 => ∃ wstk2 : List (BitVec 32), wstk2.length = c.wcap ∧
      (∀ idx, idx < woff.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = s_f.core.wstk[idx]?) ∧
      DenseWatchSliceOk F_cur { s_f.core with wstk := wstk2 } li.toNat woff.toNat new_sz ∧
      (FullMem c { s_f with core := { s_f.core with
        wvec := s_f.core.wvec.set (li <<< BitVec.signExtend 64 1#32 + 1#64).toNat
          (BitVec.ofNat 32 new_sz),
        wstk := wstk2, wusable := s_f.core.wusable + (wend - wq) } } ⋆ R) mw2)
    (fun _ ⟨_wq', ⟨⟩⟩ mw2 ⟨wstk2, hwl2, hout2, hsl2, hmw2⟩ => by
      have hd_f2 := fid_dense_shrink_slice_inv hd_f hli_f hnsz_le hwl2
        (s_f.core.wusable + (wend - wq))
        (by simpa only [hwoff_n, hwend_n, hwsz_n] using hout2) (by simpa only [hwoff_n] using hsl2)
      rw [← hli_wv1] at hd_f2; exact hJocc () mw2 ⟨_, hd_f2, hcv_f, hfl_f, hrepr_f, hmw2⟩)
    (fun Jwu hJwu => by
      c0_hsplit; rotate_left 1
      · have hq_eq : wq = wend := BitVec.eq_of_toNat_eq (by
          dsimp only [new_sz] at hnsz_le; omega)
        have hdz : s_f.core.wusable + (wend - wq) = s_f.core.wusable := by simp [hq_eq]
        c0_hsteps!
        exact hJwu (wq, ()) _ ⟨wstk1, hwl1, fun idx hidx => hkeep1 idx (by omega), hsl_pre,
          (congrArg (fun st => (FullMem c st ⋆ R) _) (by
            dsimp only; congr 1; congr 1
            · exact hdz.symm
            · congr 1
              simp only [show (li <<< (1 : Nat)).toNat = 2 * li.toNat % 2 ^ 64 from by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]]
              exact hset_sz' (by rw [hd_f.1.core_ok.wvec_len]; omega))).mp hm⟩
      clear hc; c0_hsteps_nogrp
      refine wp_loop_inv (ts := [i64])
        (fun (wq2, ()) mw2 => ∃ wstk2 : List (BitVec 32), wq.toNat ≤ wq2.toNat ∧
          wq2.toNat ≤ wend.toNat ∧ wstk2.length = c.wcap ∧
          (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = wstk1[idx]?) ∧
          (FullMem c { s_f with core := { s_f.core with
            wvec := s_f.core.wvec.set (li <<< BitVec.signExtend 64 1#32 + 1#64).toNat
              (BitVec.ofNat 32 new_sz),
            wstk := wstk2, wusable := s_f.core.wusable + (wend - wq) } } ⋆ R) mw2)
        (fun (wq2, ()) _ => wend.toNat - wq2.toNat)
        (fun Jf hJf => by
          c0_hsteps!
          exact hJf (wq, ()) _ ⟨wstk1, Nat.le_refl _, by omega, hwl1, fun _ _ => rfl,
            (congrArg (fun st => (FullMem c st ⋆ R) _) (by
              dsimp only; congr 1; congr 1
              · congr 1
                simp only [show (li <<< (1 : Nat)).toNat = 2 * li.toNat % 2 ^ 64 from by
                  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]]
                exact hset_sz' (by rw [hd_f.1.core_ok.wvec_len]; omega))).mp hm⟩)
        (fun Jf (wq2, ()) mw2 ⟨wstk2, hq2_lo, hq2_end, hwl2, hkeep2, hmw2⟩ ihf => ?_)
      c0_hsplit
      · have hq2_lt : wq2.toNat < wend.toNat := hwend_hc ▸ hc
        have hq2_arr : wq2.toNat < wstk2.length := by omega
        have hq21 : (wq2 + 1#64).toNat = wq2.toNat + 1 := bv64_add1_lt (by omega)
        clear hc; c0_hsteps!; exact ihf (wq2 + 1#64, ()) _ (by dsimp only; omega)
          ⟨_, by omega, by omega, by simp [hwl2],
           fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hkeep2 idx hidx, hm⟩
      · have hq2_eq : wq2.toNat = wend.toNat := by rw [hwend_hc] at hc; omega
        have hsl2 : DenseWatchSliceOk F_cur { s_f.core with wstk := wstk2 } li.toNat woff.toNat
            new_sz :=
          DenseWatchSliceOk.relocate (k := { s_f.core with wstk := wstk1 })
            (k' := { s_f.core with wstk := wstk2 }) (p := woff.toNat) (p' := woff.toNat)
            (by rw [CNF.entails_def]; exact fun _ h => h) (Nat.le_refl _) (fun _ r => r)
            (fun idx hidx => by
              have hi : woff.toNat + idx < wq.toNat := by omega
              simp [hkeep2 (woff.toNat + idx) (Or.inl hi)]) hsl_pre
        c0_hsteps!; exact hJwu (wq2, ()) mw2 ⟨wstk2, hwl2,
          fun idx hidx => by rw [hkeep2 idx (by omega), hkeep1 idx (by omega)], hsl2, hmw2⟩)

private def fidFs_pass2_expr {V : Ty → Type} {L : List Ty → Type}
    (h nlits tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec _pWstk ncand ticksInit
      wstkInit cv64 iInit : V i64)
    (reduceKLoop : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i32 → V i32 →
      L [.bool, .bool, .bool, i32, i32] → Expr V L [i64])
    (clearLmLoop : V i64 → V i64 → V i32 → Expr V L [i64] → Expr V L [i64])
    (subLoop : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 →
      V i32 → V i32 → V i32 → V i32 → V .bool →
      (Tup V [i64, i32, i32, i32, .bool] → Expr V L [i64]) → Expr V L [i64]) :
    Expr V L [i64] :=
  let markGarb (cref chdr csz : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun pm1 =>
    .let_ ⟨.mul i64, (.var pm1.1, (.imm 4, ()))⟩ fun pm2 =>
    .let_ ⟨.add i64, (.var pArena, (.var pm2.1, ()))⟩ fun pm3 =>
    .let_ ⟨.or i32, (.var chdr, (.imm 524288, ()))⟩ fun pm4 =>
    .store (t := i32) (.var pm4.1) (.var pm3.1)
      (.let_ ⟨.add i64, (.var h, (.imm 472, ()))⟩ fun pg1 => .load i64 (.var pg1.1) fun ldg =>
       .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
       .let_ ⟨.zext 32 64, (.var csz, ())⟩ fun pg3 =>
       .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
       .let_ ⟨.add i64, (.var h, (.imm 472, ()))⟩ fun pg5 =>
       .store (t := i64) (.var pg4.1) (.var pg5.1) k)
  .group (sig := [[i64, i64, .bool, .bool, i64]]) (fun Js => .cons (fun p40 =>
    .group (sig := [[]]) (fun Js1 => .cons (fun _ =>
       fidFs_flush_expr h nlits pW2 pWvec p40.1 iInit p40.2.2.2.1) .nil) fun Js1 =>
    .let_ ⟨.cmp .ult i64, (.var p40.2.2.2.2.1, (.var ncand, ()))⟩ fun pc1 => .jnz (.var pc1.1)
      (.let_ ⟨.cmp .ult i64, (.var p40.2.1, (.var tl, ()))⟩ fun pc2 => .jnz (.var pc2.1)
         (.let_ ⟨.add i64, (.var h, (.imm 1024, ()))⟩ fun pa1 => .load i64 (.var pa1.1) fun ld13 =>
          .let_ ⟨.cmp .eq i64, (.var ld13, (.imm 0, ()))⟩ fun pc3 => .jnz (.var pc3.1)
            (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
             .let_ ⟨.shl i64, (.var p40.2.2.2.2.1, (.var ps1.1, ()))⟩ fun p46 =>
             .let_ ⟨.add i64, (.var p46.1, (.imm 1, ()))⟩ fun p47 =>
             .let_ ⟨.mul i64, (.var p47.1, (.imm 4, ()))⟩ fun p48 =>
             .let_ ⟨.add i64, (.var pScr, (.var p48.1, ()))⟩ fun p49 =>
               .load i32 (.var p49.1) fun cref =>
             .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p50 =>
             .let_ ⟨.mul i64, (.var p50.1, (.imm 4, ()))⟩ fun p51 =>
             .let_ ⟨.add i64, (.var pArena, (.var p51.1, ()))⟩ fun p52 =>
               .load i32 (.var p52.1) fun chdr =>
             .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p53 =>
             .let_ ⟨.add i64, (.var p53.1, (.imm 2, ()))⟩ fun p54 =>
             .let_ ⟨.mul i64, (.var p54.1, (.imm 4, ()))⟩ fun p55 =>
             .let_ ⟨.add i64, (.var pArena, (.var p55.1, ()))⟩ fun p56 =>
               .load i32 (.var p56.1) fun csz =>
             .let_ ⟨.add i64, (.var p40.2.1, (.imm 1, ()))⟩ fun p57 =>
             .group (sig := [[]]) (fun Js2 => .cons (fun _ =>
                .let_ ⟨.add i64, (.var p40.2.2.2.2.1, (.imm 1, ()))⟩ fun pci1 =>
                .jump Js.1 (.var p40.1, (.var p57.1, (.var p40.2.2.1, (.var p40.2.2.2.1,
                  (.var pci1.1, ())))))) .nil) fun Js2 =>
             .let_ ⟨.and i32, (.var chdr, (.imm 524288, ()))⟩ fun p58 =>
             .let_ ⟨.cmp .ne i32, (.var p58.1, (.imm 0, ()))⟩ fun p59 =>
             .jnz (.var p59.1) (.jump Js2.1 ())
               (.let_ ⟨.cmp .ult i32, (.var csz, (.imm 3, ()))⟩ fun p60 =>
                .jnz (.var p60.1) (.jump Js2.1 ())
                  (.let_ ⟨.and i32, (.var chdr, (.imm 4194304, ()))⟩ fun p61 =>
                   .let_ ⟨.cmp .ne i32, (.var p61.1, (.imm 0, ()))⟩ fun p62 =>
                   .group (sig := [[.bool, .bool, .bool, i32, i32]]) (fun Js3 => .cons (fun p63 =>
                      .group (sig := [[]]) (fun Js4 => .cons (fun _ =>
                         clearLmLoop pLitMark pTmp p63.2.2.2.1
                           (markGarb cref chdr csz
                              (.let_ ⟨.add i64, (.var p40.2.2.2.2.1, (.imm 1, ()))⟩ fun pci1 =>
                               .jump Js.1 (.var p40.1, (.var p57.1, (.var p40.2.2.1,
                                 (.var p40.2.2.2.1, (.var pci1.1, ())))))))) .nil) fun Js4 =>
                      .jnz (.var p63.1) (.jump Js4.1 ()) (.jnz (.var p63.2.1) (.jump Js4.1 ())
                        (.jnz (.var p63.2.2.1)
                          (clearLmLoop pLitMark pTmp p63.2.2.2.1
                             (.let_ ⟨.add i64, (.var p40.2.2.2.2.1, (.imm 1, ()))⟩ fun pci1 =>
                              .jump Js.1 (.var p40.1, (.var p57.1, (.var p40.2.2.1,
                                (.var p40.2.2.2.1, (.var pci1.1, ())))))))
                          (.let_ ⟨.cmp .eq i32, (.var p63.2.2.2.1, (.imm 0, ()))⟩ fun p64 =>
                           .jnz (.var p64.1)
                             (.let_ ⟨.add i64, (.var h, (.imm 1024, ()))⟩ fun pi1 =>
                              .store (t := i64) (.imm 1) (.var pi1.1) (.ret (.imm 20, ())))
                             (.let_ ⟨.cmp .eq i32, (.var p63.2.2.2.1, (.imm 1, ()))⟩ fun p65 =>
                              .jnz (.var p65.1)
                                (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu1 =>
                                 .let_ ⟨.mul i64, (.var pu1.1, (.imm 4, ()))⟩ fun pu2 =>
                                 .let_ ⟨.add i64, (.var pTmp, (.var pu2.1, ()))⟩ fun pu3 =>
                                 .load i32 (.var pu3.1) fun u0 =>
                                 .let_ ⟨.zext 32 64, (.var u0, ())⟩ fun pu4 =>
                                 .let_ ⟨.add i64, (.var pLitMark, (.var pu4.1, ()))⟩ fun pu5 =>
                                 .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pu6 =>
                                 .store (t := i8) (.var pu6.1) (.var pu5.1)
                                   (markGarb cref chdr csz
                                      (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu7 =>
                                       .let_ ⟨.mul i64, (.var pu7.1, (.imm 4, ()))⟩ fun pu8 =>
                                       .let_ ⟨.add i64, (.var pTmp, (.var pu8.1, ()))⟩ fun pu9 =>
                                       .load i32 (.var pu9.1) fun u0b =>
                                       .call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool])
                                         (Arg.var h, (Arg.var u0b, ())) fun pok =>
                                       .jnz (.var pok.1)
                                         (.let_ ⟨.add i64, (.var p40.2.2.2.2.1, (.imm 1, ()))⟩
                                            fun pci1 =>
                                          .jump Js.1 (.var p40.1, (.var p57.1, (.var p40.2.2.1,
                                            (.var p40.2.2.2.1, (.var pci1.1, ()))))))
                                         (.ret (.imm 20, ())))))
                                (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pl1 =>
                                 .let_ ⟨.mul i64, (.var pl1.1, (.imm 4, ()))⟩ fun pl2 =>
                                 .let_ ⟨.add i64, (.var pTmp, (.var pl2.1, ()))⟩ fun pl3 =>
                                 .load i32 (.var pl3.1) fun lr0 =>
                                 .let_ ⟨.zext 32 64, (.var lr0, ())⟩ fun pl4 =>
                                 .let_ ⟨.mul i64, (.var pl4.1, (.imm 4, ()))⟩ fun pl5 =>
                                 .let_ ⟨.add i64, (.var pW2, (.var pl5.1, ()))⟩ fun pl6 =>
                                 .load i32 (.var pl6.1) fun lcnt0 =>
                                 subLoop pRepr pArena pVals pLitMark pTmp pW2 pWvec p40.1 tl p57.1
                                   p63.2.2.2.1 cref lr0 lcnt0 p62.1 fun p72 =>
                                 clearLmLoop pLitMark pTmp p63.2.2.2.1
                                   (.group (sig := [[i64, .bool, .bool]]) (fun Jfin => .cons
                                      (fun pfin =>
                                       .let_ ⟨.add i64, (.var p40.2.2.2.2.1, (.imm 1, ()))⟩
                                         fun pci1 =>
                                       .jump Js.1 (.var pfin.1, (.var p72.1, (.var pfin.2.1,
                                         (.var pfin.2.2.1, (.var pci1.1, ())))))) .nil)
                                    fun Jfin =>
                                    .jnz (.var p72.2.2.2.2.1)
                                      (markGarb cref chdr csz
                                         (.jump Jfin.1 (.var p40.1, (.var p40.2.2.1,
                                           (.var p40.2.2.2.1, ())))))
                                      (.group (sig := [[i64, .bool, .bool]]) (fun Jo2 => .cons
                                         (fun po => .jump Jfin.1 (.var po.1, (.var po.2.1,
                                           (.var po.2.2.1, ())))) .nil) fun Jo2 =>
                                       .jnz (.var p40.2.2.1)
                                         (.group (sig := [[i32]]) (fun Jt => .cons (fun pt =>
                                            .let_ ⟨.or i32, (.imm 536870912, (.var pt.1, ()))⟩
                                              fun w1 =>
                                            .let_ ⟨.and i32, (.var p63.2.2.2.1,
                                              (.imm 536870911, ()))⟩ fun w2 =>
                                            .let_ ⟨.or i32, (.var w1.1, (.var w2.1, ()))⟩ fun w0p =>
                                            .group (sig := [[i64, .bool, .bool]]) (fun Jw => .cons
                                              (fun pw => .jump Jo2.1 (.var pw.1, (.var pw.2.1,
                                                (.var pw.2.2.1, ())))) .nil) fun Jw =>
                                            .call "kissat_push_watch"
                                              (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                                              (Arg.var h, (Arg.var p72.2.2.1, (Arg.var w0p.1,
                                              (Arg.var cref, (Arg.imm 2, ()))))) fun pok =>
                                            .jnz (.var pok.1)
                                              (.let_ ⟨.add i64, (.var h, (.imm 120, ()))⟩ fun pw1 =>
                                               .load i64 (.var pw1.1) fun wstk' =>
                                               .let_ ⟨.zext 32 64, (.var p72.2.2.1, ())⟩ fun pr1 =>
                                               .let_ ⟨.mul i64, (.var pr1.1, (.imm 4, ()))⟩
                                                 fun pr2 =>
                                               .let_ ⟨.add i64, (.var pW2, (.var pr2.1, ()))⟩
                                                 fun pr3 =>
                                               .let_ ⟨.zext 32 64, (.var p72.2.2.1, ())⟩ fun pr4 =>
                                               .let_ ⟨.mul i64, (.var pr4.1, (.imm 4, ()))⟩
                                                 fun pr5 =>
                                               .let_ ⟨.add i64, (.var pW2, (.var pr5.1, ()))⟩
                                                 fun pr6 =>
                                               .load i32 (.var pr6.1) fun oc =>
                                               .let_ ⟨.add i32, (.var oc, (.imm 1, ()))⟩ fun oc1 =>
                                               .store (t := i32) (.var oc1.1) (.var pr3.1)
                                                 (.jump Jw.1 (.var wstk', (.var p40.2.2.1,
                                                   (.imm true, ())))))
                                              (.jump Jw.1 (.var p40.1, (.imm false,
                                                (.var p40.2.2.2.1, ()))))) .nil) fun Jt =>
                                          .jnz (.var p62.1) (.jump Jt.1 (.imm 1073741824, ()))
                                            (.jump Jt.1 (.imm 0, ())))
                                         (.jump Jo2.1 (.var p40.1, (.var p40.2.2.1,
                                           (.var p40.2.2.2.1, ())))))))))))) .nil)
                   fun Js3 => reduceKLoop pRepr pArena pVals pLitMark pTmp cv64 cref csz Js3.1)))
            (.jump Js1.1 ())) (.jump Js1.1 ())) (.jump Js1.1 ())) .nil)
  fun Js => .jump Js.1 (.var wstkInit, (.var ticksInit, (.imm true, (.imm false, (.imm 0, ())))))

private theorem fidFs_pass2_wp (Γ : Env) (hAddUnit : Γ.Has "kissat_assign_unit" fullAddUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" Spec.fullCongFindSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" fullWatchPushSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" fullDensePropSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {cv0 alen0 : Nat} {fuel0 : BitVec 64}
    {refs0 : List Nat} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {sio : FullState}
    {mio : Mem 64} {nlits tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec pWstk ncand
      ticksInit wstkInit iInit : Val i64}
    (hnl : nlits = BitVec.ofNat 64 cv0 <<< (1 : Nat))
    (hRepr : pRepr = c.pRepr) (hAr : pArena = c.pArena) (hVals : pVals = c.pVals)
    (hLm : pLitMark = c.pLitMark) (hTmp : pTmp = c.pTmp) (hScr : pScr = c.pScratchBuf)
    (hW2 : pW2 = c.pWorkStk2) (hWvec : pWvec = c.pWvec) (hWstk : pWstk = c.pWstk)
    (hwinit : wstkInit = c.pWstk) (hnc_gt1 : 1 < ncand.toNat)
    (hnc_le : ncand.toNat ≤ c.scratch_cap / 2)
    (htk_le : ticksInit.toNat ≤ tl.toNat) (htl_le : tl.toNat ≤ 0x7FFFFFFFFFFFFFFF)
    (hdio : FullDenseInvW c F0 F_cur sio) (hcvo : sio.core.cur_vars = cv0)
    (halo : sio.core.arena_len = alen0) (hflo : sio.core.fuel = fuel0)
    (hrefso : fullArenaClauseRefs sio = refs0)
    (hrepro : FullCongReprInv F_cur (2 * cv0) sio.core.repr)
    (hpairso : CongPairsOk (fun _ cr => cr.toNat ∈ refs0) sio.scratch.scratch_buf ncand.toNat)
    (hmio : (FullMem c sio ⋆ R) mio)
    (hQ : ∀ r s' m', FullDenseInvW c F0 F_cur s' → s'.core.cur_vars = cv0 →
      s'.core.fuel = fuel0 → FullCongReprInv F_cur (2 * cv0) s'.core.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) → (FullMem c s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fidFs_pass2_expr c.hdr nlits tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec
      pWstk ncand ticksInit wstkInit (BitVec.ofNat 64 cv0) iInit
      (fun a b d e f g cref csz J => fidFs_reduce_k_expr a b d e f g cref csz J)
      fidFs_clearLm_expr fidFs_subsumption_expr) mio := by
  subst hnl hRepr hAr hVals hLm hTmp hScr hW2 hWvec hWstk hwinit
  have hmx := c.hmaxv; have hac := c.harena; have hwc := c.hwcap; have hsc := c.hscr
  unfold dimacsBound at hmx hac hwc hsc
  have hcv_le : cv0 ≤ c.max_vars := by rw [← hcvo]; exact hdio.1.core_ok.cur_vars_le
  unfold fidFs_pass2_expr
  refine wp_loop_inv (ts := [i64, i64, .bool, .bool, i64])
    (fun (wstk_c, tk2, _can_p, _any_p, ci, ()) m2 => ∃ s2 : FullState, wstk_c = c.pWstk ∧
      ci.toNat ≤ ncand.toNat ∧ tk2.toNat ≤ tl.toNat ∧ FullDenseInvW c F0 F_cur s2 ∧
      s2.core.cur_vars = cv0 ∧ s2.core.arena_len = alen0 ∧ s2.core.fuel = fuel0 ∧
      fullArenaClauseRefs s2 = refs0 ∧ FullCongReprInv F_cur (2 * cv0) s2.core.repr ∧
      CongPairsOk (fun _ cr => cr.toNat ∈ refs0) s2.scratch.scratch_buf ncand.toNat ∧
      (FullMem c s2 ⋆ R) m2)
    (fun (_, _, _, _, ci, ()) _ => ncand.toNat - ci.toNat) ?_
    (fun Jc2 (wstk_c, tk2, can_p, any_p, ci, ()) m2 ⟨s2, hw_eq, hci_le, htk2_le, hd2, hcv2,
      hal2, hfl2, hrefs2, hrepr2, hpairs2, hm2⟩ ihc2 => ?_)
  · intro Jc2 hJc2; c0_hsteps!; exact hJc2 (c.pWstk, ticksInit, true, false, 0#64, ()) mio
      ⟨sio, rfl, Nat.zero_le _, htk_le, hdio, hcvo, halo, hflo, hrefso, hrepro, hpairso, hmio⟩
  subst hw_eq; c0_hsteps_nogrp
  refine wp_join_group (ts := []) (fun () mf => ∃ sf : FullState, FullDenseInvW c F0 F_cur sf ∧
      sf.core.cur_vars = cv0 ∧ sf.core.fuel = fuel0 ∧
      FullCongReprInv F_cur (2 * cv0) sf.core.repr ∧ (FullMem c sf ⋆ R) mf)
    (fun _ ⟨⟩ mf ⟨sf, hdf, hcvf, hflf, hreprf, hmf⟩ =>
      fidFs_flush_wp Γ hDenseProp rfl rfl rfl rfl hdf hcvf hflf hreprf hmf hQ) ?_
  intro Jexit2 hJexit2
  have hpass2_exit : Jexit2 () m2 := hJexit2 () m2 ⟨s2, hd2, hcv2, hfl2, hrepr2, hm2⟩
  c0_hsplit; rotate_left 1; · c0_hsteps!; exact hpass2_exit
  have hci_lt : ci.toNat < ncand.toNat := hc
  have hci1_n : (ci + 1#64).toNat = ci.toNat + 1 := by bv_omega
  clear hc; c0_hsplit; rotate_left 1; · c0_hsteps!; exact hpass2_exit
  have htk2_lt : tk2.toNat < tl.toNat := hc
  have htk21_n : (tk2 + 1#64).toNat = tk2.toNat + 1 := by bv_omega
  clear hc; c0_hsplit; rotate_left 1; · c0_hsteps!; exact hpass2_exit
  have hinc2 : s2.core.inconsistent = 0#64 := hc
  clear hc Jexit2 hJexit2 hpass2_exit
  have hci21_n : ((ci <<< BitVec.signExtend 64 1#32) + 1#64).toNat = 2 * ci.toNat + 1 := by
    rw [BitVec.toNat_add, bv64_shl_s1 ci (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hscr_len2 := hd2.1.scratch_ok.scratch_buf_len
  have hci21_arr : ((ci <<< BitVec.signExtend 64 1#32) + 1#64).toNat <
      s2.scratch.scratch_buf.length := by rw [hci21_n]; omega
  let cref := s2.scratch.scratch_buf[((ci <<< BitVec.signExtend 64 1#32) + 1#64).toNat]'hci21_arr
  have hci21_c0 : (ci <<< (1 : Nat) + (1 : BitVec 64)).toNat =
      ((ci <<< BitVec.signExtend 64 1#32) + 1#64).toNat := by bv_omega
  have hcref_c0 : s2.scratch.scratch_buf[(ci <<< (1 : Nat) +
      (1 : BitVec 64)).toNat]'(hci21_c0 ▸ hci21_arr) = cref := list_getElem_congr hci21_c0 _ _
  have hcref_ref0 : cref.toNat ∈ refs0 := by
    have h := hpairs2 ci.toNat hci_lt
    have h21_lt : 2 * ci.toNat + 1 < s2.scratch.scratch_buf.length := by
      omega
    rw [List.getElem?_eq_getElem h21_lt, Option.getD_some] at h
    dsimp only [cref]; rwa [list_getElem_congr hci21_n hci21_arr h21_lt]
  have hcref_ref : cref.toNat ∈ fullArenaClauseRefs s2 := hrefs2.symm ▸ hcref_ref0
  obtain ⟨hb_2, hlm_2⟩ := FidFsBaseOk.of_dense hd2 hcv2 hal2 hfl2 hrefs2 hrepr2
  obtain ⟨hcr_arr0, hcr_arr2, hcr2_n, hcr_bd0⟩ := hb_2.cr_ar hcref_ref0
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := bv_zext32_toNat cref
  have hcr_arr0_z : (cref.setWidth 64).toNat < s2.core.arena.length := by rw [hcr_z]; exact hcr_arr0
  let chdr := s2.core.arena[(cref.setWidth 64).toNat]'hcr_arr0_z
  let csz := s2.core.arena[(cref.setWidth 64 + 2#64).toNat]'hcr_arr2
  have hchdr_eq : chdr = s2.core.arena[cref.toNat]'hcr_arr0 := list_getElem_congr hcr_z _ _
  have hcsz_eq : fullArenaClauseSizeCore s2.core cref.toNat = csz.toNat := by
    unfold fullArenaClauseSizeCore; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hcr2_n.symm _ _)
  c0_hsteps_nogrp
  refine wp_join_group (ts := []) (fun () msk => msk = m2)
    (fun _ ⟨⟩ msk hmsk => by
      c0_hsteps!; exact ihc2 (c.pWstk, tk2 + 1#64, can_p, any_p, ci + 1#64, ()) msk
        (by dsimp only; omega)
        ⟨s2, rfl, by omega, by omega, hd2, hcv2, hal2, hfl2, hrefs2, hrepr2, hpairs2, hmsk ▸ hm2⟩)
    ?_
  intro Jskip2 hJskip2; c0_hsplit; · clear hc; c0_hsteps!; exact hJskip2 () m2 rfl
  have hci_idx : (2 * ci.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 =
      ((ci <<< BitVec.signExtend 64 1#32) + 1#64).toNat := by
    rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact hci21_n.symm
  have hcgarb0 : (chdr &&& 0x00080000#32) = 0#32 := by
    exact (by simpa only [chdr, cref, list_getElem_congr hci_idx (hci_idx ▸ hci21_arr) hci21_arr,
      list_getElem_congr hcr_z.symm hcr_arr0 hcr_arr0_z] using hc : (chdr &&& 524288) = 0)
  clear hc; c0_hsplit; · clear hc; c0_hsteps!; exact hJskip2 () m2 rfl
  clear Jskip2 hJskip2
  have hcsz3 : 3 ≤ csz.toNat := by
    have hcr_rfl : s2.scratch.scratch_buf[((ci <<< BitVec.signExtend 64 1#32) +
      1#64).toNat]'hci21_arr = cref := rfl
    have hcr2_hc : (cref.toNat + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 =
        (cref.setWidth 64 + 2#64).toNat := by
      rw [show BitVec.toNat (2 : BitVec 64) = 2 from rfl]; bv_omega
    simpa only [csz, hcr_rfl, list_getElem_congr hci_idx (hci_idx ▸ hci21_arr) hci21_arr,
      list_getElem_congr hcr2_hc (hcr2_hc ▸ hcr_arr2) hcr_arr2,
      show BitVec.toNat (3 : BitVec 32) = 3 from rfl, Nat.not_lt] using hc
  have hng_c2 : fullArenaClauseGarb s2 cref.toNat = false := by
    unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
    rw [List.getElem?_eq_getElem hcr_arr0, Option.getD_some, ← hchdr_eq]
    exact fid_garb_false_of_and hcgarb0
  have hcsz_cv : csz.toNat ≤ cv0 := by
    rw [← hcv2, ← hcsz_eq]
    exact fullArenaClauseSize_le_cur_vars hd2.1 hd2.2.1 hd2.2.2.2.1 hcref_ref hng_c2
  have hcr_bd : cref.toNat + 3 + csz.toNat ≤ alen0 := by rw [← hcsz_eq]; exact hcr_bd0
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := [.bool, .bool, .bool, i32, i32])
    (fun (sat, taut, ovf, msz, _k, ()) mk => ∃ sk : FullState,
      FidFsBaseOk c F0 F_cur cv0 alen0 fuel0 refs0 sk ∧ sk.core.arena = s2.core.arena ∧
      sk.core.vals = s2.core.vals ∧ sk.core.inconsistent = 0#64 ∧ sk.scratch = s2.scratch ∧
      msz.toNat ≤ cv0 ∧ (∀ j < msz.toNat, (sk.core.tmp[j]?.getD 0#32).toNat < 2 * cv0) ∧
      (∀ l < 2 * c.max_vars, sk.core.lit_mark[l]?.getD 0#8 = 0#8 ∨
        (∃ j < msz.toNat, (sk.core.tmp[j]?.getD 0#32).toNat = l ∧ l < 2 * cv0)) ∧
      (sat = false → taut = false → ovf = false →
        ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → ∀ j < csz.toNat,
          evalLitVal α (sk.core.arena[cref.toNat + 3 + j]?.getD 0#32).toNat = true →
          ∃ q < msz.toNat, evalLitVal α (sk.core.tmp[q]?.getD 0#32).toNat = true) ∧
      (FullMem c sk ⋆ R) mk)
    ?_ (fun Jk2_ex hJk2_ex => fidFs_reduce_k_wp Γ hFind rfl rfl rfl rfl rfl rfl hb_2 hinc2 hlm_2
      hcref_ref0 hng_c2 hcsz_eq hcr_bd hm2 fun sat taut ovf msz k_r mk h =>
        hJk2_ex (sat, taut, ovf, msz, k_r, ()) mk h)
  rintro _ ⟨sat, taut, ovf, msz, _k, ⟨⟩⟩ mk
    ⟨sk, hbk, hark, hvlk, hinck, hscrk, hmsz_cv, htmp_lt, hlm_ok, hsem_ok, hmk⟩
  c0_hsteps_nogrp
  refine wp_join_group (ts := []) (fun () mm => mm = mk ∧ (sat = true ∨ taut = true))
    (fun _ ⟨⟩ mm ⟨hmm, _⟩ => by
      refine fidFs_clearLm_wp Γ rfl rfl (hmm ▸ hmk) hbk hark rfl hscrk hmsz_cv htmp_lt
        (fidFs_lm_clear_from_zero hlm_ok)
        fun sc _ _ harc _ hscrc hdc hcvc halc hflc hrefsc hreprc hm => ?_
      have hcr_c : cref.toNat < sc.core.arena.length := by rw [harc]; exact hcr_arr0
      have hchdr_c : sc.core.arena[cref.toNat]'hcr_c = chdr := by
        rw [hchdr_eq]; exact list_eq_getElem_congr harc _ _
      c0_hsteps!
      obtain ⟨hd_mg, hmg_refs⟩ := fid_fs_markGarb_dense' hdc (hrefsc.symm ▸ hcref_ref0) hcr_c
        (sc.core.arena_garbage + 3#64 + csz.setWidth 64)
      rw [hchdr_c] at hd_mg hmg_refs
      exact ihc2 (c.pWstk, tk2 + 1#64, can_p, any_p, ci + 1#64, ()) _ (by dsimp only; omega)
        ⟨_, rfl, by omega, by omega, hd_mg, hcvc, halc, hflc, hmg_refs.trans hrefsc, hreprc,
         hscrc.symm ▸ hpairs2,
         by simpa only [hcref_c0, hcr_z, ← hchdr_eq, show (csz : BitVec 32) =
             s2.core.arena[(cref.setWidth 64 + (2 : BitVec 64)).toNat]'hcr_arr2 from rfl,
             show (3#64 : BitVec 64) = 3 from rfl, show (2#64 : BitVec 64) = 2 from rfl,
             show (0x00080000#32 : BitVec 32) = 524288 from rfl] using hm⟩) ?_
  intro Jst2 hJst2; c0_hsplit; · c0_hsteps!; exact hJst2 () mk ⟨rfl, Or.inl hc⟩
  have hsat_f : sat = false := hc; clear hc; c0_hsplit
  · c0_hsteps!; exact hJst2 () mk ⟨rfl, Or.inr hc⟩
  have htaut_f : taut = false := hc; clear hc Jst2 hJst2; c0_hsplit
  · clear hc; refine fidFs_clearLm_wp Γ rfl rfl hmk hbk hark rfl hscrk hmsz_cv htmp_lt
      (fidFs_lm_clear_from_zero hlm_ok)
      fun sc mc _ _ _ hscrc hdc hcvc halc hflc hrefsc hreprc hmc => by
        c0_hsteps!; exact ihc2 (c.pWstk, tk2 + 1#64, can_p, any_p, ci + 1#64, ()) mc
          (by dsimp only; omega) ⟨sc, rfl, by omega, by omega, hdc, hcvc, halc, hflc, hrefsc,
          hreprc, hscrc.symm ▸ hpairs2, hmc⟩
  have hovf_f : ovf = false := hc; clear hc; c0_hsplit
  · have hmsz0 : msz.toNat = 0 := by have := hc; bv_omega
    obtain ⟨hdk, hcvk, _, hflk, hrefsk, hreprk⟩ := hbk.to_dense fun l hl =>
      (hlm_ok l hl).elim id fun ⟨j, hj, _⟩ => by omega
    have hcr_k : cref.toNat < sk.core.arena.length := by rw [hark]; exact hcr_arr0
    have hng_k : fullArenaClauseGarb sk cref.toNat = false := by
      unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
      rw [List.getElem?_eq_getElem hcr_k, Option.getD_some,
        list_eq_getElem_congr hark hcr_k hcr_arr0, ← hchdr_eq]; exact fid_garb_false_of_and hcgarb0
    have hsz_k : fullArenaClauseSizeCore sk.core cref.toNat = csz.toNat := by
      unfold fullArenaClauseSizeCore; rw [hark, ← hcsz_eq]; rfl
    have hu_cur : (cnfOfClauses F_cur).Unsat :=
      fidFs_msz0_unsat hdk.1 hdk.2.1 (hrefsk.symm ▸ hcref_ref0) hng_k hsz_k fun α hα j hj hl => by
        obtain ⟨q, hq, _⟩ := hsem_ok hsat_f htaut_f hovf_f α hα j hj hl; omega
    clear hc; c0_hsteps!; exact hQ 20#64 _ _ (fid_denseInvW_with_inc hdk hu_cur 1#64) hcvk hflk
      hreprk (Or.inr rfl) (fun _ => hdk.2.1.ext_sound.2 hu_cur) ‹_›
  have hmsz_ne0 : msz.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  clear hc; c0_hsplit
  · have hmsz1 : msz.toNat = 1 := by have := hc; bv_omega
    have h0_tmp : 0 < sk.core.tmp.length := by have := hbk.hlen.core_ok.tmp_len_arr; omega
    let u0 := sk.core.tmp[0]'h0_tmp
    have hu0_lt : u0.toNat < 2 * cv0 := by
      have h := htmp_lt 0 (by omega); rwa [List.getElem?_eq_getElem h0_tmp, Option.getD_some] at h
    have hu0_lm : u0.toNat < sk.core.lit_mark.length := hbk.lm_lt hu0_lt
    have hu0_z : (u0.setWidth 64).toNat = u0.toNat := bv_zext32_toNat u0
    have hcr_k : cref.toNat < sk.core.arena.length := by rw [hark]; exact hcr_arr0
    have hchdr_k : sk.core.arena[cref.toNat]'hcr_k = chdr := by
      rw [hchdr_eq]; exact list_eq_getElem_congr hark _ _
    have hlm1 : ∀ l < 2 * c.max_vars, (sk.core.lit_mark.set u0.toNat 0#8)[l]?.getD 0#8 = 0#8 :=
      fidFs_lm_clear_done (msz := 1) (tmp := sk.core.tmp)
        (fidFs_lm_clear_step (k := 0) (by omega) h0_tmp hu0_lm
          (fidFs_lm_clear_from_zero (hmsz1 ▸ hlm_ok)))
    let sk_cl : FullState :=
      { sk with core := { sk.core with lit_mark := sk.core.lit_mark.set u0.toNat 0#8 } }
    have hbk_cl := hbk.with_lm (lm' := sk.core.lit_mark.set u0.toNat 0#8)
      (by simp [hbk.hlen.core_ok.lit_mark_len])
    obtain ⟨hd_cl, hcv_cl, hal_cl, hfl_cl, hrefs_cl, hrepr_cl⟩ := hbk_cl.to_dense hlm1
    have hng_cl : fullArenaClauseGarb sk_cl cref.toNat = false := by
      unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
      rw [List.getElem?_eq_getElem hcr_k, Option.getD_some, hchdr_k]
      exact fid_garb_false_of_and hcgarb0
    have hsz_cl : fullArenaClauseSizeCore sk_cl.core cref.toNat = csz.toNat := by
      change fullArenaClauseSizeCore sk.core cref.toNat = csz.toNat
      unfold fullArenaClauseSizeCore; rw [hark, ← hcsz_eq]; rfl
    have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) :=
      fidFs_msz1_entails hd_cl.1 hd_cl.2.1 (hrefs_cl.symm ▸ hcref_ref0) hng_cl hsz_cl
        fun α hα j hj hl => by
          obtain ⟨q, hq, hqt⟩ := hsem_ok hsat_f htaut_f hovf_f α hα j hj hl
          obtain rfl : q = 0 := by omega
          rwa [List.getElem?_eq_getElem h0_tmp, Option.getD_some] at hqt
    have h0_bv_tmp : (BitVec.ofNat 64 0).toNat < sk.core.tmp.length := by simpa using h0_tmp
    have hu0_bv_eq : sk.core.tmp[(BitVec.ofNat 64 0).toNat]'h0_bv_tmp = u0 :=
      list_getElem_congr (by decide) _ _
    clear hc; c0_hsteps!
    obtain ⟨hd_mg, hmg_refs⟩ := fid_fs_markGarb_dense' hd_cl (hrefs_cl.symm ▸ hcref_ref0) hcr_k
      (sk_cl.core.arena_garbage + 3#64 + csz.setWidth 64)
    rw [hchdr_k] at hd_mg hmg_refs; c0_hcall hAddUnit
    refine ⟨c, F0, F_cur, _, R, rfl, hd_mg.1, ⟨_, fun _ => rfl, hd_mg.2.1⟩,
      fun _ => by rw [hu0_bv_eq]; exact hent_u,
      by simpa only [hu0_bv_eq, hu0_z, hcref_c0, hcr_z, ← hchdr_eq,
          show sk_cl.core.arena_garbage = sk.core.arena_garbage from rfl,
          show (csz : BitVec 32) = s2.core.arena[(cref.setWidth 64 +
            (2 : BitVec 64)).toNat]'hcr_arr2 from rfl,
          show (0#8 : BitVec 8) = BitVec.ofNat (OfNat.ofNat 8) (OfNat.ofNat 0) from rfl,
          show (3#64 : BitVec 64) = 3 from rfl, show (2#64 : BitVec 64) = 2 from rfl,
          show (0x00080000#32 : BitVec 32) = 524288 from rfl] using hm,
      fun ok vals' flags' lvl' rsns' trl' tp' te' prop' cl' unass' unfl' inc'
        phases' ta' ba' pt' pb' hp' ps' hl' qsi' qss' mu hlu _ hwu_fn hclu _ h_f hmu => ?_⟩
    have hwu := hwu_fn hd_mg.2.1
    have hdu := fid_addUnit_denseInvW hd_mg hlu hwu hclu rfl rfl rfl rfl rfl rfl rfl
    c0_hsplit
    · c0_hsteps!; exact ihc2 (c.pWstk, tk2 + 1#64, can_p, any_p, ci + 1#64, ()) mu
        (by dsimp only; omega) ⟨_, rfl, by omega, by omega, hdu, hcv_cl, hal_cl, hfl_cl,
          hmg_refs.trans hrefs_cl, hrepr_cl, by change CongPairsOk _ sk.scratch.scratch_buf _
                                                rw [hscrk]; exact hpairs2, hmu⟩
    · have hu_f := h_f hc
      have hu := (hu_f.resolve_left (by rw [hu0_bv_eq, hcv_cl]; exact Nat.not_le_of_lt hu0_lt)).1
      c0_hsteps!; exact hQ 20#64 _ mu hdu hcv_cl hfl_cl hrepr_cl (Or.inr rfl) (fun _ => hu) hmu
  have hmsz_ge2 : 2 ≤ msz.toNat := by
    have : msz.toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h); omega
  clear hc
  have h0_tmp : 0 < sk.core.tmp.length := by have := hbk.hlen.core_ok.tmp_len_arr; omega
  have h0_bv_tmp : (BitVec.ofNat 64 0).toNat < sk.core.tmp.length := by simpa using h0_tmp
  let lr0 := sk.core.tmp[(BitVec.ofNat 64 0).toNat]'h0_bv_tmp
  have hlr0_lt : lr0.toNat < 2 * cv0 := by
    have h := htmp_lt 0 (by omega); dsimp only [lr0]
    rwa [List.getElem?_eq_getElem h0_tmp, Option.getD_some,
      ← list_getElem_congr (by decide : (BitVec.ofNat 64 0).toNat = 0) h0_bv_tmp h0_tmp] at h
  have hlr0_w2 : (lr0.setWidth 64).toNat < sk.scratch.work_stk2.length := by
    rw [bv_zext32_toNat, hbk.hlen.scratch_ok.work_stk2_len]; omega
  c0_hsteps_nogrp
  refine fidFs_subsumption_wp Γ hFind rfl rfl rfl rfl rfl rfl rfl rfl hbk hark hvlk hinck hscrk
    (by change (tk2 + 1#64).toNat ≤ tl.toNat; rw [htk21_n]; omega) hlr0_lt hmsz_cv htmp_lt hlm_ok
    hmk fun tk_k _ lr _ sub_k s_cl m_cl htkk_le hlr_lt hsc_cl hm_cl => ?_
  refine fidFs_clearLm_wp Γ rfl rfl hm_cl hsc_cl.hb hsc_cl.har hsc_cl.htmp hsc_cl.hscr
    hmsz_cv htmp_lt (fidFs_lm_clear_from_zero hsc_cl.hlmok)
    fun sc mc _ harc _ hscrc hdc hcvc halc hflc hrefsc hreprc hmc => ?_
  have hpairs_c : CongPairsOk (fun _ cr => cr.toNat ∈ refs0) sc.scratch.scratch_buf ncand.toNat :=
    hscrc.symm ▸ hpairs2
  c0_hsteps_nogrp
  refine wp_join_group (ts := [i64, .bool, .bool])
    (fun (wstk', _can_p', _any_p', ()) mop => ∃ sop : FullState, wstk' = c.pWstk ∧
      FullDenseInvW c F0 F_cur sop ∧ sop.core.cur_vars = cv0 ∧ sop.core.arena_len = alen0 ∧
      sop.core.fuel = fuel0 ∧ fullArenaClauseRefs sop = refs0 ∧
      FullCongReprInv F_cur (2 * cv0) sop.core.repr ∧
      CongPairsOk (fun _ cr => cr.toNat ∈ refs0) sop.scratch.scratch_buf ncand.toNat ∧
      (FullMem c sop ⋆ R) mop)
    (fun _ ⟨wstk', can_p', any_p', ⟨⟩⟩ mop ⟨sop, hw_op, hdop, hcvop, halop, hflop, hrefsop,
      hreprop, hpop, hmop⟩ => by
      c0_hsteps!; exact ihc2 (wstk', tk_k, can_p', any_p', ci + 1#64, ()) mop (by dsimp only; omega)
        ⟨sop, hw_op, by omega, htkk_le, hdop, hcvop, halop, hflop, hrefsop, hreprop, hpop, hmop⟩) ?_
  intro Jfin hJfin; c0_hsplit
  · have hcr_c : cref.toNat < sc.core.arena.length := by rw [harc]; exact hcr_arr0
    have hchdr_c : sc.core.arena[cref.toNat]'hcr_c = chdr := by
      rw [hchdr_eq]; exact list_eq_getElem_congr harc _ _
    clear hc; c0_hsteps!
    obtain ⟨hd_mg, hmg_refs⟩ := fid_fs_markGarb_dense' hdc (hrefsc.symm ▸ hcref_ref0) hcr_c
      (sc.core.arena_garbage + 3#64 + csz.setWidth 64)
    rw [hchdr_c] at hd_mg hmg_refs
    exact hJfin (c.pWstk, can_p, any_p, ()) _
      ⟨_, rfl, hd_mg, hcvc, halc, hflc, hmg_refs.trans hrefsc, hreprc, hpairs_c,
      by simpa only [hcref_c0, hcr_z, ← hchdr_eq,
        show (csz : BitVec 32) = s2.core.arena[(cref.setWidth 64 +
          (2 : BitVec 64)).toNat]'hcr_arr2 from rfl,
        show (3#64 : BitVec 64) = 3 from rfl, show (2#64 : BitVec 64) = 2 from rfl,
        show (0x00080000#32 : BitVec 32) = 524288 from rfl] using hm⟩
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64, .bool, .bool])
    (fun (wstk', _can_p', _any_p', ()) mop => ∃ sop : FullState, wstk' = c.pWstk ∧
      FullDenseInvW c F0 F_cur sop ∧ sop.core.cur_vars = cv0 ∧ sop.core.arena_len = alen0 ∧
      sop.core.fuel = fuel0 ∧ fullArenaClauseRefs sop = refs0 ∧
      FullCongReprInv F_cur (2 * cv0) sop.core.repr ∧
      CongPairsOk (fun _ cr => cr.toNat ∈ refs0) sop.scratch.scratch_buf ncand.toNat ∧
      (FullMem c sop ⋆ R) mop)
    (fun _ ⟨wstk', can_p', any_p', ⟨⟩⟩ mop h => by
      c0_hsteps!; exact hJfin (wstk', can_p', any_p', ()) mop h) ?_
  intro Jo2 hJo2; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJo2 (c.pWstk, can_p, any_p, ()) mc
      ⟨sc, rfl, hdc, hcvc, halc, hflc, hrefsc, hreprc, hpairs_c, hmc⟩
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := [i32]) (fun (pt, ()) mt => mt = mc ∧ (pt = 0#32 ∨ pt = 0x40000000#32))
    (fun _ ⟨pt, ⟨⟩⟩ mt ⟨hmt, hpt⟩ => by
      subst mt
      let c_red_b : Bool := pt == 0x40000000#32
      have hcred_eq : (if c_red_b then 0x40000000#32 else 0#32) = pt := by
        rcases hpt with rfl | rfl <;> decide
      have hw0 := fid_w0_pack_props c_red_b msz; rw [hcred_eq] at hw0
      let w0p := 536870912#32 ||| pt ||| (msz &&& 536870911#32)
      have hw0p_eq : 0x20000000#32 ||| pt ||| (msz &&& 0x1FFFFFFF#32) = w0p := by rfl
      have hcr_ref_c : cref.toNat ∈ fullArenaClauseRefs sc := hrefsc.symm ▸ hcref_ref0
      have hcr_wf_c := hdc.2.1.arena.refs_wf cref.toNat hcr_ref_c
      have hcr_lt31 : cref.toNat < 0x80000000 := by
        have := hcr_wf_c.1; have := hdc.1.core_ok.arena_len_le; rw [halc] at *; omega
      have hcr_ne : cref ≠ 0xFFFFFFFF#32 := fun h => by rw [h] at hcr_lt31; revert hcr_lt31; decide
      c0_hsteps_nogrp
      refine wp_join_group (ts := [i64, .bool, .bool])
        (fun (wstk', _can_p', _any_p', ()) mop => ∃ sop : FullState, wstk' = c.pWstk ∧
          FullDenseInvW c F0 F_cur sop ∧ sop.core.cur_vars = cv0 ∧ sop.core.arena_len = alen0 ∧
          sop.core.fuel = fuel0 ∧ fullArenaClauseRefs sop = refs0 ∧
          FullCongReprInv F_cur (2 * cv0) sop.core.repr ∧
          CongPairsOk (fun _ cr => cr.toNat ∈ refs0) sop.scratch.scratch_buf ncand.toNat ∧
          (FullMem c sop ⋆ R) mop)
        (fun _ ⟨wstk', can_p', any_p', ⟨⟩⟩ mop h => by
          c0_hsteps!; exact hJo2 (wstk', can_p', any_p', ()) mop h) ?_
      intro Jw hJw
      c0_hcall hWatchPush
      refine ⟨c, sc, R, rfl, hdc.1, (fid_denseWatchesInv hdc).layout, (fun h1 => by cases h1),
        (fun _ => ⟨by simpa [w0p] using hw0.2.1, hcr_ne⟩), hmc,
        fun ok wvec' wstk' wlen' wu' wsort' m_wp hlen' hlay' hoth hok_t hok_f hm_wp => ?_⟩
      let s_wp : FullState :=
        { sc with
          core := { sc.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          scratch := { sc.scratch with wsort := wsort' } }
      have hd_wp : FullDenseInvW c F0 F_cur s_wp :=
        fid_kissat_push_watch_occ_inv hdc hlen' hlay' hw0.1 hw0.2.2 hcr_lt31 hcr_ref_c
          (fun l hl hne => ⟨(hoth l hl hne).1, (hoth l hl hne).2⟩)
          (fun ht => let ⟨h1, _, h3, h4, h5, h6⟩ := hok_t ht; ⟨h1, h3, h4, h5, h6 rfl⟩)
          (fun hf hl => (hok_f hf).1 hl)
      c0_hsplit
      · have hlr_z : (lr.setWidth 64).toNat = lr.toNat := bv_zext32_toNat lr
        have hlr_w2 : (lr.setWidth 64).toNat < s_wp.scratch.work_stk2.length := by
          rw [hlr_z, hd_wp.1.scratch_ok.work_stk2_len]; omega
        clear hc; c0_hsteps!
        let w2' := s_wp.scratch.work_stk2.set (lr.setWidth 64).toNat
          (s_wp.scratch.work_stk2[(lr.setWidth 64).toNat]'hlr_w2 + 1#32)
        let sop : FullState := { s_wp with scratch := { s_wp.scratch with work_stk2 := w2' } }
        have hd_op : FullDenseInvW c F0 F_cur sop := fid_denseInvW_with_ws12 hd_wp (w2' := w2')
          hd_wp.1.scratch_ok.work_stk1_len (by simp [w2', hd_wp.1.scratch_ok.work_stk2_len])
        exact hJw (c.pWstk, can_p, true, ()) _
          ⟨sop, rfl, hd_op, hcvc, halc, hflc, hrefsc, hreprc, hpairs_c, hm⟩
      · c0_hsteps!; exact hJw (c.pWstk, false, any_p, ()) m_wp
          ⟨s_wp, rfl, hd_wp, hcvc, halc, hflc, hrefsc, hreprc, hpairs_c, hm_wp⟩)
    (fun Jt hJt => by
      c0_hsplit
      · c0_hsteps!; exact hJt (0x40000000#32, ()) mc ⟨rfl, Or.inr rfl⟩
      · c0_hsteps!; exact hJt (0#32, ()) mc ⟨rfl, Or.inl rfl⟩)

/-! ## 3. Main Entry Theorem (`kissat_congruence_forward_subsume_wp`) -/

public section

/-- Canonical `Func.wp` proof for `kissat_congruence_forward_subsume`. -/
theorem kissat_congruence_forward_subsume_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" fullAddUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" Spec.fullCongFindSpec)
    (hSortPairs : Γ.Has "kissat_congruence_sort_pairs" Spec.fullCongSortPairsFidSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" fullWatchPushSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" fullDensePropSpec) :
    ∀ args m Q X, Spec.fullCongFwdSubsumeSpec args m Q X →
      Func.wp Γ kissat_congruence_forward_subsume_body args m Q X := by
  rintro ⟨h, tick_lim, ⟨⟩⟩ m0 Q X ⟨c, F0, F_cur, s0, R, rfl, hd0, hrepr0, hm0, hQ⟩
  have hmx := c.hmaxv; have hac := c.harena; have hwc := c.hwcap; have hsc := c.hscr
  unfold dimacsBound at hmx hac hwc hsc
  let cv0 := s0.core.cur_vars; let alen0 := s0.core.arena_len; let fuel0 := s0.core.fuel
  let refs0 := fullArenaClauseRefs s0
  have hcv_le : cv0 ≤ c.max_vars := hd0.1.core_ok.cur_vars_le
  unfold Func.wp kissat_congruence_forward_subsume_body; c0_hsteps_nogrp
  refine wp_join_group (ts := [])
    (fun () mj => mj = m0 ∧ (s0.core.inconsistent ≠ 0#64 ∨ s0.scratch.ant_sz ≠ 0#64))
    (fun _ ⟨⟩ mj ⟨hmj, _⟩ => by
      have hmj0 : (FullMem c s0 ⋆ R) mj := hmj ▸ hm0
      c0_hsteps_nogrp
      refine wp_join_group (ts := [i64])
        (fun (r, ()) mr => mr = mj ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
        (fun _ ⟨r, ⟨⟩⟩ mr ⟨hmr, hr_dom, huns⟩ => by
          c0_hsteps!; exact hQ r s0 mr hd0 rfl rfl hrepr0 hr_dom huns (hmr ▸ hmj0))
        (fun Jret hJret => by
          c0_hsplit
          · c0_hsteps!
            exact hJret (20#64, ()) mj ⟨rfl, Or.inr rfl, fun _ =>
              unsat_of_inconsistent_w hd0.2.1 hc⟩
          · c0_hsteps!; exact hJret (1#64, ()) mj ⟨rfl, Or.inl rfl, fun h => by cases h⟩))
    ?_
  intro Jearly hJearly
  c0_hsplit; · c0_hsteps!; exact hJearly () m0 ⟨rfl, Or.inl hc⟩
  clear hc; c0_hsplit; · c0_hsteps!; exact hJearly () m0 ⟨rfl, Or.inr hc⟩
  clear hc Jearly hJearly; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64]) (fun (tl, ()) mtl =>
      mtl = m0 ∧ tl.toNat ≤ 0x7FFFFFFFFFFFFFFF) ?_
    (fun Jtl hJtl => by
      c0_hsplit
      · c0_hsteps!; exact hJtl (0x7FFFFFFFFFFFFFFF#64, ()) m0 ⟨rfl, by decide⟩
      · have hle : tick_lim.toNat ≤ 0x7FFFFFFFFFFFFFFF := by bv_omega
        c0_hsteps!; exact hJtl (tick_lim, ()) m0 ⟨rfl, hle⟩)
  rintro _ ⟨tl, ⟨⟩⟩ mtl ⟨hmtl, htl_le⟩; subst mtl
  c0_hsplit
  · c0_hsteps!; exact hQ 1#64 s0 m0 hd0 rfl rfl hrepr0 (Or.inl rfl) (fun h => by cases h) hm0
  have htl_pos : 0 < tl.toNat := by bv_omega
  clear hc; c0_hsplit
  · c0_hsteps!; exact hQ 1#64 s0 m0 hd0 rfl rfl hrepr0 (Or.inl rfl) (fun h => by cases h) hm0
  have hcap4 : 4 ≤ c.scratch_cap := by bv_omega
  clear hc; c0_hsteps_nogrp
  refine fidFs_mch_init_wp Γ hFind rfl rfl rfl rfl hd0 rfl rfl rfl rfl hrepr0 hm0
    fun _i2 hmch si2 mi2 hdi2 hcvi2 hali2 hfli2 hrefsi2 hrepri2 hmi2 => ?_
  c0_hsplit; rotate_left 1
  · c0_hsteps!
    exact hQ 1#64 si2 mi2 hdi2 hcvi2 hfli2 (hcvi2 ▸ hrepri2) (Or.inl rfl) (fun h => by cases h) hmi2
  clear hc; c0_hsteps_nogrp
  refine fidFs_last_irred_wp Γ hNext rfl hdi2 hmi2 fun last_irred _p_f => ?_
  c0_hsplit
  · c0_hsteps!
    exact hQ 1#64 si2 mi2 hdi2 hcvi2 hfli2 (hcvi2 ▸ hrepri2) (Or.inl rfl) (fun h => by cases h) hmi2
  clear hc; c0_hsteps_nogrp
  have hmaxc_n : ((BitVec.ofNat 64 c.scratch_cap) >>> BitVec.signExtend 64 1#32).toNat =
      c.scratch_cap / 2 := by
    rw [show BitVec.signExtend 64 1#32 = 1#64 from rfl, bv64_shr1_toNat,
      bv64_ofNat_toNat_lt (by omega)]
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p, ncand, ticks, ()) mp => ∃ sp : FullState, ncand.toNat ≤ c.scratch_cap / 2 ∧
      p.toNat ≤ alen0 ∧ (p.toNat = alen0 ∨ p.toNat ∈ refs0) ∧ ticks.toNat ≤ tl.toNat ∧
      FullDenseInvW c F0 F_cur sp ∧ sp.core.cur_vars = cv0 ∧ sp.core.arena_len = alen0 ∧
      sp.core.fuel = fuel0 ∧ fullArenaClauseRefs sp = refs0 ∧
      FullCongReprInv F_cur (2 * cv0) sp.core.repr ∧
      CongPairsOk (fun _ cr => cr.toNat ∈ refs0) sp.scratch.scratch_buf ncand.toNat ∧
      (FullMem c sp ⋆ R) mp)
    (fun (p, _, _, ()) _ => alen0 - p.toNat)
    (fun Jp hJp => by
      have h0_mem : 0 = alen0 ∨ 0 ∈ refs0 := by
        rcases Nat.eq_zero_or_pos alen0 with hz | hpos
        · exact Or.inl hz.symm
        · refine Or.inr ?_; change 0 ∈ fullArenaClauseRefs s0; rw [← hrefsi2]
          exact fullArenaClauseRefs_zero_mem hdi2.2.1 (by rw [hali2]; exact hpos)
      c0_hsteps!; exact hJp (0#64, 0#64, 0#64, ()) mi2
        ⟨si2, Nat.zero_le _, Nat.zero_le _, h0_mem, Nat.zero_le _,
         hdi2, hcvi2, hali2, hfli2, hrefsi2, hrepri2, fun _ h => absurd h (Nat.not_lt_zero _),
         hmi2⟩)
    (fun Jp (p, ncand, ticks, ()) mp ⟨sp, hnc_le, hp_le, hp_mem, htk_le, hdp, hcvp, halp, hflp,
      hrefsp, hreprp, hpairs, hmp⟩ ihp => ?_)
  · clear hdi2 hcvi2 hali2 hfli2 hrefsi2 hrepri2 hmi2; c0_hsteps_nogrp
    refine wp_join_group (ts := [])
      (fun () me => ∃ se : FullState, ncand.toNat ≤ c.scratch_cap / 2 ∧ ticks.toNat ≤ tl.toNat ∧
        FullDenseInvW c F0 F_cur se ∧ se.core.cur_vars = cv0 ∧ se.core.arena_len = alen0 ∧
        se.core.fuel = fuel0 ∧ fullArenaClauseRefs se = refs0 ∧
        FullCongReprInv F_cur (2 * cv0) se.core.repr ∧
        CongPairsOk (fun _ cr => cr.toNat ∈ refs0) se.scratch.scratch_buf ncand.toNat ∧
        (FullMem c se ⋆ R) me) ?_ ?_
    · rintro _ ⟨⟩ me ⟨se, hnc_le, htk_le_e, hde, hcve, hale, hfle, hrefse, hrepre, hpairs_e, hme⟩
      clear Jp hp_le hp_mem htk_le hdp hcvp halp hflp hrefsp hreprp hpairs hmp ihp
      c0_hsplit
      · c0_hsteps!; exact hQ 20#64 se me hde hcve hfle (hcve ▸ hrepre) (Or.inr rfl)
          (fun _ => unsat_of_inconsistent_w hde.2.1 hc) hme
      clear hc; c0_hsteps_nogrp
      refine wp_join_group (ts := []) (fun () mf => mf = me)
        (fun _ ⟨⟩ mf hmf => by
          subst hmf
          exact fidFs_finish_dense_prop_wp Γ hDenseProp hde hcve hfle (hcve ▸ hrepre) hme
            (fun r s' m' hd hcv hfl hrep hr huns hm =>
              hQ r s' m' hd hcv hfl (hcv ▸ hrep) hr huns hm))
        (fun Jsct hJsct => by
          c0_hsplit; · c0_hsteps!; exact hJsct () me rfl
          have hnc_gt1 : 1 < ncand.toNat := by bv_omega
          clear hc; c0_hsplit; · c0_hsteps!; exact hJsct () me rfl
          have htk_lt_e : ticks.toNat < tl.toNat := by bv_omega
          clear hc; have hscrl_e := hde.1.scratch_ok.scratch_buf_len
          c0_hsteps!; c0_hcall hSortPairs
          refine ⟨fun _ cr => cr.toNat ∈ refs0, se.scratch.scratch_buf,
            ArrayField.scratch_buf.rest c se ⋆ R, by omega, by omega, hpairs_e,
            focus_full_scratch_buf hme, fun scr_s m_s hscrl_s hpairs_s _ hm_s => ?_⟩
          let s_s : FullState := { se with scratch := { se.scratch with scratch_buf := scr_s } }
          have hm_s' : (FullMem c s_s ⋆ R) m_s := unfocus_full_scratch_buf hm_s
          have hd_s : FullDenseInvW c F0 F_cur s_s :=
            fullDenseInvW_with_scr hde (hscrl_s.trans hscrl_e)
          have hnlits_n :
              ((BitVec.ofNat 64 cv0) <<< BitVec.signExtend 64 1#32).toNat = 2 * cv0 := by
            rw [bv64_shl_s1 _ (by rw [bv64_ofNat_toNat_lt (by omega)]; omega),
              bv64_ofNat_toNat_lt (by omega)]
          c0_hsteps_nogrp
          refine wp_loop_inv (ts := [i64])
            (fun (io, ()) mio => ∃ sio : FullState, io.toNat ≤ 2 * cv0 ∧
              FullDenseInvW c F0 F_cur sio ∧ sio.core = s_s.core ∧
              sio.scratch.scratch_buf = scr_s ∧ (FullMem c sio ⋆ R) mio)
            (fun (io, ()) _ => 2 * cv0 - io.toNat)
            (fun Jo hJo => by
              c0_hsteps!; exact hJo (0#64, ()) m_s ⟨s_s, Nat.zero_le _, hd_s, rfl, rfl, hm_s'⟩)
            (fun Jo (io, ()) mio ⟨sio, hio_le, hdio, hcor_io, hscr_io, hmio⟩ iho => ?_)
          c0_hsplit
          · have hio_lt : io.toNat < 2 * cv0 := by
              have := hc; dsimp only [cv0] at hcv_le ⊢
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
            have hio1_n : (io + 1#64).toNat = io.toNat + 1 := by bv_omega
            have hio_w2 : io.toNat < sio.scratch.work_stk2.length := by
              have := hdio.1.scratch_ok.work_stk2_len; omega
            clear hc; c0_hsteps!
            let sio' : FullState :=
              { sio with scratch :=
                { sio.scratch with work_stk2 := sio.scratch.work_stk2.set io.toNat 0#32 } }
            exact iho (io + 1#64, ()) _ (by dsimp only; omega)
              ⟨sio', by omega, fid_denseInvW_with_ws12 hdio
                (by simp [hdio.1.scratch_ok.work_stk1_len])
                (by simp [hdio.1.scratch_ok.work_stk2_len]),
               hcor_io, hscr_io, hm⟩
          · clear hc Jo hio_le iho; c0_hsteps_nogrp
            refine (congrArg (fun e => wp Γ Q X e mio) (?_ : _ = fidFs_pass2_expr c.hdr
              (BitVec.ofNat 64 s0.core.cur_vars <<< (1 : Nat)) tl c.pRepr c.pArena c.pVals
              c.pLitMark c.pTmp c.pScratchBuf c.pWorkStk2 c.pWvec c.pWstk ncand ticks c.pWstk
              (BitVec.ofNat 64 s0.core.cur_vars) io
              (fun a b d e f g cref csz J => fidFs_reduce_k_expr a b d e f g cref csz J)
              fidFs_clearLm_expr fidFs_subsumption_expr)).mpr ?_
            · unfold fidFs_pass2_expr fidFs_flush_expr fidFs_finish_dense_prop_expr
                fidFs_subsumption_expr fidFs_reduce_k_expr fidFs_clearLm_expr fidFs_find_fast_expr
              dsimp only; rfl
            exact fidFs_pass2_wp Γ hAddUnit hFind hWatchPush hDenseProp rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl hnc_gt1 hnc_le htk_le_e htl_le hdio (hcor_io.symm ▸ hcve)
              (hcor_io.symm ▸ hale) (hcor_io.symm ▸ hfle)
              (by change fullArenaClauseRefsCore sio.core = refs0; rw [hcor_io]; exact hrefse)
              (hcor_io.symm ▸ hrepre) (hscr_io.symm ▸ hpairs_s) hmio
              (fun r s' m' hd hcv hfl hrep hr huns hm =>
                hQ r s' m' hd hcv hfl (hcv ▸ hrep) hr huns hm))
    · intro Jexit1 hJexit1
      have hpass1_exit : Jexit1 () mp :=
        hJexit1 () mp ⟨sp, hnc_le, htk_le, hdp, hcvp, halp, hflp, hrefsp, hreprp, hpairs, hmp⟩
      c0_hsplit; rotate_left 1; · clear hc; c0_hsteps!; exact hpass1_exit
      clear hc; c0_hsplit; rotate_left 1; · clear hc; c0_hsteps!; exact hpass1_exit
      have har_le_p := hdp.1.core_ok.arena_len_le; have har_arr_p := hdp.1.core_ok.arena_len_arr
      have hp_lt : p.toNat < alen0 := by omega
      clear hc; c0_hsplit; rotate_left 1; · clear hc; c0_hsteps!; exact hpass1_exit
      have htk_lt : ticks.toNat < tl.toNat := hc
      have htk1_n : (ticks + 1#64).toNat = ticks.toNat + 1 := by bv_omega
      clear hc; c0_hsplit; rotate_left 1; · clear hc; c0_hsteps!; exact hpass1_exit
      have hinc0 : sp.core.inconsistent = 0#64 := hc
      have hp_ref0 : p.toNat ∈ refs0 := hp_mem.resolve_left (by omega)
      have hp_ref : p.toNat ∈ fullArenaClauseRefs sp := hrefsp.symm ▸ hp_ref0
      have hp_wf := hdp.2.1.arena.refs_wf p.toNat hp_ref
      have hp_arr0 : p.toNat < sp.core.arena.length := by omega
      have hp2_n : (p + 2#64).toNat = p.toNat + 2 := by bv_omega
      have hp_arr2 : (p + 2#64).toNat < sp.core.arena.length := by rw [hp2_n]; omega
      have hp_32n : (p.setWidth 32).toNat = p.toNat := by bv_omega
      clear hc Jexit1 hJexit1 hpass1_exit; c0_hsteps!; c0_hcall hNext
      refine ⟨c, sp, R, rfl, hdp.1, hmp, ?_⟩
      let np_nat := fullArenaNextOff sp.core.arena sp.core.arena_len p.toNat
      have hnp_bds := fullArenaNextOff_bounds (ar := sp.core.arena) (alen := sp.core.arena_len)
        (cref := p.toNat) hp_wf.1
      let np := (BitVec.ofNat 32 (fullArenaNextOff sp.core.arena
        sp.core.arena_len (p.setWidth 32).toNat)).setWidth 64
      have hnp_n : np.toNat = np_nat := by
        dsimp only [np, np_nat]; rw [hp_32n, bv_zext32_toNat, bv32_ofNat_toNat_lt (by omega)]
      have hnp_mem : np_nat = alen0 ∨ np_nat ∈ refs0 := by
        have h := fullArenaClauseRefs_next_or_end hdp.2.1 hp_ref
        exact h.elim (fun h1 => Or.inl (h1.trans halp)) fun h2 => Or.inr (hrefsp ▸ h2)
      have hsz_eq : fullArenaClauseSizeCore sp.core p.toNat =
          (sp.core.arena[(p + 2#64).toNat]'hp_arr2).toNat := by
        unfold fullArenaClauseSizeCore; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact congrArg BitVec.toNat (list_getElem_congr hp2_n.symm _ _)
      c0_hsplit
      · clear hc
        c0_hsteps!; exact ihp (np, ncand, ticks + 1#64, ()) mp (by dsimp only; rw [hnp_n]; omega)
          ⟨sp, hnc_le, by rw [hnp_n]; omega, by rw [hnp_n]; exact hnp_mem, by omega,
           hdp, hcvp, halp, hflp, hrefsp, hreprp, hpairs, hmp⟩
      have hgarb0 : ((sp.core.arena[p.toNat]'hp_arr0) &&& 0x00080000#32) = 0#32 := hc
      clear hc; c0_hsplit
      · clear hc
        c0_hsteps!; exact ihp (np, ncand, ticks + 1#64, ()) mp (by dsimp only; rw [hnp_n]; omega)
          ⟨sp, hnc_le, by rw [hnp_n]; omega, by rw [hnp_n]; exact hnp_mem, by omega,
           hdp, hcvp, halp, hflp, hrefsp, hreprp, hpairs, hmp⟩
      let hdr := sp.core.arena[p.toNat]'hp_arr0; let sz := sp.core.arena[(p + 2#64).toNat]'hp_arr2
      have hsz3 : 3 ≤ sz.toNat := by
        have hp2_hc : (p.toNat + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 = (p + 2#64).toNat := by
          bv_omega
        have hhc := hc; rw [list_getElem_congr hp2_hc (hp2_hc ▸ hp_arr2) hp_arr2] at hhc
        simpa only [sz, show BitVec.toNat (3 : BitVec 32) = 3 from rfl, Nat.not_lt] using hhc
      have hng_p : fullArenaClauseGarb sp p.toNat = false := by
        unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
        rw [List.getElem?_eq_getElem hp_arr0, Option.getD_some]; exact fid_garb_false_of_and hgarb0
      have hsz_cv : sz.toNat ≤ cv0 := by
        rw [← hcvp, ← hsz_eq]
        exact fullArenaClauseSize_le_cur_vars hdp.1 hdp.2.1 hdp.2.2.2.1 hp_ref hng_p
      have hp_bd : p.toNat + 3 + sz.toNat ≤ alen0 := by
        dsimp only [sz]; have h1 := hp_wf.2.2.1; have h2 := hp_wf.2.2.2.1
        rw [hsz_eq] at h1; rw [← halp]; omega
      obtain ⟨hb_p, hlm_p⟩ := FidFsBaseOk.of_dense hdp hcvp halp hflp hrefsp hreprp
      clear hc; c0_hsteps_nogrp
      refine wp_join_group (ts := [.bool, .bool, .bool, .bool, i32, i32])
        (fun (sat, taut, _c_mch, ovf, msz, _k, ()) mk => ∃ sk : FullState,
          FidFsBaseOk c F0 F_cur cv0 alen0 fuel0 refs0 sk ∧ sk.core.arena = sp.core.arena ∧
          sk.core.vals = sp.core.vals ∧ sk.core.min_clr = sp.core.min_clr ∧
          sk.core.inconsistent = 0#64 ∧ sk.scratch = sp.scratch ∧ msz.toNat ≤ cv0 ∧
          (∀ j < msz.toNat, (sk.core.tmp[j]?.getD 0#32).toNat < 2 * cv0) ∧
          (∀ l < 2 * c.max_vars, sk.core.lit_mark[l]?.getD 0#8 = 0#8 ∨
            (∃ j < msz.toNat, (sk.core.tmp[j]?.getD 0#32).toNat = l ∧ l < 2 * cv0)) ∧
          (sat = false → taut = false → ovf = false →
            ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → ∀ j < sz.toNat,
              evalLitVal α (sk.core.arena[p.toNat + 3 + j]?.getD 0#32).toNat = true →
              ∃ q < msz.toNat, evalLitVal α (sk.core.tmp[q]?.getD 0#32).toNat = true) ∧
          (FullMem c sk ⋆ R) mk) ?_
        (fun Jk1_ex hJk1_ex => fidFs_pass1_k_wp Γ hFind rfl rfl rfl rfl rfl rfl rfl hb_p hinc0
          hlm_p hp_ref0 hng_p hsz_eq hp_bd hmp fun sat taut c_mch ovf msz k_r mk h =>
            hJk1_ex (sat, taut, c_mch, ovf, msz, k_r, ()) mk h)
      rintro _ ⟨sat, taut, c_mch, ovf, msz, _k, ⟨⟩⟩ mk
        ⟨sk, hbk, hark, hvlk, hmck, hinck, hscrk, hmsz_cv, htmp_lt, hlm_ok, hsem_ok, hmk⟩
      refine fidFs_clearLm_wp Γ rfl rfl hmk hbk hark rfl hscrk hmsz_cv htmp_lt
        (fidFs_lm_clear_from_zero hlm_ok)
        fun sc mc _ harc htmpc hscrc hdc hcvc halc hflc hrefsc hreprc hmc => ?_
      have hp_ref_c : p.toNat ∈ fullArenaClauseRefs sc := hrefsc.symm ▸ hp_ref0
      have harc_p : p.toNat < sc.core.arena.length := by rw [harc]; exact hp_arr0
      have hhdr_c : sc.core.arena[p.toNat]'harc_p = hdr := list_eq_getElem_congr harc _ _
      have hpairs_c : CongPairsOk (fun _ cr => cr.toNat ∈ refs0) sc.scratch.scratch_buf
          ncand.toNat := hscrc.symm ▸ hpairs
      have har_sc_sk : sc.core.arena = sk.core.arena := harc.trans hark.symm
      c0_hsteps_nogrp
      refine wp_join_group (ts := []) (fun () mm => mm = mc ∧ (sat = true ∨ taut = true))
        (fun _ ⟨⟩ mm ⟨hmm, _⟩ => by
          have hmm' : (FullMem c sc ⋆ R) mm := hmm ▸ hmc; c0_hsteps!
          obtain ⟨hd_mg, hmg_refs⟩ := fid_fs_markGarb_dense' hdc hp_ref_c harc_p
            (sc.core.arena_garbage + 3#64 + sz.setWidth 64)
          rw [hhdr_c] at hd_mg hmg_refs
          exact ihp (np, ncand, ticks + 1#64, ()) _ (by dsimp only; rw [hnp_n]; omega)
            ⟨_, hnc_le, by rw [hnp_n, ← halp]; exact hnp_bds.2, by rw [hnp_n]; exact hnp_mem,
             by omega, hd_mg, hcvc, halc, hflc, hmg_refs.trans hrefsc, hreprc, hpairs_c, hm⟩) ?_
      intro Jst hJst; c0_hsplit; · c0_hsteps!; exact hJst () mc ⟨rfl, Or.inl hc⟩
      have hsat_f : sat = false := hc; clear hc; c0_hsplit
      · c0_hsteps!; exact hJst () mc ⟨rfl, Or.inr hc⟩
      have htaut_f : taut = false := hc; clear hc Jst hJst; c0_hsplit
      · c0_hsteps!; exact ihp (np, ncand, ticks + 1#64, ()) mc (by dsimp only; rw [hnp_n]; omega)
          ⟨sc, hnc_le, by rw [hnp_n]; omega, by rw [hnp_n]; exact hnp_mem, by omega,
           hdc, hcvc, halc, hflc, hrefsc, hreprc, hpairs_c, hmc⟩
      have hovf_f : ovf = false := hc; clear hc; c0_hsplit
      · have hmsz0 : msz.toNat = 0 := by have := hc; bv_omega
        have hng_c : fullArenaClauseGarb sc p.toNat = false := by
          unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
          rw [List.getElem?_eq_getElem harc_p, Option.getD_some, hhdr_c]
          exact fid_garb_false_of_and hgarb0
        have hsz_c : fullArenaClauseSizeCore sc.core p.toNat = sz.toNat := by
          unfold fullArenaClauseSizeCore; rw [harc, ← hsz_eq]; rfl
        have hu_cur : (cnfOfClauses F_cur).Unsat :=
          fidFs_msz0_unsat hdc.1 hdc.2.1 hp_ref_c hng_c hsz_c fun α hα j hj hl => by
            obtain ⟨q, hq, _⟩ := hsem_ok hsat_f htaut_f hovf_f α hα j hj (har_sc_sk ▸ hl); omega
        clear hc; c0_hsteps!; exact hQ 20#64 _ _ (fid_denseInvW_with_inc hdc hu_cur 1#64)
          hcvc hflc (hcvc ▸ hreprc) (Or.inr rfl) (fun _ => hdc.2.1.ext_sound.2 hu_cur) hm
      have hmsz_ne0 : msz.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      clear hc; c0_hsplit
      · have hmsz1 : msz.toNat = 1 := by have := hc; bv_omega
        have h0_tmp : 0 < sc.core.tmp.length := by have := hdc.1.core_ok.tmp_len_arr; omega
        have hu0_lt : (sc.core.tmp[0]'h0_tmp).toNat < 2 * cv0 := by
          have h := htmp_lt 0 (by omega)
          rwa [← htmpc, List.getElem?_eq_getElem h0_tmp, Option.getD_some] at h
        have hng_c : fullArenaClauseGarb sc p.toNat = false := by
          unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
          rw [List.getElem?_eq_getElem harc_p, Option.getD_some, hhdr_c]
          exact fid_garb_false_of_and hgarb0
        have hsz_c : fullArenaClauseSizeCore sc.core p.toNat = sz.toNat := by
          unfold fullArenaClauseSizeCore; rw [harc, ← hsz_eq]; rfl
        have hent_u : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [(sc.core.tmp[0]'h0_tmp).toNat]) :=
          fidFs_msz1_entails hdc.1 hdc.2.1 hp_ref_c hng_c hsz_c fun α hα j hj hl => by
            obtain ⟨q, hq, hqt⟩ := hsem_ok hsat_f htaut_f hovf_f α hα j hj (har_sc_sk ▸ hl)
            obtain rfl : q = 0 := by omega
            rwa [← htmpc, List.getElem?_eq_getElem h0_tmp, Option.getD_some] at hqt
        have h0_bv_tmp : (BitVec.ofNat 64 0).toNat < sc.core.tmp.length := by simpa using h0_tmp
        clear hc; c0_hsteps!
        obtain ⟨hd_mg, hmg_refs⟩ := fid_fs_markGarb_dense' hdc hp_ref_c harc_p
          (sc.core.arena_garbage + 3#64 + sz.setWidth 64)
        rw [hhdr_c] at hd_mg hmg_refs; c0_hcall hAddUnit
        refine ⟨c, F0, F_cur, _, R, rfl, hd_mg.1, ⟨_, fun _ => rfl, hd_mg.2.1⟩, fun _ => by
            rw [list_getElem_congr (by decide : (BitVec.ofNat 64 0).toNat = 0) h0_bv_tmp h0_tmp]
            exact hent_u,
          hm, fun ok vals' flags' lvl' rsns' trl' tp' te' prop' cl' unass' unfl' inc'
            phases' ta' ba' pt' pb' hp' ps' hl' qsi' qss' mu hlu _ hwu_fn hclu _ h_f hmu => ?_⟩
        have hwu := hwu_fn hd_mg.2.1
        have hdu := fid_addUnit_denseInvW hd_mg hlu hwu hclu rfl rfl rfl rfl rfl rfl rfl
        c0_hsplit
        · c0_hsteps!; exact ihp (np, ncand, ticks + 1#64, ()) mu (by dsimp only; rw [hnp_n]; omega)
            ⟨_, hnc_le, by rw [hnp_n, ← halp]; exact hnp_bds.2, by rw [hnp_n]; exact hnp_mem,
             by omega, hdu, hcvc, halc, hflc, hmg_refs.trans hrefsc, hreprc, hpairs_c, hmu⟩
        · have hu_f := h_f hc
          have hlt_su : (sc.core.tmp[(BitVec.ofNat 64 0).toNat]'h0_bv_tmp).toNat <
              2 * sc.core.cur_vars := by
            rw [list_getElem_congr (by decide) h0_bv_tmp h0_tmp, hcvc]; exact hu0_lt
          have hu := (hu_f.resolve_left (Nat.not_le_of_lt hlt_su)).1
          c0_hsteps!
          exact hQ 20#64 _ mu hdu hcvc hflc (hcvc ▸ hreprc) (Or.inr rfl) (fun _ => hu) hmu
      clear hc; c0_hsplit; rotate_left 1
      · c0_hsteps!; exact ihp (np, ncand, ticks + 1#64, ()) mc (by dsimp only; rw [hnp_n]; omega)
          ⟨sc, hnc_le, by rw [hnp_n]; omega, by rw [hnp_n]; exact hnp_mem, by omega,
           hdc, hcvc, halc, hflc, hrefsc, hreprc, hpairs_c, hmc⟩
      clear hc; c0_hsteps_nogrp
      refine wp_join_group (ts := [i64])
        (fun (nc', ()) mnc => ∃ snc : FullState, nc'.toNat ≤ c.scratch_cap / 2 ∧
          FullDenseInvW c F0 F_cur snc ∧ snc.core.cur_vars = cv0 ∧ snc.core.arena_len = alen0 ∧
          snc.core.fuel = fuel0 ∧ fullArenaClauseRefs snc = refs0 ∧
          FullCongReprInv F_cur (2 * cv0) snc.core.repr ∧
          CongPairsOk (fun _ cr => cr.toNat ∈ refs0) snc.scratch.scratch_buf nc'.toNat ∧
          (FullMem c snc ⋆ R) mnc)
        (fun _ ⟨nc', ⟨⟩⟩ mnc ⟨snc, hnc', hdnc, hcvnc, halnc, hflnc, hrefsnc, hreprnc, hpnc,
          hmnc⟩ => by
          c0_hsteps!; exact ihp (np, nc', ticks + 1#64, ()) mnc (by dsimp only; rw [hnp_n]; omega)
            ⟨snc, hnc', by rw [hnp_n]; omega, by rw [hnp_n]; exact hnp_mem, by omega,
             hdnc, hcvnc, halnc, hflnc, hrefsnc, hreprnc, hpnc, hmnc⟩) ?_
      intro Jnc hJnc; c0_hsplit; rotate_left 1
      · c0_hsteps!
        exact hJnc (ncand, ()) mc ⟨sc, hnc_le, hdc, hcvc, halc, hflc, hrefsc, hreprc, hpairs_c, hmc⟩
      have hnc_lt : ncand.toNat < c.scratch_cap / 2 := by
        have h : ncand.toNat < (BitVec.ofNat 64 c.scratch_cap >>> (1 : Nat)).toNat := hc
        rw [BitVec.toNat_ushiftRight, bv64_ofNat_toNat_lt (by omega),
          Nat.shiftRight_eq_div_pow] at h
        simpa using h
      have hnc1_n : (ncand + 1#64).toNat = ncand.toNat + 1 := by bv_omega
      have hnc2_n : (ncand <<< BitVec.signExtend 64 1#32).toNat = 2 * ncand.toNat :=
        bv64_shl_s1 ncand (by omega)
      have hnc21_n :
          ((ncand <<< BitVec.signExtend 64 1#32) + 1#64).toNat = 2 * ncand.toNat + 1 := by
        rw [BitVec.toNat_add, hnc2_n, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hsc_len : sc.scratch.scratch_buf.length = c.scratch_cap :=
        hdc.1.scratch_ok.scratch_buf_len
      have hnc2_arr : (ncand <<< BitVec.signExtend 64 1#32).toNat <
          sc.scratch.scratch_buf.length := by rw [hnc2_n]; omega
      have hnc21_arr : ((ncand <<< BitVec.signExtend 64 1#32) + 1#64).toNat <
          sc.scratch.scratch_buf.length := by rw [hnc21_n]; omega
      clear hc; c0_hsteps_nogrp
      refine wp_join_group (ts := [i32]) (fun (_bit, ()) mb => mb = mc)
        (fun _ ⟨bit, ⟨⟩⟩ mb hmb => by
          subst mb; c0_hsteps!
          let scr_n := (sc.scratch.scratch_buf.set (2 * ncand.toNat) ((msz <<< 1#32) ||| bit)).set
            (2 * ncand.toNat + 1) (p.setWidth 32)
          let snc : FullState := { sc with scratch := { sc.scratch with scratch_buf := scr_n } }
          have hpairs' := congPairsOk_push hpairs_c (key := (msz <<< 1#32) ||| bit)
            (cr := p.setWidth 32) (by omega) (by rw [hp_32n]; exact hp_ref0)
          have hnc2_n' : (ncand <<< (1 : Nat)).toNat = 2 * ncand.toNat := by bv_omega
          have hnc21_n' : ((ncand <<< (1 : Nat)) + 1).toNat = 2 * ncand.toNat + 1 := by bv_omega
          rw [hnc2_n', hnc21_n'] at hm
          exact hJnc (ncand + 1#64, ()) _
            ⟨snc, by omega, fullDenseInvW_with_scr hdc (by simp [scr_n, hsc_len]),
             hcvc, halc, hflc, hrefsc, hreprc, by rw [hnc1_n]; exact hpairs', hm⟩)
        (fun Jbit hJbit => by
          c0_hsplit
          · c0_hsteps!; exact hJbit (1#32, ()) mc rfl
          · c0_hsteps!; exact hJbit (0#32, ()) mc rfl)

end

end LeanQbe.T.Examples.Kissat.Proof.Congruence
