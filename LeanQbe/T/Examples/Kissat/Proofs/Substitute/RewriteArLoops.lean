/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Factored Inner-Loop WP Proofs for `kissat_substitute_clauses`
(`Proofs.Substitute.RewriteArLoops`)

Factors the `chg = true` clause-rewrite body of `kissat_substitute_clauses` into three standalone
theorems (`ra_garb_body`, `ra_post_clear`, `ra_rewrite_clause`) so each proof stays concise and
well within default heartbeats (`set_option framecalc.check true`, zero `Proof.*` imports,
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
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Compact AST Abbreviations & Call Helper -/

public abbrev raOp1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t) : Op Val [u] :=
  { sig := [t], code := c, args := (a, ()) }

public abbrev raOp2 {t u : Ty} (c : OpCode [t, t] [u]) (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

private theorem ra_wp_call' {Γ : Env} {rs ps rets : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) ps} {k : Tup Val rets → Expr Val Cont rs}
    {m : Mem 64} {S : Spec ps rets}
    (hf : Γ.Has f S) (hcall : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hf (vals args) m _ X hcall,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. Garbage / Unit / Binary Post-Clear Branch (`raGarbBodyAst` & `ra_garb_body`) -/

/-- AST for the `if (taut || nsz <= 2)` block of `kissat_substitute_clauses`. -/
public abbrev raGarbBodyAst (Js_done : Cont []) (hp ar_ptr p : BitVec 64)
    (hdr sz : BitVec 32) (taut : Bool) (nsz : BitVec 32) : Expr Val Cont [.bool] :=
  Expr.let_ (raOp2 (.mul i64) (.var p) (.imm 4)) fun p_5 =>
  Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_5.fst)) fun p_6 =>
  Expr.let_ (raOp2 (.or i32) (.var hdr) (.imm 524288)) fun p_7 =>
  Expr.store (t := i32) (.var p_7.fst) (.var p_6.fst) (
  Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 472)) fun p_8 =>
  Expr.load i64 (.var p_8.fst) fun ld =>
  Expr.let_ (raOp2 (.add i64) (.var ld) (.imm 3)) fun p_9 =>
  Expr.let_ (raOp1 (.zext 32 64) (.var sz)) fun p_10 =>
  Expr.let_ (raOp2 (.add i64) (.var p_9.fst) (.var p_10.fst)) fun p_11 =>
  Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 472)) fun p_12 =>
  Expr.store (t := i64) (.var p_11.fst) (.var p_12.fst) (
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.jump Js_done ()) Blocks.nil)
      (fun Js_bin =>
        Expr.jnz (.var taut) (Expr.jump Js_bin.fst ()) (
        Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var nsz) (.imm 2)) fun p_15 =>
        Expr.jnz (.var p_15.fst) (
          Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_16 =>
          Expr.let_ (raOp2 (.mul i64) (.var p_16.fst) (.imm 4)) fun p_17 =>
          Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_17.fst)) fun p_18 =>
          Expr.load i32 (.var p_18.fst) fun ld_a =>
          Expr.let_ (raOp2 (.add i64) (.var p) (.imm 4)) fun p_a =>
          Expr.let_ (raOp2 (.mul i64) (.var p_a.fst) (.imm 4)) fun p_b =>
          Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_b.fst)) fun p_c =>
          Expr.load i32 (.var p_c.fst) fun ld_b =>
          Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
            (.var hp, .var ld_a, .var ld_b, ()) fun br =>
          Expr.let_ (raOp2 (.cmp .eq i64 .bool (by decide)) (.var br.fst) (.imm 20)) fun p_19 =>
          Expr.jnz (.var p_19.fst) (Expr.ret (.imm false, ())) (
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 760)) fun p_o =>
            Expr.store (t := i64) (.imm 1) (.var p_o.fst) (
            Expr.ret (.imm true, ()))) Blocks.nil)
          (fun Js_oom =>
            Expr.let_ (raOp2 (.cmp .eq i64 .bool (by decide)) (.var br.fst) (.imm 2)) fun p_2 =>
            Expr.jnz (.var p_2.fst) (Expr.jump Js_oom.fst ()) (
            Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 760)) fun p_o1 =>
            Expr.load i64 (.var p_o1.fst) fun ld_o =>
            Expr.let_ (raOp2 (.cmp .ne i64 .bool (by decide)) (.var ld_o) (.imm 0)) fun p_nz =>
            Expr.jnz (.var p_nz.fst) (Expr.jump Js_oom.fst ())
              (Expr.jump Js_bin.fst ())))))
        (Expr.jump Js_bin.fst ())))) Blocks.nil)
    (fun Js_unit =>
      Expr.jnz (.var taut) (Expr.jump Js_unit.fst ()) (
      Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var nsz) (.imm 1)) fun p_14 =>
      Expr.jnz (.var p_14.fst) (
        Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_u1 =>
        Expr.let_ (raOp2 (.mul i64) (.var p_u1.fst) (.imm 4)) fun p_u2 =>
        Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_u2.fst)) fun p_u3 =>
        Expr.load i32 (.var p_u3.fst) fun ld_u =>
        Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
          (.var hp, .var ld_u, ()) fun ok_u =>
        Expr.jnz (.var ok_u.fst) (Expr.jump Js_unit.fst ()) (Expr.ret (.imm false, ())))
      (Expr.jump Js_unit.fst ())))) Blocks.nil)
  (fun Js_zero =>
    Expr.jnz (.var taut) (Expr.jump Js_zero.fst ()) (
    Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var nsz) (.imm 0)) fun p_z =>
    Expr.jnz (.var p_z.fst) (
      Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 1024)) fun p_inc =>
      Expr.store (t := i64) (.imm 1) (.var p_inc.fst) (
      Expr.ret (.imm false, ())))
    (Expr.jump Js_zero.fst ())))))

/-- Soundness proof for `raGarbBodyAst`. -/
public theorem ra_garb_body {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p : BitVec 64} {hdr sz nsz : BitVec 32} {taut : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Js_done : Cont []}
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hbrk : RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat)
    (hclr : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat nsz.toNat)
    (hm3 : RaScanMem0 F hp h0 h_out h_out vs3 R m3)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat) →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hDone : ∀ h5 vs5 m5, RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → Js_done () m5) :
    wp Γ Q X (raGarbBodyAst Js_done hp h0.arena p hdr sz taut nsz) m3 := by
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := by
    rw [← hac_out]; exact ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hwf.2.1
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hclr.len .arena (by decide)
  unfold dimacsBound at hac0
  obtain ⟨hlm3_zero, har3_lt, _, har3_out, _, hent3⟩ := ra_clear3_done hbrk hclr (Nat.lt_irrefl _)
  let ag4 : BitVec 64 := h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz
  obtain ⟨hp_lt3, heq4, hd4⟩ :=
    ra_garb_step (ag4 := ag4) ho hp_ref hsz_eq hhdr_eq hclr hlm3_zero har3_out
  let h4 := h_out.set_arena_garbage ag4
  let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 0x00080000#32) }
  have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
    bv64_mul4_div4 p (by rw [hac_out] at hale_o; omega)
  have hp_ar3' : (p * 4#64).toNat / 4 < vs3.arena.length := by rw [hp_div]; exact hp_lt3
  unfold raGarbBodyAst
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pk pk_h _ _ m4 hm4_raw
      have hpk_eq : pk = vs4.arena := by
        dsimp only [vs4]; rw [pk_h, hp_div]
      have hm4_open : RaScanMem0 F hp h0 h_out h4 vs4 R m4 := by
        unfold RaScanMem0; dsimp only [h4, ag4, vs4]; rw [ra_scanRest_eq]
        rw [hpk_eq] at hm4_raw; framecalc using hm4_raw
      clear hm4_raw
      have hm4_closed : (SubstMem hp h4 substClausesArrs vs4 ⋆ F hp h4 ⋆ R) m4 :=
        ra_close_mem0 hF ho.fr heq4 hm4_open
      -- Join 1: after `!taut && nsz == 0`
      refine wp_join0 (fun mz => mz = m4)
        (fun _ mz hmz => ?_) (fun _ hJz => ?_)
      · subst hmz; rw [Blocks.get_here]
        -- Join 2: after `!taut && nsz == 1`
        refine wp_join0
          (fun mu => ∃ h5 vs5, RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 ∧
            (taut = false ∧ nsz.toNat = 2 → h5 = h4 ∧ vs5 = vs4 ∧ mu = m4) ∧
            (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) mu)
          (fun _ mu ⟨h5, vs5, hd5, h5_eq4, hmu⟩ => ?_) (fun _ hJu => ?_)
        · rw [Blocks.get_here]
          -- Join 3: after `!taut && nsz == 2`
          refine wp_join0
            (fun mb => ∃ h6 vs6, RaDonePure F0 F_cur h0 h_out h6 vs0 vs_out vs6 ∧
              (SubstMem hp h6 substClausesArrs vs6 ⋆ F hp h6 ⋆ R) mb)
            (fun _ mb ⟨h6, vs6, hd6, hmb⟩ => by
              rw [Blocks.get_here]; exact hDone h6 vs6 mb hd6 hmb)
            (fun _ hJb => ?_)
          cases ht : taut
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hnsz2_bv : nsz = 2#32 := by assumption
                  have hnsz2 : nsz.toNat = 2 := by rw [hnsz2_bv]; rfl
                  obtain ⟨rfl, rfl, rfl⟩ := h5_eq4 ⟨ht, hnsz2⟩
                  obtain ⟨hp3_lt4, hp4_lt4, hent_bin⟩ := ra_addbin_prep ho hp_ref hng hsz_eq harl3
                    (vs5 := vs4) rfl rfl (by rw [← hnsz2]; exact hent3 ht)
                  have hp3_toNat : (p + 3#64).toNat = p.toNat + 3 := by
                    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
                      Nat.mod_eq_of_lt (by rw [hac_out] at hale_o; omega)]
                  have hp4_toNat : (p + 4#64).toNat = p.toNat + 4 := by
                    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                      Nat.mod_eq_of_lt (by rw [hac_out] at hale_o; omega)]
                  have hp3_div : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 := by
                    rw [bv64_mul4_div4 _ (by rw [hp3_toNat, hac_out] at *; omega), hp3_toNat]
                  have hp4_div : ((p + 4#64) * 4#64).toNat / 4 = p.toNat + 4 := by
                    rw [bv64_mul4_div4 _ (by rw [hp4_toNat, hac_out] at *; omega), hp4_toNat]
                  have hp3_ar' : ((p + 3#64) * 4#64).toNat / 4 < vs4.arena.length := by
                    rw [hp3_div]; exact hp3_lt4
                  have hp4_ar' : ((p + 4#64) * 4#64).toNat / 4 < vs4.arena.length := by
                    rw [hp4_div]; exact hp4_lt4
                  have hm4_ld := hm4_open
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hla_eq : vs4.arena[((p + 3#64) * 4#64).toNat / 4]'hp3_ar' =
                          vs4.arena[p.toNat + 3]?.getD 0#32 := by
                        rw [getElem_congr_idx _ _ hp3_div, List.getElem?_eq_getElem hp3_lt4,
                          Option.getD_some]
                      have hlb_eq : vs4.arena[((p + 4#64) * 4#64).toNat / 4]'hp4_ar' =
                          vs4.arena[p.toNat + 4]?.getD 0#32 := by
                        rw [getElem_congr_idx _ _ hp4_div, List.getElem?_eq_getElem hp4_lt4,
                          Option.getD_some]
                      refine ra_wp_call' hAddBin ?_
                      dsimp only [vals, Arg.val]
                      refine ⟨F0, F_cur, h4, vs4, R, hd4.hb, hd4.len, hd4.inv.core.witness,
                        hd4.inv.core.cur_level_zero, hd4.inv.core.dense_zero,
                        fun _ _ => by rw [hla_eq, hlb_eq]; exact hent_bin, hm4_closed, ?_⟩
                      intro br h6 vs6 m6 hfr6 hb6 hlen6 hw6 hl06 hdm6 hfl6 hal6 har6 hpres6 _
                        h20 _ hm6
                      have hd6 := ra_after_bin hd4 hfr6 hb6 hlen6 hw6 hl06 hdm6 hfl6 hal6 har6
                        hpres6
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hbr20 : br = 20#64 := by assumption
                            exact hQ false h6 vs6 m6 hd6.fr hd6.hb hd6.len hd6.inv hd6.fuel_eq
                              hd6.alen_eq (hd6.refs_eq.trans ho.refs_eq) (fun _ => (h20 hbr20).1)
                              hm6
                        · ftactic =>
                            refine wp_join0
                              (fun mo => (SubstMem hp h6 substClausesArrs vs6 ⋆ F hp h6 ⋆ R) mo)
                              (fun _ mo hmo => ?_) (fun _ hJoom => ?_)
                            · rw [Blocks.get_here]
                              have hmo' : (Eq (h6.At hp) ⋆ ArrSet h6 substClausesArrs vs6 ⋆
                                  F hp h6 ⋆ R) mo := by
                                unfold SubstMem at hmo; framecalc using hmo
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i mo' hmo_s
                                  obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ :=
                                    ra_set_oom_inv hd6.hb hd6.len hd6.inv 1#64
                                  have hmo_f := ra_set_oom_mem (h := h6) (vs := vs6) (m := mo')
                                    hF 1#64 (by framecalc using hmo_s)
                                  exact hQ true (h6.set_oom 1#64) vs6 mo'
                                    (DenseHdrFrame.trans hd6.fr hfr_o) hb_o hlen_o hinv_o
                                    hd6.fuel_eq hd6.alen_eq (hd6.refs_eq.trans ho.refs_eq)
                                    (fun h => by cases h) hmo_f
                            · have hm6' : (Eq (h6.At hp) ⋆ ArrSet h6 substClausesArrs vs6 ⋆
                                  F hp h6 ⋆ R) m6 := by
                                unfold SubstMem at hm6; framecalc using hm6
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hm6
                                · ftactic => exact hm6
                                · ftactic => exact ⟨h6, vs6, hd6, hm6⟩
              · ftactic => exact ⟨h5, vs5, hd5, hmu⟩
          · sym =>
              fsteps_nogrp
              ftactic => exact ⟨h5, vs5, hd5, hmu⟩
        · -- Entry of Join 2 (`!taut && nsz == 1`)
          cases ht : taut
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hnsz1_bv : nsz = 1#32 := by assumption
                  have hnsz1 : nsz.toNat = 1 := by rw [hnsz1_bv]; rfl
                  obtain ⟨hp3_lt4, hlit_lt4, hent_u⟩ := ra_addunit_prep ho hd4 hp_ref hng hsz_eq
                    harl3 rfl har3_lt (by rw [← hnsz1]; exact hent3 ht)
                  have hp3_toNat : (p + 3#64).toNat = p.toNat + 3 := by
                    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
                      Nat.mod_eq_of_lt (by rw [hac_out] at hale_o; omega)]
                  have hp3_div : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 := by
                    rw [bv64_mul4_div4 _ (by rw [hp3_toNat, hac_out] at *; omega), hp3_toNat]
                  have hp3_ar' : ((p + 3#64) * 4#64).toNat / 4 < vs4.arena.length := by
                    rw [hp3_div]; exact hp3_lt4
                  have hm4_ld := hm4_open
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hlu_eq : vs4.arena[((p + 3#64) * 4#64).toNat / 4]'hp3_ar' =
                          vs4.arena[p.toNat + 3]?.getD 0#32 := by
                        rw [getElem_congr_idx _ _ hp3_div, List.getElem?_eq_getElem hp3_lt4,
                          Option.getD_some]
                      refine ra_wp_call' hAddUnit ?_
                      dsimp only [vals, Arg.val]
                      refine ⟨F0, F_cur, h4, vs4, R, hd4.hb, hd4.len, hd4.inv.core.witness,
                        hd4.inv.core.cur_level_zero, hd4.inv.core.dense_zero,
                        fun _ => by rw [hlu_eq]; exact hent_u, hm4_closed, ?_⟩
                      intro ok_u h5 vs5 m5 hfr5 hb5 hlen5 hw5 hl05 hdm5 hfl5 hal5 har5 hpres5
                        hfail5 hm5
                      have hd5 := ra_after_unit hd4 hfr5 hb5 hlen5 hw5 hl05 hdm5 hfl5 hal5 har5
                        hpres5
                      cases ok_u
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hQ false h5 vs5 m5 hd5.fr hd5.hb hd5.len hd5.inv hd5.fuel_eq
                              hd5.alen_eq (hd5.refs_eq.trans ho.refs_eq)
                              (fun _ => (hfail5 (by rw [hlu_eq]; exact hlit_lt4) rfl).1) hm5
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨h5, vs5, hd5, fun h => by omega, hm5⟩
              · ftactic => exact ⟨h4, vs4, hd4, fun _ => ⟨rfl, rfl, rfl⟩, hm4_closed⟩
          · sym =>
              fsteps_nogrp
              ftactic => exact ⟨h4, vs4, hd4, (fun h => by rw [ht] at h; cases h.1), hm4_closed⟩
      · -- Entry of Join 1 (`!taut && nsz == 0`: unreachable by `hbrk.nsz_pos`)
        cases ht : taut
        · have hpos := hbrk.nsz_pos ht
          sym =>
            fsteps_nogrp
            ftactic => rfl
        · sym =>
            fsteps_nogrp
            ftactic => rfl

/-! ## 3. Post-Clear Branch: Garbage vs In-Place Shrink (`raPostClearAst` & `ra_post_clear`) -/

/-- AST after Loop 3 (`lit_mark` clear): `if (taut || nsz <= 2) ... else if (nsz < sz) ...`. -/
public abbrev raPostClearAst (J : Cont [i64]) (hp ar_ptr p : BitVec 64)
    (hdr sz : BitVec 32) (np : BitVec 64) (taut : Bool) (nsz : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.jump J (.var np, ())) Blocks.nil)
  (fun Js_done =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      raGarbBodyAst Js_done.fst hp ar_ptr p hdr sz taut nsz) Blocks.nil)
    (fun Js_garb =>
      Expr.jnz (.var taut) (Expr.jump Js_garb.fst ()) (
      Expr.let_ (raOp2 (.cmp .ule i32 .bool (by decide)) (.var nsz) (.imm 2)) fun p_4 =>
      Expr.jnz (.var p_4.fst) (Expr.jump Js_garb.fst ()) (
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.jump Js_done.fst ()) Blocks.nil)
      (fun Js_shd =>
        Expr.let_ (raOp2 (.cmp .ult i32 .bool (by decide)) (.var nsz) (.var sz)) fun p_5 =>
        Expr.jnz (.var p_5.fst) (
          Expr.let_ (raOp2 (.add i64) (.var p) (.imm 2)) fun p_6 =>
          Expr.let_ (raOp2 (.mul i64) (.var p_6.fst) (.imm 4)) fun p_7 =>
          Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_7.fst)) fun p_8 =>
          Expr.store (t := i32) (.var nsz) (.var p_8.fst) (
          Expr.let_ (raOp2 (.add i64) (.var p) (.imm 1)) fun p_9 =>
          Expr.let_ (raOp2 (.mul i64) (.var p_9.fst) (.imm 4)) fun p_10 =>
          Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_10.fst)) fun p_11 =>
          Expr.store (t := i32) (.imm 2) (.var p_11.fst) (
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.jump Js_shd.fst ()) Blocks.nil)
          (fun Js_shrk =>
            Expr.let_ (raOp2 (.and i32) (.var hdr) (.imm 8388608)) fun p_12 =>
            Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_12.fst) (.imm 0)) fun p_13 =>
            Expr.jnz (.var p_13.fst) (
              Expr.let_ (raOp2 (.mul i64) (.var p) (.imm 4)) fun p_14 =>
              Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_14.fst)) fun p_15 =>
              Expr.let_ (raOp2 (.or i32) (.var hdr) (.imm 8388608)) fun p_16 =>
              Expr.store (t := i32) (.var p_16.fst) (.var p_15.fst) (
              Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_17 =>
              Expr.let_ (raOp1 (.zext 32 64) (.var sz)) fun p_sz =>
              Expr.let_ (raOp2 (.add i64) (.var p_17.fst) (.var p_sz.fst)) fun p_e1 =>
              Expr.let_ (raOp2 (.sub i64) (.var p_e1.fst) (.imm 1)) fun p_e2 =>
              Expr.let_ (raOp2 (.mul i64) (.var p_e2.fst) (.imm 4)) fun p_e3 =>
              Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_e3.fst)) fun p_e4 =>
              Expr.store (t := i32) (.imm 4294967295) (.var p_e4.fst)
                (Expr.jump Js_shrk.fst ())))
            (Expr.jump Js_shrk.fst ())))))
        (Expr.jump Js_shd.fst ()))))))

/-- Soundness proof for `raPostClearAst`. -/
public theorem ra_post_clear {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p np : BitVec 64} {hdr sz nsz : BitVec 32} {taut : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {J : Cont [i64]}
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hp2_get : vs_out.arena[p.toNat + 2]? = some sz)
    (hbrk : RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat)
    (hclr : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat nsz.toNat)
    (hm3 : RaScanMem0 F hp h0 h_out h_out vs3 R m3)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat) →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hNext : ∀ h5 vs5 m5, RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → J (np, ()) m5) :
    wp Γ Q X (raPostClearAst J hp h0.arena p hdr sz np taut nsz) m3 := by
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := by
    rw [← hac_out]; exact ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hwf.2.1
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hclr.len .arena (by decide)
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  unfold dimacsBound at hac0
  obtain ⟨hlm3_zero, har3_lt, har3_pw, har3_out, har3_pad, hent3⟩ :=
    ra_clear3_done hbrk hclr (Nat.lt_irrefl _)
  unfold raPostClearAst
  -- Outer join `Js_done`: jumps `J (np, ())`
  refine wp_join0
    (fun md => ∃ h5 vs5, RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 ∧
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) md)
    (fun _ md ⟨h5, vs5, hd5, hmd⟩ => by
      rw [Blocks.get_here]; exact hNext h5 vs5 md hd5 hmd)
    (fun _ hJdone => ?_)
  -- Join `Js_garb`: executes `raGarbBodyAst`
  refine wp_join0 (fun mg => mg = m3)
    (fun _ mg hmg => by
      subst hmg; rw [Blocks.get_here]
      exact ra_garb_body hF hAddUnit hAddBin ho hp_ref hng hhdr_eq hsz_eq hbrk hclr hm3 hQ
        (fun h5 vs5 m5 hd5 hm5 => hJdone m5 ⟨h5, vs5, hd5, hm5⟩))
    (fun _ hJgarb => ?_)
  cases ht : taut
  · sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic =>
          have hnsz_gt2 : ¬ nsz.toNat ≤ 2 := by assumption
          have hnsz3 : 3 ≤ nsz.toNat := by omega
          have hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
              ((List.range nsz.toNat).map fun j =>
                (vs3.arena[p.toNat + 3 + j]?.getD 0#32).toNat)) := by
            refine entails_clause_subst (fun l hl => ?_)
              (ho.inv.core.witness.arena.entails p.toNat hp_ref hng)
            obtain ⟨j, hj, rfl⟩ := (arenaClauseLits_mem_iff (by omega)).mp hl
            rw [← hsz_eq] at hj
            obtain ⟨m', hm', heqv⟩ := hent3 ht j hj
            exact ⟨_, List.mem_map.mpr ⟨m', List.mem_range.mpr hm', rfl⟩, heqv⟩
          -- Join `Js_shd`: jumps `Js_done`
          refine wp_join0
            (fun ms => ∃ vs4, RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs4 ∧
              (SubstMem hp h_out substClausesArrs vs4 ⋆ F hp h_out ⋆ R) ms)
            (fun _ ms ⟨vs4, hd4, hms⟩ => by
              rw [Blocks.get_here]; exact hJdone ms ⟨h_out, vs4, hd4, hms⟩)
            (fun _ hJshd => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- nsz < sz: shrink in place
                rename_i pk1 pk1_h _ _ m4a pk2 pk2_h _ hm4a_raw
                have hnsz_lt : nsz.toNat < sz.toNat := by assumption
                have hp2_toNat : (p + 2#64).toNat = p.toNat + 2 := by
                  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
                    Nat.mod_eq_of_lt (by rw [hac_out] at hale_o; omega)]
                have hp1_toNat : (p + 1#64).toNat = p.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by rw [hac_out] at hale_o; omega)]
                have hp2_div : ((p + 2#64) * 4#64).toNat / 4 = p.toNat + 2 := by
                  rw [bv64_mul4_div4 _ (by rw [hp2_toNat, hac_out] at *; omega), hp2_toNat]
                have hp1_div : ((p + 1#64) * 4#64).toNat / 4 = p.toNat + 1 := by
                  rw [bv64_mul4_div4 _ (by rw [hp1_toNat, hac_out] at *; omega), hp1_toNat]
                let ar4a := (vs3.arena.set (p.toNat + 2) nsz).set (p.toNat + 1) 2#32
                have hpk2_eq : pk2 = ar4a := by
                  dsimp only [ar4a]; rw [pk2_h, pk1_h, hp2_div, hp1_div]
                have hm4a_open :
                    RaScanMem0 F hp h0 h_out h_out { vs3 with arena := ar4a } R m4a := by
                  unfold RaScanMem0; rw [ra_scanRest_eq]; rw [hpk2_eq] at hm4a_raw
                  framecalc using hm4a_raw
                clear hm4a_raw
                have har4a_len : ar4a.length = h_out.arena_cap.toNat := by
                  dsimp only [ar4a]; simp [harl3]
                -- Join `Js_shrk`: jumps `Js_shd`
                refine wp_join0
                  (fun ms => ∃ vs4, RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs4 ∧
                    (SubstMem hp h_out substClausesArrs vs4 ⋆ F hp h_out ⋆ R) ms)
                  (fun _ ms ⟨vs4, hd4, hms⟩ => by
                    rw [Blocks.get_here]; exact hJshd ms ⟨vs4, hd4, hms⟩)
                  (fun _ hJshrk => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      -- (hdr & PH_SHRK) == 0: set PH_SHRK and write sentinel at p+3+sz-1
                      rename_i pk3 pk3_h _ _ m4b pk4 pk4_h _ hm4b_raw
                      have hshrk_z : (hdr &&& 0x00800000#32) = 0#32 := by assumption
                      have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
                        bv64_mul4_div4 p (by rw [hac_out] at hale_o; omega)
                      have hlast_toNat :
                          (p + 3#64 + BitVec.setWidth 64 sz - 1#64).toNat =
                          p.toNat + 3 + sz.toNat - 1 := by
                        have h1 := ra_off3_toNat (p := p) (k := sz)
                          (by rw [hac_out] at hale_o; rw [hsz_eq] at *; omega)
                        rw [BitVec.toNat_sub, h1, show (1#64 : BitVec 64).toNat = 1 from rfl]
                        have hbd : p.toNat + 3 + sz.toNat < 2 ^ 64 := by
                          rw [hac_out] at hale_o; rw [hsz_eq] at *; omega
                        omega
                      have hlast_div :
                          ((p + 3#64 + BitVec.setWidth 64 sz - 1#64) * 4#64).toNat / 4 =
                          p.toNat + 3 + sz.toNat - 1 := by
                        rw [bv64_mul4_div4 _ (by
                          rw [hlast_toNat, hac_out] at *; rw [hsz_eq] at *; omega),
                          hlast_toNat]
                      let ar4b := (ar4a.set p.toNat (hdr ||| 0x00800000#32)).set
                        (p.toNat + 3 + sz.toNat - 1) 0xFFFFFFFF#32
                      have hpk4_eq : pk4 = ar4b := by
                        dsimp only [ar4b]; rw [pk4_h, pk3_h, hp_div, hlast_div]
                      have hm4b_open : RaScanMem0 F hp h0 h_out h_out
                          { vs3 with arena := ar4b } R m4b := by
                        unfold RaScanMem0; rw [ra_scanRest_eq]
                        rw [hpk4_eq, ra_scanRest_eq] at hm4b_raw
                        framecalc using hm4b_raw
                      have hd4b := ra_shrink_lt_shrk0_step ho hp_ref hng hsz_eq hhdr_eq
                        hnsz3 hnsz_lt hshrk_z hclr hlm3_zero har3_pad har3_out har3_lt
                        har3_pw hent_n
                      exact ⟨{ vs3 with arena := ar4b }, hd4b,
                        ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm4b_open⟩
                  · ftactic =>
                      -- (hdr & PH_SHRK) != 0: keep sentinel, done
                      have hshrk_ne : (hdr &&& 0x00800000#32) ≠ 0#32 := by assumption
                      have hd4a := ra_shrink_lt_shrk1_step ho hp_ref hng hsz_eq hhdr_eq
                        hnsz3 hnsz_lt hshrk_ne hclr hlm3_zero har3_pad har3_out har3_lt
                        har3_pw hent_n
                      exact ⟨{ vs3 with arena := ar4a }, hd4a,
                        ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm4a_open⟩
            · ftactic =>
                -- nsz == sz: no header/size write needed
                have hnsz_ge : ¬ nsz.toNat < sz.toNat := by assumption
                have hnsz_eq : nsz.toNat = sz.toNat := by have := hbrk.core.nsz_le; omega
                have hd3 := ra_shrink_eq_step ho hp_ref hng hsz_eq hp2_get hnsz3 hnsz_eq hclr
                  hlm3_zero har3_pad har3_out har3_lt har3_pw hent_n
                exact ⟨vs3, hd3, ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm3⟩
  · sym =>
      fsteps_nogrp
      ftactic => rfl

/-! ## 4. Full Clause-Rewrite Body (`raRewriteAst` & `ra_rewrite_clause`) -/

/-- AST for the `chg = true` clause-rewrite body (Loop 2 dedup/taut + Loop 3 clear + post-clear). -/
public abbrev raRewriteAst (J : Cont [i64]) (hp ar_ptr rp_ptr lm_ptr p : BitVec 64)
    (hdr sz : BitVec 32) (np : BitVec 64) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, .bool, i32]]) (fun _ => Blocks.cons (fun p_1 =>
    Expr.group (sig := [[i32]]) (fun Js_c => Blocks.cons (fun p_2 =>
      Expr.let_ (raOp2 (.cmp .ult i32 .bool (by decide)) (.var p_2.fst) (.var p_1.snd.snd.fst))
        fun p_3 =>
      Expr.jnz (.var p_3.fst) (
        Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_c1 =>
        Expr.let_ (raOp1 (.zext 32 64) (.var p_2.fst)) fun p_c2 =>
        Expr.let_ (raOp2 (.add i64) (.var p_c1.fst) (.var p_c2.fst)) fun p_c3 =>
        Expr.let_ (raOp2 (.mul i64) (.var p_c3.fst) (.imm 4)) fun p_c4 =>
        Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_c4.fst)) fun p_c5 =>
        Expr.load i32 (.var p_c5.fst) fun ld =>
        Expr.let_ (raOp1 (.zext 32 64) (.var ld)) fun p_c6 =>
        Expr.let_ (raOp2 (.add i64) (.var lm_ptr) (.var p_c6.fst)) fun p_c7 =>
        Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_z8 =>
        Expr.store (t := i8) (.var p_z8.fst) (.var p_c7.fst) (
        Expr.let_ (raOp2 (.add i32) (.var p_2.fst) (.imm 1)) fun p_k1 =>
        Expr.jump Js_c.fst (.var p_k1.fst, ())))
      (raPostClearAst J hp ar_ptr p hdr sz np p_1.snd.fst p_1.snd.snd.fst)) Blocks.nil)
    (fun Js_c => Expr.jump Js_c.fst (.imm 0, ()))) Blocks.nil)
  (fun Js_brk =>
    Expr.group (sig := [[i32, i32]]) (fun Js_lp => Blocks.cons (fun p_1 =>
      Expr.let_ (raOp2 (.cmp .ult i32 .bool (by decide)) (.var p_1.fst) (.var sz)) fun p_2 =>
      Expr.jnz (.var p_2.fst) (
        Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_3 =>
        Expr.let_ (raOp1 (.zext 32 64) (.var p_1.fst)) fun p_4 =>
        Expr.let_ (raOp2 (.add i64) (.var p_3.fst) (.var p_4.fst)) fun p_5 =>
        Expr.let_ (raOp2 (.mul i64) (.var p_5.fst) (.imm 4)) fun p_6 =>
        Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_6.fst)) fun p_7 =>
        Expr.load i32 (.var p_7.fst) fun ld =>
        Expr.let_ (raOp1 (.zext 32 64) (.var ld)) fun p_8 =>
        Expr.let_ (raOp2 (.mul i64) (.var p_8.fst) (.imm 4)) fun p_9 =>
        Expr.let_ (raOp2 (.add i64) (.var rp_ptr) (.var p_9.fst)) fun p_10 =>
        Expr.load i32 (.var p_10.fst) fun ld_r =>
        Expr.let_ (raOp2 (.xor i32) (.var ld_r) (.imm 1)) fun p_11 =>
        Expr.let_ (raOp1 (.zext 32 64) (.var p_11.fst)) fun p_12 =>
        Expr.let_ (raOp2 (.add i64) (.var lm_ptr) (.var p_12.fst)) fun p_13 =>
        Expr.load i8 (.var p_13.fst) fun ld_1 =>
        Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_14 =>
        Expr.let_ (raOp1 (.zext 8 32) (.var ld_1)) fun p_15 =>
        Expr.let_ (raOp1 (.zext 8 32) (.var p_14.fst)) fun p_16 =>
        Expr.let_ (raOp2 (.cmp .ne i32 .bool (by decide)) (.var p_15.fst) (.var p_16.fst))
          fun p_17 =>
        Expr.jnz (.var p_17.fst)
          (Expr.jump Js_brk.fst (.var p_1.fst, .imm true, .var p_1.snd.fst, ())) (
        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_n =>
          Expr.let_ (raOp2 (.add i32) (.var p_1.fst) (.imm 1)) fun p_18 =>
          Expr.jump Js_lp.fst (.var p_18.fst, .var p_n.fst, ())) Blocks.nil)
        (fun Js_jn =>
          Expr.let_ (raOp1 (.zext 32 64) (.var ld_r)) fun p_18 =>
          Expr.let_ (raOp2 (.add i64) (.var lm_ptr) (.var p_18.fst)) fun p_19 =>
          Expr.load i8 (.var p_19.fst) fun ld_2 =>
          Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_20 =>
          Expr.let_ (raOp1 (.zext 8 32) (.var ld_2)) fun p_21 =>
          Expr.let_ (raOp1 (.zext 8 32) (.var p_20.fst)) fun p_22 =>
          Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_21.fst) (.var p_22.fst))
            fun p_23 =>
          Expr.jnz (.var p_23.fst) (
            Expr.let_ (raOp1 (.zext 32 64) (.var ld_r)) fun p_24 =>
            Expr.let_ (raOp2 (.add i64) (.var lm_ptr) (.var p_24.fst)) fun p_25 =>
            Expr.let_ (raOp1 (.trunc 32 8) (.imm 1)) fun p_26 =>
            Expr.store (t := i8) (.var p_26.fst) (.var p_25.fst) (
            Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_w1 =>
            Expr.let_ (raOp1 (.zext 32 64) (.var p_1.snd.fst)) fun p_27 =>
            Expr.let_ (raOp2 (.add i64) (.var p_w1.fst) (.var p_27.fst)) fun p_w2 =>
            Expr.let_ (raOp2 (.mul i64) (.var p_w2.fst) (.imm 4)) fun p_w3 =>
            Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_w3.fst)) fun p_w4 =>
            Expr.store (t := i32) (.var ld_r) (.var p_w4.fst) (
            Expr.let_ (raOp2 (.add i32) (.var p_1.snd.fst) (.imm 1)) fun p_n1 =>
            Expr.jump Js_jn.fst (.var p_n1.fst, ()))))
          (Expr.jump Js_jn.fst (.var p_1.snd.fst, ())))))
      (Expr.jump Js_brk.fst (.var p_1.fst, .imm false, .var p_1.snd.fst, ()))) Blocks.nil)
    (fun Js_lp => Expr.jump Js_lp.fst (.imm 0, .imm 0, ())))

/-- Soundness proof for `raRewriteAst`. -/
public theorem ra_rewrite_clause {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p np : BitVec 64} {hdr sz : BitVec 32}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {R : Mem 64 → Prop} {ml : Mem 64}
    {J : Cont [i64]}
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat)
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hp2_get : vs_out.arena[p.toNat + 2]? = some sz)
    (hml_open : RaScanMem0 F hp h0 h_out h_out vs_out R ml)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat) →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hNext : ∀ h5 vs5 m5, RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → J (np, ()) m5) :
    wp Γ Q X (raRewriteAst J hp h0.arena h0.repr h0.lit_mark p hdr sz np) ml := by
  have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := by
    rw [← hac_out]; exact ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hp_blk : p.toNat + 3 + sz.toNat ≤ h_out.arena_cap.toNat := by rw [hsz_eq]; omega
  have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hwf.2.1
  have hrepr_o : ReprEquiv F_cur h_out.cur_vars.toNat vs_out.repr := by
    rw [hcv_out, ho.repr_eq]; exact hrepr0
  unfold dimacsBound at hmx0 hac0
  unfold raRewriteAst
  -- Outer join `Js_brk`: receives `(k_end, taut, nsz, ())` after Loop 2
  refine wp_join_group (ts := [i32, .bool, i32])
    (fun (_, taut, nsz, ()) m2 => ∃ vs2,
      RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat ∧
      RaScanMem0 F hp h0 h_out h_out vs2 R m2)
    (fun _ ⟨_, taut, nsz, ⟨⟩⟩ m2 ⟨vs2, hbrk, hm2⟩ => ?_)
    (fun _ hBrk => ?_)
  · -- Body of `Js_brk`: Loop 3 (`lit_mark` clear) + `ra_post_clear`
    rw [Blocks.get_here]; dsimp only
    refine wp_loop_inv (ts := [i32])
      (fun (k3, ()) m3 => ∃ vs3,
        RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat k3.toNat ∧
        RaScanMem0 F hp h0 h_out h_out vs3 R m3)
      (fun (k3, ()) _ => nsz.toNat - k3.toNat) ?_ ?_
    · intro _ hLc
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs2, ra_clear3_init hbrk, hm2⟩
    rintro _ ⟨k3, ⟨⟩⟩ m3 ⟨vs3, hc3, hm3⟩ hLc
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk3_lt : k3.toNat < nsz.toNat := by assumption
          have hnsz_le := hbrk.core.nsz_le
          obtain ⟨hp3k_lt, hl_lt_lm, hc3'⟩ := ra_clear3_step ho.hb hbrk hc3 hk3_lt hp_blk
          have hk3_1 : (k3 + 1).toNat = k3.toNat + 1 :=
            ra_bv32_add1_toNat (by have := sz.isLt; omega)
          have hoff3 : (p + 3#64 + BitVec.setWidth 64 k3).toNat = p.toNat + 3 + k3.toNat :=
            ra_off3_toNat (by rw [hac_out] at hp_blk; omega)
          have hoff3_div : ((p + 3#64 + BitVec.setWidth 64 k3) * 4#64).toNat / 4 =
              p.toNat + 3 + k3.toNat := by
            rw [bv64_mul4_div4 _ (by rw [hoff3, hac_out] at *; omega), hoff3]
          have hoff3_ar' :
              ((p + 3#64 + BitVec.setWidth 64 k3) * 4#64).toNat / 4 < vs3.arena.length := by
            rw [hoff3_div]; exact hp3k_lt
          let l3 := vs3.arena[((p + 3#64 + BitVec.setWidth 64 k3) * 4#64).toNat / 4]'hoff3_ar'
          have hl3_eq : vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32 = l3 := by
            dsimp only [l3]; rw [getElem_congr_idx _ _ hoff3_div,
              List.getElem?_eq_getElem hp3k_lt, Option.getD_some]
          have hl3_64 : (BitVec.setWidth 64 l3).toNat = l3.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := l3.isLt; omega)]
          have hl3_lt_lm : (BitVec.setWidth 64 l3).toNat < vs3.lit_mark.length := by
            rw [hl3_64, ← hl3_eq]; exact hl_lt_lm
          sym =>
            fsteps_nogrp
            · ftactic => rw [hk3_1]; omega
            · ftactic =>
                rename_i m3' pk pk_h _ hm3'_raw
                have hpk_eq : pk = vs3.lit_mark.set
                    (vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32).toNat 0#8 := by
                  rw [pk_h, hl3_eq]
                refine ⟨{ vs3 with lit_mark :=
                    vs3.lit_mark.set (vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32).toNat 0#8 },
                  by rw [hk3_1]; exact hc3', ?_⟩
                change RaScanMem0 F hp h0 h_out h_out _ R m3'
                unfold RaScanMem0; rw [ra_scanRest_eq]; rw [hpk_eq] at hm3'_raw
                framecalc using hm3'_raw
      · ftactic =>
          have hk3_ge : ¬ k3.toNat < nsz.toNat := by assumption
          have hk3_eq : k3.toNat = nsz.toNat := by have := hc3.k3_le; omega
          rw [hk3_eq] at hc3
          exact ra_post_clear hF hAddUnit hAddBin ho hp_ref hng hhdr_eq hsz_eq hp2_get hbrk hc3
            hm3 hQ hNext
  · -- Entry of `Js_brk`: Loop 2 (`while (k < sz)`)
    refine wp_loop_inv (ts := [i32, i32])
      (fun (k, nsz, ()) m2 => ∃ vs2,
        RaLoop2Inv F_cur h_out vs_out vs2 p.toNat sz.toNat k.toNat nsz.toNat ∧
        RaScanMem0 F hp h0 h_out h_out vs2 R m2)
      (fun (k, _, ()) _ => sz.toNat - k.toNat) ?_ ?_
    · intro _ hLp
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs_out, ra_loop2_init ho hp_ref hng hsz_eq, hml_open⟩
    rintro _ ⟨k, nsz, ⟨⟩⟩ m2 ⟨vs2, hi, hm2⟩ hLp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by assumption
          have hnsz_k := hi.nsz_k
          obtain ⟨hp3k_lt, hl2_lt, hl2_rp, hrl2_lt, hrl2_eqv, hneg_lt_lm, hrl2_lt_lm⟩ :=
            ra_loop2_lit_prep ho.hb hrepr_o hi hk_lt hp_blk
          have hk1 : (k + 1).toNat = k.toNat + 1 :=
            ra_bv32_add1_toNat (by have := sz.isLt; omega)
          have hnsz1 : (nsz + 1).toNat = nsz.toNat + 1 :=
            ra_bv32_add1_toNat (by have := sz.isLt; omega)
          have hoff3 : (p + 3#64 + BitVec.setWidth 64 k).toNat = p.toNat + 3 + k.toNat :=
            ra_off3_toNat (by rw [hac_out] at hp_blk; omega)
          have hoff3_div : ((p + 3#64 + BitVec.setWidth 64 k) * 4#64).toNat / 4 =
              p.toNat + 3 + k.toNat := by
            rw [bv64_mul4_div4 _ (by rw [hoff3, hac_out] at *; omega), hoff3]
          have hoff3_ar' :
              ((p + 3#64 + BitVec.setWidth 64 k) * 4#64).toNat / 4 < vs2.arena.length := by
            rw [hoff3_div]; exact hp3k_lt
          let l2 := vs2.arena[((p + 3#64 + BitVec.setWidth 64 k) * 4#64).toNat / 4]'hoff3_ar'
          have hl2_eq : vs2.arena[p.toNat + 3 + k.toNat]?.getD 0#32 = l2 := by
            dsimp only [l2]; rw [getElem_congr_idx _ _ hoff3_div,
              List.getElem?_eq_getElem hp3k_lt, Option.getD_some]
          have hl2_orig : vs2.arena[p.toNat + 3 + k.toNat]? = some l2 := by
            dsimp only [l2]; rw [getElem_congr_idx _ _ hoff3_div, List.getElem?_eq_getElem hp3k_lt]
          have hl2_64 : (BitVec.setWidth 64 l2).toNat = l2.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := l2.isLt; omega)]
          have hl2_div : (BitVec.setWidth 64 l2 * 4#64).toNat / 4 = l2.toNat := by
            rw [bv64_mul4_div4 _ (by have := l2.isLt; rw [hl2_64]; omega), hl2_64]
          have hl2_rp' : (BitVec.setWidth 64 l2 * 4#64).toNat / 4 < vs2.repr.length := by
            rw [hl2_div, ← hl2_eq]; exact hl2_rp
          let rl2 := vs2.repr[(BitVec.setWidth 64 l2 * 4#64).toNat / 4]'hl2_rp'
          have hrl2_eq : vs2.repr[l2.toNat]?.getD 0#32 = rl2 := by
            dsimp only [rl2]; rw [getElem_congr_idx _ _ hl2_div,
              List.getElem?_eq_getElem (by rw [← hl2_eq]; exact hl2_rp), Option.getD_some]
          have hrl2_lt' : rl2.toNat < 2 * h_out.cur_vars.toNat := by
            rw [← hrl2_eq, ← hl2_eq]; exact hrl2_lt
          have hrl2_eqv' : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat := by
            rw [← hrl2_eq, ← hl2_eq]; exact hrl2_eqv
          have hneg_64 : (BitVec.setWidth 64 (rl2 ^^^ 1#32)).toNat = (rl2 ^^^ 1#32).toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (rl2 ^^^ 1#32).isLt; omega)]
          have hneg_lm' : (BitVec.setWidth 64 (rl2 ^^^ 1#32)).toNat < vs2.lit_mark.length := by
            rw [hneg_64, ← hrl2_eq, ← hl2_eq]; exact hneg_lt_lm
          have hrl2_64 : (BitVec.setWidth 64 rl2).toNat = rl2.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := rl2.isLt; omega)]
          have hrl2_lm' : (BitVec.setWidth 64 rl2).toNat < vs2.lit_mark.length := by
            rw [hrl2_64, ← hrl2_eq, ← hl2_eq]; exact hrl2_lt_lm
          have hrl2_at : vs2.repr[l2.toNat]'(by rw [← hl2_eq]; exact hl2_rp) = rl2 := by
            dsimp only [rl2]; exact (getElem_congr_idx _ _ hl2_div).symm
          have hidx_ar : (p.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              p.toNat + 3 + k.toNat := by
            have hbd : p.toNat + 3 + k.toNat < 2 ^ 64 := by rw [hac_out] at hp_blk; omega
            rw [Nat.mod_eq_of_lt hbd, show (4 % 2 ^ 64 : Nat) = 4 from rfl,
              Nat.mod_eq_of_lt (by rw [hac_out] at hp_blk; omega),
              Nat.mul_div_cancel _ (by omega)]
          have hl2_at :
              vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                rw [hidx_ar]; exact hp3k_lt) = l2 := by
            dsimp only [l2]; exact getElem_congr_idx _ _ (hidx_ar.trans hoff3_div.symm)
          have hrl2_hc :
              vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                  rw [hl2_at, ← hl2_eq]; exact hl2_rp) = rl2 :=
            (getElem_congr_idx _ _ (congrArg BitVec.toNat hl2_at)).trans hrl2_at
          have hlm_neg_hc :
              vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                  rw [hl2_at, ← hl2_eq]; exact hl2_rp) ^^^ 1#32).toNat]'(by
                    rw [hrl2_hc, ← hneg_64]; exact hneg_lm') =
              vs2.lit_mark[(rl2 ^^^ 1#32).toNat]'(by rw [← hneg_64]; exact hneg_lm') :=
            getElem_congr_idx _ _ (congrArg (fun x => (x ^^^ 1#32).toNat) hrl2_hc)
          have hlm_pos_hc :
              vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                  rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                    rw [hrl2_hc, ← hrl2_64]; exact hrl2_lm') =
              vs2.lit_mark[rl2.toNat]'(by rw [← hrl2_64]; exact hrl2_lm') :=
            getElem_congr_idx _ _ (congrArg BitVec.toNat hrl2_hc)
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- Tautology detected: lm[rl2 ^ 1] != 0 -> break with (k, true, nsz)
                exact ⟨vs2, ⟨hi.core, (fun h => by cases h), (fun h => by cases h)⟩, hm2⟩
            · ftactic =>
                -- Not tautology: lm[rl2 ^ 1] == 0
                have hneg_z8 : vs2.lit_mark[rl2.toNat ^^^ 1]?.getD 0#8 = 0#8 := by
                  have hc_raw : BitVec.setWidth 32
                      (vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                          rw [hl2_at, ← hl2_eq]; exact hl2_rp) ^^^ 1#32).toNat]'(by
                            rw [hrl2_hc, ← hneg_64]; exact hneg_lm')) =
                      BitVec.setWidth 32 (BitVec.setWidth 8 0#32) := by assumption
                  rw [hlm_neg_hc] at hc_raw
                  have h0 : BitVec.setWidth 32 (BitVec.setWidth 8 0#32) = 0#32 := by decide
                  have hc_z8 := ra_bv8_setWidth32_eq_zero (h0 ▸ hc_raw)
                  rw [getElem_congr_idx _ _ (ra_bv32_xor1_toNat rl2)] at hc_z8
                  rw [List.getElem?_eq_getElem (by
                    rw [← ra_bv32_xor1_toNat, ← hneg_64]; exact hneg_lm'), Option.getD_some]
                  exact hc_z8
                -- Inner join `Js_jn`: receives updated `nsz'`
                refine wp_join_group (ts := [i32])
                  (fun (nsz', ()) m2' => ∃ vs2',
                    RaLoop2Inv F_cur h_out vs_out vs2' p.toNat sz.toNat (k.toNat + 1) nsz'.toNat ∧
                    RaScanMem0 F hp h0 h_out h_out vs2' R m2')
                  (fun _ ⟨nsz', ⟨⟩⟩ m2' ⟨vs2', hi', hm2'⟩ => by
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hk1]; omega
                      · ftactic => exact ⟨vs2', by rw [hk1]; exact hi', hm2'⟩)
                  (fun _ hJn => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      -- lm[rl2] == 0: push rl2
                      have hpos_z8 : vs2.lit_mark[rl2.toNat]?.getD 0#8 = 0#8 := by
                        have hc_raw : BitVec.setWidth 32
                            (vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) %
                              2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                                  rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                                    rw [hrl2_hc, ← hrl2_64]; exact hrl2_lm')) =
                            BitVec.setWidth 32 (BitVec.setWidth 8 0#32) := by assumption
                        rw [hlm_pos_hc] at hc_raw
                        have h0 : BitVec.setWidth 32 (BitVec.setWidth 8 0#32) = 0#32 := by decide
                        have hc_z8 := ra_bv8_setWidth32_eq_zero (h0 ▸ hc_raw)
                        rw [List.getElem?_eq_getElem (by rw [← hrl2_64]; exact hrl2_lm'),
                          Option.getD_some]
                        exact hc_z8
                      have hoff_n : (p + 3#64 + BitVec.setWidth 64 nsz).toNat =
                          p.toNat + 3 + nsz.toNat :=
                        ra_off3_toNat (by rw [hac_out] at hp_blk; omega)
                      have hoff_n_div :
                          ((p + 3#64 + BitVec.setWidth 64 nsz) * 4#64).toNat / 4 =
                          p.toNat + 3 + nsz.toNat := by
                        rw [bv64_mul4_div4 _ (by rw [hoff_n, hac_out] at *; omega), hoff_n]
                      have harl2 : vs2.arena.length = h_out.arena_cap.toNat :=
                        hi.core.len .arena (by decide)
                      have hoff_n_ar' :
                          ((p + 3#64 + BitVec.setWidth 64 nsz) * 4#64).toNat / 4 <
                          vs2.arena.length := by
                        rw [hoff_n_div, harl2]; omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i pklm pklm_h _ _ m2' pkar pkar_h _ hm2'_raw
                          let vs2' : ArrVals :=
                            { vs2 with
                              lit_mark := vs2.lit_mark.set rl2.toNat 1#8
                              arena := vs2.arena.set (p.toNat + 3 + nsz.toNat) rl2 }
                          have hpklm_eq : pklm = vs2'.lit_mark := by
                            dsimp only [vs2']; rw [pklm_h]; exact congrArg (fun x : BitVec 32 =>
                              vs2.lit_mark.set x.toNat 1#8) hrl2_at
                          have hpkar_eq : pkar = vs2'.arena := by
                            dsimp only [vs2']; rw [pkar_h, hoff_n_div]
                            exact congrArg (vs2.arena.set (p.toNat + 3 + nsz.toNat)) hrl2_at
                          have hi' := ra_push_step ho.hb hk_lt hi hp_blk hl2_orig hrl2_lt' hrl2_eqv'
                            hneg_z8 hpos_z8
                          refine ⟨vs2', by rw [hnsz1]; exact hi', ?_⟩
                          change RaScanMem0 F hp h0 h_out h_out vs2' R m2'
                          unfold RaScanMem0; dsimp only [vs2']; rw [ra_scanRest_eq]
                          rw [hpklm_eq, hpkar_eq] at hm2'_raw; framecalc using hm2'_raw
                  · ftactic =>
                      -- lm[rl2] != 0: duplicate literal, skip
                      have hpos_nz8 : vs2.lit_mark[rl2.toNat]?.getD 0#8 ≠ 0#8 := by
                        have hc_raw : BitVec.setWidth 32
                            (vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) %
                              2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                                  rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                                    rw [hrl2_hc, ← hrl2_64]; exact hrl2_lm')) ≠
                            BitVec.setWidth 32 (BitVec.setWidth 8 0#32) := by assumption
                        rw [hlm_pos_hc] at hc_raw
                        intro hz
                        have h0 : BitVec.setWidth 32 (BitVec.setWidth 8 0#32) = 0#32 := by decide
                        rw [h0] at hc_raw; apply hc_raw
                        rw [List.getElem?_eq_getElem (by rw [← hrl2_64]; exact hrl2_lm'),
                          Option.getD_some] at hz
                        rw [hz]; rfl
                      exact ⟨vs2, ra_loop2_dup_step ho.hb hi hk_lt hrl2_lt' hl2_orig hrl2_eqv'
                        hpos_nz8, hm2⟩
      · ftactic =>
          -- Loop 2 normal exit: k == sz, taut = false
          have hk_ge : ¬ k.toNat < sz.toNat := by assumption
          have hk_eq : k.toNat = sz.toNat := by have := hi.k_le; omega
          exact ⟨vs2, ⟨hi.core, fun _ => hi.nsz_pos (by omega),
            fun _ j hj => hi.ent j (by omega)⟩, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
