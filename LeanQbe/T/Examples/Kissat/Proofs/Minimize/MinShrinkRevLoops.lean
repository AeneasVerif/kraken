/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.MinShrinkLoops
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Post-Loop ASTs & WP Proofs for `kissat_shrink_and_minimize_impl`
(`Proofs.Minimize.MinShrinkRevLoops`)

Factored AST definitions and FrameCalc WP proofs for compaction, mark clearing (full & list),
and the double-reversal segment of `kissat_shrink_and_minimize_impl`.
(`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`.)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize

private theorem rev_bv64_add1 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem rev_bv64_sub1 {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ a.toNat; exact h))]; rfl

private theorem rev_bv64_mul4_div4 {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat / 4 = a.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt h, Nat.mul_div_right _ (by decide : 0 < 4)]

private theorem rev_bv32_zext64 (a : BitVec 32) : (a.setWidth 64).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))]

private theorem rev_bv64_lshr1 (a : BitVec 64) : (a >>> 1#64).toNat = a.toNat / 2 := by
  change (a >>> (1 : Nat)).toNat = a.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

/-! ## 1. Post-Loop AST Builders -/

public noncomputable abbrev minShrinkCompactExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (pTmp tlen : V i64) (k : V i64 → Expr V C rs) : Expr V C rs :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[i64, i64]]) (fun Js => .cons (fun p16 =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p16.snd.fst, .var tlen, ())) fun cmp =>
    .jnz (.var cmp.fst)
      (.group (sig := [[i64]]) (fun _Js1 => .cons (fun pk =>
         .let_ (op64 (.add i64) (.var p16.snd.fst) (.imm 1)) fun k1 =>
         .jump Js.fst (.var pk.fst, .var k1.fst, ())) .nil) fun Jn =>
       .let_ (op64 (.mul i64) (.var p16.snd.fst) (.imm 4)) fun off =>
       .let_ (op64 (.add i64) (.var pTmp) (.var off.fst)) fun addr =>
       .load i32 (.var addr.fst) fun ld =>
       .let_ (Op.mk (.cmp .ne i32 .bool rfl)
         (.var ld, (@Arg.imm V i32 (4294967295 : BitVec 32)), ())) fun hne =>
       .jnz (.var hne.fst)
         (.let_ (op64 (.mul i64) (.var p16.fst) (.imm 4)) fun koff =>
          .let_ (op64 (.add i64) (.var pTmp) (.var koff.fst)) fun kaddr =>
          .let_ (op64 (.mul i64) (.var p16.snd.fst) (.imm 4)) fun roff =>
          .let_ (op64 (.add i64) (.var pTmp) (.var roff.fst)) fun raddr =>
          .load i32 (.var raddr.fst) fun rv =>
          .store (.var rv) (.var kaddr.fst)
            (.let_ (op64 (.add i64) (.var p16.fst) (.imm 1)) fun kp1 =>
             .jump Jn.fst (.var kp1.fst, ())))
         (.jump Jn.fst (.var p16.fst, ())))
      (k p16.fst)) .nil) (fun Js => .jump Js.fst (.imm 1, .imm 1, ()))

public noncomputable abbrev minShrinkClearFullExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (pMark cv : V i64) (Jout : C []) : Expr V C rs :=
  .group (sig := [[i64]]) (fun Js1 => .cons (fun p =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .var cv, ())) fun cmp =>
    .jnz (.var cmp.fst)
      (.let_ (Op.mk (.add i64) (.var pMark, .var p.fst, ())) fun maddr =>
       .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun z8 =>
       .store (.var z8.fst) (.var maddr.fst)
         (.let_ (Op.mk (.add i64) (.var p.fst, .imm 1, ())) fun v1 =>
          .jump Js1.fst (.var v1.fst, ())))
      (.jump Jout ())) .nil) (fun Js => .jump Js.fst (.imm 0, ()))

public noncomputable abbrev minShrinkClearListExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (h pMark pMclr cv : V i64) (Jout : C []) : Expr V C rs :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[i64]]) (fun Js1 => .cons (fun p22 =>
    .let_ (op64 (.add i64) (.var h) (.imm 272)) fun pmcl =>
    .load i64 (.var pmcl.fst) fun mcl =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p22.fst, .var mcl, ())) fun cmp =>
    .jnz (.var cmp.fst)
      (.let_ (op64 (.mul i64) (.var p22.fst) (.imm 4)) fun zoff =>
       .let_ (op64 (.add i64) (.var pMclr) (.var zoff.fst)) fun zaddr =>
       .load i32 (.var zaddr.fst) fun zv =>
       .group (sig := [[]]) (fun _Js => .cons (fun _ =>
          .let_ (op64 (.add i64) (.var p22.fst) (.imm 1)) fun z1 =>
          .jump Js1.fst (.var z1.fst, ())) .nil) fun Jn =>
       .let_ (Op.mk (.zext 32 64) (.var zv, ())) fun zv64_1 =>
       .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var zv64_1.fst, .var cv, ())) fun hcv =>
       .jnz (.var hcv.fst)
         (.let_ (Op.mk (.zext 32 64) (.var zv, ())) fun zv64_2 =>
          .let_ (op64 (.add i64) (.var pMark) (.var zv64_2.fst)) fun maddr =>
          .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun z8 =>
          .store (.var z8.fst) (.var maddr.fst) (.jump Jn.fst ()))
         (.jump Jn.fst ()))
      (.jump Jout ())) .nil) (fun Js => .jump Js.fst (.imm 0, ()))

public noncomputable abbrev minShrinkClearExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (h pMark cv : V i64) (k : Expr V C rs) : Expr V C rs :=
  .group (sig := [[]]) (fun _Js => .cons (fun _ => k) .nil) fun Js =>
  .let_ (Op.mk (.add i64) (.var h, .imm 280, ())) fun pmcf =>
  .load i64 (.var pmcf.fst) fun mcf =>
  .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var mcf, .imm 0, ())) fun hfull =>
  .jnz (.var hfull.fst)
    (minShrinkClearFullExpr pMark cv Js.fst)
    (.let_ (Op.mk (.add i64) (.var h, .imm 240, ())) fun pmclr =>
     .load i64 (.var pmclr.fst) fun pMclr =>
     minShrinkClearListExpr h pMark pMclr cv Js.fst)

public noncomputable abbrev minShrinkRevRangeExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (pTmp : V i64) (lo0 hi0 : Arg V i64) (kDone : Expr V C rs) : Expr V C rs :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[i64, i64]]) (fun Js1 => .cons (fun p =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .var p.snd.fst, ())) fun cmp =>
    .jnz (.var cmp.fst)
      (.let_ (op64 (.mul i64) (.var p.fst) (.imm 4)) fun o1 =>
       .let_ (op64 (.add i64) (.var pTmp) (.var o1.fst)) fun a1 =>
       .load i32 (.var a1.fst) fun v1 =>
       .let_ (op64 (.mul i64) (.var p.fst) (.imm 4)) fun o2 =>
       .let_ (op64 (.add i64) (.var pTmp) (.var o2.fst)) fun a2 =>
       .let_ (op64 (.mul i64) (.var p.snd.fst) (.imm 4)) fun o3 =>
       .let_ (op64 (.add i64) (.var pTmp) (.var o3.fst)) fun a3 =>
       .load i32 (.var a3.fst) fun v2 =>
       .store (.var v2) (.var a2.fst)
         (.let_ (op64 (.mul i64) (.var p.snd.fst) (.imm 4)) fun o4 =>
          .let_ (op64 (.add i64) (.var pTmp) (.var o4.fst)) fun a4 =>
          .store (.var v1) (.var a4.fst)
            (.let_ (op64 (.add i64) (.var p.fst) (.imm 1)) fun lo1 =>
             .let_ (op64 (.sub i64) (.var p.snd.fst) (.imm 1)) fun hi1 =>
             .jump Js1.fst (.var lo1.fst, .var hi1.fst, ()))))
      kDone) .nil) (fun Js1 => .jump Js1.fst (lo0, hi0, ()))

public noncomputable abbrev minShrinkDoubleRevExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (pTmp pLvl keep : V i64) (k : Expr V C rs) : Expr V C rs :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[]]) (fun _Js => .cons (fun _ => k) .nil) fun Jout =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var keep, .imm 2, ())) fun hgt2 =>
  .jnz (.var hgt2.fst)
    (.let_ (op64 (.sub i64) (.var keep) (.imm 1)) fun hi0 =>
     minShrinkRevRangeExpr pTmp (.imm 1) (.var hi0.fst)
       (.group (sig := [[i64]]) (fun Js2 => .cons (fun p =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .var keep, ())) fun cmprb =>
          .jnz (.var cmprb.fst)
            (.let_ (op64 (.mul i64) (.var p.fst) (.imm 4)) fun bo =>
             .let_ (op64 (.add i64) (.var pTmp) (.var bo.fst)) fun ba =>
             .load i32 (.var ba.fst) fun ld =>
             .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun z1 =>
             .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
             .let_ (op64 (.lshr i64) (.var z1.fst) (.var s1.fst)) fun sh1 =>
             .let_ (op64 (.mul i64) (.var sh1.fst) (.imm 4)) fun lo1 =>
             .let_ (op64 (.add i64) (.var pLvl) (.var lo1.fst)) fun la1 =>
             .load i32 (.var la1.fst) fun rl =>
             .let_ (op64 (.add i64) (.var p.fst) (.imm 1)) fun re0 =>
             .group (sig := [[i64]]) (fun Js => .cons (fun p33 =>
                .group (sig := [[]]) (fun _Js3 => .cons (fun _ =>
                   .let_ (op64 (.sub i64) (.var p33.fst) (.imm 1)) fun rh =>
                   minShrinkRevRangeExpr pTmp (.var p.fst) (.var rh.fst)
                     (.jump Js2.fst (.var p33.fst, ()))) .nil) fun Js3 =>
                .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p33.fst, .var keep, ())) fun cmpe =>
                .jnz (.var cmpe.fst)
                  (.let_ (op64 (.mul i64) (.var p33.fst) (.imm 4)) fun eo =>
                   .let_ (op64 (.add i64) (.var pTmp) (.var eo.fst)) fun ea =>
                   .load i32 (.var ea.fst) fun ld6 =>
                   .let_ (Op.mk (.zext 32 64) (.var ld6, ())) fun z2 =>
                   .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s2 =>
                   .let_ (op64 (.lshr i64) (.var z2.fst) (.var s2.fst)) fun sh2 =>
                   .let_ (op64 (.mul i64) (.var sh2.fst) (.imm 4)) fun leo =>
                   .let_ (op64 (.add i64) (.var pLvl) (.var leo.fst)) fun lea =>
                   .load i32 (.var lea.fst) fun ld7 =>
                   .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ld7, .var rl, ())) fun heql =>
                   .jnz (.var heql.fst)
                     (.let_ (op64 (.add i64) (.var p33.fst) (.imm 1)) fun re1 =>
                      .jump Js.fst (.var re1.fst, ()))
                     (.jump Js3.fst ()))
                  (.jump Js3.fst ())) .nil) (fun Js => .jump Js.fst (.var re0.fst, ())))
            (.jump Jout.fst ())) .nil) (fun Js => .jump Js.fst (.imm 1, ()))))
    (.jump Jout.fst ())

/-! ## 2. Compaction WP -/

public theorem minShrink_compact_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {ot_bv : BitVec 64} {bf : MinShrinkScratch}
    {rs : List Ty} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Val i64 → Expr Val Cont rs}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmv31 : h.max_vars.toNat < 2 ^ 31)
    (hot_bv : ot_bv.toNat = orig_tlen) (hot_pos : 1 ≤ orig_tlen)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hs0_eq : tmp_s[0]? = tmp0[0]?)
    (hs_nosent0 : tmp_s[0]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hshrink : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen orig_tlen bf)
    (hm : (array (t := i32) h.tmp_lits bf.tmp ⋆ P) m)
    (hk : ∀ (keep_bv : BitVec 64) (tmp_c : List (BitVec 32)) m_c,
      MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep_bv.toNat tmp_c →
      (array (t := i32) h.tmp_lits tmp_c ⋆ P) m_c →
      wp Γ Q X (k keep_bv) m_c) :
    wp Γ Q X (minShrinkCompactExpr h.tmp_lits ot_bv k) m := by
  have hcinv0 := minCompact_init htmp0_len hot_pos hot_le hcv hs_nosent0 hshrink
  dsimp only [minShrinkCompactExpr]
  refine wp_loop_group (ts := [i64, i64]) (fun n (keep_bv, k_bv, ()) m_i =>
      n = orig_tlen - k_bv.toNat ∧
      ∃ tmp_c : List (BitVec 32),
        MinCompactInv h vals lvl tmp0 tmp_s bf.tmp tmp_c orig_tlen keep_bv.toNat k_bv.toNat ∧
        (array (t := i32) h.tmp_lits tmp_c ⋆ P) m_i) ?_ ?_
  · rintro Js _n_i ⟨keep_bv, k_bv, ⟨⟩⟩ m_i hJs ⟨rfl, tmp_c, hcinv_i, hm_i⟩
    rw [Blocks.get_here]
    have hJsw : Unit → _ := fun () => hJs; clear hJs
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k_bv.toNat < orig_tlen := by
            have : k_bv.toNat < ot_bv.toNat := by assumption
            omega
          have hkle := hcinv_i.keep_le
          have hkge := hcinv_i.keep_ge1
          have hk4 : (k_bv * 4#64).toNat / 4 = k_bv.toNat :=
            rev_bv64_mul4_div4 (by omega)
          have hk_bd : (k_bv * 4#64).toNat / 4 < tmp_c.length := by
            rw [hk4, hcinv_i.tmp_len]; omega
          have hk_arr : k_bv.toNat < tmp_c.length := by rw [hcinv_i.tmp_len]; omega
          have hk4_len : k_bv.toNat < h.max_vars.toNat := by omega
          refine wp_join_group (ts := [i64]) (fun (pk, ()) m_j =>
              ∃ tmp_c' : List (BitVec 32),
                MinCompactInv h vals lvl tmp0 tmp_s bf.tmp tmp_c' orig_tlen
                  pk.toNat (k_bv.toNat + 1) ∧
                (array (t := i32) h.tmp_lits tmp_c' ⋆ P) m_j) ?_ ?_
          · rintro _ ⟨pk, ⟨⟩⟩ m_j ⟨tmp_c', hcinv', hm_j⟩
            rw [Blocks.get_here]
            have hk1 : (k_bv + 1#64).toNat = k_bv.toNat + 1 :=
              rev_bv64_add1 (by omega)
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJsw () (orig_tlen - (k_bv.toNat + 1)) (pk, k_bv + 1#64, ()) m_j
                  (by omega) ⟨by rw [hk1], tmp_c', by rw [hk1]; exact hcinv', hm_j⟩
          · intro Jn hJn
            have hJnw : Unit → _ := fun () => hJn; clear hJn
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hne_raw : tmp_c[(k_bv * 4#64).toNat / 4]'hk_bd ≠ 0xFFFFFFFF#32 := by
                    assumption
                  have hne : tmp_c[k_bv.toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
                    rw [List.getElem?_eq_getElem hk_arr, Option.getD_some]
                    have hget : tmp_c[(k_bv * 4#64).toNat / 4]'hk_bd =
                        tmp_c[k_bv.toNat]'hk_arr := by
                      rw [← Option.some_inj, ← List.getElem?_eq_getElem hk_bd,
                        ← List.getElem?_eq_getElem hk_arr, hk4]
                    rwa [← hget]
                  have hkeep4 : (keep_bv * 4#64).toNat / 4 = keep_bv.toNat :=
                    rev_bv64_mul4_div4 (by omega)
                  have hkeep_bd : (keep_bv * 4#64).toNat / 4 < tmp_c.length := by
                    rw [hkeep4, hcinv_i.tmp_len]; omega
                  have hkp1 : (keep_bv + 1#64).toNat = keep_bv.toNat + 1 :=
                    rev_bv64_add1 (by omega)
                  have hstep := minCompact_step_keep htmp0_len hcv hot_le hshrink hcinv_i hk_lt hne
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hJnw () (keep_bv + 1#64, ()) _
                        ⟨tmp_c.set keep_bv.toNat (tmp_c[k_bv.toNat]?.getD 0#32),
                          by rw [hkp1]; exact hstep, ?_⟩
                      have hget_c : tmp_c[(k_bv * 4#64).toNat / 4]'hk_bd =
                          tmp_c[k_bv.toNat]?.getD 0#32 := by
                        rw [List.getElem?_eq_getElem hk_arr, Option.getD_some,
                          ← Option.some_inj, ← List.getElem?_eq_getElem hk_bd,
                          ← List.getElem?_eq_getElem hk_arr, hk4]
                      rw [← hget_c, ← hkeep4]; framecalc
              · ftactic =>
                  have heq_raw : tmp_c[(k_bv * 4#64).toNat / 4]'hk_bd = 0xFFFFFFFF#32 := by
                    first
                    | assumption
                    | exact Decidable.not_not.mp (by assumption)
                  have hskip : tmp_c[k_bv.toNat]?.getD 0#32 = 0xFFFFFFFF#32 := by
                    rw [List.getElem?_eq_getElem hk_arr, Option.getD_some]
                    have hget : tmp_c[(k_bv * 4#64).toNat / 4]'hk_bd =
                        tmp_c[k_bv.toNat]'hk_arr := by
                      rw [← Option.some_inj, ← List.getElem?_eq_getElem hk_bd,
                        ← List.getElem?_eq_getElem hk_arr, hk4]
                    rwa [← hget]
                  exact hJnw () (keep_bv, ()) m_i
                    ⟨tmp_c, minCompact_step_skip htmp0_len hcv hot_le hcinv_i hk_lt
                      hshrink.len.tmp_len hskip, hm_i⟩
      · ftactic =>
          have hkeq : k_bv.toNat = orig_tlen := by
            have : ¬ (k_bv.toNat < ot_bv.toNat) := by assumption
            have := hcinv_i.k_le; omega
          rw [hkeq] at hcinv_i
          exact hk keep_bv tmp_c m_i (minShrink_compact_to_out hs0_eq hshrink hcinv_i) hm_i
  · intro Js hJs
    exact hJs (orig_tlen - 1) (1#64, 1#64, ()) m ⟨rfl, bf.tmp, hcinv0, hm⟩

/-! ## 3. Mark Clearing WP -/

public theorem minShrink_clear_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {cv_bv conf_bv : BitVec 64} {bf : MinShrinkScratch}
    {rs : List Ty} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Expr Val Cont rs}
    (hmrk0_len : h.max_vars.toNat ≤ mrk0.length)
    (hmclr0_len : h.max_vars.toNat ≤ mclr0.length)
    (hcv_bv : cv_bv.toNat = h.cur_vars.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv31 : h.max_vars.toNat < 2 ^ 31)
    (hclear : ∀ v < h.max_vars.toNat, mrk0[v]?.getD 0#8 = 0#8)
    (hshrink : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen orig_tlen bf)
    (hm : (Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
      array (t := i8) h.mark bf.mrk ⋆ array (t := i32) h.min_clr bf.mclr ⋆ R) m)
    (hk : ∀ (mrk' : List (BitVec 8)) m',
      mrk'.length = mrk0.length →
      (∀ w < h.max_vars.toNat, mrk'[w]?.getD 0#8 = 0#8) →
      (Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
        array (t := i8) h.mark mrk' ⋆ array (t := i32) h.min_clr bf.mclr ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (minShrinkClearExpr hp h.mark cv_bv k) m := by
  dsimp only [minShrinkClearExpr]
  refine wp_join_group (ts := []) (fun () m_j =>
      ∃ mrk' : List (BitVec 8),
        mrk'.length = mrk0.length ∧ (∀ w < h.max_vars.toNat, mrk'[w]?.getD 0#8 = 0#8) ∧
        (Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
          array (t := i8) h.mark mrk' ⋆ array (t := i32) h.min_clr bf.mclr ⋆ R) m_j) ?_ ?_
  · rintro _ ⟨⟩ m_j ⟨mrk', hlen', hcl', hm_j⟩
    rw [Blocks.get_here]; exact hk mrk' m_j hlen' hcl' hm_j
  · intro Js hJs
    have hJsw : Unit → _ := fun () => hJs; clear hJs
    sym =>
      fsteps_nogrp
      · ftactic =>
          dsimp only [minShrinkClearFullExpr]
          refine wp_loop_group (ts := [i64]) (fun n (v_bv, ()) m_v =>
              n = h.cur_vars.toNat - v_bv.toNat ∧ v_bv.toNat ≤ h.cur_vars.toNat ∧
              ∃ mrk_v : List (BitVec 8),
                mrk_v.length = mrk0.length ∧
                (∀ w < v_bv.toNat, mrk_v[w]? = some 0#8) ∧
                (∀ w, h.cur_vars.toNat ≤ w → mrk_v[w]? = mrk0[w]?) ∧
                (Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
                  array (t := i8) h.mark mrk_v ⋆ array (t := i32) h.min_clr bf.mclr ⋆ R) m_v) ?_ ?_
          · rintro Js1 _n_v ⟨v_bv, ⟨⟩⟩ m_v hJs1 ⟨rfl, hv_le, mrk_v, hv_len, hzero, hab, hm_v⟩
            rw [Blocks.get_here]
            have hJs1w : Unit → _ := fun () => hJs1; clear hJs1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hv_lt : v_bv.toNat < h.cur_vars.toNat := by
                    have : v_bv.toNat < cv_bv.toNat := by assumption
                    omega
                  have hv_bd : v_bv.toNat < mrk_v.length := by rw [hv_len]; omega
                  have hv1 : (v_bv + 1#64).toNat = v_bv.toNat + 1 :=
                    rev_bv64_add1 (by omega)
                  have hset_len : (mrk_v.set v_bv.toNat 0#8).length = mrk0.length := by
                    simp [hv_len]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hJs1w () (h.cur_vars.toNat - (v_bv.toNat + 1)) (v_bv + 1#64, ()) _
                        (by omega) ⟨by rw [hv1], by rw [hv1]; omega,
                          mrk_v.set v_bv.toNat 0#8, hset_len,
                          fun w hw => by
                            rw [hv1] at hw
                            by_cases hwv : w = v_bv.toNat
                            · subst w; rw [List.getElem?_set_self hv_bd]
                            · rw [List.getElem?_set_ne (Ne.symm hwv)]; exact hzero w (by omega),
                          fun w hw => by
                            rw [List.getElem?_set_ne (by omega)]; exact hab w hw,
                          by framecalc⟩
              · ftactic =>
                  have hveq : v_bv.toNat = h.cur_vars.toNat := by
                    have : ¬ (v_bv.toNat < cv_bv.toNat) := by assumption
                    omega
                  rw [hveq] at hzero
                  exact hJsw () () m_v ⟨mrk_v, hv_len,
                    minShrink_clear_full_done hclear hzero hab, hm_v⟩
          · intro Js1 hJs1
            exact hJs1 h.cur_vars.toNat (0#64, ()) m
              ⟨rfl, Nat.zero_le _, bf.mrk, hshrink.len.mrk_len,
                fun _ hw => absurd hw (Nat.not_lt.mpr (Nat.zero_le _)), hshrink.mrk_above, hm⟩
      · ftactic =>
          have hmcf0 : bf.mcf = 0#64 := by
            first | assumption | exact Decidable.not_not.mp (by assumption)
          have hcl_init := minShrink_clear_list_init hmcf0 hshrink
          dsimp only [minShrinkClearListExpr]
          refine wp_loop_group (ts := [i64]) (fun n (z_bv, ()) m_z =>
              n = bf.mcl.toNat - z_bv.toNat ∧
              ∃ mrk_z : List (BitVec 8),
                MinClearListInv h mrk0 bf.mclr bf.mcl.toNat z_bv.toNat mrk_z ∧
                (Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
                  array (t := i8) h.mark mrk_z ⋆ array (t := i32) h.min_clr bf.mclr ⋆ R) m_z) ?_ ?_
          · rintro Js1 _n_z ⟨z_bv, ⟨⟩⟩ m_z hJs1 ⟨rfl, mrk_z, hcl_z, hm_z⟩
            rw [Blocks.get_here]
            have hJs1w : Unit → _ := fun () => hJs1; clear hJs1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hz_lt : z_bv.toNat < bf.mcl.toNat := by assumption
                  have hmcl_le : bf.mcl.toNat ≤ h.max_vars.toNat := hshrink.len.mcl_le
                  have hz4 : (z_bv * 4#64).toNat / 4 = z_bv.toNat :=
                    rev_bv64_mul4_div4 (by omega)
                  have hz_bd : (z_bv * 4#64).toNat / 4 < bf.mclr.length := by
                    rw [hz4, hshrink.len.mclr_len]
                    exact lt_of_lt_of_le hz_lt (le_trans hmcl_le hmclr0_len)
                  have hz_arr : z_bv.toNat < bf.mclr.length := by
                    rw [hshrink.len.mclr_len]
                    exact lt_of_lt_of_le hz_lt (le_trans hmcl_le hmclr0_len)
                  have hget_z : bf.mclr[(z_bv * 4#64).toNat / 4]'hz_bd =
                      bf.mclr[z_bv.toNat]?.getD 0#32 := by
                    rw [List.getElem?_eq_getElem hz_arr, Option.getD_some]; congr 1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := []) (fun () m_n =>
                          ∃ mrk_z' : List (BitVec 8),
                            MinClearListInv h mrk0 bf.mclr bf.mcl.toNat (z_bv.toNat + 1) mrk_z' ∧
                            (Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
                              array (t := i8) h.mark mrk_z' ⋆ array (t := i32) h.min_clr bf.mclr ⋆
                              R) m_n) ?_ ?_
                      · rintro _ ⟨⟩ m_n ⟨mrk_z', hcl', hm_n⟩
                        rw [Blocks.get_here]
                        have hz1 : (z_bv + 1#64).toNat = z_bv.toNat + 1 :=
                          rev_bv64_add1 (by omega)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hJs1w () (bf.mcl.toNat - (z_bv.toNat + 1)) (z_bv + 1#64, ()) m_n
                              (by omega) ⟨by rw [hz1], mrk_z', by rw [hz1]; exact hcl', hm_n⟩
                      · intro Jn hJn
                        have hJnw : Unit → _ := fun () => hJn; clear hJn
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hzv_nat :
                                  ((bf.mclr[(z_bv * 4#64).toNat / 4]'hz_bd).setWidth 64).toNat =
                                    (bf.mclr[z_bv.toNat]?.getD 0#32).toNat := by
                                rw [rev_bv32_zext64, hget_z]
                              have hzv_lt : (bf.mclr[z_bv.toNat]?.getD 0#32).toNat <
                                  h.cur_vars.toNat := by
                                have hraw :
                                    (bf.mclr[z_bv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]).toNat %
                                      2 ^ 64 < cv_bv.toNat := by
                                  assumption
                                have hget_z' :
                                    bf.mclr[z_bv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                      change (z_bv * 4#64).toNat / 4 < _; exact hz_bd) =
                                      bf.mclr[z_bv.toNat]?.getD 0#32 := hget_z
                                rw [hget_z', hcv_bv,
                                  Nat.mod_eq_of_lt (Nat.lt_trans
                                    (bf.mclr[z_bv.toNat]?.getD 0#32).isLt (by decide))] at hraw
                                exact hraw
                              have hzv_bd :
                                  ((bf.mclr[(z_bv * 4#64).toNat / 4]'hz_bd).setWidth 64).toNat <
                                    mrk_z.length := by
                                rw [hzv_nat, hcl_z.mrk_len]
                                exact lt_of_lt_of_le hzv_lt (le_trans hcv hmrk0_len)
                              have hstep :=
                                minShrink_clear_list_step_lt hmrk0_len hcl_z hz_lt hcv hzv_lt
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine hJnw () () _ ⟨_, hstep, ?_⟩
                                  rw [← hzv_nat]; framecalc
                          · ftactic =>
                              have hzv_ge :
                                  h.cur_vars.toNat ≤ (bf.mclr[z_bv.toNat]?.getD 0#32).toNat := by
                                have hraw :
                                    ¬ ((bf.mclr[z_bv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]).toNat %
                                      2 ^ 64 < cv_bv.toNat) := by
                                  assumption
                                have hget_z' :
                                    bf.mclr[z_bv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                      change (z_bv * 4#64).toNat / 4 < _; exact hz_bd) =
                                      bf.mclr[z_bv.toNat]?.getD 0#32 := hget_z
                                rw [hget_z', hcv_bv,
                                  Nat.mod_eq_of_lt (Nat.lt_trans
                                    (bf.mclr[z_bv.toNat]?.getD 0#32).isLt (by decide))] at hraw
                                exact Nat.le_of_not_lt hraw
                              exact hJnw () () m_z
                                ⟨mrk_z, minShrink_clear_list_step_ge hcl_z hz_lt hzv_ge, hm_z⟩
              · ftactic =>
                  have hzeq : z_bv.toNat = bf.mcl.toNat := by
                    have : ¬ (z_bv.toNat < bf.mcl.toNat) := by assumption
                    have := hcl_z.z_le; omega
                  rw [hzeq] at hcl_z
                  exact hJsw () () m_z ⟨mrk_z, hcl_z.mrk_len,
                    minShrink_clear_list_done hclear hcl_z, hm_z⟩
          · intro Js1 hJs1
            exact hJs1 bf.mcl.toNat (0#64, ()) m ⟨rfl, bf.mrk, hcl_init, hm⟩

/-! ## 4. Double Reversal WP -/

private theorem minShrink_rev_range_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl tmp0 : List (BitVec 32)} {orig_tlen keep : Nat}
    {lo0 hi0 : BitVec 64} {tmp_i : List (BitVec 32)}
    {rs : List Ty} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {kDone : Expr Val Cont rs}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv31 : h.max_vars.toNat < 2 ^ 31)
    (hlo0 : 1 ≤ lo0.toNat) (hhi0 : hi0.toNat < keep)
    (hout : MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp_i)
    (hm : (array (t := i32) h.tmp_lits tmp_i ⋆ P) m)
    (hk : ∀ (tmp' : List (BitVec 32)) m',
      MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp' →
      (array (t := i32) h.tmp_lits tmp' ⋆ P) m' →
      wp Γ Q X kDone m') :
    wp Γ Q X (minShrinkRevRangeExpr h.tmp_lits (.imm lo0) (.var hi0) kDone) m := by
  dsimp only [minShrinkRevRangeExpr]
  refine wp_loop_group (ts := [i64, i64]) (fun n (lo, hi, ()) m_r =>
      n = hi.toNat + 1 - lo.toNat ∧ 1 ≤ lo.toNat ∧ hi.toNat < keep ∧
      ∃ tmp_r : List (BitVec 32),
        MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp_r ∧
        (array (t := i32) h.tmp_lits tmp_r ⋆ P) m_r) ?_ ?_
  · rintro Js1 _n_r ⟨lo, hi, ⟨⟩⟩ m_r hJs1 ⟨rfl, hlo_ge, hhi_lt, tmp_r, hout_r, hm_r⟩
    rw [Blocks.get_here]
    have hJs1w : Unit → _ := fun () => hJs1; clear hJs1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlohi : lo.toNat < hi.toNat := by assumption
          have hkeep_le := hout_r.keep_le
          have hlo4 : (lo * 4#64).toNat / 4 = lo.toNat :=
            rev_bv64_mul4_div4 (by omega)
          have hhi4 : (hi * 4#64).toNat / 4 = hi.toNat :=
            rev_bv64_mul4_div4 (by omega)
          have hlo_bd : (lo * 4#64).toNat / 4 < tmp_r.length := by
            rw [hlo4, hout_r.tmp_len]; omega
          have hhi_bd : (hi * 4#64).toNat / 4 < tmp_r.length := by
            rw [hhi4, hout_r.tmp_len]; omega
          have hlo_arr : lo.toNat < tmp_r.length := by rw [hout_r.tmp_len]; omega
          have hhi_arr : hi.toNat < tmp_r.length := by rw [hout_r.tmp_len]; omega
          have hswap := minTmpOutInv_swap htmp0_len hot_le hcv hout_r hlo_ge hlohi hhi_lt
          have hget_lo : tmp_r[(lo * 4#64).toNat / 4]'hlo_bd = tmp_r[lo.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem hlo_arr, Option.getD_some]; congr 1
          have hget_hi : tmp_r[(hi * 4#64).toNat / 4]'hhi_bd = tmp_r[hi.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem hhi_arr, Option.getD_some]; congr 1
          have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 :=
            rev_bv64_add1 (by omega)
          have hhi1 : (hi - 1#64).toNat = hi.toNat - 1 :=
            rev_bv64_sub1 (by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hJs1w () ((hi - 1#64).toNat + 1 - (lo + 1#64).toNat)
                (lo + 1#64, hi - 1#64, ()) _ (by omega)
                ⟨rfl, by rw [hlo1]; omega, by rw [hhi1]; omega,
                  (tmp_r.set lo.toNat (tmp_r[hi.toNat]?.getD 0#32)).set hi.toNat
                    (tmp_r[lo.toNat]?.getD 0#32), hswap, ?_⟩
              rw [← hget_lo, ← hget_hi, ← hlo4, ← hhi4]; framecalc
      · ftactic => exact hk tmp_r m_r hout_r hm_r
  · intro Js1 hJs1
    exact hJs1 (hi0.toNat + 1 - lo0.toNat) (lo0, hi0, ()) m ⟨rfl, hlo0, hhi0, tmp_i, hout, hm⟩

private theorem minShrink_rev_range_var_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl tmp0 : List (BitVec 32)} {orig_tlen keep : Nat}
    {lo0 hi0 : BitVec 64} {tmp_i : List (BitVec 32)}
    {rs : List Ty} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {kDone : Expr Val Cont rs}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv31 : h.max_vars.toNat < 2 ^ 31)
    (hlo0 : 1 ≤ lo0.toNat) (hhi0 : hi0.toNat < keep)
    (hout : MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp_i)
    (hm : (array (t := i32) h.tmp_lits tmp_i ⋆ P) m)
    (hk : ∀ (tmp' : List (BitVec 32)) m',
      MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp' →
      (array (t := i32) h.tmp_lits tmp' ⋆ P) m' →
      wp Γ Q X kDone m') :
    wp Γ Q X (minShrinkRevRangeExpr h.tmp_lits (.var lo0) (.var hi0) kDone) m := by
  dsimp only [minShrinkRevRangeExpr]
  refine wp_loop_group (ts := [i64, i64]) (fun n (lo, hi, ()) m_r =>
      n = hi.toNat + 1 - lo.toNat ∧ 1 ≤ lo.toNat ∧ hi.toNat < keep ∧
      ∃ tmp_r : List (BitVec 32),
        MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp_r ∧
        (array (t := i32) h.tmp_lits tmp_r ⋆ P) m_r) ?_ ?_
  · rintro Js1 _n_r ⟨lo, hi, ⟨⟩⟩ m_r hJs1 ⟨rfl, hlo_ge, hhi_lt, tmp_r, hout_r, hm_r⟩
    rw [Blocks.get_here]
    have hJs1w : Unit → _ := fun () => hJs1; clear hJs1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlohi : lo.toNat < hi.toNat := by assumption
          have hkeep_le := hout_r.keep_le
          have hlo4 : (lo * 4#64).toNat / 4 = lo.toNat :=
            rev_bv64_mul4_div4 (by omega)
          have hhi4 : (hi * 4#64).toNat / 4 = hi.toNat :=
            rev_bv64_mul4_div4 (by omega)
          have hlo_bd : (lo * 4#64).toNat / 4 < tmp_r.length := by
            rw [hlo4, hout_r.tmp_len]; omega
          have hhi_bd : (hi * 4#64).toNat / 4 < tmp_r.length := by
            rw [hhi4, hout_r.tmp_len]; omega
          have hlo_arr : lo.toNat < tmp_r.length := by rw [hout_r.tmp_len]; omega
          have hhi_arr : hi.toNat < tmp_r.length := by rw [hout_r.tmp_len]; omega
          have hswap := minTmpOutInv_swap htmp0_len hot_le hcv hout_r hlo_ge hlohi hhi_lt
          have hget_lo : tmp_r[(lo * 4#64).toNat / 4]'hlo_bd = tmp_r[lo.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem hlo_arr, Option.getD_some]; congr 1
          have hget_hi : tmp_r[(hi * 4#64).toNat / 4]'hhi_bd = tmp_r[hi.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem hhi_arr, Option.getD_some]; congr 1
          have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 :=
            rev_bv64_add1 (by omega)
          have hhi1 : (hi - 1#64).toNat = hi.toNat - 1 :=
            rev_bv64_sub1 (by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hJs1w () ((hi - 1#64).toNat + 1 - (lo + 1#64).toNat)
                (lo + 1#64, hi - 1#64, ()) _ (by omega)
                ⟨rfl, by rw [hlo1]; omega, by rw [hhi1]; omega,
                  (tmp_r.set lo.toNat (tmp_r[hi.toNat]?.getD 0#32)).set hi.toNat
                    (tmp_r[lo.toNat]?.getD 0#32), hswap, ?_⟩
              rw [← hget_lo, ← hget_hi, ← hlo4, ← hhi4]; framecalc
      · ftactic => exact hk tmp_r m_r hout_r hm_r
  · intro Js1 hJs1
    exact hJs1 (hi0.toNat + 1 - lo0.toNat) (lo0, hi0, ()) m ⟨rfl, hlo0, hhi0, tmp_i, hout, hm⟩

public theorem minShrink_double_rev_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl tmp0 tmp_c : List (BitVec 32)}
    {orig_tlen : Nat} {keep_bv : BitVec 64}
    {rs : List Ty} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Expr Val Cont rs}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length) (hlvl_len : h.max_vars.toNat ≤ lvl.length)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv31 : h.max_vars.toNat < 2 ^ 31)
    (hout : MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep_bv.toNat tmp_c)
    (hm : (array (t := i32) h.tmp_lits tmp_c ⋆ array (t := i32) h.level lvl ⋆ P) m)
    (hk : ∀ (tmp' : List (BitVec 32)) m',
      MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep_bv.toNat tmp' →
      (array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.level lvl ⋆ P) m' →
      wp Γ Q X k m') :
    wp Γ Q X (minShrinkDoubleRevExpr h.tmp_lits h.level keep_bv k) m := by
  dsimp only [minShrinkDoubleRevExpr]
  refine wp_join_group (ts := []) (fun () m_j =>
      ∃ tmp' : List (BitVec 32),
        MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep_bv.toNat tmp' ∧
        (array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.level lvl ⋆ P) m_j) ?_ ?_
  · rintro _ ⟨⟩ m_j ⟨tmp', hout', hm_j⟩
    rw [Blocks.get_here]; exact hk tmp' m_j hout' hm_j
  · intro Jout hJout
    have hJoutw : Unit → _ := fun () => hJout; clear hJout
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hgt2 : 2 < keep_bv.toNat := by assumption
          have hkeep_le := hout.keep_le
          have hhi0 : (keep_bv - 1#64).toNat = keep_bv.toNat - 1 :=
            rev_bv64_sub1 (by omega)
          refine minShrink_rev_range_wp (P := array (t := i32) h.level lvl ⋆ P)
            htmp0_len hot_le hcv hmv31 (lo0 := 1#64) (hi0 := keep_bv - 1#64)
            (by decide) (by rw [hhi0]; omega) hout (by framecalc) fun tmp1 m1 hout1 hm1 => ?_
          refine wp_loop_group (ts := [i64]) (fun n (rb, ()) m_rb =>
              n = keep_bv.toNat - rb.toNat ∧ 1 ≤ rb.toNat ∧ rb.toNat ≤ keep_bv.toNat ∧
              ∃ tmp_rb : List (BitVec 32),
                MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep_bv.toNat tmp_rb ∧
                (array (t := i32) h.tmp_lits tmp_rb ⋆ array (t := i32) h.level lvl ⋆ P) m_rb) ?_ ?_
          · rintro Js2 _n_rb ⟨rb, ⟨⟩⟩ m_rb hJs2 ⟨rfl, hrb_ge, hrb_le, tmp_rb, hout_rb, hm_rb⟩
            rw [Blocks.get_here]
            have hJs2w : Unit → _ := fun () => hJs2; clear hJs2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrb_lt : rb.toNat < keep_bv.toNat := by assumption
                  have hrb4 : (rb * 4#64).toNat / 4 = rb.toNat :=
                    rev_bv64_mul4_div4 (by omega)
                  have hrb_bd : (rb * 4#64).toNat / 4 < tmp_rb.length := by
                    rw [hrb4, hout_rb.tmp_len]; omega
                  have hrb_arr : rb.toNat < tmp_rb.length := by rw [hout_rb.tmp_len]; omega
                  have hrb_ok := hout_rb.elem_ok rb.toNat hrb_ge hrb_lt
                  have hrb_v_lt : (tmp_rb[rb.toNat]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
                    omega
                  have hrb_sh :
                      ((tmp_rb[(rb * 4#64).toNat / 4]'hrb_bd).setWidth 64 >>>
                        BitVec.signExtend 64 1#32).toNat =
                        (tmp_rb[rb.toNat]?.getD 0#32).toNat / 2 := by
                    have hget : tmp_rb[(rb * 4#64).toNat / 4]'hrb_bd =
                        tmp_rb[rb.toNat]?.getD 0#32 := by
                      rw [List.getElem?_eq_getElem hrb_arr, Option.getD_some]; congr 1
                    rw [hget]
                    change ((tmp_rb[rb.toNat]?.getD 0#32).setWidth 64 >>> 1#64).toNat = _
                    rw [rev_bv64_lshr1, rev_bv32_zext64]
                  have hl_bd :
                      (((tmp_rb[(rb * 4#64).toNat / 4]'hrb_bd).setWidth 64 >>>
                          BitVec.signExtend 64 1#32) * 4#64).toNat / 4 < lvl.length := by
                    have := hlvl_len
                    rw [rev_bv64_mul4_div4 (by rw [hrb_sh]; omega), hrb_sh]
                    omega
                  have hre0 : (rb + 1#64).toNat = rb.toNat + 1 :=
                    rev_bv64_add1 (by omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_group (ts := [i64]) (fun n_e (re, ()) m_e =>
                          n_e = keep_bv.toNat - re.toNat ∧ rb.toNat < re.toNat ∧
                          re.toNat ≤ keep_bv.toNat ∧ m_e = m_rb) ?_ ?_
                      · rintro Js _n_e ⟨re, ⟨⟩⟩ m_e hJs ⟨rfl, hre_gt, hre_le, hm_e⟩
                        rw [Blocks.get_here]
                        have hJsw : Unit → _ := fun () => hJs; clear hJs
                        refine wp_join_group (ts := []) (fun () m_j => m_j = m_rb) ?_ ?_
                        · rintro _ ⟨⟩ m_j rfl
                          rw [Blocks.get_here]
                          have hrh : (re - 1#64).toNat = re.toNat - 1 :=
                            rev_bv64_sub1 (by omega)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine minShrink_rev_range_var_wp
                                (P := array (t := i32) h.level lvl ⋆ P)
                                htmp0_len hot_le hcv hmv31 (lo0 := rb) (hi0 := re - 1#64) hrb_ge
                                (by rw [hrh]; omega) hout_rb (by framecalc)
                                fun tmp_rr m_rr hout_rr hm_rr => ?_
                              exact hJs2w () (keep_bv.toNat - re.toNat) (re, ()) m_rr
                                (by omega) ⟨rfl, by omega, hre_le, tmp_rr, hout_rr,
                                  by framecalc⟩
                        · intro Js3 hJs3
                          have hJs3w : Unit → _ := fun () => hJs3; clear hJs3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hre_lt : re.toNat < keep_bv.toNat := by assumption
                                have hre4 : (re * 4#64).toNat / 4 = re.toNat :=
                                  rev_bv64_mul4_div4 (by omega)
                                have hre_bd : (re * 4#64).toNat / 4 < tmp_rb.length := by
                                  rw [hre4, hout_rb.tmp_len]; omega
                                have hre_arr : re.toNat < tmp_rb.length := by
                                  rw [hout_rb.tmp_len]; omega
                                have hre_ok := hout_rb.elem_ok re.toNat (by omega) hre_lt
                                have hre_v_lt : (tmp_rb[re.toNat]?.getD 0#32).toNat / 2 <
                                    h.cur_vars.toNat := by omega
                                have hre_sh :
                                    ((tmp_rb[(re * 4#64).toNat / 4]'hre_bd).setWidth 64 >>>
                                      BitVec.signExtend 64 1#32).toNat =
                                      (tmp_rb[re.toNat]?.getD 0#32).toNat / 2 := by
                                  have hget : tmp_rb[(re * 4#64).toNat / 4]'hre_bd =
                                      tmp_rb[re.toNat]?.getD 0#32 := by
                                    rw [List.getElem?_eq_getElem hre_arr, Option.getD_some]; congr 1
                                  rw [hget]
                                  change ((tmp_rb[re.toNat]?.getD 0#32).setWidth 64 >>>
                                    1#64).toNat = _
                                  rw [rev_bv64_lshr1, rev_bv32_zext64]
                                have hle_bd :
                                    (((tmp_rb[(re * 4#64).toNat / 4]'hre_bd).setWidth 64 >>>
                                        BitVec.signExtend 64 1#32) * 4#64).toNat / 4 <
                                      lvl.length := by
                                  have := hlvl_len
                                  rw [rev_bv64_mul4_div4 (by rw [hre_sh]; omega),
                                    hre_sh]
                                  omega
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hre1 : (re + 1#64).toNat = re.toNat + 1 :=
                                        rev_bv64_add1 (by omega)
                                      exact hJsw () (keep_bv.toNat - (re.toNat + 1))
                                        (re + 1#64, ()) m_e (by omega)
                                        ⟨by rw [hre1], by rw [hre1]; omega,
                                          by rw [hre1]; omega, hm_e⟩
                                  · ftactic => exact hJs3w () () m_e hm_e
                            · ftactic => exact hJs3w () () m_e hm_e
                      · intro Js hJs
                        exact hJs (keep_bv.toNat - (rb.toNat + 1)) (rb + 1#64, ()) m_rb
                          ⟨by rw [hre0], by rw [hre0]; omega, by rw [hre0]; omega, rfl⟩
              · ftactic => exact hJoutw () () m_rb ⟨tmp_rb, hout_rb, hm_rb⟩
          · intro Js2 hJs2
            exact hJs2 (keep_bv.toNat - 1) (1#64, ()) m1
              ⟨rfl, by decide, by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
                tmp1, hout1, by framecalc⟩
      · ftactic => exact hJoutw () () m ⟨tmp_c, hout, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
