/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Lemmas
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp1a
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics

/-!
# Kissat Forward Proof — Part 1b (`kissat_forward_dense_roundtrip`)

Parametric `(Γ : Env)` WP proof (`public section`, `0` `@[expose]`, `0` `import all`,
`<= 100` cols, `<= 1,500` LOC, every decl `<= 450` lines) for `kissat_forward_dense_roundtrip`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Forward

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
open Kraken.Bedrock2.Test

open scoped FullArenaTactics

local macro "fwd_call" h:term : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

local macro "c0_hsplit_np_nobound" : tactic =>
  `(tactic| run_tac (do
    let _ ← LeanQbe.T.C0HeadStep.headSteps
      { unrollGroup := false, splitJnz := false, pruneJnz := false, useBound := false } 2000
    let _ ← LeanQbe.T.C0HeadStep.headStepOnce
      { unrollGroup := false, splitJnz := true, pruneJnz := false, useBound := false }))

private inductive S13SliceContainsBin (k : FullCoreState) : Nat → Nat → Nat → Prop
  | here {p rem : Nat} {w0 : BitVec 32} (hrem : 0 < rem)
      (hw0 : k.wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
      S13SliceContainsBin k p rem (w0 &&& 0x7FFFFFFF#32).toNat
  | step_bin {p rem x : Nat} {w0 : BitVec 32} (hrem : 0 < rem)
      (hw0 : k.wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
      S13SliceContainsBin k (p + 1) (rem - 1) x → S13SliceContainsBin k p rem x
  | step_nonbin {p rem x : Nat} {w0 : BitVec 32} (hrem : 2 ≤ rem)
      (hw0 : k.wstk[p]? = some w0) (hnb : (w0 &&& 0x80000000#32) = 0#32) :
      S13SliceContainsBin k (p + 2) (rem - 2) x → S13SliceContainsBin k p rem x

private theorem s13_sliceContainsBin_zero {k : FullCoreState} {p x : Nat}
    (h : S13SliceContainsBin k p 0 x) : False := by
  cases h <;> omega

private theorem s13_bv64_shl1 (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  rw [show (x <<< 1#64) = x <<< (1 : Nat) from rfl, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]; omega

private theorem s13_bv64_shl1_add1 (x : BitVec 64) (hx : 2 * x.toNat + 1 < 2 ^ 64) :
    ((x <<< 1#64) + 1#64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, s13_bv64_shl1 x (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hx]

private theorem s13_sliceContainsBin_bin_ne {k : FullCoreState} {p rem x : Nat}
    {w0 : BitVec 32} (h : S13SliceContainsBin k p rem x) (hw : k.wstk[p]? = some w0)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : x ≠ (w0 &&& 0x7FFFFFFF#32).toNat) :
    S13SliceContainsBin k (p + 1) (rem - 1) x := by
  cases h with
  | here _ hw' _ => rw [hw] at hw'; cases Option.some.inj hw'; exact absurd rfl hne
  | step_bin _ _ _ h1 => exact h1
  | step_nonbin _ hw' hnb => rw [hw] at hw'; cases Option.some.inj hw'; exact absurd hnb hbin

private theorem s13_sliceContainsBin_nonbin {k : FullCoreState} {p rem x : Nat}
    {w0 : BitVec 32} (h : S13SliceContainsBin k p rem x) (hw : k.wstk[p]? = some w0)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) :
    S13SliceContainsBin k (p + 2) (rem - 2) x := by
  cases h with
  | here _ hw' hbin => rw [hw] at hw'; cases Option.some.inj hw'; exact absurd hnb hbin
  | step_bin _ hw' hbin _ => rw [hw] at hw'; cases Option.some.inj hw'; exact absurd hnb hbin
  | step_nonbin _ _ _ h1 => exact h1

private def clearLmExpr {V : Ty → Type} {K : List Ty → Type}
    (pwstk plm : V i64) (nlits off end_ nb : V i64) (ov : V .bool)
    (Jout : K [i64, .bool]) : Expr V K [] :=
  Expr.group (sig := [[i64]]) (fun Js_3 =>
    Blocks.cons (fun (p, ()) =>
      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p, Arg.var end_, ())) (fun (bp, ()) =>
      Expr.jnz (Arg.var bp)
        (Expr.let_ (Op.mk (.mul i64) (Arg.var p, Arg.imm 4, ())) (fun (op, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var op, ())) (fun (ap, ()) =>
        Expr.load i32 (Arg.var ap) (fun w0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 1, ())) (fun (p1, ()) =>
        Expr.group (sig := [[i64]]) (fun _Js =>
          Blocks.cons (fun (pn, ()) => Expr.jump Js_3.fst (Arg.var pn, ())) Blocks.nil)
          (fun Js =>
          Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 0x80000000, ())) (fun (bw, ()) =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var bw, Arg.imm 0, ())) (fun (bb, ()) =>
          Expr.jnz (Arg.var bb)
            (Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 0x7FFFFFFF, ())) (fun (ot, ()) =>
            Expr.group (sig := [[]]) (fun _Js_4 =>
              Blocks.cons (fun _ => Expr.jump Js.fst (Arg.var p1, ())) Blocks.nil)
              (fun Js_4 =>
              Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64, ()) =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var ot64, Arg.var nlits, ()))
                (fun (bot, ()) =>
              Expr.jnz (Arg.var bot)
                (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64b, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var ot64b, ())) (fun (alm, ()) =>
                Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8, ()) =>
                Expr.store (Arg.var z8) (Arg.var alm) (Expr.jump Js_4.fst ())))))
                (Expr.jump Js_4.fst ()))))))
            (Expr.group (sig := [[i64]]) (fun _Js_4 =>
              Blocks.cons (fun (pn, ()) => Expr.jump Js.fst (Arg.var pn, ())) Blocks.nil)
              (fun Js_4 =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p1, Arg.var end_, ()))
                (fun (bp1, ()) =>
              Expr.jnz (Arg.var bp1)
                (Expr.let_ (Op.mk (.add i64) (Arg.var p1, Arg.imm 1, ())) (fun (p2, ()) =>
                Expr.jump Js_4.fst (Arg.var p2, ())))
                (Expr.jump Js_4.fst (Arg.var p1, ())))))))))))))
        (Expr.jump Jout (Arg.var nb, Arg.var ov, ()))))
    Blocks.nil) (fun Js_3 => Expr.jump Js_3.fst (Arg.var off, ()))

private theorem s13_bin_roundtrip_clear_lm_wp {Γ : Env} {Q : Post []}
    {X : XPost} {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s : FullState}
    {l_lit : Nat} {off sz : BitVec 64} {lm0 : List (BitVec 8)}
    {nb : Val i64} {ov : Val .bool} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Jout : Cont [i64, .bool]}
    (hlen : { s with core := { s.core with lit_mark := lm0 } }.LengthsOk c)
    (hw : FullWitnessInv c F0 F_cur s.core) (hl_lt : l_lit < 2 * s.core.cur_vars)
    (hoff : off.toNat = fullWatchOffCore s.core l_lit)
    (hsz : sz.toNat = fullWatchSizeCore s.core l_lit)
    (hdirty : ∀ x < 2 * s.core.cur_vars,
      lm0[x]? ≠ some 0#8 → S13SliceContainsBin s.core off.toNat sz.toNat x)
    (hhi : ∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars → lm0[x]?.getD 0#8 = 0#8)
    (hm0 : (FullMem c { s with core := { s.core with lit_mark := lm0 } } ⋆ R) m0)
    (hJout : ∀ (lmF : List (BitVec 8)) (mF : Mem 64),
      lmF.length = 2 * c.max_vars → (∀ x < 2 * c.max_vars, lmF[x]?.getD 0#8 = 0#8) →
      (FullMem c { s with core := { s.core with lit_mark := lmF } } ⋆ R) mF →
      Jout (nb, ov, ()) mF) :
    let end_ : BitVec 64 := off + sz
    let nlits : BitVec 64 := BitVec.ofNat 64 s.core.cur_vars <<< 1#64
    wp Γ Q X (clearLmExpr c.pWstk c.pLitMark nlits off end_ nb ov Jout) m0 := by
  intro end_ nlits
  have hcv_le : s.core.cur_vars ≤ c.max_vars := hlen.core_ok.cur_vars_le
  have hwl_le : s.core.wlen ≤ c.wcap := hlen.core_ok.wlen_le
  have hmx_bd := c.hmaxv; unfold dimacsBound at hmx_bd
  have hlm_len : lm0.length = 2 * c.max_vars := hlen.core_ok.lit_mark_len
  have hws_len : s.core.wstk.length = c.wcap := hlen.core_ok.wstk_len_arr
  have hws_bound := hw.watches.layout.bounds l_lit hl_lt
  have hws_lt32 : fullWatchOffCore s.core l_lit + fullWatchSizeCore s.core l_lit < 2 ^ 32 := by
    have := c.hwcap; unfold dimacsBound at this; omega
  have hend_eq : end_.toNat = off.toNat + sz.toNat := by dsimp only [end_]; bv_omega
  have hnlits : nlits.toNat = 2 * s.core.cur_vars := by
    dsimp only [nlits]
    rw [s13_bv64_shl1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold clearLmExpr
  refine wp_loop_inv (ts := [i64])
    (fun (p, ()) mP => p.toNat ≤ end_.toNat ∧
      ∃ rem lmP, p.toNat + rem = end_.toNat ∧ ModeWatchSliceOk F_cur s.core l_lit p.toNat rem ∧
      lmP.length = 2 * c.max_vars ∧
      (∀ x < 2 * s.core.cur_vars, lmP[x]? ≠ some 0#8 → S13SliceContainsBin s.core p.toNat rem x) ∧
      (∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars → lmP[x]?.getD 0#8 = 0#8) ∧
      (FullMem c { s with core := { s.core with lit_mark := lmP } } ⋆ R) mP)
    (fun (p, ()) _ => end_.toNat - p.toNat)
    (fun Js_3 hLoop => by
      c0_hsteps_nogrp
      refine hLoop (off, ()) m0 ⟨by omega, sz.toNat, lm0, by omega, ?_, hlm_len, hdirty, hhi, hm0⟩
      rw [hoff, hsz]; exact ModeWatchSliceOk.of_modeWatchesInv hw.watches hl_lt)
    (fun Js_3 ⟨p, ⟨⟩⟩ mP ⟨hp_le, rem, lmP, hpr, hslice, hlmP_len, hdirtyP, hhiP, hmP⟩ hLoop => ?_)
  c0_hsplit
  · have hp_lt : p.toNat < end_.toNat := hc
    have hrem_pos : 0 < rem := by omega
    have hp_ws : p.toNat < s.core.wstk.length := by omega
    have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
    c0_hsteps_nogrp
    refine wp_join_group (ts := [i64])
      (fun (pn, ()) mN => pn.toNat ≤ end_.toNat ∧ p.toNat < pn.toNat ∧
        ∃ remN lmN, pn.toNat + remN = end_.toNat ∧
        ModeWatchSliceOk F_cur s.core l_lit pn.toNat remN ∧ lmN.length = 2 * c.max_vars ∧
        (∀ x < 2 * s.core.cur_vars,
          lmN[x]? ≠ some 0#8 → S13SliceContainsBin s.core pn.toNat remN x) ∧
        (∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars → lmN[x]?.getD 0#8 = 0#8) ∧
        (FullMem c { s with core := { s.core with lit_mark := lmN } } ⋆ R) mN)
      (fun _ ⟨pn, ⟨⟩⟩ mN ⟨hpn_le, hpgt, remN, lmN, hprN, hsN, hlmN, hdirtyN, hhiN, hmN⟩ => by
        c0_hsteps_nogrp
        exact hLoop (pn, ()) mN (by dsimp only; omega)
          ⟨hpn_le, remN, lmN, hprN, hsN, hlmN, hdirtyN, hhiN, hmN⟩)
      (fun Js hJs => by
        c0_hsteps_nogrp; c0_hsplit
        · have hbin := hc
          have hw0_eq : s.core.wstk[p.toNat]? = some (s.core.wstk[p.toNat]'hp_ws) :=
            List.getElem?_eq_getElem hp_ws
          obtain ⟨_, hot_lt, _, hslice1⟩ := s13_modeSlice_step_bin hslice hrem_pos hw0_eq hbin
          let ot := s.core.wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32
          have hot_toNat : ot.toNat < 2 * s.core.cur_vars := hot_lt
          have hot_lm : (ot.setWidth 64).toNat < lmP.length := by
            rw [hlmP_len, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
          c0_hsteps_nogrp
          refine wp_join_group (ts := [])
            (fun () m4 => ∃ lm4, lm4.length = 2 * c.max_vars ∧
              (∀ x < 2 * s.core.cur_vars,
                lm4[x]? ≠ some 0#8 → S13SliceContainsBin s.core (p.toNat + 1) (rem - 1) x) ∧
              (∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars → lm4[x]?.getD 0#8 = 0#8) ∧
              (FullMem c { s with core := { s.core with lit_mark := lm4 } } ⋆ R) m4)
            (fun _ ⟨⟩ m4 ⟨lm4, hlm4, hdirty4, hhi4, hm4⟩ => by
              c0_hsteps_nogrp
              exact hJs (p + 1#64, ()) m4
                ⟨by omega, by omega, rem - 1, lm4, by omega, hp1_eq ▸ hslice1, hlm4,
                  fun x hx hne => hp1_eq ▸ hdirty4 x hx hne, hhi4, hm4⟩)
            (fun Js_4 hJs4 => by
              c0_hsteps_nogrp; c0_hsplit
              · have hot64_lt : (ot.setWidth 64).toNat <
                    ({ s with core := { s.core with lit_mark := lmP } }).core.lit_mark.length :=
                  hot_lm
                c0_hsteps_nogrp
                refine hJs4 () _ ⟨lmP.set (ot.setWidth 64).toNat 0#8, by simp [hlmP_len], ?_, ?_,
                  by assumption⟩
                · intro x hx hne
                  have he : (ot.setWidth 64).toNat = ot.toNat := by
                    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
                  have hne_ot : x ≠ ot.toNat := fun heq => by
                    subst heq; apply hne; rw [he, List.getElem?_set_self (by omega)]
                  have hx_old : lmP[x]? ≠ some 0#8 := fun heq => by
                    apply hne; rw [List.getElem?_set_ne (by rw [he]; exact hne_ot.symm)]; exact heq
                  exact s13_sliceContainsBin_bin_ne (hdirtyP x hx hx_old) hw0_eq hbin hne_ot
                · intro x hx1 hx2
                  have he : (ot.setWidth 64).toNat = ot.toNat := by
                    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
                  rw [List.getElem?_set_ne (by rw [he]; omega)]; exact hhiP x hx1 hx2)
        · have hnb := hc
          have hw0_eq : s.core.wstk[p.toNat]? = some (s.core.wstk[p.toNat]'hp_ws) :=
            List.getElem?_eq_getElem hp_ws
          obtain ⟨hrem2, _, hslice2⟩ := s13_modeSlice_step_nonbin hslice hrem_pos hw0_eq hnb
          c0_hsteps_nogrp
          refine wp_join_group (ts := [i64])
            (fun (pn, ()) m4 => pn.toNat = p.toNat + 2 ∧ m4 = mP)
            (fun _ ⟨pn, ⟨⟩⟩ m4 ⟨hpn2, hm4⟩ => by
              subst m4; c0_hsteps_nogrp
              refine hJs (pn, ()) mP ⟨by omega, by omega, rem - 2, lmP, by omega, hpn2 ▸ hslice2,
                hlmP_len,
                fun x hx hne => hpn2 ▸ s13_sliceContainsBin_nonbin (hdirtyP x hx hne) hw0_eq hnb,
                hhiP, hmP⟩)
            (fun Js_4 hJs4 => by
              c0_hsteps_nogrp; c0_hsplit
              · have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by bv_omega
                c0_hsteps_nogrp; exact hJs4 (p + 1#64 + 1#64, ()) mP ⟨hp2_eq, rfl⟩))
  · have hrem0 : rem = 0 := by omega
    subst hrem0
    have hclean : ∀ x < 2 * c.max_vars, lmP[x]?.getD 0#8 = 0#8 := fun x hx => by
      by_cases hlt : x < 2 * s.core.cur_vars
      · have h0 : lmP[x]? = some 0#8 := Classical.byContradiction fun hne =>
          s13_sliceContainsBin_zero (hdirtyP x hlt hne)
        rw [h0]; rfl
      · exact hhiP x (Nat.le_of_not_lt hlt) hx
    c0_hsteps_nogrp; exact hJout lmP mP hlmP_len hclean hmP

private def scanSliceExpr {V : Ty → Type} {K : List Ty → Type}
    (pwstk pvals plm pscr : V i64) (nlits scap_pairs l off end_ nb0 : V i64)
    (lv : V i8) (ov_in : V .bool) (Ja2 : K [i64, .bool, i64]) : Expr V K [] :=
  Expr.group (sig := [[i64, i64]]) (fun Js_2 =>
    Blocks.cons (fun st =>
      let nb := st.1; let p := st.2.1;
      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p, Arg.var end_, ())) (fun (bp, ()) =>
      Expr.jnz (Arg.var bp)
        (Expr.let_ (Op.mk (.mul i64) (Arg.var p, Arg.imm 4, ())) (fun (op, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var op, ())) (fun (ap, ()) =>
        Expr.load i32 (Arg.var ap) (fun w0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 1, ())) (fun (p1, ()) =>
        Expr.group (sig := [[i64, .bool, i64]]) (fun _ =>
          Blocks.cons (fun st3 =>
            Expr.jump Js_2.fst (Arg.var st3.1, Arg.var st3.2.2.1, ())) Blocks.nil)
          (fun Js_3 =>
          Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 0x80000000, ())) (fun (bw, ()) =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var bw, Arg.imm 0, ())) (fun (bb, ()) =>
          Expr.jnz (Arg.var bb)
            (Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 0x7FFFFFFF, ())) (fun (ot, ()) =>
            Expr.group (sig := [[i64, .bool]]) (fun _ =>
              Blocks.cons (fun st4 =>
                Expr.jump Js_3.fst (Arg.var st4.1, Arg.var st4.2.1, Arg.var p1, ())) Blocks.nil)
              (fun Js_4 =>
              Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64, ()) =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var ot64, Arg.var nlits, ()))
                (fun (bot, ()) =>
              Expr.jnz (Arg.var bot)
                (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64b, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var ot64b, ())) (fun (alm, ()) =>
                Expr.load i8 (Arg.var alm) (fun mk =>
                Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8, ()) =>
                Expr.let_ (Op.mk (.zext 8 32) (Arg.var mk, ())) (fun (mk32, ()) =>
                Expr.let_ (Op.mk (.zext 8 32) (Arg.var z8, ())) (fun (z32, ()) =>
                Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var mk32, Arg.var z32, ()))
                  (fun (bmk, ()) =>
                Expr.jnz (Arg.var bmk)
                  (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64c, ()) =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var ot64c, ())) (fun (alm2, ()) =>
                  Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 1, ())) (fun (o8, ()) =>
                  Expr.store (Arg.var o8) (Arg.var alm2)
                    (Expr.group (sig := [[i64, .bool]]) (fun _ =>
                      Blocks.cons (fun st5 =>
                        Expr.jump Js_4.fst (Arg.var st5.1, Arg.var st5.2.1, ())) Blocks.nil)
                      (fun Js_5 =>
                      Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8b, ()) =>
                      Expr.let_ (Op.mk (.sext 8 32) (Arg.var lv, ())) (fun (lv32, ()) =>
                      Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8b, ())) (fun (z32b, ()) =>
                      Expr.let_ (Op.mk (.cmp .sle i32 .bool rfl) (Arg.var lv32, Arg.var z32b, ()))
                        (fun (blv, ()) =>
                      Expr.jnz (Arg.var blv)
                        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64d, ()) =>
                        Expr.let_ (Op.mk (.add i64) (Arg.var pvals, Arg.var ot64d, ()))
                          (fun (av, ()) =>
                        Expr.load i8 (Arg.var av) (fun ov =>
                        Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8c, ()) =>
                        Expr.let_ (Op.mk (.sext 8 32) (Arg.var ov, ())) (fun (ov32, ()) =>
                        Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8c, ())) (fun (z32c, ()) =>
                        Expr.let_ (Op.mk (.cmp .sle i32 .bool rfl)
                          (Arg.var ov32, Arg.var z32c, ())) (fun (bov, ()) =>
                        Expr.jnz (Arg.var bov)
                          (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64e, ()) =>
                          Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var l, Arg.var ot64e, ()))
                            (fun (blot, ()) =>
                          Expr.jnz (Arg.var blot)
                            (Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
                              (Arg.var nb, Arg.var scap_pairs, ())) (fun (bsc, ()) =>
                            Expr.jnz (Arg.var bsc)
                              (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1a, ()) =>
                              Expr.let_ (Op.mk (.shl i64) (Arg.var nb, Arg.var c1a, ()))
                                (fun (nb2a, ()) =>
                              Expr.let_ (Op.mk (.mul i64) (Arg.var nb2a, Arg.imm 4, ()))
                                (fun (onb0, ()) =>
                              Expr.let_ (Op.mk (.add i64) (Arg.var pscr, Arg.var onb0, ()))
                                (fun (anb0, ()) =>
                              Expr.let_ (Op.mk (.trunc 64 32) (Arg.var l, ())) (fun (l32, ()) =>
                              Expr.store (Arg.var l32) (Arg.var anb0)
                                (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1b, ()) =>
                                Expr.let_ (Op.mk (.shl i64) (Arg.var nb, Arg.var c1b, ()))
                                  (fun (nb2b, ()) =>
                                Expr.let_ (Op.mk (.add i64) (Arg.var nb2b, Arg.imm 1, ()))
                                  (fun (nb2p, ()) =>
                                Expr.let_ (Op.mk (.mul i64) (Arg.var nb2p, Arg.imm 4, ()))
                                  (fun (onb1, ()) =>
                                Expr.let_ (Op.mk (.add i64) (Arg.var pscr, Arg.var onb1, ()))
                                  (fun (anb1, ()) =>
                                Expr.store (Arg.var ot) (Arg.var anb1)
                                  (Expr.let_ (Op.mk (.add i64) (Arg.var nb, Arg.imm 1, ()))
                                    (fun (nbn, ()) =>
                                  Expr.jump Js_5.fst
                                    (Arg.var nbn, Arg.var ov_in, ())))))))))))))))
                              (Expr.jump Ja2 (Arg.var nb, Arg.imm true, Arg.var p1, ()))))
                            (Expr.jump Js_5.fst (Arg.var nb, Arg.var ov_in, ())))))
                          (Expr.jump Js_5.fst (Arg.var nb, Arg.var ov_in, ()))))))))))
                        (Expr.jump Js_5.fst (Arg.var nb, Arg.var ov_in, ()))))))))))))
                  (Expr.jump Js_4.fst (Arg.var nb, Arg.var ov_in, ()))))))))))
                (Expr.jump Js_4.fst (Arg.var nb, Arg.var ov_in, ())))))))
            (Expr.group (sig := [[i64]]) (fun _ =>
              Blocks.cons (fun (pn, ()) =>
                Expr.jump Js_3.fst (Arg.var nb, Arg.var ov_in, Arg.var pn, ())) Blocks.nil)
              (fun Js_4 =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p1, Arg.var end_, ()))
                (fun (bp1, ()) =>
              Expr.jnz (Arg.var bp1)
                (Expr.let_ (Op.mk (.add i64) (Arg.var p1, Arg.imm 1, ())) (fun (p2, ()) =>
                Expr.jump Js_4.fst (Arg.var p2, ())))
                (Expr.jump Js_4.fst (Arg.var p1, ())))))))))))))
        (Expr.jump Ja2 (Arg.var nb, Arg.var ov_in, Arg.var p, ()))))
    Blocks.nil) (fun Js_2 => Expr.jump Js_2.fst (Arg.var nb0, Arg.var off, ()))

private theorem s13_bin_roundtrip_scan_slice_wp {Γ : Env} {Q : Post []}
    {X : XPost} {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s : FullState}
    {l_lit : Nat} {l off sz nb0 : BitVec 64} {lm0 : List (BitVec 8)} {scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Ja2 : Cont [i64, .bool, i64]}
    (hlen : { s with core := { s.core with lit_mark := lm0 },
                     scratch := { s.scratch with scratch_buf := scr0 } }.LengthsOk c)
    (hw : FullWitnessInv c F0 F_cur s.core) (hl_eq : l.toNat = l_lit)
    (hl_lt : l_lit < 2 * s.core.cur_vars)
    (hoff : off.toNat = fullWatchOffCore s.core l_lit)
    (hsz : sz.toNat = fullWatchSizeCore s.core l_lit)
    (hlm_clr : ∀ x < 2 * c.max_vars, lm0[x]?.getD 0#8 = 0#8)
    (hbp0 : BinPairsOk c F_cur s nb0.toNat scr0)
    (hm0 : (FullMem c
      { s with core := { s.core with lit_mark := lm0 },
               scratch := { s.scratch with scratch_buf := scr0 } } ⋆ R) m0)
    (hJa2 : ∀ (nb' : BitVec 64) (ov' : Bool) (pfin : Val i64)
        (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = 2 * c.max_vars → BinPairsOk c F_cur s nb'.toNat scr' →
      (∀ x < 2 * s.core.cur_vars,
        lm'[x]? ≠ some 0#8 → S13SliceContainsBin s.core off.toNat sz.toNat x) →
      (∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars → lm'[x]?.getD 0#8 = 0#8) →
      (FullMem c { s with core := { s.core with lit_mark := lm' },
                          scratch := { s.scratch with scratch_buf := scr' } } ⋆ R) m' →
      Ja2 (nb', ov', pfin, ()) m') :
    let end_ : BitVec 64 := off + sz
    let nlits : BitVec 64 := BitVec.ofNat 64 s.core.cur_vars <<< 1#64
    let scap_pairs : BitVec 64 := BitVec.ofNat 64 c.scratch_cap >>> 1#64
    let lv : Val i8 := s.core.vals[l_lit]'(by
      have := c.hmaxv; unfold dimacsBound at this
      have hvl : s.core.vals.length = 2 * c.max_vars := hlen.core_ok.vals_len
      have hcl : s.core.cur_vars ≤ c.max_vars := hlen.core_ok.cur_vars_le
      omega)
    wp Γ Q X (scanSliceExpr c.pWstk c.pVals c.pLitMark c.pScratchBuf
      nlits scap_pairs l off end_ nb0 lv false Ja2) m0 := by
  intro end_ nlits scap_pairs lv
  have hcv_le : s.core.cur_vars ≤ c.max_vars := hlen.core_ok.cur_vars_le
  have hwl_le : s.core.wlen ≤ c.wcap := hlen.core_ok.wlen_le
  have hmx_bd := c.hmaxv; unfold dimacsBound at hmx_bd
  have hlm_len : lm0.length = 2 * c.max_vars := hlen.core_ok.lit_mark_len
  have hv_len : s.core.vals.length = 2 * c.max_vars := hlen.core_ok.vals_len
  have hws_len : s.core.wstk.length = c.wcap := hlen.core_ok.wstk_len_arr
  have hws_bound := hw.watches.layout.bounds l_lit hl_lt
  have hws_lt32 : fullWatchOffCore s.core l_lit + fullWatchSizeCore s.core l_lit < 2 ^ 32 := by
    have := c.hwcap; unfold dimacsBound at this; omega
  have hend_eq : end_.toNat = off.toNat + sz.toNat := by dsimp only [end_]; bv_omega
  have hnlits : nlits.toNat = 2 * s.core.cur_vars := by
    dsimp only [nlits]
    rw [s13_bv64_shl1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hscap : scap_pairs.toNat = c.scratch_cap / 2 := by
    have := c.hscr; unfold dimacsBound at this
    dsimp only [scap_pairs]
    rw [show (BitVec.ofNat 64 c.scratch_cap >>> 1#64) =
        BitVec.ofNat 64 c.scratch_cap >>> (1 : Nat) from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  unfold scanSliceExpr
  refine wp_loop_inv (ts := [i64, i64])
    (fun (nb, p, ()) mP => p.toNat ≤ end_.toNat ∧
      ∃ rem lmP scrP, p.toNat + rem = end_.toNat ∧
      ModeWatchSliceOk F_cur s.core l_lit p.toNat rem ∧ lmP.length = 2 * c.max_vars ∧
      BinPairsOk c F_cur s nb.toNat scrP ∧
      (∀ x, S13SliceContainsBin s.core p.toNat rem x →
        S13SliceContainsBin s.core off.toNat sz.toNat x) ∧
      (∀ x < 2 * s.core.cur_vars,
        lmP[x]? ≠ some 0#8 → S13SliceContainsBin s.core off.toNat sz.toNat x) ∧
      (∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars → lmP[x]?.getD 0#8 = 0#8) ∧
      (FullMem c { s with core := { s.core with lit_mark := lmP },
                          scratch := { s.scratch with scratch_buf := scrP } } ⋆ R) mP)
    (fun (nb, p, ()) _ => end_.toNat - p.toNat)
    (fun Js_2 hLoop => by
      c0_hsteps_nogrp
      refine hLoop (nb0, off, ()) m0 ⟨by omega, sz.toNat, lm0, scr0, by omega, ?_, hlm_len, hbp0,
        fun _ hx => hx,
        fun x hx hne => absurd (by
          have h0 := hlm_clr x (by omega)
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
          rw [List.getElem?_eq_getElem (by omega), h0]) hne,
        fun x _ hx2 => hlm_clr x hx2, hm0⟩
      rw [hoff, hsz]; exact ModeWatchSliceOk.of_modeWatchesInv hw.watches hl_lt)
    (fun Js_2 ⟨nb, p, ⟨⟩⟩ mP ⟨hp_le, rem, lmP, scrP, hpr, hslice, hlmP_len, hbpP, hsubP, hdirtyP,
        hhiP, hmP⟩ hLoop => ?_)
  c0_hsplit
  · have hp_lt : p.toNat < end_.toNat := hc
    have hrem_pos : 0 < rem := by omega
    have hp_ws : p.toNat < s.core.wstk.length := by omega
    have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
    c0_hsteps_nogrp
    refine wp_join_group (ts := [i64, .bool, i64])
      (fun (nbN, _ovN, pn, ()) mN => pn.toNat ≤ end_.toNat ∧ p.toNat < pn.toNat ∧
        ∃ remN lmN scrN, pn.toNat + remN = end_.toNat ∧
        ModeWatchSliceOk F_cur s.core l_lit pn.toNat remN ∧ lmN.length = 2 * c.max_vars ∧
        BinPairsOk c F_cur s nbN.toNat scrN ∧
        (∀ x, S13SliceContainsBin s.core pn.toNat remN x →
          S13SliceContainsBin s.core off.toNat sz.toNat x) ∧
        (∀ x < 2 * s.core.cur_vars,
          lmN[x]? ≠ some 0#8 → S13SliceContainsBin s.core off.toNat sz.toNat x) ∧
        (∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars → lmN[x]?.getD 0#8 = 0#8) ∧
        (FullMem c { s with core := { s.core with lit_mark := lmN },
                            scratch := { s.scratch with scratch_buf := scrN } } ⋆ R) mN)
      (fun _ ⟨nbN, _ovN, pn, ⟨⟩⟩ mN
          ⟨hpn_le, hpgt, remN, lmN, scrN, hprN, hsN, hlmN, hbpN, hsubN, hdirtyN, hhiN, hmN⟩ => by
        c0_hsteps_nogrp
        exact hLoop (nbN, pn, ()) mN (by dsimp only; omega)
          ⟨hpn_le, remN, lmN, scrN, hprN, hsN, hlmN, hbpN, hsubN, hdirtyN, hhiN, hmN⟩)
      (fun Js_3 hJs3 => by
        c0_hsteps_nogrp; c0_hsplit
        · have hbin := hc
          have hw0_eq : s.core.wstk[p.toNat]? = some (s.core.wstk[p.toNat]'hp_ws) :=
            List.getElem?_eq_getElem hp_ws
          obtain ⟨_, hot_lt, hent_bin, hslice1⟩ :=
            s13_modeSlice_step_bin hslice hrem_pos hw0_eq hbin
          let ot := s.core.wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32
          have hot_lt' : ot.toNat < 2 * s.core.cur_vars := hot_lt
          have hsub1 : ∀ x, S13SliceContainsBin s.core (p.toNat + 1) (rem - 1) x →
              S13SliceContainsBin s.core off.toNat sz.toNat x := fun x hx =>
            hsubP x (.step_bin hrem_pos hw0_eq hbin hx)
          c0_hsteps_nogrp
          refine wp_join_group (ts := [i64, .bool])
            (fun (nb4, ov4, ()) m4 => ov4 = false ∧ ∃ lm4 scr4, lm4.length = 2 * c.max_vars ∧
              BinPairsOk c F_cur s nb4.toNat scr4 ∧
              (∀ x < 2 * s.core.cur_vars,
                lm4[x]? ≠ some 0#8 → S13SliceContainsBin s.core off.toNat sz.toNat x) ∧
              (∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars → lm4[x]?.getD 0#8 = 0#8) ∧
              (FullMem c { s with core := { s.core with lit_mark := lm4 },
                                  scratch := { s.scratch with scratch_buf := scr4 } } ⋆ R) m4)
            (fun _ ⟨nb4, ov4, ⟨⟩⟩ m4 ⟨hov4, lm4, scr4, hlm4, hbp4, hdirty4, hhi4, hm4⟩ => by
              subst hov4; c0_hsteps_nogrp
              exact hJs3 (nb4, false, p + 1#64, ()) m4
                ⟨by omega, by omega, rem - 1, lm4, scr4, by omega, hp1_eq.symm ▸ hslice1, hlm4,
                  hbp4, fun x hx => hsub1 x (hp1_eq ▸ hx), hdirty4, hhi4, hm4⟩)
            (fun Js_4 hJs4 => by
              c0_hsplit_np_nobound
              · have hot_lm : (ot.setWidth 64).toNat <
                    ({ s with
                        core := { s.core with lit_mark := lmP },
                        scratch := { s.scratch with scratch_buf := scrP } }
                      ).core.lit_mark.length := by
                  dsimp only
                  rw [hlmP_len, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
                c0_hsplit_np_nobound
                · let lm1 := lmP.set (ot.setWidth 64).toNat 1#8
                  have hlm1_len : lm1.length = 2 * c.max_vars := by simp [lm1, hlmP_len]
                  have hdirty1 : ∀ x < 2 * s.core.cur_vars,
                      lm1[x]? ≠ some 0#8 → S13SliceContainsBin s.core off.toNat sz.toNat x := by
                    intro x hx hne; dsimp only [lm1] at hne
                    by_cases hxot : x = (ot.setWidth 64).toNat
                    · subst hxot; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                      exact hsubP ot.toNat (.here hrem_pos hw0_eq hbin)
                    · rw [List.getElem?_set_ne (by omega)] at hne; exact hdirtyP x hx hne
                  have hhi1 : ∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars →
                      lm1[x]?.getD 0#8 = 0#8 := by
                    intro x hx1 hx2; dsimp only [lm1]
                    have he : (ot.setWidth 64).toNat = ot.toNat := by
                      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
                    rw [List.getElem?_set_ne (by rw [he]; omega)]; exact hhiP x hx1 hx2
                  c0_hsteps_nogrp
                  refine wp_join_group (ts := [i64, .bool])
                    (fun (nb5, ov5, ()) m5 => ov5 = false ∧
                      ∃ scr5, BinPairsOk c F_cur s nb5.toNat scr5 ∧
                        (FullMem c { s with core := { s.core with lit_mark := lm1 },
                                            scratch := { s.scratch with scratch_buf := scr5 } } ⋆
                          R) m5)
                    (fun _ ⟨nb5, ov5, ⟨⟩⟩ m5 ⟨hov5, scr5, hbp5, hm5⟩ => by
                      subst hov5; c0_hsteps_nogrp
                      exact hJs4 (nb5, false, ()) m5
                        ⟨rfl, lm1, scr5, hlm1_len, hbp5, hdirty1, hhi1, hm5⟩)
                    (fun Js_5 hJs5 => by
                      c0_hsplit_np_nobound
                      · have hot_v : (ot.setWidth 64).toNat <
                            ({ s with core := { s.core with lit_mark := lm1 },
                                      scratch := { s.scratch with
                                        scratch_buf := scrP } }).core.vals.length := by
                          dsimp only
                          rw [hv_len, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
                        c0_hsplit_np_nobound
                        · c0_hsplit_np_nobound
                          · c0_hsplit_np_nobound
                            · have hnb_lt : nb.toNat < c.scratch_cap / 2 := by
                                have h1 := hc; rwa [hscap] at h1
                              have hsc_len : scrP.length = c.scratch_cap := hbpP.1
                              have hk0 : (nb <<< 1#64).toNat = 2 * nb.toNat := by
                                have := c.hscr; unfold dimacsBound at this
                                exact s13_bv64_shl1 nb (by omega)
                              have hk1 : ((nb <<< 1#64) + 1#64).toNat = 2 * nb.toNat + 1 := by
                                have := c.hscr; unfold dimacsBound at this
                                exact s13_bv64_shl1_add1 nb (by omega)
                              have hnb0_lt : (nb <<< 1#64).toNat <
                                  ({ s with
                                      core := { s.core with lit_mark := lm1 },
                                      scratch := { s.scratch with scratch_buf := scrP } }
                                    ).scratch.scratch_buf.length := by
                                dsimp only; omega
                              let scrNext := scrP.set (nb <<< 1#64).toNat (l.setWidth 32)
                              have hnb1_lt : ((nb <<< 1#64) + 1#64).toNat <
                                  ({ s with
                                      core := { s.core with lit_mark := lm1 },
                                      scratch := { s.scratch with
                                        scratch_buf := scrNext } }
                                    ).scratch.scratch_buf.length := by
                                dsimp only [scrNext]; rw [List.length_set]; omega
                              have hnb1_eq : (nb + 1#64).toNat = nb.toNat + 1 := by
                                have := c.hscr; unfold dimacsBound at this; bv_omega
                              have hl32_eq : (l.setWidth 32).toNat = l_lit := by
                                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hl_eq
                              have hbp1 := s13_binPairsOk_push hbpP (by omega)
                                (by rw [hl32_eq]; exact hl_lt) hot_lt
                                (by rw [hl32_eq]; exact hent_bin)
                              c0_hsteps_nogrp
                              let scrF :=
                                (scrP.set (2 * nb.toNat) (l.setWidth 32)).set (2 * nb.toNat + 1) ot
                              have hbp1' : BinPairsOk c F_cur s (nb + 1#64).toNat scrF := by
                                dsimp only [scrF]; rw [hnb1_eq]; exact hbp1
                              refine hJs5 (nb + 1#64, false, ()) _ ⟨rfl, scrF, hbp1', ?_⟩
                              dsimp only [scrF]; rw [← hk1, ← hk0]; exact (by assumption)
                            · c0_hsteps_nogrp
                              exact hJa2 nb true (p + 1#64) lm1 scrP _ hlm1_len hbpP hdirty1 hhi1
                                (by assumption)
                          · c0_hsteps_nogrp
                            exact hJs5 (nb, false, ()) _ ⟨rfl, scrP, hbpP, by assumption⟩
                        · c0_hsteps_nogrp
                          exact hJs5 (nb, false, ()) _ ⟨rfl, scrP, hbpP, by assumption⟩
                      · c0_hsteps_nogrp
                        exact hJs5 (nb, false, ()) _ ⟨rfl, scrP, hbpP, by assumption⟩)
                · c0_hsteps_nogrp
                  exact hJs4 (nb, false, ()) mP ⟨rfl, lmP, scrP, hlmP_len, hbpP, hdirtyP, hhiP, hmP⟩
              · exfalso; apply hc; dsimp only [ot] at hot_lt'
                rw [hnlits]; exact hot_lt')
        · have hnb := hc
          have hw0_eq : s.core.wstk[p.toNat]? = some (s.core.wstk[p.toNat]'hp_ws) :=
            List.getElem?_eq_getElem hp_ws
          obtain ⟨hrem2, _, hslice2⟩ := s13_modeSlice_step_nonbin hslice hrem_pos hw0_eq hnb
          have hsub2 : ∀ x, S13SliceContainsBin s.core (p.toNat + 2) (rem - 2) x →
              S13SliceContainsBin s.core off.toNat sz.toNat x := fun x hx =>
            hsubP x (.step_nonbin (by omega) hw0_eq hnb hx)
          c0_hsteps_nogrp
          refine wp_join_group (ts := [i64])
            (fun (pn, ()) m4 => pn.toNat = p.toNat + 2 ∧ m4 = mP)
            (fun _ ⟨pn, ⟨⟩⟩ m4 ⟨hpn2, hm4⟩ => by
              subst m4; c0_hsteps_nogrp
              exact hJs3 (nb, false, pn, ()) mP
                ⟨by omega, by omega, rem - 2, lmP, scrP, by omega, hpn2.symm ▸ hslice2, hlmP_len,
                  hbpP, fun x hx => hsub2 x (hpn2 ▸ hx), hdirtyP, hhiP, hmP⟩)
            (fun Js_4 hJs4 => by
              c0_hsteps_nogrp; c0_hsplit
              · have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by bv_omega
                c0_hsteps_nogrp; exact hJs4 (p + 1#64 + 1#64, ()) mP ⟨hp2_eq, rfl⟩))
  · c0_hsteps_nogrp; exact hJa2 nb false p lmP scrP mP hlmP_len hbpP hdirtyP hhiP hmP

private def collectExpr {V : Ty → Type} {K : List Ty → Type}
    (hdr pwvec pwstk pvals plm pscr : V i64) (nlits scap_pairs : V i64)
    (contE : Tup V [i64, .bool, i64] → Expr V K []) : Expr V K [] :=
  Expr.group (sig := [[i64, .bool, i64]]) (fun Js =>
    Blocks.cons (fun p_18 =>
      Expr.group (sig := [[]]) (fun _ =>
        Blocks.cons (fun _ =>
          Expr.jnz (Arg.var p_18.snd.fst)
            (Expr.call (as := [i64]) (bs := []) "kissat_flush_binary_watches" (Arg.var hdr, ())
              (fun _ => Expr.ret ()))
            (contE p_18)) Blocks.nil)
        (fun Js_1 =>
        Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
          (Arg.var p_18.snd.snd.fst, Arg.var nlits, ())) (fun (bl, ()) =>
        Expr.jnz (Arg.var bl)
          (Expr.jnz (Arg.var p_18.snd.fst) (Expr.jump Js_1.fst ())
            (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1a, ()) =>
            Expr.let_ (Op.mk (.shl i64) (Arg.var p_18.snd.snd.fst, Arg.var c1a, ()))
              (fun (l2a, ()) =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var l2a, Arg.imm 4, ())) (fun (oa, ()) =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pwvec, Arg.var oa, ())) (fun (aa, ()) =>
            Expr.load i32 (Arg.var aa) (fun off32 =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var off32, ())) (fun (off, ()) =>
            Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1b, ()) =>
            Expr.let_ (Op.mk (.shl i64) (Arg.var p_18.snd.snd.fst, Arg.var c1b, ()))
              (fun (l2b, ()) =>
            Expr.let_ (Op.mk (.add i64) (Arg.var l2b, Arg.imm 1, ())) (fun (l2p, ()) =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var l2p, Arg.imm 4, ())) (fun (ob, ()) =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pwvec, Arg.var ob, ())) (fun (ab, ()) =>
            Expr.load i32 (Arg.var ab) (fun sz32 =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var sz32, ())) (fun (sz, ()) =>
            Expr.group (sig := [[i64, .bool]]) (fun _ =>
              Blocks.cons (fun st2 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var p_18.snd.snd.fst, Arg.imm 1, ()))
                  (fun (ln, ()) =>
                Expr.jump Js.fst (Arg.var st2.1, Arg.var st2.2.1, Arg.var ln, ()))) Blocks.nil)
              (fun Js_2 =>
              Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var sz, Arg.imm 0, ()))
                (fun (bsz, ()) =>
              Expr.jnz (Arg.var bsz)
                (Expr.let_ (Op.mk (.add i64) (Arg.var pvals, Arg.var p_18.snd.snd.fst, ()))
                  (fun (avl, ()) =>
                Expr.load i8 (Arg.var avl) (fun lv =>
                Expr.let_ (Op.mk (.add i64) (Arg.var off, Arg.var sz, ())) (fun (end_, ()) =>
                Expr.group (sig := [[i64, .bool, i64]]) (fun _ =>
                  Blocks.cons (fun sta =>
                    clearLmExpr pwstk plm nlits off end_ sta.1 sta.2.1 Js_2.fst) Blocks.nil)
                  (fun Ja2 =>
                    scanSliceExpr pwstk pvals plm pscr nlits scap_pairs
                      p_18.snd.snd.fst off end_ p_18.fst lv p_18.snd.fst Ja2.fst)))))
                (Expr.jump Js_2.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst, ())))))))))))))))))))
          (Expr.jump Js_1.fst ()))))
    Blocks.nil) (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm false, Arg.imm 0, ()))

private theorem s13_bin_roundtrip_collect_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hSweep : Γ.Has "kissat_flush_binary_watches" fullSweepBinsSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} {contE : Tup Val [i64, .bool, i64] → Expr Val Cont []}
    (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core)
    (hlm : FullLitMarksClear c s) (hnd : FullArenaVarsNodup s) (hext : FullExtScratchOk c s)
    (hm : (FullMem c s ⋆ R) m)
      (hExitOv : ∀ (s1 : FullState) (m1 : Mem 64),
      s1.LengthsOk c → FullWitnessInv c F0 F_cur s1.core →
      FullLitMarksClear c s1 → FullArenaVarsNodup s1 → FullExtScratchOk c s1 →
      (∀ l < 2 * s1.core.cur_vars,
        watchLargePairs s1.core.wstk (fullWatchOff s1 l) (fullWatchSize s1 l) = []) →
      s1.core.cur_vars = s.core.cur_vars → s1.core.cur_level = s.core.cur_level →
      s1.core.dense_mode = s.core.dense_mode →
      s1.core.arena = s.core.arena → s1.core.arena_len = s.core.arena_len →
      s1.core.vals = s.core.vals → s1.core.lvl = s.core.lvl → s1.core.flags = s.core.flags →
      s1.core.fuel = s.core.fuel → s1.core.inconsistent = s.core.inconsistent →
      s1.core.d_cur = s.core.d_cur → s1.core.d_val = s.core.d_val →
      s1.core.frame_trail = s.core.frame_trail → s1.core.frame_dec = s.core.frame_dec →
      s1.core.trail_end = s.core.trail_end → s1.core.propagated = s.core.propagated →
      s1.core.probing = s.core.probing →
      s1.scratch.extend_len = s.scratch.extend_len →
      s1.scratch.walk_vals = s.scratch.walk_vals →
      s1.scratch.walk_best = s.scratch.walk_best →
      s1.scratch.last_learned = s.scratch.last_learned →
      (FullMem c s1 ⋆ R) m1 → Q () m1)
    (hCont : ∀ (st : Tup Val [i64, .bool, i64]) (scr' : List (BitVec 32)) (m' : Mem 64),
      let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
      s'.LengthsOk c → BinPairsOk c F_cur s st.1.toNat scr' →
      (FullMem c s' ⋆ R) m' → wp Γ Q X (contE st) m') :
    let nlits : BitVec 64 := BitVec.ofNat 64 s.core.cur_vars <<< 1#64
    let scap_pairs : BitVec 64 := BitVec.ofNat 64 c.scratch_cap >>> 1#64
    wp Γ Q X (collectExpr c.hdr c.pWvec c.pWstk c.pVals c.pLitMark c.pScratchBuf
      nlits scap_pairs contE) m := by
  intro nlits scap_pairs
  have hcv_le : s.core.cur_vars ≤ c.max_vars := hlen.core_ok.cur_vars_le
  have hwv_len : s.core.wvec.length = 4 * c.max_vars := hlen.core_ok.wvec_len
  have hmx_bd := c.hmaxv; unfold dimacsBound at hmx_bd
  have hv_len : s.core.vals.length = 2 * c.max_vars := hlen.core_ok.vals_len
  have hlm_len : s.core.lit_mark.length = 2 * c.max_vars := hlen.core_ok.lit_mark_len
  have hscr_len : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  have hnlits : nlits.toNat = 2 * s.core.cur_vars := by
    dsimp only [nlits]
    rw [s13_bv64_shl1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold collectExpr
  refine wp_loop_inv (ts := [i64, .bool, i64])
    (fun (nb, ov, l, ()) mL => l.toNat ≤ 2 * s.core.cur_vars ∧
      ∃ lmL scrL, lmL.length = 2 * c.max_vars ∧
      (∀ x < 2 * c.max_vars, lmL[x]?.getD 0#8 = 0#8) ∧
      BinPairsOk c F_cur s nb.toNat scrL ∧
      (FullMem c { s with core := { s.core with lit_mark := lmL },
                          scratch := { s.scratch with scratch_buf := scrL } } ⋆ R) mL)
    (fun (_nb, _ov, l, ()) _ => 2 * s.core.cur_vars - l.toNat)
    (fun Js hLoop => by
      c0_hsteps_nogrp
      exact hLoop (0#64, false, 0#64, ()) m ⟨Nat.zero_le _, s.core.lit_mark, s.scratch.scratch_buf,
        hlm_len, hlm.2, ⟨hscr_len, by simp, fun _ h => by simp at h⟩, hm⟩)
    (fun Js ⟨nb, ov, l, ⟨⟩⟩ mL ⟨hl_le, lmL, scrL, hlmL, hclrL, hbpL, hmL⟩ hLoop => ?_)
  c0_hsteps_nogrp
  have hlm_eq : lmL = s.core.lit_mark := by
    refine List.ext_getElem (hlmL.trans hlm_len.symm) fun idx hi1 hi2 => ?_
    have h1 := hclrL idx (by rw [← hlmL]; exact hi1)
    have h2 := hlm.2 idx (by rw [← hlm_len]; exact hi2)
    rw [List.getElem?_eq_getElem hi1, Option.getD_some] at h1
    rw [List.getElem?_eq_getElem hi2, Option.getD_some] at h2
    exact h1.trans h2.symm
  have hmL_s : (FullMem c { s with core := { s.core with lit_mark := s.core.lit_mark },
                                    scratch := { s.scratch with scratch_buf := scrL } } ⋆ R) mL :=
    hlm_eq ▸ hmL
  let sL : FullState := { s with scratch := { s.scratch with scratch_buf := scrL } }
  have hlenL : sL.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with scratch_buf_len := hbpL.1 }⟩
  have hwL : FullWitnessInv c F0 F_cur sL.core := hw
  have hlmL_inv : FullLitMarksClear c sL := ⟨hlm.1, hlm.2⟩
  have hndL : FullArenaVarsNodup sL := by
    intro r hr hng; exact hnd r hr hng
  have hextL : FullExtScratchOk c sL := ⟨hext.1, hext.2⟩
  refine wp_join_group (ts := []) (fun () m1 => m1 = mL)
    (fun _ ⟨⟩ m1 hm1_eq => by
      c0_hsteps_nogrp; c0_hsplit
      · c0_hsteps_nogrp; fwd_call hSweep
        refine ⟨c, F0, F_cur, sL, R, rfl, hlenL, hwL, ?_, ?_⟩
        · simpa [sL, hm1_eq] using hmL_s
        · intro wvec' wstk' wlen' _wu' nb' wsort' m' s' hlen' hbin' _ hw' hm'
          have hlm' : FullLitMarksClear c s' := ⟨hlm.1, hlm.2⟩
          have hnd' : FullArenaVarsNodup s' := fun r hr hng => hndL r hr hng
          have hext' : FullExtScratchOk c s' := ⟨hextL.1, hextL.2⟩
          have hnil' : ∀ l < 2 * s'.core.cur_vars,
              watchLargePairs s'.core.wstk (fullWatchOff s' l) (fullWatchSize s' l) = [] :=
            fun l hl => watchLargePairs_nil_of_all_bin fun i hi => (hbin'.2 l hl i hi).1
          c0_hsteps_nogrp
          exact hExitOv s' m' hlen' hw' hlm' hnd' hext' hnil' rfl rfl rfl rfl rfl rfl rfl rfl rfl
            rfl rfl
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm'
      · exact hm1_eq ▸ hCont (nb, ov, l, ()) scrL mL hlenL hbpL (by simpa [sL] using hmL_s))
    (fun Js_1 hJs1 => by
      c0_hsplit_np_nobound
      · have hl_lt : l.toNat < 2 * s.core.cur_vars := by rw [← hnlits]; exact hc
        c0_hsplit_np_nobound
        · c0_hsteps_nogrp; exact hJs1 () mL rfl
        · have hovF : ov = false := by cases ov <;> simp_all
          subst hovF
          have hlay := hw.watches.layout
          have hk0 : (l <<< 1#64).toNat = 2 * l.toNat := s13_bv64_shl1 l (by omega)
          have hk1 : ((l <<< 1#64) + 1#64).toNat = 2 * l.toNat + 1 :=
            s13_bv64_shl1_add1 l (by omega)
          have h0_lt : (l <<< 1#64).toNat < sL.core.wvec.length := by dsimp only [sL]; omega
          have h1_lt : ((l <<< 1#64) + 1#64).toNat < sL.core.wvec.length := by
            dsimp only [sL]; omega
          have hoff : ((sL.core.wvec[(l <<< 1#64).toNat]'h0_lt).setWidth 64).toNat =
              fullWatchOffCore s.core l.toNat := by
            dsimp only [sL, fullWatchOffCore]
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (by have := (sL.core.wvec[(l <<< 1#64).toNat]'h0_lt).isLt; omega)]
            simp only [hk0]
          have hsz : ((sL.core.wvec[((l <<< 1#64) + 1#64).toNat]'h1_lt).setWidth 64).toNat =
              fullWatchSizeCore s.core l.toNat := by
            dsimp only [sL, fullWatchSizeCore]
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt
                (by have := (sL.core.wvec[((l <<< 1#64) + 1#64).toNat]'h1_lt).isLt; omega)]
            simp only [hk1]
          have hl1 : (l + 1#64).toNat = l.toNat + 1 := by bv_omega
          c0_hsteps_nogrp
          refine wp_join_group (ts := [i64, .bool])
            (fun (nb2, _ov2, ()) m2 => ∃ lm2 scr2, lm2.length = 2 * c.max_vars ∧
              (∀ x < 2 * c.max_vars, lm2[x]?.getD 0#8 = 0#8) ∧
              BinPairsOk c F_cur s nb2.toNat scr2 ∧
              (FullMem c { s with core := { s.core with lit_mark := lm2 },
                                  scratch := { s.scratch with scratch_buf := scr2 } } ⋆ R) m2)
            (fun _ ⟨nb2, ov2, ⟨⟩⟩ m2 ⟨lm2, scr2, hlm2, hclr2, hbp2, hm2⟩ => by
              c0_hsteps_nogrp
              exact hLoop (nb2, ov2, l + 1#64, ()) m2 (by dsimp only; omega)
                ⟨by omega, lm2, scr2, hlm2, hclr2, hbp2, hm2⟩)
            (fun Js_2 hJs2 => by
              c0_hsteps_nogrp; c0_hsplit
              · have hl_v : l.toNat < sL.core.vals.length := by dsimp only [sL]; omega
                c0_hsteps_nogrp
                refine wp_join_group (ts := [i64, .bool, i64])
                  (fun (nbA, ovA, _pA, ()) mA => ∃ lmA scrA, lmA.length = 2 * c.max_vars ∧
                    BinPairsOk c F_cur s nbA.toNat scrA ∧
                    (∀ x < 2 * s.core.cur_vars, lmA[x]? ≠ some 0#8 →
                      S13SliceContainsBin s.core
                        ((sL.core.wvec[(l <<< 1#64).toNat]'h0_lt).setWidth 64).toNat
                        ((sL.core.wvec[((l <<< 1#64) + 1#64).toNat]'h1_lt).setWidth 64).toNat x) ∧
                    (∀ x, 2 * s.core.cur_vars ≤ x → x < 2 * c.max_vars →
                      lmA[x]?.getD 0#8 = 0#8) ∧
                    (FullMem c { s with core := { s.core with lit_mark := lmA },
                                        scratch := { s.scratch with scratch_buf := scrA } } ⋆
                      R) mA)
                  (fun _ ⟨nbA, ovA, _pA, ⟨⟩⟩ mA ⟨lmA, scrA, hlmA, hbpA, hdirtyA, hhiA, hmA⟩ => by
                    let sA : FullState :=
                      { s with scratch := { s.scratch with scratch_buf := scrA } }
                    have hlenA : ({ sA with core := { sA.core with lit_mark := lmA } } :
                        FullState).LengthsOk c :=
                      ⟨{ hlen.core_ok with lit_mark_len := hlmA },
                        { hlen.scratch_ok with scratch_buf_len := hbpA.1 }⟩
                    refine s13_bin_roundtrip_clear_lm_wp (s := sA) (lm0 := lmA) hlenA
                      hw hl_lt hoff hsz hdirtyA hhiA hmA ?_
                    intro lmF mF hlmF hclrF hmF
                    exact hJs2 (nbA, ovA, ()) mF ⟨lmF, scrA, hlmF, hclrF, hbpA, hmF⟩)
                  (fun Ja2 hJa2 =>
                    s13_bin_roundtrip_scan_slice_wp (s := s) (lm0 := lmL) (scr0 := scrL)
                      ⟨{ hlen.core_ok with lit_mark_len := hlmL },
                        { hlen.scratch_ok with scratch_buf_len := hbpL.1 }⟩
                      hw rfl hl_lt hoff hsz hclrL hbpL hmL
                      (fun nb' ov' pfin lm' scr' m' hlm' hbp' hdirty' hhi' hm' =>
                        hJa2 (nb', ov', pfin, ()) m' ⟨lm', scr', hlm', hbp', hdirty', hhi', hm'⟩))
              · c0_hsteps_nogrp; exact hJs2 (nb, false, ()) mL ⟨lmL, scrL, hlmL, hclrL, hbpL, hmL⟩)
      · c0_hsteps_nogrp; exact hJs1 () mL rfl)

private theorem s13_odd_idx {c : FullCfg} {x : BitVec 64}
    (hx : 2 * x.toNat + 1 < c.scratch_cap) :
    ((x <<< 1#64) + 1#64).toNat = 2 * x.toNat + 1 := by
  have := c.hscr; unfold dimacsBound at this
  exact s13_bv64_shl1_add1 x (by omega)

private theorem s13_run_load_ok {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    {nb rs re : Nat} {rl : BitVec 32} {scr : List (BitVec 32)} {x : BitVec 64}
    (h : RunSliceOk c F_cur s nb rs re rl scr) (hre : re ≤ nb)
    (hx1 : rs ≤ x.toNat) (hx2 : x.toNat < re)
    (hbd : ((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat < scr.length) :
    RunPairOk F_cur s.core.cur_vars rl
      (scr[((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat]'hbd) := by
  have h1 : ((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat = 2 * x.toNat + 1 :=
    s13_odd_idx (c := c) (by have := h.1.1; have := h.1.2.1; omega)
  have hbd2 : 2 * x.toNat + 1 < scr.length := by omega
  have heq : scr[((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat]'hbd =
      scr[2 * x.toNat + 1]'hbd2 := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hbd, ← List.getElem?_eq_getElem hbd2, h1]
  rw [heq]; exact runSliceOk_get h hre hx1 hx2 hbd2

private theorem s13_run_set_ok {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    {nb rs re : Nat} {rl v : BitVec 32} {scr : List (BitVec 32)} {x : BitVec 64}
    (h : RunSliceOk c F_cur s nb rs re rl scr) (hre : re ≤ nb)
    (hx1 : rs ≤ x.toNat) (hx2 : x.toNat < re)
    (hv : RunPairOk F_cur s.core.cur_vars rl v) :
    RunSliceOk c F_cur s nb rs re rl
      (scr.set ((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat v) := by
  have h1 : ((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat = 2 * x.toNat + 1 :=
    s13_odd_idx (c := c) (by have := h.1.1; have := h.1.2.1; omega)
  rw [h1]; exact runSliceOk_set_odd h hre hx1 hx2 hv

private theorem s13_odd_bd {c : FullCfg} {scr : List (BitVec 32)} {x : BitVec 64}
    (hlen : scr.length = c.scratch_cap) (hx : 2 * x.toNat + 1 < c.scratch_cap) :
    ((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat < scr.length := by
  rw [show ((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat = 2 * x.toNat + 1
    from s13_odd_idx (c := c) hx, hlen]; exact hx

private theorem s13_even_bd {c : FullCfg} {scr : List (BitVec 32)} {x : BitVec 64}
    (hlen : scr.length = c.scratch_cap) (hx : 2 * x.toNat < c.scratch_cap) :
    (x <<< OfNat.ofNat 1).toNat < scr.length := by
  have := c.hscr; unfold dimacsBound at this
  rw [show (x <<< OfNat.ofNat 1).toNat = 2 * x.toNat from s13_bv64_shl1 x (by omega), hlen]
  exact hx

private theorem s13_bv64_add {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat =
    a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem s13_bv64_add1 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) : (a + 1#64).toNat =
    a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem s13_bv64_sub {a b : BitVec 64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat -
    b.toNat := by
  rw [BitVec.toNat_sub]; have := a.isLt; have := b.isLt; omega

private theorem s13_bv64_sub1 {a : BitVec 64} (h : 1 ≤ a.toNat) : (a - 1#64).toNat = a.toNat - 1 :=
    by
  rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]; have := a.isLt; omega

private theorem s13_bv64_shr1 (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  rw [show x >>> 1#64 = x >>> (1 : Nat) from rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem s13_odd_bd_st {c : FullCfg} {s : FullState} {scr : List (BitVec 32)} {x : BitVec 64}
    (hlen : scr.length = c.scratch_cap) (hx : 2 * x.toNat + 1 < c.scratch_cap) :
    ((x <<< OfNat.ofNat 1) + (1 : BitVec 64)).toNat <
      ({ s with scratch := { s.scratch with scratch_buf := scr } }).scratch.scratch_buf.length :=
        s13_odd_bd hlen hx

private theorem s13_even_bd_st {c : FullCfg} {s : FullState} {scr : List (BitVec 32)}
    {x : BitVec 64} (hlen : scr.length = c.scratch_cap) (hx : 2 * x.toNat < c.scratch_cap) :
    (x <<< OfNat.ofNat 1).toNat <
      ({ s with scratch := { s.scratch with scratch_buf := scr } }).scratch.scratch_buf.length :=
        s13_even_bd hlen hx

private theorem s13_arenaPermEq_of_eq {k k' : FullCoreState}
    (har : k'.arena = k.arena) (hal : k'.arena_len = k.arena_len) : FullArenaPermEq k k' :=
  ⟨hal, by unfold fullArenaClauseRefsCore; rw [har, hal], fun _ _ =>
    ⟨by simp only [fullArenaClauseSizeCore, har], by
        simp only [fullArenaClauseGarbCore, fullArenaHdrCore, har],
     by simp only [fullArenaClauseLitsCore, fullArenaClauseSizeCore, har]; exact List.Perm.refl _⟩⟩

/-- Parametric `Func.wp` proof for `kissat_forward_dense_roundtrip`. -/
theorem kissat_forward_dense_roundtrip_wp (Γ : Env)
    (hFlushLarge : Γ.Has "kissat_forward_flush_large" fullFwdFlushLargeM7Spec)
    (hSweepBins : Γ.Has "kissat_flush_binary_watches" fullSweepBinsSpec)
    (hPush : Γ.Has "kissat_push_watch" fullWatchPushSpec) :
    ∀ a m Q X, fullDenseBinRoundtripFidSpec a m Q X →
      Func.wp Γ kissat_forward_dense_roundtrip_body a m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X hspec
  obtain ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hlm, hnd, hext, hm, hQ⟩ :=
    fullDenseBinRoundtripFidSpec_elim hspec
  unfold Func.wp kissat_forward_dense_roundtrip_body
  c0_hsteps_nogrp; c0_hsplit
  · have hcv0 : s.core.cur_vars = 0 := by
      have h1 := hlen.core_ok.cur_vars_le; have h2 := c.hmaxv; unfold dimacsBound at h2
      have hc0 : (BitVec.ofNat 64 s.core.cur_vars <<< (1 : Nat)).toNat = 0 :=
        congrArg BitVec.toNat hc
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)] at hc0; omega
    c0_hsteps_nogrp
    exact hQ s m hlen hw hlm hnd hext (fun l hl => absurd hl (by omega))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (s13_arenaPermEq_of_eq rfl rfl) rfl rfl rfl rfl hm
  · c0_hsteps_nogrp; fwd_call hFlushLarge
    refine fullFwdFlushLargeM7Spec_intro rfl hlen hw hlm hnd hext hm ?_
    intro s1 m1 hlen1 hw1 hlm1 hnd1 hext1 hnil1 hcv1 hcl1 hdm1 har1 hal1 hval1 hlvl1 hfl1 hfu1
      _hoom1 hinc1 hdc1 hdv1 _hnb1 hft1 hfd1 hte1 hpr1 hprb1 hll1 hex1 hwv1 hwb1 _ _ _ _ _ _ _ hm1
    have hret1 : ∀ s' m',
        s'.LengthsOk c → FullWitnessInv c F0 F_cur s'.core →
        FullLitMarksClear c s' → FullArenaVarsNodup s' → FullExtScratchOk c s' →
        (∀ l < 2 * s'.core.cur_vars,
          watchLargePairs s'.core.wstk (fullWatchOff s' l) (fullWatchSize s' l) = []) →
        s'.core.cur_vars = s1.core.cur_vars → s'.core.cur_level = s1.core.cur_level →
        s'.core.dense_mode = s1.core.dense_mode →
        s'.core.arena = s1.core.arena → s'.core.arena_len = s1.core.arena_len →
        s'.core.vals = s1.core.vals → s'.core.lvl = s1.core.lvl →
        s'.core.flags = s1.core.flags → s'.core.fuel = s1.core.fuel →
        s'.core.inconsistent = s1.core.inconsistent → s'.core.d_cur = s1.core.d_cur →
        s'.core.d_val = s1.core.d_val → s'.core.frame_trail = s1.core.frame_trail →
        s'.core.frame_dec = s1.core.frame_dec → s'.core.trail_end = s1.core.trail_end →
        s'.core.propagated = s1.core.propagated →
        s'.scratch.extend_len = s1.scratch.extend_len →
        s'.scratch.walk_vals = s1.scratch.walk_vals →
        s'.scratch.walk_best = s1.scratch.walk_best →
        s'.scratch.last_learned = s1.scratch.last_learned →
        s'.core.probing = s1.core.probing →
        (FullMem c s' ⋆ R) m' → Q () m' := by
      intro s' m' a1 a2 a3 a4 a5 hnil' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
        c1 c2 c3 c4 b17 hm'
      exact hQ s' m' a1 a2 a3 a4 a5 hnil' (b1.trans hcv1) (b2.trans hcl1) (b3.trans hdm1)
        (b4.trans har1) (b5.trans hal1) (b6.trans hval1) (b7.trans hlvl1) (b8.trans hfl1)
        (b9.trans hfu1) (b10.trans hinc1) (b11.trans hdc1) (b12.trans hdv1)
        (b13.trans hft1) (b14.trans hfd1) (b15.trans hte1) (b16.trans hpr1)
        (b17.trans hprb1) (s13_arenaPermEq_of_eq (b4.trans har1) (b5.trans hal1))
        (c1.trans hex1) (c2.trans hwv1) (c3.trans hwb1) (c4.trans hll1) hm'
    c0_hsplit_np_nobound
    · c0_hsteps_nogrp
      exact hret1 s1 m1 hlen1 hw1 hlm1 hnd1 hext1 hnil1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1
    · c0_hsplit_np_nobound
      · c0_hsteps_nogrp
        exact hret1 s1 m1 hlen1 hw1 hlm1 hnd1 hext1 hnil1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1
      · have hwcap : 0 < c.wcap := by
          have := Nat.eq_zero_or_pos c.wcap
          rcases this with hz | hpos
          · exfalso; apply hc; rw [hz]; rfl
          · exact hpos
        have hcv_bd : 2 * s1.core.cur_vars < 2 ^ 30 := by
          have := hlen1.core_ok.cur_vars_le; have := c.hmaxv; unfold dimacsBound at this; omega
        c0_hsteps_nogrp
        simp only [show BitVec.ofNat 64 s.core.cur_vars = BitVec.ofNat 64 s1.core.cur_vars
          from by rw [hcv1]]
        refine s13_bin_roundtrip_collect_wp (X := X) (contE := _)
          hSweepBins hlen1 hw1 hlm1 hnd1 hext1 hm1
          (fun sE mE a1 a2 a3 a4 a5 hnilE b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
              b17 c1 c2 c3 c4 hmE =>
            hret1 sE mE a1 a2 a3 a4 a5 hnilE b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
              c1 c2 c3 c4 b17 hmE)
          ?_
        intro ⟨nb, _ov, _l, ⟨⟩⟩ scr0 m0 _ hlen0 hbp0 hm0
        have hsc_cap := c.hscr; unfold dimacsBound at hsc_cap
        have hnb2 : 2 * nb.toNat ≤ c.scratch_cap := hbp0.2.1
        have h1_64 : (1 : BitVec 64).toNat = 1 := rfl
        have h0_64 : (0 : BitVec 64).toNat = 0 := rfl
        refine wp_loop_inv (ts := [i64])
          (fun (rs, ()) mR => rs.toNat ≤ nb.toNat ∧ ∃ scrR,
            BinPairsOk c F_cur s1 nb.toNat scrR ∧
            (FullMem c { s1 with scratch := { s1.scratch with scratch_buf := scrR } } ⋆ R) mR)
          (fun (rs, ()) _ => nb.toNat - rs.toNat)
          (fun Js hLoopR => by
            c0_hsteps_nogrp
            exact hLoopR (0#64, ()) m0 ⟨Nat.zero_le _, scr0, hbp0, hm0⟩)
          (fun Js ⟨rs, ⟨⟩⟩ mR ⟨hrs_le, scrR, hbpR, hmR⟩ hLoopR => ?_)
        c0_hsplit
        · have hrs_lt : rs.toNat < nb.toNat := hc
          have hrs_bd := s13_even_bd_st (s := s1) hbpR.1 (x := rs) (by omega)
          let rl := scrR[(rs <<< OfNat.ofNat 1).toNat]'hrs_bd
          have hrl_at_rs : scrR[2 * rs.toNat]? = some rl := by
            have hsh : (rs <<< OfNat.ofNat 1).toNat = 2 * rs.toNat := s13_bv64_shl1 rs (by omega)
            rw [← hsh, List.getElem?_eq_getElem hrs_bd]
          have hrs1 : (rs + 1#64).toNat = rs.toNat + 1 := s13_bv64_add1 (by omega)
          c0_hsteps_nogrp
          refine wp_loop_inv (ts := [i64])
            (fun (re, ()) mE => mR = mE ∧ rs.toNat < re.toNat ∧ re.toNat ≤ nb.toNat ∧
              RunSliceOk c F_cur s1 nb.toNat rs.toNat re.toNat rl scrR)
            (fun (re, ()) _ => nb.toNat - re.toNat)
            (fun Js1 hLoopE => by
              c0_hsteps_nogrp
              refine hLoopE (rs + 1#64, ()) mR ⟨rfl, by omega, by omega, hbpR, fun k hk1 hk2 => ?_⟩
              have hkr : k = rs.toNat := by omega
              subst hkr; exact hrl_at_rs)
            (fun Js1 ⟨re, ⟨⟩⟩ mE ⟨hmE, hre_gt, hre_le, hrunE⟩ hLoopE => ?_)
          subst hmE
          refine wp_join_group (ts := []) (fun () mJ => mR = mJ)
            (fun _ ⟨⟩ mJ hmJ => by
              subst hmJ
              let rn := re - rs
              have hrn : rn.toNat = re.toNat - rs.toNat := s13_bv64_sub (by omega)
              c0_hsteps_nogrp
              refine wp_join_group (ts := [])
                (fun () mS => ∃ scrS, BinPairsOk c F_cur s1 nb.toNat scrS ∧
                  (FullMem c { s1 with scratch := { s1.scratch with scratch_buf := scrS } } ⋆ R) mS)
                (fun _ ⟨⟩ mS ⟨scrS, hbpS, hmS⟩ => by
                  c0_hsteps_nogrp
                  exact hLoopR (re, ()) mS (by dsimp only; omega) ⟨hre_le, scrS, hbpS, hmS⟩)
                (fun JsRn hJsRn => ?_)
              c0_hsplit
              · have hrn1 : 1 < rn.toNat := by
                  have h1 : (1 : BitVec 64).toNat < rn.toNat := hc; omega
                refine wp_join_group (ts := [])
                  (fun () mS => ∃ scrS, BinPairsOk c F_cur s1 nb.toNat scrS ∧
                    (FullMem c { s1 with scratch := { s1.scratch with scratch_buf := scrS } } ⋆
                      R) mS)
                  (fun _ ⟨⟩ mS ⟨scrS, hbpS, hmS⟩ => by
                    c0_hsteps_nogrp; exact hJsRn () mS ⟨scrS, hbpS, hmS⟩)
                  (fun JsAlgo hJsAlgo => ?_)
                c0_hsplit
                · -- Insertion sort (`rn < 32`)
                  refine wp_loop_inv (ts := [i64])
                    (fun (ii, ()) mI => 1 ≤ ii.toNat ∧ ii.toNat ≤ rn.toNat ∧ ∃ scrI,
                      RunSliceOk c F_cur s1 nb.toNat rs.toNat re.toNat rl scrI ∧
                      (FullMem c { s1 with scratch := { s1.scratch with scratch_buf := scrI } } ⋆
                        R) mI)
                    (fun (ii, ()) _ => rn.toNat - ii.toNat)
                    (fun Jii hLoopI => by
                      c0_hsteps_nogrp
                      exact hLoopI (1#64, ()) mR
                        ⟨by decide, by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
                          scrR, hrunE, hmR⟩)
                    (fun Jii ⟨ii, ⟨⟩⟩ mI ⟨hii_ge, hii_le, scrI, hrunI, hmI⟩ hLoopI => ?_)
                  c0_hsplit
                  · have hii_lt : ii.toNat < rn.toNat := hc
                    have hrsi : (rs + ii).toNat = rs.toNat + ii.toNat := s13_bv64_add (by omega)
                    have hkey_bd := s13_odd_bd_st (s := s1) hrunI.1.1 (x := rs + ii) (by omega)
                    have hkey_ok := s13_run_load_ok hrunI hre_le (by omega) (by omega) hkey_bd
                    have hii1 : (ii + 1#64).toNat = ii.toNat + 1 := s13_bv64_add1 (by omega)
                    c0_hsteps_nogrp
                    refine wp_loop_inv (ts := [i64])
                      (fun (jj, ()) mJ2 => jj.toNat ≤ ii.toNat ∧ ∃ scrJ,
                        RunSliceOk c F_cur s1 nb.toNat rs.toNat re.toNat rl scrJ ∧
                        (FullMem c { s1 with scratch := { s1.scratch with scratch_buf := scrJ } } ⋆
                          R) mJ2)
                      (fun (jj, ()) _ => jj.toNat)
                      (fun Jjj hLoopJ => by
                        c0_hsteps_nogrp
                        exact hLoopJ (ii, ()) mI ⟨Nat.le_refl _, scrI, hrunI, hmI⟩)
                      (fun Jjj ⟨jj, ⟨⟩⟩ mJ2 ⟨hjj_le, scrJ, hrunJ, hmJ2⟩ hLoopJ => ?_)
                    refine wp_join_group (ts := [])
                      (fun () mE2 => ∃ scrE2,
                        RunSliceOk c F_cur s1 nb.toNat rs.toNat re.toNat rl scrE2 ∧
                        (FullMem c { s1 with scratch := { s1.scratch with scratch_buf := scrE2 } } ⋆
                          R) mE2)
                      (fun _ ⟨⟩ mE2 ⟨scrE2, hrunE2, hmE2⟩ => by
                        have hrsj : (rs + jj).toNat = rs.toNat + jj.toNat :=
                          s13_bv64_add (by omega)
                        have hst_bd :=
                          s13_odd_bd_st (s := s1) hrunE2.1.1 (x := rs + jj) (by omega)
                        c0_hsteps_nogrp
                        exact hLoopI (ii + 1#64, ()) _ (by dsimp only; omega)
                          ⟨by omega, by omega, _,
                            s13_run_set_ok (x := rs + jj) hrunE2 hre_le (by omega) (by omega)
                              hkey_ok,
                            by assumption⟩)
                      (fun JjjExit hJjjExit => ?_)
                    c0_hsplit
                    · have hjj_pos : 0 < jj.toNat := by
                        have h0 : (0 : BitVec 64).toNat < jj.toNat := hc; omega
                      have hrsj : (rs + jj).toNat = rs.toNat + jj.toNat := s13_bv64_add (by omega)
                      have hrsj1 : (rs + jj - 1#64).toNat = rs.toNat + jj.toNat - 1 := by
                        rw [s13_bv64_sub1 (by omega), hrsj]
                      have hprev_bd :=
                        s13_odd_bd_st (s := s1) hrunJ.1.1 (x := rs + jj - 1#64) (by omega)
                      have hcur_bd :=
                        s13_odd_bd_st (s := s1) hrunJ.1.1 (x := rs + jj) (by omega)
                      c0_hsteps_nogrp; c0_hsplit
                      · have hprev_ok :=
                          s13_run_load_ok hrunJ hre_le (by omega) (by omega) hprev_bd
                        have hjjm1 : (jj - 1#64).toNat = jj.toNat - 1 := s13_bv64_sub1 (by omega)
                        c0_hsteps_nogrp
                        exact hLoopJ (jj - 1#64, ()) _ (by dsimp only; omega)
                          ⟨by omega, _,
                            s13_run_set_ok (x := rs + jj) hrunJ hre_le (by omega) (by omega)
                              hprev_ok,
                            by assumption⟩
                      · c0_hsteps_nogrp; exact hJjjExit () mJ2 ⟨scrJ, hrunJ, hmJ2⟩
                    · c0_hsteps_nogrp; exact hJjjExit () mJ2 ⟨scrJ, hrunJ, hmJ2⟩
                  · c0_hsteps_nogrp; exact hJsAlgo () mI ⟨scrI, hrunI.1, hmI⟩
                · -- Heapsort (`rn ≥ 32`)
                  c0_hsteps_nogrp
                  refine wp_loop_inv (ts := [i64, i64])
                    (fun (ii, he, ()) mH => ii.toNat ≤ he.toNat ∧ 1 ≤ he.toNat ∧
                      he.toNat ≤ rn.toNat ∧ ∃ scrH,
                      RunSliceOk c F_cur s1 nb.toNat rs.toNat re.toNat rl scrH ∧
                      (FullMem c { s1 with scratch := { s1.scratch with scratch_buf := scrH } } ⋆
                        R) mH)
                    (fun (ii, he, ()) _ => ii.toNat + he.toNat)
                    (fun Jh hLoopH => by
                      c0_hsteps_nogrp
                      have hshr := s13_bv64_shr1 rn
                      exact hLoopH (rn >>> 1#64, rn, ()) mR
                        ⟨by omega, by omega, Nat.le_refl _, scrR, hrunE, hmR⟩)
                    (fun Jh ⟨ii, he, ⟨⟩⟩ mH ⟨hii_he, hhe_ge, hhe_le, scrH, hrunH, hmH⟩ hLoopH => ?_)
                  c0_hsplit
                  · have hhe_gt1 : 1 < he.toNat := by
                      have h1 : (1 : BitVec 64).toNat < he.toNat := hc; omega
                    refine wp_join_group (ts := [i64, i64, i64])
                      (fun (ii', he', root0, ()) mS0 => ii'.toNat ≤ he'.toNat ∧ 1 ≤ he'.toNat ∧
                        he'.toNat ≤ rn.toNat ∧ root0.toNat < he'.toNat ∧
                        ii'.toNat + he'.toNat < ii.toNat + he.toNat ∧ ∃ scrS0,
                        RunSliceOk c F_cur s1 nb.toNat rs.toNat re.toNat rl scrS0 ∧
                        (FullMem c { s1 with scratch := { s1.scratch with scratch_buf := scrS0 } } ⋆
                          R) mS0)
                      (fun _ ⟨ii', he', root0, ⟨⟩⟩ mS0
                          ⟨hii'_he', hhe'_ge, hhe'_le, hrt0_lt, hdec, scrS0, hrunS0, hmS0⟩ => by
                        refine wp_join_group (ts := [i64])
                          (fun _ mSF => ∃ scrSF,
                            RunSliceOk c F_cur s1 nb.toNat rs.toNat re.toNat rl scrSF ∧
                            (FullMem c { s1 with scratch :=
                              { s1.scratch with scratch_buf := scrSF } } ⋆ R) mSF)
                          (fun _ _ mSF ⟨scrSF, hrunSF, hmSF⟩ => by
                            c0_hsteps_nogrp
                            exact hLoopH (ii', he', ()) mSF (by dsimp only; omega)
                              ⟨hii'_he', hhe'_ge, hhe'_le, scrSF, hrunSF, hmSF⟩)
                          (fun JsdBrk hJsdBrk => ?_)
                        refine wp_loop_inv (ts := [i64])
                          (fun (root, ()) mSD => root.toNat < he'.toNat ∧ ∃ scrSD,
                            RunSliceOk c F_cur s1 nb.toNat rs.toNat re.toNat rl scrSD ∧
                            (FullMem c { s1 with scratch :=
                              { s1.scratch with scratch_buf := scrSD } } ⋆ R) mSD)
                          (fun (root, ()) _ => he'.toNat - root.toNat)
                          (fun Jsd hLoopSD => by
                            c0_hsteps_nogrp
                            exact hLoopSD (root0, ()) mS0 ⟨hrt0_lt, scrS0, hrunS0, hmS0⟩)
                          (fun Jsd ⟨root, ⟨⟩⟩ mSD ⟨hrt_lt, scrSD, hrunSD, hmSD⟩ hLoopSD => ?_)
                        have hch0 : ((root <<< 1#64) + 1#64).toNat = 2 * root.toNat + 1 :=
                          s13_bv64_shl1_add1 root (by omega)
                        c0_hsplit
                        · have hch0_lt : 2 * root.toNat + 1 < he'.toNat := by
                            simp only [h1_64, Nat.mod_eq_of_lt
                              (by omega : 2 * root.toNat + 1 < 2 ^ 64)] at hc; exact hc
                          let ch0 := (root <<< 1#64) + 1#64
                          have hrsch0 : (rs + ch0).toNat = rs.toNat + (2 * root.toNat + 1) := by
                            dsimp only [ch0]; rw [s13_bv64_add (by omega), hch0]
                          have hcv2_bd :=
                            s13_odd_bd_st (s := s1) hrunSD.1.1 (x := rs + ch0) (by omega)
                          have hcv2_ok :=
                            s13_run_load_ok hrunSD hre_le (by omega) (by omega) hcv2_bd
                          c0_hsteps_nogrp
                          refine wp_join_group (ts := [i64, i32])
                            (fun (ch, cv2, ()) mCh => mSD = mCh ∧ root.toNat < ch.toNat ∧
                              ch.toNat < he'.toNat ∧ RunPairOk F_cur s1.core.cur_vars rl cv2)
                            (fun _ ⟨ch, cv2, ⟨⟩⟩ mCh ⟨hmCh, hch_gt, hch_lt, hcv2_p⟩ => by
                              subst hmCh
                              have hrsrt : (rs + root).toNat = rs.toNat + root.toNat :=
                                s13_bv64_add (by omega)
                              have hrsch : (rs + ch).toNat = rs.toNat + ch.toNat :=
                                s13_bv64_add (by omega)
                              have hrv_bd :=
                                s13_odd_bd_st (s := s1) hrunSD.1.1 (x := rs + root) (by omega)
                              have hrv_ok :=
                                s13_run_load_ok hrunSD hre_le (by omega) (by omega) hrv_bd
                              have hrun1 :=
                                s13_run_set_ok (x := rs + root) hrunSD hre_le (by omega) (by omega)
                                  hcv2_p
                              have hch_bd :=
                                s13_odd_bd_st (s := s1) hrun1.1.1 (x := rs + ch) (by omega)
                              c0_hsteps_nogrp; c0_hsplit
                              · c0_hsteps_nogrp
                                exact hLoopSD (ch, ()) _ (by dsimp only; omega)
                                  ⟨hch_lt, _,
                                    s13_run_set_ok (x := rs + ch) hrun1 hre_le (by omega) (by omega)
                                      hrv_ok,
                                    by assumption⟩
                              · c0_hsteps_nogrp; exact hJsdBrk (root, ()) mSD ⟨scrSD, hrunSD, hmSD⟩)
                            (fun Jch hJch => ?_)
                          c0_hsplit
                          · have hch1 : (ch0 + 1#64).toNat = 2 * root.toNat + 2 := by
                              dsimp only [ch0]; rw [s13_bv64_add1 (by omega), hch0]
                            have hch1_lt : 2 * root.toNat + 2 < he'.toNat := by
                              simp only [h1_64, Nat.mod_eq_of_lt
                                (by omega : 2 * root.toNat + 1 + 1 < 2 ^ 64)] at hc; omega
                            have hrsch1 : (rs + ch0 + 1#64).toNat =
                                rs.toNat + (2 * root.toNat + 2) := by
                              rw [s13_bv64_add1 (by omega), hrsch0]; omega
                            have hcv3_bd :=
                              s13_odd_bd_st (s := s1) hrunSD.1.1 (x := rs + ch0 + 1#64) (by omega)
                            have hcv3_ok :=
                              s13_run_load_ok hrunSD hre_le (by omega) (by omega) hcv3_bd
                            c0_hsteps_nogrp
                            refine wp_join_group (ts := [i64, i32])
                              (fun (ch, cv2, ()) mCh2 => mSD = mCh2 ∧ root.toNat < ch.toNat ∧
                                ch.toNat < he'.toNat ∧ RunPairOk F_cur s1.core.cur_vars rl cv2)
                              (fun _ ⟨ch, cv2, ⟨⟩⟩ mCh2 h => by
                                c0_hsteps_nogrp; exact hJch (ch, cv2, ()) mCh2 h)
                              (fun Jch2 hJch2 => ?_)
                            c0_hsplit
                            · c0_hsteps_nogrp
                              exact hJch2 (ch0 + 1#64, _, ()) mSD
                                ⟨rfl, by omega, by omega, hcv3_ok⟩
                            · c0_hsteps_nogrp
                              exact hJch2 (ch0, _, ()) mSD
                                ⟨rfl, by dsimp only [ch0]; omega, by dsimp only [ch0]; omega,
                                  hcv2_ok⟩
                          · c0_hsteps_nogrp
                            exact hJch (ch0, _, ()) mSD
                              ⟨rfl, by dsimp only [ch0]; omega, by dsimp only [ch0]; omega, hcv2_ok⟩
                        · c0_hsteps_nogrp; exact hJsdBrk (root, ()) mSD ⟨scrSD, hrunSD, hmSD⟩)
                      (fun JsInit hJsInit => ?_)
                    c0_hsplit
                    · have hii_pos : 0 < ii.toNat := by
                        have h0 : (0 : BitVec 64).toNat < ii.toNat := hc; omega
                      have hiim1 : (ii - 1#64).toNat = ii.toNat - 1 := s13_bv64_sub1 (by omega)
                      c0_hsteps_nogrp
                      exact hJsInit (ii - 1#64, he, ii - 1#64, ()) mH
                        ⟨by omega, hhe_ge, hhe_le, by omega, by omega, scrH, hrunH, hmH⟩
                    · have hii_z : ii.toNat = 0 := by
                        have h0 : ¬ (0 : BitVec 64).toNat < ii.toNat := hc; omega
                      have hhem1 : (he - 1#64).toNat = he.toNat - 1 := s13_bv64_sub1 (by omega)
                      have hrshe : (rs + (he - 1#64)).toNat = rs.toNat + (he.toNat - 1) := by
                        rw [s13_bv64_add (by omega), hhem1]
                      have htv_bd := s13_odd_bd_st (s := s1) hrunH.1.1 (x := rs) (by omega)
                      have hhe_bd :=
                        s13_odd_bd_st (s := s1) hrunH.1.1 (x := rs + (he - 1#64)) (by omega)
                      have htv_ok := s13_run_load_ok hrunH hre_le (by omega) (by omega) htv_bd
                      have hhv_ok := s13_run_load_ok hrunH hre_le (by omega) (by omega) hhe_bd
                      have hrun1 :=
                        s13_run_set_ok (x := rs) hrunH hre_le (by omega) (by omega) hhv_ok
                      have hhe_bd2 :=
                        s13_odd_bd_st (s := s1) hrun1.1.1 (x := rs + (he - 1#64)) (by omega)
                      c0_hsteps_nogrp
                      exact hJsInit (ii, he - 1#64, 0#64, ()) _
                        ⟨by omega, by omega, by omega,
                          by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega,
                          by omega, _,
                          s13_run_set_ok (x := rs + (he - 1#64)) hrun1 hre_le (by omega) (by omega)
                            htv_ok,
                          by assumption⟩
                  · c0_hsteps_nogrp; exact hJsAlgo () mH ⟨scrH, hrunH.1, hmH⟩
              · c0_hsteps_nogrp; exact hJsRn () mR ⟨scrR, hbpR, hmR⟩)
            (fun Js2 hJs2 => ?_)
          c0_hsplit
          · have hre_lt : re.toNat < nb.toNat := hc
            have hre_bd := s13_even_bd_st (s := s1) hbpR.1 (x := re) (by omega)
            have hre1 : (re + 1#64).toNat = re.toNat + 1 := s13_bv64_add1 (by omega)
            c0_hsteps_nogrp; c0_hsplit
            · have hre_eq : scrR[2 * re.toNat]? = some rl := by
                have hsh : (re <<< OfNat.ofNat 1).toNat = 2 * re.toNat :=
                  s13_bv64_shl1 re (by omega)
                rw [← hsh, List.getElem?_eq_getElem hre_bd]; exact congrArg some hc
              c0_hsteps_nogrp
              refine hLoopE (re + 1#64, ()) mR (by dsimp only; omega)
                ⟨rfl, by omega, by omega, hbpR, fun k hk1 hk2 => ?_⟩
              by_cases hke : k = re.toNat
              · subst hke; exact hre_eq
              · exact hrunE.2 k hk1 (by omega)
            · c0_hsteps_nogrp; exact hJs2 () mR rfl
          · c0_hsteps_nogrp; exact hJs2 () mR rfl
        · have hlenR : ({ s1 with scratch := { s1.scratch with scratch_buf := scrR } } :
              FullState).LengthsOk c :=
            ⟨hlen1.core_ok, { hlen1.scratch_ok with scratch_buf_len := hbpR.1 }⟩
          have hlm' : FullLitMarksClear c { s1 with scratch :=
              { s1.scratch with scratch_buf := scrR } } := ⟨hlm1.1, hlm1.2⟩
          have hnd' : FullArenaVarsNodup { s1 with scratch :=
              { s1.scratch with scratch_buf := scrR } } := by
            simpa [FullArenaVarsNodup, fullArenaClauseRefs, fullArenaClauseRefsCore,
              fullArenaClauseGarb, fullArenaClauseGarbCore, fullArenaClauseLits,
              fullArenaClauseLitsCore, fullArenaClauseSizeCore] using hnd1
          have hext' : FullExtScratchOk c { s1 with scratch :=
              { s1.scratch with scratch_buf := scrR } } :=
            FullExtScratchOk.of_pres hext1 ⟨rfl, rfl⟩ fun r hr => hr
          exact s13_bin_roundtrip_emit_wp
            (s := { s1 with scratch := { s1.scratch with scratch_buf := scrR } })
            hPush hlenR hw1 hlm' hnd' hext' hwcap hcv_bd ⟨hbpR.1, hbpR.2.1, hbpR.2.2⟩ hmR
            (fun sF mF a1 a2 a3 a4 a5 hnilF b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
                b17 c1 c2 c3 c4 hmF =>
              hret1 sF mF a1 a2 a3 a4 a5 hnilF b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                b16
                c1 c2 c3 c4 b17 hmF)

end LeanQbe.T.Examples.Kissat.Proof.Forward
