/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsBinHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Push-Pair and Watch-Scan Helpers for `kissat_binary_on_the_fly_strengthen`
(`Proofs.Deduce.OtfsBinPushHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

@[expose] public noncomputable def otfsBin_push_bin_pair_expr (hp : BitVec 64) (f0 f1 b0 b1
    : BitVec 32)
    (Jw : Cont []) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[]])
    (fun _ =>
      Blocks.cons
        (fun _ =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 760, ())) fun p =>
          Expr.store (Arg.imm (t := i64) 1) (Arg.var p.fst) (Expr.ret (Arg.imm false, ())))
        Blocks.nil)
    fun Js =>
    Expr.call (rs := [.bool]) (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
      "kissat_push_watch" (Arg.var hp, Arg.var f0, Arg.var b0, Arg.imm 0, Arg.imm 1, ())
      fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.call (rs := [.bool]) (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
          "kissat_push_watch"
          (Arg.var hp, Arg.var f1, Arg.var b1, Arg.imm 0, Arg.imm 1, ()) fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 504, ())) fun p =>
             Expr.load i64 (Arg.var p.fst) fun ld =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 504, ())) fun p_1 =>
             Expr.store (Arg.var p.fst) (Arg.var p_1.fst) (Expr.jump Jw ()))
            (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ())

public theorem otfsBin_push_bin_pair_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {hp wl_d wu_d : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wv_d ws_d wso_d : List (BitVec 32)} {R : Mem 64 → Prop} {ml_d : Mem 64}
    {f0 f1 cref : BitVec 32} {Jw : Cont []}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hok : OtfsBinOk h vs) (hiu_cut : idx_u < cut)
    (hf0_lt : f0.toNat < 2 * h.cur_vars.toNat) (hf1_lt : f1.toNat < 2 * h.cur_vars.toNat)
    (hf0_31 : f0.toNat < 2 ^ 31 - 1) (hf1_31 : f1.toNat < 2 ^ 31 - 1)
    (hent_f : (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat]))
    (hwl_d : wl_d.toNat ≤ h.wcap.toNat)
    (hwv_d : wv_d.length = 4 * h.max_vars.toNat)
    (hws_d : ws_d.length = h.wcap.toNat)
    (hwso_d : wso_d.length = 2 * h.max_vars.toNat)
    (hw_d : DeduceCutCoreInvW F0 F_cur cut ((h.set_wlen wl_d).set_wusable wu_d)
      { vs with watch_vec := wv_d, watch_stk := ws_d, wsort := wso_d })
    (hlp_d : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 ((h.set_wlen wl_d).set_wusable wu_d)
        { vs with watch_vec := wv_d, watch_stk := ws_d, wsort := wso_d })
    (hm_d :
      let h_d := (h.set_wlen wl_d).set_wusable wu_d
      let vs_d := { vs with watch_vec := wv_d, watch_stk := ws_d, wsort := wso_d }
      (Eq (h_d.At hp) ⋆ ArrSet h_d otfsBinArrs vs_d ⋆ R) ml_d)
    (hJw : ∀ xs ml,
      (∃ (wl2 wu2 nb2 : BitVec 64) (wv2 ws2 wso2 : List (BitVec 32)),
        let h2 := ((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2
        let vs2 := { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
        wl2.toNat ≤ h.wcap.toNat ∧ wv2.length = 4 * h.max_vars.toNat ∧
        ws2.length = h.wcap.toNat ∧ wso2.length = 2 * h.max_vars.toNat ∧
        DeduceCutCoreInvW F0 F_cur cut h2 vs2 ∧
        (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h2 vs2) ∧
        (Eq (h2.At hp) ⋆ ArrSet h2 otfsBinArrs vs2 ⋆ R) ml) →
      Jw xs ml)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (arena' wvec' wstk' wsort' : List (BitVec 32))
      (m'' : Mem 64),
      let vs' := { vs with arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort' }
      OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
      (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m'' → Q (ok, ()) m'') :
    wp Γ Q X
      (otfsBin_push_bin_pair_expr hp f0 f1
        ((f1 &&& pwLitMask) ||| pwBinFlag) ((f0 &&& pwLitMask) ||| pwBinFlag) Jw) ml_d := by
  have hmv := hok.max_vars_lt; have hwc := hok.wcap_lt; have hcv_le := hok.cur_vars_le
  have hb0_p := otfsBin_binMask_props (l := f1) hf1_31
  have hb1_p := otfsBin_binMask_props (l := f0) hf0_31
  let b0 := (f1 &&& pwLitMask) ||| pwBinFlag
  let b1 := (f0 &&& pwLitMask) ||| pwBinFlag
  have hent_sym : (cnfOfClauses F_cur).EntailsClause (cnfClause [f1.toNat, f0.toNat]) :=
    entails_of_mem_or_false hent_f fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      exact Or.inl (by rcases hl with rfl | rfl <;> simp)
  let h_d := (h.set_wlen wl_d).set_wusable wu_d
  let vs_d := { vs with watch_vec := wv_d, watch_stk := ws_d, wsort := wso_d }
  dsimp only at hm_d
  rw [otfsBin_carve_defrag] at hm_d
  dsimp only [otfsBin_push_bin_pair_expr]
  refine wp_join_group (ts := []) (fun () ml_o =>
    ∃ (wl_o wu_o : BitVec 64) (wv_o ws_o wso_o : List (BitVec 32)),
      let h_o := (h.set_wlen wl_o).set_wusable wu_o
      let vs_o := { vs with watch_vec := wv_o, watch_stk := ws_o, wsort := wso_o }
      wl_o.toNat ≤ h.wcap.toNat ∧ wv_o.length = 4 * h.max_vars.toNat ∧
      ws_o.length = h.wcap.toNat ∧ wso_o.length = 2 * h.max_vars.toNat ∧
      DeduceCutCoreInvW F0 F_cur cut h_o vs_o ∧
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h_o vs_o) ∧
      (Eq (h_o.At hp) ⋆ ArrSet h_o otfsBinArrs vs_o ⋆ R) ml_o)
    (fun _ ⟨⟩ ml_o ⟨wl_o, wu_o, wv_o, ws_o, wso_o, hwl_o, hwv_o, hws_o, hwso_o, hw_o, hlp_o,
        hm_o⟩ => by
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine otfsBin_oom_exit hiu_cut hwl_o hwv_o hws_o hwso_o hok hw_o hlp_o ?_ hQ
          have hset_eq : ArrSet (((h.set_wlen wl_o).set_wusable wu_o).set_oom 1#64) otfsBinArrs
              { vs with watch_vec := wv_o, watch_stk := ws_o, wsort := wso_o } =
              ArrSet ((h.set_wlen wl_o).set_wusable wu_o) otfsBinArrs
                { vs with watch_vec := wv_o, watch_stk := ws_o, wsort := wso_o } := by
            cases h; rfl
          rw [hset_eq]
          framecalc) ?_
  intro J_oom hJoom
  refine wp_call_of_spec _ _ (hPush _ _ _ _ ⟨h_d, vs_d,
    (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆ R),
    (by cases h; exact hmv), (by cases h; exact hwc), (by cases h; exact hcv_le),
    (by cases h; exact hwl_d), hwv_d, hws_d, hwso_d, SparseWatchesInv.layout hw_d.watches,
    (fun _ => hb0_p.1), (fun hk => by simp at hk),
    (by
      have hd_a : h_d.arena = h.arena ∧ h_d.level = h.level ∧
          h_d.flags = h.flags ∧ h_d.glue_used = h.glue_used := by
        cases h; exact ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [Arg.val, b0, pwLitMask, pwBinFlag]
      rw [← hd_a.1, ← hd_a.2.1, ← hd_a.2.2.1, ← hd_a.2.2.2]
      framecalc),
    fun ok1 wl1 wu1 wv1 ws1 wso1 m1 hpost1 hm1 => ?_⟩)
  let h1 := (h_d.set_wlen wl1).set_wusable wu1
  let vs1 := { vs_d with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
  have hw1 := otfsBin_push_witness (wu' := wu1) hw_d
    (by cases h; exact hf0_lt) (by cases h; exact hf1_lt) hb0_p hent_f hpost1
  have hlp1 : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h1 vs1 := fun hlp =>
    otfsBin_push_large0 hw_d (by cases h; exact hf0_lt) hb0_p.2.1 hpost1 (hlp_d hlp)
  rcases hpost1 with ⟨hwl1, hwv1, hws1, hwso1, _, _, _, _⟩
  have h1_mv : h1.max_vars = h.max_vars := by cases h; rfl
  have h1_wc : h1.wcap = h.wcap := by cases h; rfl
  have h1_cv : h1.cur_vars = h.cur_vars := by cases h; rfl
  have h1_eq : (h.set_wlen wl1).set_wusable wu1 = h1 := by cases h; rfl
  dsimp only [Arg.val] at hm1
  by_cases hok1 : ok1 = true
  · subst hok1
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_of_spec _ _ (hPush _ _ _ _ ⟨h1, vs1,
          (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
            array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆ R),
          (by rw [h1_mv]; exact hmv), (by rw [h1_wc]; exact hwc),
          (by rw [h1_cv, h1_mv]; exact hcv_le), (by cases h; exact hwl1), hwv1, hws1, hwso1,
          SparseWatchesInv.layout hw1.watches, (fun _ => hb1_p.1), (fun hk => by simp at hk),
          (by dsimp only [Arg.val, b1, pwLitMask, pwBinFlag]; framecalc),
          fun ok2 wl2 wu2 wv2 ws2 wso2 m2 hpost2 hm2 => ?_⟩)
        let h2 := (h1.set_wlen wl2).set_wusable wu2
        let vs2 := { vs1 with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
        have hw2 := otfsBin_push_witness (wu' := wu2) hw1
          (by rw [h1_cv]; exact hf1_lt) (by rw [h1_cv]; exact hf0_lt) hb1_p hent_sym hpost2
        have hlp2 : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h2 vs2 := fun hlp =>
          otfsBin_push_large0 hw1 (by rw [h1_cv]; exact hf1_lt) hb1_p.2.1 hpost2 (hlp1 hlp)
        rcases hpost2 with ⟨hwl2, hwv2, hws2, hwso2, _, _, _, _⟩
        have h2_eq : (h.set_wlen wl2).set_wusable wu2 = h2 := by cases h; rfl
        dsimp only [Arg.val] at hm2
        by_cases hok2 : ok2 = true
        · subst hok2
          sym =>
            fsteps_nogrp
            ftactic =>
              let h2_nb := ((h.set_wlen wl2).set_wusable wu2).set_num_binary
                (h.num_binary + 1#64)
              have hw2_nb : DeduceCutCoreInvW F0 F_cur cut h2_nb
                  { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } :=
                deduceCutCoreInvW_with_hdr hw2 (by cases h; rfl) (by cases h; rfl)
                  (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
                  (by cases h; rfl)
              have hlp2_nb : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h2_nb
                  { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } := fun hlp =>
                SparseWatchLargePairs0.congr (by cases h; rfl) (by cases h; rfl)
                  (by cases h; rfl) rfl rfl rfl (hlp2 hlp)
              refine ⟨wl2, wu2, h.num_binary + 1#64, wv2, ws2, wso2,
                (by cases h; exact hwl2), hwv2, hws2, hwso2, hw2_nb, hlp2_nb, ?_⟩
              rw [otfsBin_carve_defrag]
              have hnb_a : h2_nb.arena = h.arena ∧ h2_nb.level = h.level ∧
                  h2_nb.flags = h.flags ∧ h2_nb.glue_used = h.glue_used := by
                cases h; exact ⟨rfl, rfl, rfl, rfl⟩
              have hnb_d : ArrSet h2_nb defragArrs
                  { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } =
                  ArrSet h2 defragArrs vs2 := by cases h; rfl
              have hnb_hdr :
                  ((h.set_wlen wl2).set_wusable wu2).set_num_binary (h.num_binary + 1#64) =
                  ((h1.set_wlen wl2).set_wusable wu2).set_num_binary (h1.num_binary + 1#64) := by
                cases h; rfl
              rw [hnb_a.1, hnb_a.2.1, hnb_a.2.2.1, hnb_a.2.2.2, hnb_d, hnb_hdr]
              dsimp only [h2, vs2]
              framecalc
        · have hok2f : ok2 = false := Bool.eq_false_iff.mpr hok2
          subst hok2f
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨wl2, wu2, wv2, ws2, wso2, (by cases h; exact hwl2), hwv2, hws2,
                hwso2, h2_eq.symm ▸ hw2, h2_eq.symm ▸ hlp2, ?_⟩
              rw [otfsBin_carve_defrag, h2_eq]
              have h2_a : h2.arena = h.arena ∧ h2.level = h.level ∧
                  h2.flags = h.flags ∧ h2.glue_used = h.glue_used := by
                cases h; exact ⟨rfl, rfl, rfl, rfl⟩
              rw [h2_a.1, h2_a.2.1, h2_a.2.2.1, h2_a.2.2.2]
              framecalc
  · have hok1f : ok1 = false := Bool.eq_false_iff.mpr hok1
    subst hok1f
    sym =>
      fsteps_nogrp
      ftactic =>
        refine ⟨wl1, wu1, wv1, ws1, wso1, (by cases h; exact hwl1), hwv1, hws1, hwso1,
          h1_eq.symm ▸ hw1, h1_eq.symm ▸ hlp1, ?_⟩
        rw [otfsBin_carve_defrag, h1_eq]
        have h1_a : h1.arena = h.arena ∧ h1.level = h.level ∧
            h1.flags = h.flags ∧ h1.glue_used = h.glue_used := by
          cases h; exact ⟨rfl, rfl, rfl, rfl⟩
        rw [h1_a.1, h1_a.2.1, h1_a.2.2.1, h1_a.2.2.2]
        framecalc

@[expose] public noncomputable def otfsBin_scan_watch_expr (wstk_ptr : BitVec 64) (tgt : BitVec 32)
    (p0 pend0 : BitVec 64) (J : Cont [.bool, i64]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ (Op.mk (OpCode.cmp .ult i64 .bool) (Arg.var p.fst, Arg.var pend0, ()))
            fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_2 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wstk_ptr, Arg.var p_2.fst, ()))
               fun p_3 =>
             Expr.load i32 (Arg.var p_3.fst) fun ld =>
             Expr.group (sig := [[.bool, i64]])
               (fun _ =>
                 Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.snd.fst, ())) Blocks.nil)
               fun Js_2 =>
               Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld, Arg.imm 2147483648, ())) fun p_4 =>
               Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool) (Arg.var p_4.fst, Arg.imm 0, ()))
                 fun p_5 =>
               Expr.jnz (Arg.var p_5.fst)
                 (Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld, Arg.imm 2147483647, ()))
                    fun p_6 =>
                  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool) (Arg.var p_6.fst, Arg.var tgt, ()))
                    fun p_7 =>
                  Expr.jnz (Arg.var p_7.fst)
                    (Expr.jump J (Arg.imm true, Arg.var p.fst, ()))
                    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                     Expr.jump Js_2.fst (Arg.imm false, Arg.var p.fst, ())))
                 (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 2, ())) fun p =>
                  Expr.jump Js_2.fst (Arg.imm false, Arg.var p.fst, ())))
            (Expr.jump J (Arg.imm false, Arg.var p.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var p0, ())

public theorem otfsBin_scan_watch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {src : BitVec 32} {tgt : BitVec 32} {p0 pend0 : BitVec 64} {J : Cont [.bool, i64]}
    (hok : OtfsBinOk h vs) (hw : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk)
    (hm : (array (t := i32) h.watch_stk vs.watch_stk ⋆ R) m)
    (hsrc_lt : src.toNat < 2 * h.cur_vars.toNat)
    (hp0 : p0.toNat = watchOff vs.watch_vec src.toNat)
    (hpend0 : pend0.toNat = watchOff vs.watch_vec src.toNat + watchSize vs.watch_vec src.toNat)
    (hJ : ∀ xs ml, (match xs with | (_, _, ()) => ml = m) → J xs ml) :
    wp Γ Q X (otfsBin_scan_watch_expr h.watch_stk tgt p0 pend0 J) m := by
  have hwc := hok.wcap_lt; have hwl_le := hok.wlen_le; unfold dimacsBound at hwc
  have hlay0 := SparseWatchesInv.layout hw
  have hbnd_s := hlay0.bounds src.toNat hsrc_lt
  have hwstk_len := hok.watch_stk_len
  let off_s := watchOff vs.watch_vec src.toNat
  let sz_s := watchSize vs.watch_vec src.toNat
  let pend_s := off_s + sz_s
  dsimp only [otfsBin_scan_watch_expr]
  refine wp_loop_inv (ts := [i64]) (fun (pv, ()) ml =>
      ml = m ∧ off_s ≤ pv.toNat ∧ pv.toNat ≤ pend_s ∧
      SparseWatchSliceOk F_cur h vs.arena vs.watch_stk src.toNat pv.toNat (pend_s - pv.toNat))
    (fun (pv, ()) _ => pend_s - pv.toNat) ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rfl, by rw [hp0]; exact Nat.le_refl _, by rw [hp0]; omega,
          by rw [hp0, show pend_s - off_s = sz_s by omega]; exact hw.slices src.toNat hsrc_lt⟩
  · rintro _ ⟨pv, ⟨⟩⟩ ml ⟨hml_lp, hlo, hhi, hsl⟩ hIn
    subst ml
    rw [Blocks.get_here]
    by_cases hp_lt : pv.toNat < pend_s
    · have hp_ult : pv < pend0 := by
        change pv.toNat < pend0.toNat
        rw [hpend0]; exact hp_lt
      have hpw : pv.toNat < vs.watch_stk.length := by
        dsimp only [pend_s, off_s, sz_s] at hp_lt
        rw [hwstk_len]; omega
      let w0 := vs.watch_stk[pv.toNat]'hpw
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [.bool, i64])
            (fun (br, pv', ()) ml' =>
              ml' = m ∧ br = false ∧ pend_s - pv'.toNat < pend_s - pv.toNat ∧
              off_s ≤ pv'.toNat ∧ pv'.toNat ≤ pend_s ∧
              SparseWatchSliceOk F_cur h vs.arena vs.watch_stk src.toNat
                pv'.toNat (pend_s - pv'.toNat)) ?_ ?_
          · rintro _ ⟨br, pv', ⟨⟩⟩ ml' ⟨hml', hbr, hdec', hlo', hhi', hsl'⟩
            subst ml'; subst br
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => exact hdec'
              · ftactic => exact ⟨rfl, hlo', hhi', hsl'⟩
          · intro J_s hJs
            sym =>
              fsteps_nogrp
              · ftactic => exact rfl
              · ftactic =>
                  have hfl : (w0 &&& pwBinFlag) ≠ 0#32 := by
                    dsimp only [w0, pwBinFlag]; assumption
                  rcases otfsBin_watchSlice_tail hsl (by omega) with
                    ⟨w', hw', _, _, _, _, hrest⟩ | ⟨_, w', _, hw', _, hfl0, _, _, _⟩
                  · rw [List.getElem?_eq_getElem hpw, Option.some.injEq] at hw'
                    subst w'
                    have hp1 : (pv + 1).toNat = pv.toNat + 1 := bv64_add1_toNat (by omega)
                    exact ⟨rfl, rfl, by rw [hp1]; omega, by rw [hp1]; omega, by rw [hp1]; omega,
                      by rw [hp1, show pend_s - (pv.toNat + 1) = pend_s - pv.toNat - 1 by omega]
                         exact hrest⟩
                  · rw [List.getElem?_eq_getElem hpw, Option.some.injEq] at hw'
                    subst w'; exact absurd hfl0 hfl
              · ftactic =>
                  have hfl0 : (w0 &&& pwBinFlag) = 0#32 := by
                    dsimp only [w0, pwBinFlag]; assumption
                  rcases otfsBin_watchSlice_tail hsl (by omega) with
                    ⟨w', hw', hfl, _⟩ | ⟨h2le, w', _, hw', _, _, _, _, hrest⟩
                  · rw [List.getElem?_eq_getElem hpw, Option.some.injEq] at hw'
                    subst w'; exact absurd hfl0 hfl
                  · have hp2 : (pv + 2).toNat = pv.toNat + 2 := by
                      rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    exact ⟨rfl, rfl, by rw [hp2]; omega, by rw [hp2]; omega, by rw [hp2]; omega,
                      by rw [hp2, show pend_s - (pv.toNat + 2) = pend_s - pv.toNat - 2 by omega]
                         exact hrest⟩
    · sym =>
        fsteps_nogrp
        ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
