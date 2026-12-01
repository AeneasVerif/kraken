/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.ImplHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Modular Phase Proofs for `kissat_reorder_impl` (`Proofs.Reorder.ImplPhases`)

Projects the four main sub-expressions directly out of `Src.Reorder.kissat_reorder_impl_body`
(zero duplicated ASTs) and certifies three independent phase theorems with `framecalc.check = true`
and independent default heartbeat budgets:
1. `reorder_arena_wp` (Loop 2: arena clause scan, sat/count pass, weight add, `arena_next`).
2. `reorder_stable_wp` (stable branch: `rescale_scores`, collect, inline heapsort, `bubble_up`).
3. `reorder_focus_wp` (focused branch: collect, `reorder_sift` heapsort, queue reset/relink).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Reorder
open LeanQbe.T.Examples.Kissat.Src.Reorder

/-! ## 1. HOAS Sub-Expression Projectors over `kissat_reorder_impl_body` -/

@[expose] public def dummyVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => BitVec.zero n
  | .float f => BitVec.zero f.width
  | .pair a b => (dummyVal a, dummyVal b)

@[expose] public def dummyTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | t :: ts => (dummyVal t, dummyTup ts)

@[expose] public def eSkipLet {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .let_ _ k => k (dummyTup _)
  | e => e

@[expose] public def eLet64 {rs : List Ty} (v : BitVec 64) : Expr Val Cont rs → Expr Val Cont rs
  | .let_ (ts := [Ty.bits 64]) _ k => k (v, ())
  | e => e

@[expose] public def eLd64 {rs : List Ty} (v : BitVec 64) : Expr Val Cont rs → Expr Val Cont rs
  | .load (.bits 64) _ k => k v
  | e => e

@[expose] public def eJnzT {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ t _ => t
  | e => e

@[expose] public def eJnzE {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ _ f => f
  | e => e

@[expose] public def eGrpBody1 {rs : List Ty} (J : Cont [i64]) :
    Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[Ty.bits 64]]) _ k => k (J, ())
  | e => e

@[expose] public def eGrpBody0 {rs : List Ty} (J : Cont []) :
    Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) _ k => k (J, ())
  | e => e

@[expose] public def eGrpHead0 {rs : List Ty} (J : Cont []) :
    Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) bs _ => (bs (J, ())).get .here ()
  | e => e

@[expose] public def eGrpHead2 {rs : List Ty} {t1 t2 : Ty} (J : Cont [t1, t2])
    (x1 : Val t1) (x2 : Val t2) : Expr Val Cont rs → Expr Val Cont rs
  | e@(.group (sig := [ts]) bs _) =>
    if h : ts = [t1, t2] then (bs (h ▸ J, ())).get .here (h ▸ (x1, x2, ())) else e
  | e => e

@[expose] public def eCall0 {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .call (bs := []) _ _ k => k ()
  | e => e

@[expose] public def eToGroup {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .let_ _ k => eToGroup (k (dummyTup _))
  | .load t _ k => eToGroup (k (dummyVal t))
  | .store _ _ k => eToGroup k
  | e => e

@[expose] public def eGrpHead1 {rs : List Ty} {t : Ty} (J : Cont [t]) (x : Val t) :
    Expr Val Cont rs → Expr Val Cont rs
  | e@(.group (sig := [ts]) bs _) =>
    if h : ts = [t] then (bs (h ▸ J, ())).get .here (h ▸ (x, ())) else e
  | e => e

@[expose] public def dummyCont1 (t : Ty) : Cont [t] := fun _ _ => True

@[expose] public def dummyCont2 (t1 t2 : Ty) : Cont [t1, t2] := fun _ _ => True

/-- Sub-expression starting at Loop 1 (`while (z < cv)`). -/
@[expose] public def reorderLoop1Expr (hp : BitVec 64) (h : FullHdr) : Expr Val Cont [i64] :=
  let e0 := kissat_reorder_impl_body Val Cont (hp, ())
  let e1 := eLet64 (h.cur_vars <<< (1 : Nat)) (eSkipLet (eLd64 h.cur_vars (eSkipLet e0)))
  let e2 := eLd64 h.arena_len (eSkipLet e1)
  let e3 := eLd64 h.wlen (eSkipLet e2)
  let e4 := eLd64 h.values (eSkipLet e3)
  let e5 := eLd64 h.flags (eSkipLet e4)
  let e6 := eLd64 h.arena (eSkipLet e5)
  let e7 := eLd64 h.watch_vec (eSkipLet e6)
  let e8 := eLd64 h.watch_stk (eSkipLet e7)
  let e9 := eLd64 h.wsort (eSkipLet e8)
  let e10 := eLd64 h.q_prev (eSkipLet e9)
  let e11 := eLd64 h.q_next (eSkipLet e10)
  let e12 := eLd64 h.q_stamp (eSkipLet e11)
  let e13 := eLd64 h.tarjan_mark (eSkipLet e12)
  eLet64 0x3FF0000000000000#64 (eLd64 h.tarjan_reach (eSkipLet e13))

/-- Sub-expression starting at the `J_after2` join group (after Loop 1 exits). -/
@[expose] public def reorderAfter1Expr (hp : BitVec 64) (h : FullHdr) : Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eGrpHead1 (dummyCont1 i64) (0#64 : Val i64) (reorderLoop1Expr hp h)))

/-- Sub-expression of Loop 2 (`while (p < alen)`), parameterized by break target `J_after2`. -/
@[expose] public def reorderArenaExpr (hp : BitVec 64) (h : FullHdr) (J_after2 : Cont [i64]) :
    Expr Val Cont [i64] :=
  eGrpBody1 J_after2 (reorderAfter1Expr hp h)

/-- Sub-expression starting at Loop 3 (`while (lit < nlits)`). -/
@[expose] public def reorderLoop34Expr (hp : BitVec 64) (h : FullHdr) : Expr Val Cont [i64] :=
  eGrpHead1 (dummyCont1 i64) (0#64 : Val i64) (reorderAfter1Expr hp h)

/-- Sub-expression starting at Loop 4 (`while (fv < cv)`). -/
@[expose] public def reorderLoop4Expr (hp : BitVec 64) (h : FullHdr) : Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eGrpHead1 (dummyCont1 i64) (0#64 : Val i64) (reorderLoop34Expr hp h)))

/-- Sub-expression after Loop 4 exits (loads `h->stable` and dispatches). -/
@[expose] public def reorderDispatchExpr (hp : BitVec 64) (h : FullHdr) : Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eGrpHead1 (dummyCont1 i64) (0#64 : Val i64) (reorderLoop4Expr hp h)))

/-- Sub-expression of the `stable != 0` branch. -/
@[expose] public def reorderStableExpr (hp : BitVec 64) (h : FullHdr) : Expr Val Cont [i64] :=
  eJnzT (eSkipLet (eLd64 h.stable (eSkipLet (reorderDispatchExpr hp h))))

/-- Sub-expression of the `stable == 0` (focused) branch. -/
@[expose] public def reorderFocusExpr (hp : BitVec 64) (h : FullHdr) : Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eLd64 h.stable (eSkipLet (reorderDispatchExpr hp h))))

/-- Sub-expression of the focused branch after heapsort (`rv` reset and `qi` queue relink). -/
@[expose] public def reorderFocusRelinkExpr (hp : BitVec 64) (h : FullHdr)
    (n : BitVec 64) : Expr Val Cont [i64] :=
  let eAfterCollect := eJnzE (eSkipLet (eGrpHead2 (dummyCont2 i64 i64) n 0#64
    (reorderFocusExpr hp h)))
  eGrpHead0 (fun _ _ => True) eAfterCollect

/-- Sub-expression of the `build_heap` + `extract_max` loops inside `stable != 0` (`n_s > 1`). -/
@[expose] public def reorderStableBuildExpr (hp : BitVec 64) (h : FullHdr)
    (n_s : BitVec 64) (Jsort : Cont []) : Expr Val Cont [i64] :=
  let e0 := eLd64 h.score (eSkipLet (eCall0 (reorderStableExpr hp h)))
  let eAfterCollect := eJnzE (eSkipLet (eGrpHead2 (dummyCont2 i64 i64) n_s 0#64 e0))
  eLet64 (n_s >>> (1 : Nat)) (eSkipLet (eJnzT (eSkipLet (eGrpBody0 Jsort eAfterCollect))))

/-- Sub-expression of the `extract_max` loop inside `stable != 0` (after `build_heap` exits). -/
@[expose] public def reorderStableExtractExpr (hp : BitVec 64) (h : FullHdr)
    (n_s : BitVec 64) (Jsort : Cont []) : Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eGrpHead1 (dummyCont1 i64) 0#64 (reorderStableBuildExpr hp h n_s Jsort)))

/-- Sub-expression of the inline sift inside `extract_max` (right after `ws[0]`/`ws[e1]` swap). -/
@[expose] public def reorderStableExtractSiftExpr (hp : BitVec 64) (h : FullHdr)
    (e1 : BitVec 64) (Je : Cont [i64]) : Expr Val Cont [i64] :=
  let eBody := eJnzT (eSkipLet (eGrpHead1 Je 0#64
    (reorderStableExtractExpr hp h 0#64 (fun _ _ => True))))
  eToGroup (eLet64 e1 eBody)

/-- Shared weight-array invariant carried across Loops 1–4. -/
@[expose] public def ReorderWInv (hp : BitVec 64) (h : FullHdr) (vs0 : ArrVals)
    (F : ReorderExtraFrame) (R : Mem 64 → Prop) (mw : Mem 64) : Prop :=
  ∃ wl wr : List (BitVec 64),
    wl.length = vs0.tarjan_mark.length / 2 ∧ wr.length = vs0.tarjan_reach.length / 2 ∧
    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) mw

/-! ## 2. Stable-Mode Branch (`reorder_stable_wp`) -/

/-- Inline max-heap sift used in both the build-heap and extract-max loops of stable mode. -/
local macro "reorder_stable_sift" h:ident hp:ident scinc':ident vs0:ident
    wl:ident wr:ident sc:ident F:ident R:ident bound:ident n_s:ident
    "(" startVal:term ")" "(" hstart:term ")" wsCur:ident hwsCur:ident
    hwbCur:ident "(" hmCur:term ")" : tactic =>
  `(tactic| (
    let InvB : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
      fun (_, ws1) m1 =>
        ws1.length = ($vs0).wsort.length ∧
        WsortBounded ws1 ($n_s).toNat ($h).cur_vars.toNat ∧
        (ReorderFlatMemHdr $hp (($h).set_scinc $scinc') $h ($vs0).values ($vs0).flags ($vs0).arena
          ($vs0).watch_vec ($vs0).watch_stk ws1 ($vs0).q_prev ($vs0).q_next ($vs0).q_stamp
          $wl $wr $sc ($vs0).heap ($vs0).pos ⋆ $F $hp (($h).set_scinc $scinc') ⋆ $R) m1
    let InvL : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
      fun (root, ws1) m1 => root.toNat < ($bound).toNat ∧ InvB (root, ws1) m1
    refine wp_while_break_state
      (fun st => (st.1, ())) InvB
      (fun st => (st.1, ())) (fun st => ($bound).toNat - st.1.toNat) InvL
      ?_ ?_ ?_
    · rintro B ⟨_, ws1⟩ m1 ⟨hws1, hwb1, hm1⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | bv_omega
          | exact ⟨by bv_omega, ws1, hws1, hwb1, hm1⟩
          | (apply_assumption; (first | omega | bv_omega);
              exact ⟨by first | omega | bv_omega, ws1, hws1, hwb1, hm1⟩)
    · rintro B L ⟨root, ws1⟩ m1 hB hL ⟨hroot, hws1, hwb1, hm1⟩
      rw [Blocks.get_here]
      dsimp only [ReorderFlatMemHdr] at hm1
      have hch_eq : ((root <<< (1 : Nat)) + 1#64).toNat = 2 * root.toNat + 1 := by
        have hsh := bv64_shl1_toNat (x := root) (by omega)
        bv_omega
      have hrch_eq : ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat = 2 * root.toNat + 2 := by bv_omega
      have hroot_ws : root.toNat < ws1.length := by omega
      have hroot_idx := bv64_mul4_div4 (x := root) (by omega)
      have hbv_lt : (ws1[(root * 4#64).toNat / 4]'(by omega)).toNat < ($h).cur_vars.toNat := by
        simp only [hroot_idx]; exact wb_get hwb1 (by omega) hroot_ws
      sym =>
        fsteps_nogrp
        · ftactic => exact hB ⟨root, ws1⟩ _ ⟨hws1, hwb1, hm1⟩
        · ftactic =>
            have hch_lt : ((root <<< (1 : Nat)) + 1#64).toNat < ($bound).toNat := by
              have h1 : ¬($bound).toNat ≤ ((root <<< (1 : Nat)) + 1#64).toNat := by assumption
              omega
            have hch_ws : ((root <<< (1 : Nat)) + 1#64).toNat < ws1.length := by omega
            have hch_idx : (((root <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 =
                ((root <<< (1 : Nat)) + 1#64).toNat := by bv_omega
            have hcv1_lt :
                (ws1[(((root <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4]'(by omega)).toNat <
                  ($h).cur_vars.toNat := by
              simp only [hch_idx]; exact wb_get hwb1 (by omega) hch_ws
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64, i32, i64, i64])
                  (fun xs m' => m1 = m' ∧
                    (xs.1 = root ∨ xs.1 = (root <<< (1 : Nat)) + 1#64) ∧
                    xs.1.toNat < ($bound).toNat ∧ xs.2.1.toNat < ($h).cur_vars.toNat) ?_ ?_
                · rintro J1 ⟨best1, bv1, bw1, bs1, ⟨⟩⟩ m' ⟨hm1_eq, hx_eq, hx_lt, hxv_lt⟩
                  subst hm1_eq
                  rw [Blocks.get_here]; dsimp only at hx_eq hx_lt hxv_lt
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [i64, i32])
                        (fun ys m'' => m1 = m'' ∧
                          (ys.1 = root ∨ ys.1 = (root <<< (1 : Nat)) + 1#64 ∨
                            ys.1 = (root <<< (1 : Nat)) + 1#64 + 1#64) ∧
                          ys.1.toNat < ($bound).toNat ∧ ys.2.1.toNat < ($h).cur_vars.toNat) ?_ ?_
                      · rintro J2 ⟨best2, bv2, ⟨⟩⟩ m'' ⟨hm2_eq, hy_eq, hy_lt, hyv_lt⟩
                        subst hm2_eq
                        rw [Blocks.get_here]; dsimp only at hy_eq hy_lt hyv_lt
                        have hbest2_ws : best2.toNat < ws1.length := by omega
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hB ⟨root, ws1⟩ _ ⟨hws1, hwb1, hm1⟩
                          · ftactic =>
                              have hne : best2 ≠ root := by assumption
                              have hgt : root.toNat < best2.toNat := by
                                rcases hy_eq with h0 | h0 | h0
                                · exact absurd h0 hne
                                · subst h0; omega
                                · subst h0; omega
                              have hbest2_idx := bv64_mul4_div4 (x := best2) (by omega)
                              refine hL ⟨best2, (ws1.set root.toNat bv2).set best2.toNat
                                (ws1[root.toNat]'hroot_ws)⟩ _ (by dsimp only; omega)
                                ⟨hy_lt, by simp [hws1],
                                 wb_swap hwb1 hyv_lt (wb_get hwb1 (by omega) hroot_ws), ?_⟩
                              simp only [hroot_idx, hbest2_idx] at *
                              framecalc
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hrch_lt :
                                  ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat < ($bound).toNat := by
                                have hsh := bv64_shl1_toNat (x := root) (by omega)
                                have h1 :
                                    ((root <<< (1 : Nat)).toNat + (1 : BitVec 64).toNat +
                                      (1 : BitVec 64).toNat) % 2 ^ 64 < ($bound).toNat := by
                                  assumption
                                have h1b : (1 : BitVec 64).toNat = 1 := by decide
                                rw [hsh, h1b, Nat.mod_eq_of_lt (by omega)] at h1; omega
                              have hrch_ws :
                                  ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat < ws1.length := by
                                omega
                              have hrch_idx :
                                  (((root <<< (1 : Nat)) + 1#64 + 1#64) * 4#64).toNat / 4 =
                                    ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat := by bv_omega
                              have hrv_lt :
                                  (ws1[(((root <<< (1 : Nat)) + 1#64 + 1#64) *
                                    4#64).toNat / 4]'(by omega)).toNat < ($h).cur_vars.toNat := by
                                simp only [hrch_idx]; exact wb_get hwb1 (by omega) hrch_ws
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group (ts := [i64, i32])
                                    (fun zs m'' => m1 = m'' ∧
                                      (zs.1 = root ∨ zs.1 = (root <<< (1 : Nat)) + 1#64 ∨
                                        zs.1 = (root <<< (1 : Nat)) + 1#64 + 1#64) ∧
                                      zs.1.toNat < ($bound).toNat ∧
                                      zs.2.1.toNat < ($h).cur_vars.toNat)
                                    (fun _ zs m'' ⟨hm3_eq, hz⟩ => by
                                      subst hm3_eq
                                      rw [Blocks.get_here]; exact hJ2 zs m1 ⟨Eq.refl _, hz⟩)
                                    (fun J3 hJ3 => by
                                      sym =>
                                        fsteps_nogrp
                                        all_goals ftactic =>
                                          refine ⟨Eq.refl _, ?_, ?_, ?_⟩
                                          · first
                                            | exact Or.inr (Or.inr (Eq.refl _))
                                            | exact hx_eq.imp_right Or.inl
                                          · first | exact hrch_lt | exact hx_lt
                                          · first | exact hrv_lt | exact hxv_lt)
                          · ftactic =>
                              exact ⟨Eq.refl _, hx_eq.imp_right Or.inl, hx_lt, hxv_lt⟩
                · intro J1 hJ1
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic =>
                      refine ⟨Eq.refl _, ?_, ?_, ?_⟩
                      · first | exact Or.inl (Eq.refl _) | exact Or.inr (Eq.refl _)
                      · first | exact hroot | exact hch_lt
                      · first | exact hbv_lt | exact hcv1_lt
    · intro B L _ hL
      exact hL ⟨$startVal, $wsCur⟩ _ ⟨$hstart, $hwsCur, $hwbCur, $hmCur⟩))

/-- Independent WP proof of the inline sift inside `extract_max` (after `ws[0]`/`ws[e1]` swap). -/
private theorem reorder_stable_extract_sift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s e e1 : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws4 : List (BitVec 32)}
    {Je : Cont [i64]} {m4 : Mem 64}
    (hok : ReorderOk h vs0)
    (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (he_le : e.toNat ≤ n_s.toNat)
    (he_gt1 : 1 < e.toNat)
    (he1_eq : e1 = e - 1#64)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hsc1 : sc1.length = vs0.score.length)
    (hws4 : ws4.length = vs0.wsort.length)
    (hwb4 : WsortBounded ws4 n_s.toNat h.cur_vars.toNat)
    (hm4 : (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
      vs0.watch_vec vs0.watch_stk ws4 vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) m4)
    (hJe : ∀ (st' : BitVec 64) (m'' : Mem 64), st'.toNat < e.toNat →
      (st'.toNat ≤ n_s.toNat ∧
        ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
          WsortBounded ws3 n_s.toNat h.cur_vars.toNat ∧
          (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
            vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
            wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) m'') →
      Je (st', ()) m'') :
    wp Γ Q X (reorderStableExtractSiftExpr hp h e1 Je) m4 := by
  have hcv_lt := hok.cur_vars_lt
  have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len
  have hsc_len := hok.score_len
  have he1_toNat : e1.toNat = e.toNat - 1 := by subst he1_eq; bv_omega
  dsimp only [reorderStableExtractSiftExpr, reorderStableExtractExpr, reorderStableBuildExpr,
    reorderStableExpr, reorderDispatchExpr, reorderLoop4Expr, reorderLoop34Expr,
    reorderAfter1Expr, reorderLoop1Expr, kissat_reorder_impl_body,
    eToGroup, eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpBody0, eGrpHead1, eGrpHead2,
    eCall0, Blocks.get, ↓reduceDIte]
  reorder_stable_sift h hp scinc' vs0 wl4 wr4 sc1 F R e1 n_s
    (0#64) (by bv_omega) ws4 hws4 hwb4 (hm4)

/-- Independent WP proof of the `extract_max` loop inside `stable != 0`. -/
private theorem reorder_stable_extract_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws2 : List (BitVec 32)}
    {Jsort : Cont []} {mb : Mem 64}
    (hok : ReorderOk h vs0)
    (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hsc1 : sc1.length = vs0.score.length)
    (hws2 : ws2.length = vs0.wsort.length)
    (hwb2 : WsortBounded ws2 n_s.toNat h.cur_vars.toNat)
    (hmb : (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
      vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) mb)
    (hJsort : ∀ (ws3 : List (BitVec 32)) (me : Mem 64),
      ws3.length = vs0.wsort.length → WsortBounded ws3 n_s.toNat h.cur_vars.toNat →
      (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
        vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
        wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me →
      Jsort () me) :
    wp Γ Q X (reorderStableExtractExpr hp h n_s Jsort) mb := by
  have hcv_lt := hok.cur_vars_lt
  have hws_len := hok.wsort_len
  dsimp only [reorderStableExtractExpr, reorderStableBuildExpr, reorderStableExpr,
    reorderDispatchExpr, reorderLoop4Expr, reorderLoop34Expr, reorderAfter1Expr,
    reorderLoop1Expr, kissat_reorder_impl_body,
    eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpBody0, eGrpHead1, eGrpHead2,
    eCall0, Blocks.get, ↓reduceDIte]
  refine wp_while_state1 (fun e : BitVec 64 => e) (fun e => e.toNat)
    (fun e me => e.toNat ≤ n_s.toNat ∧
      ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
        WsortBounded ws3 n_s.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me)
    (fun Je hJe => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨Nat.le_refl _, ws2, hws2, hwb2, hmb⟩)
    (fun Je e me ⟨he_le, ws3, hws3, hwb3, hme⟩ hJe => ?_)
  rw [Blocks.get_here]
  dsimp only [ReorderFlatMemHdr] at hme
  sym =>
    fsteps_nogrp
    · ftactic =>
        have he_gt1 : 1 < e.toNat := by assumption
        have he1 := bv64_sub1_toNat (x := e) (by omega)
        have he4 := bv64_mul4_div4 (x := e - 1#64) (by omega)
        have h0_lt : (ws3[0]'(by omega)).toNat < h.cur_vars.toNat :=
          wb_get hwb3 (by omega) (by omega)
        have he_lt :
            (ws3[((e - 1#64) * 4#64).toNat / 4]'(by omega)).toNat < h.cur_vars.toNat := by
          simp only [he4]; exact wb_get hwb3 (by omega) (by omega)
        rename_i m_sw1 pk1 hpk1 hpk1_len hm1 m_sw2 pk2 hpk2 hpk2_len hm2
        have hwb4 : WsortBounded pk2 n_s.toNat h.cur_vars.toNat := by
          rw [hpk2, hpk1]; exact wb_swap hwb3 he_lt h0_lt
        exact reorder_stable_extract_sift_wp (ws4 := pk2) hok hn_le he_le he_gt1 rfl hwl4 hsc1
          (hpk2_len.trans (hpk1_len.trans hws3)) hwb4
          (by dsimp only [ReorderFlatMemHdr]; framecalc) hJe
    · ftactic => exact hJsort ws3 me hws3 hwb3 hme

/-- Independent WP proof of the `build_heap` loop inside `stable != 0` (`n_s > 1`). -/
private theorem reorder_stable_build_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws1 : List (BitVec 32)}
    {Jsort : Cont []} {hms : Mem 64}
    (hok : ReorderOk h vs0)
    (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hsc1 : sc1.length = vs0.score.length)
    (hws1 : ws1.length = vs0.wsort.length)
    (hwb1 : WsortBounded ws1 n_s.toNat h.cur_vars.toNat)
    (hms_mem : (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
      vs0.watch_vec vs0.watch_stk ws1 vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) hms)
    (hJsort : ∀ (ws3 : List (BitVec 32)) (me : Mem 64),
      ws3.length = vs0.wsort.length → WsortBounded ws3 n_s.toNat h.cur_vars.toNat →
      (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
        vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
        wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me →
      Jsort () me) :
    wp Γ Q X (reorderStableBuildExpr hp h n_s Jsort) hms := by
  have hcv_lt := hok.cur_vars_lt
  have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len
  have hsc_len := hok.score_len
  dsimp only [reorderStableBuildExpr, reorderStableExpr, reorderDispatchExpr,
    reorderLoop4Expr, reorderLoop34Expr, reorderAfter1Expr, reorderLoop1Expr,
    kissat_reorder_impl_body,
    eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpBody0, eGrpHead1, eGrpHead2,
    eCall0, Blocks.get, ↓reduceDIte]
  refine wp_while_state1 (fun s : BitVec 64 => s) (fun s => s.toNat)
    (fun s mb => s.toNat ≤ n_s.toNat ∧
      ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
        WsortBounded ws2 n_s.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) mb)
    (fun Jb hJb => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨by bv_omega, ws1, hws1, hwb1, hms_mem⟩)
    (fun Jb s mb ⟨hs_le, ws2, hws2, hwb2, hmb⟩ hJb => ?_)
  rw [Blocks.get_here]
  dsimp only [ReorderFlatMemHdr] at hmb
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hs_pos : 0 < s.toNat := by assumption
        reorder_stable_sift h hp scinc' vs0 wl4 wr4 sc1 F R n_s n_s
          (s - 1#64) (by bv_omega) ws2 hws2 hwb2 (hmb)
    · ftactic =>
        exact reorder_stable_extract_wp hok hn_le hwl4 hsc1 hws2 hwb2 hmb hJsort

/-- Independent WP proof of the `stable != 0` branch of `kissat_reorder_impl`. -/
public theorem reorder_stable_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl4 wr4 : List (BitVec 64)} {m4 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0)
    (hL : L vs0)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hm4 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m4)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderStableExpr hp h) m4 := by
  have hcv_lt := hok.cur_vars_lt
  have hflags_len := hok.flags_len
  have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len
  have hsc_len := hok.score_len
  have hfl4 : FlatLen vs0 vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 vs0.score vs0.heap vs0.pos :=
    ⟨rfl, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
  dsimp only [reorderStableExpr, reorderDispatchExpr, reorderLoop4Expr, reorderLoop34Expr,
    reorderAfter1Expr, reorderLoop1Expr, kissat_reorder_impl_body,
    eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpHead1, Blocks.get,
    ↓reduceDIte]
  refine wp_call_of_spec _ _
    (call_rescale_scores hRescale hok hfl4 (hL_pres _ _ (hfl4.to_pres hok) hL) hm4
      fun scinc' sc1 m5 hsc1 hm5 => ?_)
  dsimp only [ReorderFlatMemHdr, Arg.val] at hm5
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 × PUnit => p)
        (fun p => h.cur_vars.toNat - p.2.1.toNat)
        (fun p ms => p.1.toNat ≤ p.2.1.toNat ∧ p.2.1.toNat ≤ h.cur_vars.toNat ∧
          ∃ ws1 : List (BitVec 32), ws1.length = vs0.wsort.length ∧
            WsortBounded ws1 p.1.toNat h.cur_vars.toNat ∧
            (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
              vs0.watch_vec vs0.watch_stk ws1 vs0.q_prev vs0.q_next vs0.q_stamp
              wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) ms)
        (fun Js hJs => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨Nat.zero_le _, vs0.wsort, rfl, wb_zero _ _, hm5⟩)
        (fun Js ⟨n_s, sv, ⟨⟩⟩ ms ⟨hns_sv, hsv_cv, ws1, hws1, hwb1, hms⟩ hJs => ?_)
      rw [Blocks.get_here]
      dsimp only at hns_sv hsv_cv
      dsimp only [ReorderFlatMemHdr] at hms
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsv_lt : sv.toNat < h.cur_vars.toNat := by assumption
            have hsv4 := bv64_mul4_div4 (x := sv) (by omega)
            have hns4 := bv64_mul4_div4 (x := n_s) (by omega)
            have hsv32 := bv64_trunc32_toNat (x := sv) (by omega)
            refine wp_join_group (ts := [i64])
              (fun q ms' => q.1.toNat ≤ sv.toNat + 1 ∧
                ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
                  WsortBounded ws2 q.1.toNat h.cur_vars.toNat ∧
                  (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags
                    vs0.arena vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev
                    vs0.q_next vs0.q_stamp wl4 wr4 sc1 vs0.heap vs0.pos ⋆
                    F hp (h.set_scinc scinc') ⋆ R) ms')
              (fun _ ⟨n_s', ⟨⟩⟩ ms' ⟨hn', ws2, hws2, hwb2, hms'⟩ => by
                rw [Blocks.get_here]
                dsimp only at hn'
                sym =>
                  fsteps_nogrp
                  · ftactic => bv_omega
                  · ftactic => exact ⟨by bv_omega, by bv_omega, ws2, hws2, hwb2, hms'⟩)
              (fun Jn hJn => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hns1' : (n_s + 1).toNat = n_s.toNat + 1 := by bv_omega
                      exact ⟨by bv_omega, ws1.set ((n_s * 4#64).toNat / 4) (sv.setWidth 32),
                        by simp [hws1],
                        by rw [hns1', hns4]; exact wb_push hwb1 (by omega) (by omega),
                        by framecalc⟩
                  · ftactic => exact ⟨by omega, ws1, hws1, hwb1, hms⟩)
        · ftactic =>
            refine wp_join_group (ts := [])
              (fun _ ms' => ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
                WsortBounded ws2 n_s.toNat h.cur_vars.toNat ∧
                (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags
                  vs0.arena vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev
                  vs0.q_next vs0.q_stamp wl4 wr4 sc1 vs0.heap vs0.pos ⋆
                  F hp (h.set_scinc scinc') ⋆ R) ms')
              (fun _ _ ms' ⟨ws2, hws2, hwb2, hms'⟩ => by
                rw [Blocks.get_here]
                refine wp_while_state1 (fun rem : BitVec 64 => rem) (fun rem => rem.toNat)
                  (fun rem mr => rem.toNat ≤ n_s.toNat ∧
                    ∃ (sc2 : List (BitVec 64)) (hp2 ps2 : List (BitVec 32)),
                      sc2.length = vs0.score.length ∧ hp2.length = vs0.heap.length ∧
                      ps2.length = vs0.pos.length ∧
                      (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags
                        vs0.arena vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev
                        vs0.q_next vs0.q_stamp wl4 wr4 sc2 hp2 ps2 ⋆
                        F hp (h.set_scinc scinc') ⋆ R) mr)
                  (fun Jr hJr => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨Nat.le_refl _, sc1, vs0.heap, vs0.pos, hsc1, rfl, rfl, hms'⟩)
                  (fun Jr rem mr ⟨hrem, sc2, hp2, ps2, hsc2, hhp2, hps2, hmr⟩ hJr => ?_)
                rw [Blocks.get_here]
                dsimp only [ReorderFlatMemHdr] at hmr
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hrem_pos : 0 < rem.toNat := by assumption
                      have hrem1 := bv64_sub1_toNat hrem_pos
                      have hrem4 := bv64_mul4_div4 (x := rem - 1#64) (by omega)
                      have hidx_lt :
                          (ws2[((rem - 1#64) * 4#64).toNat / 4]'(by omega)).toNat <
                            h.cur_vars.toNat := by
                        simp only [hrem4]; exact wb_get hwb2 (by omega) (by omega)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_of_spec _ _ (hAdd _ mr _ X fun nsc => ?_)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m_sc pk_sc hpk_sc hpk_sc_len hm_sc
                              have hfl3 : FlatLen vs0 ws2 vs0.q_prev vs0.q_next
                                  vs0.q_stamp wl4 wr4 pk_sc hp2 ps2 :=
                                ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, hpk_sc_len.trans hsc2, hhp2, hps2⟩
                              refine wp_call_of_spec _ _
                                (call_bubble_up (scinc' := scinc') (hp := hp) (F := F) (R := R)
                                  hHeapUp hok hfl3
                                  (by dsimp only [ReorderFlatMemHdr, FullHdr.At, Arg.val];
                                      framecalc using hm_sc)
                                  fun hp3 ps3 mr' hhp3 hps3 hmr' => ?_)
                              sym =>
                                fsteps_nogrp
                                · ftactic => bv_omega
                                · ftactic =>
                                    exact ⟨by bv_omega, pk_sc, hp3, ps3, hpk_sc_len.trans hsc2,
                                      hhp3.trans hhp2, hps3.trans hps2, hmr'⟩
                  · ftactic =>
                      exact close_reorder_ret hok (reorderHdrPres_set_scinc h scinc')
                        ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, hsc2, hhp2, hps2⟩ hmr hQ)
              (fun Jsort hJsort => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact reorder_stable_build_wp hok (by omega) hwl4 hsc1 hws1 hwb1 hms
                    (fun ws3 me hws3 hwb3 hme => hJsort () me ⟨ws3, hws3, hwb3, hme⟩)
              · ftactic => exact ⟨ws1, hws1, hwb1, hms⟩

/-! ## 3. Focused-Mode Branch (`reorder_focus_wp`) -/

/-- Frame a call to `kissat_reorder_sift(hp, start, lim)` directly out of `ReorderFlatMem`. -/
private theorem call_reorder_sift {Γ : Env} {F : ReorderExtraFrame} {L : ArrVals → Prop}
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    {hp start lim : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {P : Post []} {X : XPost}
    (hok : ReorderOk h vs0)
    (hws : ws.length = vs0.wsort.length) (hqs : qs.length = vs0.q_stamp.length)
    (hwl : wl.length = vs0.tarjan_mark.length / 2)
    (hwb : WsortBounded ws lim.toNat h.cur_vars.toNat)
    (hL : L (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA))
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m)
    (hcont : ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = ws.length → WsortBounded ws' lim.toNat h.cur_vars.toNat →
      (∀ j, lim.toNat ≤ j → ws'[j]? = ws[j]?) →
      (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
        ws' qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m' →
      P () m') :
    Γ "kissat_reorder_sift" [i64, i64, i64] [] (hp, start, lim, ()) m P X := by
  apply hSift
  have hcv := hok.cur_vars_lt
  have hws0 := hok.wsort_len
  have htmk := hok.tmk_len
  have hqs0 := hok.q_stamp_len
  have hsok : SiftOk h ws wl qs := ⟨by omega, by omega, by omega, by omega⟩
  exact ⟨h, vs0, ws, qp, qn, qs, wl, wr, sc, hpA, psA, R, hsok, hwb, hL, hm, hcont⟩

/-- Independent WP proof of the post-sort queue reset & relink phase of focused mode. -/
private theorem reorder_focus_relink_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp n : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 : List (BitVec 64)} {ws2 : List (BitVec 32)} {ma' : Mem 64}
    (hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hok : ReorderOk h vs0)
    (hn_le : n.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hws2 : ws2.length = vs0.wsort.length)
    (hwb2 : WsortBounded ws2 n.toNat h.cur_vars.toNat)
    (hma' : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) ma')
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderFocusRelinkExpr hp h n) ma' := by
  have hcv_lt := hok.cur_vars_lt
  have hvals_len := hok.vals_len
  have hws_len := hok.wsort_len
  have hqp_len := hok.q_prev_len
  have hqn_len := hok.q_next_len
  have hqs_len := hok.q_stamp_len
  dsimp only [reorderFocusRelinkExpr, reorderFocusExpr, reorderDispatchExpr, reorderLoop4Expr,
    reorderLoop34Expr, reorderAfter1Expr, reorderLoop1Expr, kissat_reorder_impl_body,
    eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpBody0, eGrpHead0, eGrpHead1, eGrpHead2,
    Blocks.get, ↓reduceDIte]
  refine wp_while_state1 (fun rv : BitVec 64 => rv) (fun rv => h.cur_vars.toNat - rv.toNat)
    (fun rv mr => rv.toNat ≤ h.cur_vars.toNat ∧
      ∃ qp1 qn1 qs1 : List (BitVec 32),
        qp1.length = vs0.q_prev.length ∧ qn1.length = vs0.q_next.length ∧
        qs1.length = vs0.q_stamp.length ∧
        (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
          ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) mr)
    (fun Jrv hJrv => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨Nat.zero_le _, vs0.q_prev, vs0.q_next, vs0.q_stamp, rfl, rfl, rfl, hma'⟩)
    (fun Jrv rv mr ⟨hrv_le, qp1, qn1, qs1, hqp1, hqn1, hqs1, hmr⟩ hJrv => ?_)
  rw [Blocks.get_here]
  dsimp only [ReorderFlatMem] at hmr
  sym =>
    fsteps_nogrp
    · ftactic => bv_omega
    · ftactic =>
        have hrv_lt : rv.toNat < h.cur_vars.toNat := by assumption
        rename_i m1 pk1 hpk1 hpk1_l hm1 m2 pk2 hpk2 hpk2_l hm2 m3 pk3 hpk3 hpk3_l hm3
        refine ⟨by bv_omega, pk1, pk2, pk3, hpk1_l.trans hqp1, hpk2_l.trans hqn1,
          hpk3_l.trans hqs1, ?_⟩
        framecalc using hm3
    · ftactic =>
        have hfl_r : FlatLen vs0 ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos :=
          ⟨hws2, hqp1, hqn1, hqs1, hwl4, hwr4, rfl, rfl, rfl⟩
        let h' := (((((h.set_q_first 0xFFFFFFFF#64).set_q_last
          0xFFFFFFFF#64).set_q_search_idx 0xFFFFFFFF#64).set_q_cur_stamp
          0#64).set_q_search_stamp 0#64)
        have hhp : ReorderHdrPres h h' := reorderHdrPres_set_q5 h _ _ _ _ _
        refine close_reorder_ret (h' := h') hok hhp hfl_r ?_ hQ
        rw [← hF hp h h' hhp]
        dsimp only [ReorderFlatMemHdr, FullHdr.At]; framecalc
    · ftactic =>
        have hn_pos : 0 < n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          bv_omega
        refine wp_while_state (ts := [i64, i64, i64])
          (fun p : BitVec 64 × BitVec 64 × BitVec 64 × PUnit => p)
          (fun p => n.toNat - p.2.2.1.toNat)
          (fun p mq => p.2.2.1.toNat ≤ n.toNat ∧
            ∃ qp2 qn2 qs2 : List (BitVec 32),
              qp2.length = vs0.q_prev.length ∧ qn2.length = vs0.q_next.length ∧
              qs2.length = vs0.q_stamp.length ∧
              (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec
                vs0.watch_stk ws2 qp2 qn2 qs2 wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
                F hp h ⋆ R) mq)
          (fun Jq hJq => by
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨Nat.zero_le _, qp1, qn1, qs1, hqp1, hqn1, hqs1, hmr⟩)
          (fun Jq ⟨sidx, sstamp, qi, ⟨⟩⟩ mq
            ⟨hqi_le, qp2, qn2, qs2, hqp2, hqn2, hqs2, hmq⟩ hJq => ?_)
        rw [Blocks.get_here]
        dsimp only at hqi_le
        dsimp only [ReorderFlatMem] at hmq
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hqi_lt : qi.toNat < n.toNat := by assumption
              have hqi4 := bv64_mul4_div4 (x := qi) (by omega)
              have hcur_lt :
                  (ws2[(qi * 4#64).toNat / 4]'(by omega)).toNat < h.cur_vars.toNat := by
                simp only [hqi4]; exact wb_get hwb2 (by omega) (by omega)
              refine wp_join_group (ts := [i32])
                (fun _ mq1 => mq1 = mq)
                (fun _ ⟨prevV, ⟨⟩⟩ mq1 hmeq => by
                  subst hmeq
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m_qp pk_qp hpk_qp hpk_qp_l hm_qp
                      refine wp_join_group (ts := [i32])
                        (fun _ mq2 => mq2 = m_qp)
                        (fun _ ⟨nextV, ⟨⟩⟩ mq2 hmeq2 => by
                          subst hmeq2
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m_qn pk_qn hpk_qn hpk_qn_l hm_qn
                                m_qs pk_qs hpk_qs hpk_qs_l hm_qs
                              refine wp_join_group (ts := [i64, i64])
                                (fun _ mq3 => mq3 = m_qs)
                                (fun _ ⟨sidx', sstamp', ⟨⟩⟩ mq3 hmeq3 => by
                                  subst hmeq3
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => bv_omega
                                    · ftactic =>
                                        refine ⟨by bv_omega, pk_qp, pk_qn, pk_qs,
                                          hpk_qp_l.trans hqp2, hpk_qn_l.trans hqn2,
                                          hpk_qs_l.trans hqs2, ?_⟩
                                        framecalc using hm_qs)
                                (fun Js3 hJs3 => by
                                  sym =>
                                    fsteps_nogrp
                                    all_goals ftactic => rfl))
                        (fun Jn2 hJn2 => by
                          sym =>
                            fsteps_nogrp
                            all_goals ftactic => rfl))
                (fun Jp1 hJp1 => by
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => rfl)
          · ftactic =>
              have hfl_q : FlatLen vs0 ws2 qp2 qn2 qs2 wl4 wr4 vs0.score vs0.heap vs0.pos :=
                ⟨hws2, hqp2, hqn2, hqs2, hwl4, hwr4, rfl, rfl, rfl⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  let h3 := (((h.set_q_first ((ws2[0]'(by omega)).setWidth 64))
                    |>.set_q_last ((ws2[((n - 1#64) * 4#64).toNat / 4]'(by
                      have := bv64_sub1_toNat hn_pos
                      have := bv64_mul4_div4 (x := n - 1#64) (by omega)
                      omega)).setWidth 64))
                    |>.set_q_cur_stamp n)
                  rename_i m_h3 hm_h3
                  refine wp_join_group (ts := [i64, i64])
                    (fun _ mf => mf = m_h3)
                    (fun _ ⟨sidxF, sstampF, ⟨⟩⟩ mf hmeqf => by
                      subst hmeqf
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let hF' := (h3.set_q_search_idx sidxF).set_q_search_stamp sstampF
                          have hhp : ReorderHdrPres h hF' :=
                            reorderHdrPres_set_q5_alt h _ _ _ _ _
                          refine close_reorder_ret (h' := hF') hok hhp hfl_q ?_ hQ
                          rw [← hF hp h hF' hhp]
                          dsimp only [ReorderFlatMemHdr, FullHdr.At]; framecalc)
                    (fun JsF hJsF => by
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic => rfl)

/-- Independent WP proof of the `stable == 0` (focused) branch of `kissat_reorder_impl`. -/
public theorem reorder_focus_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl4 wr4 : List (BitVec 64)} {m4 : Mem 64}
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    (hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0)
    (hL : L vs0)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hm4 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m4)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderFocusExpr hp h) m4 := by
  have hcv_lt := hok.cur_vars_lt
  have hflags_len := hok.flags_len
  have hws_len := hok.wsort_len
  dsimp only [reorderFocusExpr, reorderDispatchExpr, reorderLoop4Expr, reorderLoop34Expr,
    reorderAfter1Expr, reorderLoop1Expr, kissat_reorder_impl_body,
    eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpHead1, Blocks.get,
    ↓reduceDIte]
  refine wp_while_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 × PUnit => p)
    (fun p => h.cur_vars.toNat - p.2.1.toNat)
    (fun p ma => p.1.toNat ≤ p.2.1.toNat ∧ p.2.1.toNat ≤ h.cur_vars.toNat ∧
      ∃ ws1 : List (BitVec 32), ws1.length = vs0.wsort.length ∧
        WsortBounded ws1 p.1.toNat h.cur_vars.toNat ∧
        (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
          ws1 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
          F hp h ⋆ R) ma)
    (fun Ja hJa => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨Nat.zero_le _, vs0.wsort, rfl, wb_zero _ _, hm4⟩)
    (fun Ja ⟨n, av, ⟨⟩⟩ ma ⟨hn_av, hav_cv, ws1, hws1, hwb1, hma⟩ hJa => ?_)
  rw [Blocks.get_here]
  dsimp only at hn_av hav_cv
  dsimp only [ReorderFlatMem] at hma
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hav_lt : av.toNat < h.cur_vars.toNat := by assumption
        have hav4 := bv64_mul4_div4 (x := av) (by omega)
        have hn4 := bv64_mul4_div4 (x := n) (by omega)
        have hav32 := bv64_trunc32_toNat (x := av) (by omega)
        refine wp_join_group (ts := [i64])
          (fun q ma' => q.1.toNat ≤ av.toNat + 1 ∧
            ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
              WsortBounded ws2 q.1.toNat h.cur_vars.toNat ∧
              (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
                ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
                F hp h ⋆ R) ma')
          (fun _ ⟨n', ⟨⟩⟩ ma' ⟨hn', ws2, hws2, hwb2, hma'⟩ => by
            rw [Blocks.get_here]
            dsimp only at hn'
            sym =>
              fsteps_nogrp
              · ftactic => bv_omega
              · ftactic => exact ⟨by bv_omega, by bv_omega, ws2, hws2, hwb2, hma'⟩)
          (fun Jn hJn => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hn1' : (n + 1).toNat = n.toNat + 1 := by bv_omega
                  exact ⟨by bv_omega, ws1.set ((n * 4#64).toNat / 4) (av.setWidth 32),
                    by simp [hws1],
                    by rw [hn1', hn4]; exact wb_push hwb1 (by omega) (by omega),
                    by framecalc⟩
              · ftactic => exact ⟨by omega, ws1, hws1, hwb1, hma⟩)
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun _ ma' => ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
            WsortBounded ws2 n.toNat h.cur_vars.toNat ∧
            (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
              ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
              F hp h ⋆ R) ma')
          (fun _ _ ma' ⟨ws2, hws2, hwb2, hma'⟩ => by
            rw [Blocks.get_here]
            exact reorder_focus_relink_wp hF hok (by omega) hwl4 hwr4 hws2 hwb2 hma' hQ)
          (fun Jsort hJsort => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_while_state1 (fun s : BitVec 64 => s) (fun s => s.toNat)
                (fun s mb => s.toNat ≤ n.toNat ∧
                  ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
                    WsortBounded ws2 n.toNat h.cur_vars.toNat ∧
                    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec
                      vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
                      vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) mb)
                (fun Jb hJb => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨by rw [BitVec.toNat_ushiftRight]; exact Nat.div_le_self _ _,
                        ws1, hws1, hwb1, hma⟩)
                (fun Jb s mb ⟨hs_le, ws2, hws2, hwb2, hmb⟩ hJb => ?_)
              rw [Blocks.get_here]
              dsimp only [ReorderFlatMem] at hmb
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hs_pos : 0 < s.toNat := by assumption
                    have hfl2 : FlatLen vs0 ws2 vs0.q_prev vs0.q_next vs0.q_stamp
                        wl4 wr4 vs0.score vs0.heap vs0.pos :=
                      ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
                    refine wp_call_of_spec _ _
                      (call_reorder_sift (F := F) (R := R) hSift hok hws2 rfl hwl4 hwb2
                        (hL_pres _ _ (hfl2.to_pres hok) hL)
                        (by dsimp only [ReorderFlatMem, FullHdr.At, Arg.val]; framecalc using hmb)
                        fun ws3 mb' hws3 hwb3 _ hmb' => ?_)
                    sym =>
                      fsteps_nogrp
                      · ftactic => bv_omega
                      · ftactic => exact ⟨by bv_omega, ws3, hws3.trans hws2, hwb3, hmb'⟩
                · ftactic =>
                    refine wp_while_state1 (fun e : BitVec 64 => e) (fun e => e.toNat)
                      (fun e me => e.toNat ≤ n.toNat ∧
                        ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
                          WsortBounded ws3 n.toNat h.cur_vars.toNat ∧
                          (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec
                            vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
                            vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) me)
                      (fun Je hJe => by
                        sym =>
                          fsteps_nogrp
                          ftactic => exact ⟨Nat.le_refl _, ws2, hws2, hwb2, hmb⟩)
                      (fun Je e me ⟨he_le, ws3, hws3, hwb3, hme⟩ hJe => ?_)
                    rw [Blocks.get_here]
                    dsimp only [ReorderFlatMem] at hme
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have he_gt1 : 1 < e.toNat := by assumption
                          have he1 := bv64_sub1_toNat (x := e) (by omega)
                          have he4 := bv64_mul4_div4 (x := e - 1#64) (by omega)
                          have h0_lt : (ws3[0]'(by omega)).toNat < h.cur_vars.toNat :=
                            wb_get hwb3 (by omega) (by omega)
                          have he_lt :
                              (ws3[((e - 1#64) * 4#64).toNat / 4]'(by omega)).toNat <
                                h.cur_vars.toNat := by
                            simp only [he4]; exact wb_get hwb3 (by omega) (by omega)
                          rename_i m1 pk1 hpk1 hpk1_l hm1 m2 pk2 hpk2 hpk2_l hm2
                          have hwb4 : WsortBounded pk2 n.toNat h.cur_vars.toNat := by
                            rw [hpk2, hpk1]; exact wb_swap hwb3 he_lt h0_lt
                          have hfl4 : FlatLen vs0 pk2 vs0.q_prev vs0.q_next vs0.q_stamp
                              wl4 wr4 vs0.score vs0.heap vs0.pos :=
                            ⟨hpk2_l.trans (hpk1_l.trans hws3), rfl, rfl, rfl, hwl4, hwr4,
                             rfl, rfl, rfl⟩
                          refine wp_call_of_spec _ _
                            (call_reorder_sift (lim := e - 1#64) (F := F) (R := R) hSift hok
                              (hpk2_l.trans (hpk1_l.trans hws3)) rfl hwl4
                              (wb_shrink hwb4 (by bv_omega))
                              (hL_pres _ _ (hfl4.to_pres hok) hL)
                              (by dsimp only [ReorderFlatMem, FullHdr.At, Arg.val];
                                  framecalc using hm2)
                              fun ws4 me' hws4 hwb4' hpres4 hme' => ?_)
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_omega
                            · ftactic =>
                                exact ⟨by bv_omega, ws4,
                                  hws4.trans (hpk2_l.trans (hpk1_l.trans hws3)),
                                  wb_lift hwb4 hwb4' hpres4, hme'⟩
                      · ftactic => exact ⟨ws3, hws3, hwb3, hme⟩
          · ftactic => exact ⟨ws1, hws1, hwb1, hma⟩

/-! ## 4. Loop 2 Arena Clause-Weight Scan (`reorder_arena_wp`) -/

/-- Independent WP proof of Loop 2 (`while (p < alen)`) in `kissat_reorder_impl`. -/
public theorem reorder_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F : ReorderExtraFrame}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {J_after2 : Cont [i64]} {m1 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hok : ReorderOk h vs0)
    (hm1 : ReorderWInv hp h vs0 F R m1)
    (hAfter2 : ∀ (p : BitVec 64) (m2 : Mem 64), ReorderWInv hp h vs0 F R m2 → J_after2 (p, ()) m2) :
    wp Γ Q X (reorderArenaExpr hp h J_after2) m1 := by
  have hcv_lt := hok.cur_vars_lt
  have halen_lt := hok.arena_len_lt
  have hvals_len := hok.vals_len
  have harena_len : h.arena_len.toNat ≤ vs0.arena.length := by
    have := hok.arena_ok.len_le; have := hok.arena_ok.cap; omega
  have htmk_len := hok.tmk_len
  have htrc_len := hok.trc_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_toNat (by omega)
  dsimp only [reorderArenaExpr, reorderAfter1Expr, reorderLoop1Expr, kissat_reorder_impl_body,
    eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpHead1, Blocks.get,
    ↓reduceDIte]
  refine wp_while_state1 (fun p : BitVec 64 => p) (fun p => h.arena_len.toNat - p.toNat)
    (fun _ m2 => ReorderWInv hp h vs0 F R m2)
    (fun Jp hJp => by
      sym =>
        fsteps_nogrp
        ftactic => exact hm1)
    (fun Jp p m2 ⟨wl2, wr2, hwl2, hwr2, hm2⟩ hJp => ?_)
  rw [Blocks.get_here]
  dsimp only [ReorderFlatMem] at hm2
  sym =>
    fsteps_nogrp
    · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2⟩
    · ftactic =>
        have hp_lt : p.toNat < h.arena_len.toNat := by assumption
        have hp3_le : p.toNat + 3 ≤ h.arena_len.toNat := by
          have h1 : ¬h.arena_len.toNat < (p.toNat + (3#64).toNat) % 2 ^ 64 := by assumption
          have h3 : (3#64).toNat = 3 := rfl
          rw [h3, Nat.mod_eq_of_lt (by omega)] at h1; omega
        refine wp_join_group (ts := [])
          (fun _ m3 => ReorderWInv hp h vs0 F R m3)
          (fun _ _ m3 ⟨wl3, wr3, hwl3, hwr3, hm3⟩ => by
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _
                  (call_arena_next (F := F) (R := R) hArenaNext hok
                    (by dsimp only [ReorderFlatMem, FullHdr.At, Arg.val];
                        framecalc using hm3)
                    fun np => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨wl3, wr3, hwl3, hwr3, hm3⟩
                  · ftactic => bv_omega
                  · ftactic => exact ⟨wl3, wr3, hwl3, hwr3, hm3⟩)
          (fun Jcl hJcl => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcl_eq : vs0.arena[(p.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                  omega) = vs0.arena[p.toNat + 2]'(by omega) := by
                congr 1; omega
              have hcl_le : (vs0.arena[p.toNat + 2]'(by omega)).toNat ≤
                  h.arena_len.toNat - (p.toNat + 3) := by
                have hc_clen :
                    (vs0.arena[(p.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                      omega)).toNat % 2 ^ 64 ≤
                      (2 ^ 64 - (p.toNat + (3#64).toNat) % 2 ^ 64 + h.arena_len.toNat) % 2 ^ 64 :=
                  by assumption
                have h3 : (3#64).toNat = 3 := rfl
                have hlt := (vs0.arena[p.toNat + 2]'(by omega)).isLt
                rw [hcl_eq, h3] at hc_clen; omega
              let clen := (vs0.arena[p.toNat + 2]'(by omega)).toNat
              have hcl_lt : clen < 2 ^ 32 := (vs0.arena[p.toNat + 2]'(by omega)).isLt
              refine wp_while_break_state
                (fun st : Bool × BitVec 64 × BitVec 64 => (st.1, st.2.1, st.2.2, ()))
                (fun _ ms => m2 = ms)
                (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
                (fun st => clen - st.2.toNat)
                (fun st ms => st.2.toNat ≤ clen ∧ m2 = ms)
                ?_ ?_ ?_
              · rintro B ⟨sat, sz, ci⟩ ms rfl
                rw [Blocks.get_here]
                refine wp_join_group (ts := [i64, i64])
                  (fun _ mw => ReorderWInv hp h vs0 F R mw)
                  (fun _ _ mw hmw => by
                    rw [Blocks.get_here]; exact hJcl () mw hmw)
                  (fun Jif hJif => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2⟩
                  · ftactic =>
                      refine wp_join_group (ts := [i64])
                        (fun _ ms' => m2 = ms')
                        (fun _ ⟨sz', ⟨⟩⟩ ms' hmeq => by
                          subst hmeq
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_while_state1 (fun ci : BitVec 64 => ci)
                                (fun ci => clen - ci.toNat)
                                (fun ci mw => ci.toNat ≤ clen ∧ ReorderWInv hp h vs0 F R mw)
                                (fun Jw hJw => by
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact ⟨Nat.zero_le _, wl2, wr2, hwl2, hwr2, hm2⟩)
                                (fun Jw ci mw ⟨hci_le, wlW, wrW, hwlW, hwrW, hmW⟩
                                  hJw => ?_)
                              rw [Blocks.get_here]
                              dsimp only [ReorderFlatMem] at hmW
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hci_lt : ci.toNat < clen := by
                                      have h1 : ci.toNat <
                                          (vs0.arena[(p.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) %
                                            2 ^ 64 / 4]'(by omega)).toNat % 2 ^ 64 := by assumption
                                      rw [hcl_eq] at h1; omega
                                    have hci_lt32 : ci.toNat < 2 ^ 32 := by omega
                                    refine wp_join_group (ts := [])
                                      (fun _ mw' => ReorderWInv hp h vs0 F R mw')
                                      (fun _ _ mw' hmw' => by
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => bv_omega
                                          · ftactic => exact ⟨by bv_omega, hmw'⟩)
                                      (fun Jl hJl => by
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine wp_join_group (ts := [])
                                                (fun _ mw' => ReorderWInv hp h vs0 F R mw')
                                                (fun _ _ mw' hmw' => by
                                                  rw [Blocks.get_here]; exact hJl () mw' hmw')
                                                (fun Jlr hJlr => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        refine wp_call_of_spec _ _
                                                          (hAdd _ mw _ X fun nw => ?_)
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            rename_i m_wl pk_wl _ hpk_wl hm_wl
                                                            exact ⟨pk_wl, wrW, hpk_wl.trans hwlW,
                                                              hwrW,
                                                              by dsimp only [ReorderFlatMem,
                                                                   FullHdr.At]
                                                                 framecalc using hm_wl⟩
                                                    · ftactic =>
                                                        refine wp_call_of_spec _ _
                                                          (hAdd _ mw _ X fun nw => ?_)
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            rename_i m_wr pk_wr _ hpk_wr hm_wr
                                                            exact ⟨wlW, pk_wr, hwlW,
                                                              hpk_wr.trans hwrW,
                                                              by dsimp only [ReorderFlatMem,
                                                                   FullHdr.At]
                                                                 framecalc using hm_wr⟩)
                                          · ftactic =>
                                              exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
                                · ftactic => exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
                        (fun Jsz hJsz => by
                          sym =>
                            fsteps_nogrp
                            all_goals ftactic => rfl)
                  · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2⟩
              · rintro B L ⟨sz, ci⟩ ms hB hL ⟨hci_le, rfl⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hci_lt : ci.toNat < clen := by
                        have h1 : ci.toNat <
                            (vs0.arena[(p.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              omega)).toNat % 2 ^ 64 := by assumption
                        rw [hcl_eq] at h1; omega
                      have hci_lt32 : ci.toNat < 2 ^ 32 := by omega
                      refine wp_join_group (ts := [Ty.bool, i64])
                        (fun _ ms' => m2 = ms')
                        (fun _ ⟨_, sz', ⟨⟩⟩ ms' hmeq => by
                          subst hmeq
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hL ⟨sz', ci + 1⟩ m2 (by bv_omega) ⟨by bv_omega, rfl⟩)
                        (fun Jv hJv => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hB ⟨true, sz, ci⟩ m2 rfl
                            · ftactic =>
                                refine wp_join_group (ts := [i64])
                                  (fun _ ms' => m2 = ms')
                                  (fun _ ⟨sz', ⟨⟩⟩ ms' hmeq => by
                                    subst hmeq
                                    rw [Blocks.get_here]
                                    exact hJv (false, sz', ()) m2 rfl)
                                  (fun Jinc hJinc => by
                                    sym =>
                                      fsteps_nogrp
                                      all_goals ftactic => rfl)
                            · ftactic => rfl)
                  · ftactic => exact hB ⟨false, sz, ci⟩ m2 rfl
              · intro B L _ hL
                exact hL ⟨0#64, 0#64⟩ m2 ⟨Nat.zero_le _, rfl⟩
          · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2⟩
          · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2⟩
    · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
