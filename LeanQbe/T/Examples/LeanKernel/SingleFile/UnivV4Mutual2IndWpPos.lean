/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndSem
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Stage-4 V4 2-Type Mutual Occurrence & Strict-Positivity Gates (Compiled FrameCalc WPs)

Arch-free (`0` ISA imports), `<= std3`, total-memory-safety (`XPost := False`, `0` leaks)
compiled FrameCalc WPs for the Stage-4 mutual occurrence and strict-positivity functions of
`SimpleInductV4Core.lean` (`MR 155`):

1. **`lk_v4_ind_has_any_occ_wp`**: compiled `Func.wp` (`XPost := False`) for
   `lk_v4_ind_has_any_occ(st, e)` over its `2048`-slot heap DFS stack (`16384`-byte
   `c0_mheap_malloc` / unconditional `c0_mheap_free` on every exit path, `0` leaks), checking
   BOTH `st->ind_name[0]` and (when `st->ntypes > 1`) `st->ind_name[1]`.
2. **Mutual occurrence exactness & `MR 156` alignment**:
   - `lk_v4_ind_has_any_occ_const0_hit`, `lk_v4_ind_has_any_occ_const1_hit`,
     `lk_v4_ind_has_any_occ_const_miss`: compiled `0`-leak theorems proving exact detection of
     `ind_name[0]` AND `ind_name[1]` and `0#32` on non-matching constants.
   - `v4Mut2HasOcc_const_iff` & `v4Mut2HasOcc_forallE_dom`: semantic bridges matching `MR 156`'s
     `v4Mut2HasOcc`.
3. **`lk_v4_ind_is_valid_app_i_wp`**: compiled `Func.wp` (`XPost := False`, `0` leaks) for
   `lk_v4_ind_is_valid_app_i(st, t, tidx, out_idxs)` covering `tidx >= st->ntypes` guard,
   `APP` spine unwinding (`<= 64` args), in-place `tmp_args` reversal, head & parameter
   equality checks, and mutual index non-occurrence checks via `lk_v4_ind_has_any_occ`.
4. **`lk_v4_ind_check_positivity_wp`** & negative mutual rejection corollaries:
   - Compiled `Func.wp` (`XPost := False`, `0` leaks) proving `lctx` save/restore and `lk_dec`
     release of `cur` and `old_h` on every exit path.
   - `lk_v4_ind_check_positivity_rejects_neg_domain`: rejects any `forallE` whose WHNF domain
     mentions either `I_0` or `I_1` with `13#32` (`LK_V2_AD_OTHER`), `0` leaks.
   - `lk_v4_ind_check_positivity_rejects_neg_mutual_I1_in_I0` &
     `lk_v4_ind_check_positivity_rejects_neg_mutual_I0_in_I1`: explicit compiled negative mutual
     rejection for `(I_1 -> False) -> I_0` and `(I_0 -> Prop) -> I_1` paired with `MR 156`'s
     `v4Mut2HasOcc`, `¬ v4Mut2IsPosField`, and `v4Mut2Ind_rejects_neg_mutual`.
   - `lk_v4_ind_check_positivity_accepts_mut_I1`: accepts a positive mutual application of
     `I_1` (`j = 1`, `ntypes = 2`) with `0#32` (`LK_V2_AD_OK`), `0` leaks.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWpPos

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Spec Spec.Model Spec.Consistency
open SimpleInductV4Core UnivV2SimpleIndSoundBase UnivV4Mutual2IndSem
open scoped LeanQbe.T.FC

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.Riscv64"
  if !arch.isEmpty then
    throwError "UnivV4Mutual2IndWpPos must be arch-free, found ISA imports: {arch}"

private theorem wp_v4Shl64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .shl i64, args := (a, b, ()) } k) m := by
  rw [wp_let_shl_eq]; exact hk

private theorem v4Call0_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : v2Call0 Γc f as xs k1 m) (himp : ∀ m', k1 m' → k2 m') :
    v2Call0 Γc f as xs k2 m :=
  v2Call_mono h (fun _ m' hm => himp m' hm)

private theorem v4RestoreLctxStep {Γc : Env} {st rt sh sn oldH : BitVec 64}
    {Q : Mem 64 → Prop} {m9 : Mem 64}
    (hRestore : ∃ vSn F,
      (cell64 (st + 328#64) oldH ⋆ cell64 (st + 336#64) vSn ⋆ F) m9 ∧
      (∀ m10, (cell64 (st + 328#64) sh ⋆ cell64 (st + 336#64) sn ⋆ F) m10 →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q) m10)) :
    v2Rd64 (st + 328#64) (fun oldH' =>
      v2Wr64 (st + 328#64) sh (v2Wr64 (st + 336#64) sn
        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH', ()) (fun _ => Q)))) m9 := by
  obtain ⟨vSn, F, hCells, hDecOld⟩ := hRestore
  have h1 : (cell64 (st + 328#64) oldH ⋆ (cell64 (st + 336#64) vSn ⋆ F)) m9 := by
    rwa [← Std.ExtHashMap.sep_assoc]
  refine ⟨oldH, cell64 (st + 336#64) vSn ⋆ F, h1, oldH, cell64 (st + 336#64) vSn ⋆ F, h1,
    fun mA hmA => ?_⟩
  have h2 : (cell64 (st + 336#64) vSn ⋆ (cell64 (st + 328#64) sh ⋆ F)) mA := by
    rwa [Std.ExtHashMap.sep_comm_l] at hmA
  refine ⟨vSn, cell64 (st + 328#64) sh ⋆ F, h2, fun mB hmB => ?_⟩
  have h3 : (cell64 (st + 328#64) sh ⋆ cell64 (st + 336#64) sn ⋆ F) mB := by
    rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l]; exact hmB
  exact hDecOld mB h3
public section
/-- Postcondition monotonicity predicate for Stage-4 FrameCalc specs (`XPost`-oblivious). -/
@[expose] def V4SpecMono {as rs : List Ty} (S : Spec as rs) : Prop :=
  ∀ xs m Q Q' X X', (∀ r m', Q r m' → Q' r m') → S xs m Q X → S xs m Q' X'

/-! ## 1. Compiled `Func.wp` for `lk_v4_ind_has_any_occ` (`0` Leaks, Mutual `I_0` & `I_1`) -/

/-- Iterative `2048`-slot DFS loop CPS spec for `lk_v4_ind_has_any_occ(st, e)`.
On `.const` (`tag = 4#32`), checks `st->ind_name[0]` (offset `136`) and, whenever
`1#64 < st->ntypes` (offset `56`), also checks `st->ind_name[1]` (offset `144`). -/
@[expose] def v4IndHasAnyOccLoop (Γc : Env) (st stk : BitVec 64)
    (onDone : BitVec 32 → Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, sp, m => (0#64 : BitVec 64).ult sp = false ∧ onDone 0#32 m
  | k + 1, sp, m =>
      if (0#64 : BitVec 64).ult sp = true then
        let sp1 := sp - 1#64
        v2Rd64 (stk + sp1 * 8#64) (fun cur =>
          if cur = 0#64 then v4IndHasAnyOccLoop Γc st stk onDone k sp1
          else v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ()) (fun sc m1 =>
            if sc ≠ 0#32 then v4IndHasAnyOccLoop Γc st stk onDone k sp1 m1
            else v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m2 =>
              if tag = 4#32 then
                v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 0#32, ()) (fun nm m3 =>
                  v2Rd64 (st + 8#64) (fun pool0 =>
                    v2Rd64 (st + 136#64) (fun in0 =>
                      v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool0, nm, in0, ())
                        (fun eq0 m4 =>
                          if eq0 ≠ 0#32 then onDone 1#32 m4
                          else v2Rd64 (st + 56#64) (fun nt =>
                            if (1#64 : BitVec 64).ult nt = true then
                              v2Rd64 (st + 8#64) (fun pool1 =>
                                v2Rd64 (st + 144#64) (fun in1 =>
                                  v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32
                                    (pool1, nm, in1, ()) (fun eq1 m5 =>
                                      if eq1 ≠ 0#32 then onDone 1#32 m5
                                      else v4IndHasAnyOccLoop Γc st stk onDone k sp1 m5)))
                            else v4IndHasAnyOccLoop Γc st stk onDone k sp1) m4))) m3) m2
              else if tag = 5#32 then
                if (2048#64 : BitVec 64).ult (sp1 + 2#64) = true then onDone 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 0#32, ()) (fun c0 m3 =>
                  v2Wr64 (stk + sp1 * 8#64) c0 (fun m4 =>
                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun c1 m5 =>
                      v2Wr64 (stk + (sp1 + 1#64) * 8#64) c1
                        (v4IndHasAnyOccLoop Γc st stk onDone k (sp1 + 2#64)) m5) m4) m3) m2
              else if tag = 6#32 ∨ tag = 7#32 then
                if (2048#64 : BitVec 64).ult (sp1 + 2#64) = true then onDone 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun c1 m3 =>
                  v2Wr64 (stk + sp1 * 8#64) c1 (fun m4 =>
                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun c2 m5 =>
                      v2Wr64 (stk + (sp1 + 1#64) * 8#64) c2
                        (v4IndHasAnyOccLoop Γc st stk onDone k (sp1 + 2#64)) m5) m4) m3) m2
              else if tag = 8#32 then
                if (2048#64 : BitVec 64).ult (sp1 + 3#64) = true then onDone 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun c1 m3 =>
                  v2Wr64 (stk + sp1 * 8#64) c1 (fun m4 =>
                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun c2 m5 =>
                      v2Wr64 (stk + (sp1 + 1#64) * 8#64) c2 (fun m6 =>
                        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 3#32, ()) (fun c3 m7 =>
                          v2Wr64 (stk + (sp1 + 2#64) * 8#64) c3
                            (v4IndHasAnyOccLoop Γc st stk onDone k (sp1 + 3#64)) m7) m6) m5)
                      m4) m3) m2
              else if tag = 10#32 then
                if (2048#64 : BitVec 64).ult (sp1 + 1#64) = true then onDone 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun c1 m3 =>
                  v2Wr64 (stk + sp1 * 8#64) c1
                    (v4IndHasAnyOccLoop Γc st stk onDone k (sp1 + 1#64)) m3) m2
              else if tag = 11#32 then
                if (2048#64 : BitVec 64).ult (sp1 + 1#64) = true then onDone 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun c2 m3 =>
                  v2Wr64 (stk + sp1 * 8#64) c2
                    (v4IndHasAnyOccLoop Γc st stk onDone k (sp1 + 1#64)) m3) m2
              else v4IndHasAnyOccLoop Γc st stk onDone k sp1 m2) m1)) m
      else onDone 0#32 m

/-- Full CPS total-safety spec for `lk_v4_ind_has_any_occ(st, e)` (`XPost := False`, `0` leaks):
frees its `16384`-byte `c0_mheap_malloc` DFS stack via `c0_mheap_free` on every exit path. -/
@[expose] def v4IndHasAnyOccSpec (Γc : Env) : Spec [i64, i64] [i32] :=
  fun (st, e, ()) m Q _ =>
    if e = 0#64 then Q (0#32, ()) m
    else v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun sc m1 =>
      if sc ≠ 0#32 then Q (0#32, ()) m1
      else v2Rd64 st (fun rt =>
        v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 16384#64, ()) (fun raw m2 =>
          if raw = 0#64 then Q (2#32, ()) m2
          else v2Wr64 raw e (fun m3 =>
            ∃ k, v4IndHasAnyOccLoop Γc st raw
              (fun res m4 =>
                v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, raw, ()) (Q (res, ())) m4)
              k 1#64 m3) m2)) m1) m

theorem v4IndHasAnyOccLoop_mono {Γc : Env} {st stk : BitVec 64}
    {D D' : BitVec 32 → Mem 64 → Prop} (hD : ∀ r m, D r m → D' r m) :
    ∀ k sp m, v4IndHasAnyOccLoop Γc st stk D k sp m →
      v4IndHasAnyOccLoop Γc st stk D' k sp m := by
  intro k
  induction k with
  | zero => intro sp m ⟨h0, hd⟩; exact ⟨h0, hD _ _ hd⟩
  | succ k ih =>
    intro sp m hL
    dsimp only [v4IndHasAnyOccLoop] at hL ⊢
    by_cases hgt : (0#64 : BitVec 64).ult sp = true
    · rw [ite_eq_left hgt] at hL ⊢
      refine v2Rd64_mono hL fun cur m0 hcur => ?_
      by_cases hc0 : cur = 0#64
      · rw [ite_eq_left hc0] at hcur ⊢; exact ih _ _ hcur
      · rw [ite_eq_right hc0] at hcur ⊢
        refine v2Call1_mono hcur fun sc m1 hsc => ?_
        by_cases hsn : sc ≠ 0#32
        · rw [ite_eq_left hsn] at hsc ⊢; exact ih _ _ hsc
        · rw [ite_eq_right hsn] at hsc ⊢
          refine v2Call1_mono hsc fun tag m2 htag => ?_
          by_cases ht4 : tag = 4#32
          · rw [ite_eq_left ht4] at htag ⊢
            refine v2Call1_mono htag fun nm m3 hnm =>
              v2Rd64_mono hnm fun p0 _ hp0 => v2Rd64_mono hp0 fun in0 _ hin0 =>
                v2Call1_mono hin0 fun eq0 m4 heq0 => ?_
            by_cases he0 : eq0 ≠ 0#32
            · rw [ite_eq_left he0] at heq0 ⊢; exact hD _ _ heq0
            · rw [ite_eq_right he0] at heq0 ⊢
              refine v2Rd64_mono heq0 fun nt _ hnt => ?_
              by_cases hnt1 : (1#64 : BitVec 64).ult nt = true
              · rw [ite_eq_left hnt1] at hnt ⊢
                refine v2Rd64_mono hnt fun p1 _ hp1 => v2Rd64_mono hp1 fun in1 _ hin1 =>
                  v2Call1_mono hin1 fun eq1 m5 heq1 => ?_
                by_cases he1 : eq1 ≠ 0#32
                · rw [ite_eq_left he1] at heq1 ⊢; exact hD _ _ heq1
                · rw [ite_eq_right he1] at heq1 ⊢; exact ih _ _ heq1
              · rw [ite_eq_right hnt1] at hnt ⊢; exact ih _ _ hnt
          · rw [ite_eq_right ht4] at htag ⊢
            by_cases ht5 : tag = 5#32
            · rw [ite_eq_left ht5] at htag ⊢
              by_cases hov : (2048#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
              · rw [ite_eq_left hov] at htag ⊢; exact hD _ _ htag
              · rw [ite_eq_right hov] at htag ⊢
                exact v2Call1_mono htag fun _ _ h1 => v2Wr64_mono h1 fun _ h2 =>
                  v2Call1_mono h2 fun _ _ h3 => v2Wr64_mono h3 fun _ h4 => ih _ _ h4
            · rw [ite_eq_right ht5] at htag ⊢
              by_cases ht67 : tag = 6#32 ∨ tag = 7#32
              · rw [ite_eq_left ht67] at htag ⊢
                by_cases hov : (2048#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
                · rw [ite_eq_left hov] at htag ⊢; exact hD _ _ htag
                · rw [ite_eq_right hov] at htag ⊢
                  exact v2Call1_mono htag fun _ _ h1 => v2Wr64_mono h1 fun _ h2 =>
                    v2Call1_mono h2 fun _ _ h3 => v2Wr64_mono h3 fun _ h4 => ih _ _ h4
              · rw [ite_eq_right ht67] at htag ⊢
                by_cases ht8 : tag = 8#32
                · rw [ite_eq_left ht8] at htag ⊢
                  by_cases hov : (2048#64 : BitVec 64).ult ((sp - 1#64) + 3#64) = true
                  · rw [ite_eq_left hov] at htag ⊢; exact hD _ _ htag
                  · rw [ite_eq_right hov] at htag ⊢
                    exact v2Call1_mono htag fun _ _ h1 => v2Wr64_mono h1 fun _ h2 =>
                      v2Call1_mono h2 fun _ _ h3 => v2Wr64_mono h3 fun _ h4 =>
                        v2Call1_mono h4 fun _ _ h5 => v2Wr64_mono h5 fun _ h6 => ih _ _ h6
                · rw [ite_eq_right ht8] at htag ⊢
                  by_cases ht10 : tag = 10#32
                  · rw [ite_eq_left ht10] at htag ⊢
                    by_cases hov : (2048#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true
                    · rw [ite_eq_left hov] at htag ⊢; exact hD _ _ htag
                    · rw [ite_eq_right hov] at htag ⊢
                      exact v2Call1_mono htag fun _ _ h1 => v2Wr64_mono h1 fun _ h2 => ih _ _ h2
                  · rw [ite_eq_right ht10] at htag ⊢
                    by_cases ht11 : tag = 11#32
                    · rw [ite_eq_left ht11] at htag ⊢
                      by_cases hov : (2048#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true
                      · rw [ite_eq_left hov] at htag ⊢; exact hD _ _ htag
                      · rw [ite_eq_right hov] at htag ⊢
                        exact v2Call1_mono htag fun _ _ h1 => v2Wr64_mono h1 fun _ h2 => ih _ _ h2
                    · rw [ite_eq_right ht11] at htag ⊢; exact ih _ _ htag
    · rw [ite_eq_right hgt] at hL ⊢; exact hD _ _ hL

theorem v4IndHasAnyOccSpec_mono (Γc : Env) : V4SpecMono (v4IndHasAnyOccSpec Γc) := by
  rintro ⟨st, e, ⟨⟩⟩ m Q Q' X X' hQ h
  dsimp only [v4IndHasAnyOccSpec] at h ⊢
  by_cases he0 : e = 0#64
  · rw [ite_eq_left he0] at h ⊢; exact hQ _ _ h
  · rw [ite_eq_right he0] at h ⊢
    refine v2Call1_mono h fun sc m1 hsc => ?_
    by_cases hsn : sc ≠ 0#32
    · rw [ite_eq_left hsn] at hsc ⊢; exact hQ _ _ hsc
    · rw [ite_eq_right hsn] at hsc ⊢
      refine v2Rd64_mono hsc fun rt _ hrt => v2Call1_mono hrt fun raw m2 hraw => ?_
      by_cases hr0 : raw = 0#64
      · rw [ite_eq_left hr0] at hraw ⊢; exact hQ _ _ hraw
      · rw [ite_eq_right hr0] at hraw ⊢
        exact v2Wr64_mono hraw fun m3 ⟨k, hk⟩ =>
          ⟨k, v4IndHasAnyOccLoop_mono (fun res m4 hfr => v4Call0_mono hfr (fun m5 hq => hQ _ _ hq))
            k 1#64 m3 hk⟩

/-- Compiled FrameCalc WP for `lk_v4_ind_has_any_occ(st, e)` (`XPost := False`, `0` leaks):
zero-grind direct stepper discharging `Func.wp Γ lk_v4_ind_has_any_occ.body` from
`v4IndHasAnyOccSpec Γc`. -/
theorem lk_v4_ind_has_any_occ_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v4IndHasAnyOccSpec Γc xs m Q X →
      Func.wp Γ lk_v4_ind_has_any_occ.body xs m Q X := by
  dsimp [lk_v4_ind_has_any_occ]; rintro ⟨st, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v4_ind_has_any_occ_body; dsimp only [v4IndHasAnyOccSpec] at h
  refine wp_v2Eq64 (fun he0 => by
      have he0' : e = 0#64 := he0; rw [ite_eq_left he0'] at h; exact h)
    fun hen => ?_
  have hen' : e ≠ 0#64 := hen; rw [ite_eq_right hen'] at h
  refine wp_v2Call1 hsub h fun sc m1 hsc =>
    wp_v2Ne32 (fun hsn => by
        have hsn' : sc ≠ 0#32 := hsn; rw [ite_eq_left hsn'] at hsc; exact hsc)
      fun hs0 => ?_
  have hs0' : sc = 0#32 := hs0; rw [ite_eq_right (Classical.not_not.mpr hs0')] at hsc
  refine wp_v2Rd64 hsc fun rt hrt => wp_v4Shl64 <| ?_
  dsimp only [Arg.val]
  have hCap : ((2048 : BitVec 64) <<< (BitVec.toNat (3 : BitVec 64) % 64)) = 16384#64 := by decide
  rw [hCap]
  refine wp_v2Call1 hsub hrt fun raw m2 hraw =>
    wp_v2Eq64 (fun hr0 => by
        have hr0' : raw = 0#64 := hr0; rw [ite_eq_left hr0'] at hraw; exact hraw)
      fun hrn => ?_
  have hrn' : raw ≠ 0#64 := hrn; rw [ite_eq_right hrn'] at hraw
  have hraw0 : raw + 0#64 * 8#64 = raw := by bv_omega
  rw [← hraw0] at hraw
  refine wp_v2Mul <| wp_v2Add <| wp_v2Wr64 hraw fun m3 ⟨k0, hk0⟩ => ?_
  rw [hraw0] at hk0
  let onDone : BitVec 32 → Mem 64 → Prop := fun res m4 =>
    v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, raw, ()) (Q (res, ())) m4
  refine wp_join_group (ts := [i64, i32]) (fun r m4 => onDone r.2.1 m4)
    (by rintro _ ⟨_, res, ⟨⟩⟩ m4 hfr; exact wp_v2Call0 hsub hfr fun _ hq => hq)
    fun _ hEnd => ?_
  refine wp_loop_group (ts := [i64])
    (fun k xs ml => v4IndHasAnyOccLoop Γc st raw onDone k xs.1 ml)
    ?_ (fun _ hJ => hJ k0 (1#64, ()) m3 hk0)
  intro _ k ⟨sp, ⟨⟩⟩ ml ih hL
  have hStep :
      (∃ k', k' < k ∧ (0#64 : BitVec 64).ult sp = true ∧
        v4IndHasAnyOccLoop Γc st raw onDone (k' + 1) sp ml) ∨
      ((0#64 : BitVec 64).ult sp = false ∧ onDone 0#32 ml) := by
    cases k with
    | zero => exact Or.inr hL
    | succ k' =>
      by_cases hgt : (0#64 : BitVec 64).ult sp = true
      · exact Or.inl ⟨k', Nat.lt_succ_self _, hgt, hL⟩
      · dsimp only [v4IndHasAnyOccLoop] at hL; rw [ite_eq_right hgt] at hL
        exact Or.inr ⟨Bool.eq_false_iff.mpr hgt, hL⟩
  refine wp_v2Ugt64 (fun hgt => ?_) (fun hle => ?_)
  · have hgt' : (0#64 : BitVec 64).ult sp = true := hgt
    rcases hStep with ⟨k', hltK, _, hB⟩ | ⟨hbad, _⟩
    · dsimp only [v4IndHasAnyOccLoop] at hB; rw [ite_eq_left hgt'] at hB
      let sp1 := sp - 1#64
      refine wp_v2Sub <| wp_v2Mul <| wp_v2Add <| wp_v2Rd64 hB fun cur hcur => ?_
      refine wp_v2Eq64 (fun hc0 => by
          have hc0' : cur = 0#64 := hc0; rw [ite_eq_left hc0'] at hcur
          exact ih k' (sp1, ()) ml hltK hcur)
        fun hcn => ?_
      have hcn' : cur ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hcur
      refine wp_v2Call1 hsub hcur fun csc m4 hcsc =>
        wp_v2Ne32 (fun hcsn => by
            have hcsn' : csc ≠ 0#32 := hcsn; rw [ite_eq_left hcsn'] at hcsc
            exact ih k' (sp1, ()) m4 hltK hcsc)
          fun hcs0 => ?_
      have hcs0' : csc = 0#32 := hcs0
      rw [ite_eq_right (Classical.not_not.mpr hcs0')] at hcsc
      refine wp_v2Call1 hsub hcsc fun tag m5 htag => ?_
      let Jnext : Tup Val [i64, i32] → Mem 64 → Prop := fun r ml' =>
        v4IndHasAnyOccLoop Γc st raw onDone k' r.1 ml'
      refine wp_join_group (ts := [i64, i32]) Jnext
        (fun _ r ml' h => ih k' (r.1, ()) ml' hltK h) fun _ hJ2 => ?_
      refine wp_v2Eq32 (fun ht4 => ?_) (fun ht4n => ?_)
      · have ht4' : tag = 4#32 := ht4; rw [ite_eq_left ht4'] at htag
        refine wp_v2Call1 hsub htag fun nm m6 hnm =>
          wp_v2Rd64_off hnm fun pool0 hp0 => ?_
        have hOff0 : (st + 136#64) + 0#64 * 8#64 = st + 136#64 := by bv_omega
        rw [← hOff0] at hp0
        refine wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_v2Rd64 hp0 fun in0 hin0 =>
          wp_v2Call1 hsub hin0 fun eq0 m7 heq0 =>
            wp_v2Ne32 (fun he0 => by
                have he0' : eq0 ≠ 0#32 := he0; rw [ite_eq_left he0'] at heq0
                exact hEnd (sp1, 1#32, ()) m7 heq0)
              fun he0z => ?_
        have he0z' : eq0 = 0#32 := he0z
        rw [ite_eq_right (Classical.not_not.mpr he0z')] at heq0
        refine wp_v2Rd64_off heq0 fun nt hnt =>
          wp_v2Ugt64 (fun hnt1 => ?_) (fun hntle => ?_)
        · have hnt1' : (1#64 : BitVec 64).ult nt = true := hnt1
          rw [ite_eq_left hnt1'] at hnt
          refine wp_v2Rd64_off hnt fun pool1 hp1 => ?_
          have hOff1 : (st + 136#64) + 1#64 * 8#64 = st + 144#64 := by bv_omega
          rw [← hOff1] at hp1
          refine wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_v2Rd64 hp1 fun in1 hin1 =>
            wp_v2Call1 hsub hin1 fun eq1 m8 heq1 =>
              wp_v2Ne32 (fun he1 => by
                  have he1' : eq1 ≠ 0#32 := he1; rw [ite_eq_left he1'] at heq1
                  exact hEnd (sp1, 1#32, ()) m8 heq1)
                (fun he1z => by
                  have he1z' : eq1 = 0#32 := he1z
                  rw [ite_eq_right (Classical.not_not.mpr he1z')] at heq1
                  exact hJ2 (sp1, 0#32, ()) m8 heq1)
        · have hntle' : (1#64 : BitVec 64).ult nt = false := hntle
          rw [ite_eq_right (by simp [hntle'])] at hnt
          exact hJ2 (sp1, 0#32, ()) m7 hnt
      · have ht4n' : tag ≠ 4#32 := ht4n; rw [ite_eq_right ht4n'] at htag
        refine wp_join_group (ts := [i64, i32]) Jnext (fun _ r ml' h => hJ2 r ml' h)
          fun _ hJ3 => wp_v2Eq32 (fun ht5 => ?_) (fun ht5n => ?_)
        · have ht5' : tag = 5#32 := ht5; rw [ite_eq_left ht5'] at htag
          refine wp_v2Add <| wp_v2Ugt64 (fun hov => by
              have hov' : (2048#64 : BitVec 64).ult (sp1 + 2#64) = true := hov
              rw [ite_eq_left hov'] at htag; exact hEnd (sp1, 2#32, ()) m5 htag)
            fun hok => ?_
          have hok' : (2048#64 : BitVec 64).ult (sp - 1#64 + 2#64) = false := hok
          rw [ite_eq_right (by simp [hok'])] at htag
          exact wp_v2Mul <| wp_v2Add <| wp_v2Call1 hsub htag fun c0 m6 hc0 =>
            wp_v2Wr64 hc0 fun m7 h1 => wp_v2Add <| wp_v2Mul <| wp_v2Add <|
              wp_v2Call1 hsub h1 fun c1 m8 hc1 => wp_v2Wr64 hc1 fun m9 h2 =>
                wp_v2Add <| hJ3 (sp1 + 2#64, 0#32, ()) m9 h2
        · have ht5n' : tag ≠ 5#32 := ht5n; rw [ite_eq_right ht5n'] at htag
          refine wp_join_group (ts := [i64, i32]) Jnext (fun _ r ml' h => hJ3 r ml' h)
            fun _ hJ4 => ?_
          refine wp_join_group (ts := [])
            (fun _ ml' =>
              if (2048#64 : BitVec 64).ult (sp1 + 2#64) = true then onDone 2#32 ml'
              else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun c1 m6 =>
                v2Wr64 (raw + sp1 * 8#64) c1 (fun m7 =>
                  v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun c2 m8 =>
                    v2Wr64 (raw + (sp1 + 1#64) * 8#64) c2
                      (v4IndHasAnyOccLoop Γc st raw onDone k' (sp1 + 2#64)) m8) m7) m6) ml')
            (fun _ _ ml' h67 =>
              wp_v2Add <| wp_v2Ugt64 (fun hov => by
                  have hov' : (2048#64 : BitVec 64).ult (sp1 + 2#64) = true := hov
                  rw [ite_eq_left hov'] at h67; exact hEnd (sp1, 2#32, ()) ml' h67)
                (fun hok => by
                  have hok' : (2048#64 : BitVec 64).ult (sp1 + 2#64) = false := hok
                  rw [ite_eq_right (by simp [hok'])] at h67
                  exact wp_v2Mul <| wp_v2Add <| wp_v2Call1 hsub h67 fun c1 m6 hc1 =>
                    wp_v2Wr64 hc1 fun m7 h1 => wp_v2Add <| wp_v2Mul <| wp_v2Add <|
                      wp_v2Call1 hsub h1 fun c2 m8 hc2 => wp_v2Wr64 hc2 fun m9 h2 =>
                        wp_v2Add <| hJ4 (sp1 + 2#64, 0#32, ()) m9 h2))
            fun _ hJ5 => wp_v2Eq32 (fun ht6 => by
                have ht6' : tag = 6#32 := ht6
                rw [ite_eq_left (Or.inl ht6')] at htag; exact hJ5 () m5 htag)
              (fun ht6n => wp_v2Eq32 (fun ht7 => by
                  have ht7' : tag = 7#32 := ht7
                  rw [ite_eq_left (Or.inr ht7')] at htag; exact hJ5 () m5 htag)
                fun ht7n => ?_)
          have ht67n : ¬ (tag = 6#32 ∨ tag = 7#32) := by
            rintro (rfl | rfl)
            · exact ht6n rfl
            · exact ht7n rfl
          rw [ite_eq_right ht67n] at htag
          refine wp_join_group (ts := [i64, i32]) Jnext (fun _ r ml' h => hJ4 r ml' h)
            fun _ hJ6 => wp_v2Eq32 (fun ht8 => ?_) (fun ht8n => ?_)
          · have ht8' : tag = 8#32 := ht8; rw [ite_eq_left ht8'] at htag
            refine wp_v2Add <| wp_v2Ugt64 (fun hov => by
                have hov' : (2048#64 : BitVec 64).ult (sp1 + 3#64) = true := hov
                rw [ite_eq_left hov'] at htag; exact hEnd (sp1, 2#32, ()) m5 htag)
              fun hok => ?_
            have hok' : (2048#64 : BitVec 64).ult (sp - 1#64 + 3#64) = false := hok
            rw [ite_eq_right (by simp [hok'])] at htag
            exact wp_v2Mul <| wp_v2Add <| wp_v2Call1 hsub htag fun c1 m6 hc1 =>
              wp_v2Wr64 hc1 fun m7 h1 => wp_v2Add <| wp_v2Mul <| wp_v2Add <|
                wp_v2Call1 hsub h1 fun c2 m8 hc2 => wp_v2Wr64 hc2 fun m9 h2 =>
                  wp_v2Add <| wp_v2Mul <| wp_v2Add <|
                    wp_v2Call1 hsub h2 fun c3 m10 hc3 => wp_v2Wr64 hc3 fun m11 h3 =>
                      wp_v2Add <| hJ6 (sp1 + 3#64, 0#32, ()) m11 h3
          · have ht8n' : tag ≠ 8#32 := ht8n; rw [ite_eq_right ht8n'] at htag
            refine wp_join_group (ts := [i64, i32]) Jnext (fun _ r ml' h => hJ6 r ml' h)
              fun _ hJ7 => wp_v2Eq32 (fun ht10 => ?_) (fun ht10n => ?_)
            · have ht10' : tag = 10#32 := ht10; rw [ite_eq_left ht10'] at htag
              refine wp_v2Add <| wp_v2Ugt64 (fun hov => by
                  have hov' : (2048#64 : BitVec 64).ult (sp1 + 1#64) = true := hov
                  rw [ite_eq_left hov'] at htag; exact hEnd (sp1, 2#32, ()) m5 htag)
                fun hok => ?_
              have hok' : (2048#64 : BitVec 64).ult (sp - 1#64 + 1#64) = false := hok
              rw [ite_eq_right (by simp [hok'])] at htag
              exact wp_v2Mul <| wp_v2Add <| wp_v2Call1 hsub htag fun c1 m6 hc1 =>
                wp_v2Wr64 hc1 fun m7 h1 => wp_v2Add <| hJ7 (sp1 + 1#64, 0#32, ()) m7 h1
            · have ht10n' : tag ≠ 10#32 := ht10n; rw [ite_eq_right ht10n'] at htag
              refine wp_join_group (ts := [i64, i32]) Jnext (fun _ r ml' h => hJ7 r ml' h)
                fun _ hJ8 => wp_v2Eq32 (fun ht11 => ?_) (fun ht11n => ?_)
              · have ht11' : tag = 11#32 := ht11; rw [ite_eq_left ht11'] at htag
                refine wp_v2Add <| wp_v2Ugt64 (fun hov => by
                    have hov' : (2048#64 : BitVec 64).ult (sp1 + 1#64) = true := hov
                    rw [ite_eq_left hov'] at htag; exact hEnd (sp1, 2#32, ()) m5 htag)
                  fun hok => ?_
                have hok' : (2048#64 : BitVec 64).ult (sp - 1#64 + 1#64) = false := hok
                rw [ite_eq_right (by simp [hok'])] at htag
                exact wp_v2Mul <| wp_v2Add <| wp_v2Call1 hsub htag fun c2 m6 hc2 =>
                  wp_v2Wr64 hc2 fun m7 h1 => wp_v2Add <| hJ8 (sp1 + 1#64, 0#32, ()) m7 h1
              · have ht11n' : tag ≠ 11#32 := ht11n; rw [ite_eq_right ht11n'] at htag
                exact hJ8 (sp1, 0#32, ()) m5 htag
    · rw [hgt'] at hbad; cases hbad
  · have hle' : (0#64 : BitVec 64).ult sp = false := hle
    rcases hStep with ⟨_, _, hbad, _⟩ | ⟨_, hd⟩
    · rw [hbad] at hle'; cases hle'
    · exact hEnd (sp, 0#32, ()) ml hd

/-! ## 2. Exact Mutual Occurrence Corollaries (`I_0` & `I_1`, `0` Leaks, `MR 156` Alignment) -/

/-- Semantic alignment with `MR 156`'s `v4Mut2HasOcc`: a `.const nm lvls` expression occurs in
`{it0, it1}` iff `nm == it0.name || nm == it1.name`. -/
theorem v4Mut2HasOcc_const_iff (it0 it1 : VInductType) (nm : VName) (lvls : List VLevel) :
    v4Mut2HasOcc it0 it1 (.const nm lvls) = (nm == it0.name || nm == it1.name) := rfl

/-- Semantic alignment with `MR 156`'s `v4Mut2HasOcc`: if `dom` mentions `it0` or `it1`, then
`∀ (x : dom), body` also mentions `it0` or `it1`. -/
theorem v4Mut2HasOcc_forallE_dom (it0 it1 : VInductType) (dom body : VExpr)
    (hdom : v4Mut2HasOcc it0 it1 dom = true) :
    v4Mut2HasOcc it0 it1 (.forallE dom body) = true := by
  simp only [v4Mut2HasOcc] at hdom ⊢
  simp only [VExpr.hasConst, hdom, Bool.true_or]

/-- Compiled `0`-leak mutual occurrence hit on `st->ind_name[0]`: when `e ≠ 0` is a non-scalar
`.const` (`tag = 4#32`) whose name matches `ind_name[0]` (`eq0 ≠ 0#32`), compiled
`lk_v4_ind_has_any_occ.body` frees its temporary stack (`c0_mheap_free`) and returns `1#32`
(`XPost := False`). -/
theorem lk_v4_ind_has_any_occ_const0_hit {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st e rt raw nm pool in0 : BitVec 64} {eq0 : BitVec 32}
    {m m1 m2 m3 m4 : Mem 64} {Q : Post [i32]}
    (heNe : e ≠ 0#64) (hrawNe : raw ≠ 0#64) (heq0 : eq0 ≠ 0#32)
    (hSc : v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun r m' => r = 0#32 ∧ m' = m1) m)
    (hRt : ∃ F, (cell64 st rt ⋆ F) m1)
    (hAlloc : v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 16384#64, ())
      (fun r m' => r = raw ∧ m' = m2) m1)
    (hSlot0 : ∃ v0 F, (cell64 raw v0 ⋆ F) m2 ∧
      (∀ m', (cell64 raw e ⋆ F) m' →
        (∃ Fp, (cell64 (st + 8#64) pool ⋆ Fp) m') ∧
        (∃ Fi, (cell64 (st + 136#64) in0 ⋆ Fi) m') ∧
        v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun r m'' => r = 0#32 ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_obj_tag" [i64] i32 (e, ()) (fun r m'' => r = 4#32 ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (e, 0#32, ())
          (fun r m'' => r = nm ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, nm, in0, ())
          (fun r m'' => r = eq0 ∧ m'' = m3) m'))
    (hFree : v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, raw, ()) (fun m' => m' = m4) m3)
    (hQ : Q (1#32, ()) m4) :
    Func.wp Γ lk_v4_ind_has_any_occ.body (st, e, ()) m Q (fun _ _ _ _ => False) := by
  refine lk_v4_ind_has_any_occ_wp hsub _ _ _ _ ?_
  dsimp only [v4IndHasAnyOccSpec]
  rw [ite_eq_right heNe]
  refine v2Call1_mono hSc fun sc _ ⟨h0, hm1⟩ => ?_
  subst h0; subst hm1; rw [ite_eq_right (by decide)]
  obtain ⟨Frt, hFrt⟩ := hRt
  refine ⟨rt, Frt, hFrt, v2Call1_mono hAlloc fun r _ ⟨hrEq, hm2⟩ => ?_⟩
  subst r; subst hm2; rw [ite_eq_right hrawNe]
  obtain ⟨v0, F0, hF0, hAfter⟩ := hSlot0
  refine ⟨v0, F0, hF0, fun m' hm' => ⟨1, ?_⟩⟩
  obtain ⟨⟨Fp, hFp⟩, ⟨Fi, hFi⟩, hSc2, hTag, hGet, hEq⟩ := hAfter m' hm'
  dsimp only [v4IndHasAnyOccLoop]
  rw [ite_eq_left (by decide)]
  have hAddr0 : raw + (1#64 - 1#64) * 8#64 = raw := by bv_omega
  refine ⟨e, F0, hAddr0.symm ▸ hm', ?_⟩
  dsimp only; rw [ite_eq_right heNe]
  refine v2Call1_mono hSc2 fun sc2 _ ⟨hsc2, hm'1⟩ => ?_
  subst hsc2; subst hm'1; rw [ite_eq_right (by decide)]
  refine v2Call1_mono hTag fun tg _ ⟨htg, hm'2⟩ => ?_
  subst htg; subst hm'2; rw [ite_eq_left rfl]
  refine v2Call1_mono hGet fun nm' _ ⟨hnm', hm'3⟩ => ?_
  subst hnm'; subst hm'3
  refine ⟨pool, Fp, hFp, in0, Fi, hFi, v2Call1_mono hEq fun eq0' _ ⟨heq', hm3⟩ => ?_⟩
  subst heq'; subst hm3; rw [ite_eq_left heq0]
  exact v4Call0_mono hFree fun m'' hm4 => hm4 ▸ hQ

/-- Compiled `0`-leak mutual occurrence hit on `st->ind_name[1]` (the SECOND mutual type `I_1`!):
when `st->ntypes = 2#64` (`1 < ntypes`), `e ≠ 0` is a non-scalar `.const` that misses
`ind_name[0]` (`eq0 = 0#32`) but matches `ind_name[1]` (`eq1 ≠ 0#32`), compiled
`lk_v4_ind_has_any_occ.body` frees its temporary stack (`c0_mheap_free`) and returns `1#32`
(`XPost := False`). -/
theorem lk_v4_ind_has_any_occ_const1_hit {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st e rt raw nm pool in0 in1 : BitVec 64} {eq1 : BitVec 32}
    {m m1 m2 m3 m4 : Mem 64} {Q : Post [i32]}
    (heNe : e ≠ 0#64) (hrawNe : raw ≠ 0#64) (heq1 : eq1 ≠ 0#32)
    (hSc : v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun r m' => r = 0#32 ∧ m' = m1) m)
    (hRt : ∃ F, (cell64 st rt ⋆ F) m1)
    (hAlloc : v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 16384#64, ())
      (fun r m' => r = raw ∧ m' = m2) m1)
    (hSlot0 : ∃ v0 F, (cell64 raw v0 ⋆ F) m2 ∧
      (∀ m', (cell64 raw e ⋆ F) m' →
        (∃ Fp, (cell64 (st + 8#64) pool ⋆ Fp) m') ∧
        (∃ Fi0, (cell64 (st + 136#64) in0 ⋆ Fi0) m') ∧
        (∃ Fnt, (cell64 (st + 56#64) 2#64 ⋆ Fnt) m') ∧
        (∃ Fi1, (cell64 (st + 144#64) in1 ⋆ Fi1) m') ∧
        v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun r m'' => r = 0#32 ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_obj_tag" [i64] i32 (e, ()) (fun r m'' => r = 4#32 ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (e, 0#32, ())
          (fun r m'' => r = nm ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, nm, in0, ())
          (fun r m'' => r = 0#32 ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, nm, in1, ())
          (fun r m'' => r = eq1 ∧ m'' = m3) m'))
    (hFree : v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, raw, ()) (fun m' => m' = m4) m3)
    (hQ : Q (1#32, ()) m4) :
    Func.wp Γ lk_v4_ind_has_any_occ.body (st, e, ()) m Q (fun _ _ _ _ => False) := by
  refine lk_v4_ind_has_any_occ_wp hsub _ _ _ _ ?_
  dsimp only [v4IndHasAnyOccSpec]
  rw [ite_eq_right heNe]
  refine v2Call1_mono hSc fun sc _ ⟨h0, hm1⟩ => ?_
  subst h0; subst hm1; rw [ite_eq_right (by decide)]
  obtain ⟨Frt, hFrt⟩ := hRt
  refine ⟨rt, Frt, hFrt, v2Call1_mono hAlloc fun r _ ⟨hrEq, hm2⟩ => ?_⟩
  subst r; subst hm2; rw [ite_eq_right hrawNe]
  obtain ⟨v0, F0, hF0, hAfter⟩ := hSlot0
  refine ⟨v0, F0, hF0, fun m' hm' => ⟨1, ?_⟩⟩
  obtain ⟨⟨Fp, hFp⟩, ⟨Fi0, hFi0⟩, ⟨Fnt, hFnt⟩, ⟨Fi1, hFi1⟩,
    hSc2, hTag, hGet, hEq0, hEq1⟩ := hAfter m' hm'
  dsimp only [v4IndHasAnyOccLoop]
  rw [ite_eq_left (by decide)]
  have hAddr0 : raw + (1#64 - 1#64) * 8#64 = raw := by bv_omega
  refine ⟨e, F0, hAddr0.symm ▸ hm', ?_⟩
  dsimp only; rw [ite_eq_right heNe]
  refine v2Call1_mono hSc2 fun sc2 _ ⟨hsc2, hm'1⟩ => ?_
  subst hsc2; subst hm'1; rw [ite_eq_right (by decide)]
  refine v2Call1_mono hTag fun tg _ ⟨htg, hm'2⟩ => ?_
  subst htg; subst hm'2; rw [ite_eq_left rfl]
  refine v2Call1_mono hGet fun nm' _ ⟨hnm', hm'3⟩ => ?_
  subst hnm'; subst hm'3
  refine ⟨pool, Fp, hFp, in0, Fi0, hFi0, v2Call1_mono hEq0 fun eq0' _ ⟨heq0', hm'4⟩ => ?_⟩
  subst heq0'; subst hm'4; rw [ite_eq_right (by decide)]
  refine ⟨2#64, Fnt, hFnt, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]
  refine ⟨pool, Fp, hFp, in1, Fi1, hFi1, v2Call1_mono hEq1 fun eq1' _ ⟨heq1', hm3⟩ => ?_⟩
  subst heq1'; subst hm3; rw [ite_eq_left heq1]
  exact v4Call0_mono hFree fun m'' hm4 => hm4 ▸ hQ

/-- Compiled `0`-leak miss on a `.const` matching neither `st->ind_name[0]` nor `st->ind_name[1]`
when `st->ntypes = 2#64`: frees its temporary stack (`c0_mheap_free`) and returns `0#32`
(`XPost := False`). -/
theorem lk_v4_ind_has_any_occ_const_miss {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st e rt raw nm pool in0 in1 : BitVec 64}
    {m m1 m2 m3 m4 : Mem 64} {Q : Post [i32]}
    (heNe : e ≠ 0#64) (hrawNe : raw ≠ 0#64)
    (hSc : v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun r m' => r = 0#32 ∧ m' = m1) m)
    (hRt : ∃ F, (cell64 st rt ⋆ F) m1)
    (hAlloc : v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 16384#64, ())
      (fun r m' => r = raw ∧ m' = m2) m1)
    (hSlot0 : ∃ v0 F, (cell64 raw v0 ⋆ F) m2 ∧
      (∀ m', (cell64 raw e ⋆ F) m' →
        (∃ Fp, (cell64 (st + 8#64) pool ⋆ Fp) m') ∧
        (∃ Fi0, (cell64 (st + 136#64) in0 ⋆ Fi0) m') ∧
        (∃ Fnt, (cell64 (st + 56#64) 2#64 ⋆ Fnt) m') ∧
        (∃ Fi1, (cell64 (st + 144#64) in1 ⋆ Fi1) m') ∧
        v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun r m'' => r = 0#32 ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_obj_tag" [i64] i32 (e, ()) (fun r m'' => r = 4#32 ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (e, 0#32, ())
          (fun r m'' => r = nm ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, nm, in0, ())
          (fun r m'' => r = 0#32 ∧ m'' = m') m' ∧
        v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, nm, in1, ())
          (fun r m'' => r = 0#32 ∧ m'' = m3) m'))
    (hFree : v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, raw, ()) (fun m' => m' = m4) m3)
    (hQ : Q (0#32, ()) m4) :
    Func.wp Γ lk_v4_ind_has_any_occ.body (st, e, ()) m Q (fun _ _ _ _ => False) := by
  refine lk_v4_ind_has_any_occ_wp hsub _ _ _ _ ?_
  dsimp only [v4IndHasAnyOccSpec]
  rw [ite_eq_right heNe]
  refine v2Call1_mono hSc fun sc _ ⟨h0, hm1⟩ => ?_
  subst h0; subst hm1; rw [ite_eq_right (by decide)]
  obtain ⟨Frt, hFrt⟩ := hRt
  refine ⟨rt, Frt, hFrt, v2Call1_mono hAlloc fun r _ ⟨hrEq, hm2⟩ => ?_⟩
  subst r; subst hm2; rw [ite_eq_right hrawNe]
  obtain ⟨v0, F0, hF0, hAfter⟩ := hSlot0
  refine ⟨v0, F0, hF0, fun m' hm' => ⟨1, ?_⟩⟩
  obtain ⟨⟨Fp, hFp⟩, ⟨Fi0, hFi0⟩, ⟨Fnt, hFnt⟩, ⟨Fi1, hFi1⟩,
    hSc2, hTag, hGet, hEq0, hEq1⟩ := hAfter m' hm'
  dsimp only [v4IndHasAnyOccLoop]
  rw [ite_eq_left (by decide)]
  have hAddr0 : raw + (1#64 - 1#64) * 8#64 = raw := by bv_omega
  refine ⟨e, F0, hAddr0.symm ▸ hm', ?_⟩
  dsimp only; rw [ite_eq_right heNe]
  refine v2Call1_mono hSc2 fun sc2 _ ⟨hsc2, hm'1⟩ => ?_
  subst hsc2; subst hm'1; rw [ite_eq_right (by decide)]
  refine v2Call1_mono hTag fun tg _ ⟨htg, hm'2⟩ => ?_
  subst htg; subst hm'2; rw [ite_eq_left rfl]
  refine v2Call1_mono hGet fun nm' _ ⟨hnm', hm'3⟩ => ?_
  subst hnm'; subst hm'3
  refine ⟨pool, Fp, hFp, in0, Fi0, hFi0, v2Call1_mono hEq0 fun eq0' _ ⟨heq0', hm'4⟩ => ?_⟩
  subst heq0'; subst hm'4; rw [ite_eq_right (by decide)]
  refine ⟨2#64, Fnt, hFnt, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]
  refine ⟨pool, Fp, hFp, in1, Fi1, hFi1, v2Call1_mono hEq1 fun eq1' _ ⟨heq1', hm3⟩ => ?_⟩
  subst heq1'; subst hm3; rw [ite_eq_right (by decide)]
  exact ⟨by decide, v4Call0_mono hFree fun m'' hm4 => hm4 ▸ hQ⟩

/-! ## 3. Compiled `Func.wp` for `lk_v4_ind_is_valid_app_i` (`0` Leaks) -/

/-- `APP`-spine unwind loop CPS spec in `lk_v4_ind_is_valid_app_i`. -/
@[expose] def v4IndValidAppUnwind (Γc : Env) (st : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → Mem 64 → Prop) (onRet0 : Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, cnt, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ()) (fun sc m1 =>
        if sc = 0#32 then
          v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tg m2 =>
            tg ≠ 5#32 ∧ onDone cur cnt m2) m1
        else onDone cur cnt m1) m
  | k + 1, cur, cnt, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ()) (fun sc m1 =>
        if sc = 0#32 then
          v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tg m2 =>
            if tg = 5#32 then
              if cnt.ult 64#64 = false then onRet0 m2
              else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun arg m3 =>
                v2Wr64 (st + 2896#64 + cnt * 8#64) arg (fun m4 =>
                  v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 0#32, ()) (fun fn m5 =>
                    v4IndValidAppUnwind Γc st onDone onRet0 k fn (cnt + 1#64) m5) m4) m3) m2
            else onDone cur cnt m2) m1
        else onDone cur cnt m1) m

/-- In-place `tmp_args[lo..hi)` reversal loop CPS spec in `lk_v4_ind_is_valid_app_i`. -/
@[expose] def v4IndValidAppRev (st : BitVec 64) (onDone : Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, lo, hi, m => (lo + 1#64).ult hi = false ∧ onDone m
  | k + 1, lo, hi, m =>
      if (lo + 1#64).ult hi = true then
        let hi1 := hi - 1#64
        v2Rd64 (st + 2896#64 + lo * 8#64) (fun sw =>
          v2Rd64 (st + 2896#64 + hi1 * 8#64) (fun r =>
            v2Wr64 (st + 2896#64 + lo * 8#64) r
              (v2Wr64 (st + 2896#64 + hi1 * 8#64) sw
                (v4IndValidAppRev st onDone k (lo + 1#64) hi1)))) m
      else onDone m

/-- Parameter equality loop CPS spec (`i < st->nparams`) in `lk_v4_ind_is_valid_app_i`. -/
@[expose] def v4IndValidAppParams (Γc : Env) (st : BitVec 64)
    (onDone : BitVec 64 → Mem 64 → Prop) (onRet : BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m => v2Rd64 (st + 48#64) (fun np m1 => i.ult np = false ∧ onDone i m1) m
  | k + 1, i, m =>
      v2Rd64 (st + 48#64) (fun np m1 =>
        if i.ult np = true then
          v2Rd64 st (fun rt =>
            v2Rd64 (st + 8#64) (fun pool =>
              v2Rd64 (st + 400#64 + i * 8#64) (fun pi =>
                v2Rd64 (st + 2896#64 + i * 8#64) (fun ai =>
                  v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, pi, ai, ())
                    (fun peq m2 =>
                      if peq = 2#32 then onRet 2#32 m2
                      else if peq = 0#32 then onRet 0#32 m2
                      else v4IndValidAppParams Γc st onDone onRet k (i + 1#64) m2))))) m1
        else onDone i m1) m

/-- Index non-occurrence & copy loop CPS spec (`i < cnt`) in `lk_v4_ind_is_valid_app_i`. -/
@[expose] def v4IndValidAppIdxs (Γc : Env) (st cnt out_idxs : BitVec 64) (Q : Post [i32]) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m => i.ult cnt = false ∧ Q (1#32, ()) m
  | k + 1, i, m =>
      if i.ult cnt = true then
        v2Rd64 (st + 2896#64 + i * 8#64) (fun ai =>
          v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, ai, ()) (fun ho m1 =>
            if ho = 2#32 then Q (2#32, ()) m1
            else if ho ≠ 0#32 then Q (0#32, ()) m1
            else if out_idxs = 0#64 then
              v4IndValidAppIdxs Γc st cnt out_idxs Q k (i + 1#64) m1
            else
              v2Rd64 (st + 48#64) (fun np =>
                v2Rd64 (st + 2896#64 + i * 8#64) (fun ai2 =>
                  v2Wr64 (out_idxs + (i - np) * 8#64) ai2
                    (v4IndValidAppIdxs Γc st cnt out_idxs Q k (i + 1#64)))) m1)) m
      else Q (1#32, ()) m

/-- Full CPS total-safety spec for `lk_v4_ind_is_valid_app_i(st, t, tidx, out_idxs)`
(`XPost := False`, `0` leaks). -/
@[expose] def v4IndIsValidAppISpec (Γc : Env) : Spec [i64, i64, i64, i64] [i32] :=
  fun (st, t, tidx, out_idxs, ()) m Q _ =>
    v2Rd64 (st + 56#64) (fun nt =>
      if tidx.ult nt = false then Q (0#32, ())
      else v2Rd64 (st + 48#64) (fun np0 =>
        v2Rd64 (st + 248#64 + tidx * 8#64) (fun ni0 m0 =>
          ∃ k1, v4IndValidAppUnwind Γc st
            (fun cur cnt m1 =>
              if cnt ≠ np0 + ni0 then Q (0#32, ()) m1
              else ∃ k2, v4IndValidAppRev st (fun m2 =>
                v2Rd64 st (fun rt =>
                  v2Rd64 (st + 8#64) (fun pool =>
                    v2Rd64 (st + 216#64 + tidx * 8#64) (fun ic =>
                      v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, cur, ic, ())
                        (fun heq m3 =>
                          if heq = 2#32 then Q (2#32, ()) m3
                          else if heq = 0#32 then Q (0#32, ()) m3
                          else ∃ k3, v4IndValidAppParams Γc st
                            (fun iEnd m4 =>
                              ∃ k4, v4IndValidAppIdxs Γc st cnt out_idxs Q k4 iEnd m4)
                            (fun r m4 => Q (r, ()) m4) k3 0#64 m3)))) m2) k2 0#64 cnt m1)
            (Q (0#32, ())) k1 t 0#64 m0))) m

/-- Compiled FrameCalc WP for `lk_v4_ind_is_valid_app_i(st, t, tidx, out_idxs)`
(`XPost := False`, `0` leaks). -/
theorem lk_v4_ind_is_valid_app_i_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v4IndIsValidAppISpec Γc xs m Q X →
      Func.wp Γ lk_v4_ind_is_valid_app_i.body xs m Q X := by
  dsimp [lk_v4_ind_is_valid_app_i]; rintro ⟨st, t, tidx, out_idxs, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v4_ind_is_valid_app_i_body; dsimp only [v4IndIsValidAppISpec] at h
  refine wp_v2Rd64_off h fun nt hnt =>
    wp_v2Uge64 (fun hge => by
        have hge' : tidx.ult nt = false := hge; rw [ite_eq_left hge'] at hnt; exact hnt)
      fun hlt => ?_
  have hlt' : ¬ (tidx.ult nt = false) := by simp [hlt]
  rw [ite_eq_right hlt'] at hnt
  refine wp_v2Rd64_off hnt fun np0 h0 => wp_v2Rd64_arr h0 fun ni0 ⟨k1, hk1⟩ =>
    wp_v2Add <| ?_
  let Pdone : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun cur cnt m1 =>
    if cnt ≠ np0 + ni0 then Q (0#32, ()) m1
    else ∃ k2, v4IndValidAppRev st (fun m2 =>
      v2Rd64 st (fun rt =>
        v2Rd64 (st + 8#64) (fun pool =>
          v2Rd64 (st + 216#64 + tidx * 8#64) (fun ic =>
            v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, cur, ic, ())
              (fun heq m3 =>
                if heq = 2#32 then Q (2#32, ()) m3
                else if heq = 0#32 then Q (0#32, ()) m3
                else ∃ k3, v4IndValidAppParams Γc st
                  (fun iEnd m4 =>
                    ∃ k4, v4IndValidAppIdxs Γc st cnt out_idxs Q k4 iEnd m4)
                  (fun r m4 => Q (r, ()) m4) k3 0#64 m3)))) m2) k2 0#64 cnt m1
  refine wp_loop_group (ts := [i64, i64])
    (fun k xs ml => v4IndValidAppUnwind Γc st Pdone (Q (0#32, ())) k xs.1 xs.2.1 ml)
    ?_ (fun _ hJ => hJ k1 (t, 0#64, ()) m hk1)
  intro _ k ⟨cur, cnt, ⟨⟩⟩ ml ih hU
  refine wp_join_group (ts := []) (fun _ m1 => Pdone cur cnt m1) ?_ ?_
  · rintro _ ⟨⟩ m1 hd
    dsimp only [Pdone] at hd
    refine wp_v2Ne64v (fun hne => by
        have hne' : cnt ≠ np0 + ni0 := hne; rw [ite_eq_left hne'] at hd; exact hd)
      fun heq => ?_
    have heq' : cnt = np0 + ni0 := heq
    rw [ite_eq_right (Classical.not_not.mpr heq')] at hd
    rcases hd with ⟨k2, hk2⟩
    let PafterRev : Mem 64 → Prop := fun m2 =>
      v2Rd64 st (fun rt =>
        v2Rd64 (st + 8#64) (fun pool =>
          v2Rd64 (st + 216#64 + tidx * 8#64) (fun ic =>
            v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, cur, ic, ())
              (fun heq m3 =>
                if heq = 2#32 then Q (2#32, ()) m3
                else if heq = 0#32 then Q (0#32, ()) m3
                else ∃ k3, v4IndValidAppParams Γc st
                  (fun iEnd m4 =>
                    ∃ k4, v4IndValidAppIdxs Γc st cnt out_idxs Q k4 iEnd m4)
                  (fun r m4 => Q (r, ()) m4) k3 0#64 m3)))) m2
    refine wp_loop_group (ts := [i64, i64])
      (fun kr xs mr => v4IndValidAppRev st PafterRev kr xs.1 xs.2.1 mr)
      ?_ (fun _ hJ => hJ k2 (0#64, cnt, ()) m1 hk2)
    intro _ kr ⟨lo, hi, ⟨⟩⟩ mr ihR hR
    have hRStep :
        (∃ kr', kr' < kr ∧ (lo + 1#64).ult hi = true ∧
          v4IndValidAppRev st PafterRev (kr' + 1) lo hi mr) ∨
        ((lo + 1#64).ult hi = false ∧ PafterRev mr) := by
      cases kr with
      | zero => exact Or.inr hR
      | succ kr' =>
        by_cases hltR : (lo + 1#64).ult hi = true
        · exact Or.inl ⟨kr', Nat.lt_succ_self _, hltR, hR⟩
        · dsimp only [v4IndValidAppRev] at hR; rw [ite_eq_right hltR] at hR
          exact Or.inr ⟨Bool.eq_false_iff.mpr hltR, hR⟩
    refine wp_v2Add <| wp_v2Ult64 (fun hltR => ?_) (fun hgeR => ?_)
    · have hltR' : (lo + 1#64).ult hi = true := hltR
      rcases hRStep with ⟨kr', hltKr, _, hRB⟩ | ⟨hbad, _⟩
      · dsimp only [v4IndValidAppRev] at hRB; rw [ite_eq_left hltR'] at hRB
        exact wp_v2Sub <| wp_v2Rd64_arr hRB fun sw h1 =>
          wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_v2Rd64_arr h1 fun rv h2 =>
            wp_v2Wr64 h2 fun _ h3 => wp_v2Wr64_arr h3 fun mr' h4 =>
              wp_v2Add <| ihR kr' (lo + 1#64, hi - 1#64, ()) mr' hltKr h4
      · rw [hltR'] at hbad; cases hbad
    · have hgeR' : (lo + 1#64).ult hi = false := hgeR
      rcases hRStep with ⟨_, _, hbad, _⟩ | ⟨_, ha⟩
      · rw [hbad] at hgeR'; cases hgeR'
      · dsimp only [PafterRev] at ha
        refine wp_v2Rd64 ha fun rt h1 => wp_v2Rd64_off h1 fun pool h2 =>
          wp_v2Rd64_arr h2 fun ic h3 => wp_v2Call1 hsub h3 fun heqV m3 h4 =>
            wp_v2Eq32 (fun h2v => by
                have h2v' : heqV = 2#32 := h2v; rw [ite_eq_left h2v'] at h4; exact h4)
              (fun h2n => wp_v2Eq32 (fun h0v => by
                  have h2n' : heqV ≠ 2#32 := h2n; have h0v' : heqV = 0#32 := h0v
                  rw [ite_eq_right h2n', ite_eq_left h0v'] at h4; exact h4)
                fun h0n => ?_)
        have h2n' : heqV ≠ 2#32 := h2n; have h0n' : heqV ≠ 0#32 := h0n
        rw [ite_eq_right h2n', ite_eq_right h0n'] at h4
        rcases h4 with ⟨k3, hk3⟩
        let PafterP : BitVec 64 → Mem 64 → Prop := fun iEnd m4 =>
          ∃ k4, v4IndValidAppIdxs Γc st cnt out_idxs Q k4 iEnd m4
        refine wp_loop_group (ts := [i64])
          (fun kp xs mp => v4IndValidAppParams Γc st PafterP (fun r m' => Q (r, ()) m') kp xs.1 mp)
          ?_ (fun _ hJ => hJ k3 (0#64, ()) m3 hk3)
        intro _ kp ⟨i, ⟨⟩⟩ mp ihP hP
        have hPStep :
            v2Rd64 (st + 48#64) (fun np mp1 =>
              (∃ kp', kp' < kp ∧ i.ult np = true ∧
                v2Rd64 st (fun rt2 =>
                  v2Rd64 (st + 8#64) (fun pool2 =>
                    v2Rd64 (st + 400#64 + i * 8#64) (fun pi =>
                      v2Rd64 (st + 2896#64 + i * 8#64) (fun ai =>
                        v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32
                          (rt2, pool2, pi, ai, ()) (fun peq m2 =>
                            if peq = 2#32 then Q (2#32, ()) m2
                            else if peq = 0#32 then Q (0#32, ()) m2
                            else v4IndValidAppParams Γc st PafterP
                              (fun r m' => Q (r, ()) m') kp' (i + 1#64) m2))))) mp1) ∨
              (i.ult np = false ∧ PafterP i mp1)) mp := by
          cases kp with
          | zero => exact v2Rd64_mono hP fun _ _ h => Or.inr h
          | succ kp' =>
            refine v2Rd64_mono hP fun np mp1 h => ?_
            by_cases hltP : i.ult np = true
            · rw [ite_eq_left hltP] at h; exact Or.inl ⟨kp', Nat.lt_succ_self _, hltP, h⟩
            · rw [ite_eq_right hltP] at h; exact Or.inr ⟨Bool.eq_false_iff.mpr hltP, h⟩
        refine wp_v2Rd64_off hPStep fun np hPnp => wp_v2Ult64 (fun hltP => ?_) (fun hgeP => ?_)
        · rcases hPnp with ⟨kp', hltKp, _, hPB⟩ | ⟨hbad, _⟩
          · refine wp_v2Rd64 hPB fun rt2 h1 => wp_v2Rd64_off h1 fun pool2 h2 =>
              wp_v2Rd64_arr h2 fun pi h3 => wp_v2Rd64_arr h3 fun ai h4 =>
                wp_v2Call1 hsub h4 fun peq m4 h5 =>
                  wp_v2Eq32 (fun h2v => by
                      have h2v' : peq = 2#32 := h2v; rw [ite_eq_left h2v'] at h5; exact h5)
                    (fun h2n => wp_v2Eq32 (fun h0v => by
                        have h2n' : peq ≠ 2#32 := h2n; have h0v' : peq = 0#32 := h0v
                        rw [ite_eq_right h2n', ite_eq_left h0v'] at h5; exact h5)
                      fun h0n => ?_)
            have h2n' : peq ≠ 2#32 := h2n; have h0n' : peq ≠ 0#32 := h0n
            rw [ite_eq_right h2n', ite_eq_right h0n'] at h5
            exact wp_v2Add <| ihP kp' (i + 1#64, ()) m4 hltKp h5
          · rw [hltP] at hbad; cases hbad
        · rcases hPnp with ⟨_, _, hbad, _⟩ | ⟨_, ⟨k4, hk4⟩⟩
          · rw [hbad] at hgeP; cases hgeP
          · refine wp_loop_group (ts := [i64])
              (fun ki xs mi => v4IndValidAppIdxs Γc st cnt out_idxs Q ki xs.1 mi)
              ?_ (fun _ hJ => hJ k4 (i, ()) mp hk4)
            intro _ ki ⟨idx, ⟨⟩⟩ mi ihI hI
            have hIStep :
                (∃ ki', ki' < ki ∧ idx.ult cnt = true ∧
                  v4IndValidAppIdxs Γc st cnt out_idxs Q (ki' + 1) idx mi) ∨
                (idx.ult cnt = false ∧ Q (1#32, ()) mi) := by
              cases ki with
              | zero => exact Or.inr hI
              | succ ki' =>
                by_cases hltI : idx.ult cnt = true
                · exact Or.inl ⟨ki', Nat.lt_succ_self _, hltI, hI⟩
                · dsimp only [v4IndValidAppIdxs] at hI; rw [ite_eq_right hltI] at hI
                  exact Or.inr ⟨Bool.eq_false_iff.mpr hltI, hI⟩
            refine wp_v2Ult64 (fun hltI => ?_) (fun hgeI => ?_)
            · rcases hIStep with ⟨ki', hltKi, _, hIB⟩ | ⟨hbad, _⟩
              · dsimp only [v4IndValidAppIdxs] at hIB; rw [ite_eq_left hltI] at hIB
                refine wp_v2Rd64_arr hIB fun ai h1 =>
                  wp_v2Call1 hsub h1 fun ho m4 h2 =>
                    wp_v2Eq32 (fun h2v => by
                        have h2v' : ho = 2#32 := h2v; rw [ite_eq_left h2v'] at h2; exact h2)
                      (fun h2n => wp_v2Ne32 (fun hne0 => by
                          have h2n' : ho ≠ 2#32 := h2n; have hne0' : ho ≠ 0#32 := hne0
                          rw [ite_eq_right h2n', ite_eq_left hne0'] at h2; exact h2)
                        fun h0v => ?_)
                have h2n' : ho ≠ 2#32 := h2n; have h0v' : ho = 0#32 := h0v
                rw [ite_eq_right h2n', ite_eq_right (Classical.not_not.mpr h0v')] at h2
                refine wp_join_group (ts := [])
                  (fun _ m5 => v4IndValidAppIdxs Γc st cnt out_idxs Q ki' (idx + 1#64) m5)
                  (fun _ _ m5 h5 => wp_v2Add <| ihI ki' (idx + 1#64, ()) m5 hltKi h5)
                  fun _ hJ => wp_v2Ne64 (fun hon => by
                      have hon' : out_idxs ≠ 0#64 := hon
                      rw [ite_eq_right hon'] at h2
                      exact wp_v2Rd64_off h2 fun np2 h3 => wp_v2Sub <| wp_v2Mul <| wp_v2Add <|
                        wp_v2Rd64_arr h3 fun ai2 h4 => wp_v2Wr64 h4 fun m5 h5 => hJ () m5 h5)
                    (fun ho0 => by
                      have ho0' : out_idxs = 0#64 := ho0
                      rw [ite_eq_left ho0'] at h2; exact hJ () m4 h2)
              · rw [hltI] at hbad; cases hbad
            · rcases hIStep with ⟨_, _, hbad, _⟩ | ⟨_, hq⟩
              · rw [hbad] at hgeI; cases hgeI
              · exact hq
  · intro _ hExit
    cases k with
    | zero =>
      refine wp_v2Call1 hsub hU fun sc m1 hsc =>
        wp_v2Eq32 (fun hs0 => ?_) (fun hsn => ?_)
      · have hs0' : sc = 0#32 := hs0; rw [ite_eq_left hs0'] at hsc
        refine wp_v2Call1 hsub hsc fun tg m2 ⟨htgn, hd⟩ =>
          wp_v2Eq32 (fun ht5 => False.elim (htgn ht5)) (fun _ => hExit () m2 hd)
      · have hsn' : sc ≠ 0#32 := hsn; rw [ite_eq_right hsn'] at hsc
        exact hExit () m1 hsc
    | succ k' =>
      dsimp only [v4IndValidAppUnwind] at hU
      refine wp_v2Call1 hsub hU fun sc m1 hsc =>
        wp_v2Eq32 (fun hs0 => ?_) (fun hsn => ?_)
      · have hs0' : sc = 0#32 := hs0; rw [ite_eq_left hs0'] at hsc
        refine wp_v2Call1 hsub hsc fun tg m2 htg =>
          wp_v2Eq32 (fun ht5 => ?_) (fun ht5n => ?_)
        · have ht5' : tg = 5#32 := ht5; rw [ite_eq_left ht5'] at htg
          refine wp_v2Uge64 (fun hge => by
              have hge' : cnt.ult 64#64 = false := hge; rw [ite_eq_left hge'] at htg; exact htg)
            fun hlt => ?_
          have hlt0 : cnt.ult 64#64 = true := hlt
          have hlt' : ¬ (cnt.ult 64#64 = false) := by simp [hlt0]
          rw [ite_eq_right hlt'] at htg
          exact wp_v2Add <| wp_v2Mul <| wp_v2Add <|
            wp_v2Call1 hsub htg fun arg m3 harg => wp_v2Wr64 harg fun m4 h4 =>
              wp_v2Add <| wp_v2Call1 hsub h4 fun fn m5 hfn =>
                ih k' (fn, cnt + 1#64, ()) m5 (Nat.lt_succ_self _) hfn
        · have ht5n' : tg ≠ 5#32 := ht5n; rw [ite_eq_right ht5n'] at htg
          exact hExit () m2 htg
      · have hsn' : sc ≠ 0#32 := hsn; rw [ite_eq_right hsn'] at hsc
        exact hExit () m1 hsc

/-! ## 4. Compiled `Func.wp` for `lk_v4_ind_check_positivity` & Negative Mutual Rejection -/

/-- Cleanup epilogue CPS spec for `lk_v4_ind_check_positivity`: clamps `steps >= 256 ∧ rc = 0`
to `13#32` (`LK_V2_AD_OTHER`), `lk_dec`s `cur ≠ 0`, restores `st->lctx.{head, num_indices}`
(offsets `328`, `336`), `lk_dec`s `old_h`, and returns `rc1`. -/
@[expose] def v4IndPosTail (Γc : Env) (st rt sh sn : BitVec 64) (Q : Post [i32])
    (cur steps : BitVec 64) (rc : BitVec 32) (m : Mem 64) : Prop :=
  let rc1 : BitVec 32 := if steps.ult 256#64 = false ∧ rc = 0#32 then 13#32 else rc
  let restore : Mem 64 → Prop := fun m1 =>
    v2Rd64 (st + 328#64) (fun oldH =>
      v2Wr64 (st + 328#64) sh (v2Wr64 (st + 336#64) sn
        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (rc1, ()))))) m1
  if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => restore) m
  else restore m

/-- Inner `j < st->ntypes` valid-application search loop CPS spec in
`lk_v4_ind_check_positivity`. -/
@[expose] def v4IndPosMatchLoop (Γc : Env) (st cur : BitVec 64)
    (onMatch : BitVec 32 → Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, j, m =>
      v2Rd64 (st + 56#64) (fun nt m1 => j.ult nt = false ∧ onMatch 13#32 m1) m
  | k + 1, j, m =>
      v2Rd64 (st + 56#64) (fun nt m1 =>
        if j.ult nt = true then
          v2Call1 Γc "lk_v4_ind_is_valid_app_i" [i64, i64, i64, i64] i32
            (st, cur, j, 0#64, ()) (fun vid m2 =>
              if vid = 2#32 then onMatch 15#32 m2
              else if vid ≠ 0#32 then onMatch 0#32 m2
              else v4IndPosMatchLoop Γc st cur onMatch k (j + 1#64) m2) m1
        else onMatch 13#32 m1) m

/-- Outer `steps < 256` loop CPS spec for `lk_v4_ind_check_positivity(st, t)`. -/
@[expose] def v4IndPosLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, steps, m => steps.ult 256#64 = false ∧ onDone cur steps 0#32 m
  | k + 1, cur, steps, m =>
      if steps.ult 256#64 = true then
        v2Call1 Γc "lk_v4_ind_tc_whnf" [i64, i64] i64 (st, cur, ()) (fun w m1 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m2 =>
            if w = 0#64 then v2Rd32 (st + 116#64) (fun te => onDone 0#64 steps te) m2
            else v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, w, ()) (fun ho m3 =>
              if ho = 2#32 then onDone w steps 15#32 m3
              else if ho = 0#32 then onDone w steps 0#32 m3
              else v2Call1 Γc "lk_obj_tag" [i64] i32 (w, ()) (fun tag m4 =>
                if tag = 7#32 then
                  v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ()) (fun dom m5 =>
                    v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, dom, ()) (fun dho m6 =>
                      if dho = 2#32 then onDone w steps 15#32 m6
                      else if dho ≠ 0#32 then onDone w steps 13#32 m6
                      else v2Call1 Γc "lk_v4_ind_mk_local_for" [i64, i64] i64 (st, w, ())
                        (fun loc m7 =>
                          if loc = 0#64 then onDone w steps 15#32 m7
                          else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 2#32, ()) (fun bd m8 =>
                            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64
                              (rt, bd, loc, ()) (fun nxt m9 =>
                                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) (fun _ m10 =>
                                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m11 =>
                                    if nxt = 0#64 then onDone 0#64 steps 15#32 m11
                                    else v4IndPosLoop Γc st rt onDone k nxt (steps + 1#64) m11)
                                    m10) m9) m8) m7) m6) m5) m4
                else ∃ km, v4IndPosMatchLoop Γc st w
                  (fun rcM m5 => onDone w steps rcM m5) km 0#64 m4) m3) m2) m1) m
      else onDone cur steps 0#32 m

/-- Full CPS total-safety spec for `lk_v4_ind_check_positivity(st, t)` (`XPost := False`,
`0` leaks). -/
@[expose] def v4IndCheckPositivitySpec (Γc : Env) : Spec [i64, i64] [i32] :=
  fun (st, t, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Rd64 (st + 328#64) (fun sh =>
        v2Rd64 (st + 336#64) (fun sn =>
          v2Call0 Γc "lk_inc" [i64] (sh, ()) (fun m1 =>
            v2Call0 Γc "lk_inc" [i64] (t, ()) (fun m2 =>
              ∃ k, v4IndPosLoop Γc st rt (v4IndPosTail Γc st rt sh sn Q) k t 0#64 m2) m1)))) m

/-- Compiled FrameCalc WP for `lk_v4_ind_check_positivity(st, t)` (`XPost := False`, `0` leaks):
zero-grind direct stepper restoring `st->lctx` and releasing `cur` & `old_h` on every exit. -/
theorem lk_v4_ind_check_positivity_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v4IndCheckPositivitySpec Γc xs m Q X →
      Func.wp Γ lk_v4_ind_check_positivity.body xs m Q X := by
  dsimp [lk_v4_ind_check_positivity]; rintro ⟨st, t, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v4_ind_check_positivity_body; dsimp only [v4IndCheckPositivitySpec] at h
  refine wp_v2Rd64 h fun rt h1 => wp_v2Rd64_off h1 fun sh h2 => wp_v2Rd64_off h2 fun sn h3 =>
    wp_v2Call0 hsub h3 fun m1 h4 => wp_v2Call0 hsub h4 fun m2 ⟨k0, hk0⟩ => ?_
  let Ptail := v4IndPosTail Γc st rt sh sn Q
  refine wp_join_group (ts := [i64, i32, i64]) (fun r m3 => Ptail r.1 r.2.2.1 r.2.1 m3) ?_ ?_
  · rintro _ ⟨cur, rc, steps, ⟨⟩⟩ m3 ht
    dsimp only [Ptail, v4IndPosTail] at ht
    let rc1 : BitVec 32 := if steps.ult 256#64 = false ∧ rc = 0#32 then 13#32 else rc
    refine wp_join_group (ts := [i32]) (fun r m4 => r.1 = rc1 ∧ m4 = m3) ?_ ?_
    · rintro _ ⟨rcf, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      refine wp_join_group (ts := []) (fun _ m4 =>
          v2Rd64 (st + 328#64) (fun oldH =>
            v2Wr64 (st + 328#64) sh (v2Wr64 (st + 336#64) sn
              (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (rc1, ()))))) m4)
        (by rintro _ ⟨⟩ m4 hr
            exact wp_v2Rd64_off hr fun oldH h5 => wp_v2Wr64_off h5 fun _ h6 =>
              wp_v2Wr64_off h6 fun _ h7 => wp_v2Call hsub h7 fun _ _ hq => hq)
        fun _ hJ => wp_v2Ne64 (fun hcn => by
            have hcn' : cur ≠ 0#64 := hcn; rw [ite_eq_left hcn'] at ht
            exact wp_v2Call hsub ht fun _ m4 hr => hJ () m4 hr)
          (fun hc0 => by
            have hc0' : cur = 0#64 := hc0
            rw [ite_eq_right (Classical.not_not.mpr hc0')] at ht; exact hJ () _ ht)
    · intro _ hJ
      exact wp_v2Uge64 (fun hge =>
          wp_v2Eq32 (fun hrc0 => by
              have hge' : steps.ult 256#64 = false := hge; have hrc0' : rc = 0#32 := hrc0
              exact hJ (13#32, ()) m3 ⟨by simp [rc1, hge', hrc0'], rfl⟩)
            (fun hrcn => by
              have hrcn' : rc ≠ 0#32 := hrcn
              exact hJ (rc, ()) m3 ⟨by simp [rc1, hrcn'], rfl⟩))
        (fun hlt => by
          have hlt' : steps.ult 256#64 = true := hlt
          exact hJ (rc, ()) m3 ⟨by simp [rc1, hlt'], rfl⟩)
  · intro _ hDone
    refine wp_loop_group (ts := [i64, i64])
      (fun k xs ml => v4IndPosLoop Γc st rt Ptail k xs.1 xs.2.1 ml)
      ?_ (fun _ hJ => hJ k0 (t, 0#64, ()) m2 hk0)
    intro _ k ⟨cur, steps, ⟨⟩⟩ ml ih hL
    have hStep :
        (∃ k', k' < k ∧ steps.ult 256#64 = true ∧
          v4IndPosLoop Γc st rt Ptail (k' + 1) cur steps ml) ∨
        (steps.ult 256#64 = false ∧ Ptail cur steps 0#32 ml) := by
      cases k with
      | zero => exact Or.inr hL
      | succ k' =>
        by_cases hlt : steps.ult 256#64 = true
        · exact Or.inl ⟨k', Nat.lt_succ_self _, hlt, hL⟩
        · dsimp only [v4IndPosLoop] at hL; rw [ite_eq_right hlt] at hL
          exact Or.inr ⟨Bool.eq_false_iff.mpr hlt, hL⟩
    refine wp_v2Ult64i (fun hlt => ?_) (fun hge => ?_)
    · have hlt' : steps.ult 256#64 = true := hlt
      rcases hStep with ⟨k', hltK, _, hB⟩ | ⟨hbad, _⟩
      · dsimp only [v4IndPosLoop] at hB; rw [ite_eq_left hlt'] at hB
        refine wp_v2Call1 hsub hB fun w m3 h3 => wp_v2Call hsub h3 fun _ m4 h4 =>
          wp_v2Eq64 (fun hw0 => by
              have hw0' : w = 0#64 := hw0; rw [ite_eq_left hw0'] at h4
              exact wp_v2Rd32_off h4 fun te h5 => hDone (0#64, te, steps, ()) m4 h5)
            fun hwn => ?_
        have hwn' : w ≠ 0#64 := hwn; rw [ite_eq_right hwn'] at h4
        refine wp_v2Call1 hsub h4 fun ho m5 h5 =>
          wp_v2Eq32 (fun ho2 => by
              have ho2' : ho = 2#32 := ho2; rw [ite_eq_left ho2'] at h5
              exact hDone (w, 15#32, steps, ()) m5 h5)
            (fun ho2n => wp_v2Eq32 (fun ho0 => by
                have ho2n' : ho ≠ 2#32 := ho2n; have ho0' : ho = 0#32 := ho0
                rw [ite_eq_right ho2n', ite_eq_left ho0'] at h5
                exact hDone (w, 0#32, steps, ()) m5 h5)
              fun ho0n => ?_)
        have ho2n' : ho ≠ 2#32 := ho2n; have ho0n' : ho ≠ 0#32 := ho0n
        rw [ite_eq_right ho2n', ite_eq_right ho0n'] at h5
        refine wp_v2Call1 hsub h5 fun tag m6 h6 =>
          wp_v2Eq32 (fun ht7 => ?_) (fun ht7n => ?_)
        · have ht7' : tag = 7#32 := ht7; rw [ite_eq_left ht7'] at h6
          refine wp_v2Call1 hsub h6 fun dom m7 h7 =>
            wp_v2Call1 hsub h7 fun dho m8 h8 =>
              wp_v2Eq32 (fun hd2 => by
                  have hd2' : dho = 2#32 := hd2; rw [ite_eq_left hd2'] at h8
                  exact hDone (w, 15#32, steps, ()) m8 h8)
                (fun hd2n => wp_v2Ne32 (fun hdn0 => by
                    have hd2n' : dho ≠ 2#32 := hd2n; have hdn0' : dho ≠ 0#32 := hdn0
                    rw [ite_eq_right hd2n', ite_eq_left hdn0'] at h8
                    exact hDone (w, 13#32, steps, ()) m8 h8)
                  fun hd0 => ?_)
          have hd2n' : dho ≠ 2#32 := hd2n; have hd0' : dho = 0#32 := hd0
          rw [ite_eq_right hd2n', ite_eq_right (Classical.not_not.mpr hd0')] at h8
          refine wp_v2Call1 hsub h8 fun loc m9 h9 =>
            wp_v2Eq64 (fun hl0 => by
                have hl0' : loc = 0#64 := hl0; rw [ite_eq_left hl0'] at h9
                exact hDone (w, 15#32, steps, ()) m9 h9)
              fun hln => ?_
          have hln' : loc ≠ 0#64 := hln; rw [ite_eq_right hln'] at h9
          refine wp_v2Call1 hsub h9 fun bd m10 h10 =>
            wp_v2Call1 hsub h10 fun nxt m11 h11 =>
              wp_v2Call hsub h11 fun _ m12 h12 =>
                wp_v2Call hsub h12 fun _ m13 h13 =>
                  wp_v2Eq64 (fun hn0 => by
                      have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at h13
                      exact hDone (0#64, 15#32, steps, ()) m13 h13)
                    fun hnn => ?_
          have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at h13
          exact wp_v2Add <| ih k' (nxt, steps + 1#64, ()) m13 hltK h13
        · have ht7n' : tag ≠ 7#32 := ht7n; rw [ite_eq_right ht7n'] at h6
          rcases h6 with ⟨km0, hkm0⟩
          refine wp_join_group (ts := [i32, i32, i64])
            (fun r m7 => Ptail w steps (if r.2.1 = 0#32 then 13#32 else r.1) m7)
            (fun _ r m7 hM =>
              wp_join_group (ts := [i32])
                (fun r2 m8 => Ptail w steps r2.1 m8)
                (fun _ r2 m8 hP => hDone (w, r2.1, steps, ()) m8 hP)
                fun _ hJ => wp_v2Eq32 (fun hm0 => by
                    have hm0' : r.2.1 = 0#32 := hm0; rw [ite_eq_left hm0'] at hM
                    exact hJ (13#32, ()) m7 hM)
                  (fun hmn => by
                    have hmn' : r.2.1 ≠ 0#32 := hmn; rw [ite_eq_right hmn'] at hM
                    exact hJ (r.1, ()) m7 hM))
            fun _ hMExit => ?_
          refine wp_loop_group (ts := [i64])
            (fun km xs mm => v4IndPosMatchLoop Γc st w (fun rcM m' => Ptail w steps rcM m') km
              xs.1 mm)
            ?_ (fun _ hJ => hJ km0 (0#64, ()) m6 hkm0)
          intro _ km ⟨j, ⟨⟩⟩ mm ihM hM
          have hMStep :
              v2Rd64 (st + 56#64) (fun nt mm1 =>
                (∃ km', km' < km ∧ j.ult nt = true ∧
                  v2Call1 Γc "lk_v4_ind_is_valid_app_i" [i64, i64, i64, i64] i32
                    (st, w, j, 0#64, ()) (fun vid m7 =>
                      if vid = 2#32 then Ptail w steps 15#32 m7
                      else if vid ≠ 0#32 then Ptail w steps 0#32 m7
                      else v4IndPosMatchLoop Γc st w (fun rcM m' => Ptail w steps rcM m')
                        km' (j + 1#64) m7) mm1) ∨
                (j.ult nt = false ∧ Ptail w steps 13#32 mm1)) mm := by
            cases km with
            | zero => exact v2Rd64_mono hM fun _ _ h => Or.inr h
            | succ km' =>
              refine v2Rd64_mono hM fun nt mm1 h => ?_
              by_cases hltM : j.ult nt = true
              · rw [ite_eq_left hltM] at h; exact Or.inl ⟨km', Nat.lt_succ_self _, hltM, h⟩
              · rw [ite_eq_right hltM] at h; exact Or.inr ⟨Bool.eq_false_iff.mpr hltM, h⟩
          refine wp_v2Rd64_off hMStep fun nt hMnt =>
            wp_v2Ult64 (fun hltM => ?_) (fun hgeM => ?_)
          · rcases hMnt with ⟨km', hltKm, _, hMB⟩ | ⟨hbad, _⟩
            · refine wp_v2Call1 hsub hMB fun vid m7 h7 =>
                wp_v2Eq32 (fun hv2 => by
                    have hv2' : vid = 2#32 := hv2; rw [ite_eq_left hv2'] at h7
                    exact hMExit (15#32, 1#32, j, ()) m7 (by simpa using h7))
                  (fun hv2n => wp_v2Ne32 (fun hvn0 => by
                      have hv2n' : vid ≠ 2#32 := hv2n; have hvn0' : vid ≠ 0#32 := hvn0
                      rw [ite_eq_right hv2n', ite_eq_left hvn0'] at h7
                      exact hMExit (0#32, 1#32, j, ()) m7 (by simpa using h7))
                    fun hv0 => ?_)
              have hv2n' : vid ≠ 2#32 := hv2n; have hv0' : vid = 0#32 := hv0
              rw [ite_eq_right hv2n', ite_eq_right (Classical.not_not.mpr hv0')] at h7
              exact wp_v2Add <| ihM km' (j + 1#64, ()) m7 hltKm h7
            · rw [hltM] at hbad; cases hbad
          · rcases hMnt with ⟨_, _, hbad, _⟩ | ⟨_, hfail⟩
            · rw [hbad] at hgeM; cases hgeM
            · exact hMExit (0#32, 0#32, j, ()) mm (by simpa using hfail)
      · rw [hlt'] at hbad; cases hbad
    · have hge' : steps.ult 256#64 = false := hge
      rcases hStep with ⟨_, _, hbad, _⟩ | ⟨_, hd⟩
      · rw [hbad] at hge'; cases hge'
      · exact hDone (cur, 0#32, steps, ()) ml hd

/-- Compiled negative-occurrence rejection theorem for `lk_v4_ind_check_positivity(st, t)`:
whenever WHNF `w ≠ 0` contains a mutual occurrence (`ho ∉ {0, 2}`), has tag `7#32` (`FORALLE`),
and its domain `dom = lk_ctor_get(w, 1)` ALSO contains a mutual occurrence (`dho ∉ {0, 2}` —
whether `I_0` or `I_1`!), compiled `lk_v4_ind_check_positivity.body` frees `t`, `w`, and `old_h`,
restores `st->lctx.{head, num_indices}`, and returns `13#32` (`LK_V2_AD_OTHER`) with `0` leaks
and `XPost := False`. -/
theorem lk_v4_ind_check_positivity_rejects_neg_domain {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st t rt sh sn w dom oldH : BitVec 64} {ho dho : BitVec 32}
    {m m1 m2 m3 m4 m5 m6 m7 m8 m9 : Mem 64} {Q : Post [i32]}
    (hwNe : w ≠ 0#64) (hho0 : ho ≠ 0#32) (hho2 : ho ≠ 2#32)
    (hdho0 : dho ≠ 0#32) (hdho2 : dho ≠ 2#32)
    (hRt : ∃ F, (cell64 st rt ⋆ F) m)
    (hSh : ∃ F, (cell64 (st + 328#64) sh ⋆ F) m)
    (hSn : ∃ F, (cell64 (st + 336#64) sn ⋆ F) m)
    (hIncSh : v2Call0 Γc "lk_inc" [i64] (sh, ()) (fun m' => m' = m1) m)
    (hIncT : v2Call0 Γc "lk_inc" [i64] (t, ()) (fun m' => m' = m2) m1)
    (hWhnf : v2Call1 Γc "lk_v4_ind_tc_whnf" [i64, i64] i64 (st, t, ())
      (fun r m' => r = w ∧ m' = m3) m2)
    (hDecT : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, t, ()) (fun _ m' => m' = m4) m3)
    (hOccW : v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, w, ())
      (fun r m' => r = ho ∧ m' = m5) m4)
    (hTag : v2Call1 Γc "lk_obj_tag" [i64] i32 (w, ()) (fun r m' => r = 7#32 ∧ m' = m6) m5)
    (hDom : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ())
      (fun r m' => r = dom ∧ m' = m7) m6)
    (hOccDom : v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, dom, ())
      (fun r m' => r = dho ∧ m' = m8) m7)
    (hDecW : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m' => m' = m9) m8)
    (hRestore : ∃ vSn F,
      (cell64 (st + 328#64) oldH ⋆ cell64 (st + 336#64) vSn ⋆ F) m9 ∧
      (∀ m10, (cell64 (st + 328#64) sh ⋆ cell64 (st + 336#64) sn ⋆ F) m10 →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (13#32, ())) m10)) :
    Func.wp Γ lk_v4_ind_check_positivity.body (st, t, ()) m Q (fun _ _ _ _ => False) := by
  refine lk_v4_ind_check_positivity_wp hsub _ _ _ _ ?_
  obtain ⟨Frt, hFrt⟩ := hRt; obtain ⟨Fsh, hFsh⟩ := hSh; obtain ⟨Fsn, hFsn⟩ := hSn
  refine ⟨rt, Frt, hFrt, sh, Fsh, hFsh, sn, Fsn, hFsn, ?_⟩
  refine v4Call0_mono hIncSh fun _ hm1 => ?_
  subst hm1
  refine v4Call0_mono hIncT fun _ hm2 => ?_
  subst hm2
  refine ⟨1, ?_⟩
  dsimp only [v4IndPosLoop]
  rw [ite_eq_left (by decide)]
  refine v2Call1_mono hWhnf fun w' _ ⟨hwEq, hm3⟩ => ?_
  subst hwEq; subst hm3
  refine v2Call_mono hDecT fun _ _ hm4 => ?_
  subst hm4; rw [ite_eq_right hwNe]
  refine v2Call1_mono hOccW fun ho' _ ⟨hhoEq, hm5⟩ => ?_
  subst hhoEq; subst hm5; rw [ite_eq_right hho2, ite_eq_right hho0]
  refine v2Call1_mono hTag fun tg _ ⟨htg, hm6⟩ => ?_
  subst htg; subst hm6; rw [ite_eq_left rfl]
  refine v2Call1_mono hDom fun dom' _ ⟨hdomEq, hm7⟩ => ?_
  subst hdomEq; subst hm7
  refine v2Call1_mono hOccDom fun dho' _ ⟨hdhoEq, hm8⟩ => ?_
  subst hdhoEq; subst hm8; rw [ite_eq_right hdho2, ite_eq_left hdho0]
  dsimp only [v4IndPosTail]
  rw [ite_eq_left hwNe]
  refine v2Call_mono hDecW fun _ _ hm9 => ?_
  subst hm9
  have hRc : (if (0#64 : BitVec 64).ult 256#64 = false ∧ 13#32 = 0#32 then 13#32 else 13#32) =
      13#32 := by decide
  rw [hRc]
  exact v4RestoreLctxStep hRestore

/-- Negative mutual occurrence `(I_1 -> False) -> I_0` (`I_1` negatively inside domain of an
`I_0` constructor field): rejected BOTH by compiled `lk_v4_ind_check_positivity` (`13#32`,
`0` leaks, `XPost := False`) AND by `MR 156`'s `v4Mut2HasOcc` / `¬ v4Mut2IsPosField` /
`v4Mut2Ind_rejects_neg_mutual`! -/
theorem lk_v4_ind_check_positivity_rejects_neg_mutual_I1_in_I0 {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st t rt sh sn w dom oldH : BitVec 64} {ho dho : BitVec 32}
    {m m1 m2 m3 m4 m5 m6 m7 m8 m9 : Mem 64} {Q : Post [i32]}
    (hwNe : w ≠ 0#64) (hho0 : ho ≠ 0#32) (hho2 : ho ≠ 2#32)
    (hdho0 : dho ≠ 0#32) (hdho2 : dho ≠ 2#32)
    (hRt : ∃ F, (cell64 st rt ⋆ F) m)
    (hSh : ∃ F, (cell64 (st + 328#64) sh ⋆ F) m)
    (hSn : ∃ F, (cell64 (st + 336#64) sn ⋆ F) m)
    (hIncSh : v2Call0 Γc "lk_inc" [i64] (sh, ()) (fun m' => m' = m1) m)
    (hIncT : v2Call0 Γc "lk_inc" [i64] (t, ()) (fun m' => m' = m2) m1)
    (hWhnf : v2Call1 Γc "lk_v4_ind_tc_whnf" [i64, i64] i64 (st, t, ())
      (fun r m' => r = w ∧ m' = m3) m2)
    (hDecT : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, t, ()) (fun _ m' => m' = m4) m3)
    (hOccW : v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, w, ())
      (fun r m' => r = ho ∧ m' = m5) m4)
    (hTag : v2Call1 Γc "lk_obj_tag" [i64] i32 (w, ()) (fun r m' => r = 7#32 ∧ m' = m6) m5)
    (hDom : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ())
      (fun r m' => r = dom ∧ m' = m7) m6)
    (hOccDom : v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, dom, ())
      (fun r m' => r = dho ∧ m' = m8) m7)
    (hDecW : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m' => m' = m9) m8)
    (hRestore : ∃ vSn F,
      (cell64 (st + 328#64) oldH ⋆ cell64 (st + 336#64) vSn ⋆ F) m9 ∧
      (∀ m10, (cell64 (st + 328#64) sh ⋆ cell64 (st + 336#64) sn ⋆ F) m10 →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (13#32, ())) m10)) :
    Func.wp Γ lk_v4_ind_check_positivity.body (st, t, ()) m Q (fun _ _ _ _ => False) ∧
    v4Mut2HasOcc v4NegAType v4NegBType
      (.forallE (.const v4NameNegB []) (.const stdFalseName [])) = true ∧
    ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegB []) (.const stdFalseName [])) ∧
    ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegB []) (.sort .zero)) := by
  have hWp := lk_v4_ind_check_positivity_rejects_neg_domain hsub hwNe hho0 hho2 hdho0 hdho2
    hRt hSh hSn hIncSh hIncT hWhnf hDecT hOccW hTag hDom hOccDom hDecW hRestore
  have hOccF : v4Mut2HasOcc v4NegAType v4NegBType
      (.forallE (.const v4NameNegB []) (.const stdFalseName [])) = true := by decide
  have hParseF : v4Mut2NegMutualDecl.parseRecField 0
      (.forallE (.const v4NameNegB []) (.const stdFalseName [])) = none := by decide
  have hNotPosF : ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegB []) (.const stdFalseName [])) := by
    rintro (h1 | h2)
    · rw [hOccF] at h1; exact Bool.noConfusion h1
    · rw [hParseF] at h2; exact Bool.noConfusion h2
  exact ⟨hWp, hOccF, hNotPosF, v4Mut2Ind_rejects_neg_mutual.2.2.1⟩

/-- Negative mutual occurrence `(I_0 -> Prop) -> I_1` (`I_0` negatively inside domain of an
`I_1` constructor field): rejected BOTH by compiled `lk_v4_ind_check_positivity` (`13#32`,
`0` leaks, `XPost := False`) AND by `MR 156`'s `v4Mut2HasOcc` / `¬ v4Mut2IsPosField`! -/
theorem lk_v4_ind_check_positivity_rejects_neg_mutual_I0_in_I1 {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st t rt sh sn w dom oldH : BitVec 64} {ho dho : BitVec 32}
    {m m1 m2 m3 m4 m5 m6 m7 m8 m9 : Mem 64} {Q : Post [i32]}
    (hwNe : w ≠ 0#64) (hho0 : ho ≠ 0#32) (hho2 : ho ≠ 2#32)
    (hdho0 : dho ≠ 0#32) (hdho2 : dho ≠ 2#32)
    (hRt : ∃ F, (cell64 st rt ⋆ F) m)
    (hSh : ∃ F, (cell64 (st + 328#64) sh ⋆ F) m)
    (hSn : ∃ F, (cell64 (st + 336#64) sn ⋆ F) m)
    (hIncSh : v2Call0 Γc "lk_inc" [i64] (sh, ()) (fun m' => m' = m1) m)
    (hIncT : v2Call0 Γc "lk_inc" [i64] (t, ()) (fun m' => m' = m2) m1)
    (hWhnf : v2Call1 Γc "lk_v4_ind_tc_whnf" [i64, i64] i64 (st, t, ())
      (fun r m' => r = w ∧ m' = m3) m2)
    (hDecT : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, t, ()) (fun _ m' => m' = m4) m3)
    (hOccW : v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, w, ())
      (fun r m' => r = ho ∧ m' = m5) m4)
    (hTag : v2Call1 Γc "lk_obj_tag" [i64] i32 (w, ()) (fun r m' => r = 7#32 ∧ m' = m6) m5)
    (hDom : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ())
      (fun r m' => r = dom ∧ m' = m7) m6)
    (hOccDom : v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, dom, ())
      (fun r m' => r = dho ∧ m' = m8) m7)
    (hDecW : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m' => m' = m9) m8)
    (hRestore : ∃ vSn F,
      (cell64 (st + 328#64) oldH ⋆ cell64 (st + 336#64) vSn ⋆ F) m9 ∧
      (∀ m10, (cell64 (st + 328#64) sh ⋆ cell64 (st + 336#64) sn ⋆ F) m10 →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (13#32, ())) m10)) :
    Func.wp Γ lk_v4_ind_check_positivity.body (st, t, ()) m Q (fun _ _ _ _ => False) ∧
    v4Mut2HasOcc v4NegAType v4NegBType
      (.forallE (.const v4NameNegA []) (.sort .zero)) = true ∧
    ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegA []) (.sort .zero)) := by
  have hWp := lk_v4_ind_check_positivity_rejects_neg_domain hsub hwNe hho0 hho2 hdho0 hdho2
    hRt hSh hSn hIncSh hIncT hWhnf hDecT hOccW hTag hDom hOccDom hDecW hRestore
  have hOccA : v4Mut2HasOcc v4NegAType v4NegBType
      (.forallE (.const v4NameNegA []) (.sort .zero)) = true := by decide
  have hParseA : v4Mut2NegMutualDecl.parseRecField 0
      (.forallE (.const v4NameNegA []) (.sort .zero)) = none := by decide
  have hNotPosA : ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegA []) (.sort .zero)) := by
    rintro (h1 | h2)
    · rw [hOccA] at h1; exact Bool.noConfusion h1
    · rw [hParseA] at h2; exact Bool.noConfusion h2
  exact ⟨hWp, hOccA, hNotPosA⟩

/-- Compiled positive mutual acceptance corollary for `lk_v4_ind_check_positivity(st, t)`:
when `st->ntypes = 2#64`, WHNF `w ≠ 0` is a non-`FORALLE` application matching `I_1` (`j = 1`,
after `j = 0` returns `0#32` and `j = 1` returns `1#32`), compiled `lk_v4_ind_check_positivity`
releases `t`, `w`, and `old_h`, restores `lctx`, and returns `0#32` (`LK_V2_AD_OK`) with `0`
leaks (`XPost := False`). -/
theorem lk_v4_ind_check_positivity_accepts_mut_I1 {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st t rt sh sn w oldH : BitVec 64} {ho tg : BitVec 32}
    {m m1 m2 m3 m4 m5 m6 m7 m8 m9 : Mem 64} {Q : Post [i32]}
    (hwNe : w ≠ 0#64) (hho0 : ho ≠ 0#32) (hho2 : ho ≠ 2#32) (htg7 : tg ≠ 7#32)
    (hRt : ∃ F, (cell64 st rt ⋆ F) m)
    (hSh : ∃ F, (cell64 (st + 328#64) sh ⋆ F) m)
    (hSn : ∃ F, (cell64 (st + 336#64) sn ⋆ F) m)
    (hIncSh : v2Call0 Γc "lk_inc" [i64] (sh, ()) (fun m' => m' = m1) m)
    (hIncT : v2Call0 Γc "lk_inc" [i64] (t, ()) (fun m' => m' = m2) m1)
    (hWhnf : v2Call1 Γc "lk_v4_ind_tc_whnf" [i64, i64] i64 (st, t, ())
      (fun r m' => r = w ∧ m' = m3) m2)
    (hDecT : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, t, ()) (fun _ m' => m' = m4) m3)
    (hOccW : v2Call1 Γc "lk_v4_ind_has_any_occ" [i64, i64] i32 (st, w, ())
      (fun r m' => r = ho ∧ m' = m5) m4)
    (hTag : v2Call1 Γc "lk_obj_tag" [i64] i32 (w, ()) (fun r m' => r = tg ∧ m' = m6) m5)
    (hNt0 : ∃ F, (cell64 (st + 56#64) 2#64 ⋆ F) m6)
    (hApp0 : v2Call1 Γc "lk_v4_ind_is_valid_app_i" [i64, i64, i64, i64] i32
      (st, w, 0#64, 0#64, ()) (fun r m' => r = 0#32 ∧ m' = m7) m6)
    (hNt1 : ∃ F, (cell64 (st + 56#64) 2#64 ⋆ F) m7)
    (hApp1 : v2Call1 Γc "lk_v4_ind_is_valid_app_i" [i64, i64, i64, i64] i32
      (st, w, 1#64, 0#64, ()) (fun r m' => r = 1#32 ∧ m' = m8) m7)
    (hDecW : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m' => m' = m9) m8)
    (hRestore : ∃ vSn F,
      (cell64 (st + 328#64) oldH ⋆ cell64 (st + 336#64) vSn ⋆ F) m9 ∧
      (∀ m10, (cell64 (st + 328#64) sh ⋆ cell64 (st + 336#64) sn ⋆ F) m10 →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (0#32, ())) m10)) :
    Func.wp Γ lk_v4_ind_check_positivity.body (st, t, ()) m Q (fun _ _ _ _ => False) := by
  refine lk_v4_ind_check_positivity_wp hsub _ _ _ _ ?_
  obtain ⟨Frt, hFrt⟩ := hRt; obtain ⟨Fsh, hFsh⟩ := hSh; obtain ⟨Fsn, hFsn⟩ := hSn
  refine ⟨rt, Frt, hFrt, sh, Fsh, hFsh, sn, Fsn, hFsn, ?_⟩
  refine v4Call0_mono hIncSh fun _ hm1 => ?_
  subst hm1
  refine v4Call0_mono hIncT fun _ hm2 => ?_
  subst hm2
  refine ⟨1, ?_⟩
  dsimp only [v4IndPosLoop]
  rw [ite_eq_left (by decide)]
  refine v2Call1_mono hWhnf fun w' _ ⟨hwEq, hm3⟩ => ?_
  subst hwEq; subst hm3
  refine v2Call_mono hDecT fun _ _ hm4 => ?_
  subst hm4; rw [ite_eq_right hwNe]
  refine v2Call1_mono hOccW fun ho' _ ⟨hhoEq, hm5⟩ => ?_
  subst hhoEq; subst hm5; rw [ite_eq_right hho2, ite_eq_right hho0]
  refine v2Call1_mono hTag fun tg' _ ⟨htgEq, hm6⟩ => ?_
  subst htgEq; subst hm6; rw [ite_eq_right htg7]
  refine ⟨2, ?_⟩
  obtain ⟨Fnt0, hFnt0⟩ := hNt0
  refine ⟨2#64, Fnt0, hFnt0, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]
  refine v2Call1_mono hApp0 fun v0 _ ⟨hv0, hm7⟩ => ?_
  subst hv0; subst hm7
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  obtain ⟨Fnt1, hFnt1⟩ := hNt1
  refine ⟨2#64, Fnt1, hFnt1, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]
  refine v2Call1_mono hApp1 fun v1 _ ⟨hv1, hm8⟩ => ?_
  subst hv1; subst hm8
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  dsimp only [v4IndPosTail]
  rw [ite_eq_left hwNe]
  refine v2Call_mono hDecW fun _ _ hm9 => ?_
  subst hm9
  have hRc : (if (0#64 : BitVec 64).ult 256#64 = false ∧ 0#32 = 0#32 then 13#32 else 0#32) =
      0#32 := by decide
  rw [hRc]
  exact v4RestoreLctxStep hRestore

end

#assert_std3 V4SpecMono
#assert_std3 v4IndHasAnyOccLoop
#assert_std3 v4IndHasAnyOccSpec
#assert_std3 v4IndHasAnyOccLoop_mono
#assert_std3 v4IndHasAnyOccSpec_mono
#assert_std3 lk_v4_ind_has_any_occ_wp
#assert_std3 v4Mut2HasOcc_const_iff
#assert_std3 v4Mut2HasOcc_forallE_dom
#assert_std3 lk_v4_ind_has_any_occ_const0_hit
#assert_std3 lk_v4_ind_has_any_occ_const1_hit
#assert_std3 lk_v4_ind_has_any_occ_const_miss
#assert_std3 v4IndValidAppUnwind
#assert_std3 v4IndValidAppRev
#assert_std3 v4IndValidAppParams
#assert_std3 v4IndValidAppIdxs
#assert_std3 v4IndIsValidAppISpec
#assert_std3 lk_v4_ind_is_valid_app_i_wp
#assert_std3 v4IndPosTail
#assert_std3 v4IndPosMatchLoop
#assert_std3 v4IndPosLoop
#assert_std3 v4IndCheckPositivitySpec
#assert_std3 lk_v4_ind_check_positivity_wp
#assert_std3 lk_v4_ind_check_positivity_rejects_neg_domain
#assert_std3 lk_v4_ind_check_positivity_rejects_neg_mutual_I1_in_I0
#assert_std3 lk_v4_ind_check_positivity_rejects_neg_mutual_I0_in_I1
#assert_std3 lk_v4_ind_check_positivity_accepts_mut_I1

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWpPos
