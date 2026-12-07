/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.vibesat_card_refute
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.vibesat_card_uf_find
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Src.Cardinality
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.PassHelpers
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.StageExprs
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Pass1
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Pass23
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Pass4
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `vibesat_card_refute`
(`Vibesat.Proofs.Cardinality.vibesat_card_refute`)

Composes the verified stage proofs (`Pass1`, `Pass23`, `Pass4`) with the preamble and Stage-0
initialization loop to verify `vibesat_card_refute_body` against `vibesatCardRefuteSpec`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality
open LeanQbe.T.Examples.Vibesat.Src.Cardinality

private structure Stage0St where
  u : BitVec 64
  par : List (BitVec 32)
  csz : List (BitVec 32)
  deg : List (BitVec 32)
  seen : List (BitVec 32)
  pused : List (BitVec 32)

/-- FrameCalc WP soundness proof for `vibesat_card_refute` against `vibesatCardRefuteSpec`. -/
public theorem vibesat_card_refute_wp (Γ : Env)
    (hFind : Γ.Has "vibesat_card_uf_find" vibesatCardUfFindSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, vibesatCardRefuteSpec a m Q X → Func.wp Γ vibesat_card_refute_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hGeom, hb, hl, hSparse, hl0, hm, hQ⟩
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hCvLt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hMvLt; omega
  rcases hSparse with ⟨F_cur, hBase⟩
  have hw := hBase.witness
  have hDense0 := hBase.dense_zero
  have hSparseRec : SearchSparseInv F0 h vs := ⟨F_cur, hBase⟩
  have hRet1Self : Q (1#64, ()) m :=
    hQ 1#64 h vs m rfl hb hl (.inl rfl) rfl hl0 (fun _ => ⟨rfl, hSparseRec⟩)
      (fun h20 => by cases h20) hm
  have hRet20Init : h.inconsistent ≠ 0#64 → Q (20#64, ()) m := by
    intro hinc
    have hUnsat : F0.Unsat := hw.ext_sound.2 (hw.inconsistent_sound hinc)
    exact hQ 20#64 h vs m rfl hb hl (.inr rfl) rfl hl0
      (fun h1 => by cases h1)
      (fun _ => ⟨hUnsat, hinc, fun h0 => absurd h0 hinc⟩) hm
  have hWatches : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := hw.watches
    unfold ModeWatchesInv at hmw
    simp only [hDense0, ↓reduceIte] at hmw
    exact hmw
  -- Helper: reassemble SearchPrepMem and apply hQ on return 1ULL
  have mkRet1 : ∀ par csz deg seen pused trTail m',
      trTail.length = 2 * h.max_vars.toNat - 2 * h.cur_vars.toNat →
      par.length = 2 * h.max_vars.toNat →
      csz.length = 2 * h.max_vars.toNat →
      deg.length = 2 * h.max_vars.toNat →
      seen.length = h.cur_vars.toNat →
      pused.length = h.cur_vars.toNat →
      (CardMem hp h vs par csz deg seen pused ⋆ CardFrame hp h ext vs trTail R) m' →
      Q (1#64, ()) m' := by
    intro par csz deg seen pused trTail m' htl hpL hcL hdL hsL hpuL hm'
    obtain ⟨vs', hl', hSp', hm''⟩ :=
      card_merge_ret1 hb hl hSparseRec hpL hcL hdL hsL hpuL htl hm'
    exact hQ 1#64 h vs' m' rfl hb hl' (.inl rfl) rfl hl0 (fun _ => ⟨rfl, hSp'⟩)
      (fun h20 => by cases h20) hm''
  -- Helper: reassemble SearchPrepMem and apply hQ on return 20ULL
  have mkRet20 : ∀ par csz deg seen pused trTail m',
      F0.Unsat →
      trTail.length = 2 * h.max_vars.toNat - 2 * h.cur_vars.toNat →
      par.length = 2 * h.max_vars.toNat →
      csz.length = 2 * h.max_vars.toNat →
      deg.length = 2 * h.max_vars.toNat →
      seen.length = h.cur_vars.toNat →
      pused.length = h.cur_vars.toNat →
      (CardMem hp (h.set_inconsistent 1#64) vs par csz deg seen pused ⋆
        CardFrame hp h ext vs trTail R) m' →
      Q (20#64, ()) m' := by
    intro par csz deg seen pused trTail m' hUnsat htl hpL hcL hdL hsL hpuL hm'
    obtain ⟨vs', hcfg', hb', hl', hm''⟩ :=
      card_merge_ret20 (hp := hp) (ext := ext) (R := R) (m' := m') hb hl hpL hcL hdL hsL hpuL htl
        (by exact hm')
    exact hQ 20#64 (h.set_inconsistent 1#64) vs' m' hcfg' hb' hl' (.inr rfl) rfl hl0
      (fun h1 => by cases h1)
      (fun _ => ⟨hUnsat, show (1#64 : BitVec 64) ≠ 0#64 by decide, fun _ => rfl⟩) hm''
  -- Carve CardMem ⋆ CardFrame from SearchPrepMem ⋆ R
  let seenInit := vs.tarjan_reach.take h.cur_vars.toNat
  let pusedInit := (vs.tarjan_reach.drop h.cur_vars.toNat).take h.cur_vars.toNat
  let trTail := vs.tarjan_reach.drop (2 * h.cur_vars.toNat)
  have htrL : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hl .tarjan_reach (by decide)
  have hseenIL : seenInit.length = h.cur_vars.toNat := by dsimp only [seenInit]; simp [htrL]; omega
  have hpusedIL : pusedInit.length = h.cur_vars.toNat := by
    dsimp only [pusedInit]; simp [htrL]; omega
  have htrTailL : trTail.length = 2 * h.max_vars.toNat - 2 * h.cur_vars.toNat := by
    dsimp only [trTail]; simp [htrL]
  have hmCarved : (CardMem hp h vs vs.work_stk1 vs.work_stk2 vs.wsort seenInit pusedInit ⋆
      CardFrame hp h ext vs trTail R) m :=
    card_carve hb hl hm
  clear hm
  have hparIL : vs.work_stk1.length = 2 * h.max_vars.toNat := hl .work_stk1 (by decide)
  have hcszIL : vs.work_stk2.length = 2 * h.max_vars.toNat := hl .work_stk2 (by decide)
  have hdegIL : vs.wsort.length = 2 * h.max_vars.toNat := hl .wsort (by decide)
  have hnlits_eq : h.cur_vars <<< (1 : Nat) = h.cur_vars * 2#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul]
    simp only [Nat.shiftLeft_eq, Nat.pow_one, BitVec.toNat_ofNat]
  unfold Func.wp vibesat_card_refute_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- h.inconsistent != 0 -> return 20ULL
        exact hRet20Init (by assumption)
    · ftactic => exact hRet1Self
    · ftactic => exact hRet1Self
    · ftactic => exact hRet1Self
    · ftactic =>
        -- Main path: Stage 0 init loop -> Pass 1 -> Pass 2 -> Pass 3 -> Pass 4
        refine wp_while_state (fun st : Stage0St => (st.u, ()))
          (fun st => h.cur_vars.toNat - st.u.toNat)
          (fun st ml =>
            st.u.toNat ≤ h.cur_vars.toNat ∧
            st.par.length = 2 * h.max_vars.toNat ∧
            st.csz.length = 2 * h.max_vars.toNat ∧
            st.deg.length = 2 * h.max_vars.toNat ∧
            st.seen.length = h.cur_vars.toNat ∧
            st.pused.length = h.cur_vars.toNat ∧
            (∀ w < st.u.toNat, st.par[w]? = some 0xFFFFFFFF#32) ∧
            (∀ w < st.u.toNat, st.deg[w]? = some 0#32) ∧
            (∀ w < st.u.toNat, st.seen[w]? = some 0xFFFFFFFF#32) ∧
            (CardMem hp h vs st.par st.csz st.deg st.seen st.pused ⋆
              CardFrame hp h ext vs trTail R) ml)
          (fun _ hJw => ?_)
          (fun _ ⟨u, parC, cszC, degC, seenC, pusedC⟩ ml
            ⟨hu_le, hparL, hcszL, hdegL, hseenL, hpusedL, hParC, hDegC, hSeenC, hmC⟩ ih => ?_)
        · exact hJw ⟨0#64, vs.work_stk1, vs.work_stk2, vs.wsort, seenInit, pusedInit⟩ m
            ⟨Nat.zero_le _, hparIL, hcszIL, hdegIL, hseenIL, hpusedIL,
              (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), hmCarved⟩
        dsimp only [Blocks.get] at hu_le hparL hcszL hdegL hseenL hpusedL hParC hDegC hSeenC hmC ⊢
        sym =>
          fsteps_nogrp
          · ftactic =>
              -- u < cv: initialize slot u in par, csz, deg, seen, pused
              have hu_lt : u.toNat < h.cur_vars.toNat := by bv_omega
              have hu1 : (u + 1#64).toNat = u.toNat + 1 := by bv_omega
              have hu_mul : (u * 4#64).toNat / 4 = u.toNat := by bv_omega
              rename_i m1 pk1 hpk1 _ _ m2 pk2 hpk2 _ _ m3 pk3 hpk3 _ _
                m4 pk4 hpk4 _ _ m5 pk5 hpk5 _ hm5
              have hpk1_eq : pk1 = parC.set u.toNat 0xFFFFFFFF#32 := by rw [hpk1, hu_mul]
              have hpk2_eq : pk2 = cszC.set u.toNat 0#32 := by rw [hpk2, hu_mul]
              have hpk3_eq : pk3 = degC.set u.toNat 0#32 := by rw [hpk3, hu_mul]
              have hpk4_eq : pk4 = seenC.set u.toNat 0xFFFFFFFF#32 := by rw [hpk4, hu_mul]
              have hpk5_eq : pk5 = pusedC.set u.toNat 0#32 := by rw [hpk5, hu_mul]
              rw [hpk1_eq, hpk2_eq, hpk3_eq, hpk4_eq, hpk5_eq] at hm5
              refine ih ⟨u + 1#64, parC.set u.toNat 0xFFFFFFFF#32, cszC.set u.toNat 0#32,
                degC.set u.toNat 0#32, seenC.set u.toNat 0xFFFFFFFF#32, pusedC.set u.toNat 0#32⟩
                m5 (by dsimp only; omega)
                ⟨by dsimp only; omega, by simp [hparL], by simp [hcszL], by simp [hdegL],
                  by simp [hseenL], by simp [hpusedL], ?_, ?_, ?_, by framecalc using hm5⟩
              · intro w hw
                dsimp only at hw; rw [hu1] at hw
                by_cases hwu : w = u.toNat
                · subst hwu; exact List.getElem?_set_self (by omega)
                · rw [List.getElem?_set_ne (Ne.symm hwu)]; exact hParC w (by omega)
              · intro w hw
                dsimp only at hw; rw [hu1] at hw
                by_cases hwu : w = u.toNat
                · subst hwu; exact List.getElem?_set_self (by omega)
                · rw [List.getElem?_set_ne (Ne.symm hwu)]; exact hDegC w (by omega)
              · intro w hw
                dsimp only at hw; rw [hu1] at hw
                by_cases hwu : w = u.toNat
                · subst hwu; exact List.getElem?_set_self (by omega)
                · rw [List.getElem?_set_ne (Ne.symm hwu)]; exact hSeenC w (by omega)
          · ftactic =>
              -- u >= cv: Stage 0 done! Chain Pass 1 -> Pass 2 -> Pass 3 -> Pass 4!
              have hu_eq : u.toNat = h.cur_vars.toNat := by bv_omega
              rw [hu_eq] at hParC hDegC hSeenC
              have hFor0 : CardUfForest h.cur_vars.toNat parC :=
                ⟨by omega, hCvLt31, fun w hw => .inl (hParC w hw)⟩
              have hCsz0 : CardCszInv h.cur_vars.toNat parC cszC := by
                intro r hr hself
                rw [hParC r hr] at hself
                exact absurd (Option.some.inj hself).symm (bv32_ofNat_ne_sentinel (by omega))
              have hSeen0 : CardSeenBound h.cur_vars.toNat seenC 0 :=
                fun w hw => .inl (hSeenC w hw)
              -- Rewrite `h.cur_vars <<< 1` to `h.cur_vars * 2#64` for Passes 1 and 4
              rw [hnlits_eq]
              refine card_pass1_outer_wp hFind hb hl hWatches
                hparL hcszL hdegL hseenL hFor0 hCsz0 hSeen0 hDegC hmC
                (fun par1 csz1 deg1 seen1 m1 hp1L hc1L hd1L hs1L hm1 =>
                  mkRet1 par1 csz1 deg1 seen1 pusedC trTail m1 htrTailL
                    hp1L hc1L hd1L hs1L hpusedL hm1)
                (fun par1 csz1 deg1 seen1 m1 hp1L hc1L hd1L hs1L hFor1 hCsz1 hDeg1 hm1 => ?_)
              refine card_pass2_wp hFind hb hp1L hc1L hd1L hFor1 hCsz1 hDeg1 hm1
                (fun par2 csz2 m2 hp2L hc2L hFlat2 hm2 => ?_)
              refine card_pass3_wp
                (afterPass3 := fun holes =>
                  cardPass4Expr hp (h.cur_vars * 2#64) h.values h.work_stk1 h.work_stk2
                    (h.tarjan_reach + h.cur_vars * 4#64) holes)
                hb hp2L hc2L hm2
                (mkRet1 par2 csz2 deg1 seen1 pusedC trTail m2 htrTailL
                  hp2L hc2L hd1L hs1L hpusedL hm2)
                (fun holes hHolesEq _ => ?_)
              exact card_pass4_wp hNext hb hl hw hl0 hp2L hc2L hpusedL hFlat2 hHolesEq hm2
                (fun pused' m' hpu'L hm' =>
                  mkRet1 par2 csz2 deg1 seen1 pused' trTail m' htrTailL
                    hp2L hc2L hd1L hs1L hpu'L hm')
                (fun hUnsat pused' m' hpu'L hm' =>
                  mkRet20 par2 csz2 deg1 seen1 pused' trTail m' hUnsat htrTailL
                    hp2L hc2L hd1L hs1L hpu'L hm')

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
