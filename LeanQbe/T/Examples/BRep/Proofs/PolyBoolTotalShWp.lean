/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Spec.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalMath
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalGeomWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Top-Level WP Proofs & Closed `QbeUnit` (`BRep/Proofs/PolyBoolTotalWp.lean`)

Completes the final `4` FrameCalc V2.10 WP proofs (`extract_cellular_shells`, `pair_pinch_edge`,
`sh_split_poly_hom`, `filter_poly_in_bsp`) and assembles the closed, acyclic, zero-extern,
pure-GPR verified `QbeUnit` `brepPolyBoolTotalUnit` (`18` functions, `100%` `#assert_std3`,
`<= std3`, `0 sorry`, `0` `maxHeartbeats` overrides).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

local fc_simp_set! pbtWpU := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_neg_eq, wp_let_and_eq, wp_let_or_eq, wp_let_xor_eq, wp_let_not_eq, wp_let_shl_eq,
  wp_let_lshr_eq, wp_let_ashr_eq, wp_let_cmp_eq, wp_let_select_eq, wp_let_zext_eq, wp_let_sext_eq,
  wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  OpCode.slt, OpCode.sle, OpCode.sgt, OpCode.sge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBits_slt_eq, evalBits_sle_eq, evalBits_sgt_eq, evalBits_sge_eq,
  evalBool_eq_beq, evalBool_ne_bne, lift1, lift2, lift3, liftCmp, shl_three,
  cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff]

/-! ## 1. Pure Helpers for Cellular Multi-Shell BFS & Dihedral Pinch Pairing -/

private theorem list_count_eq_set_dec {xs : List Nat} {i target v : Nat} (hi : i < xs.length)
    (hOld : xs[i]'hi = target) (hNew : v ≠ target) :
    ((xs.set i v).filter fun x => decide (x == target)).length + 1 =
      (xs.filter fun x => decide (x == target)).length := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hOld
      simp only [List.set_cons_zero, List.filter_cons, hOld, beq_self_eq_true,
        decide_true, show decide (v == target) = false by simp [hNew],
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
    | succ k =>
      simp only [List.getElem_cons_succ] at hOld
      simp only [List.set_cons_succ, List.filter_cons]
      have hsub := ih (by simp at hi; omega) hOld
      simp only [beq_iff_eq] at hsub ⊢
      by_cases hx : x = target <;> simp [hx] <;> omega

private theorem list_count_eq_pos_of_elem {xs : List Nat} {i target : Nat} (hi : i < xs.length)
    (hAt : xs[i]'hi = target) :
    0 < (xs.filter fun x => decide (x == target)).length := by
  have hmem : target ∈ xs.filter (fun x => decide (x == target)) :=
    List.mem_filter.mpr ⟨hAt ▸ List.getElem_mem hi, by simp⟩
  exact List.length_pos_of_mem hmem

private theorem list_count_eq_le_len (xs : List Nat) (target : Nat) :
    (xs.filter fun x => decide (x == target)).length ≤ xs.length :=
  List.length_filter_le _ _

private theorem pbt_bfs_push_ok {hes : List PbtCellHeModel} {nFaces nShells qh qt nf : Nat}
    {fs q : List Nat} (hFsLen : fs.length = nFaces) (hQLen : q.length = nFaces)
    (hQhLe : qh ≤ qt) (hQtLe : qt ≤ nFaces) (hNfLt : nf < nFaces)
    (hCnt : qt + (fs.filter fun v => decide (v == nFaces)).length ≤ nFaces)
    (hNfUnvis : fs[nf]'(by omega) = nFaces) (hNsLt : nShells < nFaces)
    (hFsDom : ∀ (f : Nat) (hf : f < fs.length), fs[f]'hf ≤ nShells ∨ fs[f]'hf = nFaces)
    (hQValid : ∀ (t : Nat) (_ht : t < qt),
      q.getD t nFaces < nFaces ∧ fs.getD (q.getD t nFaces) nFaces = nShells)
    (hQSurj : ∀ (f : Nat) (_hf : f < nFaces),
      fs.getD f nFaces = nShells → ∃ t, t < qt ∧ q.getD t nFaces = f)
    (hPrevCl : ∀ (h : Nat) (hh : h < hes.length),
      fs.getD (hes[h]'hh).faceId nFaces < nShells →
      fs.getD (hes.getD (hes[h]'hh).twin default).faceId nFaces = fs.getD (hes[h]'hh).faceId nFaces)
    (hDoneCur : ∀ (t : Nat) (_ht : t < qh) (h : Nat) (hh : h < hes.length),
      (hes[h]'hh).faceId = q.getD t nFaces →
      fs.getD (hes.getD (hes[h]'hh).twin default).faceId nFaces = nShells)
    (hMani : PbtCellManifoldOk hes nFaces) :
    let fs' := fs.set nf nShells
    let q' := q.set qt nf
    qt < nFaces ∧ fs'.length = nFaces ∧ q'.length = nFaces ∧
    qt + 1 + (fs'.filter fun v => decide (v == nFaces)).length ≤ nFaces ∧
    (∀ (f : Nat) (hf : f < fs'.length), fs'[f]'hf ≤ nShells ∨ fs'[f]'hf = nFaces) ∧
    (∀ (t : Nat) (_ht : t < qt + 1),
      q'.getD t nFaces < nFaces ∧ fs'.getD (q'.getD t nFaces) nFaces = nShells) ∧
    (∀ (f : Nat) (_hf : f < nFaces),
      fs'.getD f nFaces = nShells → ∃ t, t < qt + 1 ∧ q'.getD t nFaces = f) ∧
    (∀ (h : Nat) (hh : h < hes.length),
      fs'.getD (hes[h]'hh).faceId nFaces < nShells →
      fs'.getD (hes.getD (hes[h]'hh).twin default).faceId nFaces =
        fs'.getD (hes[h]'hh).faceId nFaces) ∧
    (∀ (t : Nat) (_ht : t < qh) (h : Nat) (hh : h < hes.length),
      (hes[h]'hh).faceId = q'.getD t nFaces →
      fs'.getD (hes.getD (hes[h]'hh).twin default).faceId nFaces = nShells) := by
  intro fs' q'
  have hPos := list_count_eq_pos_of_elem (i := nf) (by omega) hNfUnvis
  have hQtLt : qt < nFaces := by omega
  have hDec := list_count_eq_set_dec (i := nf) (v := nShells) (by omega) hNfUnvis (by omega)
  have hGetFs : ∀ idx, idx < nFaces →
      fs'.getD idx nFaces = if idx = nf then nShells else fs.getD idx nFaces := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fs', hFsLen]; omega),
      Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    dsimp only [fs']; by_cases hEq : idx = nf
    · subst hEq; simp
    · simp [List.getElem_set_ne (Ne.symm hEq), hEq]
  have hGetQ : ∀ idx, idx < nFaces →
      q'.getD idx nFaces = if idx = qt then nf else q.getD idx nFaces := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [q', hQLen]; omega),
      Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    dsimp only [q']; by_cases hEq : idx = qt
    · subst hEq; simp
    · simp [List.getElem_set_ne (Ne.symm hEq), hEq]
  have hFaceLt : ∀ (h : Nat) (hh : h < hes.length),
      (hes[h]'hh).faceId < nFaces ∧ (hes.getD (hes[h]'hh).twin default).faceId < nFaces := by
    intro h hh; rcases hMani with ⟨h0, _⟩ | ⟨_, _, _, _, hall⟩
    · omega
    · have ⟨hf, htw, _, _, _, _, _, _, _, _, _, _⟩ := hall h hh
      have hgt : hes.getD (hes[h]'hh).twin default = hes[(hes[h]'hh).twin]'htw := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htw]
      rw [hgt]; exact ⟨hf, (hall _ htw).1⟩
  refine ⟨hQtLt, by simp [fs', hFsLen], by simp [q', hQLen], by dsimp only [fs']; omega, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro f hf; dsimp only [fs']; by_cases hfn : f = nf
    · subst hfn; rw [List.getElem_set_self]; exact Or.inl (Nat.le_refl _)
    · rw [List.getElem_set_ne (Ne.symm hfn)]; exact hFsDom f (by simp [fs', hFsLen] at hf; omega)
  · intro t ht; rw [hGetQ t (by omega)]; by_cases htq : t = qt
    · subst htq; simp only [↓reduceIte]; exact ⟨hNfLt, by rw [hGetFs nf hNfLt]; simp⟩
    · simp only [htq, ↓reduceIte]
      have ⟨hq1, hq2⟩ := hQValid t (by omega)
      refine ⟨hq1, ?_⟩; rw [hGetFs _ hq1]; by_cases hqn : q.getD t nFaces = nf
      · simp only [hqn, ↓reduceIte]
      · simp only [hqn, ↓reduceIte]; exact hq2
  · intro f hf hfs; rw [hGetFs f hf] at hfs; by_cases hfn : f = nf
    · subst hfn; exact ⟨qt, by omega, by rw [hGetQ qt hQtLt]; simp⟩
    · simp only [hfn, ↓reduceIte] at hfs
      obtain ⟨t, ht, hqt⟩ := hQSurj f hf hfs
      exact ⟨t, by omega, by
        rw [hGetQ t (by omega)]; simp only [show t ≠ qt by omega, ↓reduceIte]; exact hqt⟩
  · intro h hh hlt
    have ⟨hf1, hf2⟩ := hFaceLt h hh
    rw [hGetFs _ hf1] at hlt ⊢; rw [hGetFs _ hf2]
    by_cases h1 : (hes[h]'hh).faceId = nf
    · simp only [h1, ↓reduceIte] at hlt; omega
    · simp only [h1, ↓reduceIte] at hlt ⊢
      have hPrev := hPrevCl h hh hlt
      by_cases h2 : (hes.getD (hes[h]'hh).twin default).faceId = nf
      · rw [h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some, hNfUnvis] at hPrev; omega
      · simp only [h2, ↓reduceIte]; exact hPrev
  · intro t ht h hh hfid
    have ⟨_, hf2⟩ := hFaceLt h hh
    rw [hGetQ t (by omega)] at hfid; simp only [show t ≠ qt by omega, ↓reduceIte] at hfid
    have hD := hDoneCur t ht h hh hfid
    rw [hGetFs _ hf2]; by_cases h2 : (hes.getD (hes[h]'hh).twin default).faceId = nf
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]; exact hD

private theorem pbt_bfs_done_upgrade {hes : List PbtCellHeModel} {nFaces nShells qt : Nat}
    {fs q : List Nat} (_hFsLen : fs.length = nFaces) (_hQLen : q.length = nFaces)
    (_hQtLe : qt ≤ nFaces) (_hNsLt : nShells < nFaces)
    (hFsDom : ∀ (f : Nat) (hf : f < fs.length), fs[f]'hf ≤ nShells ∨ fs[f]'hf = nFaces)
    (hQSurj : ∀ (f : Nat) (_hf : f < nFaces),
      fs.getD f nFaces = nShells → ∃ t, t < qt ∧ q.getD t nFaces = f)
    (hPrevCl : ∀ (h : Nat) (hh : h < hes.length),
      fs.getD (hes[h]'hh).faceId nFaces < nShells →
      fs.getD (hes.getD (hes[h]'hh).twin default).faceId nFaces = fs.getD (hes[h]'hh).faceId nFaces)
    (hDoneAll : ∀ (t : Nat) (_ht : t < qt) (h : Nat) (hh : h < hes.length),
      (hes[h]'hh).faceId = q.getD t nFaces →
      fs.getD (hes.getD (hes[h]'hh).twin default).faceId nFaces = nShells)
    (hMani : PbtCellManifoldOk hes nFaces) :
    (∀ (f : Nat) (hf : f < fs.length), fs[f]'hf < nShells + 1 ∨ fs[f]'hf = nFaces) ∧
    (∀ (h : Nat) (hh : h < hes.length),
      fs.getD (hes[h]'hh).faceId nFaces < nShells + 1 →
      fs.getD (hes.getD (hes[h]'hh).twin default).faceId nFaces =
        fs.getD (hes[h]'hh).faceId nFaces) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · rcases hFsDom f hf with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  · intro h hh hlt
    by_cases hLtS : fs.getD (hes[h]'hh).faceId nFaces < nShells
    · exact hPrevCl h hh hLtS
    · have hEqS : fs.getD (hes[h]'hh).faceId nFaces = nShells := by omega
      have hfLt : (hes[h]'hh).faceId < nFaces := by
        rcases hMani with ⟨h0, _⟩ | ⟨_, _, _, _, hall⟩; · omega
        · exact (hall h hh).1
      obtain ⟨t, ht, hqt⟩ := hQSurj _ hfLt hEqS
      rw [hDoneAll t ht h hh hqt.symm, hEqS]

private theorem pbt_cell_seed_preserve {fs0 fs : List Nat} {nFaces nShells seed : Nat}
    (hL0 : fs0.length = nFaces) (hL : fs.length = nFaces) (hSeedLt : seed < nFaces)
    (hMono : ∀ (f : Nat) (hf : f < nFaces), fs0[f]'(by omega) < nShells →
      fs[f]'(by omega) = fs0[f]'(by omega))
    (hSeed0 : ∀ (f : Nat) (hf : f < fs0.length), f < seed → fs0[f]'hf < nShells)
    (hAtSeed : fs[seed]'(by omega) = nShells) :
    ∀ (f : Nat) (hf : f < fs.length), f < seed + 1 → fs[f]'hf < nShells + 1 := by
  intro f hf hflt; by_cases hfs : f = seed
  · subst hfs; omega
  · have h0 := hSeed0 f (by omega) (by omega); rw [hMono f (by omega) h0]; omega

private theorem pbt_bfs_eh_push_cur {hes : List PbtCellHeModel} {fsE : List Nat}
    {nFaces nShells eh cur nf : Nat}
    (hFsLen : fsE.length = nFaces) (hEhLt : eh < hes.length) (hMani : PbtCellManifoldOk hes nFaces)
    (hTwLt : (hes[eh]'hEhLt).twin < hes.length)
    (hNfEq : nf = (hes[(hes[eh]'hEhLt).twin]'hTwLt).faceId) (hNfLt : nf < nFaces)
    (hCurE : ∀ (h : Nat) (hh : h < eh),
      (hes[h]'(by omega)).faceId = cur →
      fsE.getD (hes.getD (hes[h]'(by omega)).twin default).faceId nFaces = nShells) :
    ∀ (h : Nat) (hh : h < eh + 1),
      (hes[h]'(by omega)).faceId = cur →
      (fsE.set nf nShells).getD (hes.getD (hes[h]'(by omega)).twin default).faceId nFaces =
        nShells := by
  intro h hh hfh; by_cases hhe : h = eh
  · subst h
    have hgt : hes.getD (hes[eh]'hEhLt).twin default = hes[(hes[eh]'hEhLt).twin]'hTwLt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTwLt]
    rw [hgt, ← hNfEq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hFsLen]; omega), Option.getD_some, List.getElem_set_self]
  · have hPrev := hCurE h (by omega) hfh
    have h2Lt : (hes.getD (hes[h]'(by omega)).twin default).faceId < nFaces := by
      rcases hMani with ⟨h0, _⟩ | ⟨_, _, _, _, hall⟩; · omega
      · have htw2 := (hall h (by omega)).2.1
        have hgt2 : hes.getD (hes[h]'(by omega)).twin default =
          hes[(hes[h]'(by omega)).twin]'htw2 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htw2]
        rw [hgt2]; exact (hall _ htw2).1
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_set, hFsLen]; exact h2Lt), Option.getD_some]
    by_cases h2n : (hes.getD (hes[h]'(by omega)).twin default).faceId = nf
    · simp only [h2n, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm h2n)]
      rwa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hFsLen]; exact h2Lt), Option.getD_some] at hPrev

private theorem pbt_bfs_eh_visited_cur {hes : List PbtCellHeModel} {fsE : List Nat}
    {nFaces nShells eh cur : Nat}
    (hFsLen : fsE.length = nFaces) (hEhLt : eh < hes.length) (hMani : PbtCellManifoldOk hes nFaces)
    (hTwLt : (hes[eh]'hEhLt).twin < hes.length)
    (hFaceEq : (hes[eh]'hEhLt).faceId = cur) (hCurFs : fsE.getD cur nFaces = nShells)
    (hNfLt : (hes[(hes[eh]'hEhLt).twin]'hTwLt).faceId < nFaces)
    (hNfNe : fsE[(hes[(hes[eh]'hEhLt).twin]'hTwLt).faceId]'(by omega) ≠ nFaces)
    (hDomE : ∀ (t : Nat) (ht : t < fsE.length), fsE[t]'ht ≤ nShells ∨ fsE[t]'ht = nFaces)
    (hPrevE : ∀ (h : Nat) (hh : h < hes.length),
      fsE.getD (hes[h]'hh).faceId nFaces < nShells →
      fsE.getD (hes.getD (hes[h]'hh).twin default).faceId nFaces =
        fsE.getD (hes[h]'hh).faceId nFaces)
    (hCurE : ∀ (h : Nat) (hh : h < eh),
      (hes[h]'(by omega)).faceId = cur →
      fsE.getD (hes.getD (hes[h]'(by omega)).twin default).faceId nFaces = nShells) :
    ∀ (h : Nat) (hh : h < eh + 1),
      (hes[h]'(by omega)).faceId = cur →
      fsE.getD (hes.getD (hes[h]'(by omega)).twin default).faceId nFaces = nShells := by
  have hNfEqS : fsE[(hes[(hes[eh]'hEhLt).twin]'hTwLt).faceId]'(by omega) = nShells := by
    rcases hDomE (hes[(hes[eh]'hEhLt).twin]'hTwLt).faceId (by omega) with hle | heq
    · by_cases hlt : fsE[(hes[(hes[eh]'hEhLt).twin]'hTwLt).faceId]'(by omega) < nShells
      · have hTwTw : (hes.getD (hes[(hes[eh]'hEhLt).twin]'hTwLt).twin default).faceId =
          (hes[eh]'hEhLt).faceId := by
          rcases hMani with ⟨h0, _⟩ | ⟨_, _, _, _, hall⟩; · omega
          · obtain ⟨_, _, _, _, _, htwtw, _⟩ := hall eh hEhLt
            rw [htwtw]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hEhLt]
        have hPr := hPrevE _ hTwLt (by
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some])
        rw [hTwTw, hFaceEq, hCurFs, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some] at hPr
        omega
      · omega
    · exact absurd heq hNfNe
  intro h hh hfh; by_cases hhe : h = eh
  · subst h
    have hgt : hes.getD (hes[eh]'hEhLt).twin default = hes[(hes[eh]'hEhLt).twin]'hTwLt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTwLt]
    rw [hgt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      hNfEqS]
  · exact hCurE h (by omega) hfh

private theorem pbt_dihedral_lt_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr itemsPtr : BitVec 64} {st0 st : PbtArenaState} {items : List PbtPinchHeModel}
    {idx1 idx2 : Nat} {R : Mem 64 → Prop} {mR m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hLt : Γ.Has "brep_pbt_dihedral_lt" brepPbtDihedralLtSpec)
    (hWf0 : st0.Wf) (hWf : st.Wf) (hExt0 : st0.Extends st)
    (hi1 : idx1 < items.length) (hi2 : idx2 < items.length)
    (hInI : ∀ it ∈ items, PbtPinchHeInArena st0 it)
    (hNz1 : 0 < (items[idx1]'hi1).wu.len ∨ 0 < (items[idx1]'hi1).wv.len)
    (hNz2 : 0 < (items[idx2]'hi2).wu.len ∨ 0 < (items[idx2]'hi2).wv.len)
    (hIRoR : PbtPinchHeRoArrayAt itemsPtr items mR)
    (hm : (PbtArenaAt arenaPtr st ⋆ R ⋆ Eq mR) m)
    (hCont : ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
      st'.Wf → st0.Extends st' →
      (PbtArenaAt arenaPtr st' ⋆ R ⋆ Eq mR) m' →
      (rc = 5#64 ∨ rc = if pbtDihedralLt
          (pbtNumVal st0.limbs (items[idx1]'hi1).wu) (pbtNumVal st0.limbs (items[idx1]'hi1).wv)
          (pbtNumVal st0.limbs (items[idx2]'hi2).wu) (pbtNumVal st0.limbs (items[idx2]'hi2).wv)
        then 1#64 else 0#64) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_pbt_dihedral_lt"
      (Arg.var arenaPtr, Arg.var (itemsPtr + BitVec.ofNat 64 (80 * idx1)),
       Arg.var (itemsPtr + BitVec.ofNat 64 (80 * idx2)), ()) k) m := by
  have hI1 := hInI _ (List.getElem_mem hi1); have hI2 := hInI _ (List.getElem_mem hi2)
  have ⟨h1u, h1uV⟩ := pbtNumInArena_extends hWf0 hWf hExt0 hI1.1
  have ⟨h1v, h1vV⟩ := pbtNumInArena_extends hWf0 hWf hExt0 hI1.2
  have ⟨h2u, h2uV⟩ := pbtNumInArena_extends hWf0 hWf hExt0 hI2.1
  have ⟨h2v, h2vV⟩ := pbtNumInArena_extends hWf0 hWf hExt0 hI2.2
  apply wp_call_of_spec; apply hLt; dsimp only [vals, Arg.val, brepPbtDihedralLtSpec]
  refine ⟨st, items[idx1]'hi1, items[idx2]'hi2, R ⋆ Eq mR, ⟨h1u, h1v⟩, ⟨h2u, h2v⟩, fperm% hm,
    fun m' hm' => ⟨pbtPinchHeRoAt_lift (fperm% hm') (hIRoR.2 _ hi1),
      pbtPinchHeRoAt_lift (fperm% hm') (hIRoR.2 _ hi2)⟩, ?_⟩
  intro rc st' m' hWf' hExt' _ hm' _ hVal
  have hc := hVal ⟨hNz1, hNz2⟩
  rw [h1uV, h1vV, h2uV, h2vV] at hc
  exact hCont rc st' m' hWf' (pbtArenaExtends_trans hExt0 hExt') (fperm% hm') hc

private theorem pbt_lt_rc_cases {rc : BitVec 64} {b : Bool}
    (hc : rc = 5#64 ∨ rc = if b then 1#64 else 0#64) :
    (¬ rc.toNat < 5 → rc = 5#64) ∧ (rc = 1#64 → b = true) := by
  refine ⟨fun hge => ?_, fun h1 => ?_⟩
  · rcases hc with rfl | h; · rfl
    · cases b <;> (simp at h; rw [h] at hge; exact absurd (by decide : _ < 5) hge)
  · rcases hc with rfl | h; · exact absurd h1 (by decide)
    · cases b; · simp at h; rw [h] at h1; exact absurd h1 (by decide)
      · rfl

private theorem pbt_perm_hole_shift {ord : List Nat} {deg j key : Nat}
    (hLen : ord.length = deg) (hjPos : 0 < j) (hjLt : j < deg) (_hKeyLt : key < deg)
    (hNoKey : ∀ (t : Nat) (ht : t < deg), t ≠ j → ord[t]'(by omega) < deg ∧ ord[t]'(by omega) ≠ key)
    (hInj : ∀ (a b : Nat) (ha : a < deg) (hb : b < deg),
      a ≠ j → b ≠ j → a ≠ b → ord[a]'(by omega) ≠ ord[b]'(by omega)) :
    let ord' := ord.set j (ord[j - 1]'(by omega))
    ord'.length = deg ∧
    (∀ (t : Nat) (ht : t < deg), t ≠ j - 1 →
      ord'[t]'(by simp [ord', hLen]; omega) < deg ∧ ord'[t]'(by simp [ord', hLen]; omega) ≠ key) ∧
    (∀ (a b : Nat) (ha : a < deg) (hb : b < deg),
      a ≠ j - 1 → b ≠ j - 1 → a ≠ b →
      ord'[a]'(by simp [ord', hLen]; omega) ≠ ord'[b]'(by simp [ord', hLen]; omega)) := by
  intro ord'
  refine ⟨by simp [ord', hLen], ?_, ?_⟩
  · intro t ht htn; dsimp only [ord']; by_cases htj : t = j
    · subst t; rw [List.getElem_set_self]; exact hNoKey (j - 1) (by omega) (by omega)
    · rw [List.getElem_set_ne (Ne.symm htj)]; exact hNoKey t ht htj
  · intro a b ha hb han hbn hab; dsimp only [ord']
    by_cases haj : a = j <;> by_cases hbj : b = j
    · omega
    · subst a; rw [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbj)]
      exact hInj (j - 1) b (by omega) hb (by omega) hbj (by omega)
    · subst b; rw [List.getElem_set_ne (Ne.symm haj), List.getElem_set_self]
      exact hInj a (j - 1) ha (by omega) haj (by omega) (by omega)
    · rw [List.getElem_set_ne (Ne.symm haj), List.getElem_set_ne (Ne.symm hbj)]
      exact hInj a b ha hb haj hbj hab

private theorem pbt_perm_hole_fill {ord : List Nat} {deg j key : Nat}
    (hLen : ord.length = deg) (_hjLt : j < deg) (hKeyLt : key < deg)
    (hNoKey : ∀ (t : Nat) (ht : t < deg), t ≠ j → ord[t]'(by omega) < deg ∧ ord[t]'(by omega) ≠ key)
    (hInj : ∀ (a b : Nat) (ha : a < deg) (hb : b < deg),
      a ≠ j → b ≠ j → a ≠ b → ord[a]'(by omega) ≠ ord[b]'(by omega)) :
    let ord' := ord.set j key
    ord'.length = deg ∧
    (∀ (t : Nat) (ht : t < deg), ord'[t]'(by simp [ord', hLen]; omega) < deg) ∧
    (∀ (a b : Nat) (ha : a < deg) (hb : b < deg), a ≠ b →
      ord'[a]'(by simp [ord', hLen]; omega) ≠ ord'[b]'(by simp [ord', hLen]; omega)) := by
  intro ord'
  refine ⟨by simp [ord', hLen], ?_, ?_⟩
  · intro t ht; dsimp only [ord']; by_cases htj : t = j
    · subst t; rw [List.getElem_set_self]; exact hKeyLt
    · rw [List.getElem_set_ne (Ne.symm htj)]; exact (hNoKey t ht htj).1
  · intro a b ha hb hab; dsimp only [ord']
    by_cases haj : a = j <;> by_cases hbj : b = j
    · omega
    · subst a; rw [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbj)]
      exact (hNoKey b hb hbj).2.symm
    · subst b; rw [List.getElem_set_ne (Ne.symm haj), List.getElem_set_self]
      exact (hNoKey a ha haj).2
    · rw [List.getElem_set_ne (Ne.symm haj), List.getElem_set_ne (Ne.symm hbj)]
      exact hInj a b ha hb haj hbj hab

private theorem bv64_shr1_toNat (x : BitVec 64) : (x >>> (1 : BitVec 64)).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : BitVec 64)).toNat = 2 * x.toNat := by
  change (x <<< (1 : Nat)).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem sep_r4_to_l4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (A ⋆ B ⋆ C ⋆ D) m := by fperm h

private theorem wp_ult_br_split {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {pf} {eT eF : Expr Val Cont rs}
    (hT : a.toNat < b.toNat → wp Γ Q X eT m)
    (hF : ¬ a.toNat < b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool pf,
        args := (Arg.var a, Arg.var b, ()) }
      fun p => Expr.jnz (Arg.var p.1) eT eF) m := by
  fsimp [pbtWpU]
  exact ⟨fun h => hT (by simpa [BitVec.ult] using h),
         fun h => hF (by simpa [BitVec.ult] using h)⟩

private theorem pbt_flatMap_pairs_len (n : Nat) (f : Nat → Nat × Nat) :
    ((List.range n).flatMap fun k => [(f k).1, (f k).2]).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pbt_range_flatMap_succ, List.length_append, ih]; simp; omega

private theorem pbt_flatMap_pairs_getElem (n : Nat) (f : Nat → Nat × Nat)
    (t : Nat) (ht : t < 2 * n) :
    ((List.range n).flatMap fun k =>
      [(f k).1, (f k).2])[t]'(by rw [pbt_flatMap_pairs_len]; exact ht) =
      if t % 2 = 0 then (f (t / 2)).1 else (f (t / 2)).2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hrf := pbt_range_flatMap_succ (fun k => [(f k).1, (f k).2]) m
    have hlenM := pbt_flatMap_pairs_len m f
    simp only [hrf]
    by_cases htm : t < 2 * m
    · rw [List.getElem_append_left (by omega)]; exact ih htm
    · rw [List.getElem_append_right (by omega)]
      by_cases hteq : t = 2 * m
      · subst hteq; simp [hlenM]
      · have ht1 : t = 2 * m + 1 := by omega
        subst ht1
        simp [hlenM, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

private def PbtBfsCore (hes : List PbtCellHeModel) (nF nShells seed qh qt : Nat)
    (fsS fsB qB : List Nat) : Prop :=
  fsB.length = nF ∧ qB.length = nF ∧
  qt + (fsB.filter fun v => decide (v == nF)).length ≤ nF ∧
  (∀ (t : Nat) (ht : t < fsB.length), fsB[t]'ht ≤ nShells ∨ fsB[t]'ht = nF) ∧
  (∀ (t : Nat) (_ht : t < nF), fsS.getD t nF < nShells → fsB.getD t nF = fsS.getD t nF) ∧
  fsB.getD seed nF = nShells ∧
  (∀ (t : Nat) (_ht : t < qt), qB.getD t nF < nF ∧ fsB.getD (qB.getD t nF) nF = nShells) ∧
  (∀ (f : Nat) (_hf : f < nF), fsB.getD f nF = nShells → ∃ t, t < qt ∧ qB.getD t nF = f) ∧
  (∀ (h : Nat) (hh : h < hes.length),
    fsB.getD (hes[h]'hh).faceId nF < nShells →
    fsB.getD (hes.getD (hes[h]'hh).twin default).faceId nF = fsB.getD (hes[h]'hh).faceId nF) ∧
  (∀ (t : Nat) (_ht : t < qh) (h : Nat) (hh : h < hes.length),
    (hes[h]'hh).faceId = qB.getD t nF →
    fsB.getD (hes.getD (hes[h]'hh).twin default).faceId nF = nShells)

private theorem pbt_bfs_core_init {hes : List PbtCellHeModel} {nF nShells seed : Nat}
    {fsS qS : List Nat} (hFsSLen : fsS.length = nF) (hQSLen : qS.length = nF)
    (hSeedLt : seed < nF) (hFsUnvis : fsS[seed]'(by omega) = nF) (hNsLt : nShells < nF)
    (hDomS : ∀ (t : Nat) (ht : t < fsS.length), fsS[t]'ht < nShells ∨ fsS[t]'ht = nF)
    (hClS : ∀ (h : Nat) (hh : h < hes.length),
      fsS.getD (hes[h]'hh).faceId nF < nShells →
      fsS.getD (hes.getD (hes[h]'hh).twin default).faceId nF = fsS.getD (hes[h]'hh).faceId nF)
    (hMani : PbtCellManifoldOk hes nF) :
    PbtBfsCore hes nF nShells seed 0 1 fsS (fsS.set seed nShells) (qS.set 0 seed) := by
  have hS := pbt_bfs_push_ok hFsSLen hQSLen (Nat.zero_le _) (Nat.zero_le _) hSeedLt
    (by have := list_count_eq_le_len fsS nF; omega) hFsUnvis hNsLt
    (fun f hf =>
      by rcases hDomS f hf with h | h <;> first | exact Or.inl (by omega) | exact Or.inr h)
    (fun _ ht => by omega)
    (fun f hf hEq => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hEq
      rcases hDomS f (by omega) with h | h <;> omega)
    hClS (fun _ ht => by omega) hMani
  refine ⟨hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, ?_, ?_, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, fun _ ht => by omega⟩
  · intro t ht hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hFsSLen]; omega),
      Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some]
    by_cases hts : t = seed
    · subst hts; omega
    · rw [List.getElem_set_ne (Ne.symm hts)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hFsSLen]; omega),
      Option.getD_some, List.getElem_set_self]

private theorem pbt_bfs_core_push {hes : List PbtCellHeModel} {nF nShells seed qh qt qtE nf : Nat}
    {fsS fsE qB qE : List Nat} (hQhLe : qh ≤ qtE) (hQtLe : qtE ≤ nF) (hQtGe : qt ≤ qtE)
    (hSeedLt : seed < nF) (hNfLt : nf < nF) (hNsLt : nShells < nF)
    (hCore : PbtBfsCore hes nF nShells seed qh qtE fsS fsE qE)
    (hNfUnvis : fsE[nf]'(by have := hCore.1; omega) = nF)
    (hQPref : ∀ (t : Nat) (_ht : t < qt), qE.getD t nF = qB.getD t nF)
    (hMani : PbtCellManifoldOk hes nF) :
    qtE < nF ∧
    PbtBfsCore hes nF nShells seed qh (qtE + 1) fsS (fsE.set nf nShells) (qE.set qtE nf) ∧
    (∀ (t : Nat) (_ht : t < qt), (qE.set qtE nf).getD t nF = qB.getD t nF) := by
  rcases hCore with ⟨hFsL, hQL, hCnt, hDom, hMono, hSeed, hQV, hQS, hPrev, hDn⟩
  have hP := pbt_bfs_push_ok hFsL hQL hQhLe hQtLe hNfLt hCnt hNfUnvis hNsLt hDom hQV hQS hPrev hDn
    hMani
  refine ⟨hP.1, ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, ?_, ?_, hP.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2⟩, ?_⟩
  · intro t ht hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hFsL]; omega),
      Option.getD_some]
    by_cases htn : t = nf
    · subst t
      have hm := hMono nf ht hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        hNfUnvis] at hm
      omega
    · rw [List.getElem_set_ne (Ne.symm htn)]
      have hm := hMono t ht hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hm
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hFsL]; omega),
      Option.getD_some]
    by_cases hsn : seed = nf
    · subst hsn; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hsn)]
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at hSeed
  · intro t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hQL]; omega),
      Option.getD_some, List.getElem_set_ne (by omega)]
    have hp := hQPref t ht
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hp

private theorem pbt_bfs_core_done {hes : List PbtCellHeModel} {nF nShells seed qt : Nat}
    {fsS fsB qB : List Nat} (hFsSLen : fsS.length = nF) (hSeedLt : seed < nF)
    (hQtLe : qt ≤ nF) (hNsLt : nShells < nF)
    (hCore : PbtBfsCore hes nF nShells seed qt qt fsS fsB qB)
    (hDoneS : ∀ (t : Nat) (ht : t < fsS.length), t < seed → fsS[t]'ht < nShells)
    (hMani : PbtCellManifoldOk hes nF) :
    (∀ (f : Nat) (hf : f < fsB.length), fsB[f]'hf < nShells + 1 ∨ fsB[f]'hf = nF) ∧
    (∀ (f : Nat) (hf : f < fsB.length), f < seed + 1 → fsB[f]'hf < nShells + 1) ∧
    (∀ (h : Nat) (hh : h < hes.length),
      fsB.getD (hes[h]'hh).faceId nF < nShells + 1 →
      fsB.getD (hes.getD (hes[h]'hh).twin default).faceId nF = fsB.getD (hes[h]'hh).faceId nF) := by
  rcases hCore with ⟨hFsL, hQL, _, hDom, hMono, hSeed, _, hQS, hPrev, hDn⟩
  have ⟨hD, hC⟩ := pbt_bfs_done_upgrade hFsL hQL hQtLe hNsLt hDom hQS hPrev hDn hMani
  refine ⟨hD, ?_, hC⟩
  intro f hf hflt; by_cases hfs : f = seed
  · subst hfs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hSeed
    omega
  · have h0 := hDoneS f (by omega) (by omega)
    have hm := hMono f (by omega) (by
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some])
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hm
    omega

private theorem pbt_pinch_twins_eq {st : PbtArenaState} {items : List PbtPinchHeModel}
    {ord2 twP : List Nat} {startN : Nat}
    (hDegPos : 0 < items.length) (hDegEven : items.length % 2 = 0)
    (hOrd2Len : ord2.length = items.length) (hTwPLen : twP.length = items.length)
    (hOrd2Lt : ∀ (t : Nat) (_ht : t < items.length), ord2[t]'(by omega) < items.length)
    (hStartEq : startN = if (items[ord2[0]'(by omega)]'(hOrd2Lt 0 hDegPos)).dir == 1 then 0 else 1)
    (hPrefP : ∀ (k : Nat) (_hk : k < items.length / 2),
      twP[2 * k]'(by omega) =
        (items[ord2[(startN + 2 *
          k) % items.length]'(by rw [hOrd2Len]; exact Nat.mod_lt _ hDegPos)]'(hOrd2Lt _ (Nat.mod_lt
            _ hDegPos))).heId ∧
      twP[2 * k + 1]'(by omega) =
        (items[ord2[(startN + 2 * k +
          1) % items.length]'(by rw [hOrd2Len]; exact Nat.mod_lt _ hDegPos)]'(hOrd2Lt _ (Nat.mod_lt
            _ hDegPos))).heId) :
    let decItems : List PbtPinchItem := items.map fun it =>
      ⟨pbtNumVal st.limbs it.wu, pbtNumVal st.limbs it.wv, it.heId, it.dir⟩
    let sorted := ord2.map fun idx => decItems.getD idx default
    twP = (pbtDihedralTwinPairs sorted).flatMap fun pr => [pr.1, pr.2] := by
  intro decItems sorted
  have hSGet : ∀ (k : Nat) (hk : k < items.length),
      sorted.getD k default =
        ⟨pbtNumVal st.limbs (items[ord2[k]'(by omega)]'(hOrd2Lt k hk)).wu,
         pbtNumVal st.limbs (items[ord2[k]'(by omega)]'(hOrd2Lt k hk)).wv,
         (items[ord2[k]'(by omega)]'(hOrd2Lt k hk)).heId,
         (items[ord2[k]'(by omega)]'(hOrd2Lt k hk)).dir⟩ := by
    intro k hk; dsimp only [sorted, decItems]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hOrd2Len]; exact hk),
      Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hOrd2Lt k hk), Option.getD_some, List.getElem_map]
  rw [pbt_dihedral_twins_flatMap_eq]
  have hSLen : sorted.length = items.length := by simp [sorted, hOrd2Len]
  have hStM : (if (sorted.getD 0 default).dir == 1 then 0 else 1) = startN := by
    rw [hSGet 0 hDegPos, hStartEq]
  let pairFn : Nat → Nat × Nat := fun k =>
    ((sorted.getD ((startN + 2 * k) % items.length) default).heId,
     (sorted.getD ((startN + 2 * k + 1) % items.length) default).heId)
  have hFlatEq : ((List.range (sorted.length / 2)).flatMap fun k =>
      let deg := sorted.length
      let start := if (sorted.getD 0 default).dir == 1 then 0 else 1
      [(sorted.getD ((start + 2 * k) % deg) default).heId,
       (sorted.getD ((start + 2 * k + 1) % deg) default).heId]) =
      (List.range (items.length / 2)).flatMap fun k => [(pairFn k).1, (pairFn k).2] := by
    simp only [hSLen, hStM, pairFn]
  rw [hFlatEq]
  have hFlatLen : ((List.range (items.length / 2)).flatMap fun k =>
      [(pairFn k).1, (pairFn k).2]).length = items.length := by
    rw [pbt_flatMap_pairs_len]; omega
  apply List.ext_getElem (by rw [hTwPLen, hFlatLen])
  intro idx hidx1 _
  rw [pbt_flatMap_pairs_getElem (items.length / 2) pairFn idx (by omega)]
  have ⟨hP0, hP1⟩ := hPrefP (idx / 2) (by omega)
  dsimp only [pairFn]
  by_cases hev : idx % 2 = 0
  · simp only [hev, ↓reduceIte]; rw [hSGet _ (Nat.mod_lt _ hDegPos)]
    have hIdx : idx = 2 * (idx / 2) := by omega
    simpa only [← hIdx] using hP0
  · simp only [hev, ↓reduceIte]; rw [hSGet _ (Nat.mod_lt _ hDegPos)]
    have hIdx : idx = 2 * (idx / 2) + 1 := by omega
    simpa only [← hIdx] using hP1

private theorem pbt_cell_done_post {fShellPtr queuePtr nShellsOutPtr : BitVec 64}
    {hes : List PbtCellHeModel} {nF : Nat} {nShells : BitVec 64} {fsS qS : List Nat}
    {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hNsLe : nShells.toNat ≤ nF) (_hFLt : nF < 2 ^ 64)
    (hFsSLen : fsS.length = nF) (hQSLen : qS.length = nF) (hMani : PbtCellManifoldOk hes nF)
    (hDoneS : ∀ (t : Nat) (ht : t < fsS.length), t < nF → fsS[t]'ht < nShells.toNat)
    (hClS : ∀ (h : Nat) (hh : h < hes.length),
      fsS.getD (hes[h]'hh).faceId nF < nShells.toNat →
      fsS.getD (hes.getD (hes[h]'hh).twin default).faceId nF =
        fsS.getD (hes[h]'hh).faceId nF)
    (hmOut : (PbtU64ArrayAt fShellPtr fsS ⋆ PbtU64ArrayAt queuePtr qS ⋆
      cell64 nShellsOutPtr nShells ⋆ Eq mR) m) :
    ∃ (nShellsN : Nat) (faceShell : List Nat),
      nShellsN ≤ nF ∧ PbtShellPartitionOk hes nF nShellsN faceShell ∧
      (PbtU64ArrayAt fShellPtr faceShell ⋆ PbtU64Slots queuePtr nF ⋆
       cell64 nShellsOutPtr (BitVec.ofNat 64 nShellsN) ⋆ R) m := by
  have hNsBv : BitVec.ofNat 64 nShells.toNat = nShells :=
    BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_pbt (by omega))
  have hmSlots := pbtU64ArrayAt_to_slots (fperm% hmOut : (PbtU64ArrayAt queuePtr qS ⋆ _) m)
  rw [hQSLen] at hmSlots
  refine ⟨nShells.toNat, fsS, hNsLe, ⟨hFsSLen, fun h => by omega, ?_, ?_⟩, ?_⟩
  · intro f hf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hDoneS f (by omega) hf
  · intro h hh
    have hfLt : (hes[h]'hh).faceId < nF := by
      rcases hMani with ⟨h0, _⟩ | ⟨_, _, _, _, hall⟩; · omega
      · exact (hall h hh).1
    have hlt : fsS.getD (hes[h]'hh).faceId nF < nShells.toNat := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hDoneS _ (by omega) hfLt
    exact (hClS h hh hlt).symm
  · rw [hNsBv]; exact fperm% (sep_eq_to_pred_pbt hRm (fperm% hmSlots : (_ ⋆ Eq mR) m))

private theorem pbt_cell_empty_post {fShellPtr queuePtr nShellsOutPtr : BitVec 64}
    {hes : List PbtCellHeModel} {nFacesBv : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hHe0 : hes.length = 0) (hF0 : nFacesBv.toNat = 0)
    (hm : (R ⋆ (PbtU64Slots fShellPtr nFacesBv.toNat ⋆
      (PbtU64Slots queuePtr nFacesBv.toNat ⋆ cell64 nShellsOutPtr 0#64))) m) :
    ∃ (nShells : Nat) (faceShell : List Nat),
      nShells ≤ nFacesBv.toNat ∧ PbtShellPartitionOk hes nFacesBv.toNat nShells faceShell ∧
      (PbtU64ArrayAt fShellPtr faceShell ⋆ PbtU64Slots queuePtr nFacesBv.toNat ⋆
       cell64 nShellsOutPtr (BitVec.ofNat 64 nShells) ⋆ R) m := by
  refine ⟨0, [], Nat.zero_le _, ⟨by simp [hF0], fun _ => rfl, fun _ hf => by omega,
    fun _ hh => by omega⟩, ?_⟩
  have hEmpty : PbtU64Slots fShellPtr nFacesBv.toNat = PbtU64ArrayAt fShellPtr [] := by
    rw [hF0]; funext m'; simp [PbtU64Slots, PbtU64ArrayAt, array64]
  rw [← hEmpty]; fperm hm

private theorem pbt_cell_bfs_step_qh {hes : List PbtCellHeModel}
    {nF nShells seed qh qtE qVal : Nat} {fsS fsE qB qE : List Nat}
    (hCoreE : PbtBfsCore hes nF nShells seed qh qtE fsS fsE qE)
    (hQPrefQh : qE.getD qh nF = qB.getD qh nF)
    (hQGetB : qB.getD qh nF = qVal)
    (hCurE : ∀ (h : Nat) (hh : h < hes.length), (hes[h]'hh).faceId = qVal →
      fsE.getD (hes.getD (hes[h]'hh).twin default).faceId nF = nShells) :
    PbtBfsCore hes nF nShells seed (qh + 1) qtE fsS fsE qE := by
  rcases hCoreE with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun t ht h hh hfh => ?_⟩
  by_cases htq : t = qh
  · subst t; rw [hQPrefQh, hQGetB] at hfh; exact hCurE h hh hfh
  · exact h10 t (by omega) h hh hfh

private theorem pbt_pinch_pair_pref_step {items : List PbtPinchHeModel} {ord2 twP : List Nat}
    {startN p aN bN : Nat}
    (hDegPos : 0 < items.length) (hOrd2Len : ord2.length = items.length)
    (hTwPLen : twP.length = items.length) (h2p1 : 2 * p + 1 < items.length)
    (hOrd2Lt : ∀ (t : Nat) (_ht : t < items.length), ord2[t]'(by omega) < items.length)
    (hApEq : aN = (startN + 2 * p) % items.length)
    (hBpEq : bN = (startN + 2 * p + 1) % items.length)
    (hApLt : aN < items.length) (hBpLt : bN < items.length)
    (hPrefP : ∀ (k : Nat) (_hk : k < p),
      twP[2 * k]'(by omega) =
        (items[ord2[(startN + 2 * k) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ hDegPos)]'(
          hOrd2Lt _ (Nat.mod_lt _ hDegPos))).heId ∧
      twP[2 * k + 1]'(by omega) =
        (items[ord2[(startN + 2 * k + 1) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ hDegPos)]'(
          hOrd2Lt _ (Nat.mod_lt _ hDegPos))).heId) :
    let twN := (twP.set (2 * p) (items[ord2[aN]'(by omega)]'(hOrd2Lt aN hApLt)).heId).set
      (2 * p + 1) (items[ord2[bN]'(by omega)]'(hOrd2Lt bN hBpLt)).heId
    twN.length = items.length ∧
    ∀ (k : Nat) (_hk : k < p + 1),
      twN[2 * k]'(by simp [twN, hTwPLen]; omega) =
        (items[ord2[(startN + 2 * k) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ hDegPos)]'(
          hOrd2Lt _ (Nat.mod_lt _ hDegPos))).heId ∧
      twN[2 * k + 1]'(by simp [twN, hTwPLen]; omega) =
        (items[ord2[(startN + 2 * k + 1) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ hDegPos)]'(
          hOrd2Lt _ (Nat.mod_lt _ hDegPos))).heId := by
  refine ⟨by rw [List.length_set, List.length_set, hTwPLen], fun k hk => ?_⟩
  by_cases hkp : k = p
  · subst k
    rw [List.getElem_set_ne (by omega), List.getElem_set_self, List.getElem_set_self]
    have hA : ord2[aN]'(by omega) =
        ord2[(startN + 2 * p) % items.length]'(by rw [hOrd2Len]; exact Nat.mod_lt _ hDegPos) := by
      simp only [hApEq]
    have hB : ord2[bN]'(by omega) =
        ord2[(startN + 2 * p + 1) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ hDegPos) := by
      simp only [hBpEq]
    exact ⟨by simp only [hA], by simp only [hB]⟩
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    exact hPrefP k (by omega)

private theorem pbt_pinch_pair_done_post {arenaPtr orderPtr twinsPtr : BitVec 64}
    {st st3 : PbtArenaState} {items : List PbtPinchHeModel} {ord2 twP : List Nat}
    {startN : Nat} {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hDegGe2 : 2 ≤ items.length) (hDegLeM : items.length ≤ pbtMaxCount)
    (hDegEven : items.length % 2 = 0) (hOrd2Len : ord2.length = items.length)
    (hTwPLen : twP.length = items.length)
    (hOrd2Lt : ∀ (t : Nat) (_ht : t < items.length), ord2[t]'(by omega) < items.length)
    (hOrd2Inj : ∀ (a b : Nat) (_ha : a < items.length) (_hb : b < items.length), a ≠ b →
      ord2[a]'(by omega) ≠ ord2[b]'(by omega))
    (hAllOk : ∀ (t : Nat) (ht : t < items.length),
      (items[t]'ht).dir ≤ 1 ∧ (0 < (items[t]'ht).wu.len ∨ 0 < (items[t]'ht).wv.len))
    (hAlt3 : ∀ (k : Nat) (_hk : k < items.length),
      (items[ord2[k]'(by omega)]'(hOrd2Lt k (by omega))).dir ≠
      (items[ord2[(k + 1) % items.length]'(by rw [hOrd2Len]; exact Nat.mod_lt _ (by omega))]'(
        hOrd2Lt _ (Nat.mod_lt _ (by omega)))).dir)
    (hSrt3 : ∀ (k : Nat) (_hk : k < items.length) (h1 : k + 1 < items.length),
      let a := items[ord2[k]'(by omega)]'(hOrd2Lt k (by omega))
      let b := items[ord2[k + 1]'(by omega)]'(hOrd2Lt (k + 1) h1)
      pbtDihedralLt (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
                    (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) = true)
    (hStartEq : startN = if (items[ord2[0]'(by omega)]'(hOrd2Lt 0 (by omega))).dir == 1
      then 0 else 1)
    (hPrefP : ∀ (k : Nat) (_hk : k < items.length / 2),
      twP[2 * k]'(by omega) =
        (items[ord2[(startN + 2 * k) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ (by omega))]'(
          hOrd2Lt _ (Nat.mod_lt _ (by omega)))).heId ∧
      twP[2 * k + 1]'(by omega) =
        (items[ord2[(startN + 2 * k + 1) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ (by omega))]'(
          hOrd2Lt _ (Nat.mod_lt _ (by omega)))).heId)
    (hmP : (PbtArenaAt arenaPtr st3 ⋆ PbtU64ArrayAt orderPtr ord2 ⋆
      PbtU64ArrayAt twinsPtr twP ⋆ Eq mR) m) :
    let decItems : List PbtPinchItem := items.map fun it =>
      ⟨pbtNumVal st.limbs it.wu, pbtNumVal st.limbs it.wv, it.heId, it.dir⟩
    ∃ (ord twins : List Nat),
      2 ≤ items.length ∧ items.length ≤ pbtMaxCount ∧ items.length % 2 = 0 ∧
      ord.length = items.length ∧ twins.length = items.length ∧
      (∀ k, k < items.length → ord.getD k 0 < items.length) ∧
      (∀ k1 k2, k1 < items.length → k2 < items.length → k1 ≠ k2 →
        ord.getD k1 0 ≠ ord.getD k2 0) ∧
      (let sorted := ord.map fun idx => decItems.getD idx default
       (∀ k, k + 1 < items.length →
         pbtDihedralLt (sorted.getD k default).wu (sorted.getD k default).wv
                       (sorted.getD (k + 1) default).wu (sorted.getD (k + 1) default).wv = true) ∧
       (∀ k, k < items.length →
         (sorted.getD k default).dir ≤ 1 ∧
         (sorted.getD k default).dir ≠ (sorted.getD ((k + 1) % items.length) default).dir) ∧
       twins = (pbtDihedralTwinPairs sorted).flatMap fun pr => [pr.1, pr.2]) ∧
      (PbtArenaAt arenaPtr st3 ⋆ PbtU64ArrayAt orderPtr ord ⋆
       PbtU64ArrayAt twinsPtr twins ⋆ R) m := by
  intro decItems
  refine ⟨ord2, twP, hDegGe2, hDegLeM, hDegEven, hOrd2Len, hTwPLen, ?_, ?_, ?_,
    fperm% (sep_eq_to_pred_pbt hRm (fperm% hmP : (_ ⋆ Eq mR) m))⟩
  · intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hOrd2Lt k hk
  · intro k1 k2 h1 h2 hne
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hOrd2Inj k1 k2 h1 h2 hne
  · let sorted := ord2.map fun idx => decItems.getD idx default
    have hSGet : ∀ (k : Nat) (hk : k < items.length),
        sorted.getD k default =
          ⟨pbtNumVal st.limbs (items[ord2[k]'(by omega)]'(hOrd2Lt k hk)).wu,
           pbtNumVal st.limbs (items[ord2[k]'(by omega)]'(hOrd2Lt k hk)).wv,
           (items[ord2[k]'(by omega)]'(hOrd2Lt k hk)).heId,
           (items[ord2[k]'(by omega)]'(hOrd2Lt k hk)).dir⟩ := by
      intro k hk; dsimp only [sorted, decItems]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hOrd2Len]; exact hk),
        Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; exact hOrd2Lt k hk), Option.getD_some, List.getElem_map]
    refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
    · rw [hSGet k (by omega), hSGet (k + 1) hk]; exact hSrt3 k (by omega) hk
    · rw [hSGet k hk, hSGet ((k + 1) % items.length) (Nat.mod_lt _ (by omega))]
      exact ⟨(hAllOk _ (hOrd2Lt k hk)).1, hAlt3 k (by omega)⟩
    · exact pbt_pinch_twins_eq (by omega) hDegEven hOrd2Len hTwPLen hOrd2Lt hStartEq hPrefP

private def PbtCellHeAtOk (hes : List PbtCellHeModel) (nF k : Nat) (hk : k < hes.length) : Prop :=
  let e := hes[k]'hk
  e.faceId < nF ∧
  ∃ (htw : e.twin < hes.length) (hnx : e.next < hes.length) (hpv : e.prev < hes.length),
    e.twin ≠ k ∧ (hes[e.twin]'htw).twin = k ∧
    (hes[e.twin]'htw).v0 = e.v1 ∧ (hes[e.twin]'htw).v1 = e.v0 ∧
    (hes[e.next]'hnx).prev = k ∧ (hes[e.prev]'hpv).next = k ∧
    (hes[e.next]'hnx).faceId = e.faceId ∧ (hes[e.next]'hnx).v0 = e.v1

private def PbtCellSeedInv (fShellPtr queuePtr nShellsOutPtr oldOut : BitVec 64)
    (hes : List PbtCellHeModel) (nF seedN nsN : Nat) (mR ml : Mem 64) : Prop :=
  nsN ≤ seedN ∧
  ∃ (fsS qS : List Nat) (_hFsSLen : fsS.length = nF) (_hQSLen : qS.length = nF),
    (∀ (t : Nat) (ht : t < fsS.length), fsS[t]'ht < nsN ∨ fsS[t]'ht = nF) ∧
    (∀ (t : Nat) (ht : t < fsS.length), t < seedN → fsS[t]'ht < nsN) ∧
    (∀ (h : Nat) (hh : h < hes.length),
      fsS.getD (hes[h]'hh).faceId nF < nsN →
      fsS.getD (hes.getD (hes[h]'hh).twin default).faceId nF =
        fsS.getD (hes[h]'hh).faceId nF) ∧
    (PbtU64ArrayAt fShellPtr fsS ⋆ PbtU64ArrayAt queuePtr qS ⋆
     cell64 nShellsOutPtr oldOut ⋆ Eq mR) ml

private def PbtPinchHoleInv (arenaPtr orderPtr twinsPtr : BitVec 64) (st : PbtArenaState)
    (items : List PbtPinchHeModel) (i2N key jN doneN : Nat) (mR ml : Mem 64) : Prop :=
  jN ≤ i2N ∧ doneN ≤ 1 ∧
  ∃ (stJ : PbtArenaState) (ordJ : List Nat) (hOrdJLen : ordJ.length = items.length),
    stJ.Wf ∧ st.Extends stJ ∧
    (∀ (t : Nat) (ht : t < items.length), t ≠ jN →
      ordJ[t]'(by omega) < items.length ∧ ordJ[t]'(by omega) ≠ key) ∧
    (∀ (a b : Nat) (ha : a < items.length) (hb : b < items.length),
      a ≠ jN → b ≠ jN → a ≠ b → ordJ[a]'(by omega) ≠ ordJ[b]'(by omega)) ∧
    (PbtArenaAt arenaPtr stJ ⋆ PbtU64ArrayAt orderPtr ordJ ⋆
     PbtU64Slots twinsPtr items.length ⋆ Eq mR) ml

private def PbtPinchAltInv (arenaPtr orderPtr twinsPtr : BitVec 64) (st : PbtArenaState)
    (items : List PbtPinchHeModel) (ord2 : List Nat) (hOrd2Len : ord2.length = items.length)
    (hOrd2Lt : ∀ (t : Nat) (_ht : t < items.length), ord2[t]'(by omega) < items.length)
    (i3N : Nat) (mR ml : Mem 64) : Prop :=
  ∃ (hi3Le : i3N ≤ items.length) (st3 : PbtArenaState),
    st3.Wf ∧ st.Extends st3 ∧
    (∀ (k : Nat) (hk : k < i3N),
      (items[ord2[k]'(by omega)]'(hOrd2Lt k (by omega))).dir ≠
      (items[ord2[(k + 1) % items.length]'(by rw [hOrd2Len]; exact Nat.mod_lt _ (by omega))]'(
        hOrd2Lt _ (Nat.mod_lt _ (by omega)))).dir) ∧
    (∀ (k : Nat) (hk : k < i3N) (h1 : k + 1 < items.length),
      let a := items[ord2[k]'(by omega)]'(hOrd2Lt k (by omega))
      let b := items[ord2[k + 1]'(by omega)]'(hOrd2Lt (k + 1) h1)
      pbtDihedralLt (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
                    (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) = true) ∧
    (PbtArenaAt arenaPtr st3 ⋆ PbtU64ArrayAt orderPtr ord2 ⋆
     PbtU64Slots twinsPtr items.length ⋆ Eq mR) ml

private def PbtPinchPairInv (arenaPtr orderPtr twinsPtr : BitVec 64) (st3 : PbtArenaState)
    (items : List PbtPinchHeModel) (ord2 : List Nat) (hOrd2Len : ord2.length = items.length)
    (hOrd2Lt : ∀ (t : Nat) (_ht : t < items.length), ord2[t]'(by omega) < items.length)
    (startN pN : Nat) (mR ml : Mem 64) : Prop :=
  ∃ (hpLe : pN ≤ items.length / 2) (twP : List Nat) (hTwPLen : twP.length = items.length),
    (∀ (k : Nat) (hk : k < pN),
      twP[2 * k]'(by omega) =
        (items[ord2[(startN + 2 * k) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ (by omega))]'(
          hOrd2Lt _ (Nat.mod_lt _ (by omega)))).heId ∧
      twP[2 * k + 1]'(by omega) =
        (items[ord2[(startN + 2 * k + 1) % items.length]'(by
          rw [hOrd2Len]; exact Nat.mod_lt _ (by omega))]'(
          hOrd2Lt _ (Nat.mod_lt _ (by omega)))).heId) ∧
    (PbtArenaAt arenaPtr st3 ⋆ PbtU64ArrayAt orderPtr ord2 ⋆
     PbtU64ArrayAt twinsPtr twP ⋆ Eq mR) ml

private theorem pbt_cell_he_rel_loads {hesPtr : BitVec 64} {hes : List PbtCellHeModel}
    {m : Mem 64} {idx : Nat} (hRo : PbtCellHeRoArrayAt hesPtr hes m)
    (hLt : idx < hes.length) (hIdx64 : (BitVec.ofNat 64 idx).toNat = idx) :
    (hes[idx]'hLt).faceId < 2 ^ 64 ∧ (hes[idx]'hLt).v0 < 2 ^ 64 ∧
    (hes[idx]'hLt).v1 < 2 ^ 64 ∧ (hes[idx]'hLt).twin < 2 ^ 64 ∧
    (hes[idx]'hLt).next < 2 ^ 64 ∧ (hes[idx]'hLt).prev < 2 ^ 64 ∧
    loadVal m i64 (hesPtr + BitVec.ofNat 64 idx * (64 : BitVec 64)) =
      some (BitVec.ofNat 64 (hes[idx]'hLt).faceId) ∧
    loadVal m i64 (hesPtr + BitVec.ofNat 64 idx * (64 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 64 (hes[idx]'hLt).v0) ∧
    loadVal m i64 (hesPtr + BitVec.ofNat 64 idx * (64 : BitVec 64) + 16#64) =
      some (BitVec.ofNat 64 (hes[idx]'hLt).v1) ∧
    loadVal m i64 (hesPtr + BitVec.ofNat 64 idx * (64 : BitVec 64) + 24#64) =
      some (BitVec.ofNat 64 (hes[idx]'hLt).twin) ∧
    loadVal m i64 (hesPtr + BitVec.ofNat 64 idx * (64 : BitVec 64) + 32#64) =
      some (BitVec.ofNat 64 (hes[idx]'hLt).next) ∧
    loadVal m i64 (hesPtr + BitVec.ofNat 64 idx * (64 : BitVec 64) + 40#64) =
      some (BitVec.ofNat 64 (hes[idx]'hLt).prev) := by
  have hMul : hesPtr + BitVec.ofNat 64 idx * (64 : BitVec 64) =
      hesPtr + BitVec.ofNat 64 (64 * idx) := by rw [bv64_mul64_pbt, hIdx64]
  rcases hRo.2 idx hLt with ⟨h0, h1, h2, h3, h4, h5, _, _, l0, l1, l2, l3, l4, l5, _, _⟩
  rw [← hMul] at l0 l1 l2 l3 l4 l5
  exact ⟨h0, h1, h2, h3, h4, h5, l0, l1, l2, l3, l4, l5⟩

private theorem bv64_eq_ofNat_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h1 := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat_pbt ha, bv64_ofNat_toNat_pbt hb] at h1

private theorem bv64_eq_ofNat_bv {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 64)
    (h : BitVec.ofNat 64 a = b) : a = b.toNat := by
  have h1 := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat_pbt ha] at h1

/-! ## 2. `brep_pbt_extract_cellular_shells_wp` (`16`) -/

public theorem brep_pbt_extract_cellular_shells_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtExtractCellularShellsSpec xs m Q X →
      Func.wp Γ brep_pbt_extract_cellular_shells.body xs m Q X := by
  dsimp [brep_pbt_extract_cellular_shells]
  rintro ⟨hesPtr, nHeBv, nFacesBv, fShellPtr, queuePtr, nShellsOutPtr, ⟨⟩⟩ m Q X
    ⟨hes, oldOut, R, rfl, hFacesLt, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtU64Slots fShellPtr nFacesBv.toNat ⋆ PbtU64Slots queuePtr nFacesBv.toNat ⋆
      cell64 nShellsOutPtr oldOut) ⋆ R) m)
  have hmEq0 : (PbtU64Slots fShellPtr nFacesBv.toNat ⋆ PbtU64Slots queuePtr nFacesBv.toNat ⋆
      cell64 nShellsOutPtr oldOut ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hHesRoR := hRoR mR hRm; have hHeLenLt := hHesRoR.1
  have hHe64 := bv64_ofNat_toNat_pbt (n := hes.length) (by omega)
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hMaxBv : (0x0FFFFFFF : BitVec 64).toNat = pbtMaxCount := rfl
  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl; have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
  let nF := nFacesBv.toNat
  have hNFBv : BitVec.ofNat 64 nF = nFacesBv := BitVec.eq_of_toNat_eq (by
    rw [bv64_ofNat_toNat_pbt (by omega)])
  have hFail : ¬ PbtCellManifoldOk hes nF → Q (6#64, ()) m := fun hBad =>
    hQ 6#64 m (Or.inr rfl) ⟨fun h => absurd h (by decide), fun hm => absurd hm hBad⟩
      (fun h => absurd h (by decide)) (fun _ => rfl)
  unfold Func.wp brep_pbt_extract_cellular_shells_body
  apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (hes.length = 0 ∧ nF = 0))
  · rintro _ ⟨⟩ _ ⟨rfl, hNotBoth0⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hFail fun h => h.elim hNotBoth0 fun ⟨h1, _, _, _, _⟩ => by
            have := bv64_eq0_nat (n := hes.length) (by omega) (by assumption); omega
      · ftactic =>
          exact hFail fun h => h.elim hNotBoth0 fun ⟨_, h2, _, _, _⟩ => by
            have : nF = 0 := congrArg BitVec.toNat (by assumption : nFacesBv = 0#64); omega
      · ftactic => exact hFail fun h => h.elim hNotBoth0 fun ⟨_, _, h3, _, _⟩ => by omega
      · ftactic => exact hFail fun h => h.elim hNotBoth0 fun ⟨_, _, _, h4, _⟩ => by omega
      ftactic =>
      have hHePos : 0 < hes.length := bv64_ne0_pos (by assumption)
      have hFPos : 0 < nF := by
        have hne : nF ≠ 0 := fun h => (by assumption : nFacesBv ≠ 0#64) (BitVec.eq_of_toNat_eq h)
        omega
      have hHeLeM : hes.length ≤ pbtMaxCount := by omega
      have hFLeM : nF ≤ pbtMaxCount := by omega
      have hHesRo := pbtCellHeRoArrayAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hHesRoR
      floop_inv
        (inv := fun (h, ()) ml =>
          ml = m ∧ ∃ (hhLe : h.toNat ≤ hes.length),
          ∀ (k : Nat) (hk : k < h.toNat), PbtCellHeAtOk hes nF k (by omega))
        (μ := fun (h, ()) => hes.length - h.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk => by omega⟩
      · rename_i ihH hhLe hPrefH
        clear hm0 hOwn0 hRoR
        dsimp only [Blocks.get, vals, Arg.val]
        apply wp_ult_br_split
        · intro hHltBv
          clear hmEq0
          have hhLt : h.toNat < hes.length := by omega
          have hh1Nat := bv64_add1_toNat_pbt (x := h) (by omega)
          have hHRo := hHesRo.2 h.toNat hhLt
          rcases hHRo with ⟨hfb, hv0b, hv1b, htwb, hnxb, hpvb, _, _, lF, lV0, lV1, lTw, lNx, lPv, _,
            _⟩
          have hHMul := bv64_mul64_pbt hesPtr h
          rw [← hHMul] at lF lV0 lV1 lTw lNx lPv
          have hf64 := bv64_ofNat_toNat_pbt hfb; have htw64 := bv64_ofNat_toNat_pbt htwb
          have hnx64 := bv64_ofNat_toNat_pbt hnxb; have hpv64 := bv64_ofNat_toNat_pbt hpvb
          have hHall : PbtCellManifoldOk hes nF → PbtCellHeAtOk hes nF h.toNat hhLt := fun hm =>
            hm.elim (fun ⟨h0, _⟩ => by omega) (fun ⟨_, _, _, _, hall⟩ => hall h.toNat hhLt)
          fsimp [pbtWpU]
          refine ⟨_, lF, _, lTw, _, lNx, _, lPv, ?_⟩
          refine ⟨fun hc => hFail fun hm => by
            have := (hHall hm).1; simp [BitVec.ule] at hc; omega, fun h1 => ?_⟩
          refine ⟨fun hc => hFail fun hm => by
            obtain ⟨_, htw, _⟩ := hHall hm; simp [BitVec.ule] at hc; omega, fun h2 => ?_⟩
          refine ⟨fun hc => hFail fun hm => by
            obtain ⟨_, _, _, _, hne, _⟩ := hHall hm
            have hEq := congrArg BitVec.toNat hc; rw [htw64] at hEq; exact hne hEq, fun h3 => ?_⟩
          refine ⟨fun hc => hFail fun hm => by
            obtain ⟨_, _, hnx, _⟩ := hHall hm; simp [BitVec.ule] at hc; omega, fun h4 => ?_⟩
          refine ⟨fun hc => hFail fun hm => by
            obtain ⟨_, _, _, hpv, _⟩ := hHall hm; simp [BitVec.ule] at hc; omega, fun h5 => ?_⟩
          simp only [BitVec.ule, decide_eq_false_iff_not] at h1 h2 h4 h5
          have hfLt : (hes[h.toNat]'hhLt).faceId < nF := by omega
          have htwLt : (hes[h.toNat]'hhLt).twin < hes.length := by omega
          have hnxLt : (hes[h.toNat]'hhLt).next < hes.length := by omega
          have hpvLt : (hes[h.toNat]'hhLt).prev < hes.length := by omega
          have htwNe : (hes[h.toNat]'hhLt).twin ≠ h.toNat := fun heq =>
            h3 (BitVec.eq_of_toNat_eq (by rw [htw64, heq]))
          obtain ⟨_, htwv0b, htwv1b, htwtwb, _, _, _, lTwV0, lTwV1, lTwTw, _, _⟩ :=
            pbt_cell_he_rel_loads hHesRo htwLt htw64
          obtain ⟨hnxfb, hnxv0b, _, _, _, hnxpvb, lNxF, lNxV0, _, _, _, lNxPv⟩ :=
            pbt_cell_he_rel_loads hHesRo hnxLt hnx64
          obtain ⟨_, _, _, _, hpvnxb, _, _, _, _, _, lPvNx, _⟩ :=
            pbt_cell_he_rel_loads hHesRo hpvLt hpv64
          refine ⟨_, lTwTw, fun hc => hFail fun hm => by
            obtain ⟨_, _, _, _, _, htwEq, _⟩ := hHall hm
            exact hc (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_pbt htwtwb, htwEq])), fun h6 =>
              ?_⟩
          have hTwTwEq := bv64_eq_ofNat_bv htwtwb h6
          refine ⟨_, lTwV0, _, lV1, fun hc => hFail fun hm => by
            obtain ⟨_, _, _, _, _, _, hv0Eq, _⟩ := hHall hm; exact hc (by rw [hv0Eq]), fun h7 => ?_⟩
          have hTwV0Eq := bv64_eq_ofNat_nat htwv0b hv1b h7
          refine ⟨_, lTwV1, _, lV0, fun hc => hFail fun hm => by
            obtain ⟨_, _, _, _, _, _, _, hv1Eq, _⟩ := hHall hm
            exact hc (by rw [hv1Eq]), fun h8 => ?_⟩
          have hTwV1Eq := bv64_eq_ofNat_nat htwv1b hv0b h8
          refine ⟨_, lNxPv, fun hc => hFail fun hm => by
            obtain ⟨_, _, _, _, _, _, _, _, hnxp, _⟩ := hHall hm
            exact hc (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_pbt hnxpvb, hnxp])), fun h9 =>
              ?_⟩
          have hNxPvEq := bv64_eq_ofNat_bv hnxpvb h9
          refine ⟨_, lPvNx, fun hc => hFail fun hm => by
            obtain ⟨_, _, _, _, _, _, _, _, _, hpvn, _⟩ := hHall hm
            exact hc (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_pbt hpvnxb, hpvn])), fun h10 =>
              ?_⟩
          have hPvNxEq := bv64_eq_ofNat_bv hpvnxb h10
          refine ⟨_, lNxF, fun hc => hFail fun hm => by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hnxf, _⟩ := hHall hm
            exact hc (by rw [hnxf]), fun h11 => ?_⟩
          have hNxFEq := bv64_eq_ofNat_nat hnxfb hfb h11
          refine ⟨_, lNxV0, _, lV1, fun hc => hFail fun hm => by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnxv⟩ := hHall hm
            exact hc (by rw [hnxv]), fun h12 => ?_⟩
          have hNxV0Eq := bv64_eq_ofNat_nat hnxv0b hv1b h12
          have hh1' : (h + 1#64).toNat = h.toNat + 1 := hh1Nat
          apply ihH (h + 1#64, ()) m (by dsimp only; omega)
          dsimp only; refine ⟨rfl, by omega, fun k hk => ?_⟩
          by_cases hkh : k = h.toNat
          · subst hkh; exact ⟨hfLt, htwLt, hnxLt, hpvLt, htwNe, hTwTwEq, hTwV0Eq, hTwV1Eq,
              hNxPvEq, hPvNxEq, hNxFEq, hNxV0Eq⟩
          · exact hPrefH k (by omega)
        · intro hHgeBv
          have hhEq : h.toNat = hes.length := by omega
          have hMani : PbtCellManifoldOk hes nF := Or.inr ⟨hHePos, hFPos, hHeLeM, hFLeM,
            fun k hk => hPrefH k (by omega)⟩
          obtain ⟨fsInit, hFsILen, hm1⟩ := pbtU64Slots_to_array
            (fperm% hmEq0 : (PbtU64Slots fShellPtr nF ⋆ _) m)
          obtain ⟨qInit, hQILen, hm2⟩ := pbtU64Slots_to_array
            (fperm% hm1 : (PbtU64Slots queuePtr nF ⋆ _) m)
          clear ihH hhLe hPrefH hhEq hHesRo hm1 hmEq0 hHgeBv
          floop_inv
            (inv := fun (f, ()) mlF =>
              ∃ (hfLe : f.toNat ≤ nF) (fsF : List Nat) (hFsFLen : fsF.length = nF),
                (∀ (t : Nat) (ht : t < f.toNat), fsF[t]'(by omega) = nF) ∧
                (PbtU64ArrayAt fShellPtr fsF ⋆ PbtU64ArrayAt queuePtr qInit ⋆
                 cell64 nShellsOutPtr oldOut ⋆ Eq mR) mlF)
            (μ := fun (f, ()) => nF - f.toNat)
          · fjump; exact ⟨Nat.zero_le _, fsInit, hFsILen, fun _ ht => by omega, by fperm hm2⟩
          · rename_i mlF ihF hfLe fsF hFsFLen hInitF hmF
            clear hm2
            dsimp only [Blocks.get, vals, Arg.val]
            apply wp_ult_br_split
            · intro hfLtBv
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hfLt : f.toNat < nF := by omega
                  have hf1Nat := bv64_add1_toNat_pbt (x := f) (by omega)
                  obtain ⟨okS, hmS⟩ := pbtU64ArrayAt_store nF (by omega) (i := f.toNat) (by omega)
                    (fperm% hmF : (PbtU64ArrayAt fShellPtr fsF ⋆ _) mlF)
                  rw [← bv64_mul8_pbt] at okS hmS; rw [hNFBv] at hmS; clear hmF
                  apply wp_store64_pbt okS
                fsteps_nogrp
                · ftactic => have : (f + 1).toNat = f.toNat + 1 := hf1Nat; omega
                · ftactic =>
                  have hf1' : (f + 1).toNat = f.toNat + 1 := hf1Nat
                  refine ⟨by omega, fsF.set f.toNat nF, by simp [hFsFLen], fun t ht =>
                    ?_, by fperm hmS⟩
                  by_cases htf : t = f.toNat
                  · subst htf; rw [List.getElem_set_self]
                  · rw [List.getElem_set_ne (Ne.symm htf)]; exact hInitF t (by omega)
            · intro hfGeBv
              have hfEq : f.toNat = nF := by omega
              clear ihF hfGeBv
              floop_inv
                (inv := fun (nShells, seed, ()) mlS =>
                  seed.toNat ≤ nF ∧
                  PbtCellSeedInv fShellPtr queuePtr nShellsOutPtr oldOut hes nF
                    seed.toNat nShells.toNat mR mlS)
                (μ := fun (_, seed, ()) => nF - seed.toNat)
              · fjump
                refine ⟨Nat.zero_le _, Nat.zero_le _, fsF, qInit, hFsFLen, hQILen,
                  fun t ht => Or.inr (hInitF t (by omega)), fun _ _ ht => by omega,
                  fun _ _ h => by omega, hmF⟩
              · rename_i mlS ihS hSeedLe hSeedInv
                rcases hSeedInv with ⟨hNsLe, fsS, qS, hFsSLen, hQSLen, hDomS, hDoneS, hClS, hmS⟩
                clear hmF hInitF hFsFLen hfEq fsF hfLe
                dsimp only [Blocks.get, vals, Arg.val]
                apply wp_ult_br_split
                · intro hSeedLtBv
                  have hSeedLt : seed.toNat < nF := by omega
                  have hSeed1 := bv64_add1_toNat_pbt (x := seed) (by omega)
                  have hLdS := pbtU64ArrayAt_load (i := seed.toNat) (by omega)
                    (fperm% hmS : (PbtU64ArrayAt fShellPtr fsS ⋆ _) mlS)
                  rw [← bv64_mul8_pbt] at hLdS
                  apply wp_join_group (ts := [i64])
                    (P := fun (nsN, ()) mlN =>
                      PbtCellSeedInv fShellPtr queuePtr nShellsOutPtr oldOut hes nF
                        (seed.toNat + 1) nsN.toNat mR mlN)
                  · rintro _ ⟨nsN, ⟨⟩⟩ mlN hInvN
                    fsimp [pbtWpU]
                    apply ihS (nsN, seed + 1#64, ()) mlN (by dsimp only; rw [hSeed1]; omega)
                    rw [hSeed1]; exact ⟨by omega, hInvN⟩
                  · intro Jseed hJseed
                    fsimp [pbtWpU]
                    refine ⟨_, hLdS, ?_⟩
                    constructor
                    · intro hFsUnvisBv
                      have hFsUnvis : fsS[seed.toNat]'(by omega) = nF := by
                        have h1 := congrArg BitVec.toNat hFsUnvisBv
                        have hbd : fsS[seed.toNat]'(by omega) < 2 ^ 64 := by
                          rcases hDomS seed.toNat (by omega) with h | h <;> omega
                        rwa [bv64_ofNat_toNat_pbt hbd] at h1
                      have hNsLt : nShells.toNat < nF := by omega
                      have hNs1Nat := bv64_add1_toNat_pbt (x := nShells) (by omega)
                      obtain ⟨okFs0, hmFs0⟩ := pbtU64ArrayAt_store nShells.toNat (by omega)
                        (i := seed.toNat) (by omega) (fperm% hmS : (PbtU64ArrayAt fShellPtr fsS ⋆
                          _) mlS)
                      have hNsBv : BitVec.ofNat 64 nShells.toNat = nShells := BitVec.eq_of_toNat_eq
                        (bv64_ofNat_toNat_pbt (by omega))
                      rw [← bv64_mul8_pbt] at okFs0 hmFs0; rw [hNsBv] at hmFs0
                      obtain ⟨okQ0, hmQ0⟩ := pbtU64ArrayAt_store seed.toNat (by omega)
                        (i := 0) (by omega) (fperm% hmFs0 : (PbtU64ArrayAt queuePtr qS ⋆ _) _)
                      have hSeedBv : BitVec.ofNat 64 seed.toNat = seed := BitVec.eq_of_toNat_eq
                        (bv64_ofNat_toNat_pbt (by omega))
                      simp only [Nat.mul_zero, BitVec.add_zero] at okQ0 hmQ0; rw [hSeedBv] at hmQ0
                      clear hmS hmFs0
                      have hQZ : queuePtr + BitVec.signExtend 64 (0 : BitVec 32) * 8 = queuePtr :=
                        by
                        rw [show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide,
                          BitVec.add_zero]
                      rw [hQZ]; refine ⟨okFs0, okQ0, ?_⟩
                      let fsB0 := fsS.set seed.toNat nShells.toNat
                      let qB0 := qS.set 0 seed.toNat
                      floop_inv
                        (inv := fun (qh, qt, ()) mlB =>
                          ∃ (hQhLe : qh.toNat ≤ qt.toNat) (hQtLe : qt.toNat ≤ nF) (fsB qB :
                            List Nat),
                            PbtBfsCore hes nF nShells.toNat seed.toNat qh.toNat qt.toNat fsS fsB qB
                              ∧
                            (PbtU64ArrayAt fShellPtr fsB ⋆ PbtU64ArrayAt queuePtr qB ⋆
                             cell64 nShellsOutPtr oldOut ⋆ Eq mR) mlB)
                        (μ := fun (qh, _, ()) => nF - qh.toNat)
                      · fjump
                        exact ⟨by decide, by omega, fsB0, qB0,
                          by rw [h0Bv,
                            h1Bv]; exact pbt_bfs_core_init hFsSLen hQSLen hSeedLt hFsUnvis hNsLt
                              hDomS hClS hMani,
                          by fperm hmQ0⟩
                      · rename_i mlB ihB hQhLe hQtLe fsB qB hCoreB hmB
                        clear hmQ0
                        dsimp only [Blocks.get, vals, Arg.val]
                        apply wp_ult_br_split
                        · intro hQhLtBv
                          have hQhLt : qh.toNat < qt.toNat := by omega
                          have hQh1 := bv64_add1_toNat_pbt (x := qh) (by omega)
                          have hFsBLen := hCoreB.1; have hQBLen := hCoreB.2.1
                          have hLdCur := pbtU64ArrayAt_load (i := qh.toNat) (by omega)
                            (fperm% hmB : (PbtU64ArrayAt queuePtr qB ⋆ _) mlB)
                          rw [← bv64_mul8_pbt] at hLdCur
                          have hQGetB : qB.getD qh.toNat nF = qB[qh.toNat]'(by omega) := by
                            simp [List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem (show qh.toNat < qB.length by omega)]
                          have ⟨hCurLt, hCurFs⟩ := hCoreB.2.2.2.2.2.2.1 qh.toNat hQhLt
                          rw [hQGetB] at hCurLt hCurFs
                          fsimp [pbtWpU]; refine ⟨_, hLdCur, ?_⟩
                          floop_inv
                            (inv := fun (qtE, eh, ()) mlE =>
                              ∃ (hEhLe : eh.toNat ≤ hes.length) (hQtGe : qt.toNat ≤ qtE.toNat)
                                (hQtELe : qtE.toNat ≤ nF) (fsE qE : List Nat),
                                PbtBfsCore hes nF nShells.toNat seed.toNat qh.toNat qtE.toNat fsS
                                  fsE qE ∧
                                (∀ (t : Nat) (_ht : t < qt.toNat), qE.getD t nF = qB.getD t nF) ∧
                                (∀ (h : Nat) (hh : h < eh.toNat),
                                  (hes[h]'(by omega)).faceId = qB[qh.toNat]'(by omega) →
                                  fsE.getD (hes.getD (hes[h]'(by omega)).twin default).faceId nF =
                                    nShells.toNat) ∧
                                (PbtU64ArrayAt fShellPtr fsE ⋆ PbtU64ArrayAt queuePtr qE ⋆
                                 cell64 nShellsOutPtr oldOut ⋆ Eq mR) mlE)
                            (μ := fun (_, eh, ()) => hes.length - eh.toNat)
                          · fjump
                            exact ⟨Nat.zero_le _, Nat.le_refl _, hQtLe, fsB, qB, hCoreB,
                              fun _ _ => rfl, fun _ hh => by omega, hmB⟩
                          · rename_i mlE ihE hEhLe hQtGe hQtELe fsE qE hCoreE hQPrefE hCurE hmE
                            clear hmB
                            dsimp only [Blocks.get, vals, Arg.val]
                            apply wp_ult_br_split
                            · intro hEhLtBv
                              have hEhLt : eh.toNat < hes.length := by omega
                              have hEh1 := bv64_add1_toNat_pbt (x := eh) (by omega)
                              have hFsELen := hCoreE.1; have hQELen := hCoreE.2.1
                              have hRoE :=
                                pbtCellHeRoArrayAt_lift (fperm% hmE : (_ ⋆ Eq mR) mlE) hHesRoR
                              rcases hRoE.2 eh.toNat hEhLt with ⟨hEfb, _, _, hEtwb, _, _, _, _, lEF,
                                _, _, lETw, _, _, _, _⟩
                              have hEhMul := bv64_mul64_pbt hesPtr eh
                              rw [← hEhMul] at lEF lETw
                              apply wp_join_group (ts := [i64])
                                (P := fun (qtN, ()) mlN =>
                                  ∃ (h1 : qt.toNat ≤ qtN.toNat) (h2 : qtN.toNat ≤ nF) (fsN qN :
                                    List Nat),
                                    PbtBfsCore hes nF nShells.toNat seed.toNat qh.toNat qtN.toNat
                                      fsS fsN qN ∧
                                    (∀ (t : Nat) (_ht : t < qt.toNat),
                                      qN.getD t nF = qB.getD t nF) ∧
                                    (∀ (h : Nat) (hh : h < eh.toNat + 1),
                                      (hes[h]'(by omega)).faceId = qB[qh.toNat]'(by omega) →
                                      fsN.getD (hes.getD (hes[h]'(by omega)).twin default).faceId
                                        nF = nShells.toNat) ∧
                                    (PbtU64ArrayAt fShellPtr fsN ⋆ PbtU64ArrayAt queuePtr qN ⋆
                                     cell64 nShellsOutPtr oldOut ⋆ Eq mR) mlN)
                              · rintro _ ⟨qtN, ⟨⟩⟩ mlN ⟨h1, h2, fsN, qN, hCoreN, hQP, hCr, hmN⟩
                                fsimp [pbtWpU]
                                have he1' : (eh + 1#64).toNat = eh.toNat + 1 := hEh1
                                apply ihE (qtN, eh + 1#64, ()) mlN (by dsimp only; omega)
                                dsimp only; exact ⟨by omega, h1, h2, fsN, qN, hCoreN, hQP,
                                  fun h hh => hCr h (by omega), hmN⟩
                              · intro Je hJe
                                fsimp [pbtWpU]; refine ⟨_, lEF, ?_⟩; constructor
                                · intro hFaceEqBv
                                  have hFaceEq := bv64_eq_ofNat_nat hEfb (by omega) hFaceEqBv
                                  have hTwLt : (hes[eh.toNat]'hEhLt).twin < hes.length :=
                                    hMani.elim (fun ⟨h0, _⟩ => by omega)
                                      (fun ⟨_, _, _, _, hall⟩ => (hall eh.toNat hEhLt).2.1)
                                  obtain ⟨hNfFb, _, _, _, _, _, lNfF, _, _, _, _, _⟩ :=
                                    pbt_cell_he_rel_loads hRoE hTwLt (bv64_ofNat_toNat_pbt hEtwb)
                                  refine ⟨_, lETw, _, lNfF, ?_⟩
                                  let nf := (hes[(hes[eh.toNat]'hEhLt).twin]'hTwLt).faceId
                                  have hNfLt : nf < nF := hMani.elim (fun ⟨h0, _⟩ => by omega)
                                    (fun ⟨_, _, _, _, hall⟩ => (hall _ hTwLt).1)
                                  have hNfMul : fShellPtr + BitVec.ofNat 64 nf * (8 : BitVec 64) =
                                      fShellPtr + BitVec.ofNat 64 (8 * nf) := by
                                    rw [bv64_mul8_pbt, bv64_ofNat_toNat_pbt hNfFb]
                                  have hLdNf := pbtU64ArrayAt_load (i := nf) (by omega)
                                    (fperm% hmE : (PbtU64ArrayAt fShellPtr fsE ⋆ _) mlE)
                                  rw [← hNfMul] at hLdNf
                                  apply wp_join_group (ts := [i64]) (P :=
                                    fun (qtN, ()) ml' => Je (qtN, ()) ml')
                                  · rintro _ ⟨qtN, ⟨⟩⟩ ml' h; fsimp [pbtWpU]; exact h
                                  · intro _ hJ2
                                    fsimp [pbtWpU]; refine ⟨_, hLdNf, ?_⟩; constructor
                                    · intro hNfUnvisBv
                                      have hNfUnvis : fsE[nf]'(by omega) = nF := by
                                        have hbd : fsE[nf]'(by omega) < 2 ^ 64 := by
                                          rcases hCoreE.2.2.2.1 nf (by omega) with h | h <;> omega
                                        have h1 := congrArg BitVec.toNat hNfUnvisBv
                                        rwa [bv64_ofNat_toNat_pbt hbd] at h1
                                      have ⟨hQtELt, hCoreN, hQPN⟩ :=
                                        pbt_bfs_core_push (by omega) hQtELe hQtGe hSeedLt hNfLt
                                          hNsLt hCoreE hNfUnvis hQPrefE hMani
                                      have hQtE1 := bv64_add1_toNat_pbt (x := qtE) (by omega)
                                      obtain ⟨okFsN, hmFsN⟩ :=
                                        pbtU64ArrayAt_store nShells.toNat (by omega) (i := nf)
                                          (by omega)
                                          (fperm% hmE : (PbtU64ArrayAt fShellPtr fsE ⋆ _) mlE)
                                      rw [← hNfMul] at okFsN hmFsN; rw [hNsBv] at hmFsN
                                      obtain ⟨okQN, hmQN⟩ :=
                                        pbtU64ArrayAt_store nf (by omega) (i := qtE.toNat)
                                          (by omega)
                                          (fperm% hmFsN : (PbtU64ArrayAt queuePtr qE ⋆ _) _)
                                      rw [← bv64_mul8_pbt] at okQN hmQN; clear hmE hmFsN
                                      refine ⟨okFsN, okQN, ?_⟩
                                      apply hJ2 (qtE + 1#64, ()) _; apply hJe (qtE + 1#64, ()) _
                                      have hq1' : (qtE + 1#64).toNat = qtE.toNat + 1 := hQtE1
                                      exact ⟨by omega, by omega, _, _, by rw [hq1']; exact hCoreN,
                                        hQPN, pbt_bfs_eh_push_cur (nShells := nShells.toNat)
                                          (cur := qB[qh.toNat]'(by omega))
                                          hFsELen hEhLt hMani hTwLt rfl hNfLt hCurE, by fperm hmQN⟩
                                    · intro hNfNeBv
                                      have hNfNe : fsE[nf]'(by omega) ≠ nF := fun h =>
                                        hNfNeBv (by rw [h, hNFBv])
                                      have hCurFsE : fsE.getD (qB[qh.toNat]'(by omega)) nF =
                                          nShells.toNat := by
                                        have hqf := (hCoreE.2.2.2.2.2.2.1 qh.toNat (by omega)).2
                                        rwa [hQPrefE qh.toNat hQhLt, hQGetB] at hqf
                                      apply hJ2 (qtE, ()) mlE; apply hJe (qtE, ()) mlE
                                      exact ⟨hQtGe, hQtELe, fsE, qE, hCoreE, hQPrefE,
                                        pbt_bfs_eh_visited_cur hFsELen hEhLt hMani hTwLt hFaceEq
                                          hCurFsE hNfLt hNfNe hCoreE.2.2.2.1
                                          hCoreE.2.2.2.2.2.2.2.2.1 hCurE, hmE⟩
                                · intro hFNeBv
                                  have hFNe : (hes[eh.toNat]'hEhLt).faceId ≠
                                    qB[qh.toNat]'(by omega) := fun heq =>
                                    hFNeBv (by rw [heq])
                                  apply hJe (qtE, ()) mlE
                                  refine ⟨hQtGe, hQtELe, fsE, qE, hCoreE, hQPrefE, ?_, hmE⟩
                                  intro h hh hfh; by_cases hhe : h = eh.toNat
                                  · subst hhe; exact absurd hfh hFNe
                                  · exact hCurE h (by omega) hfh
                            · intro hEhGeBv
                              have hEhEq : eh.toNat = hes.length := by omega
                              have hQh1' : (qh + 1#64).toNat = qh.toNat + 1 := hQh1
                              fsimp [pbtWpU]
                              apply ihB (qh + 1#64, qtE, ()) mlE (by dsimp only; omega)
                              dsimp only; rw [hQh1']
                              exact ⟨by omega, hQtELe, fsE, qE,
                                pbt_cell_bfs_step_qh hCoreE (hQPrefE qh.toNat hQhLt) hQGetB
                                  (fun h hh => hCurE h (by omega)), hmE⟩
                        · intro hQhGeBv
                          have hQhEq : qh.toNat = qt.toNat := by omega
                          have hCoreB' :
                            PbtBfsCore hes nF nShells.toNat seed.toNat qt.toNat qt.toNat
                              fsS fsB qB := hQhEq ▸ hCoreB
                          have ⟨hDomU, hDoneU, hClU⟩ :=
                            pbt_bfs_core_done hFsSLen hSeedLt hQtLe hNsLt
                            hCoreB' hDoneS hMani
                          have hFsBLen := hCoreB.1; have hQBLen := hCoreB.2.1
                          clear ihB hQhLe hQtLe hCoreB hQhEq hQhGeBv
                          fsimp [pbtWpU]; apply hJseed (nShells + 1#64, ()) mlB
                          dsimp only; rw [hNs1Nat]
                          exact ⟨by omega, fsB, qB, hFsBLen, hQBLen, hDomU, hDoneU, hClU, hmB⟩
                    · intro hFsNeBv
                      have hFsNe : fsS[seed.toNat]'(by omega) ≠ nF :=
                        fun h => hFsNeBv (by rw [h, hNFBv])
                      have hFsLt : fsS[seed.toNat]'(by omega) < nShells.toNat := by
                        rcases hDomS seed.toNat (by omega) with h | h
                        · exact h
                        · exact absurd h hFsNe
                      apply hJseed (nShells, ()) mlS
                      refine ⟨by omega, fsS, qS, hFsSLen, hQSLen, hDomS, fun t ht htl =>
                        ?_, hClS, hmS⟩
                      by_cases hts : t = seed.toNat
                      · subst hts; exact hFsLt
                      · exact hDoneS t ht (by omega)
                · intro hSeedGeBv
                  have hSeedEq : seed.toNat = nF := by omega
                  obtain ⟨okOut, hmOut⟩ := store_cell64 nShells
                    (fperm% hmS : (cell64 nShellsOutPtr oldOut ⋆ _) mlS)
                  clear hmS hSeedGeBv
                  apply wp_store64_pbt okOut
                  exact hQ 1#64 _ (Or.inl rfl) ⟨fun _ => hMani, fun _ => rfl⟩
                    (fun _ => pbt_cell_done_post hRm (by omega) (by omega) hFsSLen hQSLen hMani
                      (fun t ht htl => hDoneS t ht (by omega)) hClS (fperm% hmOut))
                    (fun h => absurd h (by decide))
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hHe0 : hes.length = 0 := bv64_eq0_nat (n := hes.length) (by omega) (by assumption)
          have hF0 : nF = 0 := congrArg BitVec.toNat (by assumption : nFacesBv = 0#64)
          exact hQ 1#64 _ (Or.inl rfl) ⟨fun _ => Or.inl ⟨hHe0, hF0⟩, fun _ => rfl⟩
            (fun _ => pbt_cell_empty_post hHe0 hF0 (by fperm)) (fun h => absurd h (by decide))
      · ftactic => exact ⟨rfl, fun ⟨_, hF0⟩ =>
          (by assumption : nFacesBv ≠ 0#64) (BitVec.eq_of_toNat_eq hF0)⟩
      · ftactic => exact ⟨rfl, fun ⟨hHe0, _⟩ =>
          (by assumption : BitVec.ofNat 64 hes.length ≠ 0#64) (by rw [hHe0])⟩

#assert_std3 brep_pbt_extract_cellular_shells_wp

private def PbtPinchInitInv (arenaPtr orderPtr twinsPtr : BitVec 64) (st : PbtArenaState)
    (items : List PbtPinchHeModel) (nFwdN nBwdN iN : Nat) (mR ml : Mem 64) : Prop :=
  ∃ (hiLe : iN ≤ items.length) (hSum1 : nFwdN + nBwdN = iN)
    (ord1 : List Nat) (hOrd1Len : ord1.length = items.length),
    (∀ (t : Nat) (ht : t < iN),
      ord1[t]'(by omega) = t ∧ (items[t]'(by omega)).dir ≤ 1 ∧
      (0 < (items[t]'(by omega)).wu.len ∨ 0 < (items[t]'(by omega)).wv.len)) ∧
    (PbtArenaAt arenaPtr st ⋆ PbtU64ArrayAt orderPtr ord1 ⋆
     PbtU64Slots twinsPtr items.length ⋆ Eq mR) ml

private def PbtPinchSortInv (arenaPtr orderPtr twinsPtr : BitVec 64) (st : PbtArenaState)
    (items : List PbtPinchHeModel) (i2N : Nat) (mR ml : Mem 64) : Prop :=
  1 ≤ i2N ∧ i2N ≤ items.length ∧
  ∃ (st2 : PbtArenaState) (ord2 : List Nat) (hOrd2Len : ord2.length = items.length),
    st2.Wf ∧ st.Extends st2 ∧
    (∀ (t : Nat) (ht : t < items.length), ord2[t]'(by omega) < items.length) ∧
    (∀ (a b : Nat) (ha : a < items.length) (hb : b < items.length), a ≠ b →
      ord2[a]'(by omega) ≠ ord2[b]'(by omega)) ∧
    (PbtArenaAt arenaPtr st2 ⋆ PbtU64ArrayAt orderPtr ord2 ⋆
     PbtU64Slots twinsPtr items.length ⋆ Eq mR) ml

private theorem pbt_pinch_load_item_dir {itemsPtr orderPtr : BitVec 64}
    {items : List PbtPinchHeModel} {ord2 : List Nat} {P : Mem 64 → Prop} {mR m : Mem 64}
    {idx : BitVec 64} (hDegLt : items.length < 2 ^ 56)
    (hOrdLen : ord2.length = items.length) (hIdxLt : idx.toNat < items.length)
    (hValLt : ord2[idx.toNat]'(by omega) < items.length)
    (hm : (PbtU64ArrayAt orderPtr ord2 ⋆ P ⋆ Eq mR) m)
    (hIRoR : PbtPinchHeRoArrayAt itemsPtr items mR) :
    loadVal m i64 (orderPtr + idx * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (ord2[idx.toNat]'(by omega))) ∧
    (items[ord2[idx.toNat]'(by omega)]'hValLt).dir < 2 ^ 64 ∧
    (items[ord2[idx.toNat]'(by omega)]'hValLt).heId < 2 ^ 64 ∧
    loadVal m i64 (itemsPtr + BitVec.ofNat 64 (ord2[idx.toNat]'(by omega)) * (80 : BitVec 64) +
      64#64) = some (BitVec.ofNat 64 (items[ord2[idx.toNat]'(by omega)]'hValLt).heId) ∧
    loadVal m i64 (itemsPtr + BitVec.ofNat 64 (ord2[idx.toNat]'(by omega)) * (80 : BitVec 64) +
      72#64) = some (BitVec.ofNat 64 (items[ord2[idx.toNat]'(by omega)]'hValLt).dir) := by
  have hLdO := pbtU64ArrayAt_load (i := idx.toNat) (by omega)
    (fperm% hm : (PbtU64ArrayAt orderPtr ord2 ⋆ _) m)
  rw [← bv64_mul8_pbt] at hLdO
  have h64 := bv64_ofNat_toNat_pbt (n := ord2[idx.toNat]'(by omega)) (by omega)
  have hIRo := pbtPinchHeRoArrayAt_lift (fperm% hm : (_ ⋆ Eq mR) m) hIRoR
  have hR := hIRo.2 _ hValLt
  have hMul : itemsPtr + BitVec.ofNat 64 (ord2[idx.toNat]'(by omega)) * (80 : BitVec 64) =
      itemsPtr + BitVec.ofNat 64 (80 * (ord2[idx.toNat]'(by omega))) := by
    rw [bv64_mul80_pbt, h64]
  exact ⟨hLdO, hR.2.1, hR.1, by rw [hMul]; exact hR.2.2.2.2.1, by rw [hMul]; exact hR.2.2.2.2.2⟩

private theorem pbt_pinch_bpos_mod_cases {aPos : BitVec 64} {deg startN pN : Nat}
    (hDegPos : 2 ≤ deg) (hDeg64 : (BitVec.ofNat 64 deg).toNat = deg)
    (_hApLt : aPos.toNat < deg) (hAp1 : (aPos + 1).toNat = aPos.toNat + 1)
    (hApEq : aPos.toNat = (startN + 2 * pN) % deg) :
    (aPos.toNat + 1 = deg →
      ((aPos + 1) - BitVec.ofNat 64 deg).toNat = (startN + 2 * pN + 1) % deg) ∧
    (aPos.toNat + 1 < deg → (aPos + 1).toNat = (startN + 2 * pN + 1) % deg) := by
  constructor
  · intro h1
    have hSub : ((aPos + 1) - BitVec.ofNat 64 deg).toNat = 0 := by
      rw [BitVec.toNat_sub, hAp1, hDeg64]; omega
    rw [hSub, Nat.add_mod, ← hApEq, Nat.mod_eq_of_lt (by omega : 1 < deg), h1, Nat.mod_self]
  · intro h1
    rw [hAp1, Nat.add_mod, ← hApEq, Nat.mod_eq_of_lt (by omega : 1 < deg),
      Nat.mod_eq_of_lt (by omega)]

private theorem pbt_pinch_init_loads {itemsPtr : BitVec 64} {items : List PbtPinchHeModel}
    {P : Mem 64 → Prop} {mR m : Mem 64} {i : BitVec 64} (hiLt : i.toNat < items.length)
    (hm : (P ⋆ Eq mR) m) (hIRoR : PbtPinchHeRoArrayAt itemsPtr items mR) :
    (items[i.toNat]'hiLt).dir < 2 ^ 64 ∧ (items[i.toNat]'hiLt).wu.len < 2 ^ 64 ∧
    (items[i.toNat]'hiLt).wv.len < 2 ^ 64 ∧
    loadVal m i64 (itemsPtr + i * (80 : BitVec 64) + 72#64) =
      some (BitVec.ofNat 64 (items[i.toNat]'hiLt).dir) ∧
    loadVal m i64 (itemsPtr + i * (80 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 64 (items[i.toNat]'hiLt).wu.len) ∧
    loadVal m i64 (itemsPtr + i * (80 : BitVec 64) + 32#64 + 8#64) =
      some (BitVec.ofNat 64 (items[i.toNat]'hiLt).wv.len) := by
  have hIRo1 := pbtPinchHeRoArrayAt_lift hm hIRoR
  rcases hIRo1.2 i.toNat hiLt with ⟨_, hDirb, hWuRo, hWvRo, _, lDir⟩
  have hIMul := bv64_mul80_pbt itemsPtr i
  have lWuL := hWuRo.2.2.2.2.2.1; have lWvL := hWvRo.2.2.2.2.2.1
  rw [← hIMul] at lDir lWuL lWvL
  exact ⟨hDirb, hWuRo.2.1, hWvRo.2.1, lDir, lWuL, lWvL⟩

private theorem pbt_pinch_init_step {items : List PbtPinchHeModel} {ord1 : List Nat}
    {iN : Nat} (hiLt : iN < items.length) (hOrd1Len : ord1.length = items.length)
    (hDirLe1 : (items[iN]'hiLt).dir ≤ 1)
    (hNzI : 0 < (items[iN]'hiLt).wu.len ∨ 0 < (items[iN]'hiLt).wv.len)
    (hPref1 : ∀ (t : Nat) (_ht : t < iN),
      ord1[t]'(by omega) = t ∧ (items[t]'(by omega)).dir ≤ 1 ∧
      (0 < (items[t]'(by omega)).wu.len ∨ 0 < (items[t]'(by omega)).wv.len)) :
    (ord1.set iN iN).length = items.length ∧
    ∀ (t : Nat) (_ht : t < iN + 1),
      (ord1.set iN iN)[t]'(by simp [hOrd1Len]; omega) = t ∧ (items[t]'(by omega)).dir ≤ 1 ∧
      (0 < (items[t]'(by omega)).wu.len ∨ 0 < (items[t]'(by omega)).wv.len) := by
  refine ⟨by simp [hOrd1Len], fun t ht => ?_⟩
  by_cases hti : t = iN
  · subst hti; rw [List.getElem_set_self]; exact ⟨rfl, hDirLe1, hNzI⟩
  · rw [List.getElem_set_ne (Ne.symm hti)]; exact hPref1 t (by omega)

private theorem pbt_pinch_alt_loads2 {orderPtr : BitVec 64} {items : List PbtPinchHeModel}
    {ord2 : List Nat} {P : Mem 64 → Prop} {m : Mem 64} {i3 : BitVec 64}
    (hDegLt : items.length < 2 ^ 56) (hOrd2Len : ord2.length = items.length)
    (hi31Lt : i3.toNat + 1 < items.length) (hi31Nat : (i3 + 1#64).toNat = i3.toNat + 1)
    (hO1Lt : ord2[i3.toNat + 1]'(by omega) < items.length)
    (hm : (PbtU64ArrayAt orderPtr ord2 ⋆ P) m) :
    (BitVec.ofNat 64 (ord2[i3.toNat + 1]'(by omega))).toNat = ord2[i3.toNat + 1]'(by omega) ∧
    loadVal m i64 (orderPtr + i3 * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (ord2[i3.toNat]'(by omega))) ∧
    loadVal m i64 (orderPtr + (i3 + 1#64) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (ord2[i3.toNat + 1]'(by omega))) := by
  have hLdOi' := pbtU64ArrayAt_load (i := i3.toNat) (by omega) hm
  have hLdO1 := pbtU64ArrayAt_load (i := i3.toNat + 1) (by omega) hm
  have hi1Mul : orderPtr + (i3 + 1#64) * (8 : BitVec 64) =
      orderPtr + BitVec.ofNat 64 (8 * (i3.toNat + 1)) := by rw [bv64_mul8_pbt, hi31Nat]
  rw [← bv64_mul8_pbt] at hLdOi'; rw [← hi1Mul] at hLdO1
  exact ⟨bv64_ofNat_toNat_pbt (n := ord2[i3.toNat + 1]'(by omega)) (by omega), hLdOi', hLdO1⟩

private theorem pbt_pinch_or2_nz {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hne : (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) ≠ 0#64) : 0 < a ∨ 0 < b :=
  Classical.byContradiction fun h => hne ((bv64_or2_eq0_iff ha hb).mpr ⟨by omega, by omega⟩)

private theorem pbt_pinch_pair_store2 {twinsPtr : BitVec 64} {twP : List Nat}
    {P : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {va vb : Nat}
    (hva : va < 2 ^ 64) (hvb : vb < 2 ^ 64) (h2p1 : 2 * p.toNat + 1 < twP.length)
    (h2pBv : (p <<< (1 : BitVec 64)).toNat = 2 * p.toNat)
    (h2p1Lt : 2 * p.toNat + 1 < 2 ^ 64)
    (hm : (PbtU64ArrayAt twinsPtr twP ⋆ P) m) :
    let a0 := twinsPtr + (p <<< (1 : BitVec 64)) * (8 : BitVec 64)
    let a1 := twinsPtr + ((p <<< (1 : BitVec 64)) + (1 : BitVec 64)) * (8 : BitVec 64)
    let m1 := storeMem m i64 a0 (BitVec.ofNat 64 va)
    storeOk m i64 a0 ∧
    (PbtU64ArrayAt twinsPtr (twP.set (2 * p.toNat) va) ⋆ P) m1 ∧
    storeOk m1 i64 a1 ∧
    (PbtU64ArrayAt twinsPtr ((twP.set (2 * p.toNat) va).set (2 * p.toNat + 1) vb) ⋆ P)
      (storeMem m1 i64 a1 (BitVec.ofNat 64 vb)) := by
  obtain ⟨okT0, hmT0⟩ := pbtU64ArrayAt_store va hva (i := 2 * p.toNat) (by omega) hm
  have h2pMul : twinsPtr + (p <<< (1 : BitVec 64)) * (8 : BitVec 64) =
      twinsPtr + BitVec.ofNat 64 (8 * (2 * p.toNat)) := by rw [bv64_mul8_pbt, h2pBv]
  rw [← h2pMul] at okT0 hmT0
  obtain ⟨okT1, hmT1⟩ := pbtU64ArrayAt_store vb hvb (i := 2 * p.toNat + 1) (by simp; omega) hmT0
  have h2p1Bv : ((p <<< (1 : BitVec 64)) + (1 : BitVec 64)).toNat = 2 * p.toNat + 1 := by
    rw [BitVec.toNat_add, h2pBv, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt h2p1Lt]
  have h2p1Mul : twinsPtr + ((p <<< (1 : BitVec 64)) + (1 : BitVec 64)) * (8 : BitVec 64) =
      twinsPtr + BitVec.ofNat 64 (8 * (2 * p.toNat + 1)) := by rw [bv64_mul8_pbt, h2p1Bv]
  rw [← h2p1Mul] at okT1 hmT1
  exact ⟨okT0, hmT0, okT1, hmT1⟩

private theorem pbt_pinch_load_item0 {itemsPtr orderPtr : BitVec 64}
    {items : List PbtPinchHeModel} {ord2 : List Nat} {P : Mem 64 → Prop} {mR m : Mem 64}
    (hDegLt : items.length < 2 ^ 56) (hDegPos : 0 < items.length)
    (hOrdLen : ord2.length = items.length) (hO0Lt : ord2[0]'(by omega) < items.length)
    (hm : (PbtU64ArrayAt orderPtr ord2 ⋆ P ⋆ Eq mR) m)
    (hIRoR : PbtPinchHeRoArrayAt itemsPtr items mR) :
    loadVal m i64 (orderPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8) =
      some (BitVec.ofNat 64 (ord2[0]'(by omega))) ∧
    (items[ord2[0]'(by omega)]'hO0Lt).dir < 2 ^ 64 ∧
    loadVal m i64 (itemsPtr + BitVec.ofNat 64 (ord2[0]'(by omega)) * (80 : BitVec 64) + 72#64) =
      some (BitVec.ofNat 64 (items[ord2[0]'(by omega)]'hO0Lt).dir) := by
  have hLdO := pbtU64ArrayAt_load (i := 0) (by omega)
    (fperm% hm : (PbtU64ArrayAt orderPtr ord2 ⋆ _) m)
  rw [show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide, BitVec.add_zero]
  simp only [Nat.mul_zero, BitVec.add_zero] at hLdO
  have h64 := bv64_ofNat_toNat_pbt (n := ord2[0]'(by omega)) (by omega)
  have hIRo := pbtPinchHeRoArrayAt_lift (fperm% hm : (_ ⋆ Eq mR) m) hIRoR
  have hR := hIRo.2 _ hO0Lt
  have hMul : itemsPtr + BitVec.ofNat 64 (ord2[0]'(by omega)) * (80 : BitVec 64) =
      itemsPtr + BitVec.ofNat 64 (80 * (ord2[0]'(by omega))) := by rw [bv64_mul80_pbt, h64]
  exact ⟨hLdO, hR.2.1, by rw [hMul]; exact hR.2.2.2.2.2⟩

/-! ## 3. `brep_pbt_pair_pinch_edge_wp` (`15`) -/

public theorem brep_pbt_pair_pinch_edge_wp (Γ : Env)
    (hLt : Γ.Has "brep_pbt_dihedral_lt" brepPbtDihedralLtSpec) :
    ∀ xs m Q X, brepPbtPairPinchEdgeSpec xs m Q X →
      Func.wp Γ brep_pbt_pair_pinch_edge.body xs m Q X := by
  dsimp [brep_pbt_pair_pinch_edge]
  rintro ⟨arenaPtr, itemsPtr, degBv, orderPtr, twinsPtr, ⟨⟩⟩ m Q X
    ⟨st, items, R, rfl, hInI, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaAt arenaPtr st ⋆ PbtU64Slots orderPtr items.length ⋆
      PbtU64Slots twinsPtr items.length) ⋆ R) m)
  have hmEq0 : (PbtArenaAt arenaPtr st ⋆ PbtU64Slots orderPtr items.length ⋆
      PbtU64Slots twinsPtr items.length ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hIRoR := hRoR mR hRm; have hDegLt := hIRoR.1
  obtain ⟨_, _, hWf0, _, _, _⟩ := pbtArenaAt_open8 (fperm% hmEq0 : (PbtArenaAt arenaPtr st ⋆ _) m)
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hMaxBv : (0x0FFFFFFF : BitVec 64).toNat = pbtMaxCount := rfl
  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl; have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
  have h2Bv : (2 : BitVec 64).toNat = 2 := rfl; have h5Bv : (5 : BitVec 64).toNat = 5 := rfl
  have hDeg64 := bv64_ofNat_toNat_pbt (n := items.length) (by omega)
  have hFailSlots : ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
      (rc = 5#64 ∨ rc = 6#64) → st'.Wf → st.Extends st' →
      (PbtArenaAt arenaPtr st' ⋆ PbtU64Slots orderPtr items.length ⋆
       PbtU64Slots twinsPtr items.length ⋆ Eq mR) m' → Q (rc, ()) m' :=
    fun rc st' m' hrc hWf' hE' hm' => hQ rc st' m' (Or.inr hrc) hWf' hE'
      (fun h => by rcases hrc with rfl | rfl <;> exact absurd h (by decide))
      (fun _ => fperm% (sep_eq_to_pred_pbt hRm (fperm% hm' : (_ ⋆ Eq mR) m')))
  have hFailOrd : ∀ (rc : BitVec 64) (st' : PbtArenaState) (ord : List Nat) (m' : Mem 64),
      (rc = 5#64 ∨ rc = 6#64) → st'.Wf → st.Extends st' → ord.length = items.length →
      (PbtArenaAt arenaPtr st' ⋆ PbtU64ArrayAt orderPtr ord ⋆
       PbtU64Slots twinsPtr items.length ⋆ Eq mR) m' → Q (rc, ()) m' :=
    fun rc st' ord m' hrc hWf' hE' hOL hm' => hFailSlots rc st' m' hrc hWf' hE'
      (by have h1 := pbtU64ArrayAt_to_slots (fperm% hm' : (PbtU64ArrayAt orderPtr ord ⋆ _) m')
          rw [hOL] at h1; fperm h1)
  unfold Func.wp brep_pbt_pair_pinch_edge_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hFailSlots 6#64 st m (Or.inr rfl) hWf0 (pbtArenaExtends_refl st) hmEq0
    · ftactic => exact hFailSlots 6#64 st m (Or.inr rfl) hWf0 (pbtArenaExtends_refl st) hmEq0
    · ftactic => exact hFailSlots 6#64 st m (Or.inr rfl) hWf0 (pbtArenaExtends_refl st) hmEq0
    ftactic =>
    have hDegGe2 : 2 ≤ items.length := by omega
    have hDegLeM : items.length ≤ pbtMaxCount := by omega
    have hDegEven : items.length % 2 = 0 := by
      have h1 := congrArg BitVec.toNat (by assumption :
        (BitVec.ofNat 64 items.length &&& 1#64) = 0#64)
      rw [bv64_and1_toNat, hDeg64] at h1; exact h1
    obtain ⟨ord0, hOrd0Len, hmOrd0⟩ := pbtU64Slots_to_array
      (fperm% hmEq0 : (PbtU64Slots orderPtr items.length ⋆ _) m)
    clear hmEq0 hm0
    floop_inv (inv := fun (nFwd, nBwd, i, ()) ml1 =>
        PbtPinchInitInv arenaPtr orderPtr twinsPtr st items nFwd.toNat nBwd.toNat i.toNat mR ml1)
      (μ := fun (_, _, i, ()) => items.length - i.toNat)
    · fjump; exact ⟨Nat.zero_le _, rfl, ord0, hOrd0Len, fun _ ht => by omega, by fperm hmOrd0⟩
    · rename_i ml1 hInit1 ih1; rcases hInit1 with ⟨hiLe, hSum1, ord1, hOrd1Len, hPref1, hm1⟩
      clear hmOrd0; dsimp only [Blocks.get, vals, Arg.val]; apply wp_ult_br_split
      · intro hiLtBv
        sym =>
          fsteps_nogrp; ftactic =>
            have hFailI := hFailOrd 6#64 st ord1 ml1 (Or.inr rfl) hWf0 (pbtArenaExtends_refl st)
              hOrd1Len hm1
            have hiLt : i.toNat < items.length := by omega
            have hi1Nat := bv64_add1_toNat_pbt (x := i) (by omega)
            obtain ⟨hDirb, hWuLb, hWvLb, lDir, lWuL, lWvL⟩ :=
              pbt_pinch_init_loads hiLt (fperm% hm1 : (_ ⋆ Eq mR) ml1) hIRoR
            apply wp_load64_pbt lDir
          fsteps_nogrp
          · ftactic => exact hFailI
          ftactic =>
            have hDirLe1 : (items[i.toNat]'hiLt).dir ≤ 1 := by
              have := bv64_ofNat_toNat_pbt hDirb; omega
            apply wp_load64_pbt lWuL
          fsteps_nogrp; ftactic => apply wp_load64_add_pbt lWvL
          fsteps_nogrp
          · ftactic => exact hFailI
          ftactic =>
            have hNzI := pbt_pinch_or2_nz hWuLb hWvLb (by assumption)
            apply wp_join_group (ts := [i64, i64])
              (P := fun (nfN, nbN, ()) mlN => ml1 = mlN ∧ nfN.toNat + nbN.toNat = i.toNat + 1)
          · ftactic => rintro _ ⟨nfN, nbN, ⟨⟩⟩ _ ⟨rfl, hSumN⟩
            fsteps_nogrp; ftactic =>
              obtain ⟨okO, hmO⟩ := pbtU64ArrayAt_store i.toNat (by omega) (i := i.toNat) (by omega)
                (fperm% hm1 : (PbtU64ArrayAt orderPtr ord1 ⋆ _) ml1)
              have hiBv : BitVec.ofNat 64 i.toNat = i :=
                BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_pbt (by omega))
              rw [← bv64_mul8_pbt] at okO hmO; rw [hiBv] at hmO; clear hm1
              apply wp_store64_pbt okO
            fsteps_nogrp
            · ftactic => have : (i + 1).toNat = i.toNat + 1 := hi1Nat; omega
            · ftactic =>
              have hi1' : (i + 1).toNat = i.toNat + 1 := hi1Nat
              have ⟨hL1, hP1⟩ := pbt_pinch_init_step hiLt hOrd1Len hDirLe1 hNzI hPref1
              exact ⟨by omega, by omega, _, hL1, fun t ht => hP1 t (by omega), by fperm hmO⟩
          · ftactic => intro _ _
            fsteps_nogrp
            · ftactic =>
                have : (nFwd + 1).toNat = nFwd.toNat + 1 := bv64_add1_toNat_pbt (by omega)
                exact ⟨rfl, by omega⟩
            · ftactic =>
                have : (nBwd + 1).toNat = nBwd.toNat + 1 := bv64_add1_toNat_pbt (by omega)
                exact ⟨rfl, by omega⟩
      · intro hiGeBv
        have hiEq1 : i.toNat = items.length := by omega
        have hAllOk : ∀ (t : Nat) (ht : t < items.length),
            (items[t]'ht).dir ≤ 1 ∧ (0 < (items[t]'ht).wu.len ∨ 0 < (items[t]'ht).wv.len) :=
          fun t ht => ⟨(hPref1 t (by omega)).2.1, (hPref1 t (by omega)).2.2⟩
        clear ih1 hiGeBv
        fsimp [pbtWpU]; constructor
        · intro _; exact hFailOrd 6#64 st ord1 ml1 (Or.inr rfl) hWf0 (pbtArenaExtends_refl st)
            hOrd1Len hm1
        · intro _
          floop_inv
            (inv := fun (i2, ()) ml2 =>
              PbtPinchSortInv arenaPtr orderPtr twinsPtr st items i2.toNat mR ml2)
            (μ := fun (i2, ()) => items.length - i2.toNat)
          · fjump
            refine ⟨by decide, by omega, st, ord1, hOrd1Len, hWf0, pbtArenaExtends_refl st,
              fun t ht => by rw [(hPref1 t (by omega)).1]; exact ht,
              fun a b ha hb hab =>
                by rw [(hPref1 a (by omega)).1, (hPref1 b (by omega)).1]; exact hab,
              hm1⟩
          · rename_i ml2 hSort2 ih2
            rcases hSort2 with ⟨hi2Ge, hi2Le, st2, ord2, hOrd2Len, hWf2, hExt2, hOrd2Lt, hOrd2Inj,
              hm2⟩
            clear hm1
            dsimp only [Blocks.get, vals, Arg.val]
            apply wp_ult_br_split
            · intro hi2LtBv
              have hi2Lt : i2.toNat < items.length := by omega
              have hi21Nat := bv64_add1_toNat_pbt (x := i2) (by omega)
              have hLdKey := pbtU64ArrayAt_load (i := i2.toNat) (by omega)
                (fperm% hm2 : (PbtU64ArrayAt orderPtr ord2 ⋆ _) ml2)
              rw [← bv64_mul8_pbt] at hLdKey
              let key := ord2[i2.toNat]'(by omega)
              have hKeyLt : key < items.length := hOrd2Lt i2.toNat hi2Lt
              have hKey64 := bv64_ofNat_toNat_pbt (n := key) (by omega)
              fsimp [pbtWpU]; refine ⟨_, hLdKey, ?_⟩
              floop_inv
                (inv := fun (j, done, ()) mlJ =>
                  PbtPinchHoleInv arenaPtr orderPtr twinsPtr st items i2.toNat key
                    j.toNat done.toNat mR mlJ)
                (μ := fun (j, done, ()) => j.toNat + (1 - done.toNat))
              · fjump
                exact ⟨Nat.le_refl _, by decide, st2, ord2, hOrd2Len, hWf2, hExt2,
                  fun t ht htn => ⟨hOrd2Lt t ht, hOrd2Inj t i2.toNat ht hi2Lt htn⟩,
                  fun a b ha hb _ _ hab => hOrd2Inj a b ha hb hab, hm2⟩
              · rename_i mlJ hHoleJ ihJ
                rcases hHoleJ with ⟨hjLe, hDone01, stJ, ordJ, hOrdJLen, hWfJ, hExtJ, hNoKeyJ, hInjJ,
                  hmJ⟩
                clear hm2
                dsimp only [Blocks.get, vals, Arg.val]
                apply wp_join_group (ts := []) (P := fun () mlE => mlJ = mlE)
                · rintro _ ⟨⟩ _ rfl
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      obtain ⟨okFill, hmFill⟩ := pbtU64ArrayAt_store key (by omega)
                        (i := j.toNat) (by omega) (fperm% hmJ : (PbtU64ArrayAt orderPtr ordJ ⋆
                          _) mlJ)
                      rw [← bv64_mul8_pbt] at okFill hmFill; clear hmJ; apply wp_store64_pbt okFill
                    fsteps_nogrp
                    · ftactic => have : (i2 + 1).toNat = i2.toNat + 1 := hi21Nat; omega
                    · ftactic =>
                      have hFl := pbt_perm_hole_fill hOrdJLen (by omega) hKeyLt hNoKeyJ hInjJ
                      have hi21' : (i2 + 1).toNat = i2.toNat + 1 := hi21Nat; rw [hi21']
                      exact ⟨by omega, by omega, stJ, _, hFl.1, hWfJ, hExtJ, hFl.2.1, hFl.2.2,
                        by fperm hmFill⟩
                · intro _ _
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjPos : 0 < j.toNat := by omega
                        have hj1Nat := bv64_sub1_toNat_pbt (x := j) hjPos
                        have hDone0 : done.toNat = 0 :=
                          congrArg BitVec.toNat (by assumption : done = 0#64)
                        have hLdPrev := pbtU64ArrayAt_load (i := j.toNat - 1) (by omega)
                          (fperm% hmJ : (PbtU64ArrayAt orderPtr ordJ ⋆ _) mlJ)
                        have hjSubMul : orderPtr + (j - 1#64) * (8 : BitVec 64) =
                            orderPtr + BitVec.ofNat 64 (8 * (j.toNat - 1)) := by
                              rw [bv64_mul8_pbt, hj1Nat]
                        rw [← hjSubMul] at hLdPrev
                        have ⟨hPrevLt, _⟩ := hNoKeyJ (j.toNat - 1) (by omega) (by omega)
                        have hPrev64 := bv64_ofNat_toNat_pbt (n :=
                          ordJ[j.toNat - 1]'(by omega)) (by omega)
                        apply wp_load64_pbt hLdPrev
                      fsteps_nogrp
                      ftactic =>
                        rw [bv64_mul80_pbt, hKey64, bv64_mul80_pbt, hPrev64]
                        refine pbt_dihedral_lt_call hLt hWf0 hWfJ hExtJ hKeyLt hPrevLt hInI
                          (hAllOk _ hKeyLt).2 (hAllOk _ hPrevLt).2 hIRoR (fperm% hmJ)
                          fun rcL stL mL hWfL hE0L hmL hRcL => ?_
                        have ⟨hGe5, _⟩ := pbt_lt_rc_cases hRcL; clear hmJ
                      fsteps_nogrp
                      · ftactic =>
                          exact hFailOrd rcL stL ordJ mL (Or.inl (hGe5 (by omega))) hWfL hE0L
                            hOrdJLen (fperm% hmL)
                      ftactic =>
                        apply wp_join_group (ts := [i64, i64])
                          (P := fun (jN, dN, ()) mlN =>
                            jN.toNat + (1 - dN.toNat) < j.toNat + (1 - done.toNat) ∧
                            PbtPinchHoleInv arenaPtr orderPtr twinsPtr st items i2.toNat key
                              jN.toNat dN.toNat mR mlN)
                      · ftactic => rintro _ ⟨jN, dN, ⟨⟩⟩ mlN ⟨hDec, hH⟩
                        fsteps_nogrp
                        · ftactic => exact hDec
                        · ftactic => exact hH
                      · ftactic => intro _ _
                        fsteps_nogrp
                        · ftactic =>
                            obtain ⟨okSh, hmSh⟩ :=
                              pbtU64ArrayAt_store (ordJ[j.toNat - 1]'(by omega))
                              (by omega) (i := j.toNat) (by omega)
                              (fperm% hmL : (PbtU64ArrayAt orderPtr ordJ ⋆ _) mL)
                            rw [← bv64_mul8_pbt] at okSh hmSh; clear hmL; apply wp_store64_pbt okSh
                          fsteps_nogrp
                          ftactic =>
                            have hSh :=
                              pbt_perm_hole_shift hOrdJLen hjPos (by omega) hKeyLt hNoKeyJ hInjJ
                            have hj1' : (j - 1).toNat = j.toNat - 1 := hj1Nat; rw [hj1']
                            exact ⟨by omega, by omega, hDone01, stL, _, hSh.1, hWfL, hE0L,
                              hSh.2.1, hSh.2.2, by fperm hmSh⟩
                        · ftactic =>
                            exact ⟨by rw [hDone0]; omega, hjLe, by decide, stL, ordJ, hOrdJLen,
                              hWfL, hE0L,
                              hNoKeyJ, hInjJ, fperm% hmL⟩
                    · ftactic => rfl
                    · ftactic => rfl
            · intro hi2GeBv
              clear ih2 hi2Ge hi2Le hi2GeBv
              floop_inv
                (inv := fun (i3, ()) ml3 =>
                  PbtPinchAltInv arenaPtr orderPtr twinsPtr st items ord2 hOrd2Len hOrd2Lt
                    i3.toNat mR ml3)
                (μ := fun (i3, ()) => items.length - i3.toNat)
              · fjump
                exact ⟨Nat.zero_le _, st2, hWf2, hExt2, fun _ hk => by omega, fun _ hk =>
                  by omega, hm2⟩
              · rename_i ml3 hAltInv3 ih3
                rcases hAltInv3 with ⟨hi3Le, st3, hWf3, hExt3, hAlt3, hSrt3, hm3⟩
                clear hm2
                dsimp only [Blocks.get, vals, Arg.val]
                apply wp_ult_br_split
                · intro hi3LtBv
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hi3Lt : i3.toNat < items.length := by omega
                      have hi31Nat := bv64_add1_toNat_pbt (x := i3) (by omega)
                      apply wp_join_group (ts := [i64])
                        (P := fun (nxt, ()) mlN =>
                          ml3 = mlN ∧ nxt.toNat = (i3.toNat + 1) % items.length)
                    · ftactic => rintro _ ⟨nxt, ⟨⟩⟩ _ ⟨rfl, hNxtEq⟩
                      fsteps_nogrp; ftactic =>
                        have hNxtLt : nxt.toNat < items.length := by
                          rw [hNxtEq]; exact Nat.mod_lt _ (by omega)
                        have hOiLt := hOrd2Lt i3.toNat hi3Lt; have hOnLt := hOrd2Lt nxt.toNat hNxtLt
                        have hOi64 := bv64_ofNat_toNat_pbt (n := ord2[i3.toNat]'(by omega))
                          (by omega)
                        obtain ⟨hLdOi, _, _, _, lDi⟩ :=
                          pbt_pinch_load_item_dir hDegLt hOrd2Len hi3Lt hOiLt
                          (fperm% hm3 : (PbtU64ArrayAt orderPtr ord2 ⋆ _ ⋆ Eq mR) ml3) hIRoR
                        obtain ⟨hLdOn, _, _, _, lDn⟩ :=
                          pbt_pinch_load_item_dir hDegLt hOrd2Len hNxtLt hOnLt
                          (fperm% hm3 : (PbtU64ArrayAt orderPtr ord2 ⋆ _ ⋆ Eq mR) ml3) hIRoR
                        apply wp_load64_pbt hLdOi
                      fsteps_nogrp; ftactic => apply wp_load64_pbt lDi
                      fsteps_nogrp; ftactic => apply wp_load64_pbt hLdOn
                      fsteps_nogrp; ftactic => apply wp_load64_pbt lDn
                      fsteps_nogrp
                      · ftactic =>
                          exact hFailOrd 6#64 st3 ord2 ml3 (Or.inr rfl) hWf3 hExt3 hOrd2Len hm3
                      ftactic =>
                        have hDirNe : (items[ord2[i3.toNat]'(by omega)]'hOiLt).dir ≠
                            (items[ord2[(i3.toNat + 1) % items.length]'(by omega)]'(
                              hOrd2Lt _ (Nat.mod_lt _ (by omega)))).dir := by
                          intro heq; apply (by assumption : BitVec.ofNat 64 _ ≠ BitVec.ofNat 64 _)
                          have hModEq : ord2[nxt.toNat]'(by omega) =
                              ord2[(i3.toNat + 1) % items.length]'(by omega) := by simp [hNxtEq]
                          simp only [hModEq, heq]
                        apply wp_join_group (ts := []) (P := fun () mlN =>
                          ∃ stN : PbtArenaState, stN.Wf ∧ st.Extends stN ∧
                            (∀ (h1 : i3.toNat + 1 < items.length),
                              let a := items[ord2[i3.toNat]'(by omega)]'hOiLt
                              let b := items[ord2[i3.toNat + 1]'(by omega)]'(hOrd2Lt _ h1)
                              pbtDihedralLt (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
                                (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) = true) ∧
                            (PbtArenaAt arenaPtr stN ⋆ PbtU64ArrayAt orderPtr ord2 ⋆
                             PbtU64Slots twinsPtr items.length ⋆ Eq mR) mlN)
                      · ftactic => rintro _ ⟨⟩ mlN ⟨stN, hWfN, hExtN, hSrtI, hmN⟩
                        fsteps_nogrp
                        · ftactic => have : (i3 + 1).toNat = i3.toNat + 1 := hi31Nat; omega
                        · ftactic =>
                          have hi31' : (i3 + 1).toNat = i3.toNat + 1 := hi31Nat
                          refine ⟨by omega, stN, hWfN, hExtN, fun k hk => ?_, fun k hk hlt => ?_,
                            hmN⟩
                          · by_cases hki : k = i3.toNat; · subst hki; exact hDirNe
                            · exact hAlt3 k (by omega)
                          · by_cases hki : k = i3.toNat; · subst hki; exact hSrtI hlt
                            · exact hSrt3 k (by omega) hlt
                      · ftactic => intro _ _
                        fsteps_nogrp
                        · ftactic =>
                            have hi31Lt : i3.toNat + 1 < items.length := by omega
                            have hO1Lt := hOrd2Lt (i3.toNat + 1) hi31Lt
                            obtain ⟨hO164, hLdOi', hLdO1⟩ := pbt_pinch_alt_loads2 hDegLt hOrd2Len
                              hi31Lt hi31Nat hO1Lt
                              (fperm% hm3 : (PbtU64ArrayAt orderPtr ord2 ⋆ _) ml3)
                            apply wp_load64_pbt hLdOi'
                          fsteps_nogrp; ftactic => apply wp_load64_pbt hLdO1
                          fsteps_nogrp; ftactic =>
                            rw [bv64_mul80_pbt, hOi64, bv64_mul80_pbt, hO164]
                            refine pbt_dihedral_lt_call hLt hWf0 hWf3 hExt3 hOiLt hO1Lt hInI
                              (hAllOk _ hOiLt).2 (hAllOk _ hO1Lt).2 hIRoR (fperm% hm3)
                              fun rcS stS mS hWfS hE0S hmS hRcS => ?_
                            have ⟨hGe5S, hEq1S⟩ := pbt_lt_rc_cases hRcS; clear hm3
                          fsteps_nogrp
                          · ftactic =>
                              exact hFailOrd rcS stS ord2 mS (Or.inl (hGe5S (by omega)))
                                hWfS hE0S hOrd2Len (fperm% hmS)
                          · ftactic =>
                              exact hFailOrd 6#64 stS ord2 mS (Or.inr rfl) hWfS hE0S
                                hOrd2Len (fperm% hmS)
                          ftactic =>
                            exact ⟨stS, hWfS, hE0S, fun _ => hEq1S (by assumption), fperm% hmS⟩
                        · ftactic => exact ⟨st3, hWf3, hExt3, fun hlt => by omega, hm3⟩
                    · ftactic => intro _ _
                      fsteps_nogrp
                      · ftactic =>
                          have h1 : (i3 + 1).toNat = i3.toNat + 1 := hi31Nat
                          exact ⟨rfl, by rw [h1, Nat.mod_eq_of_lt (by omega)]⟩
                      · ftactic =>
                          have h1 : i3.toNat + 1 = items.length := by omega
                          exact ⟨rfl, by rw [h0Bv, h1, Nat.mod_self]⟩
                · intro hi3GeBv
                  have hi3Eq : i3.toNat = items.length := by omega
                  have hO0Lt := hOrd2Lt 0 (by omega)
                  obtain ⟨hLdO0, hD0b, lD0⟩ := pbt_pinch_load_item0 hDegLt (by omega) hOrd2Len hO0Lt
                    (fperm% hm3 : (PbtU64ArrayAt orderPtr ord2 ⋆ _ ⋆ Eq mR) ml3) hIRoR
                  clear ih3 hi3GeBv
                  apply wp_join_group (ts := [i64])
                    (P := fun (startBv, ()) mlS => ml3 = mlS ∧
                      startBv.toNat = if (items[ord2[0]'(by omega)]'hO0Lt).dir == 1 then 0 else 1)
                  · rintro _ ⟨startBv, ⟨⟩⟩ _ ⟨rfl, hStartEq⟩
                    obtain ⟨tw0, hTw0Len, hmTw0⟩ := pbtU64Slots_to_array
                      (fperm% hm3 : (PbtU64Slots twinsPtr items.length ⋆ _) ml3)
                    clear hm3; fsimp [pbtWpU]
                    let halfN := items.length / 2
                    have hHalfBv : (BitVec.ofNat 64 items.length >>> (1 : BitVec 64)).toNat =
                      halfN := by
                      rw [bv64_shr1_toNat, hDeg64]
                    have hStartLe1 : startBv.toNat ≤ 1 := by rw [hStartEq]; split <;> omega
                    floop_inv
                      (inv := fun (p, ()) mlP =>
                        PbtPinchPairInv arenaPtr orderPtr twinsPtr st3 items ord2 hOrd2Len hOrd2Lt
                          startBv.toNat p.toNat mR mlP)
                      (μ := fun (p, ()) => halfN - p.toNat)
                    · fjump; exact ⟨Nat.zero_le _, tw0, hTw0Len, fun _ hk =>
                        by omega, by fperm hmTw0⟩
                    · rename_i mlP hPairInvP ihP
                      rcases hPairInvP with ⟨hpLe, twP, hTwPLen, hPrefP, hmP⟩
                      clear hmTw0; dsimp only [Blocks.get, vals, Arg.val]
                      apply wp_ult_br_split
                      · intro hpLtBv
                        have hpLt : p.toNat < halfN := by
                          change p.toNat < (BitVec.ofNat 64 items.length >>> (1 :
                            BitVec 64)).toNat at hpLtBv; rwa [hHalfBv] at hpLtBv
                        have hp1Nat := bv64_add1_toNat_pbt (x := p)
                          (by dsimp only [halfN] at hpLt; omega)
                        have h2pBv : (p <<< (1 : BitVec 64)).toNat = 2 * p.toNat :=
                          bv64_shl1_toNat (x := p) (by dsimp only [halfN] at hpLt; omega)
                        have hApBv : (startBv + (p <<< (1 : BitVec 64))).toNat =
                            startBv.toNat + 2 * p.toNat := by
                          rw [BitVec.toNat_add, h2pBv,
                            Nat.mod_eq_of_lt (by dsimp only [halfN] at hpLt; omega)]
                        sym =>
                          fsteps_nogrp; ftactic =>
                            apply wp_join_group (ts := [i64]) (P := fun (aPos, ()) mlA =>
                              mlP = mlA ∧ aPos.toNat = (startBv.toNat + 2 * p.toNat) % items.length)
                          · ftactic => rintro _ ⟨aPos, ⟨⟩⟩ _ ⟨rfl, hApEq⟩
                            fsteps_nogrp; ftactic =>
                              have hApLt : aPos.toNat < items.length := by
                                rw [hApEq]; exact Nat.mod_lt _ (by omega)
                              have hAp1Nat := bv64_add1_toNat_pbt (x := aPos) (by omega)
                              apply wp_join_group (ts := [i64]) (P := fun (bPos, ()) mlB =>
                                mlP = mlB ∧
                                bPos.toNat = (startBv.toNat + 2 * p.toNat + 1) % items.length)
                            · ftactic => rintro _ ⟨bPos, ⟨⟩⟩ _ ⟨rfl, hBpEq⟩
                              fsteps_nogrp; ftactic =>
                                have hBpLt : bPos.toNat < items.length := by
                                  rw [hBpEq]; exact Nat.mod_lt _ (by omega)
                                have hOaLt := hOrd2Lt aPos.toNat hApLt
                                have hObLt := hOrd2Lt bPos.toNat hBpLt
                                obtain ⟨hLdOa, _, hHidaB, lHida, _⟩ :=
                                  pbt_pinch_load_item_dir hDegLt hOrd2Len hApLt hOaLt
                                  (fperm% hmP : (PbtU64ArrayAt orderPtr ord2 ⋆ _ ⋆ Eq mR) mlP) hIRoR
                                obtain ⟨_, _, hHidbB, _, _⟩ :=
                                  pbt_pinch_load_item_dir hDegLt hOrd2Len hBpLt hObLt
                                  (fperm% hmP : (PbtU64ArrayAt orderPtr ord2 ⋆ _ ⋆ Eq mR) mlP) hIRoR
                                obtain ⟨okT0, hmT0, okT1, hmT1⟩ := pbt_pinch_pair_store2
                                  hHidaB hHidbB (by dsimp only [halfN] at hpLt; omega) h2pBv
                                  (by dsimp only [halfN] at hpLt; omega)
                                  (fperm% hmP : (PbtU64ArrayAt twinsPtr twP ⋆ _) mlP)
                                obtain ⟨hLdOb', _, _, lHidb2, _⟩ :=
                                  pbt_pinch_load_item_dir hDegLt hOrd2Len hBpLt hObLt
                                  (fperm% hmT0 : (PbtU64ArrayAt orderPtr ord2 ⋆ _ ⋆ Eq mR) _) hIRoR
                                clear hmP hmT0; apply wp_load64_pbt hLdOa
                              fsteps_nogrp; ftactic => apply wp_load64_pbt lHida
                              fsteps_nogrp; ftactic => apply wp_store64_pbt okT0
                              fsteps_nogrp; ftactic => apply wp_load64_pbt hLdOb'
                              fsteps_nogrp; ftactic => apply wp_load64_pbt lHidb2
                              fsteps_nogrp; ftactic => apply wp_store64_pbt okT1
                              fsteps_nogrp
                              · ftactic => have : (p + 1).toNat = p.toNat + 1 := hp1Nat; omega
                              · ftactic =>
                                have hp1' : (p + 1).toNat = p.toNat + 1 := hp1Nat
                                have ⟨hL, hP⟩ := pbt_pinch_pair_pref_step (by omega) hOrd2Len
                                  hTwPLen (by dsimp only [halfN] at hpLt; omega) hOrd2Lt hApEq hBpEq
                                  hApLt hBpLt hPrefP
                                exact ⟨by omega, _, hL, fun k hk => hP k (by omega), by fperm hmT1⟩
                            · ftactic => intro _ _
                              fsteps_nogrp
                              · ftactic => exact ⟨rfl, (pbt_pinch_bpos_mod_cases hDegGe2 hDeg64
                                  hApLt hAp1Nat hApEq).1 (by omega)⟩
                              · ftactic => exact ⟨rfl, (pbt_pinch_bpos_mod_cases hDegGe2 hDeg64
                                  hApLt hAp1Nat hApEq).2 (by omega)⟩
                          · ftactic => intro _ _
                            fsteps_nogrp; ftactic =>
                              refine ⟨rfl, ?_⟩
                              change (startBv + (p <<< (1 : BitVec 64))).toNat = _
                              rw [hApBv, Nat.mod_eq_of_lt (by dsimp only [halfN] at hpLt; omega)]
                      · intro hpGeBv
                        have hpEq : p.toNat = halfN := by
                          change ¬ p.toNat < (BitVec.ofNat 64 items.length >>> (1 :
                            BitVec 64)).toNat at hpGeBv; rw [hHalfBv] at hpGeBv; omega
                        fsimp [pbtWpU]
                        exact hQ 1#64 st3 mlP (Or.inl rfl) hWf3 hExt3
                          (fun _ => pbt_pinch_pair_done_post hRm hDegGe2 hDegLeM hDegEven hOrd2Len
                            hTwPLen hOrd2Lt hOrd2Inj hAllOk (fun k hk => hAlt3 k (by omega))
                            (fun k hk h1 => hSrt3 k (by omega) h1) hStartEq
                            (fun k hk => hPrefP k (by dsimp only [halfN] at hpEq; omega)) hmP)
                          (fun h => absurd rfl h)
                  · intro Jst hJst; fsimp [pbtWpU]
                    exact ⟨_, hLdO0, _, lD0,
                      fun h1 => hJst (0#64, ()) ml3 ⟨rfl, by simp [bv64_eq1_nat hD0b h1]⟩,
                      fun hne => hJst (1#64, ()) ml3 ⟨rfl, by
                        change 1 = _; simp [show (items[ord2[0]'(by omega)]'hO0Lt).dir ≠ 1
                          from fun h => hne (by rw [h]; rfl)]⟩⟩

#assert_std3 brep_pbt_pair_pinch_edge_wp



public theorem pbtFilterWorkAux_ge_weight (nodes : List PbtBspNodeModel) (planes : List HomPlane3)
    (op : Nat) (hWf : ∀ (i : Nat) (hi : i < nodes.length),
      (nodes[i]'hi).isLeaf = 1 ∨
      (i < (nodes[i]'hi).childNeg ∧ (nodes[i]'hi).childNeg < nodes.length ∧
       i < (nodes[i]'hi).childPos ∧ (nodes[i]'hi).childPos < nodes.length)) :
    ∀ (w : Nat) (stk : List (HomPoly3 × Nat × Nat)) (acc : List HomPoly3) (f1 f2 : Nat),
      pbtWorkStackWeight nodes.length stk ≤ w →
      (∀ it ∈ stk, it.2.1 < nodes.length ∧ it.2.2 ≤ 1) →
      pbtWorkStackWeight nodes.length stk < f1 →
      pbtWorkStackWeight nodes.length stk < f2 →
      pbtFilterWorkAux nodes planes op f1 stk acc =
        pbtFilterWorkAux nodes planes op f2 stk acc := by
  intro w; induction w with
  | zero =>
    intro stk acc f1 f2 hLe _ hf1 hf2
    cases stk with
    | nil => cases f1 <;> cases f2 <;> simp [pbtFilterWorkAux] at hf1 hf2 ⊢
    | cons x rest =>
      rw [pbtWorkStackWeight_cons] at hLe
      have := pbtWorkItemWeight_pos nodes.length x.2.1 x.2.2; omega
  | succ w ih =>
    intro stk acc f1 f2 hLe hStk hf1 hf2
    cases stk with
    | nil => cases f1 <;> cases f2 <;> simp [pbtFilterWorkAux] at hf1 hf2 ⊢
    | cons x rest =>
      rcases x with ⟨cur, idx, stg⟩
      cases f1 with
      | zero => omega
      | succ f1' =>
        cases f2 with
        | zero => omega
        | succ f2' =>
          have hWcons := pbtWorkStackWeight_cons nodes.length (cur, idx, stg) rest
          dsimp only at hWcons
          have hPos := pbtWorkItemWeight_pos nodes.length idx stg
          rw [hWcons] at hLe hf1 hf2
          have ⟨hIdxLt, hStgLe⟩ := hStk (cur, idx, stg) (by simp)
          have hRestOk : ∀ it ∈ rest, it.2.1 < nodes.length ∧ it.2.2 ≤ 1 :=
            fun it hit => hStk it (by simp [hit])
          have hNdGet : nodes.getD idx default = nodes[idx]'hIdxLt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt, Option.getD_some]
          simp only [pbtFilterWorkAux, hNdGet]
          split
          · split
            · exact ih rest _ f1' f2' (by omega) hRestOk (by omega) (by omega)
            · by_cases hWant : (nodes[idx]'hIdxLt).solid = (if op == 0 then 0 else 1)
              · simp only [hWant, beq_self_eq_true, ↓reduceIte]
                by_cases hStg0 : stg = 0
                · simp only [hStg0, beq_self_eq_true, ↓reduceIte]
                  have hDrop := pbtWorkItemWeight_stage_lt nodes.length idx
                  have hW' : pbtWorkStackWeight nodes.length ((cur, 0, 1) :: rest) <
                      pbtWorkItemWeight nodes.length idx stg +
                        pbtWorkStackWeight nodes.length rest := by
                    rw [pbtWorkStackWeight_cons]; dsimp only; rw [hStg0]; omega
                  exact ih ((cur, 0, 1) :: rest) acc f1' f2' (by omega)
                    (fun it hit => by
                      simp only [List.mem_cons] at hit
                      rcases hit with rfl | hit
                      · exact ⟨Nat.zero_lt_of_lt hIdxLt, Nat.le_refl 1⟩
                      · exact hRestOk it hit)
                    (by omega) (by omega)
                · have hStgF : (stg == 0) = false := by cases h : (stg == 0) <;> simp_all
                  simp only [hStgF, Bool.false_eq_true, ↓reduceIte]
                  exact ih rest _ f1' f2' (by omega) hRestOk (by omega) (by omega)
              · have hWF : ((nodes[idx]'hIdxLt).solid == (if op == 0 then 0 else 1)) = false := by
                  cases h : ((nodes[idx]'hIdxLt).solid == (if op == 0 then 0 else 1)) <;> simp_all
                simp only [hWF, Bool.false_eq_true, ↓reduceIte]
                exact ih rest acc f1' f2' (by omega) hRestOk (by omega) (by omega)
          · rename_i hNotL
            have hInt : idx < (nodes[idx]'hIdxLt).childNeg ∧
              (nodes[idx]'hIdxLt).childNeg < nodes.length ∧
                idx < (nodes[idx]'hIdxLt).childPos ∧ (nodes[idx]'hIdxLt).childPos < nodes.length :=
                  by
              rcases hWf idx hIdxLt with hL | hI
              · exact absurd (by simp [hL]) hNotL
              · exact hI
            split
            · have hM := pbtWorkItemWeight_mono_idx (stage := stg) hInt.1 hInt.2.1
              refine ih _ acc f1' f2' ?_ (fun it hit => ?_) ?_ ?_
              · rw [pbtWorkStackWeight_cons]; dsimp only; omega
              · simp only [List.mem_cons] at hit
                rcases hit with rfl | hit
                · exact ⟨hInt.2.1, hStgLe⟩
                · exact hRestOk it hit
              · rw [pbtWorkStackWeight_cons]; dsimp only; omega
              · rw [pbtWorkStackWeight_cons]; dsimp only; omega
            · have hM := pbtWorkItemWeight_mono_idx (stage := stg) hInt.2.2.1 hInt.2.2.2
              refine ih _ acc f1' f2' ?_ (fun it hit => ?_) ?_ ?_
              · rw [pbtWorkStackWeight_cons]; dsimp only; omega
              · simp only [List.mem_cons] at hit
                rcases hit with rfl | hit
                · exact ⟨hInt.2.2.2, hStgLe⟩
                · exact hRestOk it hit
              · rw [pbtWorkStackWeight_cons]; dsimp only; omega
              · rw [pbtWorkStackWeight_cons]; dsimp only; omega
            · have hS := pbtWorkItemWeight_split_lt (stage :=
                stg) hInt.1 hInt.2.1 hInt.2.2.1 hInt.2.2.2
              refine ih _ acc f1' f2' ?_ (fun it hit => ?_) ?_ ?_
              · rw [pbtWorkStackWeight_cons, pbtWorkStackWeight_cons]; dsimp only; omega
              · simp only [List.mem_cons] at hit
                rcases hit with rfl | rfl | hit
                · exact ⟨hInt.2.1, hStgLe⟩
                · exact ⟨hInt.2.2.2, hStgLe⟩
                · exact hRestOk it hit
              · rw [pbtWorkStackWeight_cons, pbtWorkStackWeight_cons]; dsimp only; omega
              · rw [pbtWorkStackWeight_cons, pbtWorkStackWeight_cons]; dsimp only; omega
            · generalize (if 0 <
                homPlaneDot cur.plane (planes.getD (nodes[idx]'hIdxLt).planeId default)
                then (if cur.srcSolid == 0 then (op == 0) else (stg == 1))
                else !(if cur.srcSolid == 0 then (op == 0) else (stg == 1))) = goB
              cases goB
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hM := pbtWorkItemWeight_mono_idx (stage := stg) hInt.1 hInt.2.1
                refine ih _ acc f1' f2' ?_ (fun it hit => ?_) ?_ ?_
                · rw [pbtWorkStackWeight_cons]; dsimp only; omega
                · simp only [List.mem_cons] at hit
                  rcases hit with rfl | hit
                  · exact ⟨hInt.2.1, hStgLe⟩
                  · exact hRestOk it hit
                · rw [pbtWorkStackWeight_cons]; dsimp only; omega
                · rw [pbtWorkStackWeight_cons]; dsimp only; omega
              · simp only [↓reduceIte]
                have hM := pbtWorkItemWeight_mono_idx (stage := stg) hInt.2.2.1 hInt.2.2.2
                refine ih _ acc f1' f2' ?_ (fun it hit => ?_) ?_ ?_
                · rw [pbtWorkStackWeight_cons]; dsimp only; omega
                · simp only [List.mem_cons] at hit
                  rcases hit with rfl | hit
                  · exact ⟨hInt.2.2.2, hStgLe⟩
                  · exact hRestOk it hit
                · rw [pbtWorkStackWeight_cons]; dsimp only; omega
                · rw [pbtWorkStackWeight_cons]; dsimp only; omega


public theorem pbt_verts_take_getD {v1 v2 : List PbtHomPtModel}
    (hTake : v2.take v1.length = v1) {i : Nat} (hi : i < v1.length) :
    v2.getD i default = v1.getD i default := by
  have hL : v1.length ≤ v2.length := by
    have := congrArg List.length hTake; simp at this; omega
  have hEq := congrArg (fun l => l.getD i default) hTake
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < v2.length by omega), Option.getD_some] at hEq ⊢
  rw [← hEq, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega), Option.getD_some]


public theorem pbt_work_valid_extends {v1 v2 : List PbtHomPtModel}
    {nodes : List PbtBspNodeModel} {planes : List PbtHomPlaneModel} {w : PbtWorkItemModel}
    (hTake : v2.take v1.length = v1) (hW : PbtWorkItemValid v1 nodes planes w) :
    PbtWorkItemValid v2 nodes planes w := by
  have hL : v1.length ≤ v2.length := by
    have := congrArg List.length hTake; simp at this; omega
  rcases hW with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h0, h1, h2, by omega, by omega, h5, h6, h7, h8, h9, fun k hk => ?_⟩
  rw [pbt_verts_take_getD hTake (by omega)]; exact h10 k hk

public theorem pbt_ctxSplit_verts_in {ctxPtr polyTmpPtr : BitVec 64} {st : PbtArenaState}
    {verts : List PbtHomPtModel} {vCap evalCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆ R) m) :
    st.Wf ∧ ∀ v ∈ verts, PbtHomPtInArena st v := by
  obtain ⟨m1, _, _, _, ⟨arenaPtr, _, _, _, _, _, _, _, hIn, hArr⟩, _⟩ := sep_iff.mp hm
  exact ⟨pbtArenaAt_wf (fperm% hArr : (PbtArenaAt arenaPtr st ⋆ _) m1), hIn⟩

public theorem pbt_ctxSplit_load_polyTmp {ctxPtr polyTmpPtr : BitVec 64} {st : PbtArenaState}
    {verts : List PbtHomPtModel} {vCap evalCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆ R) m) :
    loadVal m i64 (ctxPtr + 48#64) = some polyTmpPtr := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, _, _, _, _, _, hArr⟩, h2⟩ := sep_iff.mp hm
  have hA : (array64 ctxPtr _ ⋆ _) m := fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, h2⟩)
  simpa using loadVal_array64 (i := 6) (by simp) hA


public theorem pbt_ctx_open_split3 {ctxPtr : BitVec 64} {st : PbtArenaState}
    {verts : List PbtHomPtModel} {vCap evalCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtCtxAt ctxPtr st verts vCap evalCap ⋆ P) m) :
    ∃ polyTmpPtr : BitVec 64,
      (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
       PbtPolySlot polyTmpPtr ⋆ PbtPolySlot (polyTmpPtr + 64#64) ⋆
       PbtPolySlot (polyTmpPtr + 128#64) ⋆ P) m := by
  obtain ⟨mC, mRest, huC, hdjC, ⟨polyTmpPtr, hCtxS⟩, hRest⟩ := sep_iff.mp hm
  simp only [PbtPolySlots] at hCtxS
  have h1 := sep_iff.mpr ⟨mC, mRest, huC, hdjC, hCtxS, hRest⟩
  have hA1 : polyTmpPtr + 64#64 + 64#64 = polyTmpPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  rw [hA1] at h1; exact ⟨polyTmpPtr, fperm% h1⟩

public theorem pbt_ctx_close_split3 {ctxPtr polyTmpPtr : BitVec 64} {st : PbtArenaState}
    {verts : List PbtHomPtModel} {vCap evalCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      PbtPolySlot polyTmpPtr ⋆ PbtPolySlot (polyTmpPtr + 64#64) ⋆
      PbtPolySlot (polyTmpPtr + 128#64) ⋆ P) m) :
    (PbtCtxAt ctxPtr st verts vCap evalCap ⋆ P) m := by
  have hA1 : polyTmpPtr + 64#64 + 64#64 = polyTmpPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      PbtPolySlots polyTmpPtr 3 ⋆ P) m := by
    simp only [PbtPolySlots, hA1]; exact fperm% hm
  obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp
    (fperm% h3 : ((PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      PbtPolySlots polyTmpPtr 3) ⋆ P) m)
  exact sep_iff.mpr ⟨mA, mB, huA, hdjA, ⟨polyTmpPtr, hA⟩, hB⟩

public theorem pbt_work_rejoin_slot {workPtr : BitVec 64} {sp workCap : Nat}
    (hSpLt : sp < workCap) {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * sp)) ⋆
      PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (sp + 1))) (workCap - (sp + 1)) ⋆ P) m) :
    (PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * sp)) (workCap - sp) ⋆ P) m := by
  have hSp : workCap - sp = (workCap - (sp + 1)) + 1 := by omega
  have hNxt : workPtr + BitVec.ofNat 64 (64 * sp) + 64#64 =
      workPtr + BitVec.ofNat 64 (64 * (sp + 1)) := by
    have := bv64_mul_const_add workPtr 64 sp
    rwa [show BitVec.ofNat 64 64 = 64#64 from rfl] at this
  rw [hSp]; simp only [PbtWorkSlots, hNxt]; exact fperm% hm

public theorem pbt_ctxSplit_open_arena {ctxPtr polyTmpPtr : BitVec 64} {st1 : PbtArenaState}
    {vs1 : List PbtHomPtModel} {vCap evalCap : Nat} {P : Mem 64 → Prop} {m1 : Mem 64}
    (hWf1 : st1.Wf) (hm1 : (PbtCtxSplitAt ctxPtr polyTmpPtr st1 vs1 vCap evalCap ⋆ P) m1) :
    ∃ (arenaPtr1 : BitVec 64) (Q_ctx : Mem 64 → Prop),
      loadVal m1 i64 ctxPtr = some arenaPtr1 ∧
      (PbtArenaAt arenaPtr1 st1 ⋆ Q_ctx ⋆ P) m1 ∧
      (∀ (st2 : PbtArenaState) (m2 : Mem 64), st2.Wf → st1.Extends st2 →
        (PbtArenaAt arenaPtr1 st2 ⋆ Q_ctx ⋆ P) m2 →
        (PbtCtxSplitAt ctxPtr polyTmpPtr st2 vs1 vCap evalCap ⋆ P) m2) := by
  obtain ⟨mC1, mR1, huC1, hdjC1,
    ⟨arenaPtr1, vertsPtr1, evalPtr1, pad1, hVLe1, hVCap1, hECap1, hPad1, hVIn1, hCArr1⟩,
    hRest1⟩ := sep_iff.mp hm1
  let Q_ctx : Mem 64 → Prop :=
    array64 ctxPtr [arenaPtr1, vertsPtr1, BitVec.ofNat 64 vs1.length,
      BitVec.ofNat 64 vCap, evalPtr1, BitVec.ofNat 64 evalCap, polyTmpPtr,
      BitVec.ofNat 64 pad1] ⋆
    PbtHomPtArrayAt vertsPtr1 vs1 ⋆
    PbtHomPtSlots (vertsPtr1 + BitVec.ofNat 64 (128 * vs1.length)) (vCap - vs1.length) ⋆
    PbtNumSlots evalPtr1 evalCap
  have hmOpen : (PbtArenaAt arenaPtr1 st1 ⋆ Q_ctx ⋆ P) m1 :=
    fperm% (sep_iff.mpr ⟨mC1, mR1, huC1, hdjC1, hCArr1, hRest1⟩)
  have lAr1 : loadVal m1 i64 ctxPtr = some arenaPtr1 := by
    simpa using loadVal_array64 (i := 0) (by simp)
      (fperm% hmOpen : (array64 ctxPtr _ ⋆ _) m1)
  refine ⟨arenaPtr1, Q_ctx, lAr1, hmOpen, fun st2 m2 hWf2 hE12 hm2 => ?_⟩
  have hVIn2 : ∀ v ∈ vs1, PbtHomPtInArena st2 v := fun v hv =>
    (pbtHomPtInArena_extends hWf1 hWf2 hE12 (hVIn1 v hv)).1
  obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp
    (fperm% hm2 : ((array64 ctxPtr _ ⋆ PbtArenaAt arenaPtr1 st2 ⋆ PbtHomPtArrayAt vertsPtr1 vs1 ⋆
      PbtHomPtSlots _ _ ⋆ PbtNumSlots evalPtr1 evalCap) ⋆ P) m2)
  exact sep_iff.mpr ⟨mA, mB, huA, hdjA,
    ⟨arenaPtr1, vertsPtr1, evalPtr1, pad1, hVLe1, hVCap1, hECap1, hPad1, hVIn2, hA⟩, hB⟩


public theorem list_dropLast_append_getLast {α : Type} :
    ∀ (l : List α) (h : l ≠ []), l = l.dropLast ++ [l.getLast h]
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: t, _ => by
      have ih := list_dropLast_append_getLast (b :: t) (List.cons_ne_nil _ _)
      simpa [List.dropLast, List.getLast] using congrArg (a :: ·) ih

public theorem pbtFilterWorkAux_succ (nodes : List PbtBspNodeModel) (planes : List HomPlane3)
    (op fuel : Nat) (cur : HomPoly3) (idx stg : Nat)
    (rest : List (HomPoly3 × Nat × Nat)) (acc : List HomPoly3) :
    pbtFilterWorkAux nodes planes op (fuel + 1) ((cur, idx, stg) :: rest) acc =
      let nd := nodes.getD idx default
      if nd.isLeaf == 1 then
        if cur.srcSolid == 0 then
          let keep := if op == 1 then nd.solid == 1 else nd.solid == 0
          let acc' := if keep then acc ++ [cur] else acc
          pbtFilterWorkAux nodes planes op fuel rest acc'
        else
          let want := if op == 0 then 0 else 1
          if nd.solid == want then
            if stg == 0 then
              pbtFilterWorkAux nodes planes op fuel ((cur, 0, 1) :: rest) acc
            else
              let cur' := if op == 2 then { cur with flipped := !cur.flipped } else cur
              pbtFilterWorkAux nodes planes op fuel rest (acc ++ [cur'])
          else
            pbtFilterWorkAux nodes planes op fuel rest acc
      else
        let splPl := planes.getD nd.planeId default
        match pbtShSplitHom splPl cur.verts with
        | (.back, negVs, _) =>
            let pNeg := { cur with verts := negVs }
            pbtFilterWorkAux nodes planes op fuel ((pNeg, nd.childNeg, stg) :: rest) acc
        | (.front, _, posVs) =>
            let pPos := { cur with verts := posVs }
            pbtFilterWorkAux nodes planes op fuel ((pPos, nd.childPos, stg) :: rest) acc
        | (.both, negVs, posVs) =>
            let pNeg := { cur with verts := negVs }
            let pPos := { cur with verts := posVs }
            pbtFilterWorkAux nodes planes op fuel
              ((pNeg, nd.childNeg, stg) :: (pPos, nd.childPos, stg) :: rest) acc
        | (.coplanar, _, _) =>
            let ds := homPlaneDot cur.plane splPl
            let probePos := if cur.srcSolid == 0 then (op == 0) else (stg == 1)
            let goPos := if 0 < ds then probePos else !probePos
            let nxt := if goPos then nd.childPos else nd.childNeg
            pbtFilterWorkAux nodes planes op fuel ((cur, nxt, stg) :: rest) acc := rfl


#assert_std3 pbtFilterWorkAux_ge_weight
#assert_std3 pbt_verts_take_getD
#assert_std3 pbt_work_valid_extends
#assert_std3 pbt_ctxSplit_verts_in
#assert_std3 pbt_ctxSplit_load_polyTmp
#assert_std3 pbt_ctx_open_split3
#assert_std3 pbt_ctx_close_split3
#assert_std3 pbt_work_rejoin_slot
#assert_std3 pbt_ctxSplit_open_arena
#assert_std3 list_dropLast_append_getLast
#assert_std3 pbtFilterWorkAux_succ

end LeanQbe.T.Examples.BRep.Proofs
