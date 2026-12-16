/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyPhases
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyPhases
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# ARiSCA `ar_apply` Loop 3 WP Phase (`Arisca.Proofs.Poly.ApplyVq`)

Proves `apply_vq_loop_wp` (Loop 3: `r < nR` partner-conflict table populating `vq_off`,
`vq_skip`, and `vq`), landing cleanly at `applyLoop4Expr`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

private c0_subexpr! applyLoop3KExpr from ar_apply_body at
  [letSkip, loadSkip, letSkip, loadSkip, letSkip, loadSkip, letSkip, loadSkip,
   letSkip, loadSkip, letSkip, loadSkip, callSkip,
   letSkip 2, loadSkip, letSkip 3, loadSkip,
   letSkip 2, loadSkip, letSkip 3, loadSkip,
   letSkip 2, loadSkip, letSkip 3, loadSkip, letSkip, loadSkip,
   body 0, letSkip, jnzF, letSkip, jnzF,
   body 0, letSkip, jnzF,
   letSkip 4, loadSkip, letSkip 2, jnzF,
   letSkip 5, loadSkip, letSkip 2, jnzF,
   letSkip 6, loadSkip, letSkip, jnzF,
   body 0, letSkip 2, loadSkip, letSkip 2, jnzF,
   body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT,
   to_group 1]

private theorem vqRowPreOk_step {nNets sym : Nat}
    {partnerArr curRp curRm vqOffL vqL vqN : List (BitVec 32)}
    {vqSkipL : List (BitVec 8)} {Valid : (Nat → Bool) → Prop}
    {r : BitVec 32} {q qNext : BitVec 64} {sk : BitVec 32} {mrOff : BitVec 32}
    (hmr_eq : mrOff.toNat = (curRm.getD r.toNat 0#32).toNat)
    (hr_vqoff : r.toNat < vqOffL.length) (hr_skip : r.toNat < vqSkipL.length)
    (hq_qn : q.toNat ≤ qNext.toNat) (hq32 : (q.setWidth 32 : BitVec 32).toNat = q.toNat)
    (hsk_cases : sk = 1#32 ∨ sk = 0#32)
    (hsk_van : sk = 1#32 → ∀ σ, Valid σ → monoValL σ (symListAt curRp mrOff.toNat) = false)
    (hvq_pre : ∀ p < q.toNat, vqN.getD p 0#32 = vqL.getD p 0#32)
    (hvq_new : sk = 0#32 → ∀ p, q.toNat ≤ p → p < qNext.toNat →
      ∃ w ∈ symListAt curRp mrOff.toNat,
        w % 2 = 0 ∧ w / 2 < nNets ∧
        partnerArr.getD (w / 2) 0#32 ≠ cNone32 ∧
        (vqN.getD p 0#32).toNat = 2 * (partnerArr.getD (w / 2) 0#32).toNat ∧
        (vqN.getD p 0#32).toNat ≠ sym)
    (hPre : ∀ idx < r.toNat, VqRowPreOk nNets sym partnerArr curRp curRm
      vqOffL vqL vqSkipL Valid r.toNat idx q.toNat) :
    ∀ idx < r.toNat + 1, VqRowPreOk nNets sym partnerArr curRp curRm
      (vqOffL.set r.toNat (q.setWidth 32)) vqN (vqSkipL.set r.toNat (sk.setWidth 8))
      Valid (r.toNat + 1) idx qNext.toNat := by
  intro idx hidx
  by_cases hidx_r : idx = r.toNat
  · subst hidx_r
    constructor
    · intro hnz
      rw [getD_set_eq vqSkipL 0#8 (sk.setWidth 8) hr_skip, ite_eq_left rfl] at hnz
      have hsk1 : sk = 1#32 := by
        rcases hsk_cases with h1 | h0
        · exact h1
        · exfalso; apply hnz; rw [h0]; rfl
      rw [← hmr_eq]; exact hsk_van hsk1
    · intro hz
      rw [getD_set_eq vqSkipL 0#8 (sk.setWidth 8) hr_skip, ite_eq_left rfl] at hz
      have hsk0 : sk = 0#32 := by
        rcases hsk_cases with h1 | h0
        · exfalso; rw [h1] at hz; simp at hz
        · exact h0
      simp only [↓reduceIte]
      rw [getD_set_eq vqOffL 0#32 (q.setWidth 32) hr_vqoff, ite_eq_left rfl, hq32]
      refine ⟨hq_qn, le_refl _, fun p hp1 hp2 => ?_⟩
      rw [← hmr_eq]; exact hvq_new hsk0 p hp1 hp2
  · have hprev := hPre idx (by omega)
    constructor
    · intro hnz
      rw [getD_set_eq vqSkipL 0#8 (sk.setWidth 8) hr_skip,
        ite_eq_right (by omega)] at hnz
      exact hprev.1 hnz
    · intro hz
      rw [getD_set_eq vqSkipL 0#8 (sk.setWidth 8) hr_skip,
        ite_eq_right (by omega)] at hz
      have hpr := hprev.2 hz
      dsimp only at hpr ⊢
      rw [getD_set_eq vqOffL 0#32 (q.setWidth 32) hr_vqoff, ite_eq_right (by omega)]
      by_cases hlast : idx + 1 = r.toNat
      · have hne : ¬ (idx + 1 = r.toNat + 1) := by omega
        simp only [hlast, ↓reduceIte] at hpr; simp only [hne, ↓reduceIte]
        rw [getD_set_eq vqOffL 0#32 (q.setWidth 32) hr_vqoff, ite_eq_left hlast, hq32]
        refine ⟨hpr.1, hq_qn, fun p hp1 hp2 => ?_⟩
        obtain ⟨w, hw1, hw2, hw3, hw4, hw5, hw6⟩ := hpr.2.2 p hp1 hp2
        rw [hvq_pre p (lt_of_lt_of_le hp2 hpr.2.1)]; exact ⟨w, hw1, hw2, hw3, hw4, hw5, hw6⟩
      · have hne : ¬ (idx + 1 = r.toNat + 1) := by omega
        simp only [hlast, ↓reduceIte] at hpr; simp only [hne, ↓reduceIte]
        rw [getD_set_eq vqOffL 0#32 (q.setWidth 32) hr_vqoff, ite_eq_right hlast]
        refine ⟨hpr.1, le_trans hpr.2.1 hq_qn, fun p hp1 hp2 => ?_⟩
        obtain ⟨w, hw1, hw2, hw3, hw4, hw5, hw6⟩ := hpr.2.2 p hp1 hp2
        rw [hvq_pre p (lt_of_lt_of_le hp2 hpr.2.1)]; exact ⟨w, hw1, hw2, hw3, hw4, hw5, hw6⟩

private def vqKInv (cx : BitVec 64) (sym : BitVec 32) (s : ArCtxState)
    (partnerArr curRm curRp vqOffL' vqL : List (BitVec 32)) (vqSkipL' : List (BitVec 8))
    (vqLen qNat mrOffNat : Nat) (Rtq : Mem 64 → Prop)
    (qk : BitVec 64) (m : Mem 64) : Prop :=
  ∃ vqI : List (BitVec 32),
    vqI.length = vqLen ∧ qNat ≤ qk.toNat ∧ qk.toNat ≤ s.pcap.toNat ∧
    (∀ p < qNat, vqI.getD p 0#32 = vqL.getD p 0#32) ∧
    (∀ p, qNat ≤ p → p < qk.toNat →
      ∃ w ∈ symListAt curRp mrOffNat,
        w % 2 = 0 ∧ w / 2 < s.n_nets.toNat ∧
        partnerArr.getD (w / 2) 0#32 ≠ cNone32 ∧
        (vqI.getD p 0#32).toNat = 2 * (partnerArr.getD (w / 2) 0#32).toNat ∧
        (vqI.getD p 0#32).toNat ≠ sym.toNat) ∧
    (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.cur_rm curRm ⋆ array (t := i32) s.cur_rp curRp ⋆
      array (t := i32) s.vq_off vqOffL' ⋆ array (t := i32) s.vq vqI ⋆
      array (t := i8) s.vq_skip vqSkipL' ⋆ Rtq) m

private theorem vq_k_step_inv {cx : BitVec 64} {sym : BitVec 32} {s : ArCtxState}
    {partnerArr curRm curRp vqOffL' vqL vqI : List (BitVec 32)} {vqSkipL' : List (BitVec 8)}
    {vqLen qNat mrOffNat : Nat} {Rtq : Mem 64 → Prop} {Valid : (Nat → Bool) → Prop}
    {qk : BitVec 64} {x pBv : BitVec 32} {mSt : Mem 64}
    (hNonEmpty : ∃ σ₀, Valid σ₀) (hPart : ∀ σ, Valid σ → PartnerRep σ s.n_nets.toNat partnerArr)
    (hnn32 : 2 * s.n_nets.toNat < 2 ^ 32)
    (hvqI_len : vqI.length = vqLen) (hqk_vq : qk.toNat < vqI.length)
    (hqk_lt : qk.toNat < s.pcap.toNat) (hq_qk : qNat ≤ qk.toNat)
    (hx_mem : x.toNat ∈ symListAt curRp mrOffNat) (hx_even : x.toNat % 2 = 0)
    (hv_lt : (x >>> 1#32).toNat < s.n_nets.toNat) (hv_eq : (x >>> 1#32).toNat = x.toNat / 2)
    (hp_eq : pBv = partnerArr.getD (x.toNat / 2) 0#32)
    (hp_ne : pBv ≠ cNone32) (hp_sym : 2#32 * pBv ≠ sym)
    (hvqI_pre : ∀ p < qNat, vqI.getD p 0#32 = vqL.getD p 0#32)
    (hvqI_new : ∀ p, qNat ≤ p → p < qk.toNat →
      ∃ w ∈ symListAt curRp mrOffNat,
        w % 2 = 0 ∧ w / 2 < s.n_nets.toNat ∧ partnerArr.getD (w / 2) 0#32 ≠ cNone32 ∧
        (vqI.getD p 0#32).toNat = 2 * (partnerArr.getD (w / 2) 0#32).toNat ∧
        (vqI.getD p 0#32).toNat ≠ sym.toNat)
    (hmSt : (array (t := i32) s.vq (vqI.set qk.toNat (2#32 * pBv)) ⋆
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.cur_rm curRm ⋆ array (t := i32) s.cur_rp curRp ⋆
        array (t := i32) s.vq_off vqOffL' ⋆ array (t := i8) s.vq_skip vqSkipL' ⋆ Rtq)) mSt) :
    vqKInv cx sym s partnerArr curRm curRp vqOffL' vqL vqSkipL' vqLen qNat mrOffNat Rtq
      (qk + 1#64) mSt := by
  obtain ⟨σ₀, hV₀⟩ := hNonEmpty
  have hp_lt_nets : pBv.toNat < s.n_nets.toNat := by
    have hpr := (hPart σ₀ hV₀).2 (x.toNat / 2) (by omega) (by rw [← hp_eq]; exact hp_ne)
    rw [← hp_eq] at hpr; exact hpr.1
  have h2p_eq : (2#32 * pBv).toNat = 2 * pBv.toNat := by
    rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega : 2 * pBv.toNat < 2 ^ 32)]
  have hqkp1 : (qk + 1#64).toNat = qk.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : qk.toNat + 1 < 2 ^ 64)]
  refine ⟨vqI.set qk.toNat (2#32 * pBv), by simp [hvqI_len],
    by rw [hqkp1]; omega, by rw [hqkp1]; omega, ?_, ?_, (by fperm)⟩
  · intro p hp
    rw [getD_set_eq vqI 0#32 (2#32 * pBv) hqk_vq, ite_eq_right (by omega)]; exact hvqI_pre p hp
  · intro p hp1 hp2
    rw [hqkp1] at hp2
    by_cases hpqk : p = qk.toNat
    · subst hpqk
      rw [getD_set_eq vqI 0#32 (2#32 * pBv) hqk_vq, ite_eq_left rfl, h2p_eq]
      refine ⟨x.toNat, hx_mem, hx_even, by omega, by rw [← hp_eq]; exact hp_ne, by rw [hp_eq], ?_⟩
      intro heq; apply hp_sym; apply BitVec.eq_of_toNat_eq; rw [h2p_eq]; exact heq
    · rw [getD_set_eq vqI 0#32 (2#32 * pBv) hqk_vq, ite_eq_right hpqk]
      exact hvqI_new p hp1 (by omega)

@[reducible] private def qVqVal : Fin 4 → Type
  | ⟨2, _⟩ => List (BitVec 8)
  | ⟨3, _⟩ => Unit
  | _ => List (BitVec 32)

@[reducible] private def qVqSchema (pVqo pVq pVqs : BitVec 64) (qRest : Mem 64 → Prop) :
    FC.Ext.Ws.Schema (Fin 4) where
  tags := [0, 1, 2, 3]
  nodup := by decide
  Val := qVqVal
  atom
    | ⟨0, _⟩, v => array (t := i32) pVqo v
    | ⟨1, _⟩, v => array (t := i32) pVq v
    | ⟨2, _⟩, v => array (t := i8) pVqs v
    | ⟨3, _⟩, _ => qRest

@[reducible] private def qVqStore (pVqo pVq pVqs : BitVec 64) (qRest : Mem 64 → Prop)
    (vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8)) :
    FC.Ext.Ws.Store (qVqSchema pVqo pVq pVqs qRest)
  | ⟨0, _⟩ => vqOff
  | ⟨1, _⟩ => vq
  | ⟨2, _⟩ => vqSkip
  | ⟨3, _⟩ => ()

private theorem qMem_eq_qvq (s : ArCtxState) (qm : List (BitVec 32))
    (qs ql qh : List (BitVec 64)) (ix ix2 bx vqOff vq : List (BitVec 32))
    (vqSkip : List (BitVec 8)) :
    let qRest := arrayPad i32 s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
      arrayPad i32 s.ix ix ⋆ arrayPad i32 s.ix2 ix2 ⋆ arrayPad i32 s.bx bx ⋆
      u32PadTail s.vq_off vqOff.length ⋆ u32PadTail s.vq vq.length ⋆
      region (s.vq_skip + BitVec.ofNat 64 vqSkip.length)
        (align8 vqSkip.length - vqSkip.length)
    qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip =
      (qVqSchema s.vq_off s.vq s.vq_skip qRest).At
        (qVqStore s.vq_off s.vq s.vq_skip qRest vqOff vq vqSkip) := by
  dsimp only [FC.Ext.Ws.Schema.At, FC.Ext.Ws.At, FC.Ext.Ws.Schema.toSetLens,
    FC.Ext.SetLens.toStateLens, qVqSchema, List.map, FC.Ext.Ws.sepL, qVqStore]
  rw [Std.ExtHashMap.sep_emp]; simp only [qMem, arrayPad_u32_unfold, u8PadTail_unfold]; fperm

private theorem apply_vq_tq_focus {cx : BitVec 64} (s : ArCtxState)
    (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
    (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
    (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
    (curRm : List (BitVec 32)) (curRl curRh : List (BitVec 64)) (curRp : List (BitVec 32))
    (partnerArr : List (BitVec 32)) (R : Mem 64 → Prop) {m0 : Mem 64}
    (hm0 : (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.cur_rm curRm ⋆ array64 s.cur_rl curRl ⋆ array64 s.cur_rh curRh ⋆
      array (t := i32) s.cur_rp curRp ⋆
      tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m0) :
    ∃ Rtq : Mem 64 → Prop,
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.cur_rm curRm ⋆
        array (t := i32) s.cur_rp curRp ⋆ array (t := i32) s.vq_off vqOff ⋆
        array (t := i32) s.vq vq ⋆ array (t := i8) s.vq_skip vqSkip ⋆ Rtq) m0 ∧
      (∀ (vqOff' vq' : List (BitVec 32)) (vqSkip' : List (BitVec 8)) (m' : Mem 64),
        vqOff'.length = vqOff.length → vq'.length = vq.length → vqSkip'.length = vqSkip.length →
        (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.cur_rm curRm ⋆
          array (t := i32) s.cur_rp curRp ⋆ array (t := i32) s.vq_off vqOff' ⋆
          array (t := i32) s.vq vq' ⋆ array (t := i8) s.vq_skip vqSkip' ⋆ Rtq) m' →
        (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.cur_rm curRm ⋆
          array64 s.cur_rl curRl ⋆ array64 s.cur_rh curRh ⋆ array (t := i32) s.cur_rp curRp ⋆
          tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          qMem s qm qs ql qh ix ix2 bx vqOff' vq' vqSkip' ⋆ R) m') := by
  let qRest := arrayPad i32 s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
    arrayPad i32 s.ix ix ⋆ arrayPad i32 s.ix2 ix2 ⋆ arrayPad i32 s.bx bx ⋆
    u32PadTail s.vq_off vqOff.length ⋆ u32PadTail s.vq vq.length ⋆
    region (s.vq_skip + BitVec.ofNat 64 vqSkip.length) (align8 vqSkip.length - vqSkip.length)
  rw [qMem_eq_qvq] at hm0
  focus_slice [(0 : Fin 4), 1, 2] at hm0
  refine ⟨_, by fperm hm0, fun vqOff' vq' vqSkip' m' hl1 hl2 hl3 hm' => ?_⟩
  have hu : ((array (t := i32) s.vq_off vqOff' ⋆ (array (t := i32) s.vq vq' ⋆
      (array (t := i8) s.vq_skip vqSkip' ⋆
        FC.Ext.Ws.Rest (qVqSchema s.vq_off s.vq s.vq_skip qRest).toSetLens.toStateLens
          (qVqStore s.vq_off s.vq s.vq_skip qRest vqOff vq vqSkip) [0, 1, 2]))) ⋆
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.cur_rm curRm ⋆ array64 s.cur_rl curRl ⋆ array64 s.cur_rh curRh ⋆
        array (t := i32) s.cur_rp curRp ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R)) m' := by fperm hm'
  unfocus_slice at hu
  have hst :
      ((((qVqStore s.vq_off s.vq s.vq_skip qRest vqOff vq vqSkip).set 0 vqOff').set 1 vq').set
        2 vqSkip') =
      qVqStore s.vq_off s.vq s.vq_skip qRest vqOff' vq' vqSkip' := by
    funext i; rcases i with ⟨_ | _ | _ | _ | n, hi⟩ <;> first | rfl | omega
  change ((qVqSchema s.vq_off s.vq s.vq_skip qRest).At
    ((((qVqStore s.vq_off s.vq s.vq_skip qRest vqOff vq vqSkip).set 0 vqOff').set 1 vq').set
      2 vqSkip') ⋆ _) m' at hu
  rw [hst] at hu; dsimp only [qRest] at hu; rw [← hl1, ← hl2, ← hl3, ← qMem_eq_qvq] at hu; fperm hu

private theorem apply_vq_k_loop_wp (Γ : T.Env)
    {cx : BitVec 64} {sym : BitVec 32} {s : ArCtxState}
    {partnerArr curRm curRp vqOffL' vqL : List (BitVec 32)} {vqSkipL' : List (BitVec 8)}
    {Valid : (Nat → Bool) → Prop} {Rtq : Mem 64 → Prop} {q : BitVec 64}
    {mrOff mlen : BitVec 32} {m0K : Mem 64} {Q : Post [.bool]} {X : XPost} {Jn : Cont [i64]}
    (hnn32 : 2 * s.n_nets.toNat < 2 ^ 32)
    (hvq_len : s.pcap.toNat ≤ vqL.length) (hpart_len : s.n_nets.toNat ≤ partnerArr.length)
    (hNonEmpty : ∃ σ₀, Valid σ₀)
    (hPart : ∀ σ, Valid σ → PartnerRep σ s.n_nets.toNat partnerArr)
    (hq_cap : q.toNat ≤ s.pcap.toNat)
    (hmlen_eq : mlen.toNat = (curRp.getD mrOff.toNat 0#32).toNat)
    (hmlen_32 : mlen.toNat + 1 < 2 ^ 32)
    (hmlen_len : mrOff.toNat + 1 + mlen.toNat ≤ curRp.length)
    (hm0K : (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.cur_rm curRm ⋆ array (t := i32) s.cur_rp curRp ⋆
      array (t := i32) s.vq_off vqOffL' ⋆ array (t := i32) s.vq vqL ⋆
      array (t := i8) s.vq_skip vqSkipL' ⋆ Rtq) m0K)
    (hFailK : ∀ (vqI : List (BitVec 32)) (mI : Mem 64), vqI.length = vqL.length →
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.cur_rm curRm ⋆ array (t := i32) s.cur_rp curRp ⋆
        array (t := i32) s.vq_off vqOffL' ⋆ array (t := i32) s.vq vqI ⋆
        array (t := i8) s.vq_skip vqSkipL' ⋆ Rtq) mI → Q (false, ⟨⟩) mI)
    (hJn : ∀ (qNext : BitVec 64) (mN : Mem 64),
      vqKInv cx sym s partnerArr curRm curRp vqOffL' vqL vqSkipL' vqL.length q.toNat
        mrOff.toNat Rtq qNext mN → Jn (qNext, ⟨⟩) mN) :
    wp Γ Q X (applyLoop3KExpr cx sym q (s.cur_rp + BitVec.setWidth 64 mrOff * 4)
      (Jn, ()) mlen) m0K := by
  have hlsK : ArCtxLengthsOk s := arCtxMem_lengths (by fperm hm0K : (arCtxMem cx s ⋆ _) _)
  let KInv := vqKInv cx sym s partnerArr curRm curRp vqOffL' vqL vqSkipL'
    vqL.length q.toNat mrOff.toNat Rtq
  delta applyLoop3KExpr
  refine wp_loop_group (fun remI ⟨qk, k, ⟨⟩⟩ mI =>
      1 ≤ k.toNat ∧ k.toNat ≤ mlen.toNat + 1 ∧ remI = mlen.toNat + 1 - k.toNat ∧ KInv qk mI)
    ?_ ?_
  · intro Ji remI ⟨qk, k, ⟨⟩⟩ mI hrecI
      ⟨hk_ge1, hk_le1, hremI, vqI, hvqI_len, hq_qk, hqk_cap, hvqI_pre, hvqI_new, hmI⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have hk_le : k.toNat ≤ mlen.toNat := hc
          have hxk_lt : mrOff.toNat + k.toNat < curRp.length := by omega
        fsteps_nogrp
        ftactic =>
          let x := curRp[mrOff.toNat + k.toNat]'hxk_lt
          have hx_mem : x.toNat ∈ symListAt curRp mrOff.toNat := by
            rw [mem_symListAt_iff]
            refine ⟨k.toNat, hk_ge1, by rw [← hmlen_eq]; exact hk_le, ?_⟩
            dsimp only [x]; rw [getD_eq_getElem curRp 0#32 hxk_lt]
          refine wp_join_group (fun ⟨qk', ⟨⟩⟩ mI' => KInv qk' mI')
            (fun Jk' ⟨qk', ⟨⟩⟩ mI' hK => by
              sym => fsteps_nogrp; ftactic =>
                  have hkp1 : (k + 1).toNat = k.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  exact hrecI (mlen.toNat + 1 - (k + 1).toNat) (qk', k + 1, ⟨⟩) mI' (by omega)
                    ⟨by rw [hkp1]; omega, by rw [hkp1]; omega, rfl, hK⟩)
            (fun Jk' hJk' => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hx_even : x.toNat % 2 = 0 := by
                      simpa [BitVec.toNat_and, Nat.and_one_is_mod] using congrArg BitVec.toNat hc
                    refine wp_join_group (fun ⟨qk', ⟨⟩⟩ mI' => KInv qk' mI')
                      (fun Jv ⟨qk', ⟨⟩⟩ mI' hK =>
                        FC.Head.head_wp_jump rfl rfl (hJk' (qk', ⟨⟩) mI' hK))
                      (fun Jv hJv => by
                        sym =>
                          fstep; fstep; fstep; fstep
                          · ftactic =>
                              have hv_lt : (x >>> (1 : Nat)).toNat < s.n_nets.toNat := hc
                              have hv_eq : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
                                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                                  Nat.pow_one]
                              have hv_div_arr : x.toNat / 2 < partnerArr.length := by omega
                            fsteps_nogrp
                            ftactic =>
                              let pBv := partnerArr[x.toNat / 2]'hv_div_arr
                              have hp_eq : pBv = partnerArr.getD (x.toNat / 2) 0#32 := by
                                dsimp only [pBv]; rw [getD_eq_getElem partnerArr 0#32 hv_div_arr]
                              refine wp_join_group (fun ⟨qk', ⟨⟩⟩ mI' => KInv qk' mI')
                                (fun Jp ⟨qk', ⟨⟩⟩ mI' hK =>
                                  FC.Head.head_wp_jump rfl rfl (hJv (qk', ⟨⟩) mI' hK))
                                (fun Jp hJp => by
                                  sym =>
                                    fstep; fstep
                                    · ftactic =>
                                        have hp_ne : pBv ≠ cNone32 := hc
                                      fstep; fstep; fstep
                                      · ftactic =>
                                          have hp_sym : 2#32 * pBv ≠ sym := hc
                                        fstep; fstep; fstep; fstep
                                        · fsteps
                                          ftactic => exact hFailK vqI mI hvqI_len hmI
                                        · ftactic =>
                                            have hqk_lt : qk.toNat < s.pcap.toNat := by
                                              have : ¬ s.pcap.toNat ≤ qk.toNat := hc; omega
                                            have hqk_vq : qk.toNat < vqI.length := by omega
                                          fsteps_nogrp
                                          ftactic =>
                                            try apply hJp
                                            exact vq_k_step_inv hNonEmpty hPart hnn32 hvqI_len
                                              hqk_vq hqk_lt hq_qk hx_mem hx_even hv_lt hv_eq
                                              hp_eq hp_ne hp_sym hvqI_pre hvqI_new
                                              (by rename_i hm_s; fold_pk at hm_s
                                                  rw [arCtxMem_eq_bytes hlsK]
                                                  simp only [toArCtx_set_n_nets] at hm_s
                                                  fperm hm_s)
                                      · ftactic =>
                                          exact FC.Head.head_wp_jump rfl rfl
                                            (hJp (qk, ⟨⟩) mI ⟨vqI, hvqI_len, hq_qk, hqk_cap,
                                              hvqI_pre, hvqI_new, hmI⟩)
                                    · ftactic =>
                                        exact FC.Head.head_wp_jump rfl rfl
                                          (hJp (qk, ⟨⟩) mI ⟨vqI, hvqI_len, hq_qk, hqk_cap,
                                            hvqI_pre, hvqI_new, hmI⟩))
                          · ftactic =>
                              exact FC.Head.head_wp_jump rfl rfl
                                (hJv (qk, ⟨⟩) mI ⟨vqI, hvqI_len, hq_qk, hqk_cap, hvqI_pre,
                                  hvqI_new, hmI⟩))
                · ftactic =>
                    try apply hJk'
                    exact ⟨vqI, hvqI_len, hq_qk, hqk_cap, hvqI_pre, hvqI_new, hmI⟩)
      · ftactic =>
          sym => fsteps_nogrp; ftactic =>
              try apply hJn
              exact ⟨vqI, hvqI_len, hq_qk, hqk_cap, hvqI_pre, hvqI_new, hmI⟩
  · intro Ji hJi
    exact FC.Head.head_wp_jump rfl rfl (hJi mlen.toNat (q, 1#32, ⟨⟩) m0K
      ⟨le_refl _, by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega,
       by rw [show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.add_sub_cancel],
       vqL, rfl, le_refl _, hq_cap, fun _ _ => rfl, fun p hp1 hp2 => by omega, hm0K⟩)

/-- Loop 3 (`r < nR`) of `ar_apply`: builds vanishing-row flags `vq_skip` and partner conflict
arrays `vq_off`/`vq`, finalizing `vq_off[nR] := q`. -/
public theorem apply_vq_loop_wp (Γ : T.Env)
    (hMvan : ∀ xs m Q X, arMvanishSpec xs m Q X → Γ "ar_mvanish" [i64, i64] [.bool] xs m Q X)
    {cx : BitVec 64} {sym : BitVec 32} {s : ArCtxState}
    {tm0 tm1 : List (BitVec 32)} {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)}
    {pool0 pool1 qm : List (BitVec 32)} {qs ql qh : List (BitVec 64)}
    {ix ix2 bx vqOff vq : List (BitVec 32)} {vqSkip : List (BitVec 8)}
    {curRm : List (BitVec 32)} {curRl curRh : List (BitVec 64)} {curRp : List (BitVec 32)}
    {partnerArr : List (BitVec 32)} {Valid : (Nat → Bool) → Prop} {R : Mem 64 → Prop}
    {nb : BitVec 32} {m0 : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2)
    (hcurNr_qcap : s.cur_nr.toNat ≤ s.qcap.toNat) (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32)
    (hpcap32 : s.pcap.toNat < 2 ^ 32) (hnn32 : 2 * s.n_nets.toNat < 2 ^ 32)
    (hcurNr_rm : s.cur_nr.toNat ≤ curRm.length)
    (hvqOff_len : s.qcap.toNat + 1 ≤ vqOff.length) (hvq_len : s.pcap.toNat ≤ vq.length)
    (hvqSkip_len : s.qcap.toNat ≤ vqSkip.length)
    (hcurSl : ∀ r < s.cur_nr.toNat, MonoSliceOk curRp (curRm.getD r 0#32).toNat curRp.length)
    (hcurMr32 : ∀ r < s.cur_nr.toNat,
      (curRp.getD (curRm.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hNonEmpty : ∃ σ₀, Valid σ₀)
    (hPart : ∀ σ, Valid σ → PartnerRep σ s.n_nets.toNat partnerArr)
    (hm0 : (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.cur_rm curRm ⋆ array64 s.cur_rl curRl ⋆ array64 s.cur_rh curRh ⋆
      array (t := i32) s.cur_rp curRp ⋆
      tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m0)
    (hFail : ∀ (vqOff' vq' : List (BitVec 32)) (vqSkip' : List (BitVec 8)) (m' : Mem 64),
      vqOff'.length = vqOff.length → vq'.length = vq.length → vqSkip'.length = vqSkip.length →
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.cur_rm curRm ⋆ array64 s.cur_rl curRl ⋆
        array64 s.cur_rh curRh ⋆ array (t := i32) s.cur_rp curRp ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff' vq' vqSkip' ⋆ R) m' →
      Q (false, ⟨⟩) m')
    (hDone : ∀ (vqOff' vq' : List (BitVec 32)) (vqSkip' : List (BitVec 8)) (qEnd : BitVec 64)
        (m' : Mem 64),
      vqOff'.length = vqOff.length → vq'.length = vq.length → vqSkip'.length = vqSkip.length →
      qEnd.toNat ≤ s.pcap.toNat →
      (∀ r < s.cur_nr.toNat,
        VqRowOk s.n_nets.toNat sym.toNat partnerArr curRp curRm vqOff' vq' vqSkip'
          Valid r qEnd.toNat) →
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.cur_rm curRm ⋆ array64 s.cur_rl curRl ⋆
        array64 s.cur_rh curRh ⋆ array (t := i32) s.cur_rp curRp ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff' vq' vqSkip' ⋆ R) m' →
      wp Γ Q X (applyLoop4Expr cx sym s.cur_rm s.cur_rl s.cur_rh s.cur_rp s.cur_nr
        s.bx nb s.cur_nr (s.pool.getD s.pc.toNat 0#64) (s.tm.getD s.tc.toNat 0#64)
        (s.tl.getD s.tc.toNat 0#64) (s.th.getD s.tc.toNat 0#64) s.ptop) m') :
    wp Γ Q X (applyLoop3Expr cx sym s.cur_rm s.cur_rl s.cur_rh s.cur_rp s.cur_nr
      s.bx nb) m0 := by
  delta applyLoop3Expr
  have hl_ok : ArCtxLengthsOk s := arCtxMem_lengths (by fperm hm0 :
    (arCtxMem cx s ⋆ (array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.cur_rm curRm ⋆ array64 s.cur_rl curRl ⋆ array64 s.cur_rh curRh ⋆
      array (t := i32) s.cur_rp curRp ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R)) m0)
  obtain ⟨Rtq, hm0', mkFull⟩ := apply_vq_tq_focus s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1
    qm qs ql qh ix ix2 bx vqOff vq vqSkip curRm curRl curRh curRp partnerArr R hm0
  clear hm0
  have hpart_len : s.n_nets.toNat ≤ partnerArr.length := by
    obtain ⟨σ₀, hV₀⟩ := hNonEmpty; exact (hPart σ₀ hV₀).1
  refine wp_loop_group (fun rem ⟨r, q, ⟨⟩⟩ mL =>
      ∃ (vqOffL vqL : List (BitVec 32)) (vqSkipL : List (BitVec 8)),
        vqOffL.length = vqOff.length ∧ vqL.length = vq.length ∧ vqSkipL.length = vqSkip.length ∧
        r.toNat ≤ s.cur_nr.toNat ∧ rem = s.cur_nr.toNat - r.toNat ∧ q.toNat ≤ s.pcap.toNat ∧
        (∀ idx < r.toNat, VqRowPreOk s.n_nets.toNat sym.toNat partnerArr curRp curRm
          vqOffL vqL vqSkipL Valid r.toNat idx q.toNat) ∧
        (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.cur_rm curRm ⋆
          array (t := i32) s.cur_rp curRp ⋆ array (t := i32) s.vq_off vqOffL ⋆
          array (t := i32) s.vq vqL ⋆ array (t := i8) s.vq_skip vqSkipL ⋆ Rtq) mL)
    ?_ ?_
  · rintro J rem ⟨r, q, ⟨⟩⟩ mL hrec ⟨vqOffL, vqL, vqSkipL, hl1, hl2, hl3, hr_le, hrem, hq_cap,
        hPre, hmL⟩
    have mkHmL : True → _ := fun _ => hmL; clear hmL
    cut_wp_jnzf_groups 1
    sym =>
      fstep; fstep
      · ftactic =>
          have hmL := mkHmL trivial; clear mkHmL
          have hr_lt : r.toNat < s.cur_nr.toNat := hc
          have hrm_lt : r.toNat < curRm.length := by omega
          let mrOff := curRm[r.toNat]'hrm_lt
          have hmr_eq : mrOff.toNat = (curRm.getD r.toNat 0#32).toNat := by
            dsimp only [mrOff]; rw [getD_eq_getElem curRm 0#32 hrm_lt]
          have hmr_sl := hcurSl r.toNat hr_lt
          have hmr_32 := hcurMr32 r.toNat hr_lt
          rw [← hmr_eq] at hmr_sl hmr_32
          have hr_vqoff : r.toNat < vqOffL.length := by omega
          have hq32_eq : (q.setWidth 32 : BitVec 32).toNat = q.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : q.toNat < 2 ^ 32)]
          let vqOffL' := vqOffL.set r.toNat (q.setWidth 32)
          have hl1' : vqOffL'.length = vqOff.length := by simp [vqOffL', hl1]
          sym => fsteps_nogrp; ftactic =>
              refine wp_join_group (fun ⟨sk, ⟨⟩⟩ mS =>
                  (sk = 1#32 ∨ sk = 0#32) ∧
                  (sk = 1#32 → ∀ σ, Valid σ → monoValL σ (symListAt curRp mrOff.toNat) = false) ∧
                  (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
                    array (t := i32) s.cur_rm curRm ⋆ array (t := i32) s.cur_rp curRp ⋆
                    array (t := i32) s.vq_off vqOffL' ⋆ array (t := i32) s.vq vqL ⋆
                    array (t := i8) s.vq_skip vqSkipL ⋆ Rtq) mS)
                (fun Js ⟨sk, ⟨⟩⟩ mS ⟨hsk_cases, hsk_van, hmS⟩ => by
                  have hr_skip : r.toNat < vqSkipL.length := by omega
                  let vqSkipL' := vqSkipL.set r.toNat (sk.setWidth 8)
                  have hl3' : vqSkipL'.length = vqSkip.length := by simp [vqSkipL', hl3]
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    refine wp_join_group (fun ⟨qNext, ⟨⟩⟩ mN =>
                      ∃ vqN : List (BitVec 32),
                        vqN.length = vq.length ∧ q.toNat ≤ qNext.toNat ∧
                        qNext.toNat ≤ s.pcap.toNat ∧
                        (∀ p < q.toNat, vqN.getD p 0#32 = vqL.getD p 0#32) ∧
                        (sk = 0#32 → ∀ p, q.toNat ≤ p → p < qNext.toNat →
                          ∃ w ∈ symListAt curRp mrOff.toNat,
                            w % 2 = 0 ∧ w / 2 < s.n_nets.toNat ∧
                            partnerArr.getD (w / 2) 0#32 ≠ cNone32 ∧
                            (vqN.getD p 0#32).toNat =
                              2 * (partnerArr.getD (w / 2) 0#32).toNat ∧
                            (vqN.getD p 0#32).toNat ≠ sym.toNat) ∧
                        (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
                          array (t := i32) s.cur_rm curRm ⋆ array (t := i32) s.cur_rp curRp ⋆
                          array (t := i32) s.vq_off vqOffL' ⋆ array (t := i32) s.vq vqN ⋆
                          array (t := i8) s.vq_skip vqSkipL' ⋆ Rtq) mN)
                     (fun Jn ⟨qNext, ⟨⟩⟩ mN
                         ⟨vqN, hvqN_len, hq_qn, hqn_cap, hvq_pre, hvq_new, hmN⟩ => by
                       sym =>
                        fsteps_nogrp
                        ftactic =>
                         have hrp1 : (r + 1).toNat = r.toNat + 1 := by
                           rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                             Nat.mod_eq_of_lt (by omega)]
                         refine hrec (s.cur_nr.toNat - (r + 1).toNat) (r + 1, qNext, ⟨⟩) mN
                           (by omega) ⟨vqOffL', vqN, vqSkipL', hl1', hvqN_len, hl3',
                             by rw [hrp1]; omega, rfl, hqn_cap, ?_, hmN⟩
                         rw [hrp1]
                         exact vqRowPreOk_step hmr_eq hr_vqoff hr_skip hq_qn hq32_eq hsk_cases
                           hsk_van hvq_pre hvq_new hPre)
                     (fun Jn hJn => by
                       have hmr_lt_rp : (curRm[r.toNat]'hrm_lt).toNat < curRp.length := hmr_sl.1
                       sym =>
                        fsteps_nogrp
                        · ftactic =>
                           have hsk0 : sk = 0#32 := by
                             rcases hsk_cases with rfl | rfl
                             · exact absurd hc (by decide)
                             · rfl
                           let mlen := curRp[mrOff.toNat]'hmr_lt_rp
                           have hmlen_eq : mlen.toNat = (curRp.getD mrOff.toNat 0#32).toNat :=
                             (congrArg BitVec.toNat
                               (getD_eq_getElem curRp 0#32 hmr_lt_rp)).symm
                           have hmlen_32 : mlen.toNat + 1 < 2 ^ 32 := by rw [hmlen_eq]; exact hmr_32
                           have hmlen_len : mrOff.toNat + 1 + mlen.toNat ≤ curRp.length := by
                             rw [hmlen_eq]; exact hmr_sl.2
                           sym =>
                            fsteps_nogrp
                            ftactic =>
                             change wp Γ Q X (applyLoop3KExpr cx sym q
                               (s.cur_rp + BitVec.setWidth 64 mrOff * 4) (Jn, ()) mlen) _
                             exact apply_vq_k_loop_wp Γ hnn32 (by rw [hl2]; exact hvq_len)
                               hpart_len hNonEmpty hPart hq_cap hmlen_eq hmlen_32
                               hmlen_len (by
                                 rename_i hm_s; fold_pk at hm_s; dsimp only [vqSkipL']
                                 rw [arCtxMem_eq_bytes hl_ok]
                                 simp only [toArCtx_set_vq_skip] at hm_s; fperm hm_s)
                               (fun vqI mI hvqI_len hmI => hFail vqOffL' vqI vqSkipL' mI hl1'
                                 (hvqI_len.trans hl2) hl3'
                                 (mkFull vqOffL' vqI vqSkipL' mI hl1' (hvqI_len.trans hl2)
                                   hl3' hmI))
                               (fun qNext mN ⟨vqI, hvqI_len, hq_qn, hqn_cap, hvq_pre,
                                   hvq_new, hmN⟩ =>
                                 hJn (qNext, ⟨⟩) mN ⟨vqI, hvqI_len.trans hl2, hq_qn, hqn_cap,
                                   hvq_pre, fun _ p hp1 hp2 => hvq_new p hp1 hp2, hmN⟩)
                        · ftactic =>
                           have hsk1 : sk = 1#32 := by
                             rcases hsk_cases with rfl | rfl
                             · rfl
                             · exact absurd hc (by decide)
                           sym =>
                            fsteps_nogrp
                            ftactic =>
                             try apply hJn
                             exact ⟨vqL, hl2, le_refl _, hq_cap, fun _ _ => rfl,
                               fun h0 => absurd hsk1 (by rw [h0]; decide),
                               by rename_i hm_s; fold_pk at hm_s; dsimp only [vqSkipL']
                                  rw [arCtxMem_eq_bytes hl_ok]
                                  simp only [toArCtx_set_vq_skip] at hm_s; fperm hm_s⟩))
                (fun Js hJs => by
                  have hmrPtr : (s.cur_rp + BitVec.setWidth 64 mrOff * 4#64) =
                      s.cur_rp + BitVec.ofNat 64 (4 * mrOff.toNat) := by
                    apply congrArg (s.cur_rp + ·); apply BitVec.eq_of_toNat_eq
                    have hlt : mrOff.toNat < 2 ^ 32 := mrOff.isLt
                    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mrOff.toNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : mrOff.toNat * 4 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 4 * mrOff.toNat < 2 ^ 64), Nat.mul_comm]
                  refine wp_call_of_spec _ _ (arMvanish_forall_of_spec Γ hMvan hmrPtr
                    (R := array (t := i32) s.cur_rm curRm ⋆ array (t := i32) s.vq_off vqOffL' ⋆
                      array (t := i32) s.vq vqL ⋆ array (t := i8) s.vq_skip vqSkipL ⋆ Rtq)
                    hmr_sl hmr_32 (by omega) hNonEmpty hPart
                    (by rename_i hm_s; fold_pk at hm_s; dsimp only [Arg.val, vqOffL']
                        rw [arCtxMem_eq_bytes hl_ok]
                        simp only [toArCtx_set_vq_off] at hm_s; fperm hm_s) fun ok hok => ?_)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        try apply hJs
                        exact ⟨Or.inl rfl, fun _ => hok hc, by
                          rename_i hm_s; fold_pk at hm_s; dsimp only [vqOffL']
                          rw [arCtxMem_eq_bytes hl_ok]
                          simp only [toArCtx_set_vq_off] at hm_s; fperm hm_s⟩
                    · ftactic =>
                        try apply hJs
                        exact ⟨Or.inr rfl, (fun h => by cases h),
                          by rename_i hm_s; fold_pk at hm_s; dsimp only [vqOffL']
                             rw [arCtxMem_eq_bytes hl_ok]
                             simp only [toArCtx_set_vq_off] at hm_s; fperm hm_s⟩)
      · ftactic =>
          have hmL := mkHmL trivial; clear mkHmL
          have hr_eq : r.toNat = s.cur_nr.toNat := by
            have : ¬ r.toNat < s.cur_nr.toNat := hc; omega
          obtain rfl : r = s.cur_nr := BitVec.eq_of_toNat_eq hr_eq
          have hnr_vqoff : s.cur_nr.toNat < vqOffL.length := by omega
          have hq32_fin : q.setWidth 32 = BitVec.ofNat 32 q.toNat := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : q.toNat < 2 ^ 32)]
          let vqOffFin := vqOffL.set s.cur_nr.toNat (q.setWidth 32)
          have hl1_fin : vqOffFin.length = vqOff.length := by simp [vqOffFin, hl1]
          have hp_lt : s.pc.toNat < s.pool.length := by rw [hl_ok.pool]; exact hpc
          have htm_lt : s.tc.toNat < s.tm.length := by rw [hl_ok.tm]; exact htc
          have htl_lt : s.tc.toNat < s.tl.length := by rw [hl_ok.tl]; exact htc
          have hth_lt : s.tc.toNat < s.th.length := by rw [hl_ok.th]; exact htc
          let Rex : Mem 64 → Prop := array (t := i32) s.partner partnerArr ⋆
            array (t := i32) s.cur_rm curRm ⋆ array (t := i32) s.cur_rp curRp ⋆
            array (t := i32) s.vq vqL ⋆ array (t := i8) s.vq_skip vqSkipL ⋆ Rtq
          refine wp_replace_mem (arCtxMem cx s ⋆ (array (t := i32) s.vq_off vqOffL ⋆ Rex))
            (by dsimp only [Rex]; fperm hmL) fun m1 hm1_cx => ?_
          rw [arCtxMem_iff_tables] at hm1_cx
          obtain ⟨hl_s, hm_tbl⟩ := hm1_cx
          dsimp only [ArCtxState.u32Blk, ArCtxState.blk2, arCtxTablesMem, arCtxNonTablesEval]
            at hm_tbl
          have hpool_len2 : s.pool.length = 2 := hl_s.pool
          have htm_len2 : s.tm.length = 2 := hl_s.tm
          have htl_len2 : s.tl.length = 2 := hl_s.tl
          have hth_len2 : s.th.length = 2 := hl_s.th
          dsimp only []
          sym => fsteps_nogrp; ftactic =>
              dsimp +zetaDelta only []
              rw [← getD_eq_getElem s.pool 0#64 hp_lt,
                ← getD_eq_getElem s.tm 0#64 htm_lt,
                ← getD_eq_getElem s.tl 0#64 htl_lt,
                ← getD_eq_getElem s.th 0#64 hth_lt]
              apply_kernel_wp_change (applyLoop4Expr cx sym s.cur_rm s.cur_rl s.cur_rh s.cur_rp
                s.cur_nr s.bx nb s.cur_nr (s.pool.getD s.pc.toNat 0#64)
                (s.tm.getD s.tc.toNat 0#64) (s.tl.getD s.tc.toNat 0#64)
                (s.th.getD s.tc.toNat 0#64) s.ptop)
              refine hDone vqOffFin vqL vqSkipL q _ hl1_fin hl2 hl3 hq_cap ?_
                (mkFull vqOffFin vqL vqSkipL _ hl1_fin hl2 hl3 ?_)
              · intro idx hidx
                rw [show vqOffFin = vqOffL.set s.cur_nr.toNat (BitVec.ofNat 32 q.toNat) by
                  dsimp only [vqOffFin]; rw [hq32_fin]]
                exact vqRowPreOk_to_ok (hPre idx (by omega)) hidx hnr_vqoff (by omega)
              · have h1 : (arCtxMem cx s ⋆ (array (t := i32) s.vq_off vqOffFin ⋆ Rex))
                    (Mem.storeInt m1 (s.vq_off + BitVec.setWidth 64 s.cur_nr * 4#64) 4
                      (BitVec.setWidth 32 q).toInt) :=
                  arCtxMem_iff_tables.mpr ⟨hl_s, by
                    rename_i hm_s; fold_pk at hm_s
                    dsimp only [vqOffFin, ArCtxState.u32Blk, ArCtxState.blk2,
                      arCtxTablesMem, arCtxNonTablesEval]
                    fperm hm_s⟩
                dsimp only [Rex] at h1; fperm h1
  · intro J hJ
    exact FC.Head.head_wp_jump rfl rfl
      (hJ s.cur_nr.toNat (0#32, 0#64, ⟨⟩) m0 ⟨vqOff, vq, vqSkip, rfl, rfl, rfl,
        Nat.zero_le _, by rw [show (0#32 : BitVec 32).toNat = 0 from rfl]; omega,
        Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), hm0'⟩)

end LeanQbe.T.Examples.Arisca.Proofs.Poly
