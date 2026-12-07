/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs4a
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Bitblast.Rewrite.Proofs4b`: Pure DCE Soundness & WP Proof for `rw_dce_pack`

Proves (`<= std3`, `0` `sorry`):
1. `dce_validBVP1`: remapped live nodes satisfy `ValidBVP1 (outBs.take totBytes)`.
2. `dce_parse_equiv`: strong induction on live DAG indices showing
   `outNodes.get? (remap[i]) = s.ndMap.get? i`,
   hence `outProg = eRoot`.
3. `rw_dce_pack_wp`: full C0 WP proof of `rw_dce_pack`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-- Loop combinator for `Expr.group` with direct jump entry, matching `fsteps_nogrp` auto-`hJ`. -/
theorem wp_while {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {init : Tup (Arg Val) ts} {α : Type _}
    (proj : α → Tup Val ts) (Inv : α → Mem 64 → Prop) (μ : α → Nat)
    {x0 : α}
    (hbody : ∀ (J : Cont ts) (st : α) (m' : Mem 64), Inv st m' →
      (∀ st' m'', μ st' < μ st ∧ Inv st' m'' → J (proj st') m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m')
    (h0 : Inv x0 m)
    (hval : vals init = proj x0 := by rfl) :
    wp Γ Q X (.group (sig := [ts]) bodies (fun Js => Expr.jump Js.fst init)) m := by
  refine wp_loop_group (fun n xs m' => ∃ st : α, proj st = xs ∧ μ st = n ∧ Inv st m')
    (fun J _ _ m' ih ⟨st, hEq, hμ, hInv⟩ =>
      hEq ▸ hbody J st m' hInv fun st' m'' ⟨hlt, hInv'⟩ =>
        ih (μ st') (proj st') m'' (hμ ▸ hlt) ⟨st', rfl, rfl, hInv'⟩)
    (fun J hJ => by
      change J (vals init) m
      rw [hval]
      exact hJ (μ x0) (proj x0) m ⟨x0, rfl, rfl, h0⟩)

end

/-! ## 1. Pure DCE Reachability, Remap, & Serialization Soundness -/

private def ReachClosed (s : RwState) (reach : List (BitVec 64)) (lo : Nat) : Prop :=
  ∀ j, lo ≤ j → j < s.nn → reach.getD j 0#64 ≠ 0#64 →
    let op := ndW s.outNd (5 * j)
    let a := ndW s.outNd (5 * j + 2)
    let b := ndW s.outNd (5 * j + 3)
    let c := ndW s.outNd (5 * j + 4)
    (op = opExtract → reach.getD b 0#64 ≠ 0#64) ∧
    (((opAnd ≤ op ∧ op ≤ opUmod) ∨ op = opAppend ∨ (opShl ≤ op ∧ op ≤ opUlt) ∨
        (opGateAnd ≤ op ∧ op ≤ opGateOr)) →
      reach.getD a 0#64 ≠ 0#64 ∧ reach.getD b 0#64 ≠ 0#64) ∧
    (((opNot ≤ op ∧ op ≤ opCpop) ∨ op = opReplicate ∨ op = opGetLsbD ∨ op = opBNot) →
      reach.getD a 0#64 ≠ 0#64) ∧
    (op = opIte →
      reach.getD a 0#64 ≠ 0#64 ∧ reach.getD b 0#64 ≠ 0#64 ∧ reach.getD c 0#64 ≠ 0#64)

private structure RemapInv (reach remap : List (BitVec 64)) (k live : Nat) : Prop where
  liveLe : live ≤ k
  ltLive : ∀ j < k, reach.getD j 0#64 ≠ 0#64 → (remap.getD j 0#64).toNat < live
  strictMono : ∀ j1 j2, j1 < j2 → j2 < k →
    reach.getD j1 0#64 ≠ 0#64 → reach.getD j2 0#64 ≠ 0#64 →
    (remap.getD j1 0#64).toNat < (remap.getD j2 0#64).toNat
  surj : ∀ t < live, ∃ j < k, reach.getD j 0#64 ≠ 0#64 ∧ (remap.getD j 0#64).toNat = t

private def remapArg (remap : List (BitVec 64)) (op a b c : Nat) : Nat × Nat × Nat :=
  if op = opExtract then (a, (remap.getD b 0#64).toNat, c)
  else if (opAnd ≤ op ∧ op ≤ opUmod) ∨ op = opAppend ∨ (opShl ≤ op ∧ op ≤ opUlt) ∨
      (opGateAnd ≤ op ∧ op ≤ opGateOr) then
    ((remap.getD a 0#64).toNat, (remap.getD b 0#64).toNat, c)
  else if (opNot ≤ op ∧ op ≤ opCpop) ∨ op = opReplicate ∨ op = opGetLsbD ∨ op = opBNot then
    ((remap.getD a 0#64).toNat, b, c)
  else if op = opIte then
    ((remap.getD a 0#64).toNat, (remap.getD b 0#64).toNat, (remap.getD c 0#64).toNat)
  else (a, b, c)

private theorem remapArg_zero (r : List (BitVec 64)) (op a b c : Nat)
    (h : op = 0 ∨ op = 1 ∨ op = 25) : remapArg r op a b c = (a, b, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot opIte
  rcases h with rfl | rfl | rfl <;> simp

private theorem remapArg_extract (r : List (BitVec 64)) (a b c : Nat) :
    remapArg r 2 a b c = (a, (r.getD b 0#64).toNat, c) := by
  unfold remapArg opExtract; simp

private theorem remapArg_bin (r : List (BitVec 64)) (op a b c : Nat)
    (h : (3 ≤ op ∧ op ≤ 9) ∨ op = 17 ∨ (19 ≤ op ∧ op ≤ 23) ∨ (27 ≤ op ∧ op ≤ 30)) :
    remapArg r op a b c = ((r.getD a 0#64).toNat, (r.getD b 0#64).toNat, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
  have hne : op ≠ 2 := by omega
  simp [hne, h]

private theorem remapArg_un (r : List (BitVec 64)) (op a b c : Nat)
    (h : (10 ≤ op ∧ op ≤ 16) ∨ op = 18 ∨ op = 24 ∨ op = 26) :
    remapArg r op a b c = ((r.getD a 0#64).toNat, b, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot
  have h1 : op ≠ 2 := by omega
  have h2 : ¬ ((3 ≤ op ∧ op ≤ 9) ∨ op = 17 ∨ (19 ≤ op ∧ op ≤ 23) ∨ (27 ≤ op ∧ op ≤ 30)) := by omega
  simp [h1, h2, h]

private theorem remapArg_ite (r : List (BitVec 64)) (a b c : Nat) :
    remapArg r 31 a b c =
      ((r.getD a 0#64).toNat, (r.getD b 0#64).toNat, (r.getD c 0#64).toNat) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot opIte
  simp

private theorem readConstNatAux_congr_4b {cw1 cw2 : BinTree Nat} {a1 a2 : Nat} :
    ∀ nw acc, (∀ k < nw, cw1.get? (a1 + k) = cw2.get? (a2 + k)) →
      readConstNatAux cw1 a1 nw acc = readConstNatAux cw2 a2 nw acc
  | 0, _, _ => rfl
  | nw + 1, acc, h => by
    unfold readConstNatAux
    rw [h nw (Nat.lt_succ_self nw)]
    cases cw2.get? (a2 + nw) with
    | none => rfl
    | some v => exact readConstNatAux_congr_4b nw _ (fun k hk => h k (Nat.lt_succ_of_lt hk))

private theorem u32At_take {bs : List UInt8} {n k : Nat} (hk : 4 * k + 4 ≤ n) :
    u32At (bs.take n) k = u32At bs k := by
  unfold u32At u32OfBytesLE
  have hget : ∀ d < 4, (bs.take n).getD (4 * k + d) 0 = bs.getD (4 * k + d) 0 := by
    intro d hd
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
      show 4 * k + d < n by omega, ↓reduceIte]
  have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]

private theorem countAtoms_congr {bs1 bs2 : List UInt8} :
    ∀ nv, (∀ k < 2 * nv, u32At bs1 (8 + k) = u32At bs2 (8 + k)) →
      countAtoms bs1 nv = countAtoms bs2 nv
  | 0, _ => rfl
  | nv + 1, h => by
    unfold countAtoms
    rw [countAtoms_congr nv (fun k hk => h k (by omega)),
      show 8 + 2 * nv + 1 = 8 + (2 * nv + 1) by omega, h (2 * nv + 1) (by omega)]

private theorem dce_validBVP1 {cfg : RwCfg} {s : RwState} {eRoot : BVLogicalExpr}
    {reach remap : List (BitVec 64)} {outRoot live : Nat} {outBs : List UInt8}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s)
    (hRootLt : outRoot < s.nn) (hRootGet : s.ndMap.get? outRoot = some (.bool eRoot))
    (hRootReach : reach.getD outRoot 0#64 ≠ 0#64)
    (hClosed : ReachClosed s reach 0)
    (hRemap : RemapInv reach remap s.nn live)
    (hLen : outBs.length = 4 * (8 + 2 * u32At cfg.inBs 2 + s.nc + 5 * live))
    (hHdr0 : u32At outBs 0 = bvMagic) (hHdr1 : u32At outBs 1 = bvVersion)
    (hHdr2 : u32At outBs 2 = u32At cfg.inBs 2) (hHdr3 : u32At outBs 3 = live)
    (hHdr4 : u32At outBs 4 = s.nc) (hHdr5 : u32At outBs 5 = (remap.getD outRoot 0#64).toNat)
    (hVars : ∀ k < 2 * u32At cfg.inBs 2, u32At outBs (8 + k) = u32At cfg.inBs (8 + k))
    (hNodes : ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD i 0#64).toNat
      let op := ndW s.outNd (5 * i)
      let w := ndW s.outNd (5 * i + 1)
      let ra := remapArg remap op (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
      u32At outBs db = op ∧ u32At outBs (db + 1) = w ∧
      u32At outBs (db + 2) = ra.1 ∧ u32At outBs (db + 3) = ra.2.1 ∧ u32At outBs (db + 4) = ra.2.2) :
    ValidBVP1 outBs := by
  have hRootRemapLt : (remap.getD outRoot 0#64).toNat < live :=
    hRemap.ltLive outRoot hRootLt hRootReach
  have hLivePos : 0 < live := by omega
  have hAtoms : countAtoms outBs (u32At outBs 2) ≠ 0 := by
    rw [hHdr2, countAtoms_congr _ hVars]; exact hCfg.inValid.atoms_ok
  have hRootBool :
      opEq ≤ u32At outBs (nodesOff (u32At outBs 2) (u32At outBs 4) + 5 * u32At outBs 5) := by
    rw [hHdr2, hHdr4, hHdr5, (hNodes outRoot hRootLt hRootReach).1]
    exact (outDag_bool_info hInv hRootLt hRootGet).1
  refine ⟨by omega, by omega, hHdr0, hHdr1, by rw [hHdr3]; exact hLivePos,
    by rw [hHdr3, hHdr5]; exact hRootRemapLt, by rw [hHdr2, hHdr3, hHdr4]; omega,
    hAtoms, ?_, hRootBool⟩
  intro t ht
  rw [hHdr3] at ht
  obtain ⟨i, hi, hri, hti⟩ := hRemap.surj t ht
  have hWf := hInv.nodeWf i hi
  have hCl := hClosed i (Nat.zero_le _) hi hri
  have hNi := hNodes i hi hri
  rw [hti] at hNi
  obtain ⟨hop_e, hw_e, ha_e, hb_e, hc_e⟩ := hNi
  rw [hHdr2, hHdr4]
  unfold validNodeAt; dsimp only
  rw [hop_e, hw_e, ha_e, hb_e, hc_e]
  have hop_lt := hWf.1
  have hChildEq : ∀ c < i, reach.getD c 0#64 ≠ 0#64 →
      (remap.getD c 0#64).toNat < t ∧
      u32At outBs (nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD c 0#64).toNat) =
        ndW s.outNd (5 * c) ∧
      u32At outBs (nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD c 0#64).toNat + 1) =
        ndW s.outNd (5 * c + 1) := by
    intro c hc hrc
    have hlt := hRemap.strictMono c i hc hi hrc hri
    rw [hti] at hlt
    have hNc := hNodes c (Nat.lt_trans hc hi) hrc
    exact ⟨hlt, hNc.1, hNc.2.1⟩
  have hnotge : ¬ (ndW s.outNd (5 * i) ≥ 32) := by omega
  simp only [hnotge, ↓reduceIte]
  have hopCases : ndW s.outNd (5 * i) = 0 ∨ ndW s.outNd (5 * i) = 1 ∨
      ndW s.outNd (5 * i) = 2 ∨ (3 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 9) ∨
      (10 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 16) ∨
      ndW s.outNd (5 * i) = 17 ∨ ndW s.outNd (5 * i) = 18 ∨
      (19 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 21) ∨
      (22 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 23) ∨
      ndW s.outNd (5 * i) = 24 ∨ ndW s.outNd (5 * i) = 25 ∨
      ndW s.outNd (5 * i) = 26 ∨
      (27 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 30) ∨
      ndW s.outNd (5 * i) = 31 := by omega
  rcases hopCases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- opVar = 0
    have ⟨h1, h2⟩ := hWf.2.1 h
    have hv := hVars (2 * ndW s.outNd (5 * i + 2) + 1) (by omega)
    rw [h, remapArg_zero _ 0 _ _ _ (.inl rfl)]
    unfold opVar; simp only [beq_self_eq_true, ↓reduceIte]
    have hnotg : ¬ (ndW s.outNd (5 * i + 2) ≥ u32At cfg.inBs 2) := by omega
    simp only [hnotg, ↓reduceIte, beq_iff_eq]
    rw [show 8 + 2 * ndW s.outNd (5 * i + 2) + 1 = 8 + (2 * ndW s.outNd (5 * i + 2) + 1) by omega,
      hv, show 8 + (2 * ndW s.outNd (5 * i + 2) + 1) = 8 + 2 * ndW s.outNd (5 * i + 2) + 1 by omega]
    exact h2
  · -- opConst = 1
    have hc := hWf.2.2.1 h
    rw [h, remapArg_zero _ 1 _ _ _ (.inr (.inl rfl))]
    simp only [opVar, opConst, show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true,
      ↓reduceIte]
    by_cases hpos : (ndW s.outNd (5 * i + 1) + 31) / 32 > 0
    · simp only [hpos, ↓reduceIte, decide_eq_true_eq]; exact hc hpos
    · simp only [hpos, ↓reduceIte]
  · -- opExtract = 2
    have ⟨hb_lt, htb⟩ := hWf.2.2.2.1 h
    have hrb := hCl.1 h
    obtain ⟨hlt, hopb, _⟩ := hChildEq _ hb_lt hrb
    rw [h, remapArg_extract]
    simp only [opVar, opConst, opExtract, opEq] at htb ⊢
    have hlt' : ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) := by omega
    grind
  · -- opAnd..opUmod (3..9)
    have ⟨ha_lt, hb_lt, hta, htb, hwa, hwb⟩ := hWf.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inl h)
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inl h)]
    simp only [opVar, opConst, opExtract, opUmod, opEq] at hta htb ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    simp only [h0, h1, h2, h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hwa', hwb', hta, htb, hwa, hwb,
      and_self, decide_true]
  · -- opNot..opCpop (10..16)
    have ⟨ha_lt, hta, hwa⟩ := hWf.2.2.2.2.2.1 h
    have hra := hCl.2.2.1 (.inl h)
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    rw [remapArg_un _ _ _ _ _ (.inl h)]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opEq] at hta ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    have hn1 : ¬ (ndW s.outNd (5 * i) ≤ 9) := by omega
    simp only [h0, h1, h2, hn1, h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      hopa, hwa', hta, hwa, and_self, decide_true]; try grind
  · -- opAppend = 17
    have ⟨ha_lt, hb_lt, hta, htb, hsum⟩ := hWf.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inl h))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [h, remapArg_bin _ 17 _ _ _ (.inr (.inl rfl))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opEq] at hta htb ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    have hb' : ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) := by omega
    grind
  · -- opReplicate = 18
    have ⟨ha_lt, hta, hmul⟩ := hWf.2.2.2.2.2.2.2.1 h
    have hra := hCl.2.2.1 (.inr (.inl h))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    rw [h, remapArg_un _ 18 _ _ _ (.inr (.inl rfl))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate, opEq] at hta ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    grind
  · -- opShl..opAshr (19..21)
    have ⟨ha_lt, hb_lt, hta, htb, hwa⟩ := hWf.2.2.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by unfold opShl opUlt at *; omega))))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inl (by omega))))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opEq] at hta htb ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    have h17 : ¬ (ndW s.outNd (5 * i) == 17) = true := by simp; omega
    have h18 : ¬ (ndW s.outNd (5 * i) == 18) = true := by simp; omega
    simp only [h0, h1, h2, h17, h18,
      show ¬ (ndW s.outNd (5 * i) ≤ 9) by omega, show ¬ (ndW s.outNd (5 * i) ≤ 16) by omega,
      h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hwa', hta, htb, hwa,
      and_self, decide_true]
  · -- opEq..opUlt (22..23)
    have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hb_lt, hta, htb, hweq⟩ := hWf.2.2.2.2.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by unfold opShl opUlt at *; omega))))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inl (by omega))))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opEq] at hta htb ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    have h17 : ¬ (ndW s.outNd (5 * i) == 17) = true := by simp; omega
    have h18 : ¬ (ndW s.outNd (5 * i) == 18) = true := by simp; omega
    simp only [h0, h1, h2, h17, h18, hw1,
      show ¬ (ndW s.outNd (5 * i) ≤ 9) by omega, show ¬ (ndW s.outNd (5 * i) ≤ 16) by omega,
      show ¬ (ndW s.outNd (5 * i) ≤ 21) by omega, ne_eq, not_true_eq_false, h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hwa', hwb', hta, htb, hweq,
      and_self, decide_true]
  · -- opGetLsbD = 24
    have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hta⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.1 h
    have hra := hCl.2.2.1 (.inr (.inr (.inl h)))
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    rw [h, remapArg_un _ 24 _ _ _ (.inr (.inr (.inl rfl)))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opEq] at hta ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    grind
  · -- opBConst = 25
    have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ha2 := hWf.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    rw [h, remapArg_zero _ 25 _ _ _ (.inr (.inr rfl))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opBConst]
    grind
  · -- opBNot = 26
    have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hta⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    have hra := hCl.2.2.1 (.inr (.inr (.inr h)))
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    rw [h, remapArg_un _ 26 _ _ _ (.inr (.inr (.inr rfl)))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opBConst, opBNot, opEq] at hta ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    grind
  · -- opGateAnd..opGateOr (27..30)
    have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hb_lt, hta, htb⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inr h)))
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inr h)))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opBConst, opBNot, opGateOr, opEq] at hta htb ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    have h17 : ¬ (ndW s.outNd (5 * i) == 17) = true := by simp; omega
    have h18 : ¬ (ndW s.outNd (5 * i) == 18) = true := by simp; omega
    have h24 : ¬ (ndW s.outNd (5 * i) == 24) = true := by simp; omega
    have h25 : ¬ (ndW s.outNd (5 * i) == 25) = true := by simp; omega
    have h26 : ¬ (ndW s.outNd (5 * i) == 26) = true := by simp; omega
    simp only [h0, h1, h2, h17, h18, h24, h25, h26, hw1,
      show ¬ (ndW s.outNd (5 * i) ≤ 9) by omega, show ¬ (ndW s.outNd (5 * i) ≤ 16) by omega,
      show ¬ (ndW s.outNd (5 * i) ≤ 21) by omega, show ¬ (ndW s.outNd (5 * i) ≤ 23) by omega,
      ne_eq, not_true_eq_false, h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hta, htb, and_self, decide_true]
  · -- opIte = 31
    have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hb_lt, hc_lt, hta, htb, htc⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
    have ⟨hra, hrb, hrc⟩ := hCl.2.2.2 h
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    obtain ⟨hltc, hopc, _⟩ := hChildEq _ hc_lt hrc
    rw [h, remapArg_ite]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opBConst, opBNot, opGateOr, opEq] at hta htb htc ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    have hb' : ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) := by omega
    have hc' : ¬ ((remap.getD (ndW s.outNd (5 * i + 4)) 0#64).toNat ≥ t) := by omega
    grind

/-- Strong induction showing every reachable DAG node decodes identically after DCE remapping. -/
private theorem dce_parse_equiv {cfg : RwCfg} {s : RwState}
    {reach remap : List (BitVec 64)} {live : Nat} {outBs : List UInt8}
    {outVars : BinTree VarEntry} {outCw : BinTree Nat} {outNodes : BinTree ProgNode}
    {outProg : BVLogicalExpr}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s)
    (hClosed : ReachClosed s reach 0)
    (hRemap : RemapInv reach remap s.nn live)
    (hParsed : ParsedBVP1 outBs outVars outCw outNodes outProg)
    (hHdr2 : u32At outBs 2 = u32At cfg.inBs 2) (hHdr3 : u32At outBs 3 = live)
    (hHdr4 : u32At outBs 4 = s.nc)
    (hVars : ∀ k < 2 * u32At cfg.inBs 2, u32At outBs (8 + k) = u32At cfg.inBs (8 + k))
    (hCws : ∀ k < s.nc,
      u32At outBs (cwordsOff (u32At cfg.inBs 2) + k) = (s.outCw.getD k 0#32).toNat)
    (hNodes : ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD i 0#64).toNat
      let op := ndW s.outNd (5 * i)
      let w := ndW s.outNd (5 * i + 1)
      let ra := remapArg remap op (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
      u32At outBs db = op ∧ u32At outBs (db + 1) = w ∧
      u32At outBs (db + 2) = ra.1 ∧ u32At outBs (db + 3) = ra.2.1 ∧ u32At outBs (db + 4) = ra.2.2) :
    ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      outNodes.get? (remap.getD i 0#64).toNat = s.ndMap.get? i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hri
    have ht_lt : (remap.getD i 0#64).toNat < u32At outBs 3 := by
      rw [hHdr3]; exact hRemap.ltLive i hi hri
    obtain ⟨ndOut, hndOut, hdecOut, _, _⟩ := hParsed.nodes_step _ ht_lt
    obtain ⟨ndS, hndS, hdecS, _, _⟩ := hInv.nodeDec i hi
    have hWf := hInv.nodeWf i hi
    have hCl := hClosed i (Nat.zero_le _) hi hri
    have ⟨hop_e, hw_e, ha_e, hb_e, hc_e⟩ := hNodes i hi hri
    rw [hHdr2, hHdr4, hop_e, hw_e, ha_e, hb_e, hc_e] at hdecOut
    rw [hndOut, hndS]
    suffices hEq : some ndOut = some ndS by exact hEq
    rw [← hdecOut, ← hdecS]
    have hop_lt := hWf.1
    have hC : ∀ c < i, reach.getD c 0#64 ≠ 0#64 →
        outNodes.get? (remap.getD c 0#64).toNat = s.ndMap.get? c := fun c hc hrc =>
      ih c hc (Nat.lt_trans hc hi) hrc
    have h32 : ndW s.outNd (5 * i) = 0 ∨ ndW s.outNd (5 * i) = 1 ∨ ndW s.outNd (5 * i) = 2 ∨
        ndW s.outNd (5 * i) = 3 ∨ ndW s.outNd (5 * i) = 4 ∨ ndW s.outNd (5 * i) = 5 ∨
        ndW s.outNd (5 * i) = 6 ∨ ndW s.outNd (5 * i) = 7 ∨ ndW s.outNd (5 * i) = 8 ∨
        ndW s.outNd (5 * i) = 9 ∨ ndW s.outNd (5 * i) = 10 ∨ ndW s.outNd (5 * i) = 11 ∨
        ndW s.outNd (5 * i) = 12 ∨ ndW s.outNd (5 * i) = 13 ∨ ndW s.outNd (5 * i) = 14 ∨
        ndW s.outNd (5 * i) = 15 ∨ ndW s.outNd (5 * i) = 16 ∨ ndW s.outNd (5 * i) = 17 ∨
        ndW s.outNd (5 * i) = 18 ∨ ndW s.outNd (5 * i) = 19 ∨ ndW s.outNd (5 * i) = 20 ∨
        ndW s.outNd (5 * i) = 21 ∨ ndW s.outNd (5 * i) = 22 ∨ ndW s.outNd (5 * i) = 23 ∨
        ndW s.outNd (5 * i) = 24 ∨ ndW s.outNd (5 * i) = 25 ∨ ndW s.outNd (5 * i) = 26 ∨
        ndW s.outNd (5 * i) = 27 ∨ ndW s.outNd (5 * i) = 28 ∨ ndW s.outNd (5 * i) = 29 ∨
        ndW s.outNd (5 * i) = 30 ∨ ndW s.outNd (5 * i) = 31 := by omega
    rcases h32 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · -- 0: VAR
      have ⟨ha_lt, _⟩ := hWf.2.1 h
      rw [h, remapArg_zero _ 0 _ _ _ (.inl rfl), decodeNode_0, decodeNode_0]
      have hv1 := hParsed.vars_get (ndW s.outNd (5 * i + 2)) (by rw [hHdr2]; exact ha_lt)
      have hv2 := hCfg.varsGet (ndW s.outNd (5 * i + 2)) ha_lt
      have he1 := hVars (2 * ndW s.outNd (5 * i + 2)) (by omega)
      have he2 := hVars (2 * ndW s.outNd (5 * i + 2) + 1) (by omega)
      rw [show 8 + 2 * ndW s.outNd (5 * i + 2) + 1 =
        8 + (2 * ndW s.outNd (5 * i + 2) + 1) by omega] at hv1
      rw [he1, he2] at hv1
      rw [show 8 + (2 * ndW s.outNd (5 * i + 2) + 1) =
        8 + 2 * ndW s.outNd (5 * i + 2) + 1 by omega] at hv1
      rw [hv1, hv2]
    · -- 1: CONST
      have hcw := hWf.2.2.1 h
      rw [h, remapArg_zero _ 1 _ _ _ (.inr (.inl rfl)), decodeNode_1, decodeNode_1]
      have hcg : readConstNatAux outCw (ndW s.outNd (5 * i + 2))
            ((ndW s.outNd (5 * i + 1) + 31) / 32) 0 =
          readConstNatAux s.cwMap (ndW s.outNd (5 * i + 2))
            ((ndW s.outNd (5 * i + 1) + 31) / 32) 0 := by
        apply readConstNatAux_congr_4b; intro k hk
        have ⟨h1, h2⟩ := hcw (by omega)
        rw [hParsed.cwords_get (ndW s.outNd (5 * i + 2) + k) (by rw [hHdr4]; omega),
          hHdr2, hCws _ (by omega), hInv.cwGet _ (by omega)]
      rw [hcg]
    · -- 2: EXTRACT
      have ⟨hb_lt, _⟩ := hWf.2.2.2.1 h
      rw [h, remapArg_extract, decodeNode_2, decodeNode_2, hC _ hb_lt (hCl.1 h)]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 3 _ _ _ (.inl (by decide)), decodeNode_3, decodeNode_3]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 4 _ _ _ (.inl (by decide)), decodeNode_4, decodeNode_4]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 5 _ _ _ (.inl (by decide)), decodeNode_5, decodeNode_5]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 6 _ _ _ (.inl (by decide)), decodeNode_6, decodeNode_6]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 7 _ _ _ (.inl (by decide)), decodeNode_7, decodeNode_7]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 8 _ _ _ (.inl (by decide)), decodeNode_8, decodeNode_8]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 9 _ _ _ (.inl (by decide)), decodeNode_9, decodeNode_9]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 10 _ _ _ (.inl (by decide)), decodeNode_10, decodeNode_10]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 11 _ _ _ (.inl (by decide)), decodeNode_11, decodeNode_11]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 12 _ _ _ (.inl (by decide)), decodeNode_12, decodeNode_12]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 13 _ _ _ (.inl (by decide)), decodeNode_13, decodeNode_13]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 14 _ _ _ (.inl (by decide)), decodeNode_14, decodeNode_14]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 15 _ _ _ (.inl (by decide)), decodeNode_15, decodeNode_15]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 16 _ _ _ (.inl (by decide)), decodeNode_16, decodeNode_16]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · -- 17: APPEND
      have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.1 h
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inl h))
      rw [h, remapArg_bin _ 17 _ _ _ (.inr (.inl rfl)), decodeNode_17, decodeNode_17,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · -- 18: REPLICATE
      have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.2.2.1 h
      have hra := hCl.2.2.1 (.inr (.inl h))
      rw [h, remapArg_un _ 18 _ _ _ (.inr (.inl rfl)), decodeNode_18, decodeNode_18, hC _ ha_lt hra]
    · -- 19: SHL
      have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 19 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_19, decodeNode_19,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · -- 20: USHR
      have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 20 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_20, decodeNode_20,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · -- 21: ASHR
      have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 21 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_21, decodeNode_21,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · -- 22: EQ
      have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 22 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_22, decodeNode_22]
      unfold mkPredBin; rw [hC _ ha_lt hra, hC _ hb_lt hrb]
    · -- 23: ULT
      have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 23 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_23, decodeNode_23]
      unfold mkPredBin; rw [hC _ ha_lt hra, hC _ hb_lt hrb]
    · -- 24: GETLSBD
      have ⟨ha_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.1 h
      have hra := hCl.2.2.1 (.inr (.inr (.inl h)))
      rw [h, remapArg_un _ 24 _ _ _ (.inr (.inr (.inl rfl))), decodeNode_24, decodeNode_24,
        hC _ ha_lt hra]
    · -- 25: BCONST
      rw [h, remapArg_zero _ 25 _ _ _ (.inr (.inr rfl)), decodeNode_25, decodeNode_25]
    · -- 26: BNOT
      have ⟨ha_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      have hra := hCl.2.2.1 (.inr (.inr (.inr h)))
      rw [h, remapArg_un _ 26 _ _ _ (.inr (.inr (.inr rfl))), decodeNode_26, decodeNode_26,
        hC _ ha_lt hra]
    · have ⟨ha, hb, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr (by rw [h]; decide))))
      rw [h, remapArg_bin _ 27 _ _ _ (.inr (.inr (.inr (by decide)))), decodeNode_27, decodeNode_27]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr (by rw [h]; decide))))
      rw [h, remapArg_bin _ 28 _ _ _ (.inr (.inr (.inr (by decide)))), decodeNode_28, decodeNode_28]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr (by rw [h]; decide))))
      rw [h, remapArg_bin _ 29 _ _ _ (.inr (.inr (.inr (by decide)))), decodeNode_29, decodeNode_29]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr (by rw [h]; decide))))
      rw [h, remapArg_bin _ 30 _ _ _ (.inr (.inr (.inr (by decide)))), decodeNode_30, decodeNode_30]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · -- 31: ITE
      have ⟨ha_lt, hb_lt, hc_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
      have ⟨hra, hrb, hrc⟩ := hCl.2.2.2 h
      rw [h, remapArg_ite, decodeNode_31, decodeNode_31,
        hC _ ha_lt hra, hC _ hb_lt hrb, hC _ hc_lt hrc]

private theorem reachClosed_mono {s : RwState} {reach reach' : List (BitVec 64)} {lo : Nat}
    (hCl : ReachClosed s reach lo)
    (hMono : ∀ k, reach.getD k 0#64 ≠ 0#64 → reach'.getD k 0#64 ≠ 0#64)
    (hAgree : ∀ k, lo ≤ k → k < s.nn → reach'.getD k 0#64 = reach.getD k 0#64) :
    ReachClosed s reach' lo := fun j hlo hj hr' => by
  rw [hAgree j hlo hj] at hr'
  have ⟨h1, h2, h3, h4⟩ := hCl j hlo hj hr'
  exact ⟨fun h => hMono _ (h1 h),
    fun h => ⟨hMono _ (h2 h).1, hMono _ (h2 h).2⟩,
    fun h => hMono _ (h3 h),
    fun h => ⟨hMono _ (h4 h).1, hMono _ (h4 h).2.1, hMono _ (h4 h).2.2⟩⟩

/-! ## 2. WP Proof for `rw_dce_pack` -/

private structure DcePackCtx (cfg : RwCfg) (s : RwState) (eRoot : BVLogicalExpr)
    (outPtr : BitVec 64) (outBs : List UInt8) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hQ : ∀ (ret : BitVec 64) (ok0' ok1' : List (BitVec 64)) (outBs' : List UInt8) (mem' : Mem 64),
    ok0'.length = cfg.ndCap → ok1'.length = cfg.ndCap → outBs'.length = outBs.length →
    (RwMem cfg { s with ok0 := ok0', ok1 := ok1' } ⋆ bytes cfg.inPtr cfg.inBs ⋆
      bytes outPtr outBs' ⋆ R) mem' →
    (ret ≠ 0#64 → ret.toNat ≤ outBs'.length ∧
      ∃ outProg : BVLogicalExpr,
        BVProg.parse (outBs'.take ret.toNat) = some outProg ∧
        ∀ env, outProg.eval env = eRoot.eval env) →
    Q (ret, ()) mem'

private theorem idx64_mul8 {cap : Nat} (hcap : cap < 0x0FFFFFFF) {x : BitVec 64}
    (hx : x.toNat < cap) :
    (x * 8#64).toNat / 8 = x.toNat ∧ (x * 8#64).toNat % 8 = 0 := by
  have h8 : (8#64).toNat = 8 := rfl
  rw [BitVec.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]; omega

private theorem idx64_mul5_4 {cap : Nat} (hcap : cap < 0x0FFFFFFF) {x : BitVec 64}
    (hx : x.toNat < cap) :
    (x * 5#64 * 4#64).toNat / 4 = 5 * x.toNat ∧
    (x * 5#64 * 4#64).toNat % 4 = 0 ∧
    ((x * 5#64 + 1#64) * 4#64).toNat / 4 = 5 * x.toNat + 1 ∧
    ((x * 5#64 + 1#64) * 4#64).toNat % 4 = 0 ∧
    ((x * 5#64 + 2#64) * 4#64).toNat / 4 = 5 * x.toNat + 2 ∧
    ((x * 5#64 + 2#64) * 4#64).toNat % 4 = 0 ∧
    ((x * 5#64 + 3#64) * 4#64).toNat / 4 = 5 * x.toNat + 3 ∧
    ((x * 5#64 + 3#64) * 4#64).toNat % 4 = 0 ∧
    ((x * 5#64 + 4#64) * 4#64).toNat / 4 = 5 * x.toNat + 4 ∧
    ((x * 5#64 + 4#64) * 4#64).toNat % 4 = 0 := by
  have h5 : (5#64).toNat = 5 := rfl
  have h4 : (4#64).toNat = 4 := rfl
  have hm5 : (x * 5#64).toNat = 5 * x.toNat := by
    rw [BitVec.toNat_mul, h5, Nat.mod_eq_of_lt (by omega)]; omega
  have ha : ∀ d < 5, ((x * 5#64 + BitVec.ofNat 64 d) * 4#64).toNat / 4 = 5 * x.toNat + d ∧
      ((x * 5#64 + BitVec.ofNat 64 d) * 4#64).toNat % 4 = 0 := by
    intro d hd
    have hsum : (x * 5#64 + BitVec.ofNat 64 d).toNat = 5 * x.toNat + d := by
      rw [BitVec.toNat_add, hm5, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, hsum, h4, Nat.mod_eq_of_lt (by omega)]; omega
  have h0 : (x * 5#64 * 4#64).toNat / 4 = 5 * x.toNat ∧ (x * 5#64 * 4#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_mul, hm5, h4, Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨h0.1, h0.2, (ha 1 (by omega)).1, (ha 1 (by omega)).2,
    (ha 2 (by omega)).1, (ha 2 (by omega)).2,
    (ha 3 (by omega)).1, (ha 3 (by omega)).2,
    (ha 4 (by omega)).1, (ha 4 (by omega)).2⟩



/-! ## 3. Factored `wp` Control-Flow & Phase Helpers for `rw_dce_pack` -/

private theorem wp_fwd_group {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J : Cont ts} {fwd : Tup Val ts → Expr Val Cont rs}
    {body : Tup Cont [ts] → Expr Val Cont rs}
    (hfwd : ∀ xs m', J xs m' → wp Γ Q X (fwd xs) m')
    (h : ∀ J' : Cont ts, (∀ xs m', J xs m' → J' xs m') → wp Γ Q X (body (J', ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => Blocks.cons fwd Blocks.nil) body) m :=
  wp_join_group (fun xs m' => J xs m') (fun _ xs m' hJ => hfwd xs m' hJ) h

private theorem wp_or_range {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {Jtrue : Cont []} {op32 : BitVec 32} (lo hi : Int) {h1 h2 : Ty.bool = (Ty.bits 32).mask}
    {rest : Expr Val Cont rs}
    (hLo : 0 ≤ lo ∧ lo < 2 ^ 32) (hHi : 0 ≤ hi ∧ hi < 2 ^ 32)
    (hTrue : lo.toNat ≤ op32.toNat ∧ op32.toNat ≤ hi.toNat → Jtrue () m)
    (hFalse : ¬(lo.toNat ≤ op32.toNat ∧ op32.toNat ≤ hi.toNat) → wp Γ Q X rest m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => rest) Blocks.nil) fun Js =>
      Expr.let_ { code := .cmp .uge i32 .bool h1, args := (.var op32, .imm lo, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { code := .cmp .ule i32 .bool h2, args := (.var op32, .imm hi, ()) } fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Jtrue ()) (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ())) m := by
  refine wp_join_group (fun _ m' => m' = m ∧ ¬(lo.toNat ≤ op32.toNat ∧ op32.toNat ≤ hi.toNat))
    (fun _ _ _ ⟨rfl, hf⟩ => hFalse hf) fun _Jf _hJf => ?_
  have hloN : (IntCast.intCast lo : BitVec 32).toNat = lo.toNat := by
    change (BitVec.ofInt 32 lo).toNat = _; rw [BitVec.toNat_ofInt]; omega
  have hhiN : (IntCast.intCast hi : BitVec 32).toNat = hi.toNat := by
    change (BitVec.ofInt 32 hi).toNat = _; rw [BitVec.toNat_ofInt]; omega
  sym =>
    fsteps_nogrp
    · ftactic => exact ⟨by omega, by omega⟩
    · ftactic => exact ⟨rfl, by omega⟩
    · ftactic => exact ⟨rfl, by omega⟩

private theorem wp_dce_op_dispatch {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J : Cont ts} {op32 : BitVec 32}
    {fwd : Cont ts → Tup Val ts → Expr Val Cont rs}
    {eExt : Expr Val Cont rs}
    {eBin eUn eIte eZero : Tup Cont [ts] → Expr Val Cont rs}
    {he1 he2 he3 he4 he5 he6 hu1 hu2 hu3 hu4 hl1 hl2 hl3 hl4 : Ty.bool = (Ty.bits 32).mask}
    (hLt32 : op32.toNat < 32)
    (hfwd : ∀ (K : Cont ts) xs m', K xs m' → wp Γ Q X (fwd K xs) m')
    (hExt : op32.toNat = opExtract → wp Γ Q X eExt m)
    (hBin : ∀ K : Cont ts, (∀ xs m', J xs m' → K xs m') →
      ((opAnd ≤ op32.toNat ∧ op32.toNat ≤ opUmod) ∨ op32.toNat = opAppend ∨
       (opShl ≤ op32.toNat ∧ op32.toNat ≤ opUlt) ∨
       (opGateAnd ≤ op32.toNat ∧ op32.toNat ≤ opGateOr)) →
      wp Γ Q X (eBin (K, ())) m)
    (hUn : ∀ K : Cont ts, (∀ xs m', J xs m' → K xs m') →
      ((opNot ≤ op32.toNat ∧ op32.toNat ≤ opCpop) ∨ op32.toNat = opReplicate ∨
       op32.toNat = opGetLsbD ∨ op32.toNat = opBNot) →
      wp Γ Q X (eUn (K, ())) m)
    (hIte : ∀ K : Cont ts, (∀ xs m', J xs m' → K xs m') →
      op32.toNat = opIte → wp Γ Q X (eIte (K, ())) m)
    (hZero : ∀ K : Cont ts, (∀ xs m', J xs m' → K xs m') →
      (op32.toNat = opVar ∨ op32.toNat = opConst ∨ op32.toNat = opBConst) →
      wp Γ Q X (eZero (K, ())) m) :
    wp Γ Q X
      (Expr.let_ { code := .cmp .eq i32 .bool he1, args := (.var op32, .imm 2, ()) } fun p =>
       Expr.jnz (Arg.var p.fst) eExt
        (Expr.group (sig := [ts]) (fun _ => Blocks.cons (fwd J) Blocks.nil) fun Js =>
         Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eBin Js) Blocks.nil) fun Js_1 =>
          Expr.group (sig := [[]])
           (fun _ => Blocks.cons (fun _ =>
             Expr.let_ { code := .cmp .eq i32 .bool he2, args := (.var op32, .imm 17, ()) } fun p =>
             Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ())
              (Expr.group (sig := [[]])
               (fun _ => Blocks.cons (fun _ =>
                 Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ =>
                    Expr.group (sig := [ts])
                      (fun _ => Blocks.cons (fwd Js.fst) Blocks.nil) fun Js =>
                     Expr.group (sig := [[]])
                       (fun _ => Blocks.cons (fun _ => eUn Js) Blocks.nil) fun Js_1 =>
                      Expr.group (sig := [[]])
                       (fun _ => Blocks.cons (fun _ =>
                         Expr.let_ { sig := [i32, i32], code := .cmp .eq i32 .bool he3,
                                     args := (Arg.var op32, Arg.imm 18, ()) } fun p =>
                         Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ())
                          (Expr.let_ { sig := [i32, i32], code := .cmp .eq i32 .bool he4,
                                       args := (Arg.var op32, Arg.imm 24, ()) } fun p =>
                           Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ())
                            (Expr.let_ { sig := [i32, i32], code := .cmp .eq i32 .bool he5,
                                         args := (Arg.var op32, Arg.imm 26, ()) } fun p =>
                             Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ())
                              (Expr.group (sig := [ts])
                                 (fun _ => Blocks.cons (fwd Js.fst) Blocks.nil) fun Js =>
                               Expr.let_ { sig := [i32, i32], code := .cmp .eq i32 .bool he6,
                                           args := (Arg.var op32, Arg.imm 31, ()) } fun p =>
                               Expr.jnz (Arg.var p.fst)
                                 (eIte Js) (eZero Js))))) Blocks.nil) fun Js =>
                       Expr.let_ { sig := [i32, i32], code := .cmp .uge i32 .bool hu4,
                                   args := (Arg.var op32, Arg.imm 10, ()) } fun p =>
                       Expr.jnz (Arg.var p.fst)
                        (Expr.let_ { sig := [i32, i32], code := .cmp .ule i32 .bool hl4,
                                     args := (Arg.var op32, Arg.imm 16, ()) } fun p =>
                         Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ()) (Expr.jump Js.fst ()))
                        (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                  Expr.let_ { sig := [i32, i32], code := .cmp .uge i32 .bool hu3,
                              args := (Arg.var op32, Arg.imm 27, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst)
                   (Expr.let_ { sig := [i32, i32], code := .cmp .ule i32 .bool hl3,
                                args := (Arg.var op32, Arg.imm 30, ()) } fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ()) (Expr.jump Js.fst ()))
                   (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
               Expr.let_ { sig := [i32, i32], code := .cmp .uge i32 .bool hu2,
                           args := (Arg.var op32, Arg.imm 19, ()) } fun p =>
               Expr.jnz (Arg.var p.fst)
                (Expr.let_ { sig := [i32, i32], code := .cmp .ule i32 .bool hl2,
                             args := (Arg.var op32, Arg.imm 23, ()) } fun p =>
                 Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ()) (Expr.jump Js.fst ()))
                (Expr.jump Js.fst ()))) Blocks.nil) fun Js =>
           Expr.let_ { code := .cmp .uge i32 .bool hu1, args := (.var op32, .imm 3, ()) } fun p =>
           Expr.jnz (Arg.var p.fst)
            (Expr.let_ { code := .cmp .ule i32 .bool hl1, args := (.var op32, .imm 9, ()) } fun p =>
             Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ()) (Expr.jump Js.fst ()))
            (Expr.jump Js.fst ()))) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact hExt (by rw [hc]; rfl)
    · ftactic =>
        have hn2N : op32.toNat ≠ 2 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
        refine wp_fwd_group (hfwd J) fun J1 hJ1 => ?_
        refine wp_join_state (ts := []) (fun _ : Unit => ())
          (fun _ m' => m' = m ∧
            ((opAnd ≤ op32.toNat ∧ op32.toNat ≤ opUmod) ∨ op32.toNat = opAppend ∨
             (opShl ≤ op32.toNat ∧ op32.toNat ≤ opUlt) ∨
             (opGateAnd ≤ op32.toNat ∧ op32.toNat ≤ opGateOr)))
          (fun _ _ _ ⟨rfl, hb⟩ => hBin J1 hJ1 hb) fun JBin hJBin => ?_
        refine wp_or_range 3 9 (by omega) (by omega)
          (fun h => hJBin () m ⟨rfl, .inl h⟩) fun hn39 => ?_
        sym =>
          fsteps_nogrp
          · ftactic => exact hJBin () m ⟨rfl, .inr (.inl (by rw [hc]; rfl))⟩
          · ftactic =>
              have hn17N : op32.toNat ≠ 17 :=
                fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
              refine wp_or_range 19 23 (by omega) (by omega)
                (fun h => hJBin () m ⟨rfl, .inr (.inr (.inl h))⟩) fun hn1923 => ?_
              refine wp_or_range 27 30 (by omega) (by omega)
                (fun h => hJBin () m ⟨rfl, .inr (.inr (.inr h))⟩) fun hn2730 => ?_
              refine wp_fwd_group (hfwd J1) fun J2 hJ2 => ?_
              refine wp_join_state (ts := []) (fun _ : Unit => ())
                (fun _ m' => m' = m ∧
                  ((opNot ≤ op32.toNat ∧ op32.toNat ≤ opCpop) ∨ op32.toNat = opReplicate ∨
                   op32.toNat = opGetLsbD ∨ op32.toNat = opBNot))
                (fun _ _ _ ⟨rfl, hu⟩ => hUn J2 (fun xs m' h => hJ2 xs m' (hJ1 xs m' h)) hu)
                fun JUn hJUn => ?_
              refine wp_or_range 10 16 (by omega) (by omega)
                (fun h => hJUn () m ⟨rfl, .inl h⟩) fun hn1016 => ?_
              sym =>
                fsteps_nogrp
                · ftactic => exact hJUn () m ⟨rfl, .inr (.inl (by rw [hc]; rfl))⟩
                · ftactic => exact hJUn () m ⟨rfl, .inr (.inr (.inl (by rw [hc]; rfl)))⟩
                · ftactic => exact hJUn () m ⟨rfl, .inr (.inr (.inr (by rw [hc]; rfl)))⟩
                · ftactic =>
                    rename_i hn18 hn24
                    have hn18N : op32.toNat ≠ 18 :=
                      fun h => hn18 (BitVec.eq_of_toNat_eq (by simpa using h))
                    have hn24N : op32.toNat ≠ 24 :=
                      fun h => hn24 (BitVec.eq_of_toNat_eq (by simpa using h))
                    have hn26N : op32.toNat ≠ 26 :=
                      fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
                    refine wp_fwd_group (hfwd J2) fun J3 hJ3 => ?_
                    have hJ3' : ∀ xs m', J xs m' → J3 xs m' :=
                      fun xs m' h => hJ3 xs m' (hJ2 xs m' (hJ1 xs m' h))
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hIte J3 hJ3' (by rw [hc]; rfl)
                      · ftactic =>
                          have hn31N : op32.toNat ≠ 31 :=
                            fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
                          refine hZero J3 hJ3' ?_
                          unfold opVar opConst opBConst opAnd opUmod opAppend opShl opUlt
                            opGateAnd opGateOr opNot opCpop at *
                          omega

private theorem dce_set1_mono (xs : List (BitVec 64)) (idx : Nat) (hidx : idx < xs.length) :
    (∀ k, xs.getD k 0#64 ≠ 0#64 → (xs.set idx 1#64).getD k 0#64 ≠ 0#64) ∧
    (xs.set idx 1#64).getD idx 0#64 ≠ 0#64 ∧
    (∀ k, k ≠ idx → (xs.set idx 1#64).getD k 0#64 = xs.getD k 0#64) := by
  refine ⟨fun k hk => ?_, ?_, fun k hne => ?_⟩
  · by_cases hki : k = idx
    · subst hki; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hidx]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hki),
        ← List.getD_eq_getElem?_getD]; exact hk
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hidx]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne),
      ← List.getD_eq_getElem?_getD]

private theorem dce_reach_step_done {s : RwState} {rch rch' : List (BitVec 64)}
    {r1 r outRoot : Nat} (hr1 : r1 = r - 1) (hr_pos : 0 < r) (hr_le : r ≤ s.nn)
    (hRchRoot : rch.getD outRoot 0#64 ≠ 0#64) (hClosed : ReachClosed s rch r)
    (hMono : ∀ k, rch.getD k 0#64 ≠ 0#64 → rch'.getD k 0#64 ≠ 0#64)
    (hAg : ∀ k, r1 ≤ k → k < s.nn → rch'.getD k 0#64 = rch.getD k 0#64)
    (hAt : rch'.getD r1 0#64 ≠ 0#64 →
      let op := ndW s.outNd (5 * r1)
      let a := ndW s.outNd (5 * r1 + 2)
      let b := ndW s.outNd (5 * r1 + 3)
      let c := ndW s.outNd (5 * r1 + 4)
      (op = opExtract → rch'.getD b 0#64 ≠ 0#64) ∧
      (((opAnd ≤ op ∧ op ≤ opUmod) ∨ op = opAppend ∨
          (opShl ≤ op ∧ op ≤ opUlt) ∨ (opGateAnd ≤ op ∧ op ≤ opGateOr)) →
        rch'.getD a 0#64 ≠ 0#64 ∧ rch'.getD b 0#64 ≠ 0#64) ∧
      (((opNot ≤ op ∧ op ≤ opCpop) ∨ op = opReplicate ∨
          op = opGetLsbD ∨ op = opBNot) →
        rch'.getD a 0#64 ≠ 0#64) ∧
      (op = opIte → rch'.getD a 0#64 ≠ 0#64 ∧
        rch'.getD b 0#64 ≠ 0#64 ∧ rch'.getD c 0#64 ≠ 0#64)) :
    r1 < r ∧ r1 ≤ s.nn ∧ rch'.getD outRoot 0#64 ≠ 0#64 ∧ ReachClosed s rch' r1 := by
  refine ⟨by omega, by omega, hMono _ hRchRoot, fun j hlo hj hrj => ?_⟩
  by_cases hjr : j = r1
  · subst hjr; exact hAt hrj
  · exact reachClosed_mono hClosed hMono
      (fun k _hk1 hk2 => hAg k (by omega) hk2) j (by omega) hj hrj

private theorem dce_bin_children_lt {inBs : List UInt8} {nc idx : Nat} {outNd : List (BitVec 32)}
    (hWf : NodeArgsOk inBs nc idx outNd (ndW outNd (5 * idx)) (ndW outNd (5 * idx + 1))
      (ndW outNd (5 * idx + 2)) (ndW outNd (5 * idx + 3)) (ndW outNd (5 * idx + 4)))
    (h2op : (opAnd ≤ ndW outNd (5 * idx) ∧ ndW outNd (5 * idx) ≤ opUmod) ∨
      ndW outNd (5 * idx) = opAppend ∨
      (opShl ≤ ndW outNd (5 * idx) ∧ ndW outNd (5 * idx) ≤ opUlt) ∨
      (opGateAnd ≤ ndW outNd (5 * idx) ∧ ndW outNd (5 * idx) ≤ opGateOr)) :
    ndW outNd (5 * idx + 2) < idx ∧ ndW outNd (5 * idx + 3) < idx := by
  rcases h2op with h | h | h | h
  · exact ⟨(hWf.2.2.2.2.1 h).1, (hWf.2.2.2.2.1 h).2.1⟩
  · exact ⟨(hWf.2.2.2.2.2.2.1 h).1, (hWf.2.2.2.2.2.2.1 h).2.1⟩
  · by_cases hsh : ndW outNd (5 * idx) ≤ opAshr
    · exact ⟨(hWf.2.2.2.2.2.2.2.2.1 ⟨h.1, hsh⟩).1, (hWf.2.2.2.2.2.2.2.2.1 ⟨h.1, hsh⟩).2.1⟩
    · have hp : opEq ≤ ndW outNd (5 * idx) := by unfold opAshr opEq at *; omega
      exact ⟨(hWf.2.2.2.2.2.2.2.2.2.2.1 ⟨hp, h.2⟩).1,
        (hWf.2.2.2.2.2.2.2.2.2.2.1 ⟨hp, h.2⟩).2.1⟩
  · exact ⟨(hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h).1,
      (hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h).2.1⟩

private theorem dce_un_child_lt {inBs : List UInt8} {nc idx : Nat} {outNd : List (BitVec 32)}
    (hWf : NodeArgsOk inBs nc idx outNd (ndW outNd (5 * idx)) (ndW outNd (5 * idx + 1))
      (ndW outNd (5 * idx + 2)) (ndW outNd (5 * idx + 3)) (ndW outNd (5 * idx + 4)))
    (h1op : (opNot ≤ ndW outNd (5 * idx) ∧ ndW outNd (5 * idx) ≤ opCpop) ∨
      ndW outNd (5 * idx) = opReplicate ∨ ndW outNd (5 * idx) = opGetLsbD ∨
      ndW outNd (5 * idx) = opBNot) :
    ndW outNd (5 * idx + 2) < idx := by
  rcases h1op with h | h | h | h
  · exact (hWf.2.2.2.2.2.1 h).1
  · exact (hWf.2.2.2.2.2.2.2.1 h).1
  · exact (hWf.2.2.2.2.2.2.2.2.2.2.2.1 h).1
  · exact (hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h).1

private theorem dce_remap_step_nz {rch rmp : List (BitVec 64)} {i live : Nat}
    {liveBv : BitVec 64} (hL : liveBv.toNat = live)
    (hInv : RemapInv rch rmp i live) (hri : rch.getD i 0#64 ≠ 0#64) (hi : i < rmp.length) :
    RemapInv rch (rmp.set i liveBv) (i + 1) (live + 1) := by
  refine ⟨by have := hInv.liveLe; omega, ?_, ?_, ?_⟩
  · intro j hj hrj
    by_cases hji : j = i
    · subst hji; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, hL]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
        ← List.getD_eq_getElem?_getD]
      have := hInv.ltLive j (by omega) hrj; omega
  · intro j1 j2 h12 h2k hr1 hr2
    have hne1 : j1 ≠ i := by omega
    have h1eq : (rmp.set i liveBv).getD j1 0#64 = rmp.getD j1 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne1),
        ← List.getD_eq_getElem?_getD]
    rw [h1eq]
    by_cases h2i : j2 = i
    · subst h2i
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, hL]
      exact hInv.ltLive j1 (by omega) hr1
    · have h2eq : (rmp.set i liveBv).getD j2 0#64 = rmp.getD j2 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2i),
          ← List.getD_eq_getElem?_getD]
      rw [h2eq]
      exact hInv.strictMono j1 j2 h12 (by omega) hr1 hr2
  · intro t ht
    by_cases htl : t = live
    · subst htl
      exact ⟨i, by omega, hri,
        by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, hL]⟩
    · obtain ⟨j, hj, hrj, htj⟩ := hInv.surj t (by omega)
      exact ⟨j, by omega, hrj, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm (by omega : j ≠ i)),
          ← List.getD_eq_getElem?_getD]; exact htj⟩

private theorem dce_remap_step_z {rch rmp : List (BitVec 64)} {i live : Nat}
    (hInv : RemapInv rch rmp i live) (hri0 : rch.getD i 0#64 = 0#64) :
    RemapInv rch rmp (i + 1) live := by
  refine ⟨by have := hInv.liveLe; omega, ?_, ?_, ?_⟩
  · intro j hj hrj
    have hne : j ≠ i := fun h => hrj (by rw [h]; exact hri0)
    exact hInv.ltLive j (by omega) hrj
  · intro j1 j2 h12 h2k hr1 hr2
    have hne2 : j2 ≠ i := fun h => hr2 (by rw [h]; exact hri0)
    exact hInv.strictMono j1 j2 h12 (by omega) hr1 hr2
  · intro t ht
    obtain ⟨j, hj, hrj, htj⟩ := hInv.surj t ht
    exact ⟨j, by omega, hrj, htj⟩

private theorem dce_hdr_arith {nv nc live : Nat} {liveBv : BitVec 64}
    (hNvLt : nv < 2 ^ 32) (hNcLt : nc < 0x0FFFFFFF) (hLiveLt : live < 0x0FFFFFFF)
    (hLv : liveBv.toNat = live) :
    (BitVec.ofNat 64 nv <<< (1 : Nat)).toNat = 2 * nv ∧
    (8#64 + (BitVec.ofNat 64 nv <<< (1 : Nat))).toNat = cwordsOff nv ∧
    (8#64 + (BitVec.ofNat 64 nv <<< (1 : Nat)) + BitVec.ofNat 64 nc).toNat = nodesOff nv nc ∧
    (8#64 + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) + BitVec.ofNat 64 nc +
        liveBv * 5#64).toNat =
      8 + 2 * nv + nc + 5 * live ∧
    ((8#64 + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) + BitVec.ofNat 64 nc +
        liveBv * 5#64) <<< (2 : BitVec 64)).toNat =
      4 * (8 + 2 * nv + nc + 5 * live) := by
  have h2nv : (BitVec.ofNat 64 nv <<< (1 : Nat)).toNat = 2 * nv := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : nv < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hcw : (8#64 + (BitVec.ofNat 64 nv <<< (1 : Nat))).toNat = cwordsOff nv := by
    rw [BitVec.toNat_add, h2nv, show (8#64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; rfl
  have hnc : (BitVec.ofNat 64 nc).toNat = nc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnd : (8#64 + (BitVec.ofNat 64 nv <<< (1 : Nat)) + BitVec.ofNat 64 nc).toNat =
      nodesOff nv nc := by
    rw [BitVec.toNat_add, hcw, hnc, Nat.mod_eq_of_lt (by unfold cwordsOff; omega)]; rfl
  have hl5 : (liveBv * 5#64).toNat = 5 * live := by
    rw [BitVec.toNat_mul, hLv, show (5#64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have htw : (8#64 + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) +
      BitVec.ofNat 64 nc + liveBv * 5#64).toNat = 8 + 2 * nv + nc + 5 * live := by
    have hs1 : (BitVec.ofNat 64 nv <<< (1 : BitVec 64)).toNat = 2 * nv := h2nv
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hs1, hnc, hl5,
      show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have htb : ((8#64 + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) +
      BitVec.ofNat 64 nc + liveBv * 5#64) <<< (2 : BitVec 64)).toNat =
      4 * (8 + 2 * nv + nc + 5 * live) := by
    change ((8#64 + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) +
      BitVec.ofNat 64 nc + liveBv * 5#64) <<< (2 : BitVec 64).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, htw, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨h2nv, hcw, hnd, htw, htb⟩

/-! ### Extracted Phase & Step Helpers -/

private theorem wp_dce_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {outPtr : BitVec 64} {outBs : List UInt8} {R : Mem 64 → Prop}
    {nnBv ok0Ptr ok1Ptr : BitVec 64} {hcmp : Ty.bool = (Ty.bits 64).mask}
    {rest : Expr Val Cont [i64]}
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (hNnLe : s.nn ≤ cfg.ndCap)
    (hOk0Len : s.ok0.length = cfg.ndCap) (hOk1Len : s.ok1.length = cfg.ndCap)
    (hNn64 : nnBv.toNat = s.nn)
    (hOk0Ptr : ok0Ptr = cfg.ok0Ptr) (hOk1Ptr : ok1Ptr = cfg.ok1Ptr)
    (hm : (RwMem cfg s ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m)
    (hDone : ∀ (reach remap : List (BitVec 64)) (m1 : Mem 64),
      reach.length = cfg.ndCap → remap.length = cfg.ndCap →
      (RwMem cfg { s with ok0 := reach, ok1 := remap } ⋆
        bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m1 →
      wp Γ Q X rest m1) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p_12 =>
          Expr.let_ { sig := [i64, i64], code := .cmp .ult i64 .bool hcmp,
                      args := (Arg.var p_12.fst, Arg.var nnBv, ()) } fun p_13 =>
          Expr.jnz (Arg.var p_13.fst)
            (Expr.let_ { code := .mul i64, args := (.var p_12.fst, .imm 8, ()) } fun p =>
             Expr.let_ { code := .add i64, args := (.var ok0Ptr, .var p.fst, ()) } fun p =>
             Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
              (Expr.let_ { code := .mul i64, args := (.var p_12.fst, .imm 8, ()) } fun p =>
               Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p.fst, ()) } fun p =>
               Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
                (Expr.let_ { code := .add i64, args := (.var p_12.fst, .imm 1, ()) } fun p =>
                 Expr.jump Js.fst (Arg.var p.fst, ()))))
            rest) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  subst hOk0Ptr; subst hOk1Ptr
  refine wp_while (ts := [i64]) (x0 := 0#64) (fun i : BitVec 64 => (i, ()))
    (fun i m1 => i.toNat ≤ s.nn ∧
      ∃ reach remap : List (BitVec 64),
        reach.length = cfg.ndCap ∧ remap.length = cfg.ndCap ∧
        (RwMem cfg { s with ok0 := reach, ok1 := remap } ⋆
          bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m1)
    (fun i => s.nn - i.toNat) ?_
    (by exact ⟨by simp, s.ok0, s.ok1, hOk0Len, hOk1Len,
          by unfold RwMem rwStWords at hm ⊢; framecalc using hm⟩)
  intro _J1 i m1 ⟨_hi_le, reach, remap, hRLen, hMLen, hm1⟩ _hJ1
  unfold RwMem rwStWords at hm1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hi_lt : i.toNat < s.nn := by rw [← hNn64]; exact hc
        obtain ⟨hd8, hm8⟩ := idx64_mul8 hNdCapLt (by omega : i.toNat < cfg.ndCap)
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨by rw [hi1]; omega, by rw [hi1]; omega,
              reach.set i.toNat 0#64, remap.set i.toNat 0#64,
              by simp [hRLen], by simp [hMLen], ?_⟩
            unfold RwMem rwStWords; framecalc
    · ftactic =>
        exact hDone reach remap m1 hRLen hMLen (by unfold RwMem rwStWords; framecalc using hm1)

private theorem outNd_idx_toNat {outNd : List (BitVec 32)} {off k : Nat}
    (hd : off / 4 = k) (hk : k < outNd.length) :
    (outNd[off / 4]'(by rw [hd]; exact hk)).toNat = ndW outNd k := by
  rw [ndW_of_getElem hk]; simp only [hd]

private theorem wp_dce_set_reach1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch remap : List (BitVec 64)}
    {outPtr : BitVec 64} {outBs : List UInt8} {R : Mem 64 → Prop}
    {ok0Ptr : BitVec 64} {x32 : BitVec 32} {rest : Expr Val Cont [i64]}
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (hRchLen : rch.length = cfg.ndCap)
    (hxCap : x32.toNat < cfg.ndCap) (hOk0Ptr : ok0Ptr = cfg.ok0Ptr)
    (hm : (RwMem cfg { s with ok0 := rch, ok1 := remap } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m)
    (hNext : ∀ (rch' : List (BitVec 64)) (m' : Mem 64),
      rch'.length = cfg.ndCap →
      (∀ k, rch.getD k 0#64 ≠ 0#64 → rch'.getD k 0#64 ≠ 0#64) →
      rch'.getD x32.toNat 0#64 ≠ 0#64 →
      (∀ k, k ≠ x32.toNat → rch'.getD k 0#64 = rch.getD k 0#64) →
      (RwMem cfg { s with ok0 := rch', ok1 := remap } ⋆
        bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m' →
      wp Γ Q X rest m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var x32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok0Ptr, .var p.fst, ()) } fun p =>
       Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) rest) m := by
  subst hOk0Ptr
  unfold RwMem rwStWords at hm
  obtain ⟨_, _, _, _, _, _, _, _, _, hdx8, hmx8⟩ := rw_idx_arith hNdCapLt hxCap
  have hm1 := dce_set1_mono rch x32.toNat (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      exact hNext _ _ (by simp [hRchLen]) hm1.1 hm1.2.1 hm1.2.2
        (by unfold RwMem rwStWords; framecalc)

private def ReachNodeAt (outNd : List (BitVec 32)) (idx : Nat) (rch' : List (BitVec 64)) : Prop :=
  let op := ndW outNd (5 * idx)
  let a := ndW outNd (5 * idx + 2)
  let b := ndW outNd (5 * idx + 3)
  let c := ndW outNd (5 * idx + 4)
  (op = opExtract → rch'.getD b 0#64 ≠ 0#64) ∧
  (((opAnd ≤ op ∧ op ≤ opUmod) ∨ op = opAppend ∨
      (opShl ≤ op ∧ op ≤ opUlt) ∨ (opGateAnd ≤ op ∧ op ≤ opGateOr)) →
    rch'.getD a 0#64 ≠ 0#64 ∧ rch'.getD b 0#64 ≠ 0#64) ∧
  (((opNot ≤ op ∧ op ≤ opCpop) ∨ op = opReplicate ∨
      op = opGetLsbD ∨ op = opBNot) →
    rch'.getD a 0#64 ≠ 0#64) ∧
  (op = opIte → rch'.getD a 0#64 ≠ 0#64 ∧
    rch'.getD b 0#64 ≠ 0#64 ∧ rch'.getD c 0#64 ≠ 0#64)

private theorem reachNodeAt_ext {outNd : List (BitVec 32)} {idx : Nat} {rch' : List (BitVec 64)}
    (hop : ndW outNd (5 * idx) = opExtract)
    (hb : rch'.getD (ndW outNd (5 * idx + 3)) 0#64 ≠ 0#64) :
    ReachNodeAt outNd idx rch' := by
  refine ⟨fun _ => hb, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (simp only [hop, opExtract, opAnd, opUmod, opAppend, opShl, opUlt, opGateAnd, opGateOr,
       opNot, opCpop, opReplicate, opGetLsbD, opBNot, opIte] at h; omega)

private theorem reachNodeAt_bin {outNd : List (BitVec 32)} {idx : Nat} {rch' : List (BitVec 64)}
    (hop : (opAnd ≤ ndW outNd (5 * idx) ∧ ndW outNd (5 * idx) ≤ opUmod) ∨
      ndW outNd (5 * idx) = opAppend ∨
      (opShl ≤ ndW outNd (5 * idx) ∧ ndW outNd (5 * idx) ≤ opUlt) ∨
      (opGateAnd ≤ ndW outNd (5 * idx) ∧ ndW outNd (5 * idx) ≤ opGateOr))
    (ha : rch'.getD (ndW outNd (5 * idx + 2)) 0#64 ≠ 0#64)
    (hb : rch'.getD (ndW outNd (5 * idx + 3)) 0#64 ≠ 0#64) :
    ReachNodeAt outNd idx rch' := by
  refine ⟨fun h => ?_, fun _ => ⟨ha, hb⟩, fun h => ?_, fun h => ?_⟩ <;>
    (simp only [opExtract, opAnd, opUmod, opAppend, opShl, opUlt, opGateAnd, opGateOr,
       opNot, opCpop, opReplicate, opGetLsbD, opBNot, opIte] at hop h; omega)

private theorem reachNodeAt_un {outNd : List (BitVec 32)} {idx : Nat} {rch' : List (BitVec 64)}
    (hop : (opNot ≤ ndW outNd (5 * idx) ∧ ndW outNd (5 * idx) ≤ opCpop) ∨
      ndW outNd (5 * idx) = opReplicate ∨ ndW outNd (5 * idx) = opGetLsbD ∨
      ndW outNd (5 * idx) = opBNot)
    (ha : rch'.getD (ndW outNd (5 * idx + 2)) 0#64 ≠ 0#64) :
    ReachNodeAt outNd idx rch' := by
  refine ⟨fun h => ?_, fun h => ?_, fun _ => ha, fun h => ?_⟩ <;>
    (simp only [opExtract, opAnd, opUmod, opAppend, opShl, opUlt, opGateAnd, opGateOr,
       opNot, opCpop, opReplicate, opGetLsbD, opBNot, opIte] at hop h; omega)

private theorem reachNodeAt_ite {outNd : List (BitVec 32)} {idx : Nat} {rch' : List (BitVec 64)}
    (hop : ndW outNd (5 * idx) = opIte)
    (ha : rch'.getD (ndW outNd (5 * idx + 2)) 0#64 ≠ 0#64)
    (hb : rch'.getD (ndW outNd (5 * idx + 3)) 0#64 ≠ 0#64)
    (hc : rch'.getD (ndW outNd (5 * idx + 4)) 0#64 ≠ 0#64) :
    ReachNodeAt outNd idx rch' := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => ⟨ha, hb, hc⟩⟩ <;>
    (simp only [hop, opExtract, opAnd, opUmod, opAppend, opShl, opUlt, opGateAnd, opGateOr,
       opNot, opCpop, opReplicate, opGetLsbD, opBNot, opIte] at h; omega)

private theorem reachNodeAt_zero {outNd : List (BitVec 32)} {idx : Nat} {rch' : List (BitVec 64)}
    (hop : ndW outNd (5 * idx) = opVar ∨ ndW outNd (5 * idx) = opConst ∨
      ndW outNd (5 * idx) = opBConst) :
    ReachNodeAt outNd idx rch' := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (simp only [opVar, opConst, opBConst, opExtract, opAnd, opUmod, opAppend, opShl, opUlt,
       opGateAnd, opGateOr, opNot, opCpop, opReplicate, opGetLsbD, opBNot, opIte] at hop h;
     omega)

private theorem wp_dce_reach_bin {Γ : Env} {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch remap : List (BitVec 64)}
    {outPtr : BitVec 64} {outBs : List UInt8} {R : Mem 64 → Prop}
    {ok0Ptr : BitVec 64} {a32 b32 : BitVec 32} {idx : Nat} {JB K : Cont []}
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (hNnLe : s.nn ≤ cfg.ndCap)
    (hRchLen : rch.length = cfg.ndCap) (hIdxLt : idx < s.nn)
    (hWf : NodeArgsOk cfg.inBs s.nc idx s.outNd (ndW s.outNd (5 * idx))
      (ndW s.outNd (5 * idx + 1)) (ndW s.outNd (5 * idx + 2))
      (ndW s.outNd (5 * idx + 3)) (ndW s.outNd (5 * idx + 4)))
    (ha_n : a32.toNat = ndW s.outNd (5 * idx + 2))
    (hb_n : b32.toNat = ndW s.outNd (5 * idx + 3))
    (h2op : (opAnd ≤ ndW s.outNd (5 * idx) ∧ ndW s.outNd (5 * idx) ≤ opUmod) ∨
      ndW s.outNd (5 * idx) = opAppend ∨
      (opShl ≤ ndW s.outNd (5 * idx) ∧ ndW s.outNd (5 * idx) ≤ opUlt) ∨
      (opGateAnd ≤ ndW s.outNd (5 * idx) ∧ ndW s.outNd (5 * idx) ≤ opGateOr))
    (hOk0Ptr : ok0Ptr = cfg.ok0Ptr)
    (hm2 : (RwMem cfg { s with ok0 := rch, ok1 := remap } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m2)
    (_hJB : ∀ mB, (∃ rch', rch'.length = cfg.ndCap ∧
      (∀ k, rch.getD k 0#64 ≠ 0#64 → rch'.getD k 0#64 ≠ 0#64) ∧
      (∀ k, idx ≤ k → k < s.nn → rch'.getD k 0#64 = rch.getD k 0#64) ∧
      (rch'.getD idx 0#64 ≠ 0#64 → ReachNodeAt s.outNd idx rch') ∧
      (RwMem cfg { s with ok0 := rch', ok1 := remap } ⋆
        bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) mB) → JB () mB)
    (_hK : ∀ mB, JB () mB → K () mB) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var a32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok0Ptr, .var p.fst, ()) } fun p =>
       Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var b32, ()) } fun p =>
         Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
         Expr.let_ { code := .add i64, args := (.var ok0Ptr, .var p.fst, ()) } fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.jump K ()))) m2 := by
  have h2ab : a32.toNat < idx ∧ b32.toNat < idx := by
    rw [ha_n, hb_n]; exact dce_bin_children_lt hWf h2op
  refine wp_dce_set_reach1 hNdCapLt hRchLen (by omega) hOk0Ptr hm2
    fun r1' m' hL1 hM1 hS1 hN1 hm' =>
      wp_dce_set_reach1 hNdCapLt hL1 (by omega) hOk0Ptr hm'
        fun r2' m'' hL2 hM2 hS2 hN2 hm'' => ?_
  sym => fsteps_nogrp; ftactic =>
  exact ⟨r2', hL2, fun k hk => hM2 k (hM1 k hk),
    fun k hk1 _ => by rw [hN2 k (by omega), hN1 k (by omega)],
    fun _ => reachNodeAt_bin h2op (by rw [← ha_n]; exact hM2 _ hS1) (by rw [← hb_n]; exact hS2),
    hm''⟩

private theorem wp_dce_reach_ite {Γ : Env} {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch remap : List (BitVec 64)}
    {outPtr : BitVec 64} {outBs : List UInt8} {R : Mem 64 → Prop}
    {ok0Ptr : BitVec 64} {a32 b32 c32 : BitVec 32} {idx : Nat} {JB K : Cont []}
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (hNnLe : s.nn ≤ cfg.ndCap)
    (hRchLen : rch.length = cfg.ndCap) (hIdxLt : idx < s.nn)
    (hWf : NodeArgsOk cfg.inBs s.nc idx s.outNd (ndW s.outNd (5 * idx))
      (ndW s.outNd (5 * idx + 1)) (ndW s.outNd (5 * idx + 2))
      (ndW s.outNd (5 * idx + 3)) (ndW s.outNd (5 * idx + 4)))
    (ha_n : a32.toNat = ndW s.outNd (5 * idx + 2))
    (hb_n : b32.toNat = ndW s.outNd (5 * idx + 3))
    (hc_n : c32.toNat = ndW s.outNd (5 * idx + 4))
    (h31 : ndW s.outNd (5 * idx) = opIte)
    (hOk0Ptr : ok0Ptr = cfg.ok0Ptr)
    (hm2 : (RwMem cfg { s with ok0 := rch, ok1 := remap } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m2)
    (_hJB : ∀ mB, (∃ rch', rch'.length = cfg.ndCap ∧
      (∀ k, rch.getD k 0#64 ≠ 0#64 → rch'.getD k 0#64 ≠ 0#64) ∧
      (∀ k, idx ≤ k → k < s.nn → rch'.getD k 0#64 = rch.getD k 0#64) ∧
      (rch'.getD idx 0#64 ≠ 0#64 → ReachNodeAt s.outNd idx rch') ∧
      (RwMem cfg { s with ok0 := rch', ok1 := remap } ⋆
        bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) mB) → JB () mB)
    (_hK : ∀ mB, JB () mB → K () mB) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var a32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok0Ptr, .var p.fst, ()) } fun p =>
       Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var b32, ()) } fun p =>
         Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
         Expr.let_ { code := .add i64, args := (.var ok0Ptr, .var p.fst, ()) } fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
          (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var c32, ()) } fun p =>
           Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
           Expr.let_ { code := .add i64, args := (.var ok0Ptr, .var p.fst, ()) } fun p =>
           Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.jump K ())))) m2 := by
  have hwfI := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h31
  have ha_lt : a32.toNat < idx := by rw [ha_n]; exact hwfI.1
  have hb_lt : b32.toNat < idx := by rw [hb_n]; exact hwfI.2.1
  have hc_lt : c32.toNat < idx := by rw [hc_n]; exact hwfI.2.2.1
  refine wp_dce_set_reach1 hNdCapLt hRchLen (by omega) hOk0Ptr hm2
    fun r1' m' hL1 hM1 hS1 hN1 hm' =>
      wp_dce_set_reach1 hNdCapLt hL1 (by omega) hOk0Ptr hm'
        fun r2' m'' hL2 hM2 hS2 hN2 hm'' =>
          wp_dce_set_reach1 hNdCapLt hL2 (by omega) hOk0Ptr hm''
            fun r3' m''' hL3 hM3 hS3 hN3 hm''' => ?_
  sym => fsteps_nogrp; ftactic =>
  exact ⟨r3', hL3, fun k hk => hM3 k (hM2 k (hM1 k hk)),
    fun k hk1 _ => by rw [hN3 k (by omega), hN2 k (by omega), hN1 k (by omega)],
    fun _ => reachNodeAt_ite h31 (by rw [← ha_n]; exact hM3 _ (hM2 _ hS1))
      (by rw [← hb_n]; exact hM3 _ hS2) (by rw [← hc_n]; exact hS3), hm'''⟩

private theorem wp_dce_remap_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch remap : List (BitVec 64)}
    {outPtr : BitVec 64} {outBs : List UInt8} {R : Mem 64 → Prop}
    {nnBv ok0Ptr ok1Ptr : BitVec 64} {hc1 hc2 : Ty.bool = (Ty.bits 64).mask}
    {afterLoop : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (hNnLe : s.nn ≤ cfg.ndCap)
    (hRchLen : rch.length = cfg.ndCap) (hMLen : remap.length = cfg.ndCap)
    (hNn64 : nnBv.toNat = s.nn)
    (hOk0Ptr : ok0Ptr = cfg.ok0Ptr) (hOk1Ptr : ok1Ptr = cfg.ok1Ptr)
    (hm2 : (RwMem cfg { s with ok0 := rch, ok1 := remap } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m)
    (hDone : ∀ (p19 : Tup Val [i64, i64]) (rmp : List (BitVec 64)) (m3 : Mem 64),
      rmp.length = cfg.ndCap → RemapInv rch rmp s.nn p19.snd.fst.toNat →
      (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
        bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m3 →
      wp Γ Q X (afterLoop p19) m3) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun p_19 =>
          Expr.let_ { sig := [i64, i64], code := .cmp .ult i64 .bool hc1,
                      args := (Arg.var p_19.fst, Arg.var nnBv, ()) } fun p_20 =>
          Expr.jnz (Arg.var p_20.fst)
            (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p =>
                Expr.let_ { code := .add i64, args := (.var p_19.fst, .imm 1, ()) } fun p_21 =>
                Expr.jump Js.fst (Arg.var p_21.fst, Arg.var p.fst, ())) Blocks.nil)
              fun Js_1 =>
                Expr.let_ { code := .mul i64, args := (.var p_19.fst, .imm 8, ()) } fun p =>
                Expr.let_ { code := .add i64, args := (.var ok0Ptr, .var p.fst, ()) } fun p =>
                Expr.load i64 (Arg.var p.fst) fun ld =>
                Expr.let_ { code := .cmp .ne i64 .bool hc2, args := (.var ld, .imm 0, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_ { code := .mul i64, args := (.var p_19.fst, .imm 8, ()) } fun p =>
                   Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p.fst, ()) } fun p =>
                   Expr.store (t := i64) (Arg.var p_19.snd.fst) (Arg.var p.fst)
                    (Expr.let_ { sig := [i64, i64], code := .add i64,
                                 args := (Arg.var p_19.snd.fst, Arg.imm 1, ()) } fun p =>
                     Expr.jump Js_1.fst (Arg.var p.fst, ())))
                  (Expr.jump Js_1.fst (Arg.var p_19.snd.fst, ())))
            (afterLoop p_19)) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ()))) m := by
  subst hOk0Ptr; subst hOk1Ptr
  refine wp_while (ts := [i64, i64]) (x0 := (0#64, 0#64))
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p m3 => p.1.toNat ≤ s.nn ∧
      ∃ rmp : List (BitVec 64), rmp.length = cfg.ndCap ∧
        RemapInv rch rmp p.1.toNat p.2.toNat ∧
        (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
          bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m3)
    (fun p => s.nn - p.1.toNat) ?_
    (by exact ⟨by simp, remap, hMLen,
          ⟨by simp, fun _ h => by simp at h, fun _ _ _ h => by simp at h,
            fun _ h => by simp at h⟩, hm2⟩)
  rintro _J3 ⟨iBv, liveBv⟩ m3 ⟨hi_le3, rmp, hRmpLen, hRmpInv, hm3⟩ hJ3
  dsimp only at hi_le3 hRmpInv ⊢; unfold RwMem rwStWords at hm3
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hi_lt3 : iBv.toNat < s.nn := by rw [← hNn64]; exact hc
        obtain ⟨hi8, hmi8⟩ := idx64_mul8 hNdCapLt (by omega : iBv.toNat < cfg.ndCap)
        have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        refine wp_join_state (ts := [i64]) (fun lv : BitVec 64 => (lv, ()))
          (fun lv mN => ∃ rmp' : List (BitVec 64), rmp'.length = cfg.ndCap ∧
            RemapInv rch rmp' (iBv.toNat + 1) lv.toNat ∧
            (RwMem cfg { s with ok0 := rch, ok1 := rmp' } ⋆
              bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) mN) ?_ ?_
        · intro _JL3 lv mN ⟨rmp', hLen', hInv', hmN'⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ3 (iBv + 1#64, lv) mN ⟨by dsimp only; rw [hi1]; omega,
                by dsimp only; rw [hi1]; omega, rmp', hLen',
                by dsimp only; rw [hi1]; exact hInv', hmN'⟩
        · intro _JL3 _hJL3
          have hi_rch : iBv.toNat < rch.length := by omega
          have hi_rmp : iBv.toNat < rmp.length := by omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hliveLe := hRmpInv.liveLe
                have hri : rch.getD iBv.toNat 0#64 ≠ 0#64 := by
                  have h8' : iBv.toNat * 8 % 18446744073709551616 / 8 = iBv.toNat := by omega
                  have h : rch[iBv.toNat]'hi_rch ≠ 0#64 := by simpa [h8'] using hc
                  rw [← ok_getElem_eq_getD hi_rch]; exact h
                have hlive1 : (liveBv + 1#64).toNat = liveBv.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                refine ⟨rmp.set iBv.toNat liveBv, by simp [hRmpLen], ?_, ?_⟩
                · rw [show (liveBv + 1).toNat = liveBv.toNat + 1 from hlive1]
                  exact dce_remap_step_nz rfl hRmpInv hri hi_rmp
                · unfold RwMem rwStWords; framecalc
            · ftactic =>
                have hri0 : rch.getD iBv.toNat 0#64 = 0#64 := by
                  have h8' : iBv.toNat * 8 % 18446744073709551616 / 8 = iBv.toNat := by omega
                  have h : rch[iBv.toNat]'hi_rch = 0#64 := by simpa [h8'] using hc
                  rw [← ok_getElem_eq_getD hi_rch]; exact h
                exact ⟨rmp, hRmpLen, dce_remap_step_z hRmpInv hri0,
                  by unfold RwMem rwStWords; framecalc using hm3⟩
    · ftactic =>
        have hi_eq3 : iBv.toNat = s.nn := by
          have h : ¬ iBv.toNat < nnBv.toNat := hc
          rw [hNn64] at h; omega
        rw [hi_eq3] at hRmpInv
        exact hDone (iBv, liveBv, ()) rmp m3 hRmpLen hRmpInv
          (by unfold RwMem rwStWords; framecalc using hm3)

private theorem wp_dce_hdr_vars {Γ : Env} {Q : Post [i64]} {X : XPost} {m3 : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch rmp : List (BitVec 64)}
    {outPtr : BitVec 64} {outBs : List UInt8} {R : Mem 64 → Prop}
    {stPtr ok1Ptr nvBv liveBv ncBv : BitVec 64} {outRoot : BitVec 32}
    {hcmp : Ty.bool = (Ty.bits 64).mask} {rest : Expr Val Cont [i64]}
    (hRd : Γ.Has "rw_rd32" rwRd32Spec) (hWr : Γ.Has "rw_wr32" rwWr32Spec)
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (_hCwCapLt : cfg.cwCap < 0x0FFFFFFF)
    (hNnLe : s.nn ≤ cfg.ndCap) (_hNcLe : s.nc ≤ cfg.cwCap)
    (hInTot : cfg.inBs.length =
      4 * (8 + 2 * u32At cfg.inBs 2 + u32At cfg.inBs 4 + 5 * u32At cfg.inBs 3))
    (hInFit : cfg.inBs.length < 2 ^ 60) (hOutFit : outBs.length < 2 ^ 60)
    (hRootLt : outRoot.toNat < s.nn) (hRchRoot : rch.getD outRoot.toNat 0#64 ≠ 0#64)
    (hRmpLen : rmp.length = cfg.ndCap)
    (hRmpInv : RemapInv rch rmp s.nn liveBv.toNat)
    (hTotLe : 4 * (8 + 2 * u32At cfg.inBs 2 + s.nc + 5 * liveBv.toNat) ≤ outBs.length)
    (hStPtr : stPtr = cfg.stPtr) (hOk1Ptr : ok1Ptr = cfg.ok1Ptr)
    (hNvBv : nvBv = BitVec.ofNat 64 (u32At cfg.inBs 2))
    (hNcBv : ncBv = BitVec.ofNat 64 s.nc)
    (hm3 : (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m3)
    (hDone : ∀ (b7 bV : List UInt8) (mV : Mem 64),
      bV.length = outBs.length →
      (u32At b7 0 = bvMagic ∧ u32At b7 1 = bvVersion ∧
        u32At b7 2 = u32At cfg.inBs 2 ∧ u32At b7 3 = liveBv.toNat ∧
        u32At b7 4 = s.nc ∧ u32At b7 5 = (rmp.getD outRoot.toNat 0#64).toNat) →
      (∀ j < 8, u32At bV j = u32At b7 j) →
      (∀ j < 2 * u32At cfg.inBs 2, u32At bV (8 + j) = u32At cfg.inBs (8 + j)) →
      (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
        bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bV ⋆ R) mV →
      wp Γ Q X rest mV) :
    wp Γ Q X
      (Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.imm 0, Arg.imm 827348546, ()) fun _ =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.imm 1, Arg.imm 1, ()) fun _ =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var nvBv, ()) } fun p_39 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.imm 2, Arg.var p_39.fst, ()) fun _ =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var liveBv, ()) } fun p_41 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.imm 3, Arg.var p_41.fst, ()) fun _ =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var ncBv, ()) } fun p_43 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.imm 4, Arg.var p_43.fst, ()) fun _ =>
       Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var outRoot, ()) } fun p_45 =>
       Expr.let_ { code := .mul i64, args := (.var p_45.fst, .imm 8, ()) } fun p_46 =>
       Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p_46.fst, ()) } fun p_47 =>
       Expr.load i64 (Arg.var p_47.fst) fun ld_6 =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var ld_6, ()) } fun p_48 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.imm 5, Arg.var p_48.fst, ()) fun _ =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.imm 6, Arg.imm 0, ()) fun _ =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.imm 7, Arg.imm 0, ()) fun _ =>
       Expr.let_ { code := .mul i64, args := (.imm 0, .imm 8, ()) } fun p_52 =>
       Expr.let_ { code := .add i64, args := (.var stPtr, .var p_52.fst, ()) } fun p_53 =>
       Expr.load i64 (Arg.var p_53.fst) fun ld_7 =>
       Expr.group (sig := [[i64]])
         (fun Js => Blocks.cons (fun p_54 =>
           Expr.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm 1, ()) } fun p_55 =>
           Expr.let_ { code := .shl i64, args := (.var nvBv, .var p_55.fst, ()) } fun p_56 =>
           Expr.let_ { sig := [i64, i64], code := .cmp .ult i64 .bool hcmp,
                       args := (Arg.var p_54.fst, Arg.var p_56.fst, ()) } fun p_57 =>
           Expr.jnz (Arg.var p_57.fst)
             (Expr.let_ { code := .add i64, args := (.imm 8, .var p_54.fst, ()) } fun p_58 =>
              Expr.let_ { code := .add i64, args := (.imm 8, .var p_54.fst, ()) } fun p_59 =>
              Expr.call "rw_rd32" (as := [i64, i64]) (bs := [i32])
                (Arg.var ld_7, Arg.var p_59.fst, ()) fun p_60 =>
              Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
                (Arg.var outPtr, Arg.var p_58.fst, Arg.var p_60.fst, ()) fun _ =>
              Expr.let_ { code := .add i64, args := (.var p_54.fst, .imm 1, ()) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ()))
             rest) Blocks.nil)
         (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m3 := by
  subst hStPtr; subst hOk1Ptr; subst hNvBv; subst hNcBv
  let nv := u32At cfg.inBs 2
  let live := liveBv.toNat
  have hNvLt : nv < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 2
  have hLiveLe : live ≤ s.nn := hRmpInv.liveLe
  have h2nv : (BitVec.ofNat 64 nv <<< (1 : Nat)).toNat = 2 * nv :=
    (dce_hdr_arith hNvLt (by omega : s.nc < 0x0FFFFFFF)
      (by omega : live < 0x0FFFFFFF) (rfl : liveBv.toNat = live)).1
  obtain ⟨_, _, _, _, _, _, _, _, _, hdr8, hmr8⟩ :=
    rw_idx_arith hNdCapLt (by omega : outRoot.toNat < cfg.ndCap)
  let sMem := RwMem cfg { s with ok0 := rch, ok1 := rmp }
  have hm3' : (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m3 := hm3
  have hWrStep : ∀ (bs : List UInt8) (mC : Mem 64) (idx64 : BitVec 64)
      (v32 : BitVec 32), bs.length = outBs.length → 4 * idx64.toNat + 4 ≤ bs.length →
      (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bs ⋆ R) mC →
      ∀ (K : PUnit → Mem 64 → Prop),
      (∀ bs' m', bs'.length = bs.length → u32At bs' idx64.toNat = v32.toNat →
        (∀ j, j ≠ idx64.toNat → u32At bs' j = u32At bs j) →
        (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bs' ⋆ R) m' → K () m') →
      Γ "rw_wr32" [i64, i64, i32] [] (outPtr, idx64, v32, ()) mC K X := by
    intro bs mC idx64 v32 _hbl hlt hmC K hK
    refine hWr (outPtr, idx64, v32, ()) mC K X
      ⟨bs, sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ R, by framecalc using hmC, hlt, by omega,
        fun bs' m' hl hu hne hm' => hK bs' m' hl hu hne (by framecalc using hm')⟩
  refine wp_call_of_spec _ _
    (hWrStep outBs m3 0#64 (BitVec.ofNat 32 bvMagic) rfl (by change 4 * 0 + 4 ≤ _; omega) hm3' _ ?_)
  intro b0 m_0 hl0 hu0 ho0 hm_0; sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _
    (hWrStep b0 m_0 1#64 (BitVec.ofNat 32 bvVersion) hl0 (by change 4 * 1 + 4 ≤ _; omega) hm_0 _ ?_)
  intro b1 m_1 hl1 hu1 ho1 hm_1; sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _
    (hWrStep b1 m_1 2#64 (BitVec.setWidth 32 (BitVec.ofNat 64 nv))
      (by omega) (by change 4 * 2 + 4 ≤ _; omega) hm_1 _ ?_)
  intro b2 m_2 hl2 hu2 ho2 hm_2; sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _
    (hWrStep b2 m_2 3#64 (BitVec.setWidth 32 liveBv)
      (by omega) (by change 4 * 3 + 4 ≤ _; omega) hm_2 _ ?_)
  intro b3 m_3 hl3 hu3 ho3 hm_3; sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _
    (hWrStep b3 m_3 4#64 (BitVec.setWidth 32 (BitVec.ofNat 64 s.nc))
      (by omega) (by change 4 * 4 + 4 ≤ _; omega) hm_3 _ ?_)
  intro b4 m_4 hl4 hu4 ho4 hm_4
  unfold sMem RwMem rwStWords at hm_4; dsimp only at hm_4
  sym => fsteps_nogrp; ftactic =>
  have hrt_rmp : (BitVec.setWidth 32 (rmp[outRoot.toNat]'(by omega))).toNat =
      (rmp.getD outRoot.toNat 0#64).toNat := by
    rw [ok_getElem_eq_getD (by omega), BitVec.toNat_setWidth]
    have hlt := hRmpInv.ltLive outRoot.toNat hRootLt hRchRoot
    exact Nat.mod_eq_of_lt (by omega)
  refine wp_call_of_spec _ _
    (hWrStep b4 m_4 5#64 _ (by omega) (by change 4 * 5 + 4 ≤ _; omega)
      (by unfold sMem RwMem rwStWords; framecalc using hm_4) _ ?_)
  intro b5 m_5 hl5 hu5 ho5 hm_5; sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _
    (hWrStep b5 m_5 6#64 0#32 (by omega) (by change 4 * 6 + 4 ≤ _; omega) hm_5 _ ?_)
  intro b6 m_6 hl6 hu6 ho6 hm_6; sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _
    (hWrStep b6 m_6 7#64 0#32 (by omega) (by change 4 * 7 + 4 ≤ _; omega) hm_6 _ ?_)
  intro b7 m_7 hl7 hu7 ho7 hm_7
  have hb7Len : b7.length = outBs.length := by omega
  have hHdr7 : u32At b7 0 = bvMagic ∧ u32At b7 1 = bvVersion ∧
      u32At b7 2 = nv ∧ u32At b7 3 = live ∧ u32At b7 4 = s.nc ∧
      u32At b7 5 = (rmp.getD outRoot.toNat 0#64).toNat := by
    have hnv32 : (BitVec.setWidth 32 (BitVec.ofNat 64 nv)).toNat = nv := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nv < 2 ^ 64), Nat.mod_eq_of_lt hNvLt]
    have hlv32 : (BitVec.setWidth 32 liveBv).toNat = live := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hnc32 : (BitVec.setWidth 32 (BitVec.ofNat 64 s.nc)).toNat = s.nc := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : s.nc < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    change u32At b0 0 = _ at hu0; change u32At b1 1 = _ at hu1
    change u32At b2 2 = _ at hu2; change u32At b3 3 = _ at hu3
    change u32At b4 4 = _ at hu4
    refine ⟨by rw [ho7 0 (by decide), ho6 0 (by decide), ho5 0 (by decide), ho4 0 (by decide),
                  ho3 0 (by decide), ho2 0 (by decide), ho1 0 (by decide), hu0]; decide,
      by rw [ho7 1 (by decide), ho6 1 (by decide), ho5 1 (by decide), ho4 1 (by decide),
            ho3 1 (by decide), ho2 1 (by decide), hu1]; decide,
      by rw [ho7 2 (by decide), ho6 2 (by decide), ho5 2 (by decide), ho4 2 (by decide),
            ho3 2 (by decide), hu2, hnv32],
      by rw [ho7 3 (by decide), ho6 3 (by decide), ho5 3 (by decide), ho4 3 (by decide),
            hu3, hlv32],
      by rw [ho7 4 (by decide), ho6 4 (by decide), ho5 4 (by decide), hu4, hnc32],
      by rw [ho7 5 (by decide), ho6 5 (by decide)]; simpa [hdr8, hrt_rmp] using hu5⟩
  clear hl0 hu0 ho0 hl1 hu1 ho1 hl2 hu2 ho2 hl3 hu3 ho3 hl4 hu4 ho4 hl5 hu5 ho5 hl6 hu6 ho6
    hl7 hu7 ho7
  unfold sMem RwMem rwStWords at hm_7; dsimp only at hm_7
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while (ts := [i64]) (x0 := 0#64) (fun k : BitVec 64 => (k, ()))
        (fun k mV => k.toNat ≤ 2 * nv ∧
          ∃ bV : List UInt8, bV.length = outBs.length ∧
            (∀ j < 8, u32At bV j = u32At b7 j) ∧
            (∀ j < k.toNat, u32At bV (8 + j) = u32At cfg.inBs (8 + j)) ∧
            (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bV ⋆ R) mV)
        (fun k => 2 * nv - k.toNat) ?_
        (by exact ⟨by simp, b7, hb7Len, fun _ _ => rfl, fun _ h => by simp at h,
              by unfold sMem RwMem rwStWords; framecalc using hm_7⟩)
      intro _J4 k mV ⟨_hk_le, bV, hbVLen, hVhdr, hVcp, hmV⟩ _hJ4
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < 2 * nv := by rw [← h2nv]; exact hc
            have h8k : (8#64 + k).toNat = 8 + k.toNat := by
              rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine wp_call_of_spec _ _ (hRd (cfg.inPtr, 8#64 + k, ()) mV _ X
              ⟨cfg.inBs, sMem ⋆ bytes outPtr bV ⋆ R, by framecalc using hmV,
                by rw [h8k]; omega, hInFit, ?_⟩)
            rw [h8k]
            refine wp_call_of_spec _ _
              (hWrStep bV mV (8#64 + k) _ hbVLen (by rw [h8k]; omega) hmV _ ?_)
            intro bV' mV' hl' hu' ho' hmV'; rw [h8k] at hu' ho'
            sym =>
              fsteps_nogrp
              ftactic =>
                have hk1 : (k + 1).toNat = k.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                refine ⟨by rw [hk1]; omega, by rw [hk1]; omega, bV', by omega,
                  fun j hj => by rw [ho' j (by omega), hVhdr j hj], ?_, hmV'⟩
                intro j hj; rw [hk1] at hj
                by_cases hjk : j = k.toNat
                · subst hjk
                  rw [hu']; dsimp only [Arg.val]
                  rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt
                      (by simpa [u32Bound] using u32At_lt cfg.inBs (8 + k.toNat))]
                · rw [ho' (8 + j) (by omega)]; exact hVcp j (by omega)
        · ftactic =>
            have hk_eq : k.toNat = 2 * nv := by
              have h : ¬ k.toNat < (BitVec.ofNat 64 nv <<< (1 : Nat)).toNat := hc
              rw [h2nv] at h; omega
            rw [hk_eq] at hVcp
            exact hDone b7 bV mV hbVLen hHdr7 hVhdr hVcp hmV

private theorem wp_dce_cws_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mV : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch rmp : List (BitVec 64)}
    {outPtr : BitVec 64} {outBs bV : List UInt8} {R : Mem 64 → Prop}
    {ncBv cwOffBv ocwPtr : BitVec 64} {live : Nat}
    {hcmp : Ty.bool = (Ty.bits 64).mask} {rest : Expr Val Cont [i64]}
    (hWr : Γ.Has "rw_wr32" rwWr32Spec)
    (hCwCapLt : cfg.cwCap < 0x0FFFFFFF) (hNcLe : s.nc ≤ cfg.cwCap)
    (hCwLen : s.outCw.length = cfg.cwCap)
    (hOutFit : outBs.length < 2 ^ 60) (hbVLen : bV.length = outBs.length)
    (hTotLe : 4 * (8 + 2 * u32At cfg.inBs 2 + s.nc + 5 * live) ≤ outBs.length)
    (hNc64 : ncBv.toNat = s.nc)
    (hCwOff64 : cwOffBv.toNat = cwordsOff (u32At cfg.inBs 2))
    (hOcwPtr : ocwPtr = cfg.outCwPtr)
    (hmV : (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bV ⋆ R) mV)
    (hDone : ∀ (bC : List UInt8) (mC : Mem 64),
      bC.length = outBs.length →
      (∀ j < 8 + 2 * u32At cfg.inBs 2, u32At bC j = u32At bV j) →
      (∀ j < s.nc, u32At bC (cwordsOff (u32At cfg.inBs 2) + j) = (s.outCw.getD j 0#32).toNat) →
      (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
        bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bC ⋆ R) mC →
      wp Γ Q X rest mC) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p_63 =>
          Expr.let_ { sig := [i64, i64], code := .cmp .ult i64 .bool hcmp,
                      args := (Arg.var p_63.fst, Arg.var ncBv, ()) } fun p_64 =>
          Expr.jnz (Arg.var p_64.fst)
            (Expr.let_ { code := .add i64, args := (.var cwOffBv, .var p_63.fst, ()) } fun p_65 =>
             Expr.let_ { code := .mul i64, args := (.var p_63.fst, .imm 4, ()) } fun p_66 =>
             Expr.let_ { code := .add i64, args := (.var ocwPtr, .var p_66.fst, ()) } fun p_67 =>
             Expr.load i32 (Arg.var p_67.fst) fun ld =>
             Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
               (Arg.var outPtr, Arg.var p_65.fst, Arg.var ld, ()) fun _ =>
             Expr.let_ { code := .add i64, args := (.var p_63.fst, .imm 1, ()) } fun p =>
             Expr.jump Js.fst (Arg.var p.fst, ()))
            rest) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) mV := by
  subst hOcwPtr
  let nv := u32At cfg.inBs 2
  have hNvLt : nv < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 2
  let sMem := RwMem cfg { s with ok0 := rch, ok1 := rmp }
  refine wp_while (ts := [i64]) (x0 := 0#64) (fun k2 : BitVec 64 => (k2, ()))
    (fun k2 mC => k2.toNat ≤ s.nc ∧
      ∃ bC : List UInt8, bC.length = outBs.length ∧
        (∀ j < 8 + 2 * nv, u32At bC j = u32At bV j) ∧
        (∀ j < k2.toNat, u32At bC (cwordsOff nv + j) = (s.outCw.getD j 0#32).toNat) ∧
        (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bC ⋆ R) mC)
    (fun k2 => s.nc - k2.toNat) ?_
    (by exact ⟨by simp, bV, hbVLen, fun _ _ => rfl, fun _ h => by simp at h, hmV⟩)
  intro _J5 k2 mC ⟨_hk2_le, bC, hbCLen, hCpre, hCcp, hmC⟩ _hJ5
  unfold sMem RwMem rwStWords at hmC; dsimp only at hmC
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk2_lt : k2.toNat < s.nc := by rw [← hNc64]; exact hc
        have hk2_4 : (k2 * 4#64).toNat / 4 = k2.toNat ∧ (k2 * 4#64).toNat % 4 = 0 := by
          rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        have hck : (cwOffBv + k2).toNat = cwordsOff nv + k2.toNat := by
          rw [BitVec.toNat_add, hCwOff64]
          exact Nat.mod_eq_of_lt (by unfold cwordsOff; omega)
        have h1 := hk2_4.1; have h2 := hk2_4.2
        sym =>
          fsteps_nogrp
          ftactic =>
            dsimp only
            have hmC0 : (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bC ⋆ R) mC := by
              unfold sMem RwMem rwStWords; framecalc using hmC
            refine wp_call_of_spec _ _ (hWr (outPtr, cwOffBv + k2, _, ()) mC _ X
              ⟨bC, sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ R, by framecalc using hmC0,
                by erw [hck]; unfold cwordsOff; omega, by omega, ?_⟩)
            intro bC' mC' hl' hu' ho' hmC'
            erw [hck] at hu' ho'
            sym =>
              fsteps_nogrp
              ftactic =>
                have hk2_1 : (k2 + 1).toNat = k2.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                refine ⟨by rw [hk2_1]; omega, by rw [hk2_1]; omega, bC', by omega,
                  fun j hj => by rw [ho' j (by unfold cwordsOff; omega), hCpre j hj],
                  ?_, by framecalc using hmC'⟩
                intro j hj; rw [hk2_1] at hj
                by_cases hjk : j = k2.toNat
                · subst hjk; rw [hu']
                  have h1' : k2.toNat * 4 % 18446744073709551616 / 4 = k2.toNat := by omega
                  simp [Arg.val, h1', List.getD_eq_getElem?_getD,
                    show k2.toNat < s.outCw.length by omega]
                · rw [ho' (cwordsOff nv + j) (by omega)]; exact hCcp j (by omega)
    · ftactic =>
        have hk2_eq : k2.toNat = s.nc := by
          have h : ¬ k2.toNat < ncBv.toNat := hc
          rw [hNc64] at h; omega
        rw [hk2_eq] at hCcp
        exact hDone bC mC hbCLen hCpre hCcp (by unfold RwMem rwStWords; framecalc using hmC)

private theorem wp_dce_emit_words {Γ : Env} {Q : Post [i64]} {X : XPost} {mR : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch rmp : List (BitVec 64)}
    {outPtr : BitVec 64} {outBs bC bN : List UInt8} {R : Mem 64 → Prop}
    {i2 ok1Ptr ndOffBv : BitVec 64} {op32 w32 : BitVec 32} {pArgs : Tup Val [i32, i32, i32]}
    {live : Nat} {JE : Cont []}
    (hWr : Γ.Has "rw_wr32" rwWr32Spec)
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (_hCwCapLt : cfg.cwCap < 0x0FFFFFFF)
    (hNnLe : s.nn ≤ cfg.ndCap) (_hNcLe : s.nc ≤ cfg.cwCap)
    (hOutFit : outBs.length < 2 ^ 60) (hbNLen : bN.length = outBs.length)
    (hi2_lt : i2.toNat < s.nn) (hri2 : rch.getD i2.toNat 0#64 ≠ 0#64)
    (hRmpLen : rmp.length = cfg.ndCap) (hLiveLe : live ≤ s.nn)
    (hRmpInv : RemapInv rch rmp s.nn live)
    (hTotLe : 4 * (8 + 2 * u32At cfg.inBs 2 + s.nc + 5 * live) ≤ outBs.length)
    (hOk1Ptr : ok1Ptr = cfg.ok1Ptr)
    (hNdOff64 : ndOffBv.toNat = nodesOff (u32At cfg.inBs 2) s.nc)
    (hop_n : op32.toNat = ndW s.outNd (5 * i2.toNat))
    (hw_n : w32.toNat = ndW s.outNd (5 * i2.toNat + 1))
    (hArg : (pArgs.fst.toNat, pArgs.snd.fst.toNat, pArgs.snd.snd.fst.toNat) =
      remapArg rmp (ndW s.outNd (5 * i2.toNat)) (ndW s.outNd (5 * i2.toNat + 2))
        (ndW s.outNd (5 * i2.toNat + 3)) (ndW s.outNd (5 * i2.toNat + 4)))
    (hNpre : ∀ j < nodesOff (u32At cfg.inBs 2) s.nc, u32At bN j = u32At bC j)
    (hNemit : ∀ j < i2.toNat, rch.getD j 0#64 ≠ 0#64 →
      let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (rmp.getD j 0#64).toNat
      let op := ndW s.outNd (5 * j)
      let w := ndW s.outNd (5 * j + 1)
      let (a', b', c') := remapArg rmp op (ndW s.outNd (5 * j + 2))
        (ndW s.outNd (5 * j + 3)) (ndW s.outNd (5 * j + 4))
      u32At bN db = op ∧ u32At bN (db + 1) = w ∧ u32At bN (db + 2) = a' ∧
      u32At bN (db + 3) = b' ∧ u32At bN (db + 4) = c')
    (hmN : (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bN ⋆ R) mR)
    (hJE : ∀ mE, (∃ bE : List UInt8, bE.length = outBs.length ∧
      (∀ j < nodesOff (u32At cfg.inBs 2) s.nc, u32At bE j = u32At bC j) ∧
      (∀ j < i2.toNat + 1, rch.getD j 0#64 ≠ 0#64 →
        let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (rmp.getD j 0#64).toNat
        let op := ndW s.outNd (5 * j)
        let w := ndW s.outNd (5 * j + 1)
        let (a', b', c') := remapArg rmp op (ndW s.outNd (5 * j + 2))
          (ndW s.outNd (5 * j + 3)) (ndW s.outNd (5 * j + 4))
        u32At bE db = op ∧ u32At bE (db + 1) = w ∧ u32At bE (db + 2) = a' ∧
        u32At bE (db + 3) = b' ∧ u32At bE (db + 4) = c') ∧
      (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
        bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bE ⋆ R) mE) → JE () mE) :
    wp Γ Q X
      (Expr.let_ { code := .mul i64, args := (.var i2, .imm 8, ()) } fun p_87 =>
       Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p_87.fst, ()) } fun p_88 =>
       Expr.load i64 (Arg.var p_88.fst) fun ld_13 =>
       Expr.let_ { code := .mul i64, args := (.var ld_13, .imm 5, ()) } fun p_89 =>
       Expr.let_ { code := .add i64, args := (.var ndOffBv, .var p_89.fst, ()) } fun p_90 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.var p_90.fst, Arg.var op32, ()) fun _ =>
       Expr.let_ { code := .add i64, args := (.var p_90.fst, .imm 1, ()) } fun p_92 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.var p_92.fst, Arg.var w32, ()) fun _ =>
       Expr.let_ { code := .add i64, args := (.var p_90.fst, .imm 2, ()) } fun p_94 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.var p_94.fst, Arg.var pArgs.fst, ()) fun _ =>
       Expr.let_ { code := .add i64, args := (.var p_90.fst, .imm 3, ()) } fun p_96 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.var p_96.fst, Arg.var pArgs.snd.fst, ()) fun _ =>
       Expr.let_ { code := .add i64, args := (.var p_90.fst, .imm 4, ()) } fun p_98 =>
       Expr.call "rw_wr32" (as := [i64, i64, i32]) (bs := [])
         (Arg.var outPtr, Arg.var p_98.fst, Arg.var pArgs.snd.snd.fst, ()) fun _ =>
       Expr.jump JE ()) mR := by
  subst hOk1Ptr
  rcases pArgs with ⟨a', b', c', ⟨⟩⟩
  dsimp only at hArg ⊢
  have hNvLt : u32At cfg.inBs 2 < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 2
  obtain ⟨hi2_8, hmi2_8⟩ := idx64_mul8 hNdCapLt (by omega : i2.toNat < cfg.ndCap)
  have hrmp_lt := hRmpInv.ltLive i2.toNat hi2_lt hri2
  have hrmp_el : (rmp[i2.toNat]'(by omega)).toNat = (rmp.getD i2.toNat 0#64).toNat := by
    rw [ok_getElem_eq_getD (by omega)]
  have hdb : (ndOffBv + rmp[i2.toNat]'(by omega) * 5).toNat =
      nodesOff (u32At cfg.inBs 2) s.nc + 5 * (rmp.getD i2.toNat 0#64).toNat := by
    have hm5 : (rmp[i2.toNat]'(by omega) * 5).toNat = 5 * (rmp.getD i2.toNat 0#64).toNat := by
      rw [BitVec.toNat_mul, hrmp_el, show (5 : BitVec 64).toNat = 5 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, hm5, hNdOff64]
    exact Nat.mod_eq_of_lt (by unfold nodesOff; omega)
  have hdbD : ∀ d < 5, (ndOffBv + rmp[i2.toNat]'(by omega) * 5 + BitVec.ofNat 64 d).toNat =
      nodesOff (u32At cfg.inBs 2) s.nc + 5 * (rmp.getD i2.toNat 0#64).toNat + d := by
    intro d hd; rw [BitVec.toNat_add, hdb, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold nodesOff; omega)]
  let sMem := RwMem cfg { s with ok0 := rch, ok1 := rmp }
  have hWrStep : ∀ (bs : List UInt8) (mC : Mem 64) (idx64 : BitVec 64)
      (v32 : BitVec 32), bs.length = outBs.length → 4 * idx64.toNat + 4 ≤ bs.length →
      (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bs ⋆ R) mC →
      ∀ (K : PUnit → Mem 64 → Prop),
      (∀ bs' m', bs'.length = bs.length → u32At bs' idx64.toNat = v32.toNat →
        (∀ j, j ≠ idx64.toNat → u32At bs' j = u32At bs j) →
        (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bs' ⋆ R) m' → K () m') →
      Γ "rw_wr32" [i64, i64, i32] [] (outPtr, idx64, v32, ()) mC K X := by
    intro bs mC idx64 v32 _hbl hlt hmC K hK
    refine hWr (outPtr, idx64, v32, ()) mC K X
      ⟨bs, sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ R, by framecalc using hmC, hlt, by omega,
        fun bs' m' hl hu hne hm' => hK bs' m' hl hu hne (by framecalc using hm')⟩
  have hmN0 : (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bN ⋆ R) mR := hmN
  unfold RwMem rwStWords at hmN
  sym =>
    fsteps_nogrp
    ftactic =>
      dsimp only
      refine wp_call_of_spec _ _ (hWrStep bN mR _ op32 hbNLen
        (by dsimp only [Arg.val]; simp only [hi2_8]; erw [hdb]; unfold nodesOff; omega) hmN0 _ ?_)
      intro w0 m_w0 hlw0 huw0 how0 hmw0; sym => fsteps_nogrp; ftactic =>
      dsimp only
      refine wp_call_of_spec _ _ (hWrStep w0 m_w0 _ w32 (by omega)
        (by dsimp only [Arg.val]; simp only [hi2_8]; erw [hdbD 1 (by omega)];
            unfold nodesOff; omega) hmw0 _ ?_)
      intro w1 m_w1 hlw1 huw1 how1 hmw1; sym => fsteps_nogrp; ftactic =>
      dsimp only
      refine wp_call_of_spec _ _ (hWrStep w1 m_w1 _ a' (by omega)
        (by dsimp only [Arg.val]; simp only [hi2_8]; erw [hdbD 2 (by omega)];
            unfold nodesOff; omega) hmw1 _ ?_)
      intro w2 m_w2 hlw2 huw2 how2 hmw2; sym => fsteps_nogrp; ftactic =>
      dsimp only
      refine wp_call_of_spec _ _ (hWrStep w2 m_w2 _ b' (by omega)
        (by dsimp only [Arg.val]; simp only [hi2_8]; erw [hdbD 3 (by omega)];
            unfold nodesOff; omega) hmw2 _ ?_)
      intro w3 m_w3 hlw3 huw3 how3 hmw3; sym => fsteps_nogrp; ftactic =>
      dsimp only
      refine wp_call_of_spec _ _ (hWrStep w3 m_w3 _ c' (by omega)
        (by dsimp only [Arg.val]; simp only [hi2_8]; erw [hdbD 4 (by omega)];
            unfold nodesOff; omega) hmw3 _ ?_)
      intro w4 m_w4 hlw4 huw4 how4 hmw4
      dsimp only [Arg.val] at huw0 how0 huw1 how1 huw2 how2 huw3 how3 huw4 how4
      simp only [hi2_8] at huw0 how0 huw1 how1 huw2 how2 huw3 how3 huw4 how4
      erw [hdb] at huw0 how0; erw [hdbD 1 (by omega)] at huw1 how1
      erw [hdbD 2 (by omega)] at huw2 how2; erw [hdbD 3 (by omega)] at huw3 how3
      erw [hdbD 4 (by omega)] at huw4 how4
      have hPres : ∀ q,
          (q < nodesOff (u32At cfg.inBs 2) s.nc + 5 * (rmp.getD i2.toNat 0#64).toNat ∨
            nodesOff (u32At cfg.inBs 2) s.nc + 5 * (rmp.getD i2.toNat 0#64).toNat + 5 ≤ q) →
          u32At w4 q = u32At bN q := fun q hq => by
        rw [how4 q (by omega), how3 q (by omega), how2 q (by omega),
          how1 q (by omega), how0 q (by omega)]
      refine hJE m_w4 ⟨w4, by omega,
        fun j hj => by rw [hPres j (.inl (by omega)), hNpre j hj], ?_, hmw4⟩
      intro j hj hrj
      by_cases hji : j = i2.toNat
      · subst hji; dsimp only; rw [← hArg]
        exact ⟨by rw [how4 _ (by omega), how3 _ (by omega), how2 _ (by omega),
                      how1 _ (by omega), huw0, hop_n],
          by rw [how4 _ (by omega), how3 _ (by omega), how2 _ (by omega), huw1, hw_n],
          by rw [how4 _ (by omega), how3 _ (by omega), huw2],
          by rw [how4 _ (by omega), huw3], huw4⟩
      · have hmono := hRmpInv.strictMono j i2.toNat (by omega) hi2_lt hrj hri2
        have hOld := hNemit j (by omega) hrj; dsimp only at hOld ⊢
        rw [hPres _ (.inl (by omega)), hPres _ (.inl (by omega)),
          hPres _ (.inl (by omega)), hPres _ (.inl (by omega)),
          hPres _ (.inl (by omega))]; exact hOld

private theorem wp_dce_load_remap32 {Γ : Env} {Q : Post [i64]} {X : XPost} {mN : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch rmp : List (BitVec 64)}
    {outPtr : BitVec 64} {bN : List UInt8} {R : Mem 64 → Prop}
    {ok1Ptr : BitVec 64} {x32 : BitVec 32} {live : Nat}
    {afterLoad : Tup Val [i32] → Expr Val Cont [i64]}
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (hNnLe : s.nn ≤ cfg.ndCap)
    (hLiveLe : live ≤ s.nn) (hRmpLen : rmp.length = cfg.ndCap)
    (hRmpInv : RemapInv rch rmp s.nn live)
    (hxLt : x32.toNat < s.nn) (hRx : rch.getD x32.toNat 0#64 ≠ 0#64)
    (hOk1Ptr : ok1Ptr = cfg.ok1Ptr)
    (hmN : (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bN ⋆ R) mN)
    (hNext : ∀ v : Tup Val [i32], v.fst.toNat = (rmp.getD x32.toNat 0#64).toNat →
      wp Γ Q X (afterLoad v) mN) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var x32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p.fst, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var ld, ()) } fun p =>
       afterLoad p) mN := by
  subst hOk1Ptr
  unfold RwMem rwStWords at hmN
  obtain ⟨_, _, _, _, _, _, _, _, _, hdx8, hmx8⟩ :=
    rw_idx_arith hNdCapLt (by omega : x32.toNat < cfg.ndCap)
  have hlt := hRmpInv.ltLive x32.toNat hxLt hRx
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hNext _ ?_
      dsimp only
      rw [ok_getElem_eq_getD (by omega), BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem wp_dce_remap_bin {Γ : Env} {Q : Post [i64]} {X : XPost} {mN : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch rmp : List (BitVec 64)}
    {outPtr : BitVec 64} {bN : List UInt8} {R : Mem 64 → Prop}
    {ok1Ptr : BitVec 64} {a32 b32 c32 : BitVec 32} {idx live : Nat} {K : Cont [i32, i32, i32]}
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (hNnLe : s.nn ≤ cfg.ndCap)
    (hLiveLe : live ≤ s.nn) (hRmpLen : rmp.length = cfg.ndCap)
    (hRmpInv : RemapInv rch rmp s.nn live) (hIdxLt : idx < s.nn)
    (hWf : NodeArgsOk cfg.inBs s.nc idx s.outNd (ndW s.outNd (5 * idx))
      (ndW s.outNd (5 * idx + 1)) (ndW s.outNd (5 * idx + 2))
      (ndW s.outNd (5 * idx + 3)) (ndW s.outNd (5 * idx + 4)))
    (ha_n : a32.toNat = ndW s.outNd (5 * idx + 2))
    (hb_n : b32.toNat = ndW s.outNd (5 * idx + 3))
    (hc_n : c32.toNat = ndW s.outNd (5 * idx + 4))
    (h2op : (opAnd ≤ ndW s.outNd (5 * idx) ∧ ndW s.outNd (5 * idx) ≤ opUmod) ∨
      ndW s.outNd (5 * idx) = opAppend ∨
      (opShl ≤ ndW s.outNd (5 * idx) ∧ ndW s.outNd (5 * idx) ≤ opUlt) ∨
      (opGateAnd ≤ ndW s.outNd (5 * idx) ∧ ndW s.outNd (5 * idx) ≤ opGateOr))
    (hra : rch.getD (ndW s.outNd (5 * idx + 2)) 0#64 ≠ 0#64)
    (hrb : rch.getD (ndW s.outNd (5 * idx + 3)) 0#64 ≠ 0#64)
    (hOk1Ptr : ok1Ptr = cfg.ok1Ptr)
    (hmN : (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bN ⋆ R) mN)
    (hK : ∀ p : BitVec 32 × BitVec 32 × BitVec 32,
      (p.1.toNat, p.2.1.toNat, p.2.2.toNat) =
        remapArg rmp (ndW s.outNd (5 * idx)) (ndW s.outNd (5 * idx + 2))
          (ndW s.outNd (5 * idx + 3)) (ndW s.outNd (5 * idx + 4)) →
      K (p.1, p.2.1, p.2.2, ()) mN) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var a32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p.fst, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var ld, ()) } fun va =>
       Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var b32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p.fst, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var ld, ()) } fun vb =>
       Expr.jump K (Arg.var va.fst, Arg.var vb.fst, Arg.var c32, ())) mN := by
  have h2ab : a32.toNat < idx ∧ b32.toNat < idx := by
    rw [ha_n, hb_n]; exact dce_bin_children_lt hWf h2op
  refine wp_dce_load_remap32 hNdCapLt hNnLe hLiveLe hRmpLen hRmpInv
    (Nat.lt_trans h2ab.1 hIdxLt) (by rw [ha_n]; exact hra) hOk1Ptr hmN fun va hva =>
    wp_dce_load_remap32 hNdCapLt hNnLe hLiveLe hRmpLen hRmpInv
      (Nat.lt_trans h2ab.2 hIdxLt) (by rw [hb_n]; exact hrb) hOk1Ptr hmN fun vb hvb => ?_
  sym => fsteps_nogrp; ftactic =>
  refine hK (va.fst, vb.fst, c32) ?_
  rw [hva, hvb, ha_n, hb_n, hc_n]
  exact (remapArg_bin rmp _ _ _ _ h2op).symm

private theorem wp_dce_remap_ite {Γ : Env} {Q : Post [i64]} {X : XPost} {mN : Mem 64}
    {cfg : RwCfg} {s : RwState} {rch rmp : List (BitVec 64)}
    {outPtr : BitVec 64} {bN : List UInt8} {R : Mem 64 → Prop}
    {ok1Ptr : BitVec 64} {a32 b32 c32 : BitVec 32} {idx live : Nat} {K : Cont [i32, i32, i32]}
    (hNdCapLt : cfg.ndCap < 0x0FFFFFFF) (hNnLe : s.nn ≤ cfg.ndCap)
    (hLiveLe : live ≤ s.nn) (hRmpLen : rmp.length = cfg.ndCap)
    (hRmpInv : RemapInv rch rmp s.nn live) (hIdxLt : idx < s.nn)
    (hWf : NodeArgsOk cfg.inBs s.nc idx s.outNd (ndW s.outNd (5 * idx))
      (ndW s.outNd (5 * idx + 1)) (ndW s.outNd (5 * idx + 2))
      (ndW s.outNd (5 * idx + 3)) (ndW s.outNd (5 * idx + 4)))
    (ha_n : a32.toNat = ndW s.outNd (5 * idx + 2))
    (hb_n : b32.toNat = ndW s.outNd (5 * idx + 3))
    (hc_n : c32.toNat = ndW s.outNd (5 * idx + 4))
    (h31 : ndW s.outNd (5 * idx) = opIte)
    (hra : rch.getD (ndW s.outNd (5 * idx + 2)) 0#64 ≠ 0#64)
    (hrb : rch.getD (ndW s.outNd (5 * idx + 3)) 0#64 ≠ 0#64)
    (hrc : rch.getD (ndW s.outNd (5 * idx + 4)) 0#64 ≠ 0#64)
    (hOk1Ptr : ok1Ptr = cfg.ok1Ptr)
    (hmN : (RwMem cfg { s with ok0 := rch, ok1 := rmp } ⋆
      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr bN ⋆ R) mN)
    (hK : ∀ p : BitVec 32 × BitVec 32 × BitVec 32,
      (p.1.toNat, p.2.1.toNat, p.2.2.toNat) =
        remapArg rmp (ndW s.outNd (5 * idx)) (ndW s.outNd (5 * idx + 2))
          (ndW s.outNd (5 * idx + 3)) (ndW s.outNd (5 * idx + 4)) →
      K (p.1, p.2.1, p.2.2, ()) mN) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var a32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p.fst, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var ld, ()) } fun va =>
       Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var b32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p.fst, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var ld, ()) } fun vb =>
       Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var c32, ()) } fun p =>
       Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p =>
       Expr.let_ { code := .add i64, args := (.var ok1Ptr, .var p.fst, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64], code := .trunc 64 32, args := (Arg.var ld, ()) } fun vc =>
       Expr.jump K (Arg.var va.fst, Arg.var vb.fst, Arg.var vc.fst, ())) mN := by
  have hwfI := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h31
  have ha_lt : a32.toNat < idx := by rw [ha_n]; exact hwfI.1
  have hb_lt : b32.toNat < idx := by rw [hb_n]; exact hwfI.2.1
  have hc_lt : c32.toNat < idx := by rw [hc_n]; exact hwfI.2.2.1
  refine wp_dce_load_remap32 hNdCapLt hNnLe hLiveLe hRmpLen hRmpInv
    (Nat.lt_trans ha_lt hIdxLt) (by rw [ha_n]; exact hra) hOk1Ptr hmN fun va hva =>
    wp_dce_load_remap32 hNdCapLt hNnLe hLiveLe hRmpLen hRmpInv
      (Nat.lt_trans hb_lt hIdxLt) (by rw [hb_n]; exact hrb) hOk1Ptr hmN fun vb hvb =>
      wp_dce_load_remap32 hNdCapLt hNnLe hLiveLe hRmpLen hRmpInv
        (Nat.lt_trans hc_lt hIdxLt) (by rw [hc_n]; exact hrc) hOk1Ptr hmN fun vc hvc => ?_
  sym => fsteps_nogrp; ftactic =>
  refine hK (va.fst, vb.fst, vc.fst) ?_
  rw [hva, hvb, hvc, ha_n, hb_n, hc_n, h31]
  exact (remapArg_ite rmp _ _ _).symm

private theorem dce_finalize {cfg : RwCfg} {s : RwState} {eRoot : BVLogicalExpr}
    {rch rmp : List (BitVec 64)} {b7 bV bC bN : List UInt8}
    {outRoot : BitVec 32} {live : Nat} {retBv : BitVec 64}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s)
    (hRootLt : outRoot.toNat < s.nn)
    (hRootGet : s.ndMap.get? outRoot.toNat = some (.bool eRoot))
    (hRchRoot : rch.getD outRoot.toNat 0#64 ≠ 0#64)
    (hClosed : ReachClosed s rch 0)
    (hRmpInv : RemapInv rch rmp s.nn live)
    (hTotB : retBv.toNat = 4 * (8 + 2 * u32At cfg.inBs 2 + s.nc + 5 * live))
    (hLenLe : retBv.toNat ≤ bN.length)
    (hHdr7 : u32At b7 0 = bvMagic ∧ u32At b7 1 = bvVersion ∧
      u32At b7 2 = u32At cfg.inBs 2 ∧ u32At b7 3 = live ∧ u32At b7 4 = s.nc ∧
      u32At b7 5 = (rmp.getD outRoot.toNat 0#64).toNat)
    (hVhdr : ∀ j < 8, u32At bV j = u32At b7 j)
    (hVcp : ∀ j < 2 * u32At cfg.inBs 2, u32At bV (8 + j) = u32At cfg.inBs (8 + j))
    (hCpre : ∀ j < 8 + 2 * u32At cfg.inBs 2, u32At bC j = u32At bV j)
    (hCcp : ∀ j < s.nc,
      u32At bC (cwordsOff (u32At cfg.inBs 2) + j) = (s.outCw.getD j 0#32).toNat)
    (hNpre : ∀ j < nodesOff (u32At cfg.inBs 2) s.nc, u32At bN j = u32At bC j)
    (hNemit : ∀ j < s.nn, rch.getD j 0#64 ≠ 0#64 →
      let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (rmp.getD j 0#64).toNat
      let op := ndW s.outNd (5 * j)
      let w := ndW s.outNd (5 * j + 1)
      let (a', b', c') := remapArg rmp op (ndW s.outNd (5 * j + 2))
        (ndW s.outNd (5 * j + 3)) (ndW s.outNd (5 * j + 4))
      u32At bN db = op ∧ u32At bN (db + 1) = w ∧ u32At bN (db + 2) = a' ∧
      u32At bN (db + 3) = b' ∧ u32At bN (db + 4) = c') :
    ∃ outProg : BVLogicalExpr,
      BVProg.parse (bN.take retBv.toNat) = some outProg ∧
      ∀ env, outProg.eval env = eRoot.eval env := by
  let nv := u32At cfg.inBs 2
  let outSlice := bN.take retBv.toNat
  have hSliceLen : outSlice.length = 4 * (8 + 2 * nv + s.nc + 5 * live) := by
    dsimp only [outSlice]; rw [List.length_take, hTotB, Nat.min_eq_left (by omega)]
  have hU32Take : ∀ k, k < 8 + 2 * nv + s.nc + 5 * live → u32At outSlice k = u32At bN k :=
    fun k hk => u32At_take (by rw [hTotB]; omega)
  have hPre : ∀ j < 8, u32At outSlice j = u32At b7 j := fun j hj => by
    rw [hU32Take j (by omega), hNpre j (by unfold nodesOff; omega),
      hCpre j (by omega), hVhdr j hj]
  have hVOut : ∀ k < 2 * nv, u32At outSlice (8 + k) = u32At cfg.inBs (8 + k) := fun k hk => by
    rw [hU32Take (8 + k) (by omega), hNpre (8 + k) (by unfold nodesOff; omega),
      hCpre (8 + k) (by omega), hVcp k hk]
  have hCwOut : ∀ k < s.nc, u32At outSlice (cwordsOff nv + k) = (s.outCw.getD k 0#32).toNat :=
    fun k hk => by
      rw [hU32Take (cwordsOff nv + k) (by unfold cwordsOff; omega),
        hNpre (cwordsOff nv + k) (by unfold nodesOff cwordsOff; omega), hCcp k hk]
  have hNdOut : ∀ i < s.nn, rch.getD i 0#64 ≠ 0#64 →
      let db := nodesOff nv s.nc + 5 * (rmp.getD i 0#64).toNat
      let op := ndW s.outNd (5 * i)
      let w := ndW s.outNd (5 * i + 1)
      let (a', b', c') := remapArg rmp op (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
      u32At outSlice db = op ∧ u32At outSlice (db + 1) = w ∧ u32At outSlice (db + 2) = a' ∧
      u32At outSlice (db + 3) = b' ∧ u32At outSlice (db + 4) = c' := fun i hi hri => by
    have hlt := hRmpInv.ltLive i hi hri
    have ⟨e0, e1, e2, e3, e4⟩ := hNemit i hi hri
    dsimp only
    rw [hU32Take _ (by unfold nodesOff; omega),
      hU32Take _ (by unfold nodesOff; omega),
      hU32Take _ (by unfold nodesOff; omega),
      hU32Take _ (by unfold nodesOff; omega),
      hU32Take _ (by unfold nodesOff; omega)]
    exact ⟨e0, e1, e2, e3, e4⟩
  have hValidOut : ValidBVP1 outSlice :=
    dce_validBVP1 hCfg hInv hRootLt hRootGet hRchRoot hClosed hRmpInv hSliceLen
      (by rw [hPre 0 (by omega)]; exact hHdr7.1)
      (by rw [hPre 1 (by omega)]; exact hHdr7.2.1)
      (by rw [hPre 2 (by omega)]; exact hHdr7.2.2.1)
      (by rw [hPre 3 (by omega)]; exact hHdr7.2.2.2.1)
      (by rw [hPre 4 (by omega)]; exact hHdr7.2.2.2.2.1)
      (by rw [hPre 5 (by omega)]; exact hHdr7.2.2.2.2.2)
      hVOut hNdOut
  obtain ⟨_, _, _, outProg, hP⟩ := validBVP1_parse hValidOut
  have hEqRoot := dce_parse_equiv hCfg hInv hClosed hRmpInv hP
    (by rw [hPre 2 (by omega)]; exact hHdr7.2.2.1)
    (by rw [hPre 3 (by omega)]; exact hHdr7.2.2.2.1)
    (by rw [hPre 4 (by omega)]; exact hHdr7.2.2.2.2.1)
    hVOut hCwOut hNdOut outRoot.toNat hRootLt hRchRoot
  have hRootEq : outProg = eRoot := by
    have h1 := hP.root_get
    rw [show u32At outSlice 5 = (rmp.getD outRoot.toNat 0#64).toNat by
      rw [hPre 5 (by omega)]; exact hHdr7.2.2.2.2.2, hEqRoot, hRootGet] at h1
    cases h1; rfl
  exact ⟨outProg, hP.parse_eq, fun env => by rw [hRootEq]⟩


/-! ## 4. Main C0 WP Proof for `rw_dce_pack` -/

set_option maxHeartbeats 2400000 in
public theorem rw_dce_pack_wp (Γ : Env)
    (hRd : Γ.Has "rw_rd32" rwRd32Spec)
    (hWr : Γ.Has "rw_wr32" rwWr32Spec) :
    ∀ xs m Q X, rwDcePackSpec xs m Q X → Func.wp Γ rw_dce_pack_body xs m Q X := by
  rintro ⟨stPtr, outPtr, outCap, outRoot, ⟨⟩⟩ mem Q X
    ⟨cfg, s, eRoot, outBs, R, rfl, hCfg, hInv, hRootLt, hRootGet, hCapEq, hOutFit, hm, hQ⟩
  unfold Func.wp rw_dce_pack_body
  have hNdCapLt := hCfg.ndCapLt; have hCwCapLt := hCfg.cwCapLt
  have hNnLe := hInv.nnLe; have hNcLe := hInv.ncLe
  have hNdLen := hInv.outNdLen; have hCwLen := hInv.outCwLen
  have hOk0Len := hInv.ok0Len; have hOk1Len := hInv.ok1Len
  have hInTot := hCfg.inValid.total_len
  have hInFit : cfg.inBs.length < 2 ^ 60 := Nat.lt_trans hCfg.inLenLt (by decide)
  have hBox : DcePackCtx cfg s eRoot outPtr outBs R Q := ⟨hCfg, hInv, hQ⟩
  let nv := u32At cfg.inBs 2
  have hNvLt : nv < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 2
  clear hCfg hInv hQ
  have hNnPos : 0 < s.nn := by omega
  have hRoot64 : (BitVec.setWidth 64 outRoot).toNat = outRoot.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hNn64 : (BitVec.ofNat 64 s.nn).toNat = s.nn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: zero `reach` (`ok0`) and `remap` (`ok1`)
      refine wp_dce_zero_loop hNdCapLt hNnLe hOk0Len hOk1Len hNn64 rfl rfl
        (by unfold RwMem rwStWords; framecalc using hm)
        fun reach remap m1 hRLen hMLen hm1 => ?_
      -- Set `reach[outRoot] = 1` and run Loop 2 (backward reachability)
      refine wp_dce_set_reach1 hNdCapLt hRLen (by omega : outRoot.toNat < cfg.ndCap) rfl hm1
        fun reach0 m1' hR0Len _hM0 hR0Root _hN0 hm1' => ?_
      refine wp_while (ts := [i64]) (x0 := BitVec.ofNat 64 s.nn) (fun r : BitVec 64 => (r, ()))
        (fun r m2 => r.toNat ≤ s.nn ∧
          ∃ rch : List (BitVec 64), rch.length = cfg.ndCap ∧
            rch.getD outRoot.toNat 0#64 ≠ 0#64 ∧ ReachClosed s rch r.toNat ∧
            (RwMem cfg { s with ok0 := rch, ok1 := remap } ⋆
              bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m2)
        (fun r => r.toNat) ?_
        (by exact ⟨by omega, reach0, hR0Len, hR0Root, fun _ h1 h2 => by omega, hm1'⟩)
      intro _J2 r m2 ⟨hr_le, rch, hRchLen, hRchRoot, hClosed, hm2⟩ _hJ2
      unfold RwMem rwStWords at hm2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hr_pos : 0 < r.toNat := hc
            let r1 := r - 1#64
            have hr1_nat : r1.toNat = r.toNat - 1 := by
              dsimp only [r1]; rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
            have hr1_lt : r1.toNat < s.nn := by omega
            obtain ⟨hr8, hmr8'⟩ := idx64_mul8 hNdCapLt (by omega : r1.toNat < cfg.ndCap)
            obtain ⟨hrd0, hrm0, _, _, hrd2, hrm2, hrd3, hrm3, hrd4, hrm4⟩ :=
              idx64_mul5_4 hNdCapLt (by omega : r1.toNat < cfg.ndCap)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state (ts := []) (fun _ : Unit => ())
                  (fun _ mB => ∃ rch', rch'.length = cfg.ndCap ∧
                    (∀ k, rch.getD k 0#64 ≠ 0#64 → rch'.getD k 0#64 ≠ 0#64) ∧
                    (∀ k, r1.toNat ≤ k → k < s.nn → rch'.getD k 0#64 = rch.getD k 0#64) ∧
                    (rch'.getD r1.toNat 0#64 ≠ 0#64 → ReachNodeAt s.outNd r1.toNat rch') ∧
                    (RwMem cfg { s with ok0 := rch', ok1 := remap } ⋆
                      bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) mB) ?_ ?_
                · intro _JB _ mB ⟨rch', h1, h2, h3, h4, h5⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      obtain ⟨hlt, hle, hrt, hcl⟩ :=
                        dce_reach_step_done hr1_nat hr_pos hr_le hRchRoot hClosed h2 h3 h4
                      exact ⟨hlt, hle, rch', h1, hrt, hcl, h5⟩
                · intro JB hJB
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        dsimp only at *
                        have hWf := hBox.hInv.nodeWf r1.toNat hr1_lt
                        have hop_nat := outNd_idx_toNat (outNd := s.outNd) hrd0 (by omega)
                        have ha_nat := outNd_idx_toNat (outNd := s.outNd) hrd2 (by omega)
                        have hb_nat := outNd_idx_toNat (outNd := s.outNd) hrd3 (by omega)
                        have hc_nat := outNd_idx_toNat (outNd := s.outNd) hrd4 (by omega)
                        have hm2R : (RwMem cfg { s with ok0 := rch, ok1 := remap } ⋆
                            bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) m2 := by
                          unfold RwMem rwStWords; framecalc using hm2
                        refine wp_fwd_group (fun _ _ h => h) fun JB0 hJB0 => ?_
                        dsimp only
                        refine wp_dce_op_dispatch (ts := []) (J := JB0)
                          (fwd := fun K _ => Expr.jump K ())
                          (by rw [hop_nat]; exact hWf.1) (fun _ _ _ h => h) ?_ ?_ ?_ ?_ ?_
                        · intro h2
                          have hb_lt := (hWf.2.2.2.1 (by rw [← hop_nat, h2])).1
                          refine wp_dce_set_reach1 hNdCapLt hRchLen (by rw [hb_nat]; omega)
                            rfl hm2R fun r1' m' hL1 hM1 hS1 hN1 hm' => ?_
                          sym => fsteps_nogrp; ftactic =>
                          exact hJB () m' ⟨r1', hL1, hM1,
                            fun k hk1 _ => hN1 k (by rw [hb_nat]; omega),
                            fun _ => reachNodeAt_ext (by rw [← hop_nat, h2])
                              (by rw [← hb_nat]; exact hS1), hm'⟩
                        · intro K hK h2op
                          exact wp_dce_reach_bin hNdCapLt hNnLe hRchLen hr1_lt hWf ha_nat hb_nat
                            (hop_nat ▸ h2op) rfl hm2R (hJB ())
                            (fun mB h => hK () mB (hJB0 () mB h))
                        · intro _K _hK h1op
                          have ha_lt :=
                            dce_un_child_lt hWf (by rw [← hop_nat]; exact h1op)
                          refine wp_dce_set_reach1 hNdCapLt hRchLen (by rw [ha_nat]; omega)
                            rfl hm2R fun r1' m' hL1 hM1 hS1 hN1 hm' => ?_
                          sym => fsteps_nogrp; ftactic =>
                          exact hJB () m' ⟨r1', hL1, hM1,
                            fun k hk1 _ => hN1 k (by rw [ha_nat]; omega),
                            fun _ => reachNodeAt_un (by rw [← hop_nat]; exact h1op)
                              (by rw [← ha_nat]; exact hS1), hm'⟩
                        · intro K hK h31
                          exact wp_dce_reach_ite hNdCapLt hNnLe hRchLen hr1_lt hWf
                            ha_nat hb_nat hc_nat (by rw [← hop_nat, h31]) rfl hm2R (hJB ())
                            (fun mB h => hK () mB (hJB0 () mB h))
                        · intro K hK h0c
                          exact hK () m2 (hJB0 () m2 (hJB () m2
                            ⟨rch, hRchLen, fun _ h => h, fun _ _ _ => rfl,
                              fun _ => reachNodeAt_zero (by rw [← hop_nat]; exact h0c),
                              hm2R⟩))
                    · ftactic =>
                        have hz : rch.getD r1.toNat 0#64 = 0#64 := by
                          have hr8' :
                              (18446744073709551615 + r.toNat) * 8 %
                                18446744073709551616 / 8 = r1.toNat := by omega
                          have h : rch[r1.toNat]'(by omega) = 0#64 := by simpa [hr8'] using hc
                          rw [← ok_getElem_eq_getD (by omega)]; exact h
                        exact hJB () m2 ⟨rch, hRchLen, fun _ h => h, fun _ _ _ => rfl,
                          fun hne => absurd hz hne,
                          by unfold RwMem rwStWords; framecalc using hm2⟩
        · ftactic =>
            -- Loop 2 done (`r = 0`): run Loop 3 (prefix sum `remap` & `live`)
            have hr0 : r.toNat = 0 := by
              have h : ¬ (0#64).toNat < r.toNat := hc; simp at h; omega
            rw [hr0] at hClosed
            refine wp_dce_remap_loop hNdCapLt hNnLe hRchLen hMLen hNn64 rfl rfl
              (by unfold RwMem rwStWords; framecalc using hm2)
              fun p19 rmp m3 hRmpLen hRmpInv hm3 => ?_
            rcases p19 with ⟨_iBv, liveBv, ⟨⟩⟩
            dsimp only at hRmpInv ⊢
            unfold RwMem rwStWords at hm3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hBox.hQ 0#64 rch rmp outBs m3 hRchLen hRmpLen rfl
                    (by unfold RwMem rwStWords; framecalc using hm3) (fun h => (h rfl).elim)
              · ftactic =>
                  exact hBox.hQ 0#64 rch rmp outBs m3 hRchLen hRmpLen rfl
                    (by unfold RwMem rwStWords; framecalc using hm3) (fun h => (h rfl).elim)
              · ftactic =>
                  exact hBox.hQ 0#64 rch rmp outBs m3 hRchLen hRmpLen rfl
                    (by unfold RwMem rwStWords; framecalc using hm3) (fun h => (h rfl).elim)
              · ftactic =>
                  -- Bounds ok -> write 8 header words + Loop 4 + Loop 5 + Loop 6
                  rename_i h_capOk _h_ptrNe
                  let live := liveBv.toNat
                  have hLiveLe : live ≤ s.nn := hRmpInv.liveLe
                  obtain ⟨_h2nv, hcwOff64, hndOff64, _hTotW, hTotB⟩ :=
                    dce_hdr_arith hNvLt (by omega : s.nc < 0x0FFFFFFF)
                      (by omega : live < 0x0FFFFFFF) (rfl : liveBv.toNat = live)
                  have hTotLe : 4 * (8 + 2 * nv + s.nc + 5 * live) ≤ outBs.length := by
                    have h : ¬ outCap.toNat <
                        ((8#64 + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) +
                          BitVec.ofNat 64 s.nc + liveBv * 5#64) <<<
                            (2 : BitVec 64)).toNat := h_capOk
                    rw [hCapEq, hTotB] at h; omega
                  refine wp_dce_hdr_vars hRd hWr hNdCapLt hCwCapLt hNnLe hNcLe hInTot.symm hInFit
                    hOutFit hRootLt hRchRoot hRmpLen hRmpInv hTotLe rfl rfl rfl rfl
                    (by unfold RwMem rwStWords; framecalc using hm3)
                    fun b7 bV mV hbVLen hHdr7 hVhdr hVcp hmV => ?_
                  have hnc64 : (BitVec.ofNat 64 s.nc).toNat = s.nc := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  unfold RwMem rwStWords at hmV
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_dce_cws_loop hWr hCwCapLt hNcLe hCwLen hOutFit hbVLen hTotLe
                        hnc64 hcwOff64 rfl (by unfold RwMem rwStWords; framecalc using hmV)
                        fun bC mC hbCLen hCpre hCcp hmC => ?_
                      -- Loop 6: emit `live` remapped nodes & return `tot_bytes`
                      let sMem := RwMem cfg { s with ok0 := rch, ok1 := rmp }
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_while (ts := [i64]) (x0 := 0#64)
                            (fun i2 : BitVec 64 => (i2, ()))
                            (fun i2 mN => i2.toNat ≤ s.nn ∧
                              ∃ bN : List UInt8, bN.length = outBs.length ∧
                                (∀ j < nodesOff nv s.nc, u32At bN j = u32At bC j) ∧
                                (∀ j < i2.toNat, rch.getD j 0#64 ≠ 0#64 →
                                  let db :=
                                    nodesOff nv s.nc + 5 * (rmp.getD j 0#64).toNat
                                  let op := ndW s.outNd (5 * j)
                                  let w := ndW s.outNd (5 * j + 1)
                                  let (a', b', c') :=
                                    remapArg rmp op (ndW s.outNd (5 * j + 2))
                                      (ndW s.outNd (5 * j + 3))
                                      (ndW s.outNd (5 * j + 4))
                                  u32At bN db = op ∧ u32At bN (db + 1) = w ∧
                                  u32At bN (db + 2) = a' ∧ u32At bN (db + 3) = b' ∧
                                  u32At bN (db + 4) = c') ∧
                                (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆
                                  bytes outPtr bN ⋆ R) mN)
                            (fun i2 => s.nn - i2.toNat) ?_
                            (by exact ⟨by simp, bC, hbCLen, fun _ _ => rfl,
                                  fun _ h => by simp at h, hmC⟩)
                          intro _J6 i2 mN ⟨_hi2_le, bN, hbNLen, hNpre, hNemit, hmN⟩ _hJ6
                          unfold sMem RwMem rwStWords at hmN; dsimp only at hmN
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hi2_lt : i2.toNat < s.nn := by rw [← hNn64]; exact hc
                                obtain ⟨hi2_8, hmi2_8⟩ :=
                                  idx64_mul8 hNdCapLt (by omega : i2.toNat < cfg.ndCap)
                                have hi2_1 : (i2 + 1).toNat = i2.toNat + 1 := by
                                  rw [BitVec.toNat_add,
                                    show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_state (ts := []) (fun _ : Unit => ())
                                      (fun _ mE => ∃ bE : List UInt8,
                                        bE.length = outBs.length ∧
                                        (∀ j < nodesOff nv s.nc, u32At bE j = u32At bC j) ∧
                                        (∀ j < i2.toNat + 1, rch.getD j 0#64 ≠ 0#64 →
                                          let db :=
                                            nodesOff nv s.nc + 5 * (rmp.getD j 0#64).toNat
                                          let op := ndW s.outNd (5 * j)
                                          let w := ndW s.outNd (5 * j + 1)
                                          let (a', b', c') :=
                                            remapArg rmp op (ndW s.outNd (5 * j + 2))
                                              (ndW s.outNd (5 * j + 3))
                                              (ndW s.outNd (5 * j + 4))
                                          u32At bE db = op ∧ u32At bE (db + 1) = w ∧
                                          u32At bE (db + 2) = a' ∧ u32At bE (db + 3) = b' ∧
                                          u32At bE (db + 4) = c') ∧
                                        (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆
                                          bytes outPtr bE ⋆ R) mE) ?_ ?_
                                    · intro _JE _ mE ⟨bE, hEL, hEpre, hEem, hmE⟩
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact ⟨by rw [hi2_1]; omega, by rw [hi2_1]; omega,
                                            bE, hEL, hEpre, by rw [hi2_1]; exact hEem, hmE⟩
                                    · intro JE hJE
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hri2 : rch.getD i2.toNat 0#64 ≠ 0#64 := by
                                              have h8' :
                                                  i2.toNat * 8 % 18446744073709551616 / 8 =
                                                    i2.toNat := by omega
                                              have h : rch[i2.toNat]'(by omega) ≠ 0#64 := by
                                                simpa [h8'] using hc
                                              rw [← ok_getElem_eq_getD (by omega)]; exact h
                                            have hWf := hBox.hInv.nodeWf i2.toNat hi2_lt
                                            have hCl :=
                                              hClosed i2.toNat (Nat.zero_le _) hi2_lt hri2
                                            obtain ⟨hd0, hm0, hd1, hm1', hd2, hm2',
                                                hd3, hm3', hd4, hm4'⟩ :=
                                              idx64_mul5_4 hNdCapLt
                                                (by omega : i2.toNat < cfg.ndCap)
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                have hop_n :=
                                                  outNd_idx_toNat (outNd := s.outNd) hd0 (by omega)
                                                have hw_n :=
                                                  outNd_idx_toNat (outNd := s.outNd) hd1 (by omega)
                                                have ha_n :=
                                                  outNd_idx_toNat (outNd := s.outNd) hd2 (by omega)
                                                have hb_n :=
                                                  outNd_idx_toNat (outNd := s.outNd) hd3 (by omega)
                                                have hc_n :=
                                                  outNd_idx_toNat (outNd := s.outNd) hd4 (by omega)
                                                have hmNR :
                                                    (sMem ⋆ bytes cfg.inPtr cfg.inBs ⋆
                                                      bytes outPtr bN ⋆ R) mN := by
                                                  unfold sMem RwMem rwStWords
                                                  framecalc using hmN
                                                refine wp_join_state (ts := [i32, i32, i32])
                                                  (fun p : BitVec 32 × BitVec 32 × BitVec 32 =>
                                                    (p.1, p.2.1, p.2.2, ()))
                                                  (fun p mR => mR = mN ∧
                                                    (p.1.toNat, p.2.1.toNat, p.2.2.toNat) =
                                                      remapArg rmp
                                                        (ndW s.outNd (5 * i2.toNat))
                                                        (ndW s.outNd (5 * i2.toNat + 2))
                                                        (ndW s.outNd (5 * i2.toNat + 3))
                                                        (ndW s.outNd (5 * i2.toNat + 4)))
                                                  ?_ ?_
                                                · intro _JR ⟨a', b', c'⟩ mR ⟨rfl, hArg⟩
                                                  exact wp_dce_emit_words
                                                    (pArgs := (a', b', c', ())) hWr hNdCapLt
                                                    hCwCapLt hNnLe hNcLe hOutFit hbNLen hi2_lt
                                                    hri2 hRmpLen hLiveLe hRmpInv hTotLe rfl
                                                    hndOff64 hop_n hw_n hArg hNpre hNemit hmNR
                                                    (fun mE hE => hJE () mE hE)
                                                · intro JR hJR
                                                  dsimp only
                                                  refine wp_dce_op_dispatch
                                                    (ts := [i32, i32, i32]) (J := JR)
                                                    (fwd := fun K p =>
                                                      Expr.jump K
                                                        (Arg.var p.1, Arg.var p.2.1,
                                                          Arg.var p.2.2.1, ()))
                                                    (by rw [hop_n]; exact hWf.1)
                                                    (fun _ _ _ h => h) ?_ ?_ ?_ ?_ ?_
                                                  · intro h2
                                                    have hb_lt :=
                                                      (hWf.2.2.2.1 (by rw [← hop_n, h2])).1
                                                    have hrb := hCl.1 (by rw [← hop_n, h2])
                                                    refine wp_dce_load_remap32 hNdCapLt hNnLe
                                                      hLiveLe hRmpLen hRmpInv
                                                      (by rw [hb_n]; omega)
                                                      (by rw [hb_n]; exact hrb) rfl hmNR
                                                      fun vb hvb => ?_
                                                    sym => fsteps_nogrp; ftactic =>
                                                    refine hJR (_, vb.fst, _) mN ⟨rfl, ?_⟩
                                                    rw [hvb, ha_n, hb_n, hc_n, ← hop_n, h2]
                                                    exact (remapArg_extract rmp _ _ _).symm
                                                  · intro K hK h2op
                                                    have h2' := hop_n ▸ h2op
                                                    exact wp_dce_remap_bin hNdCapLt hNnLe hLiveLe
                                                      hRmpLen hRmpInv hi2_lt hWf ha_n hb_n hc_n h2'
                                                      (hCl.2.1 h2').1 (hCl.2.1 h2').2 rfl hmNR
                                                      (fun p hp => hK _ mN (hJR p mN ⟨rfl, hp⟩))
                                                  · intro _K _hK h1op
                                                    have ha_lt := dce_un_child_lt hWf
                                                      (by rw [← hop_n]; exact h1op)
                                                    have hra :=
                                                      hCl.2.2.1 (by rw [← hop_n]; exact h1op)
                                                    refine wp_dce_load_remap32 hNdCapLt hNnLe
                                                      hLiveLe hRmpLen hRmpInv
                                                      (by rw [ha_n]; omega)
                                                      (by rw [ha_n]; exact hra) rfl hmNR
                                                      fun va hva => ?_
                                                    sym => fsteps_nogrp; ftactic =>
                                                    refine hJR (va.fst, _, _) mN ⟨rfl, ?_⟩
                                                    rw [hva, ha_n, hb_n, hc_n]
                                                    exact (remapArg_un rmp _ _ _ _
                                                      (by rw [← hop_n]; exact h1op)).symm
                                                  · intro K hK h31
                                                    have h31' : ndW s.outNd (5 * i2.toNat) =
                                                        opIte := by rw [← hop_n, h31]
                                                    have ⟨hra, hrb, hrc⟩ := hCl.2.2.2 h31'
                                                    exact wp_dce_remap_ite hNdCapLt hNnLe hLiveLe
                                                      hRmpLen hRmpInv hi2_lt hWf ha_n hb_n hc_n
                                                      h31' hra hrb hrc rfl hmNR
                                                      (fun p hp => hK _ mN (hJR p mN ⟨rfl, hp⟩))
                                                  · intro K hK h0c
                                                    refine hK _ mN
                                                      (hJR (_, _, _) mN ⟨rfl, ?_⟩)
                                                    rw [ha_n, hb_n, hc_n]
                                                    exact (remapArg_zero rmp _ _ _ _
                                                      (by rw [← hop_n]; exact h0c)).symm
                                        · ftactic =>
                                            have hri0 : rch.getD i2.toNat 0#64 = 0#64 := by
                                              have h8' :
                                                  i2.toNat * 8 % 18446744073709551616 / 8 =
                                                    i2.toNat := by omega
                                              have h : rch[i2.toNat]'(by omega) = 0#64 := by
                                                simpa [h8'] using hc
                                              rw [← ok_getElem_eq_getD (by omega)]; exact h
                                            refine hJE () mN ⟨bN, hbNLen, hNpre, ?_,
                                              by unfold sMem RwMem rwStWords
                                                 framecalc using hmN⟩
                                            intro j hj hrj
                                            have hne : j ≠ i2.toNat :=
                                              fun h => hrj (by rw [h]; exact hri0)
                                            exact hNemit j (by omega) hrj
                            · ftactic =>
                                have hi2_eq : i2.toNat = s.nn := by
                                  have h : ¬ i2.toNat < (BitVec.ofNat 64 s.nn).toNat := hc
                                  rw [hNn64] at h; omega
                                rw [hi2_eq] at hNemit
                                let retBv :=
                                  (8#64 + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) +
                                    BitVec.ofNat 64 s.nc + liveBv * 5#64) <<< (2 : BitVec 64)
                                refine hBox.hQ retBv rch rmp bN mN hRchLen hRmpLen hbNLen
                                  (by unfold RwMem rwStWords; framecalc using hmN) ?_
                                intro _
                                exact ⟨by rw [hTotB]; omega,
                                  dce_finalize hBox.hCfg hBox.hInv hRootLt hRootGet hRchRoot
                                    hClosed hRmpInv hTotB (by rw [hTotB]; omega) hHdr7 hVhdr
                                    hVcp hCpre hCcp hNpre hNemit⟩


end LeanQbe.T.Examples.Bitblast.Rewrite
