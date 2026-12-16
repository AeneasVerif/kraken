/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ShardFrontier`: WP Proofs for Sharded `L0C1` Functions (`<= std3`)

FrameCalc V2 WP proofs for the two zero-hash-assumption sharding primitives in
`bwen_l0_card_checker{,_avx512}.h`:
1. `l0c1_step_frontier_defer` (`OP_FRONTIER_DEFER`, `tag 16`): verifies `L0C1_FLAG_SHARD_DEFER`,
   `sp > 0`, `tile_cnt == 0`, `shard_id >= 1`, exact `expect_mm == stack_mm[sp - 1]`, and verbatim
   byte-by-byte equality of `stack_assign[sp - 1][0..p-1]` (plus zero padding), then pops the stack.
2. `l0c1_init_root_node`: initializes `stack[0]` from either `l0c1RootNode` (when `SHARD_INIT = 0`)
   or the validated `(init_mm, init_assign)` header tail (establishing `L0C1NodeWf`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ShardFrontier

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Nat Micro-Kit, BitVec & Unpacking Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
private theorem n_mod8_mul8_lt64 (x : Nat) : x % 8 * 8 < 64 :=
  Nat.mul_lt_mul_of_pos_right (Nat.mod_lt x (d_true rfl)) (d_true rfl)
private theorem n_le_align8 (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 : p + (p + 7) % 8 ≤ 8 * ((p + 7) / 8) + (p + 7) % 8 := by
    rw [Nat.div_add_mod]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt _ (d_true rfl))) p
  rw [Nat.mul_comm] at h1; exact Nat.le_of_add_le_add_right h1
private theorem n_align8_le_16392 {p : Nat} (hp : p ≤ 16384) : bwenAlign8 p ≤ 16392 :=
  Nat.le_trans
    (Nat.mul_le_mul_right 8 (Nat.div_le_div_right (c := 8) (Nat.add_le_add_right hp 7)))
    (d_true rfl)

private theorem bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_ushr3_toNat (x : BitVec 64) : (x >>> 3#64).toNat = x.toNat / 8 := by
  have h : (x >>> 3#64).toNat = x.toNat >>> 3 := by
    change (x >>> (3#64).toNat).toNat = _; simp [BitVec.toNat_ushiftRight]
  rw [h, Nat.shiftRight_eq_div_pow]

private theorem bv64_and7_toNat (x : BitVec 64) : (x &&& 7#64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_byte_unpack_eq (w j : BitVec 64) :
    BitVec.setWidth 8 ((w >>> ((j &&& 7#64) * 8#64)) &&& 255#64) =
      BitVec.truncate 8 (w >>> ((j.toNat % 8) * 8)) := by
  have hm : ((j &&& 7#64) * 8#64).toNat = (j.toNat % 8) * 8 := by
    rw [BitVec.toNat_mul, bv64_and7_toNat]
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (Nat.lt_trans (n_mod8_mul8_lt64 j.toNat) (d_true rfl))]
  have hsh : w >>> ((j &&& 7#64) * 8#64) = w >>> ((j.toNat % 8) * 8) := by
    change w >>> ((j &&& 7#64) * 8#64).toNat = _; rw [hm]
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem bv8_and255_eq_truncate (w : BitVec 64) (sh : Nat) :
    BitVec.setWidth 8 ((w >>> sh) &&& 255) = BitVec.truncate 8 (w >>> sh) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  have h255 : (255 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 8 < 2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 32))] at h'
  exact BitVec.eq_of_toNat_eq h'

private theorem bv8_lt3_cases (s : BitVec 8) (h : s.toNat < 3) :
    s = 0#8 ∨ s = 1#8 ∨ s = 2#8 := by
  match h0 : s.toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h0)
  | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h0))
  | 2 => exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h0))
  | _ + 3 => exact absurd (h0 ▸ h) (Nat.not_lt_of_ge (Nat.le_add_left 3 _))

private theorem bv8_mp_sub3_eq (s : BitVec 8) (hge : 3 ≤ s.toNat) (hlt : (s - 3#8).toNat < 64) :
    s.toNat - 3 < 64 ∧ s = BitVec.ofNat 8 (3 + (s.toNat - 3)) ∧ (s - 3#8).toNat = s.toNat - 3 := by
  have hsub : (s - 3#8).toNat = s.toNat - 3 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ s.toNat; exact hge))]; rfl
  refine ⟨hsub ▸ hlt, ?_, hsub⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.add_sub_of_le hge, Nat.mod_eq_of_lt s.isLt]

private theorem bv8_mp_inj {g1 g2 : Fin 64}
    (h : BitVec.ofNat 8 (3 + g1.val) = BitVec.ofNat 8 (3 + g2.val)) : g1 = g2 := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left g1.isLt 3) (d_true rfl : 3 + 64 < 2 ^ 8)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left g2.isLt 3) (d_true rfl : 3 + 64 < 2 ^ 8))]
    at h'
  exact Fin.ext (Nat.add_left_cancel h')

private theorem bv64_bit_one_of_ne_zero (mm : BitVec 64) (g : Nat)
    (hne : ((mm >>> g) &&& 1#64) ≠ 0#64) : ((mm >>> g) &&& 1#64) = 1#64 := by
  have hlt : (((mm >>> g) &&& 1#64)).toNat < 2 := by
    rw [BitVec.toNat_and]
    have h1 : (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (d_true rfl)
  have hnz : (((mm >>> g) &&& 1#64)).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
  exact BitVec.eq_of_toNat_eq (Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.pos_of_ne_zero hnz))

private theorem bwenAlign8_div8_mul8 (p : Nat) : bwenAlign8 p / 8 * 8 = bwenAlign8 p := by
  unfold bwenAlign8; rw [Nat.mul_div_cancel _ (d_true rfl)]

private theorem n_div8_lt_of_lt_align8 {j p : Nat} (hj : j < bwenAlign8 p) :
    j / 8 < bwenAlign8 p / 8 :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm (bwenAlign8 p / 8) 8 ▸ (bwenAlign8_div8_mul8 p).symm ▸ hj)

private theorem i8_row_take_len' {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  rw [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left
    (Nat.le_sub_of_add_le' (Nat.succ_mul r stride ▸ Nat.mul_le_mul_right stride hr))

private theorem i8_row_take_getD' {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

private theorem l0c1_root_node_wf {p : Nat} (flags : BitVec 64) (compId : Fin p → Nat) :
    L0C1NodeWf flags compId (l0c1RootNode p) := by
  refine ⟨fun _ => Or.inl rfl, fun _ g _ _ h1 _ => ?_⟩
  exfalso; have h := congrArg BitVec.toNat h1
  simp only [l0c1RootNode, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left g.isLt 3) (d_true rfl))] at h
  exact Nat.ne_of_lt (Nat.add_pos_left (d_true rfl) g.val) h

/-! ## 2. Pure Loop-2 Invariant & Step Lemmas for `l0c1_init_root_node` -/

private def InitLoop2Inv (p md : Nat) (flags initMm : BitVec 64) (compId : Fin p → Nat)
    (certWs : List (BitVec 64)) (posBase jLim : Nat)
    (sa : List (BitVec 8)) (mc : List (BitVec 64)) : Prop :=
  sa.length = md * bwenAlign8 p ∧ mc.length = l0c1TileB * 64 ∧
  (∀ k : Fin p, k.val < jLim → sa.getD k.val 0#8 = l0c1ByteOfWords certWs (posBase + 1) k.val) ∧
  (∀ k : Fin p, k.val < jLim →
    sa.getD k.val 0#8 = 0#8 ∨ sa.getD k.val 0#8 = 1#8 ∨ sa.getD k.val 0#8 = 2#8 ∨
    ∃ g : Fin 64, sa.getD k.val 0#8 = BitVec.ofNat 8 (3 + g.val) ∧
      ((initMm >>> g.val) &&& 1#64) = 1#64) ∧
  (l0c1HasCompDist flags = true →
    ∀ (g : Fin 64) (k : Fin p), k.val < jLim →
      sa.getD k.val 0#8 = BitVec.ofNat 8 (3 + g.val) →
      mc.getD g.val 0#64 = BitVec.ofNat 64 (compId k + 1))

private theorem initLoop2_step_pad {p md : Nat} {flags initMm : BitVec 64} {compId : Fin p → Nat}
    {certWs : List (BitVec 64)} {posBase j : Nat} {sa : List (BitVec 8)} {mc : List (BitVec 64)}
    (hInv : InitLoop2Inv p md flags initMm compId certWs posBase j sa mc) (hge : p ≤ j) :
    InitLoop2Inv p md flags initMm compId certWs posBase (j + 1) sa mc :=
  ⟨hInv.1, hInv.2.1,
   fun k _ => hInv.2.2.1 k (Nat.lt_of_lt_of_le k.isLt hge),
   fun k _ => hInv.2.2.2.1 k (Nat.lt_of_lt_of_le k.isLt hge),
   fun hcd g k _ => hInv.2.2.2.2 hcd g k (Nat.lt_of_lt_of_le k.isLt hge)⟩

private theorem initLoop2_step_lt3 {p md : Nat} {flags initMm : BitVec 64} {compId : Fin p → Nat}
    {certWs : List (BitVec 64)} {posBase j : Nat} {sa : List (BitVec 8)} {mc : List (BitVec 64)}
    {s : BitVec 8}
    (hInv : InitLoop2Inv p md flags initMm compId certWs posBase j sa mc)
    (hjp : j < p) (hSaGe : p ≤ sa.length)
    (hsEq : s = l0c1ByteOfWords certWs (posBase + 1) j) (hsLt : s.toNat < 3) :
    InitLoop2Inv p md flags initMm compId certWs posBase (j + 1) (sa.set j s) mc := by
  obtain ⟨hsaL, hmcL, hB, hT, hC⟩ := hInv
  have hjSa : j < sa.length := Nat.lt_of_lt_of_le hjp hSaGe
  refine ⟨by simp [hsaL], hmcL, fun k hk => ?_, fun k hk => ?_, fun hcd g k hk hkg => ?_⟩
  · rw [list_set_getD_eq _ _ _ _ _ hjSa]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact hsEq
    · simp only [hkj, ↓reduceIte]; exact hB k (n_lt_succ_ne hk hkj)
  · rw [list_set_getD_eq _ _ _ _ _ hjSa]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      rcases bv8_lt3_cases s hsLt with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
    · simp only [hkj, ↓reduceIte]; exact hT k (n_lt_succ_ne hk hkj)
  · rw [list_set_getD_eq _ _ _ _ _ hjSa] at hkg
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte] at hkg
      exfalso; have h := congrArg BitVec.toNat hkg
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left g.isLt 3)
          (d_true rfl : 3 + 64 < 2 ^ 8))] at h
      exact Nat.not_lt_of_ge (Nat.le_add_right 3 g.val) (h ▸ hsLt)
    · simp only [hkj, ↓reduceIte] at hkg; exact hC hcd g k (n_lt_succ_ne hk hkj) hkg

private theorem initLoop2_step_mp_nocd {p md : Nat} {flags initMm : BitVec 64}
    {compId : Fin p → Nat} {certWs : List (BitVec 64)} {posBase j mg : Nat}
    {sa : List (BitVec 8)} {mc : List (BitVec 64)} {s : BitVec 8}
    (hInv : InitLoop2Inv p md flags initMm compId certWs posBase j sa mc)
    (hNoCd : l0c1HasCompDist flags = false) (hjp : j < p) (hSaGe : p ≤ sa.length)
    (hsEq : s = l0c1ByteOfWords certWs (posBase + 1) j)
    (hmg64 : mg < 64) (hsMg : s = BitVec.ofNat 8 (3 + mg))
    (hBit1 : ((initMm >>> mg) &&& 1#64) = 1#64) :
    InitLoop2Inv p md flags initMm compId certWs posBase (j + 1) (sa.set j s) (mc.set mg 1#64) := by
  obtain ⟨hsaL, hmcL, hB, hT, _⟩ := hInv
  have hjSa : j < sa.length := Nat.lt_of_lt_of_le hjp hSaGe
  refine ⟨by simp [hsaL], by simp [hmcL], fun k hk => ?_, fun k hk => ?_,
    fun hcd => by rw [hNoCd] at hcd; cases hcd⟩
  · rw [list_set_getD_eq _ _ _ _ _ hjSa]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact hsEq
    · simp only [hkj, ↓reduceIte]; exact hB k (n_lt_succ_ne hk hkj)
  · rw [list_set_getD_eq _ _ _ _ _ hjSa]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact Or.inr (Or.inr (Or.inr ⟨⟨mg, hmg64⟩, hsMg, hBit1⟩))
    · simp only [hkj, ↓reduceIte]; exact hT k (n_lt_succ_ne hk hkj)

private theorem initLoop2_step_mp_cd_set {p md : Nat} {flags initMm cid1 : BitVec 64}
    {compId : Fin p → Nat} {certWs : List (BitVec 64)} {posBase j mg : Nat}
    {sa : List (BitVec 8)} {mc : List (BitVec 64)} {s : BitVec 8}
    (hInv : InitLoop2Inv p md flags initMm compId certWs posBase j sa mc)
    (_hCd : l0c1HasCompDist flags = true) (hCompLt : ∀ k : Fin p, compId k < p) (hp16k : p ≤ 16384)
    (hjp : j < p) (hSaGe : p ≤ sa.length)
    (hsEq : s = l0c1ByteOfWords certWs (posBase + 1) j)
    (hmg64 : mg < 64) (hsMg : s = BitVec.ofNat 8 (3 + mg))
    (hBit1 : ((initMm >>> mg) &&& 1#64) = 1#64)
    (hMc0 : mc.getD mg 0#64 = 0#64) (hCidEq : cid1 = BitVec.ofNat 64 (compId ⟨j, hjp⟩ + 1)) :
    InitLoop2Inv p md flags initMm compId certWs posBase (j + 1)
      (sa.set j s) (mc.set mg cid1) := by
  obtain ⟨hsaL, hmcL, hB, hT, hC⟩ := hInv
  have hmc1024 : mc.length = 1024 := by rw [hmcL]; unfold l0c1TileB; decide
  have hjSa : j < sa.length := Nat.lt_of_lt_of_le hjp hSaGe
  refine ⟨by simp [hsaL], by simp [hmcL], fun k hk => ?_, fun k hk => ?_,
    fun hcd g k hk hkg => ?_⟩
  · rw [list_set_getD_eq _ _ _ _ _ hjSa]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact hsEq
    · simp only [hkj, ↓reduceIte]; exact hB k (n_lt_succ_ne hk hkj)
  · rw [list_set_getD_eq _ _ _ _ _ hjSa]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact Or.inr (Or.inr (Or.inr ⟨⟨mg, hmg64⟩, hsMg, hBit1⟩))
    · simp only [hkj, ↓reduceIte]; exact hT k (n_lt_succ_ne hk hkj)
  · rw [list_set_getD_eq _ _ _ _ _ hjSa] at hkg
    rw [list_set_getD_eq _ _ _ _ _ (hmc1024 ▸ Nat.lt_trans hmg64 (d_true rfl))]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte] at hkg
      rw [hsMg] at hkg
      have hgg : g = ⟨mg, hmg64⟩ := (bv8_mp_inj hkg).symm
      subst hgg; simp only [↓reduceIte, hCidEq]
      rw [show (⟨j, hjp⟩ : Fin p) = k from (Fin.ext hkj).symm]
    · simp only [hkj, ↓reduceIte] at hkg
      by_cases hgg : g.val = mg
      · exfalso
        have hprev := hC hcd g k (n_lt_succ_ne hk hkj) hkg
        rw [hgg, hMc0] at hprev
        have h0 := congrArg BitVec.toNat hprev
        have hck := hCompLt k
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hck hp16k))
            (d_true rfl : 16384 + 1 < 2 ^ 64))] at h0
        exact Nat.succ_ne_zero _ h0.symm
      · simp only [hgg, ↓reduceIte]; exact hC hcd g k (n_lt_succ_ne hk hkj) hkg

private theorem initLoop2_step_mp_cd_keep {p md : Nat} {flags initMm : BitVec 64}
    {compId : Fin p → Nat} {certWs : List (BitVec 64)} {posBase j mg : Nat}
    {sa : List (BitVec 8)} {mc : List (BitVec 64)} {s : BitVec 8}
    (hInv : InitLoop2Inv p md flags initMm compId certWs posBase j sa mc)
    (hjp : j < p) (hSaGe : p ≤ sa.length)
    (hsEq : s = l0c1ByteOfWords certWs (posBase + 1) j)
    (hmg64 : mg < 64) (hsMg : s = BitVec.ofNat 8 (3 + mg))
    (hBit1 : ((initMm >>> mg) &&& 1#64) = 1#64)
    (hMcEq : mc.getD mg 0#64 = BitVec.ofNat 64 (compId ⟨j, hjp⟩ + 1)) :
    InitLoop2Inv p md flags initMm compId certWs posBase (j + 1) (sa.set j s) mc := by
  obtain ⟨hsaL, hmcL, hB, hT, hC⟩ := hInv
  have hjSa : j < sa.length := Nat.lt_of_lt_of_le hjp hSaGe
  refine ⟨by simp [hsaL], hmcL, fun k hk => ?_, fun k hk => ?_, fun hcd g k hk hkg => ?_⟩
  · rw [list_set_getD_eq _ _ _ _ _ hjSa]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact hsEq
    · simp only [hkj, ↓reduceIte]; exact hB k (n_lt_succ_ne hk hkj)
  · rw [list_set_getD_eq _ _ _ _ _ hjSa]
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact Or.inr (Or.inr (Or.inr ⟨⟨mg, hmg64⟩, hsMg, hBit1⟩))
    · simp only [hkj, ↓reduceIte]; exact hT k (n_lt_succ_ne hk hkj)
  · rw [list_set_getD_eq _ _ _ _ _ hjSa] at hkg
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte] at hkg
      rw [hsMg] at hkg
      have hgg : g = ⟨mg, hmg64⟩ := (bv8_mp_inj hkg).symm
      subst hgg; rw [hMcEq]; rw [show (⟨j, hjp⟩ : Fin p) = k from (Fin.ext hkj).symm]
    · simp only [hkj, ↓reduceIte] at hkg; exact hC hcd g k (n_lt_succ_ne hk hkj) hkg

private theorem initLoop2_finish {p md : Nat} {flags initMm : BitVec 64} {compId : Fin p → Nat}
    {certWs : List (BitVec 64)} {posBase jLim : Nat} {sa : List (BitVec 8)}
    {mm0 mc : List (BitVec 64)}
    (hInit : l0c1HasShardInit flags = true)
    (hPosHdr : posBase = l0c1HdrWords + p + if l0c1HasCompDist flags then p else 0)
    (hMmEq : initMm = certWs.getD posBase 0#64)
    (hmd1 : 1 ≤ md) (hmmL : mm0.length = md) (hp16k : p ≤ 16384) (hjGe : p ≤ jLim)
    (hCompLt : l0c1HasCompDist flags = true → ∀ k : Fin p, compId k < p)
    (hInv : InitLoop2Inv p md flags initMm compId certWs posBase jLim sa mc) :
    decodeL0C1Node p (bwenAlign8 p) sa (mm0.set 0 initMm) 0 = l0c1InitNode p flags certWs ∧
    L0C1NodeWf flags compId (l0c1InitNode p flags certWs) := by
  obtain ⟨_, _, hB, hT, hC⟩ := hInv
  have hNodeEq : decodeL0C1Node p (bwenAlign8 p) sa (mm0.set 0 initMm) 0 =
      l0c1InitNode p flags certWs := by
    unfold l0c1InitNode decodeL0C1Node
    simp only [hInit, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    congr 1
    · funext k; rw [← hPosHdr]; exact hB k (Nat.lt_of_lt_of_le k.isLt hjGe)
    · rw [list_set_getD_eq _ _ _ _ _ (hmmL.symm ▸ hmd1)]; simp only [↓reduceIte, hMmEq, hPosHdr]
  refine ⟨hNodeEq, ?_⟩
  rw [← hNodeEq]
  refine ⟨fun k => ?_, fun hcd g k1 k2 hk1 hk2 => ?_⟩
  · unfold decodeL0C1Node; simp only [Nat.zero_mul, Nat.zero_add]
    rw [list_set_getD_eq _ _ _ _ _ (hmmL.symm ▸ hmd1)]; simp only [↓reduceIte]
    exact hT k (Nat.lt_of_lt_of_le k.isLt hjGe)
  · unfold decodeL0C1Node at hk1 hk2; simp only [Nat.zero_mul, Nat.zero_add] at hk1 hk2
    have h1 := hC hcd g k1 (Nat.lt_of_lt_of_le k1.isLt hjGe) hk1
    have h2 := hC hcd g k2 (Nat.lt_of_lt_of_le k2.isLt hjGe) hk2
    have h12 := congrArg BitVec.toNat (h1.symm.trans h2)
    have hd1 := hCompLt hcd k1; have hd2 := hCompLt hcd k2
    simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hd1 hp16k))
        (d_true rfl : 16384 + 1 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hd2 hp16k))
        (d_true rfl : 16384 + 1 < 2 ^ 64))] at h12
    exact Nat.succ.inj h12

/-! ## 3. Compact State Splits for `l0c1_step_frontier_defer` & `l0c1_init_root_node` -/

private def deferStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64,
      st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 192#64) [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents] ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    array64 (stPtr + 280#64) [st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

private abbrev deferStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' curP' lc' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 248#64) sp' ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
  cell64 (stPtr + 264#64) curP' ⋆ cell64 (stPtr + 272#64) lc' ⋆
  deferStShield stPtr st

fc_unfold deferStCells

private theorem l0c1StMem_split_defer (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      deferStCells stPtr st st.cert.err_code st.sp st.curPos st.leavesChecked := by
  unfold BwenL0C1StateMem deferStCells deferStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n,
    st.pColNormHi, st.pColNormOk]
  let a3 := [st.pStackAssign, st.pStackMm]
  let a4 := [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG,
    st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta]
  let a5 := [st.flags]
  let a6 := [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents]
  let a7 := [st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked]
  let a8 := [st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8) = _
  repeat rw [array64_append]
  have hl : a0.length = 4 ∧ a1.length = 1 ∧ a2.length = 7 ∧ a3.length = 2 ∧ a4.length = 9 ∧
      a5.length = 1 ∧ a6.length = 5 ∧ a7.length = 6 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 = cell64 (stPtr + 32#64) st.cert.err_code
      := by change (cell64 (stPtr + 32#64) st.cert.err_code ⋆ emp) = _; rw [sep_emp]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7))) a3 =
      (cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm) := by
    change (cell64 (stPtr + 96#64) st.pStackAssign ⋆
      (cell64 (stPtr + 96#64 + 8#64) st.pStackMm ⋆ emp)) = _
    rw [sep_emp, show stPtr + 96#64 + 8#64 = stPtr + 104#64 by rw [BitVec.add_assoc]; rfl]
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 9))) a5 =
      cell64 (stPtr + 184#64) st.flags := by
    change (cell64 (stPtr + 184#64) st.flags ⋆ emp) = _; rw [sep_emp]
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 9 + 1 + 5))) a7 =
      (cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
        cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
        cell64 (stPtr + 264#64) st.curPos ⋆ cell64 (stPtr + 272#64) st.leavesChecked) := by
    change (cell64 (stPtr + 232#64) st.stride ⋆
      (cell64 (stPtr + 232#64 + 8#64) st.poolLen ⋆
        (cell64 (stPtr + 232#64 + 8#64 + 8#64) st.sp ⋆
          (cell64 (stPtr + 232#64 + 8#64 + 8#64 + 8#64) st.tileCnt ⋆
            (cell64 (stPtr + 232#64 + 8#64 + 8#64 + 8#64 + 8#64) st.curPos ⋆
              (cell64 (stPtr + 232#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) st.leavesChecked ⋆
                emp)))))) = _
    rw [sep_emp, show stPtr + 232#64 + 8#64 = stPtr + 240#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 240#64 + 8#64 = stPtr + 248#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 248#64 + 8#64 = stPtr + 256#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 256#64 + 8#64 = stPtr + 264#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 264#64 + 8#64 = stPtr + 272#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sep_assoc]
  rw [hc1, hc3, hc5, hc7]
  change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 40#64) a2 ⋆ _ ⋆ array64 (stPtr + 112#64) a4 ⋆
    _ ⋆ array64 (stPtr + 192#64) a6 ⋆ _ ⋆ array64 (stPtr + 280#64) a8) = _
  sep_perm!

private theorem l0c1StMem_join_defer (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' curP' lc' : BitVec 64) :
    deferStCells stPtr st errC sp' curP' lc' =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC },
                  sp := sp', curPos := curP', leavesChecked := lc' } :=
  (l0c1StMem_split_defer stPtr
    { st with cert := { st.cert with err_code := errC },
              sp := sp', curPos := curP', leavesChecked := lc' }).symm

private def initStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64,
      st.pTileClG, st.pTileMpMax] ⋆
    array64 (stPtr + 168#64) [st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 200#64) [st.poolM, st.maxDepth, st.nComps, st.nEvents] ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    cell64 (stPtr + 256#64) st.tileCnt ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

private abbrev initStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' curP' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 192#64) st.cardK ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 248#64) sp' ⋆ cell64 (stPtr + 264#64) curP' ⋆
  initStShield stPtr st

fc_unfold initStCells

private theorem l0c1StMem_split_init (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      initStCells stPtr st st.cert.err_code st.sp st.curPos := by
  unfold BwenL0C1StateMem initStCells initStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n,
    st.pColNormHi, st.pColNormOk]
  let a3 := [st.pStackAssign, st.pStackMm]
  let a4 := [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax]
  let a5 := [st.pTileMpCnt]
  let a6 := [st.pCjBuf, st.pTmpBeta]
  let a7 := [st.flags, st.cardK]
  let a8 := [st.poolM, st.maxDepth, st.nComps, st.nEvents]
  let a9 := [st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos]
  let a10 := [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10) = _
  repeat rw [array64_append]
  have hl : a0.length = 4 ∧ a1.length = 1 ∧ a2.length = 7 ∧ a3.length = 2 ∧ a4.length = 6 ∧
      a5.length = 1 ∧ a6.length = 2 ∧ a7.length = 2 ∧ a8.length = 4 ∧ a9.length = 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 = cell64 (stPtr + 32#64) st.cert.err_code
      := by change (cell64 (stPtr + 32#64) st.cert.err_code ⋆ emp) = _; rw [sep_emp]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7))) a3 =
      (cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm) := by
    change (cell64 (stPtr + 96#64) st.pStackAssign ⋆
      (cell64 (stPtr + 96#64 + 8#64) st.pStackMm ⋆ emp)) = _
    rw [sep_emp, show stPtr + 96#64 + 8#64 = stPtr + 104#64 by rw [BitVec.add_assoc]; rfl]
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 6))) a5 =
      cell64 (stPtr + 160#64) st.pTileMpCnt := by
    change (cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ emp) = _; rw [sep_emp]
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 6 + 1 + 2))) a7 =
      (cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK) := by
    change (cell64 (stPtr + 184#64) st.flags ⋆
      (cell64 (stPtr + 184#64 + 8#64) st.cardK ⋆ emp)) = _
    rw [sep_emp, show stPtr + 184#64 + 8#64 = stPtr + 192#64 by rw [BitVec.add_assoc]; rfl]
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 6 + 1 + 2 + 2 + 4))) a9 =
      (cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
        cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
        cell64 (stPtr + 264#64) st.curPos) := by
    change (cell64 (stPtr + 232#64) st.stride ⋆
      (cell64 (stPtr + 232#64 + 8#64) st.poolLen ⋆
        (cell64 (stPtr + 232#64 + 8#64 + 8#64) st.sp ⋆
          (cell64 (stPtr + 232#64 + 8#64 + 8#64 + 8#64) st.tileCnt ⋆
            (cell64 (stPtr + 232#64 + 8#64 + 8#64 + 8#64 + 8#64) st.curPos ⋆ emp))))) = _
    rw [sep_emp, show stPtr + 232#64 + 8#64 = stPtr + 240#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 240#64 + 8#64 = stPtr + 248#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 248#64 + 8#64 = stPtr + 256#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 256#64 + 8#64 = stPtr + 264#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sep_assoc]
  rw [hc1, hc3, hc5, hc7, hc9]
  change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 40#64) a2 ⋆ _ ⋆ array64 (stPtr + 112#64) a4 ⋆
    _ ⋆ array64 (stPtr + 168#64) a6 ⋆ _ ⋆ array64 (stPtr + 200#64) a8 ⋆ _ ⋆
    array64 (stPtr + 272#64) a10) = _
  sep_perm!

private theorem l0c1StMem_join_init (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' curP' : BitVec 64) :
    initStCells stPtr st errC sp' curP' =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC }, sp := sp', curPos := curP' } :=
  (l0c1StMem_split_init stPtr
    { st with cert := { st.cert with err_code := errC }, sp := sp', curPos := curP' }).symm

/-! ## 4. WP Proof of `l0c1_step_frontier_defer` (`OP_FRONTIER_DEFER`, `tag 16`) -/

public section

theorem l0c1_step_frontier_defer_wp (Γ : Env) :
    ∀ xs m Q X, l0c1StepFrontierDeferSpec xs m Q X →
      Func.wp Γ l0c1_step_frontier_defer_body xs m Q X := by
  rintro ⟨pBV, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨n, p, certWs, st0, sb0, R, hm, hCertRo, hpEq, hp1, hpM, hclenEq, hclen58, hcurLe,
     hsbWf, hStrEq, hspLe, hmdLe, hlcWrap, hQ⟩
  unfold Func.wp l0c1_step_frontier_defer_body
  have hp16k : p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf := l0c1PtEq_refl st0
  have hStrGe : p ≤ bwenAlign8 p := n_le_align8 p
  have hStrLe : bwenAlign8 p ≤ 16392 := n_align8_le_16392 hp16k
  have hNawEq : (st0.stride >>> 3#64).toNat = bwenAlign8 p / 8 := by
    rw [bv64_ushr3_toNat, hStrEq]
  have hNawLe : bwenAlign8 p / 8 ≤ 2049 :=
    Nat.le_trans (Nat.div_le_div_right (c := 8) hStrLe) (d_true rfl)
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40 :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.le_trans hmdLe (Nat.add_le_add_right hp16k 2)) hStrLe) (d_true rfl)
  let Rbufs : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hmU : (deferStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos st0.leavesChecked ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := by
    unfold L0C1StateMem at hm; rw [l0c1StMem_split_defer] at hm
    dsimp only [Rbufs]; unfold Shield; fperm hm
  have hPack : ∀ (errC sp' curP' lc' : BitVec 64) (m' : Mem 64),
      (deferStCells stPtr st0 errC sp' curP' lc' ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m' →
      (L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC },
                   sp := sp', curPos := curP', leavesChecked := lc' } sb0 ⋆ R) m' := by
    intro errC sp' curP' lc' m' hm'
    unfold L0C1StateMem; rw [← l0c1StMem_join_defer stPtr st0 errC sp' curP' lc']
    dsimp only [Rbufs] at hm'; unfold Shield at hm'; fperm hm'
  have hErrRet : ∀ (m' : Mem 64),
      (deferStCells stPtr st0 8#64 st0.sp st0.curPos st0.leavesChecked ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m' → Q (false, ()) m' := fun m' hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 8#64 } } m'
      hPtSelf rfl rfl rfl hspLe (hPack 8#64 st0.sp st0.curPos st0.leavesChecked m' hm')
      (fun h => nomatch h)
  have hCertM : ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mem := by
    have h1 : (R ⋆ L0C1StateMem stPtr st0 sb0) mem := fperm% hm
    rcases sep_iff.mp h1 with ⟨m1, m2, rfl, hdisj, hR1, hS2⟩
    obtain ⟨Rw, hRw⟩ := hCertRo m1 hR1
    exact ⟨Rw ⋆ L0C1StateMem stPtr st0 sb0, by
      have h2 := sep_iff.mpr ⟨m1, m2, rfl, hdisj, hRw, hS2⟩; fperm h2⟩
  obtain ⟨Rw0, hRw0⟩ := hCertM
  clear hm
  have hcurLt58 : st0.curPos.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt (hclenEq ▸ hcurLe) hclen58
  have hEndAdd : (st0.curPos + 2#64 + (st0.stride >>> 3#64)).toNat =
      st0.curPos.toNat + 2 + bwenAlign8 p / 8 := by
    have h2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 :=
      bv64_add_toNat
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hcurLt58) 2) (d_true rfl))
    rw [bv64_add_toNat (h2 ▸ hNawEq ▸ Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_right (Nat.le_of_lt hcurLt58) 2) hNawLe) (d_true rfl)),
      h2, hNawEq]
  -- Guard 1: `(flags & 16) == 0 || sp == 0 || tile_cnt != 0 || pos + 2 + n_aw > clen_w`
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := []) (fun () => True)
        (fun _ () _ => by sym => fsteps_nogrp; tactic => exact hErrRet _ (by fperm))
        (fun Jg1 hJg1 => ?_)
      sym =>
        fsteps_nogrp
        · tactic => trivial
        · tactic => trivial
        · tactic => trivial
        · tactic => trivial
        · ftactic =>
            have hDefFlag : l0c1HasShardDefer st0.flags = true := by
              unfold l0c1HasShardDefer l0c1FlagShardDefer; simp only [bne_iff_ne]; assumption
            have hspPos : 0 < st0.sp.toNat :=
              Nat.pos_of_ne_zero fun h => (by assumption : st0.sp ≠ 0#64) (BitVec.eq_of_toNat_eq h)
            have htc0 : st0.tileCnt = 0#64 := by assumption
            have hEndFit : st0.curPos.toNat + 2 + bwenAlign8 p / 8 ≤ certWs.length :=
              hclenEq ▸ hStrEq ▸ hc
            have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le
                (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ _ from hspPos))]; rfl
            have hcur1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
              bv64_add1_toNat st0.curPos
                (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hcurLt58) 1) (d_true rfl))
            have hcp1Lt : st0.curPos.toNat + 1 < certWs.length :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) _)
                (Nat.le_trans (Nat.le_add_right _ _) hEndFit)
            have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
              Nat.lt_of_lt_of_le (Nat.sub_lt hspPos (d_true rfl)) hspLe
            -- Guard 2: `shard_id == 0 || exp_mm != stack_mm[sp - 1]`
            refine wp_join_same (ts := []) (fun () => True)
              (fun _ () _ => by sym => fsteps_nogrp; tactic => exact hErrRet _ (by fperm))
              (fun Jg2 hJg2 => ?_)
            sym =>
              fsteps_nogrp
              · tactic => trivial
              · tactic => trivial
              · ftactic =>
                  let ndTop := decodeL0C1Node p (bwenAlign8 p) sb0.stackAssignBs sb0.stackMmWs
                    (st0.sp.toNat - 1)
                  have hMmEq : ndTop.mm = certWs.getD (st0.curPos.toNat + 1) 0#64 := by
                    have hEq : certWs[st0.curPos.toNat + 1]'hcp1Lt =
                        sb0.stackMmWs[st0.sp.toNat - 1]'(hMmL ▸ hspM1Lt) := by assumption
                    dsimp only [ndTop, decodeL0C1Node]
                    rw [← getElem_eq_getD sb0.stackMmWs 0#64 (hMmL ▸ hspM1Lt) rfl, ← hEq,
                      getElem_eq_getD certWs 0#64 hcp1Lt rfl]
                  have hTopSp := array_i8_row_split (base := st0.pStackAssign)
                    (rBV := st0.sp - 1#64) (sBV := st0.stride)
                    hSaL (hspm1 ▸ hspM1Lt) hStrEq hProdStack
                  let topRow := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
                    bwenAlign8 p)).take (bwenAlign8 p)
                  have htopL : topRow.length = bwenAlign8 p := i8_row_take_len' hSaL hspM1Lt
                  let RtopRest : Mem 64 → Prop :=
                    Shield (array (t := i8) st0.pStackAssign
                      (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 p)) ⋆
                      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64
                        ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p))
                        (sb0.stackAssignBs.drop
                          ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p)))
                  have hmTop : (deferStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos
                        st0.leavesChecked ⋆
                      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
                        topRow ⋆ RtopRest ⋆
                      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := by
                    rw [hTopSp, hspm1] at hmU; dsimp only [topRow, RtopRest]; unfold Shield
                    fperm hmU
                  clear hmU
                  have hErrTop : ∀ m', (deferStCells stPtr st0 8#64 st0.sp st0.curPos
                        st0.leavesChecked ⋆
                      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
                        topRow ⋆ RtopRest ⋆
                      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m' →
                      Q (false, ()) m' := fun m' hm' => hErrRet m' (by
                    dsimp only [topRow, RtopRest] at hm'; unfold Shield at hm'
                    rw [hTopSp, hspm1]; fperm hm')
                  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
                  have hlc1 : (st0.leavesChecked + 1#64).toNat = st0.leavesChecked.toNat + 1 :=
                    bv64_add1_toNat st0.leavesChecked (Nat.lt_trans hlcWrap (d_true rfl))
                  refine wp_loop_inv_same (m := mem) (ts := [i64])
                    (fun (jBV, ()) => jBV.toNat ≤ bwenAlign8 p ∧
                      ∀ k : Fin p, k.val < jBV.toNat →
                        ndTop.raw k = l0c1ByteOfWords certWs (st0.curPos.toNat + 2) k.val)
                    (fun (jBV, ()) => bwenAlign8 p - jBV.toNat)
                    (fun Jl hJl => by
                      sym => fsteps; tactic =>
                        exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
                    (fun Jl (jBV, ()) ⟨hjLe, hEqSo⟩ ih => ?_)
                  by_cases hjDone : bwenAlign8 p ≤ jBV.toNat
                  · have hRawEq : ∀ k : Fin p,
                        ndTop.raw k = l0c1ByteOfWords certWs (st0.curPos.toNat + 2) k.val :=
                      fun k =>
                        hEqSo k (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.isLt hStrGe) hjDone)
                    have hNdEq : ndTop = l0c1DeferNodeAt p certWs st0.curPos.toNat := by
                      show L0C1Node.mk ndTop.raw ndTop.mm =
                        l0c1DeferNodeAt p certWs st0.curPos.toNat
                      unfold l0c1DeferNodeAt; congr 1; funext k; exact hRawEq k
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        let stFin : BwenL0C1StateStruct :=
                          { st0 with sp := st0.sp - 1#64,
                                     leavesChecked := st0.leavesChecked + 1#64,
                                     curPos := st0.curPos + 2#64 + (st0.stride >>> 3#64) }
                        refine hQ true stFin _ hPtSelf rfl rfl rfl
                          (by dsimp only [stFin]; rw [hspm1]; exact Nat.le_of_lt hspM1Lt) ?_
                          fun _ =>
                          ⟨hDefFlag, hspPos, htc0,
                           by dsimp only [stFin]; exact hspm1,
                           by dsimp only [stFin]; exact hlc1,
                           by dsimp only [stFin]; rw [hEndAdd]
                              simp [l0c1OpBodyWords, Nat.add_assoc],
                           by dsimp only [stFin]; rw [hEndAdd, hclenEq]; exact hEndFit,
                           by rw [hStrEq]; exact hNdEq⟩
                        refine hPack st0.cert.err_code (st0.sp - 1#64)
                          (st0.curPos + 2#64 + (st0.stride >>> 3#64))
                          (st0.leavesChecked + 1#64) _ ?_
                        rw [hTopSp, hspm1]; dsimp only [topRow, RtopRest] at *;
                        unfold Shield at *; fperm
                  · have hjLt : jBV.toNat < bwenAlign8 p := Nat.lt_of_not_ge hjDone
                    have hj1 := bv64_add1_toNat jBV
                      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hjLt hStrLe))
                        (d_true rfl))
                    have hDivLt : jBV.toNat / 8 < bwenAlign8 p / 8 := n_div8_lt_of_lt_align8 hjLt
                    have hCwLt : st0.curPos.toNat + jBV.toNat / 8 + 2 < certWs.length :=
                      Nat.add_right_comm _ _ _ ▸
                        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hDivLt _) hEndFit
                    sym =>
                      fsteps
                      · tactic => exact hErrTop _ (by fperm)
                      · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
                      · tactic =>
                          have hEqB : BitVec.setWidth 32
                              (BitVec.setWidth 8
                                ((certWs[st0.curPos.toNat + jBV.toNat / 8 + 2]'hCwLt >>>
                                  (jBV.toNat % 8 * 8)) &&& 255)) =
                              BitVec.setWidth 32 (topRow[jBV.toNat]'(htopL ▸ hjLt)) := by assumption
                          have hbEq := bv8_eq_of_setWidth32_eq hEqB
                          rw [bv8_and255_eq_truncate,
                            getElem_eq_getD certWs 0#64 hCwLt rfl,
                            getElem_eq_getD topRow 0#8 (htopL ▸ hjLt) rfl] at hbEq
                          dsimp only [topRow] at hbEq
                          rw [i8_row_take_getD' hjLt, Nat.add_right_comm] at hbEq
                          refine ⟨hj1 ▸ hjLt, fun k hk => ?_⟩
                          rw [hj1] at hk
                          by_cases hkj : k.val = jBV.toNat
                          · dsimp only [ndTop, decodeL0C1Node]; rw [hkj, ← hbEq]; rfl
                          · exact hEqSo k (n_lt_succ_ne hk hkj)
                      · tactic => exact hErrTop _ (by fperm)
                      · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
                      · tactic =>
                          refine ⟨hj1 ▸ hjLt, fun k _ => ?_⟩
                          have hjp : p ≤ jBV.toNat :=
                            Nat.le_of_not_lt (hpEq ▸ (by assumption : ¬jBV.toNat < pBV.toNat))
                          exact hEqSo k (Nat.lt_of_lt_of_le k.isLt hjp)

/-! ## 5. WP Proof of `l0c1_init_root_node` (`L0C1_FLAG_SHARD_INIT`) -/

private theorem bv8_lt3_of_setWidth32 {s : BitVec 8} (h : (BitVec.setWidth 32 s).toNat < 3) :
    s.toNat < 3 := by
  simpa only [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans s.isLt (by decide : 2 ^ 8 < 2 ^ 32))] using h

private theorem bv8_ge3_of_not_lt {s : BitVec 8} (h : ¬ (BitVec.setWidth 32 s).toNat < 3) :
    3 ≤ s.toNat :=
  Nat.le_of_not_lt fun hlt => h (by
    simpa only [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans s.isLt (by decide : 2 ^ 8 < 2 ^ 32))] using hlt)

private theorem bv8_zext32_sub3_zext64_toNat (s : BitVec 8) (hge : 3 ≤ s.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 s - 3)).toNat = s.toNat - 3 := by
  have hs : (BitVec.setWidth 32 s).toNat = s.toNat := by
    simp only [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans s.isLt (by decide : 2 ^ 8 < 2 ^ 32))]
  have hsub : (BitVec.setWidth 32 s - 3).toNat = s.toNat - 3 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hs]; change 3 ≤ s.toNat; exact hge)), hs]
    rfl
  rw [BitVec.toNat_setWidth, hsub,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans s.isLt (d_true rfl)))]

private theorem bv8_sub3_lt64_zext {s : BitVec 8} (hge : 3 ≤ s.toNat)
    (h : ¬ 64 ≤ (BitVec.setWidth 64 (BitVec.setWidth 32 s - 3)).toNat) :
    (s - 3#8).toNat < 64 := by
  rw [bv8_zext32_sub3_zext64_toNat s hge] at h
  have hsub : (s - 3#8).toNat = s.toNat - 3 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ s.toNat; exact hge))]; rfl
  exact hsub ▸ Nat.lt_of_not_ge h

private theorem bv8_sub3_lt64 {s : BitVec 8} (h : ¬ 64 ≤ (BitVec.setWidth 64 (s - 3#8)).toNat) :
    (s - 3#8).toNat < 64 := by
  have h1 : (BitVec.setWidth 64 (s - 3#8)).toNat = (s - 3#8).toNat := by
    simp only [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (s - 3#8).isLt (by decide : 2 ^ 8 < 2 ^ 64))]
  exact Nat.lt_of_not_ge (h1 ▸ h)

private theorem bv8_sub3_setWidth64_toNat (s : BitVec 8) :
    (BitVec.setWidth 64 (s - 3#8)).toNat = (s - 3#8).toNat := by
  simp only [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (s - 3#8).isLt (by decide : 2 ^ 8 < 2 ^ 64))]

private c0_subexpr! initRootLoop2Sub from l0c1_init_root_node_body at
  [to_jnz 1, jnzT, to_jnz 1, jnzF, to_loop 2]

private c0_subexpr! initRootLoop2CdSub from initRootLoop2Sub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]

private theorem init_root_loop2_cd_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {compPtr stPtr initMm jBV mgBV : BitVec 64} {sB : BitVec 8}
    {P : UnifiedProb} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {sa : List (BitVec 8)} {mc2 : List (BitVec 64)}
    {Rbufs R : Mem 64 → Prop} {m2 : Mem 64} {JmpOut : Cont []}
    (hp16k : P.p ≤ 16384) (hjp : jBV.toNat < P.p) (hSaGe : P.p ≤ sa.length)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p ∧
      ∀ j : Fin P.p, (compWs.getD j.val 0#64).toNat < P.p)
    (hsaL : sa.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hmc2L : mc2.length = l0c1TileB * 64)
    (hmgEq : mgBV.toNat = sB.toNat - 3) (hmg64 : sB.toNat - 3 < 64)
    (hsMg : sB = BitVec.ofNat 8 (3 + (sB.toNat - 3)))
    (hBit1 : ((initMm >>> (sB.toNat - 3)) &&& 1#64) = 1#64)
    (hByteUnpack : sB = l0c1ByteOfWords certWs (st0.curPos.toNat + 1) jBV.toNat)
    (hRc2Fn : l0c1HasCompDist st0.flags = true → ∃ Rc2, (array64 compPtr compWs ⋆ Rc2) m2)
    (hm2 : (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
      array (t := i8) st0.pStackAssign sa ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileMpCnt mc2 ⋆ Rbufs ⋆ R) m2)
    (hInv2 : InitLoop2Inv P.p st0.maxDepth.toNat st0.flags initMm
      (fun j : Fin P.p => if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
      certWs st0.curPos.toNat jBV.toNat sa mc2)
    (hJmpOut : ∀ mW, (∃ mc' : List (BitVec 64),
      (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) mW ∧
      InitLoop2Inv P.p st0.maxDepth.toNat st0.flags initMm
        (fun j : Fin P.p => if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
        certWs st0.curPos.toNat (jBV.toNat + 1) (sa.set jBV.toNat sB) mc') → JmpOut () mW)
    (hErr : ∀ sa' mc' mE, sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      mc'.length = l0c1TileB * 64 →
      (initStCells stPtr st0 8#64 st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) mE → Q (false, ()) mE) :
    wp Γ Q X
      (initRootLoop2CdSub compPtr stPtr ((st0.flags &&& 2#64) != 0#64) jBV (JmpOut, ()) mgBV) m2
    := by
  unfold initRootLoop2CdSub
  let compId : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  have hmc1024 : mc2.length = 1024 := by rw [hmc2L]; unfold l0c1TileB; decide
  have hCompLt : l0c1HasCompDist st0.flags = true → ∀ k : Fin P.p, compId k < P.p := fun hcd k => by
    dsimp only [compId]; simp only [hcd, ↓reduceIte]; exact (hcompL hcd).2 k
  refine wp_join_group (ts := [])
    (fun () mW => ∃ mc' : List (BitVec 64),
      (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) mW ∧
      InitLoop2Inv P.p st0.maxDepth.toNat st0.flags initMm compId
        certWs st0.curPos.toNat (jBV.toNat + 1) (sa.set jBV.toNat sB) mc')
    (fun _ () mW h => by sym => fsteps_nogrp; tactic => exact h)
    (fun Jcd hJcd => ?_)
  by_cases hCd : l0c1HasCompDist st0.flags = true
  · obtain ⟨Rc2, hRc2⟩ := hRc2Fn hCd
    have hCompLen2 : compWs.length = P.p := (hcompL hCd).1
    have hCdB : ((st0.flags &&& 2#64) != 0#64) = true := hCd
    have hmgMc : mgBV.toNat < mc2.length :=
      hmc1024 ▸ hmgEq ▸ Nat.lt_trans hmg64 (d_true rfl)
    have hCidEq : compWs[jBV.toNat]'(hCompLen2 ▸ hjp) + 1#64 =
        BitVec.ofNat 64 (compId ⟨jBV.toNat, hjp⟩ + 1) := by
      apply BitVec.eq_of_toNat_eq
      have hcj : (compWs.getD jBV.toNat 0#64).toNat < P.p := (hcompL hCd).2 ⟨jBV.toNat, hjp⟩
      have hcjLt : (compWs.getD jBV.toNat 0#64).toNat + 1 < 2 ^ 64 :=
        Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hcj hp16k)) (d_true rfl)
      rw [getElem_eq_getD compWs 0#64 (hCompLen2 ▸ hjp) rfl, bv64_add_toNat hcjLt]
      dsimp only [compId]; simp only [hCd, ↓reduceIte]
      change (compWs.getD jBV.toNat 0#64).toNat + 1 = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcjLt]
    rw [hCdB]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [])
          (fun () mW => ∃ mc' : List (BitVec 64),
            (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
              array (t := i8) st0.pStackAssign sa ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
              array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) mW ∧
            InitLoop2Inv P.p st0.maxDepth.toNat st0.flags initMm compId
              certWs st0.curPos.toNat (jBV.toNat + 1) (sa.set jBV.toNat sB) mc')
          (fun _ () mW h => by sym => fsteps_nogrp; tactic => exact h)
          (fun Jpr hJpr => ?_)
        sym =>
          fsteps_nogrp
          · tactic =>
              have hMc0 : mc2.getD (sB.toNat - 3) 0#64 = 0#64 := by
                have h1 : mc2[mgBV.toNat]'hmgMc = 0#64 := by assumption
                rw [getElem_eq_getD mc2 0#64 hmgMc rfl, hmgEq] at h1; exact h1
              exact ⟨mc2.set (sB.toNat - 3) (compWs[jBV.toNat]'(hCompLen2 ▸ hjp) + 1#64),
                by subst_vars; rw [← hmgEq]; fperm!,
                initLoop2_step_mp_cd_set hInv2 hCd (hCompLt hCd) hp16k hjp hSaGe
                  hByteUnpack hmg64 hsMg hBit1 hMc0 hCidEq⟩
          · tactic => exact hErr sa mc2 _ hsaL hmc2L (by fperm)
          · tactic =>
              have hMcEq : mc2.getD (sB.toNat - 3) 0#64 =
                  BitVec.ofNat 64 (compId ⟨jBV.toNat, hjp⟩ + 1) := by
                have h1 : mc2[mgBV.toNat]'hmgMc =
                    compWs[jBV.toNat]'(hCompLen2 ▸ hjp) + 1#64 := by assumption
                rw [getElem_eq_getD mc2 0#64 hmgMc rfl, hmgEq] at h1
                rw [h1, hCidEq]
              exact ⟨mc2, hm2,
                initLoop2_step_mp_cd_keep hInv2 hjp hSaGe hByteUnpack hmg64 hsMg hBit1 hMcEq⟩
  · have hCdF : l0c1HasCompDist st0.flags = false := by
      cases h : l0c1HasCompDist st0.flags
      · rfl
      · exact absurd h hCd
    have hCdB : ((st0.flags &&& 2#64) != 0#64) = false := hCdF
    rw [hCdB]
    sym =>
      fsteps_nogrp
      tactic =>
        exact ⟨mc2.set (sB.toNat - 3) 1#64, by rw [← hmgEq]; fperm!,
          initLoop2_step_mp_nocd hInv2 hCdF hjp hSaGe hByteUnpack hmg64 hsMg hBit1⟩

private theorem init_root_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr clenW stPtr initMm : BitVec 64}
    {P : UnifiedProb} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {mc : List (BitVec 64)}
    {Rbufs R : Mem 64 → Prop} {m1 : Mem 64}
    (hpEq : pBV.toNat = P.p) (hp16k : P.p ≤ 16384)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p ∧
      ∀ j : Fin P.p, (compWs.getD j.val 0#64).toNat < P.p)
    (hclenEq : clenW.toNat = certWs.length) (_hclen58 : certWs.length < 2 ^ 58)
    (hcurHdr : st0.curPos.toNat = l0c1HdrWords + P.p +
      (if l0c1HasCompDist st0.flags then P.p else 0))
    (hInit : l0c1HasShardInit st0.flags = true)
    (hEndFit : st0.curPos.toNat + 1 + bwenAlign8 P.p / 8 ≤ certWs.length)
    (hEndAdd : (st0.curPos + 1#64 + (st0.stride >>> 3#64)).toNat =
      st0.curPos.toNat + 1 + bwenAlign8 P.p / 8)
    (hInitMmGet : initMm = certWs.getD st0.curPos.toNat 0#64)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hStrGe : P.p ≤ bwenAlign8 P.p)
    (hStrLe : bwenAlign8 P.p ≤ 16392) (hmd1 : 1 ≤ st0.maxDepth.toNat)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hSaGeStr : bwenAlign8 P.p ≤ st0.maxDepth.toNat * bwenAlign8 P.p)
    (hmcL : mc.length = l0c1TileB * 64) (hPtSelf : L0C1PtEq st0 st0)
    (_h0BV : ((0 : BitVec 64)).toNat = 0)
    (hmMc : (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileMpCnt mc ⋆ Rbufs ⋆ R) m1)
    (hMkWf : ∀ (sa' : List (BitVec 8)) (mm' mc' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      mm'.length = st0.maxDepth.toNat → mc'.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', stackMmWs := mm', tileMpCntWs := mc' })
    (hPack : ∀ (errC sp' curP' : BitVec 64) (sa' : List (BitVec 8)) (mm' mc' : List (BitVec 64))
      (m' : Mem 64),
      (initStCells stPtr st0 errC sp' curP' ⋆
        array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm mm' ⋆ array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) m' →
      (L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC }, sp := sp', curPos := curP' }
        { sb0 with stackAssignBs := sa', stackMmWs := mm', tileMpCntWs := mc' } ⋆ R) m')
    (hErr : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      (initStCells stPtr st0 8#64 st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m')
    (hGetRo : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) m' →
      (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m') ∧
      (l0c1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m'))
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st'.sp = 1#64 ∧
        st'.curPos.toNat = l0c1StreamStart P.p st0.flags ∧
        st'.curPos.toNat ≤ clenW.toNat ∧
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        decodeL0C1Node P.p st0.stride.toNat sb'.stackAssignBs sb'.stackMmWs 0 =
          l0c1InitNode P.p st0.flags certWs ∧
        L0C1NodeWf st0.flags compId (l0c1InitNode P.p st0.flags certWs)) →
      Q (ok, ()) m') :
    wp Γ Q X (initRootLoop2Sub pBV compPtr certWPtr stPtr st0.stride (st0.stride >>> 3)
      st0.curPos initMm ((st0.flags &&& 2) != 0)) m1 := by
  unfold initRootLoop2Sub
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hCompLt : l0c1HasCompDist st0.flags = true → ∀ k : Fin P.p, compId k < P.p := by
    intro hcd k; dsimp only [compId]; simp only [hcd, ↓reduceIte]; exact (hcompL hcd).2 k
  refine wp_loop_inv (ts := [i64, i64])
    (fun (k1BV, jBV, ()) m2 => ∃ (sa : List (BitVec 8)) (mc2 : List (BitVec 64)),
      (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc2 ⋆ Rbufs ⋆ R) m2 ∧
      jBV.toNat ≤ bwenAlign8 P.p ∧ k1BV.toNat ≤ jBV.toNat ∧
      InitLoop2Inv P.p st0.maxDepth.toNat st0.flags initMm compId certWs
        st0.curPos.toNat jBV.toNat sa mc2)
    (fun (_, jBV, ()) _ => bwenAlign8 P.p - jBV.toNat)
    (fun Jj hJj => by
      sym => fsteps; tactic =>
        exact ⟨sb0.stackAssignBs, mc, hmMc, Nat.zero_le _, Nat.zero_le _,
          hSaL, hmcL, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Jj (k1BV, jBV, ()) m2 ⟨sa, mc2, hm2, hjLe, hk1Le, hInv2⟩ ihj => ?_)
  have hsaL := hInv2.1; have hmc2L := hInv2.2.1
  have hSaGeP : P.p ≤ sa.length := hsaL ▸ Nat.le_trans hStrGe hSaGeStr
  have hmc2_1024 : mc2.length = 1024 := by rw [hmc2L]; unfold l0c1TileB; decide
  by_cases hjDone : bwenAlign8 P.p ≤ jBV.toNat
  · sym =>
      fsteps_nogrp
      · tactic => exact hErr sa mc2 _ hsaL hmc2L (by fperm)
      · ftactic =>
          refine wp_loop_inv (ts := [i64])
            (fun (g2BV, ()) m3 =>
              (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
                array (t := i8) st0.pStackAssign sa ⋆
                array64 st0.pStackMm sb0.stackMmWs ⋆
                array64 st0.pTileMpCnt mc2 ⋆ Rbufs ⋆ R) m3 ∧
              g2BV.toNat ≤ 64)
            (fun (g2BV, ()) _ => 64 - g2BV.toNat)
            (fun Jg2 hJg2 => by sym => fsteps; tactic => exact ⟨hm2, Nat.zero_le _⟩)
            (fun Jg2 (g2BV, ()) m3 ⟨hm3, hg2Le⟩ ihg2 => ?_)
          by_cases hg2Done : 64 ≤ g2BV.toNat
          · sym =>
              fsteps_nogrp
              tactic =>
                let mm' := sb0.stackMmWs.set 0 initMm
                let curP' := st0.curPos + 1#64 + (st0.stride >>> 3#64)
                have hmmL' : mm'.length = st0.maxDepth.toNat := by simp [mm', hMmL]
                obtain ⟨hNdEq, hNdWf⟩ := initLoop2_finish hInit hcurHdr hInitMmGet
                  hmd1 hMmL hp16k (Nat.le_trans hStrGe hjDone) hCompLt hInv2
                refine hQ true { st0 with sp := 1#64, curPos := curP' }
                  { sb0 with stackAssignBs := sa, stackMmWs := mm',
                             tileMpCntWs := mc2 } _
                  hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl
                  (hMkWf sa mm' mc2 hsaL hmmL' hmc2L)
                  (hPack st0.cert.err_code 1#64 curP' sa mm' mc2 _
                    (by dsimp only [mm']; fperm!))
                  (fun _ => ⟨rfl,
                    by dsimp only [curP']; rw [hEndAdd]; unfold l0c1StreamStart
                       simp only [hInit, ↓reduceIte, hcurHdr, Nat.add_assoc],
                    by dsimp only [curP']; rw [hEndAdd, hclenEq]; exact hEndFit,
                    by rw [hStrEq]; exact hNdEq, hNdWf⟩)
          · have hg2Lt : g2BV.toNat < 64 := Nat.lt_of_not_ge hg2Done
            have hg2_1 := bv64_add1_toNat g2BV (Nat.lt_trans (Nat.succ_lt_succ hg2Lt) (d_true rfl))
            sym =>
              fsteps
              · tactic => exact hErr sa mc2 _ hsaL hmc2L (by fperm)
              · tactic => rw [hg2_1]; exact n_sub_succ_lt hg2Lt
              · tactic => exact ⟨by fperm, hg2_1 ▸ hg2Lt⟩
              · tactic => rw [hg2_1]; exact n_sub_succ_lt hg2Lt
              · tactic => exact ⟨by fperm, hg2_1 ▸ hg2Lt⟩
  · have hjLt : jBV.toNat < bwenAlign8 P.p := Nat.lt_of_not_ge hjDone
    have hj1 := bv64_add1_toNat jBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hjLt hStrLe)) (d_true rfl))
    have hk1_1 := bv64_add1_toNat k1BV
      (Nat.lt_trans (Nat.succ_lt_succ
        (Nat.lt_of_le_of_lt hk1Le (Nat.lt_of_lt_of_le hjLt hStrLe))) (d_true rfl))
    have hDivLt : jBV.toNat / 8 < bwenAlign8 P.p / 8 := n_div8_lt_of_lt_align8 hjLt
    have hCwLt : st0.curPos.toNat + jBV.toNat / 8 + 1 < certWs.length :=
      Nat.add_right_comm _ _ _ ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hDivLt _) hEndFit
    obtain ⟨⟨Rw2, hRw2⟩, hRc2Fn⟩ := hGetRo sa mc2 m2 hm2
    let sB : BitVec 8 := BitVec.setWidth 8
      ((certWs[st0.curPos.toNat + jBV.toNat / 8 + 1]'hCwLt >>>
        (jBV.toNat % 8 * 8)) &&& 255)
    have hByteUnpack : sB = l0c1ByteOfWords certWs (st0.curPos.toNat + 1) jBV.toNat := by
      dsimp only [sB]
      rw [bv8_and255_eq_truncate, getElem_eq_getD certWs 0#64 hCwLt rfl,
        Nat.add_right_comm]; rfl
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i64])
          (fun (k1', ()) mN => ∃ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)),
            (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
              array (t := i8) st0.pStackAssign sa' ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆
              array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) mN ∧
            k1'.toNat ≤ jBV.toNat + 1 ∧
            InitLoop2Inv P.p st0.maxDepth.toNat st0.flags initMm compId certWs
              st0.curPos.toNat (jBV.toNat + 1) sa' mc')
          (fun _ (k1', ()) mN ⟨sa', mc', hmN, hk1', hInvN⟩ => by
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
              · tactic => exact ⟨sa', mc', hmN, hj1 ▸ hjLt,
                  by rw [hj1]; exact hk1', by rw [hj1]; exact hInvN⟩)
          (fun Jnext hJnext => ?_)
        sym =>
          fsteps_nogrp
          · -- `j >= p`, `s != 0`: reject
            tactic => exact hErr sa mc2 _ hsaL hmc2L (by fperm)
          · -- `j >= p`, `s == 0`: keep `sa, mc2`
            tactic =>
              exact ⟨sa, mc2, hm2, Nat.le_succ_of_le hk1Le,
                initLoop2_step_pad hInv2 (hpEq ▸ (by assumption : pBV.toNat ≤ jBV.toNat))⟩
          · -- `j < p`: inner join right before `st->stack_assign[j] = s`
            ftactic =>
              have hjp : jBV.toNat < P.p := Nat.lt_of_not_ge (hpEq ▸ hc)
              have hShMod : ((jBV &&& 7) * 8).toNat % 64 = jBV.toNat % 8 * 8 := by
                simp only [BitVec.toNat_mul, BitVec.toNat_and]
                have h7 : (7 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
                have h8 : (8 : BitVec 64).toNat = 8 := rfl
                rw [h7, h8, Nat.and_two_pow_sub_one_eq_mod,
                  Nat.mod_eq_of_lt (Nat.lt_trans (n_mod8_mul8_lt64 jBV.toNat) (d_true rfl)),
                  Nat.mod_eq_of_lt (n_mod8_mul8_lt64 jBV.toNat)]
              refine wp_join_group (ts := [i64])
                (fun (k1', ()) mW => ∃ mc' : List (BitVec 64),
                  (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
                    array (t := i8) st0.pStackAssign sa ⋆
                    array64 st0.pStackMm sb0.stackMmWs ⋆
                    array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) mW ∧
                  k1'.toNat ≤ jBV.toNat + 1 ∧
                  InitLoop2Inv P.p st0.maxDepth.toNat st0.flags initMm compId certWs
                    st0.curPos.toNat (jBV.toNat + 1) (sa.set jBV.toNat sB) mc')
                (fun _ (k1', ()) mW ⟨mc', hmW, hk1', hInvW⟩ => by
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact ⟨sa.set jBV.toNat sB, mc',
                        by subst_vars; dsimp only [sB]; rw [← hShMod]; fperm!, hk1', hInvW⟩)
                (fun Jwr hJwr => ?_)
              sym =>
                fsteps_nogrp
                · -- `s == 2` (`FIXED1`)
                  tactic =>
                    have hs2 : sB = 2#8 := bv8_eq_of_setWidth32_eq (by assumption)
                    exact ⟨mc2, hm2, hk1_1 ▸ Nat.succ_le_succ hk1Le, initLoop2_step_lt3 hInv2
                      hjp hSaGeP hByteUnpack (by rw [hs2]; decide)⟩
                · -- `s != 2`: join group for `else if (s >= 3) { ... }` before `Jwr`
                  ftactic =>
                    refine wp_join_group (ts := [])
                      (fun () mW => ∃ mc' : List (BitVec 64),
                        (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
                          array (t := i8) st0.pStackAssign sa ⋆
                          array64 st0.pStackMm sb0.stackMmWs ⋆
                          array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) mW ∧
                        InitLoop2Inv P.p st0.maxDepth.toNat st0.flags initMm compId certWs
                          st0.curPos.toNat (jBV.toNat + 1) (sa.set jBV.toNat sB) mc')
                      (fun _ () mW ⟨mc', hmW, hInvW⟩ => by
                        sym => fsteps_nogrp; tactic =>
                          exact ⟨mc', hmW, Nat.le_succ_of_le hk1Le, hInvW⟩)
                      (fun JmpOut hJmpOut => ?_)
                    sym =>
                      fsteps_nogrp
                      · -- `s >= 3` (`MUST_PICK(mg)`)
                        ftactic =>
                          refine wp_join_same (ts := []) (fun () => True)
                            (fun _ () _ => by sym => fsteps_nogrp; tactic =>
                              exact hErr sa mc2 _ hsaL hmc2L (by fperm))
                            (fun JmpErr hJmpErr => ?_)
                          sym =>
                            fsteps_nogrp
                            · tactic => trivial
                            · tactic => trivial
                            · ftactic =>
                                have hsNat : sB.toNat =
                                    (certWs[st0.curPos.toNat + jBV.toNat / 8 + 1]'hCwLt).toNat /
                                      2 ^ (jBV.toNat % 8 * 8) % 256 := by
                                  dsimp only [sB]
                                  simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
                                    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                                  have h255 : (255 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
                                  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
                                have hsGe3 : 3 ≤ sB.toNat := by rw [hsNat]; assumption
                                have hmg64 : sB.toNat - 3 < 64 := by rw [hsNat]; assumption
                                have hsMg : sB = BitVec.ofNat 8 (3 + (sB.toNat - 3)) := by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [BitVec.toNat_ofNat, Nat.add_sub_of_le hsGe3,
                                    Nat.mod_eq_of_lt sB.isLt]
                                have hBit1 : ((initMm >>> (sB.toNat - 3)) &&& 1#64) = 1#64 :=
                                  bv64_bit_one_of_ne_zero initMm _ (by rw [hsNat]; assumption)
                                have hmgEq : (BitVec.setWidth 64 (BitVec.setWidth 32
                                    (BitVec.setWidth 8 (certWs[st0.curPos.toNat + jBV.toNat / 8 +
                                      1]'hCwLt >>> (((jBV &&& 7) * 8).toNat % 64) &&& 255)) -
                                    3)).toNat = sB.toNat - 3 := by
                                  rw [hShMod]; exact bv8_zext32_sub3_zext64_toNat sB hsGe3
                                exact init_root_loop2_cd_wp (sB := sB) (JmpOut := JmpOut) hp16k hjp
                                  hSaGeP hcompL hsaL hmc2L hmgEq hmg64 hsMg hBit1
                                  hByteUnpack hRc2Fn hm2 hInv2
                                  (fun mW h => hJmpOut () mW h) hErr
                      · -- `s < 3` and `s != 2` (`UNDEC` or `FIXED0`)
                        tactic =>
                          have hsNat : sB.toNat =
                              (certWs[st0.curPos.toNat + jBV.toNat / 8 + 1]'hCwLt).toNat /
                                2 ^ (jBV.toNat % 8 * 8) % 256 := by
                            dsimp only [sB]
                            simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
                              BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                            have h255 : (255 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
                            rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
                          exact ⟨mc2, hm2, initLoop2_step_lt3 hInv2
                            hjp hSaGeP hByteUnpack (by rw [hsNat]; assumption)⟩

theorem l0c1_init_root_node_wp (Γ : Env) :
    ∀ xs m Q X, l0c1InitRootNodeSpec xs m Q X →
      Func.wp Γ l0c1_init_root_node_body xs m Q X := by
  rintro ⟨pBV, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨P, compWs, certWs, st0, sb0, R, hm, hRo, hpEq, hp1, hpM, hcompL, hclenEq, hclen58,
     hcurHdr, hcurLe, hsbWf, hStrEq, hmd1, hmdLe, hKLe, hQ⟩
  unfold Func.wp l0c1_init_root_node_body
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hStrLe : bwenAlign8 P.p ≤ 16392 := n_align8_le_16392 hp16k
  have hNawEq : (st0.stride >>> 3#64).toNat = bwenAlign8 P.p / 8 := by
    rw [bv64_ushr3_toNat, hStrEq]
  have hNawLe : bwenAlign8 P.p / 8 ≤ 2049 :=
    Nat.le_trans (Nat.div_le_div_right (c := 8) hStrLe) (d_true rfl)
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMcL1024 : sb0.tileMpCntWs.length = 1024 := by rw [hMcL]; unfold l0c1TileB; decide
  have hSaGeStr : bwenAlign8 P.p ≤ st0.maxDepth.toNat * bwenAlign8 P.p :=
    Nat.le_mul_of_pos_left _ hmd1
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let Rbufs : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hmU : (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ Rbufs ⋆ R) mem := by
    unfold L0C1StateMem at hm; rw [l0c1StMem_split_init] at hm
    dsimp only [Rbufs]; unfold Shield; fperm hm
  have hMkWf : ∀ (sa' : List (BitVec 8)) (mm' mc' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      mm'.length = st0.maxDepth.toNat → mc'.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', stackMmWs := mm', tileMpCntWs := mc' } := by
    intro sa' mm' mc' hsa hmm hmc
    refine ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsa, hmm,
      hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, hmc, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hPack : ∀ (errC sp' curP' : BitVec 64) (sa' : List (BitVec 8)) (mm' mc' : List (BitVec 64))
      (m' : Mem 64),
      (initStCells stPtr st0 errC sp' curP' ⋆
        array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm mm' ⋆ array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) m' →
      (L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC }, sp := sp', curPos := curP' }
        { sb0 with stackAssignBs := sa', stackMmWs := mm', tileMpCntWs := mc' } ⋆ R) m' := by
    intro errC sp' curP' sa' mm' mc' m' hm'
    unfold L0C1StateMem; rw [← l0c1StMem_join_init stPtr st0 errC sp' curP']
    dsimp only [Rbufs] at hm'; unfold Shield at hm'; fperm hm'
  have hErr : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      (initStCells stPtr st0 8#64 st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := fun sa' mc' m' hsa hmc hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } m'
      hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sa' sb0.stackMmWs mc' hsa hMmL hmc)
      (hPack 8#64 st0.sp st0.curPos sa' sb0.stackMmWs mc' m' hm') (fun h => nomatch h)
  have hGetRo : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ Rbufs ⋆ R) m' →
      (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m') ∧
      (l0c1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m') := by
    intro sa' mc' m' hm'
    have h1 : (R ⋆ (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
        array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ Rbufs)) m' := fperm% hm'
    rcases sep_iff.mp h1 with ⟨mR, mS, rfl, hdisj, hRm, hSm⟩
    obtain ⟨hRc0, hRw0⟩ := hRo mR hRm
    refine ⟨?_, fun hcd => ?_⟩
    · obtain ⟨Rw, hRw⟩ := hRw0
      exact ⟨Rw ⋆ _, by have h2 := sep_iff.mpr ⟨mR, mS, rfl, hdisj, hRw, hSm⟩; fperm h2⟩
    · obtain ⟨Rc, hRc⟩ := hRc0 hcd
      exact ⟨Rc ⋆ _, by have h2 := sep_iff.mpr ⟨mR, mS, rfl, hdisj, hRc, hSm⟩; fperm h2⟩
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  obtain ⟨Rw0, hRw0⟩ := (hGetRo sb0.stackAssignBs sb0.tileMpCntWs mem hmU).1
  clear hm
  have hcurLt58 : st0.curPos.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt (hclenEq ▸ hcurLe) hclen58
  sym =>
    fsteps_nogrp
    · tactic => exact hErr sb0.stackAssignBs sb0.tileMpCntWs _ hSaL hMcL (by fperm)
    · ftactic =>
        have hInit : l0c1HasShardInit st0.flags = true := by
          unfold l0c1HasShardInit l0c1FlagShardInit; simp only [bne_iff_ne]; assumption
        have hEndAdd : (st0.curPos + 1#64 + (st0.stride >>> 3#64)).toNat =
            st0.curPos.toNat + 1 + bwenAlign8 P.p / 8 := by
          have h1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
            bv64_add1_toNat st0.curPos
              (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hcurLt58) 1) (d_true rfl))
          rw [bv64_add_toNat (h1 ▸ hNawEq ▸ Nat.lt_of_le_of_lt
            (Nat.add_le_add (Nat.add_le_add_right (Nat.le_of_lt hcurLt58) 1) hNawLe) (d_true rfl)),
            h1, hNawEq]
        have hEndFit : st0.curPos.toNat + 1 + bwenAlign8 P.p / 8 ≤ certWs.length :=
          hclenEq ▸ hStrEq ▸ hc
        have hPosLt : st0.curPos.toNat < certWs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ _) hEndFit)
        let initMm := certWs[st0.curPos.toNat]'hPosLt
        have hInitMmGet : initMm = certWs.getD st0.curPos.toNat 0#64 :=
          getElem_eq_getD certWs 0#64 hPosLt rfl
        refine wp_loop_inv (ts := [i64])
          (fun (gBV, ()) m1 => ∃ mc : List (BitVec 64),
            (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
              array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆
              array64 st0.pTileMpCnt mc ⋆ Rbufs ⋆ R) m1 ∧
            mc.length = l0c1TileB * 64 ∧ gBV.toNat ≤ 64)
          (fun (gBV, ()) _ => 64 - gBV.toNat)
          (fun Jg hJg => by sym => fsteps; tactic =>
            exact ⟨sb0.tileMpCntWs, hmU, hMcL, Nat.zero_le _⟩)
          (fun Jg (gBV, ()) m1 ⟨mc, hmMc, hmcL, hgLe⟩ ihg => ?_)
        have hmc1024 : mc.length = 1024 := by rw [hmcL]; unfold l0c1TileB; decide
        by_cases hgDone : 64 ≤ gBV.toNat
        · sym =>
            fsteps_nogrp
            ftactic =>
              fsplit_wp (init_root_loop2_wp hpEq hp16k hcompL hclenEq hclen58 hcurHdr hInit
                hEndFit hEndAdd hInitMmGet hStrEq hStrGe hStrLe hmd1 hSaL hMmL hSaGeStr hmcL
                hPtSelf h0BV hmMc hMkWf hPack hErr hGetRo hQ)
        · have hgLt : gBV.toNat < 64 := Nat.lt_of_not_ge hgDone
          have hg1 := bv64_add1_toNat gBV (Nat.lt_trans (Nat.succ_lt_succ hgLt) (d_true rfl))
          sym =>
            fsteps_nogrp
            · tactic => rw [hg1]; exact n_sub_succ_lt hgLt
            · tactic => exact ⟨mc.set gBV.toNat 0#64, by fperm!, by simp [hmcL], hg1 ▸ hgLt⟩
    · -- Branch 2: `!is_init` -> zero `stack_assign[0..p-1]`, `stack_mm[0] = 0`, `sp = 1`
      ftactic =>
        have hNoInit : l0c1HasShardInit st0.flags = false := by
          unfold l0c1HasShardInit l0c1FlagShardInit
          have h0 : (st0.flags &&& 32#64) = 0#64 := by assumption
          simp [h0]
        refine wp_loop_inv (ts := [i64])
          (fun (jBV, ()) m' => ∃ sa : List (BitVec 8),
            (initStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
              array (t := i8) st0.pStackAssign sa ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆
              array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ Rbufs ⋆ R) m' ∧
            sa.length = st0.maxDepth.toNat * bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
            ∀ k : Fin P.p, k.val < jBV.toNat → sa.getD k.val 0#8 = 0#8)
          (fun (jBV, ()) _ => P.p - jBV.toNat)
          (fun Jl hJl => by
            sym => fsteps; tactic =>
              exact ⟨sb0.stackAssignBs, hmU, hSaL, Nat.zero_le _,
                fun _ h => absurd h (Nat.not_lt_zero _)⟩)
          (fun Jl (jBV, ()) m' ⟨sa, hmSa, hsaL, hjLe, hZero⟩ ih => ?_)
        by_cases hjDone : P.p ≤ jBV.toNat
        · sym =>
            fsteps_nogrp
            tactic =>
              let mm' := sb0.stackMmWs.set 0 0#64
              have hmmL' : mm'.length = st0.maxDepth.toNat := by simp [mm', hMmL]
              refine hQ true { st0 with sp := 1#64 }
                { sb0 with stackAssignBs := sa, stackMmWs := mm' } _
                hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl
                (hMkWf sa mm' sb0.tileMpCntWs hsaL hmmL' hMcL)
                (hPack st0.cert.err_code 1#64 st0.curPos sa mm' sb0.tileMpCntWs _
                  (by dsimp only [mm']; fperm!))
                (fun _ => ?_)
              refine ⟨rfl, by unfold l0c1StreamStart; simp [hNoInit, hcurHdr], hcurLe, ?_, ?_⟩
              · unfold l0c1InitNode; simp only [hNoInit, Bool.false_eq_true, ↓reduceIte]
                unfold decodeL0C1Node l0c1RootNode; congr 1
                · funext k; simp only [Nat.zero_mul, Nat.zero_add]
                  exact hZero k (Nat.lt_of_lt_of_le k.isLt hjDone)
                · dsimp only [mm']; rw [list_set_getD_eq _ _ _ _ _ (hMmL.symm ▸ hmd1)]; simp
              · unfold l0c1InitNode; simp only [hNoInit, Bool.false_eq_true, ↓reduceIte]
                exact l0c1_root_node_wf st0.flags compId
        · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
          have hj1 := bv64_add1_toNat jBV
            (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hjLt hp16k)) (d_true rfl))
          sym =>
            fsteps_nogrp
            · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
            · tactic =>
                refine ⟨sa.set jBV.toNat 0#8, by subst_vars; fperm!, by simp [hsaL], hj1 ▸ hjLt,
                  fun k hk => ?_⟩
                rw [hj1] at hk
                rw [list_set_getD_eq _ _ _ _ _
                  (hsaL ▸ Nat.lt_of_lt_of_le hjLt (Nat.le_trans hStrGe hSaGeStr))]
                by_cases hkj : k.val = jBV.toNat
                · simp [hkj]
                · simp only [hkj, ↓reduceIte]; exact hZero k (n_lt_succ_ne hk hkj)

end

#assert_std3 l0c1_step_frontier_defer_wp
#assert_std3 l0c1_init_root_node_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ShardFrontier
