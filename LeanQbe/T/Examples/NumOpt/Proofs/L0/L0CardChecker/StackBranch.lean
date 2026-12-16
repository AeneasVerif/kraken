/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.StackBranch`: WP Proofs for Functions 14–15 (`<= std3`)

Verifies `l0c1_step_branch` (`OP_BRANCH`) and `l0c1_step_sos1` (`OP_SOS1_BRANCH`, `OP_SOS1_SPLIT`,
`OP_SOS1_SINGLETON`) using `StepHelpers.{l0c1_poolInv_branch, l0c1_poolInv_sos1_branch,
l0c1_poolInv_sos1_split, l0c1_poolInv_sos1_singleton}`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackBranch

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Spec Src.L0CardChecker Proofs CheckerHelpers L0CardSpecs Specs FrameHelpers MathHelpers
open StepHelpers Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem n_lt_ne {k a : Nat} (h : k < a + 1) (hne : k ≠ a) : k < a :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne
private theorem n_lt_succ_iff_ne {k a : Nat} (hne : k ≠ a) : (k < a + 1) ↔ (k < a) :=
  ⟨fun h => n_lt_ne h hne, fun h => Nat.lt_succ_of_lt h⟩
private theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
private theorem n_sub1_add1 {a : Nat} (h : 0 < a) : a = (a - 1) + 1 := (Nat.sub_add_cancel h).symm
private theorem n_sub1_ne {a : Nat} (h : 0 < a) : a - 1 ≠ a := Nat.ne_of_lt (n_sub1_lt h)
private theorem bv_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem n_mul_add_lt {a b c d : Nat} (ha : a < d) (hb : b < c) : a * c + b < d * c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (Nat.succ_mul a c ▸ Nat.mul_le_mul_right c ha)
private theorem n_align8_ge (x : Nat) : x ≤ bwenAlign8 x := by
  have h1 := Nat.div_add_mod (x + 7) 8
  have h2 : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide : 0 < 8))
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)
private theorem n_align8_le (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_right _ ((x + 7) % 8)) (Nat.le_of_eq (Nat.div_add_mod (x + 7) 8))

/-! ## 1. Pure Stack-Row & Compact State-Cell Helpers -/

public theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h1
  rw [Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at h1
  exact h1

public theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun he => h (he ▸ rfl)

public theorem bit_test_ne_zero_iff' {x : BitVec 64} {k : Nat} :
    ((x >>> k) &&& 1#64) ≠ 0#64 ↔ ((x >>> k) &&& 1#64) = 1#64 := by
  constructor
  · intro hne
    apply BitVec.eq_of_getLsbD_eq; intro b
    cases b with
    | zero =>
      simp only [BitVec.getLsbD_one]
      cases hv : ((x >>> k) &&& 1#64).getLsbD 0
      · exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro j
        cases j with
        | zero => intro _; exact hv
        | succ j' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      · simp
    | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  · intro h1; rw [h1]; decide

public theorem bv8_setWidth8_3_add (g : BitVec 64) (hg : g.toNat < 64) :
    BitVec.setWidth 8 (3#64 + g) = BitVec.ofNat 8 (3 + g.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have h3 : 3 % 2 ^ 64 = 3 := rfl
  have h3g : 3 + g.toNat < 2 ^ 8 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hg 3) (by decide)
  rw [h3, Nat.mod_eq_of_lt (Nat.lt_trans h3g (by decide)), Nat.mod_eq_of_lt h3g]

public theorem decodeL0C1Stack_congr {p stride : Nat}
    {a1 a2 : List (BitVec 8)} {m1 m2 : List (BitVec 64)} :
    ∀ k : Nat,
      (∀ r < k, ∀ j : Fin p, a1.getD (r * stride + j.val) 0#8 = a2.getD (r * stride + j.val) 0#8) →
      (∀ r < k, m1.getD r 0#64 = m2.getD r 0#64) →
      decodeL0C1Stack p stride a1 m1 k = decodeL0C1Stack p stride a2 m2 k
  | 0, _, _ => rfl
  | k + 1, ha, hm => by
    simp only [decodeL0C1Stack]
    congr 1
    · unfold decodeL0C1Node; congr 1
      · funext j; exact ha k (Nat.lt_succ_self k) j
      · exact hm k (Nat.lt_succ_self k)
    · exact decodeL0C1Stack_congr k
        (fun r hr => ha r (Nat.lt_succ_of_lt hr)) (fun r hr => hm r (Nat.lt_succ_of_lt hr))

public theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  simp only [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le'
    ((Nat.succ_mul r stride).symm ▸ Nat.mul_le_mul_right stride hr))

public theorem i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

public theorem array_i8_adj_rows_split {base : BitVec 64} {bs : List (BitVec 8)}
    {rows stride : Nat} {spBV sBV : BitVec 64}
    (hlen : bs.length = rows * stride) (hsp0 : 0 < spBV.toNat) (hspR : spBV.toNat < rows)
    (hsEq : sBV.toNat = stride) (hprod : rows * stride < 2 ^ 40) :
    array (t := i8) base bs =
      (array (t := i8) (base + (spBV - 1#64) * sBV) ((bs.drop ((spBV.toNat - 1) *
        stride)).take stride) ⋆
        array (t := i8) (base + spBV * sBV) ((bs.drop (spBV.toNat * stride)).take stride) ⋆
        (array (t := i8) base (bs.take ((spBV.toNat - 1) * stride)) ⋆
         array (t := i8) (base + BitVec.ofNat 64 (spBV.toNat * stride + stride))
           (bs.drop (spBV.toNat * stride + stride)))) := by
  have hpm1 : (spBV - 1#64).toNat = spBV.toNat - 1 := bv_sub1_toNat hsp0
  have h1 : (spBV.toNat - 1) * stride ≤ bs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (Nat.le_trans (Nat.sub_le _ 1) (Nat.le_of_lt hspR))
  have h2 : (spBV.toNat - 1) * stride + stride = spBV.toNat * stride := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hsp0]
  have h3 : spBV.toNat * stride + stride ≤ bs.length := by
    rw [hlen, show spBV.toNat * stride + stride = (spBV.toNat + 1) *
      stride from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right stride hspR
  have hlt3 : spBV.toNat * stride + stride < 2 ^ 40 := Nat.lt_of_le_of_lt h3 (hlen ▸ hprod)
  have hlt2 : spBV.toNat * stride < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt3
  have hlt1 : (spBV.toNat - 1) * stride < 2 ^ 40 := Nat.lt_of_le_of_lt h1 (hlen ▸ hprod)
  have hstrLt : stride < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt3
  have haddr_lo : base + BitVec.ofNat 64 ((spBV.toNat - 1) * stride) = base + (spBV - 1#64) * sBV :=
    by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hsEq, hpm1]
  have haddr_hi : base + BitVec.ofNat 64 ((spBV.toNat - 1) * stride) + BitVec.ofNat 64 stride =
      base + spBV * sBV := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsEq]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt1 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hstrLt (by decide)), h2,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt2 (by decide))]
  have haddr_tail : base + spBV * sBV + BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (spBV.toNat * stride + stride) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsEq]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt2 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hstrLt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hlt3 (by decide))]
  rw [array_i8_split_at base bs ((spBV.toNat - 1) * stride) h1,
    array_i8_split_at (base + BitVec.ofNat 64 ((spBV.toNat - 1) * stride))
      (bs.drop ((spBV.toNat - 1) * stride)) stride (by
        rw [List.length_drop]
        exact Nat.le_sub_of_add_le' (h2.symm ▸ Nat.le_trans (Nat.le_add_right _ _) h3)),
    List.drop_drop, h2, haddr_hi,
    array_i8_split_at (base + spBV * sBV) (bs.drop (spBV.toNat * stride)) stride
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h3),
    List.drop_drop, haddr_tail, haddr_lo]
  ac_rfl

public theorem array_i8_adj_rows_rejoin {base : BitVec 64} {bs r0 r1 : List (BitVec 8)}
    {rows stride : Nat} {spBV sBV : BitVec 64}
    (hlen : bs.length = rows * stride) (hr0 : r0.length = stride) (hr1 : r1.length = stride)
    (hsp0 : 0 < spBV.toNat) (hspR : spBV.toNat < rows)
    (hsEq : sBV.toNat = stride) (hprod : rows * stride < 2 ^ 40) :
    let bs' := bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++ bs.drop (spBV.toNat * stride +
      stride)
    bs'.length = rows * stride ∧
    (∀ k : Nat, k < rows → ∀ j : Nat, j < stride →
      bs'.getD (k * stride + j) 0#8 =
        if k = spBV.toNat - 1 then r0.getD j 0#8
        else if k = spBV.toNat then r1.getD j 0#8
        else bs.getD (k * stride + j) 0#8) ∧
    (array (t := i8) (base + (spBV - 1#64) * sBV) r0 ⋆
      array (t := i8) (base + spBV * sBV) r1 ⋆
      (array (t := i8) base (bs.take ((spBV.toNat - 1) * stride)) ⋆
       array (t := i8) (base + BitVec.ofNat 64 (spBV.toNat * stride + stride))
         (bs.drop (spBV.toNat * stride + stride)))) = array (t := i8) base bs' := by
  have h1 : (spBV.toNat - 1) * stride ≤ bs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (Nat.le_trans (Nat.sub_le _ 1) (Nat.le_of_lt hspR))
  have h2 : (spBV.toNat - 1) * stride + stride = spBV.toNat * stride := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hsp0]
  have h3 : spBV.toNat * stride + stride ≤ bs.length := by
    rw [hlen, show spBV.toNat * stride + stride = (spBV.toNat + 1) *
      stride from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right stride hspR
  have htL : (bs.take ((spBV.toNat - 1) * stride)).length = (spBV.toNat - 1) * stride := by
    rw [List.length_take]; exact Nat.min_eq_left h1
  have hlen0 : (bs.take ((spBV.toNat - 1) * stride) ++ r0).length = spBV.toNat * stride := by
    rw [List.length_append, htL, hr0, h2]
  have hlen1 : (bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1).length =
      spBV.toNat * stride + stride := by
    rw [List.length_append, hlen0, hr1]
  have hlen' : (bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
      bs.drop (spBV.toNat * stride + stride)).length = rows * stride := by
    rw [List.length_append, hlen1, List.length_drop, Nat.add_sub_cancel' h3, hlen]
  refine ⟨hlen', ?_, ?_⟩
  · intro k hk j hj
    by_cases hlt : k < spBV.toNat - 1
    · have hidx : k * stride + j < (spBV.toNat - 1) * stride := n_mul_add_lt hlt hj
      have hn1 : k ≠ spBV.toNat - 1 := Nat.ne_of_lt hlt
      have hn2 : k ≠ spBV.toNat := Nat.ne_of_lt (Nat.lt_trans hlt (n_sub1_lt hsp0))
      have hidx0 : k * stride + j < spBV.toNat * stride :=
        h2 ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)
      simp only [hn1, hn2, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hlen1 ▸ Nat.lt_of_lt_of_le hidx0 (Nat.le_add_right _ _)),
        List.getElem?_append_left (hlen0 ▸ hidx0),
        List.getElem?_append_left (htL ▸ hidx), List.getElem?_take, hidx, ↓reduceIte]
    · by_cases he1 : k = spBV.toNat - 1
      · subst he1
        have hidx0 : (spBV.toNat - 1) * stride + j < spBV.toNat * stride :=
          h2 ▸ Nat.add_lt_add_left hj _
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen1 ▸ Nat.lt_of_lt_of_le hidx0 (Nat.le_add_right _ _)),
          List.getElem?_append_left (hlen0 ▸ hidx0),
          List.getElem?_append_right (by rw [htL]; exact Nat.le_add_right _ j), htL,
          Nat.add_sub_cancel_left]
      · by_cases he2 : k = spBV.toNat
        · subst he2
          simp only [he1, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hlen1 ▸ Nat.add_lt_add_left hj _),
            List.getElem?_append_right (by rw [hlen0]; exact Nat.le_add_right _ j),
            hlen0, Nat.add_sub_cancel_left]
        · have hge1 : spBV.toNat - 1 < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm he1)
          have hgt : spBV.toNat < k :=
            Nat.lt_of_le_of_ne (Nat.sub_add_cancel hsp0 ▸ hge1) (Ne.symm he2)
          have hge : spBV.toNat * stride + stride ≤ k * stride + j :=
            Nat.le_trans ((Nat.succ_mul spBV.toNat stride).symm ▸ Nat.mul_le_mul_right stride hgt)
              (Nat.le_add_right _ j)
          simp only [he1, he2, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (hlen1 ▸ hge), hlen1, List.getElem?_drop,
            Nat.add_sub_cancel' hge]
  · symm
    have hsp := array_i8_adj_rows_split (base := base)
      (bs := bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++ bs.drop (spBV.toNat * stride +
        stride))
      hlen' hsp0 hspR hsEq hprod
    have htk : (bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride)).take ((spBV.toNat - 1) * stride) =
        bs.take ((spBV.toNat - 1) * stride) := by
      rw [List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (Nat.le_of_eq htL.symm),
        List.take_of_length_le (Nat.le_of_eq htL)]
    have hm0 : ((bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride)).drop ((spBV.toNat - 1) * stride)).take stride =
          r0 := by
      rw [List.append_assoc, List.append_assoc,
        List.drop_append_of_le_length (Nat.le_of_eq htL.symm),
        List.drop_of_length_le (Nat.le_of_eq htL), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hr0.symm),
        List.take_of_length_le (Nat.le_of_eq hr0)]
    have hm1 : ((bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride)).drop (spBV.toNat * stride)).take stride = r1 := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq hlen0.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen0), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hr1.symm),
        List.take_of_length_le (Nat.le_of_eq hr1)]
    have hdr : (bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride)).drop (spBV.toNat * stride + stride) =
        bs.drop (spBV.toNat * stride + stride) := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlen1.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen1), List.nil_append]
    rw [htk, hm0, hm1, hdr] at hsp; exact hsp

/-- Compact 8-cell split of `BwenL0C1StateMem` for stack steps (`err_code`, `pStackAssign`,
`pStackMm`, `flags`, `maxDepth`, `stride`, `sp`, `curPos` + shielded 31 words!). -/
@[expose] public def stackStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64,
      st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 192#64) [st.cardK, st.poolM] ⋆
    array64 (stPtr + 216#64) [st.nComps, st.nEvents] ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    cell64 (stPtr + 256#64) st.tileCnt ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

public abbrev stackStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) st.cert.err_code ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 208#64) st.maxDepth ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 248#64) st.sp ⋆
  cell64 (stPtr + 264#64) st.curPos ⋆ stackStShield stPtr st

fc_unfold stackStCells

public theorem l0c1StMem_split_stack (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = stackStCells stPtr st := by
  unfold BwenL0C1StateMem BwenL0C1StateStruct.toWords BwenL0C1OutStruct.toWords
    stackStCells stackStShield Shield
  simp only [List.cons_append, List.nil_append]
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi,
    st.pColNormOk]
  let a3 := [st.pStackAssign, st.pStackMm]
  let a4 := [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax,
    st.pTileMpCnt, st.pCjBuf, st.pTmpBeta]
  let a5 := [st.flags]
  let a6 := [st.cardK, st.poolM]
  let a7 := [st.maxDepth]
  let a8 := [st.nComps, st.nEvents]
  let a9 := [st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos]
  let a10 := [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10) = _
  repeat rw [array64_append]
  have hlen : a0.length = 4 ∧ a1.length = 1 ∧ a2.length = 7 ∧ a3.length = 2 ∧ a4.length = 9 ∧
      a5.length = 1 ∧ a6.length = 2 ∧ a7.length = 1 ∧ a8.length = 2 ∧ a9.length = 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hlen]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 = cell64 (stPtr +
    32#64) st.cert.err_code := by
    change (cell64 (stPtr + 32#64) st.cert.err_code ⋆ emp) = _; rw [sep_emp]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7))) a3 =
      (cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm) := by
    change (cell64 (stPtr + 96#64) st.pStackAssign ⋆ (cell64 (stPtr + 96#64 + 8#64) st.pStackMm ⋆
      emp)) = _
    rw [sep_emp, show stPtr + 96#64 + 8#64 = stPtr + 104#64 by rw [BitVec.add_assoc]; rfl]
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 9))) a5 =
      cell64 (stPtr + 184#64) st.flags := by
    change (cell64 (stPtr + 184#64) st.flags ⋆ emp) = _; rw [sep_emp]
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 9 + 1 + 2))) a7 =
      cell64 (stPtr + 208#64) st.maxDepth := by
    change (cell64 (stPtr + 208#64) st.maxDepth ⋆ emp) = _; rw [sep_emp]
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 9 + 1 + 2 + 1 + 2))) a9 =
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
      show stPtr + 256#64 + 8#64 = stPtr + 264#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  rw [hc1, hc3, hc5, hc7, hc9]
  change (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
    array64 (stPtr + 40#64) a2 ⋆
    (cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm) ⋆
    array64 (stPtr + 112#64) a4 ⋆ cell64 (stPtr + 184#64) st.flags ⋆
    array64 (stPtr + 192#64) a6 ⋆ cell64 (stPtr + 208#64) st.maxDepth ⋆
    array64 (stPtr + 216#64) a8 ⋆
    (cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
      cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
      cell64 (stPtr + 264#64) st.curPos) ⋆ array64 (stPtr + 272#64) a10) = _
  ac_rfl

public theorem l0c1StMem_join_stack (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' curPos' : BitVec 64) :
    (cell64 (stPtr + 32#64) errC ⋆
      cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
      cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 208#64) st.maxDepth ⋆
      cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 248#64) sp' ⋆
      cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st) =
    BwenL0C1StateMem stPtr
      { st with cert := { st.cert with err_code := errC }, sp := sp', curPos := curPos' } :=
  (l0c1StMem_split_stack stPtr
    { st with cert := { st.cert with err_code := errC }, sp := sp', curPos := curPos' }).symm

/-! ## 2. `l0c1_step_branch_wp` -/

public section

public theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : ∀ m' : Mem 64, m' = m → wp Γ Q X e m') :
    wp Γ Q X e m := h m rfl

public theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, Inv xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, Inv xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ Inv xs)
    (fun J xs _ ⟨hm', hI⟩ => hm' ▸ hbody J xs hI)
    (fun J hJ => hentry J (fun xs hI => hJ xs m ⟨rfl, hI⟩))

private c0_subexpr! branchCompDSub from l0c1_step_branch_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_loop 1, body 0, to_jnz 1, jnzF, to_group 1]

private theorem branch_comp_d_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr clenW stPtr c0Ptr c1Ptr bvBV jFin : BitVec 64}
    {P : UnifiedProb} {lam0 : RVec P.p} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tileLeaves : List (L0C1TileLeaf P.p)}
    {tol : Rat} {extra : RVec P.p → Prop} {R Rbufs RsaRest : Mem 64 → Prop} {mInit : Mem 64}
    {r0Init r1 r0' r1' : List (BitVec 8)} {mm' : List (BitVec 64)}
    (hRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (_hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hcurLt : st0.curPos.toNat <
      certWs.length) (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hcur1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hspPos : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hsp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hPtSelf : L0C1PtEq st0 st0) (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hbvLt : bvBV.toNat < P.p)
    (hc0Eq' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = c0Ptr)
    (hc1Eq : st0.pStackAssign + st0.sp * st0.stride = c1Ptr)
    (hr0L : r0Init.length = bwenAlign8 P.p) (hr0'L : r0'.length = bwenAlign8 P.p)
    (hr1'L : r1'.length = bwenAlign8 P.p) (hmm'L : mm'.length = st0.maxDepth.toNat)
    (hr0InitDef : r0Init = (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (hr0'Def : r0' = r0Init.set bvBV.toNat 1#8)
    (hr1'Def : r1' = r1.set bvBV.toNat 2#8)
    (hmm'Def : mm' = sb0.stackMmWs.set st0.sp.toNat (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64))
    (hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hbv0 : (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
      1)).raw ⟨bvBV.toNat, hbvLt⟩ = 0#8)
    (hInv0 : let compId : Fin P.p → Nat := fun j =>
      if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)) tileLeaves extra)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (st0.sp.toNat * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hmInit : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
      cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆ stackStShield stPtr st0 ⋆
      array (t := i8) c0Ptr r0' ⋆ array (t := i8) c1Ptr r1' ⋆ RsaRest ⋆
      array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) mInit)
    (hPack : ∀ (errC sp' curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
      Mem 64),
      (cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) sp' ⋆
        cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      (L0C1StateMem stPtr { st0 with cert :=
        { st0.cert with err_code := errC }, sp := sp', curPos := curPos' }
        { sb0 with stackAssignBs := sa', stackMmWs := mm' } ⋆ R) m')
    (hMkWf : ∀ (sa' : List (BitVec 8)) (mm' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', stackMmWs := mm' })
    (hErrAdj : ∀ (curP' : BitVec 64) (r0 r1 : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
      Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curP' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) c0Ptr r0 ⋆
        array (t := i8) c1Ptr r1 ⋆ RsaRest ⋆
        array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 2#64
          st0.curPos.toNat ∧
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)
            tileLeaves extra) →
      Q (ok, ()) m') :
    wp Γ Q X (branchCompDSub pBV compPtr stPtr bvBV c1Ptr jFin) mInit := by
  unfold branchCompDSub
  let compId : Fin P.p → Nat := fun j => if l0c1HasCompDist st0.flags then
    (compWs.getD j.val 0#64).toNat else 0
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  let bvF : Fin P.p := ⟨bvBV.toNat, hbvLt⟩
  have hr1Len : r1.length = bwenAlign8 P.p := by rw [hr1'Def, List.length_set] at hr1'L; exact hr1'L
  -- Join after `if (comp_d) { ... }`!
  refine wp_join_group (ts := [i64])
    (fun (_, ()) mF =>
      ∃ r1F : List (BitVec 8),
        (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
          cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
          cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
          cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆ stackStShield stPtr st0 ⋆
          array (t := i8) c0Ptr r0' ⋆
          array (t := i8) c1Ptr r1F ⋆ RsaRest ⋆
          array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) mF ∧
        r1F.length = bwenAlign8 P.p ∧
        (∀ k : Fin P.p, r1F.getD k.val 0#8 =
          if k = bvF then 2#8
          else if l0c1HasCompDist st0.flags = true ∧ compId k = compId bvF then 1#8
          else ndTop.raw k) ∧
        (l0c1HasCompDist st0.flags = true → ∀ k : Fin P.p, k ≠ bvF → compId k = compId bvF →
          ndTop.raw k ≠ 2#8 ∧ ∀ g : Fin 64, ndTop.raw k ≠ BitVec.ofNat 8 (3 + g.val)))
    (fun _ (_, ()) mF ⟨r1F, hmF, hr1FL, hr1FEq, hSibOk⟩ => by
      sym =>
        fsteps_nogrp
        tactic =>
          have hRej := array_i8_adj_rows_rejoin (base := st0.pStackAssign)
            hSaL hr0'L hr1FL hspPos hspLt hStrEq hProdLt
          let saFin := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++
            r0' ++ r1F ++ sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)
          let stFin : BwenL0C1StateStruct :=
            { st0 with sp := st0.sp + 1#64, curPos := st0.curPos + 1#64 }
          have hPackF : ∀ m', (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
              cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
              cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
              cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) (st0.sp + 1#64) ⋆
              cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆ stackStShield stPtr st0 ⋆
              array (t := i8) c0Ptr r0' ⋆
              array (t := i8) c1Ptr r1F ⋆ RsaRest ⋆
              array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
            (L0C1StateMem stPtr stFin
              { sb0 with stackAssignBs := saFin, stackMmWs := mm' } ⋆ R) m' := by
            intro m' hm'
            refine hPack st0.cert.err_code (st0.sp + 1#64) (st0.curPos + 1#64) saFin mm' m' ?_
            rw [hRsaRest] at hm'; unfold Shield at hm'; dsimp only [saFin]
            rw [← hRej.2.2, hc0Eq', hc1Eq]; fperm hm'
          refine hQ true stFin { sb0 with stackAssignBs := saFin, stackMmWs := mm' } _
            hPtSelf rfl rfl rfl rfl (by dsimp only [stFin]; exact hsp1 ▸ hspLt)
            rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf saFin mm' hRej.1 hmm'L)
            (hPackF _ (by framecalc))
            fun _ => ⟨by dsimp only [stFin]; rw [hcur1]; exact Nat.le_succ _,
              by dsimp only [stFin]; rw [hcur1, hclenEq]; exact hcurLt,
              by dsimp only [stFin]; rw [hcur1]; simp [l0c1OpBodyWords], ?_⟩
          -- Connect `decodeL0C1Stack ... (sp + 1)` to `c1 :: c0 :: restStack` via
          -- `l0c1_poolInv_branch`!
          have hStFin : decodeL0C1Stack P.p stFin.stride.toNat saFin mm' stFin.sp.toNat =
              decodeL0C1Node P.p (bwenAlign8 P.p) saFin mm' st0.sp.toNat ::
              decodeL0C1Node P.p (bwenAlign8 P.p) saFin mm' (st0.sp.toNat - 1) :: restStack := by
            dsimp only [stFin]; rw [hStrEq, hsp1]
            simp only [decodeL0C1Stack]
            congr 1
            rw [n_sub1_add1 hspPos]
            simp only [decodeL0C1Stack]; congr 1
            refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun r hr => ?_)
            · rw [hRej.2.1 r (Nat.lt_trans hr (Nat.lt_trans (n_sub1_lt hspPos) hspLt)) j.val
                (Nat.lt_of_lt_of_le j.isLt hStrGeP)]
              simp [Nat.ne_of_lt hr, Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
            · rw [hmm'Def, list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
              simp [Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
          rw [hStFin]
          refine l0c1_poolInv_branch (bv := bvF) hInv0 hbv0 ?_ ?_ ?_ ?_ hSibOk
          · dsimp only [decodeL0C1Node]; rw [hmm'Def, list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
            simp [n_sub1_ne hspPos]
          · dsimp only [decodeL0C1Node]; rw [hmm'Def, list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
            simp
          · intro k; dsimp only [decodeL0C1Node]
            rw [hRej.2.1 (st0.sp.toNat - 1) (Nat.lt_trans (n_sub1_lt hspPos) hspLt) k.val
              (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
            simp only [↓reduceIte]; rw [hr0'Def]
            rw [list_set_getD_eq _ _ _ _ _ (hr0L ▸ Nat.lt_of_lt_of_le hbvLt hStrGeP)]
            by_cases hkb : k = bvF
            · subst hkb; simp [bvF]
            · have hne : k.val ≠ bvBV.toNat := fun h => hkb (Fin.ext h)
              simp only [hkb, hne, ↓reduceIte]; rw [hr0InitDef];
              exact i8_row_take_getD (j := k.val) (Nat.lt_of_lt_of_le k.isLt hStrGeP)
          · intro k; dsimp only [decodeL0C1Node]
            rw [hRej.2.1 st0.sp.toNat hspLt k.val (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
            simp only [(n_sub1_ne hspPos).symm, ↓reduceIte]
            exact hr1FEq k)
    (fun Jf hJf => ?_)
  -- Branches of `if (comp_d)`!
  by_cases hcdB : l0c1HasCompDist st0.flags = true
  · have hcompL' := hcompL hcdB
    have hneFlag : (st0.flags &&& 2#64) ≠ 0#64 := by
      unfold l0c1HasCompDist l0c1FlagCompDist at hcdB; exact bne_iff_ne.mp hcdB
    refine wp_with_mem fun mC hmC => ?_
    have hspM1Lt : st0.sp.toNat - 1 < sb0.stackMmWs.length :=
      hMmL ▸ Nat.lt_trans (n_sub1_lt hspPos) hspLt
    have hmmGetC : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Lt =
        sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
      getElem_eq_getD sb0.stackMmWs 0#64 hspM1Lt rfl
    have hRoF := stepRo_lift (m := mInit)
      (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) c0Ptr r0' ⋆
        array (t := i8) c1Ptr r1' ⋆ RsaRest ⋆
        array64 st0.pStackMm mm' ⋆ Rbufs)
      (by fperm hmInit) hRo
    obtain ⟨RcF, hRcF⟩ := hRoF.1 hcdB
    sym =>
      fsteps_nogrp
      ftactic =>
        have hcdT : l0c1HasCompDist st0.flags = true := hcdB
        refine wp_loop_inv (ts := [i64])
          (fun (jBV, ()) m2 =>
            ∃ r1S : List (BitVec 8),
              (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
                cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
                cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆ stackStShield stPtr st0 ⋆
                array (t := i8) c0Ptr r0' ⋆
                array (t := i8) c1Ptr r1S ⋆ RsaRest ⋆
                array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m2 ∧
              r1S.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
              (∀ k : Fin P.p, r1S.getD k.val 0#8 =
                if k = bvF then 2#8
                else if k.val < jBV.toNat ∧ compId k = compId bvF then 1#8
                else ndTop.raw k) ∧
              (∀ k : Fin P.p, k.val < jBV.toNat → k ≠ bvF → compId k = compId bvF →
                ndTop.raw k ≠ 2#8 ∧ ∀ g : Fin 64, ndTop.raw k ≠ BitVec.ofNat 8 (3 + g.val)))
          (fun (jBV, ()) _ => P.p - jBV.toNat)
          (fun J2 hJ2 => by
            sym => fsteps; tactic =>
              refine ⟨r1', by rw [hmC]; fperm hmInit, hr1'L, Nat.zero_le _, fun k =>
                ?_, fun _ hk => absurd (h0BV ▸ hk) (Nat.not_lt_zero _)⟩
              rw [hr1'Def, list_set_getD_eq _ _ _ _ _
                (hr1Len ▸ Nat.lt_of_lt_of_le hbvLt hStrGeP)]
              by_cases hkb : k = bvF
              · subst hkb; simp [bvF]
              · have hne : k.val ≠ bvBV.toNat := fun h => hkb (Fin.ext h)
                simp only [hkb, hne, h0BV, Nat.not_lt_zero, false_and, ↓reduceIte];
                exact hCopyAll k)
          (fun J2 (jBV, ()) m2 ⟨r1S, hm2, hr1SL, hjLe2, hr1SEq, hSibSo⟩ ih2 => ?_)
        have hRo2 := stepRo_lift (m := m2)
          (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆
            cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
            cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
            cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
            cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆ stackStShield stPtr st0 ⋆
            array (t := i8) c0Ptr r0' ⋆
            array (t := i8) c1Ptr r1S ⋆ RsaRest ⋆
            array64 st0.pStackMm mm' ⋆ Rbufs)
          (by fperm hm2) hRo
        obtain ⟨Rc2, hRc2⟩ := hRo2.1 hcdT
        by_cases hjDone2 : P.p ≤ jBV.toNat
        · sym => fsteps; tactic =>
            refine ⟨r1S, hm2, hr1SL, fun k => ?_,
              fun _ k hne hce => hSibSo k (Nat.lt_of_lt_of_le k.isLt hjDone2) hne hce⟩
            rw [hr1SEq k]; simp [hcdT, Nat.lt_of_lt_of_le k.isLt hjDone2]
        · have hjLt2 : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone2
          have hj1 := bv64_add1_toNat jBV
            (Nat.lt_of_le_of_lt hjLt2 (Nat.lt_of_le_of_lt hp16k (by decide)))
          let jF2 : Fin P.p := ⟨jBV.toNat, hjLt2⟩
          sym =>
            fsteps
            all_goals tactic =>
              first
              | exact hErrAdj (st0.curPos + 1#64) r0' r1S mm' _ hr0'L hr1SL hmm'L (by framecalc)
              | (rw [hj1]; exact n_sub_lt hjLt2)
              | (-- `j == bv || comp_id[j] != cid`: skip!
                 have hNotSib : jF2 = bvF ∨ compId jF2 ≠ compId bvF := by
                   by_cases hjb : jF2 = bvF
                   · exact Or.inl hjb
                   · right; intro hceq; dsimp only [compId] at hceq
                     rw [ite_eq_left hcdT, ite_eq_left hcdT] at hceq
                     first
                     | (have hEqJ : jBV = bvBV := by assumption
                        exact hjb (Fin.ext (congrArg BitVec.toNat hEqJ)))
                     | (have hne : compWs[jBV.toNat]'(hcompL' ▸ hjLt2) ≠
                          compWs[bvBV.toNat]'(hcompL' ▸ hbvLt) := by assumption
                        have h1 := getElem_eq_getD compWs 0#64 (hcompL' ▸ hjLt2) rfl
                          (i := jBV.toNat)
                        have h2 := getElem_eq_getD compWs 0#64 (hcompL' ▸ hbvLt) rfl
                          (i := bvBV.toNat)
                        rw [h1, h2] at hne; exact hne (BitVec.eq_of_toNat_eq hceq))
                 refine ⟨r1S, hm2, hr1SL, hj1 ▸ hjLt2,
                   fun k => by
                     rw [hj1, hr1SEq k]
                     by_cases hkj : k.val = jBV.toNat
                     · have hkf : k = jF2 := Fin.ext hkj; subst hkf
                       rcases hNotSib with h1 | hnc
                       · simp only [h1, ↓reduceIte]
                       · simp only [hnc, and_false, ↓reduceIte]
                     · simp [n_lt_succ_iff_ne hkj],
                   fun k hk hne hce => by
                     rw [hj1] at hk
                     by_cases hkj : k.val = jBV.toNat
                     · have hkf : k = jF2 := Fin.ext hkj; subst hkf
                       rcases hNotSib with h1 | h2
                       · exact absurd h1 hne
                       · exact absurd hce h2
                     · exact hSibSo k (n_lt_ne hk hkj) hne hce⟩)
              | (-- `j != bv && comp_id[j] == cid`: set `c1[j] = 1`!
                 have hEqC : compWs[jBV.toNat]'(hcompL' ▸ hjLt2) =
                     compWs[bvBV.toNat]'(hcompL' ▸ hbvLt) := by assumption
                 have hjNeBv : jF2 ≠ bvF := by
                   intro h; have h1 : jBV = bvBV := BitVec.eq_of_toNat_eq (congrArg (Fin.val (n :=
                     P.p)) h)
                   exact absurd h1 (by assumption)
                 have hcidEq : compId jF2 = compId bvF := by
                   dsimp only [compId]; rw [ite_eq_left hcdT, ite_eq_left hcdT]
                   have h1 := getElem_eq_getD compWs 0#64 (hcompL' ▸ hjLt2) rfl (i := jBV.toNat)
                   have h2 := getElem_eq_getD compWs 0#64 (hcompL' ▸ hbvLt) rfl (i := bvBV.toNat)
                   rw [h1, h2] at hEqC; exact congrArg BitVec.toNat hEqC
                 have hRawJ : r1S.getD jBV.toNat 0#8 = ndTop.raw jF2 := by
                   have h := hr1SEq jF2
                   simp only [hjNeBv, ↓reduceIte] at h
                   change r1S.getD jBV.toNat 0#8 =
                     (if jBV.toNat < jBV.toNat ∧
                       compId jF2 = compId bvF then 1#8 else ndTop.raw jF2) at h
                   simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at h; exact h
                 have hjR1S : jBV.toNat < r1S.length :=
                   hr1SL ▸ Nat.lt_of_lt_of_le hjLt2 hStrGeP
                 have hndLt2 : (ndTop.raw jF2).toNat < 2 := by
                   have hEq : r1S[jBV.toNat]'hjR1S = r1S.getD jBV.toNat 0#8 :=
                     getElem_eq_getD r1S 0#8 hjR1S rfl
                   have hne2 : ¬ BitVec.setWidth 32 (r1S[jBV.toNat]'hjR1S) = 2 := by assumption
                   have hlt3 : (r1S[jBV.toNat]'hjR1S).toNat < 3 := by assumption
                   have hne2N : (r1S[jBV.toNat]'hjR1S).toNat ≠ 2 := fun h => hne2 (by
                     apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h]; rfl)
                   rw [← hRawJ, ← hEq]; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt3) hne2N
                 have hndNe2 : ndTop.raw jF2 ≠ 2#8 := fun heq => by
                   rw [heq] at hndLt2; exact Nat.lt_irrefl 2 hndLt2
                 have hndNeMp : ∀ g : Fin 64, ndTop.raw jF2 ≠ BitVec.ofNat 8 (3 + g.val) := by
                   intro g heq; have h1 := congrArg BitVec.toNat heq
                   simp only [BitVec.toNat_ofNat] at h1
                   rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.isLt 3)
                     (by decide))] at h1
                   exact Nat.not_lt_of_ge (Nat.le_trans (by decide) (Nat.le_add_right 3 g.val))
                     (h1 ▸ hndLt2)
                 rename_i pk hpk _ hmPost
                 refine ⟨pk, by fperm hmPost, by rw [hpk, List.length_set,
                   hr1SL], hj1 ▸ hjLt2,
                   fun k => by
                     rw [hpk, hj1, list_set_getD_eq _ _ _ _ _ hjR1S]
                     by_cases hkj : k.val = jBV.toNat
                     · have hkf : k = jF2 := Fin.ext hkj; subst hkf
                       have hval : jF2.val = jBV.toNat := rfl
                       simp only [hval, hjNeBv, hcidEq, Nat.lt_succ_self, and_self, ↓reduceIte]
                     · simp only [hkj, ↓reduceIte]
                       rw [hr1SEq k]; simp [n_lt_succ_iff_ne hkj],
                   fun k hk hne hce => by
                     rw [hj1] at hk
                     by_cases hkj : k.val = jBV.toNat
                     · have hkf : k = jF2 := Fin.ext hkj; subst hkf; exact ⟨hndNe2, hndNeMp⟩
                     · exact hSibSo k (n_lt_ne hk hkj) hne hce⟩)
  · -- `comp_d == false`: skip sibling loop!
    have h0Flag : (st0.flags &&& 2#64) = 0#64 := by
      unfold l0c1HasCompDist l0c1FlagCompDist at hcdB
      exact Classical.byContradiction fun h => hcdB (bne_iff_ne.mpr h)
    sym =>
      fsteps_nogrp
      tactic =>
        have hcdF : l0c1HasCompDist st0.flags = false := Bool.eq_false_iff.mpr hcdB
        refine ⟨r1', by fperm hmInit, hr1'L, fun k => ?_, fun h =>
          by rw [hcdF] at h; cases h⟩
        rw [hr1'Def, list_set_getD_eq _ _ _ _ _ (hr1Len ▸ Nat.lt_of_lt_of_le hbvLt hStrGeP)]
        by_cases hkb : k = bvF
        · subst hkb; simp [bvF]
        · have hne : k.val ≠ bvBV.toNat := fun h => hkb (Fin.ext h)
          simp only [hkb, hne, hcdF, ↓reduceIte, Bool.false_eq_true, false_and]
          exact hCopyAll k

/-! ## 3. `l0c1_step_sos1_wp` -/

theorem l0c1_step_branch_wp (Γ : Env) :
    ∀ xs m Q X, l0c1StepBranchSpec xs m Q X →
      Func.wp Γ l0c1_step_branch_body xs m Q X := by
  rintro ⟨pBV, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨P, lam0, compWs, certWs, st0, sb0, tileLeaves, tol, extra, R, hm, hRo, hpEq, hp1, hpM,
     hcompL, hclenEq, hclen58, hcurLe, hsbWf, hStrEq, hspLe, hmdLe, hTileM, hInv0, hQ⟩
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  unfold Func.wp l0c1_step_branch_body
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : bwenAlign8 P.p ≤ 16392 :=
      Nat.le_trans (n_align8_le P.p) (Nat.le_trans (Nat.add_le_add_right hp16k 7) (by decide))
    have h2 : st0.maxDepth.toNat ≤ 16386 := Nat.le_trans hmdLe (Nat.add_le_add_right hp16k 2)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h2 h1) (by decide)
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  -- Shield all buffers except `stack_assign` and `stack_mm`!
  let Rbufs : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hmU : (stackStCells stPtr st0 ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := by
    unfold L0C1StateMem at hm
    rw [l0c1StMem_split_stack] at hm
    dsimp only [Rbufs]; unfold Shield; fperm hm
  have hRoM := stepRo_lift (P := L0C1StateMem stPtr st0 sb0) hm hRo
  obtain ⟨hCompM, ⟨Rw, hRw⟩⟩ := hRoM
  have hPack : ∀ (errC sp' curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' :
    List (BitVec 64)) (m' : Mem 64),
      (cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) sp' ⋆
        cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      (L0C1StateMem stPtr { st0 with cert :=
        { st0.cert with err_code := errC }, sp := sp', curPos := curPos' }
        { sb0 with stackAssignBs := sa', stackMmWs := mm' } ⋆ R) m' := by
    intro errC sp' curPos' sa' mm' m' hm'
    unfold L0C1StateMem; rw [← l0c1StMem_join_stack stPtr st0 errC sp' curPos']
    dsimp only [Rbufs] at hm'; unfold Shield at hm'; fperm hm'
  have hMkWf : ∀ (sa' : List (BitVec 8)) (mm' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', stackMmWs := mm' } :=
    fun sa' mm' hsaL hmmL =>
      ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
       hsaL, hmmL, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hErrRet : ∀ (curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
    Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := by
    intro curPos' sa' mm' m' hsaL hmmL hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curPos' }
      { sb0 with stackAssignBs := sa', stackMmWs := mm' } m'
      hPtSelf rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sa' mm' hsaL hmmL)
      (hPack _ _ _ _ _ _ hm') (fun h => nomatch h)
  clear hm
  unfold stackStCells at hmU
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  -- Guard `sp == 0 || sp >= max_depth || cur_pos >= clen_w`
  by_cases hGuard : st0.sp.toNat = 0 ∨ st0.maxDepth.toNat ≤ st0.sp.toNat ∨
    clenW.toNat ≤ st0.curPos.toNat
  · sym =>
      fsteps_nogrp; fstep
      ftactic =>
        have hJe : J () mem := by
          apply hJ () mem; sym => fsteps_nogrp; tactic =>
            exact hErrRet st0.curPos sb0.stackAssignBs sb0.stackMmWs _ hSaL hMmL (by framecalc)
        clear hJ; sym => fsteps_nogrp
  have hspPos : 0 < st0.sp.toNat := Nat.pos_of_ne_zero fun h => hGuard (Or.inl h)
  have hspLt : st0.sp.toNat < st0.maxDepth.toNat :=
    Nat.lt_of_not_ge fun h => hGuard (Or.inr (Or.inl h))
  have hcurLt : st0.curPos.toNat < certWs.length :=
    hclenEq ▸ Nat.lt_of_not_ge fun h => hGuard (Or.inr (Or.inr h))
  have hcur1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
    bv64_add1_toNat st0.curPos (Nat.lt_of_le_of_lt hcurLt (Nat.lt_trans hclen58 (by decide)))
  have hsp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1 :=
    bv64_add1_toNat st0.sp (Nat.lt_of_le_of_lt (Nat.le_trans hspLt hmdLe)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hp16k 2) (by decide)))
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv_sub1_toNat hspPos
  have hStrGeP : P.p ≤ bwenAlign8 P.p := hStrGe
  -- Split `stack_assign` into adjacent rows `r0` (`sp - 1`) and `r1` (`sp`)!
  have hAdjSplit := array_i8_adj_rows_split (base := st0.pStackAssign)
    hSaL hspPos hspLt hStrEq hProdLt
  let r0Init := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  let r1Init := (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have hr0L : r0Init.length = bwenAlign8 P.p :=
    i8_row_take_len hSaL (Nat.lt_trans (n_sub1_lt hspPos) hspLt)
  have hr1L : r1Init.length = bwenAlign8 P.p := i8_row_take_len hSaL hspLt
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (st0.sp.toNat * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hmAdj : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
      cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ stackStShield stPtr st0 ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1) * st0.stride) r0Init ⋆
      array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1Init ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := by
    rw [hAdjSplit] at hmU; dsimp only [r0Init, r1Init, RsaRest]; unfold Shield; fperm hmU
  clear hmU
  have hErrAdj : ∀ (curP' : BitVec 64) (r0 r1 : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
    Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curP' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1) * st0.stride) r0 ⋆
        array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1 ⋆ RsaRest ⋆
        array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := by
    intro curP' r0 r1 mm' m' h0L h1L hmmL hm'
    have hRej := array_i8_adj_rows_rejoin (base :=
      st0.pStackAssign) hSaL h0L h1L hspPos hspLt hStrEq hProdLt
    refine hErrRet curP' _ mm' m' hRej.1 hmmL ?_
    dsimp only [RsaRest] at hm'; unfold Shield at hm'
    rw [← hRej.2.2]; fperm hm'
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  -- Step past Guard 1 (`sp == 0 || sp >= max_depth || cur_pos >= clen_w`), read `bv`, step Guard 2
  -- (`bv >= p || c0[bv] != 0`)!
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe1 : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic =>
        exact hErrAdj st0.curPos r0Init r1Init sb0.stackMmWs _ hr0L hr1L hMmL (by framecalc)
    clear hJ
    sym => fsteps_nogrp; fstep; ftactic =>
      refine wp_with_mem fun mCur hmCur => ?_
      have hJe2 : J () mCur := by
        apply hJ () mCur; rw [hmCur]
        sym => fsteps_nogrp; tactic =>
          exact hErrAdj (st0.curPos + 1#64) r0Init r1Init sb0.stackMmWs _ hr0L hr1L hMmL
            (by framecalc)
      clear hJ
      rw [hmCur] at *
      have h1eq_c : (1#64 : BitVec 64) = 1 := rfl
      rw [h1eq_c] at *
      generalize hc0Eq : st0.pStackAssign + (st0.sp - 1) * st0.stride = c0Ptr at *
      generalize hc1Eq : st0.pStackAssign + st0.sp * st0.stride = c1Ptr at *
      have hc0Eq' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = c0Ptr := hc0Eq
      sym =>
       fsteps_nogrp
       ftactic =>
        let bvBV := certWs.getD st0.curPos.toNat 0#64
        have hbvEq : certWs[st0.curPos.toNat]'hcurLt = bvBV :=
          getElem_eq_getD certWs 0#64 hcurLt rfl
        have hbvLt : bvBV.toNat < P.p := by
          have h : (certWs[st0.curPos.toNat]'hcurLt).toNat < pBV.toNat :=
            Nat.lt_of_not_ge (by assumption)
          rwa [hbvEq, hpEq] at h
        let bvF : Fin P.p := ⟨bvBV.toNat, hbvLt⟩
        have hbvR0 : bvBV.toNat < r0Init.length := hr0L ▸ Nat.lt_of_lt_of_le hbvLt hStrGeP
        have hbv0 : ndTop.raw bvF = 0#8 := by
          have h : r0Init[bvBV.toNat]'hbvR0 = 0#8 := by
            have h1 : BitVec.setWidth 32 (r0Init[(certWs[st0.curPos.toNat]'hcurLt).toNat]'(by
              rw [hbvEq]; exact hbvR0)) = 0 := by assumption
            have h2 := bv8_eq_of_setWidth32_eq (b := 0#8) h1
            have hbvToNat : (certWs[st0.curPos.toNat]'hcurLt).toNat = bvBV.toNat :=
              congrArg BitVec.toNat hbvEq
            simp only [hbvToNat] at h2; exact h2
          rw [getElem_eq_getD r0Init 0#8 hbvR0 rfl] at h
          dsimp only [r0Init] at h
          rwa [i8_row_take_getD (Nat.lt_of_lt_of_le hbvLt hStrGeP)] at h
        -- Copy loop `j < p`: `c1[j] = c0[j]`!
        refine wp_loop_inv (ts := [i64])
          (fun (jBV, ()) m1 =>
            ∃ r1 : List (BitVec 8),
              (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
                cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
                cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆ stackStShield stPtr st0 ⋆
                array (t := i8) c0Ptr r0Init ⋆
                array (t := i8) c1Ptr r1 ⋆ RsaRest ⋆
                array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m1 ∧
              r1.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
              ∀ k : Fin P.p, k.val < jBV.toNat → r1.getD k.val 0#8 = ndTop.raw k)
          (fun (jBV, ()) _ => P.p - jBV.toNat)
          (fun J1 hJ1 => by
            sym => fsteps; tactic =>
              exact ⟨r1Init, (by rw [← hc0Eq', ← hc1Eq]; framecalc),
                hr1L, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
          (fun J1 (jBV, ()) m1 ⟨r1, hm1, hr1L', hjLe, hCopy⟩ ih1 => ?_)
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : jBV.toNat < P.p := hpEq ▸ (by assumption)
              have hj1 := bv64_add1_toNat jBV
                (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
              rw [hj1]; exact n_sub_lt hjLt
          · tactic =>
              have hjLt : jBV.toNat < P.p := hpEq ▸ (by assumption)
              have hj1 := bv64_add1_toNat jBV
                (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
              have hjR0 : jBV.toNat < r0Init.length := hr0L ▸ Nat.lt_of_lt_of_le hjLt hStrGeP
              let v := r0Init[jBV.toNat]'hjR0
              refine ⟨r1.set jBV.toNat v, by framecalc, by simp [hr1L'], hj1 ▸ hjLt,
                fun k hk => ?_⟩
              rw [hj1] at hk
              rw [list_set_getD_eq _ _ _ _ _ (hr1L' ▸ Nat.lt_of_lt_of_le hjLt hStrGeP)]
              by_cases hkj : k.val = jBV.toNat
              · simp only [hkj, ↓reduceIte]; dsimp only [v]
                rw [getElem_eq_getD r0Init 0#8 hjR0 hkj.symm]
                dsimp only [r0Init]; exact i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGeP)
              · simp only [hkj, ↓reduceIte]; exact hCopy k (n_lt_ne hk hkj)
          · -- Exit copy loop: set `stack_mm[sp] = stack_mm[sp - 1]`, `c0[bv] = 1`, `c1[bv] = 2`,
            -- then optional `comp_d` sibling-fixing loop, then `sp = sp + 1; return true;`!
            ftactic =>
              have hjDone : P.p ≤ jBV.toNat := hpEq ▸ Nat.le_of_not_lt (by assumption)
              have hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 = ndTop.raw k := fun k =>
                hCopy k (Nat.lt_of_lt_of_le k.isLt hjDone)
              let r0' := r0Init.set bvBV.toNat 1#8
              let r1' := r1.set bvBV.toNat 2#8
              let mm' := sb0.stackMmWs.set st0.sp.toNat (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)
              have hr0'L : r0'.length = bwenAlign8 P.p := by simp [r0', hr0L]
              have hr1'L : r1'.length = bwenAlign8 P.p := by simp [r1', hr1L']
              have hmm'L : mm'.length = st0.maxDepth.toNat := by simp [mm', hMmL]
              refine wp_with_mem fun mPost hmPost => ?_
              have hspM1Lt : st0.sp.toNat - 1 < sb0.stackMmWs.length :=
                hMmL ▸ Nat.lt_trans (n_sub1_lt hspPos) hspLt
              have hmmGetP : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Lt =
                  sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
                getElem_eq_getD sb0.stackMmWs 0#64 hspM1Lt rfl
              have hmPost' : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                  cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
                  cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
                  cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
                  cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆ stackStShield stPtr st0 ⋆
                  array (t := i8) c0Ptr r0' ⋆ array (t := i8) c1Ptr r1' ⋆ RsaRest ⋆
                  array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) mPost := by
                rw [hmPost]; dsimp only [r0', r1', mm']; rw [← hbvEq, ← hmmGetP]; framecalc
              rw [hbvEq]
              fsplit_wp (branch_comp_d_wp hRo hpEq hpM hp16k hcompL hclenEq hcurLt hStrGeP hcur1
                hStrEq
                hSaL hMmL hspPos hspLt hsp1 hProdLt hPtSelf h0BV hbvLt hc0Eq' hc1Eq
                hr0L hr0'L hr1'L hmm'L rfl rfl rfl rfl hCopyAll hbv0 hInv0 rfl hmPost'
                hPack hMkWf hErrAdj hQ)


end

#assert_std3 l0c1_step_branch_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackBranch
