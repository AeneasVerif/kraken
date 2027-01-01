/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolChain

/-!
# Shared Word-Slice & Model-Bound Helpers (`Ecdh4Bio.StripKit`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem w8_len (x : Nat) : (w8OfNat x).length = 8 := ecdh4NatToWords32_length 8 x

theorem m2h_len (a b : Nat) : (m2hWords a b).length = 12 := by
  simp [m2hWords, w8_len]

theorem mul2H_len (a b : Nat) : (mul2HWords a b).length = 12 :=
  ecdh4NatToWords32_length 12 _

theorem getD_slice_head {ws post : List (BitVec 32)} {i : Nat} (hi : i < ws.length) :
    (ws ++ post).getD i 0#32 = ws.getD i 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_slice_mid {pre ws post : List (BitVec 32)} {t i : Nat}
    (ht : pre.length = t) (hi : i < ws.length) :
    (pre ++ (ws ++ post)).getD (t + i) 0#32 = ws.getD i 0#32 := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : pre.length ≤ t + i), ht, Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem getD_slice_end {pre ws : List (BitVec 32)} {t i : Nat}
    (ht : pre.length = t) :
    (pre ++ ws).getD (t + i) 0#32 = ws.getD i 0#32 := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : pre.length ≤ t + i), ht, Nat.add_sub_cancel_left]

theorem sg_f2_flatten_len (sg : Ecdh4SgRun) :
    ((List.range 19).map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten.length =
      38 := by
  have h : ∀ l : List Nat,
      (l.map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten.length =
        2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih => simp [ih]; omega
  rw [h, List.length_range]

theorem sg_f3_flatten_len (sg : Ecdh4SgRun) :
    ((List.range 19).map fun b =>
      [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q, (sg.batches b).r]).flatten.length =
      76 := by
  have h : ∀ l : List Nat,
      (l.map fun b =>
        [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q, (sg.batches b).r]).flatten.length =
        4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih => simp [ih]; omega
  rw [h, List.length_range]

theorem pushSafeGcd_len_2 (sg : Ecdh4SgRun) : (pushSafeGcd sg 2).length = 40 := by
  change ([sg.g0Init] ++
    ((List.range 19).map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten ++
    [sg.fSignW]).length = 40
  rw [List.length_append, List.length_append, sg_f2_flatten_len]
  rfl

theorem pushSafeGcd_len_3 (sg : Ecdh4SgRun) : (pushSafeGcd sg 3).length = 78 := by
  change (((List.range 19).map fun b =>
    [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q, (sg.batches b).r]).flatten ++
    [(sg.batches 19).u, (sg.batches 19).v]).length = 78
  rw [List.length_append, sg_f3_flatten_len]
  rfl

theorem pushSafeGcd_len_1 (sg : Ecdh4SgRun) : (pushSafeGcd sg 1).length = 8 := by
  simp [pushSafeGcd, w8_len]

theorem pushSafeGcd_len_0 (sg : Ecdh4SgRun) : (pushSafeGcd sg 0).length = 8 := by
  simp [pushSafeGcd, w8_len]

theorem mkSgRun_dOut_lt (zRaw e0 : Nat) : (mkSgRun zRaw e0).dOut < 2 ^ 256 := by
  rw [mkSgRun_dOut]
  have hpN : 0 < p256 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ecdh4Freeze_lt 0)
  have hp : (0 : Int) < (p256 : Int) := by exact_mod_cast hpN
  have h1 := Int.emod_lt_of_pos
    ((sgStateAt (ecdh4Freeze zRaw) 20).f * (sgStateAt (ecdh4Freeze zRaw) 20).mat.v * (e0 : Int)) hp
  have h2 : (((sgStateAt (ecdh4Freeze zRaw) 20).f * (sgStateAt (ecdh4Freeze zRaw) 20).mat.v *
      (e0 : Int)).emod (p256 : Int)).toNat < p256 :=
    (Int.toNat_lt' hpN).mpr h1
  exact Nat.lt_trans h2 p256_lt_pow256

theorem mkZadduStep_lt (xIn aIn yIn qyIn zIn : Nat)
    (hx : xIn < 2 ^ 256) (ha : aIn < 2 ^ 256) (hy : yIn < 2 ^ 256)
    (hq : qyIn < 2 ^ 256) (hz : zIn < 2 ^ 256) :
    let zs := mkZadduStep xIn aIn yIn qyIn zIn
    zs.xIn < 2 ^ 256 ∧ zs.aIn < 2 ^ 256 ∧ zs.yIn < 2 ^ 256 ∧ zs.qyIn < 2 ^ 256 ∧
    zs.zIn < 2 ^ 256 ∧ zs.h2 < 2 ^ 256 ∧ zs.cVal < 2 ^ 256 ∧ zs.zNew < 2 ^ 256 ∧
    zs.w2 < 2 ^ 256 ∧ zs.dVal < 2 ^ 256 ∧ zs.rp < 2 ^ 256 ∧ zs.rp2 < 2 ^ 256 ∧
    zs.x3 < 2 ^ 256 ∧ zs.dW < 2 ^ 256 ∧ zs.uVal < 2 ^ 256 ∧ zs.tVal < 2 ^ 256 ∧
    zs.qyNew < 2 ^ 256 ∧ zs.y3 < 2 ^ 256 := by
  unfold mkZadduStep
  extract_lets
  exact ⟨hx, ha, hy, hq, hz, ecdh4Dbl_lt _, ecdh4Sqr_lt _, ecdh4Mul_lt _ _,
    ecdh4Mul_lt _ _, ecdh4Sub_lt _ _, ecdh4Sub_lt _ _, ecdh4Sqr_lt _,
    ecdh4Sub_lt _ _, ecdh4Sub_lt _ _, ecdh4Mul_lt _ _, ecdh4Mul_lt _ _,
    ecdh4Add_lt _ _, ecdh4Dbl_lt _⟩

theorem ecdh4FwdRun_lt (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2)
    (hs1 : s1.pxM < 2 ^ 256 ∧ s1.pyM < 2 ^ 256 ∧ s1.y2M < 2 ^ 256 ∧ s1.tblY0 < 2 ^ 256)
    (hs2 : s2.x1p < 2 ^ 256 ∧ s2.y1p < 2 ^ 256 ∧ s2.x2Out < 2 ^ 256 ∧ s2.y2p < 2 ^ 256) :
    ∀ d,
      let st := ecdh4FwdRun s1 s2 d
      st.xCur < 2 ^ 256 ∧ st.aCur < 2 ^ 256 ∧ st.yCur < 2 ^ 256 ∧
      st.qyCur < 2 ^ 256 ∧ st.zCur < 2 ^ 256 ∧
      (∀ i, st.tblX i < 2 ^ 256) ∧ (∀ i, st.tblY i < 2 ^ 256) ∧ (∀ i, st.h2s i < 2 ^ 256)
  | 0 => by
    refine ⟨hs2.2.2.1, hs2.1, hs2.2.2.2, hs2.2.1, hs1.2.2.1, ?_, ?_, ?_⟩
    · intro i
      change (if i = 0 then s1.pxM else if i = 1 then s2.x2Out else 0) < 2 ^ 256
      split
      · exact hs1.1
      · split
        · exact hs2.2.2.1
        · exact Nat.pow_pos (by decide)
    · intro i
      change (if i = 0 then s1.tblY0 else if i = 1 then s2.y2p else 0) < 2 ^ 256
      split
      · exact hs1.2.2.2
      · split
        · exact hs2.2.2.2
        · exact Nat.pow_pos (by decide)
    · intro _; exact Nat.pow_pos (by decide)
  | d + 1 => by
    have ih := ecdh4FwdRun_lt s1 s2 hs1 hs2 d
    let prev := ecdh4FwdRun s1 s2 d
    have hzs := mkZadduStep_lt prev.xCur prev.aCur prev.yCur prev.qyCur prev.zCur
      ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1
    let zs := mkZadduStep prev.xCur prev.aCur prev.yCur prev.qyCur prev.zCur
    have hst : ecdh4FwdRun s1 s2 (d + 1) =
        { xCur := zs.x3, aCur := zs.w2, yCur := zs.y3, qyCur := zs.qyNew, zCur := zs.zNew,
          tblX := fun i => if i = d + 2 then zs.x3 else prev.tblX i,
          tblY := fun i => if i = d + 2 then zs.y3 else prev.tblY i,
          h2s := fun i => if i = d then zs.h2 else prev.h2s i } := rfl
    rw [hst]
    refine ⟨hzs.2.2.2.2.2.2.2.2.2.2.2.2.1, hzs.2.2.2.2.2.2.2.2.1,
      hzs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hzs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hzs.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro i; dsimp only; split; exact hzs.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ih.2.2.2.2.2.1 i
    · intro i; dsimp only; split; exact hzs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact ih.2.2.2.2.2.2.1 i
    · intro i; dsimp only; split; exact hzs.2.2.2.2.2.1; exact ih.2.2.2.2.2.2.2 i

theorem ecdh4BwdRun_lt (fwd : Ecdh4FwdState) (invZ8 : Nat) (hinv : invZ8 < 2 ^ 256)
    (htX : ∀ i, fwd.tblX i < 2 ^ 256) (htY : ∀ i, fwd.tblY i < 2 ^ 256) :
    ∀ k,
      let st := ecdh4BwdRun fwd invZ8 k
      st.invZ < 2 ^ 256 ∧ (∀ i, st.tblX i < 2 ^ 256) ∧ (∀ i, st.tblY i < 2 ^ 256)
  | 0 => ⟨hinv, htX, htY⟩
  | k + 1 => by
    have ih := ecdh4BwdRun_lt fwd invZ8 hinv htX htY k
    let st := ecdh4BwdRun fwd invZ8 k
    let idx := 7 - k
    let invZ2 := ecdh4Sqr st.invZ
    let invZ3 := ecdh4Mul invZ2 st.invZ
    let xOut := ecdh4Mul (st.tblX idx) invZ2
    let yRaw := ecdh4Mul (st.tblY idx) invZ3
    let yOut := ecdh4Freeze yRaw
    let invZNext := if idx ≥ 2 then ecdh4Mul st.invZ (fwd.h2s (idx - 2)) else st.invZ
    have hst : ecdh4BwdRun fwd invZ8 (k + 1) =
        { invZ := invZNext
          tblX := fun j => if j = idx then xOut else st.tblX j
          tblY := fun j => if j = idx then yOut else st.tblY j } := rfl
    rw [hst]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [invZNext]; split; exact ecdh4Mul_lt _ _; exact ih.1
    · intro i; dsimp only; split; exact ecdh4Mul_lt _ _; exact ih.2.1 i
    · intro i; dsimp only; split; exact ecdh4Freeze_lt_pow _; exact ih.2.2 i

theorem ecdh4BwdStepAt_lt (fwd : Ecdh4FwdState) (invZ8 d : Nat) (hinv : invZ8 < 2 ^ 256)
    (htX : ∀ i, fwd.tblX i < 2 ^ 256) (htY : ∀ i, fwd.tblY i < 2 ^ 256) :
    let bs := ecdh4BwdStepAt fwd invZ8 d
    bs.invZIn < 2 ^ 256 ∧ bs.invZ2 < 2 ^ 256 ∧ bs.invZ3 < 2 ^ 256 ∧
    bs.xIn < 2 ^ 256 ∧ bs.yIn < 2 ^ 256 ∧ bs.xOut < 2 ^ 256 ∧
    bs.yRaw < 2 ^ 256 ∧ bs.yOut < 2 ^ 256 := by
  have hst := ecdh4BwdRun_lt fwd invZ8 hinv htX htY d
  unfold ecdh4BwdStepAt
  extract_lets
  exact ⟨hst.1, ecdh4Sqr_lt _, ecdh4Mul_lt _ _, hst.2.1 _, hst.2.2 _,
    ecdh4Mul_lt _ _, ecdh4Mul_lt _ _, ecdh4Freeze_lt_pow _⟩

theorem ecdh4BwdRun_tblY_lt_p256 (fwd : Ecdh4FwdState) (invZ8 : Nat)
    (h0 : fwd.tblY 0 < p256) :
    ∀ k ≤ 7, ∀ i, i = 0 ∨ (8 - k ≤ i ∧ i < 8) → (ecdh4BwdRun fwd invZ8 k).tblY i < p256
  | 0, _, i, hi => by
    rcases hi with rfl | ⟨h1, h2⟩
    · exact h0
    · omega
  | k + 1, hk, i, hi => by
    let st := ecdh4BwdRun fwd invZ8 k
    let idx := 7 - k
    let invZ2 := ecdh4Sqr st.invZ
    let invZ3 := ecdh4Mul invZ2 st.invZ
    let yRaw := ecdh4Mul (st.tblY idx) invZ3
    let yOut := ecdh4Freeze yRaw
    have hst : (ecdh4BwdRun fwd invZ8 (k + 1)).tblY i =
        if i = idx then yOut else st.tblY i := rfl
    rw [hst]
    split
    · exact ecdh4Freeze_lt _
    · rename_i hne
      apply ecdh4BwdRun_tblY_lt_p256 fwd invZ8 h0 k (by omega) i
      rcases hi with rfl | ⟨h1, h2⟩
      · exact .inl rfl
      · exact .inr ⟨by omega, h2⟩

theorem boothWin5_lt_32 (k win : Nat) : boothWin5 k win < 32 := by
  unfold boothWin5
  split <;> exact Nat.mod_lt _ (by decide)

theorem mkWin64Acc_lt (k : Nat) (tblX tblY : Nat → Nat)
    (hpx : tblX 0 < 2 ^ 256) (hpy : tblY 0 < 2 ^ 256) :
    let acc := mkWin64Acc k tblX tblY
    acc.x < 2 ^ 256 ∧ acc.y < 2 ^ 256 ∧ acc.z < 2 ^ 256 ∧ acc.zsq < 2 ^ 256 := by
  unfold mkWin64Acc
  split
  · exact ⟨hpx, hpy, ecdh4R_lt, ecdh4R_lt⟩
  · exact ⟨Nat.pow_pos (by decide), Nat.pow_pos (by decide),
      Nat.pow_pos (by decide), Nat.pow_pos (by decide)⟩

theorem calcAPre_lt (x zsq : Nat) :
    (calcAPre x zsq).1 < 2 ^ 256 ∧ (calcAPre x zsq).2 < 2 ^ 256 := by
  unfold calcAPre
  extract_lets
  exact ⟨ecdh4Add_lt _ _, ecdh4Add_lt _ _⟩

theorem mkDblStep_lt (acc : Ecdh4Acc) (aIn : Nat) (doNext : Bool)
    (hacc : acc.x < 2 ^ 256 ∧ acc.y < 2 ^ 256 ∧ acc.z < 2 ^ 256 ∧ acc.zsq < 2 ^ 256)
    (ha : aIn < 2 ^ 256) :
    let s := mkDblStep acc aIn doNext
    s.xIn < 2 ^ 256 ∧ s.yIn < 2 ^ 256 ∧ s.zIn < 2 ^ 256 ∧ s.aIn < 2 ^ 256 ∧
    s.dVal < 2 ^ 256 ∧ s.zNew < 2 ^ 256 ∧ s.zsqNew < 2 ^ 256 ∧ s.xNew < 2 ^ 256 ∧
    s.y4 < 2 ^ 256 ∧ s.dX < 2 ^ 256 ∧ s.pVal < 2 ^ 256 ∧ s.yNew < 2 ^ 256 ∧
    s.aPreA < 2 ^ 256 ∧ s.aPreT < 2 ^ 256 ∧ s.aNext < 2 ^ 256 := by
  have h1 : ∀ {a2 dVal zNew zsqNew spVal twoSp xNew y4 dX pVal twoP yNew aPreA aPreT aNext : Nat},
      dVal < 2 ^ 256 → zNew < 2 ^ 256 → zsqNew < 2 ^ 256 → xNew < 2 ^ 256 →
      y4 < 2 ^ 256 → dX < 2 ^ 256 → pVal < 2 ^ 256 → yNew < 2 ^ 256 →
      aPreA < 2 ^ 256 → aPreT < 2 ^ 256 → aNext < 2 ^ 256 →
      let s : Ecdh4DblStep :=
        { xIn := acc.x, yIn := acc.y, zIn := acc.z, zsqIn := acc.zsq, aIn,
          a2, dVal, zNew, zsqNew, spVal, twoSp, xNew, y4, dX, pVal, twoP, yNew,
          aPreA, aPreT, aNext }
      s.xIn < 2 ^ 256 ∧ s.yIn < 2 ^ 256 ∧ s.zIn < 2 ^ 256 ∧ s.aIn < 2 ^ 256 ∧
      s.dVal < 2 ^ 256 ∧ s.zNew < 2 ^ 256 ∧ s.zsqNew < 2 ^ 256 ∧ s.xNew < 2 ^ 256 ∧
      s.y4 < 2 ^ 256 ∧ s.dX < 2 ^ 256 ∧ s.pVal < 2 ^ 256 ∧ s.yNew < 2 ^ 256 ∧
      s.aPreA < 2 ^ 256 ∧ s.aPreT < 2 ^ 256 ∧ s.aNext < 2 ^ 256 :=
    fun h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      ⟨hacc.1, hacc.2.1, hacc.2.2.1, ha, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  unfold mkDblStep
  dsimp only
  apply h1 (a2 := 0) (spVal := 0) (twoSp := 0) (twoP := 0)
  · exact ecdh4Sqr_lt _
  · exact ecdh4Mul_lt _ _
  · exact ecdh4Sqr_lt _
  · exact ecdh4Sub_lt _ _
  · exact ecdh4Sqr_lt _
  · exact ecdh4Sub_lt _ _
  · exact ecdh4Mul_lt _ _
  · exact ecdh4Sub_lt _ _
  · exact (calcAPre_lt _ _).1
  · exact (calcAPre_lt _ _).2
  · cases doNext
    · exact ha
    · exact ecdh4Mul_lt _ _

def AccLt (a : Ecdh4Acc) : Prop :=
  a.x < 2 ^ 256 ∧ a.y < 2 ^ 256 ∧ a.z < 2 ^ 256 ∧ a.zsq < 2 ^ 256

theorem mkMadd_accOut_lt (acc : Ecdh4Acc) (qx qy : Nat) (zeroQ : Bool)
    (hacc : AccLt acc) (hqx : qx < 2 ^ 256) (hqy : qy < 2 ^ 256) :
    AccLt (mkMadd acc qx qy zeroQ).accOut := by
  dsimp only [mkMadd]
  cases zeroQ
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
    by_cases hzp : ecdh4Freeze acc.z = 0
    · simp only [hzp, decide_true, ↓reduceIte]; exact ⟨hqx, hqy, ecdh4R_lt, ecdh4R_lt⟩
    · simp only [hzp, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ecdh4Sub_lt _ _, ecdh4Dbl_lt _, ecdh4Mul_lt _ _, ecdh4Sqr_lt _⟩
  · simp only [↓reduceIte]; exact hacc

def Dbl4Lt (d4 : Ecdh4Dbl4) : Prop :=
  d4.qx < 2 ^ 256 ∧ d4.qy < 2 ^ 256 ∧ d4.a0 < 2 ^ 256 ∧ AccLt d4.accOut

theorem mkDbl4_lt (k win : Nat) (tblX tblY : Nat → Nat) (acc : Ecdh4Acc)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256) :
    Dbl4Lt (mkDbl4 k win tblX tblY acc) := by
  dsimp only [Dbl4Lt, mkDbl4, dblStepAcc]
  have hs3 : ∀ a ai, AccLt (dblStepAcc (mkDblStep a ai false)) := by
    intro a ai
    dsimp only [AccLt, dblStepAcc, mkDblStep]
    exact ⟨ecdh4Sub_lt _ _, ecdh4Sub_lt _ _, ecdh4Mul_lt _ _, ecdh4Sqr_lt _⟩
  have hmagLe : boothMag (boothWin5 k win) ≤ 8 := boothMag_le_8 _ (boothWin5_lt_32 k win)
  refine ⟨?_, ?_, ecdh4Mul_lt _ _, hs3 _ _⟩
  · by_cases hm : boothMag (boothWin5 k win) = 0
    · simp only [hm, ↓reduceIte]; exact Nat.pow_pos (by decide)
    · simp only [hm, ↓reduceIte]; exact htX _
  · by_cases hm : boothMag (boothWin5 k win) = 0
    · simp only [hm, ↓reduceIte]; exact ecdh4Cneg_lt_pow (Nat.zero_le _) _
    · simp only [hm, ↓reduceIte]; exact ecdh4Cneg_lt_pow (Nat.le_of_lt (htY _ (by omega))) _

theorem ecdh4MainAcc_lt (k : Nat) (tblX tblY : Nat → Nat)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256) :
    ∀ d, AccLt (ecdh4MainAcc k tblX tblY d)
  | 0 => mkWin64Acc_lt k tblX tblY (htX 0)
      (Nat.lt_trans (htY 0 (by decide)) p256_lt_pow256)
  | d + 1 => by
    have hd4 := mkDbl4_lt k (63 - d) tblX tblY (ecdh4MainAcc k tblX tblY d) htX htY
    exact mkMadd_accOut_lt _ _ _ _ hd4.2.2.2 hd4.1 hd4.2.1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
