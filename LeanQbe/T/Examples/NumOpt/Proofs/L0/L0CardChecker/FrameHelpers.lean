/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.FrameHelpers`: Shared Separation-Logic Framing Helpers (`<= std3`)

Provides compact, reusable framing lemmas for `BwenL0C1StateMem`, `L0C1StateMem`,
`L0C1CertRo`/`L0C1DualRo`/`L0C1StepRo`, column/row slicing of `array64` and `array (t := i8)`,
and `List.set` indexing across `SparsePrimal`, `DualTile`, `ScreenTop`, `StackSteps`, and
`ReplayAndEntry`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

@[expose] public section

def l0c1StList (s : BwenL0C1StateStruct) : List (BitVec 64) :=
  [s.cert.certified, s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.err_code,
   s.cert.tmp_lo, s.cert.tmp_hi,
   s.pPoolPHi, s.pPoolBeta, s.pWork2n, s.pColNormHi, s.pColNormOk,
   s.pStackAssign, s.pStackMm, s.pTileAssign, s.pTileTheta,
   s.pTileF64, s.pTileU64, s.pTileClG, s.pTileMpMax, s.pTileMpCnt,
   s.pCjBuf, s.pTmpBeta, s.flags, s.cardK, s.poolM, s.maxDepth,
   s.nComps, s.nEvents, s.stride, s.poolLen, s.sp, s.tileCnt,
   s.curPos, s.leavesChecked, s.deltaMin, s.nCoeffHi, s.etaN, s.minDLo]

def l0c1StHead5 (s : BwenL0C1StateStruct) : List (BitVec 64) :=
  [s.cert.certified, s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.err_code]

def l0c1StTail32 (s : BwenL0C1StateStruct) : List (BitVec 64) :=
  [s.pPoolPHi, s.pPoolBeta, s.pWork2n, s.pColNormHi, s.pColNormOk,
   s.pStackAssign, s.pStackMm, s.pTileAssign, s.pTileTheta,
   s.pTileF64, s.pTileU64, s.pTileClG, s.pTileMpMax, s.pTileMpCnt,
   s.pCjBuf, s.pTmpBeta, s.flags, s.cardK, s.poolM, s.maxDepth,
   s.nComps, s.nEvents, s.stride, s.poolLen, s.sp, s.tileCnt,
   s.curPos, s.leavesChecked, s.deltaMin, s.nCoeffHi, s.etaN, s.minDLo]

end

public section

theorem l0c1StList_eq (s : BwenL0C1StateStruct) :
    s.toWords = l0c1StList s := rfl

theorem l0c1StMem_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
        (array64 stPtr (l0c1StHead5 st) ⋆ array64 (stPtr + 56#64) (l0c1StTail32 st))) := by
  unfold BwenL0C1StateMem BwenL0C1StateStruct.toWords BwenL0C1OutStruct.toWords
  have h1 : (st.cert.certified :: st.cert.D_lo :: st.cert.P_hi :: st.cert.gap_hi ::
      st.cert.err_code :: st.cert.tmp_lo :: st.cert.tmp_hi :: l0c1StTail32 st) =
      l0c1StHead5 st ++ ([st.cert.tmp_lo, st.cert.tmp_hi] ++ l0c1StTail32 st) := rfl
  simp only [List.cons_append, List.nil_append]
  change array64 stPtr (l0c1StHead5 st ++ ([st.cert.tmp_lo, st.cert.tmp_hi] ++ l0c1StTail32 st)) = _
  rw [array64_append, array64_append]
  have hlen5 : (l0c1StHead5 st).length = 5 := rfl
  have hlen2 : ([st.cert.tmp_lo, st.cert.tmp_hi] : List (BitVec 64)).length = 2 := rfl
  rw [hlen5, hlen2]
  have ha1 : stPtr + BitVec.ofNat 64 (8 * 5) = stPtr + 40#64 := rfl
  have ha2 : stPtr + 40#64 + BitVec.ofNat 64 (8 * 2) = stPtr + 56#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2]
  have h2cells : array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi] =
      (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
    change (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
      (cell64 (stPtr + 40#64 + 8#64) st.cert.tmp_hi ⋆ emp)) = _
    rw [sep_emp, show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl]
  rw [h2cells]; ac_rfl

/-- Compact 3-cell split of `BwenL0C1StateMem` for `l0c1_pool_insert` (`pPoolPHi`, `pPoolBeta`,
`poolLen` + shielded 36 words) — 15× faster `FrameCalc` V2 than 39-word literal! -/
def l0c1StPoolShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi,
      st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi] ⋆
    array64 (stPtr + 72#64) [st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta,
      st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
      st.pCjBuf, st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth,
      st.nComps, st.nEvents, st.stride] ⋆
    array64 (stPtr + 248#64) [st.sp, st.tileCnt, st.curPos, st.leavesChecked,
      st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

theorem l0c1StMem_split_pool (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      (cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta ⋆
        cell64 (stPtr + 240#64) st.poolLen ⋆ l0c1StPoolShield stPtr st) := by
  unfold BwenL0C1StateMem BwenL0C1StateStruct.toWords BwenL0C1OutStruct.toWords l0c1StPoolShield
    Shield
  simp only [List.cons_append, List.nil_append]
  let w0 : List (BitVec 64) := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi,
      st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let w1 : List (BitVec 64) := [st.pPoolPHi, st.pPoolBeta]
  let w2 : List (BitVec 64) := [st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta,
      st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
      st.pCjBuf, st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth,
      st.nComps, st.nEvents, st.stride]
  let w3 : List (BitVec 64) := [st.poolLen]
  let w4 : List (BitVec 64) := [st.sp, st.tileCnt, st.curPos, st.leavesChecked,
      st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (w0 ++ (w1 ++ (w2 ++ (w3 ++ w4)))) = _
  rw [array64_append, array64_append, array64_append, array64_append]
  have h0 : w0.length = 7 := rfl
  have h1 : w1.length = 2 := rfl
  have h2 : w2.length = 21 := rfl
  have h3 : w3.length = 1 := rfl
  rw [h0, h1, h2, h3]
  have ha1 : stPtr + BitVec.ofNat 64 (8 * 7) = stPtr + 56#64 := rfl
  have ha2 : stPtr + 56#64 + BitVec.ofNat 64 (8 * 2) = stPtr + 72#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha3 : stPtr + 72#64 + BitVec.ofNat 64 (8 * 21) = stPtr + 240#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha4 : stPtr + 240#64 + BitVec.ofNat 64 (8 * 1) = stPtr + 248#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3, ha4]
  have hc1 : array64 (stPtr + 56#64) w1 =
      (cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta) := by
    change (cell64 (stPtr + 56#64) st.pPoolPHi ⋆
      (cell64 (stPtr + 56#64 + 8#64) st.pPoolBeta ⋆ emp)) = _
    rw [sep_emp, show stPtr + 56#64 + 8#64 = stPtr + 64#64 by rw [BitVec.add_assoc]; rfl]
  have hc3 : array64 (stPtr + 240#64) w3 = cell64 (stPtr + 240#64) st.poolLen := by
    change (cell64 (stPtr + 240#64) st.poolLen ⋆ emp) = _
    rw [sep_emp]
  rw [hc1, hc3]; ac_rfl

theorem l0c1StMem_join_pool (stPtr : BitVec 64) (st : BwenL0C1StateStruct) (newLen : BitVec 64) :
    (cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta ⋆
      cell64 (stPtr + 240#64) newLen ⋆ l0c1StPoolShield stPtr st) =
    BwenL0C1StateMem stPtr { st with poolLen := newLen } :=
  (l0c1StMem_split_pool stPtr { st with poolLen := newLen }).symm

theorem l0c1StMem_join_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (stPtr + 40#64) lo' ⋆ cell64 (stPtr + 48#64) hi' ⋆
      (array64 stPtr (l0c1StHead5 st) ⋆ array64 (stPtr + 56#64) (l0c1StTail32 st))) =
    BwenL0C1StateMem stPtr { st with cert := { st.cert with tmp_lo := lo', tmp_hi := hi' } } := by
  exact (l0c1StMem_split_tmp stPtr { st with cert :=
    { st.cert with tmp_lo := lo', tmp_hi := hi' } }).symm

theorem list_set_getD_eq {α : Type} (l : List α) (d : α) (i k : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD k d = if k = i then v else l.getD k d := by
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hi : k < (l.set k v).length),
      List.getElem_set_self, Option.getD_some]
  · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem array64_col_split {base : BitVec 64} {xs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hnM : n ≤ bwenMaxDim) (hpM : p ≤ l0c1MaxP) :
    array64 base xs =
      (array64 (base + jBV * nBV * 8#64) ((xs.drop (jBV.toNat * n)).take n) ⋆
        (array64 base (xs.take (jBV.toNat * n)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (jBV.toNat * n + n)))
           (xs.drop (jBV.toNat * n + n)))) := by
  have h1 : jBV.toNat * n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hj)
  have h2 : jBV.toNat * n + n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p,
      show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right n hj
  have hprod : jBV.toNat * n < 2 ^ 35 := by
    unfold bwenMaxDim at hnM; unfold l0c1MaxP at hpM
    have := Nat.mul_le_mul (by omega : jBV.toNat ≤ 16384) hnM; omega
  have haddr : base + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = base + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)];
    omega
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (jBV.toNat * n)) + BitVec.ofNat 64 (8 * n) =
        base + BitVec.ofNat 64 (8 * (jBV.toNat * n + n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold bwenMaxDim at hnM
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [array64_split_at base xs (jBV.toNat * n) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xs.drop (jBV.toNat * n)) n (by simp; omega),
    List.drop_drop, haddr2, haddr]
  ac_rfl

theorem col_take_len {xs : List (BitVec 64)} {n p j : Nat}
    (hlen : xs.length = n * p) (hj : j < p) :
    ((xs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]; omega

theorem col_take_getD {xs : List (BitVec 64)} {j n i : Nat} (hi : i < n) :
    ((xs.drop (j * n)).take n).getD i 0#64 = xs.getD (j * n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]

theorem array_i8_split_at (base : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) :
    array (t := i8) base bs =
      (array (t := i8) base (bs.take k) ⋆
        array (t := i8) (base + BitVec.ofNat 64 k) (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have h1 : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  conv => lhs; rw [h1]
  rw [array_append, hlen]
  have hsz : i8.bytes * k = k := by change 1 * k = k; omega
  rw [hsz]

theorem array_i8_row_split {base : BitVec 64} {bs : List (BitVec 8)}
    {rows stride : Nat} {rBV sBV : BitVec 64}
    (hlen : bs.length = rows * stride) (hr : rBV.toNat < rows) (hsEq : sBV.toNat = stride)
    (hprod : rows * stride < 2 ^ 40) :
    array (t := i8) base bs =
      (array (t := i8) (base + rBV * sBV) ((bs.drop (rBV.toNat * stride)).take stride) ⋆
        (array (t := i8) base (bs.take (rBV.toNat * stride)) ⋆
         array (t := i8) (base + BitVec.ofNat 64 (rBV.toNat * stride + stride))
           (bs.drop (rBV.toNat * stride + stride)))) := by
  have h1 : rBV.toNat * stride ≤ bs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (Nat.le_of_lt hr)
  have h2 : rBV.toNat * stride + stride ≤ bs.length := by
    rw [hlen, show rBV.toNat * stride + stride = (rBV.toNat + 1) *
      stride from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right stride hr
  have hlt : rBV.toNat * stride < 2 ^ 40 := by omega
  have haddr : base + BitVec.ofNat 64 (rBV.toNat * stride) = base + rBV * sBV := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hsEq]
  have haddr2 :
      base + BitVec.ofNat 64 (rBV.toNat * stride) + BitVec.ofNat 64 stride =
        base + BitVec.ofNat 64 (rBV.toNat * stride + stride) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [array_i8_split_at base bs (rBV.toNat * stride) h1,
    array_i8_split_at (base + BitVec.ofNat 64 (rBV.toNat * stride))
      (bs.drop (rBV.toNat * stride)) stride (by simp; omega),
    List.drop_drop, haddr2, haddr]
  ac_rfl

theorem array_i8_row_rejoin {base : BitVec 64} {bs rowNew : List (BitVec 8)}
    {rows stride : Nat} {rBV sBV : BitVec 64}
    (hlen : bs.length = rows * stride) (hrow : rowNew.length = stride)
    (hr : rBV.toNat < rows) (hsEq : sBV.toNat = stride)
    (hprod : rows * stride < 2 ^ 40) :
    let bs' := bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride + stride)
    bs'.length = rows * stride ∧
    (∀ k : Nat, k < rows → ∀ j : Nat, j < stride →
      bs'.getD (k * stride + j) 0#8 =
        if k = rBV.toNat then rowNew.getD j 0#8 else bs.getD (k * stride + j) 0#8) ∧
    (array (t := i8) (base + rBV * sBV) rowNew ⋆
      (array (t := i8) base (bs.take (rBV.toNat * stride)) ⋆
       array (t := i8) (base + BitVec.ofNat 64 (rBV.toNat * stride + stride))
         (bs.drop (rBV.toNat * stride + stride)))) = array (t := i8) base bs' := by
  have h1 : rBV.toNat * stride ≤ bs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (Nat.le_of_lt hr)
  have h2 : rBV.toNat * stride + stride ≤ bs.length := by
    rw [hlen, show rBV.toNat * stride + stride = (rBV.toNat + 1) *
      stride from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right stride hr
  have hlen' : (bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride +
    stride)).length =
      rows * stride := by
    simp only [List.length_append, List.length_take, List.length_drop, hrow, hlen]; omega
  refine ⟨hlen', ?_, ?_⟩
  · intro k hk j hj
    have hlt1 : (bs.take (rBV.toNat * stride)).length = rBV.toNat * stride := by simp; omega
    by_cases hlt : k < rBV.toNat
    · have hidx : k * stride + j < rBV.toNat * stride := by
        have : (k + 1) * stride ≤ rBV.toNat * stride := Nat.mul_le_mul_right stride hlt
        rw [Nat.succ_mul] at this; omega
      have hne : k ≠ rBV.toNat := by omega
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by simp; omega : k * stride + j < (bs.take (rBV.toNat * stride) ++ rowNew).length),
        List.getElem?_append_left (by omega : k * stride + j < (bs.take (rBV.toNat *
          stride)).length),
        List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : k = rBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega :
            rBV.toNat * stride + j < (bs.take (rBV.toNat * stride) ++ rowNew).length),
          List.getElem?_append_right (by omega :
            (bs.take (rBV.toNat * stride)).length ≤ rBV.toNat * stride + j),
          hlt1, show rBV.toNat * stride + j - rBV.toNat * stride = j by omega]
      · have hgt : rBV.toNat < k := by omega
        have hge : rBV.toNat * stride + stride ≤ k * stride + j := by
          have : (rBV.toNat + 1) * stride ≤ k * stride := Nat.mul_le_mul_right stride hgt
          rw [Nat.succ_mul] at this; omega
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega :
            (bs.take (rBV.toNat * stride) ++ rowNew).length ≤ k * stride + j),
          List.length_append, hlt1, hrow, List.getElem?_drop,
          show rBV.toNat * stride + stride + (k * stride + j - (rBV.toNat * stride + stride)) =
            k * stride + j by omega]
  · symm
    have hsp := array_i8_row_split (base := base)
      (bs := bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride + stride))
      hlen' hr hsEq hprod
    have hlt1 : (bs.take (rBV.toNat * stride)).length = rBV.toNat * stride := by simp; omega
    have htake : (bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride +
      stride)).take
        (rBV.toNat * stride) = bs.take (rBV.toNat * stride) := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hmid : ((bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride +
      stride)).drop
        (rBV.toNat * stride)).take stride = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride +
      stride)).drop
        (rBV.toNat * stride + stride) = bs.drop (rBV.toNat * stride + stride) := by
      rw [List.drop_append_of_le_length (by simp; omega),
        List.drop_of_length_le (by simp; omega), List.nil_append]
    rw [htake, hmid, hdrop] at hsp
    exact hsp

theorem certRo_lift {P : Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {flags lam0Ptr compPtr certWPtr : BitVec 64}
    {lam0Ws compWs certWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hro : L0C1CertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R) :
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) m) ∧
    (l0c1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m) := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨⟨Rl, hRl⟩, hC, ⟨Rw, hRw⟩⟩ := hro m2 h2
  refine ⟨⟨P ⋆ Rl, sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRl⟩) (by ac_rfl)⟩,
    fun hcd => ?_,
    ⟨P ⋆ Rw, sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRw⟩) (by ac_rfl)⟩⟩
  obtain ⟨Rc, hRc⟩ := hC hcd
  exact ⟨P ⋆ Rc, sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRc⟩) (by ac_rfl)⟩

theorem dualRo_lift {P : Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {flags lam0Ptr compPtr : BitVec 64} {lam0Ws compWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hro : L0C1DualRo flags lam0Ptr compPtr lam0Ws compWs R) :
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) m) ∧
    (l0c1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m) := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨⟨Rl, hRl⟩, hC⟩ := hro m2 h2
  refine ⟨⟨P ⋆ Rl, sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRl⟩) (by ac_rfl)⟩, fun hcd => ?_⟩
  obtain ⟨Rc, hRc⟩ := hC hcd
  exact ⟨P ⋆ Rc, sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRc⟩) (by ac_rfl)⟩

theorem stepRo_lift {P : Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {flags compPtr certWPtr : BitVec 64} {compWs certWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hro : L0C1StepRo flags compPtr certWPtr compWs certWs R) :
    (l0c1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m) := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨hC, ⟨Rw, hRw⟩⟩ := hro m2 h2
  refine ⟨fun hcd => ?_,
    ⟨P ⋆ Rw, sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRw⟩) (by ac_rfl)⟩⟩
  obtain ⟨Rc, hRc⟩ := hC hcd
  exact ⟨P ⋆ Rc, sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRc⟩) (by ac_rfl)⟩

theorem certRo_to_dualRo {flags lam0Ptr compPtr certWPtr : BitVec 64}
    {lam0Ws compWs certWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (h : L0C1CertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R) :
    L0C1DualRo flags lam0Ptr compPtr lam0Ws compWs R :=
  fun mR hmR => let x := h mR hmR; ⟨x.1, x.2.1⟩

theorem certRo_to_stepRo {flags lam0Ptr compPtr certWPtr : BitVec 64}
    {lam0Ws compWs certWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (h : L0C1CertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R) :
    L0C1StepRo flags compPtr certWPtr compWs certWs R :=
  fun mR hmR => let x := h mR hmR; ⟨x.2.1, x.2.2⟩

theorem l0c1PtEq_refl (st : BwenL0C1StateStruct) : L0C1PtEq st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem l0c1PtEq_trans {a b c : BwenL0C1StateStruct}
    (h1 : L0C1PtEq a b) (h2 : L0C1PtEq b c) : L0C1PtEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end

#assert_std3 l0c1StMem_split_tmp
#assert_std3 l0c1StMem_join_tmp
#assert_std3 array64_col_split
#assert_std3 array_i8_row_split
#assert_std3 array_i8_row_rejoin

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
