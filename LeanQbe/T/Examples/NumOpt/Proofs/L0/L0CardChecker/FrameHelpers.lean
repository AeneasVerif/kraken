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
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers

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


namespace Kit

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

public theorem array64_chunk_off (p off off' : BitVec 64) (xs ys : List (BitVec 64))
    (h : off + BitVec.ofNat 64 (8 * xs.length) = off') :
    array64 (p + off) (xs ++ ys) = (array64 (p + off) xs ⋆ array64 (p + off') ys) := by
  rw [array64_append, BitVec.add_assoc, h]
public theorem array64_cons_off (p off off' x : BitVec 64) (xs : List (BitVec 64))
    (h : off + 8 = off') :
    array64 (p + off) (x :: xs) = (cell64 (p + off) x ⋆ array64 (p + off') xs) := by
  rw [array64_cons, BitVec.add_assoc, h]
public theorem array64_one (a x : BitVec 64) : array64 a [x] = cell64 a x := by
  change (cell64 a x ⋆ emp) = _; rw [sep_emp]
public theorem array64_slice_ro {base : BitVec 64} {ws : List (BitVec 64)}
    {off len : Nat} {m : Mem 64} {Rw : Mem 64 → Prop}
    (hm : (array64 base ws ⋆ Rw) m) (hfit : off + len ≤ ws.length) :
    ∃ R', (array64 (base + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆ R') m := by
  rw [array64_split_at base ws off (Nat.le_trans (Nat.le_add_right _ _) hfit),
    array64_split_at (base + BitVec.ofNat 64 (8 * off)) (ws.drop off) len
      (List.length_drop ▸ Nat.le_sub_of_add_le' hfit)] at hm
  exact ⟨array64 base (ws.take off) ⋆
    array64 (base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len))
      ((ws.drop off).drop len) ⋆ Rw, fperm% hm⟩
public theorem bv64_add_toNat_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
public theorem bv64_mul_toNat_of_lt {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
public theorem bv64_sub1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ _ from h))]; rfl
public theorem bv8_eq_3_add {a : BitVec 8} (h3 : 3 ≤ a.toNat) :
    a = BitVec.ofNat 8 (3 + (a.toNat - 3)) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.add_sub_of_le h3, Nat.mod_eq_of_lt a.isLt])
public theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun heq => h (congrArg (BitVec.setWidth 32) heq)
public theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
public theorem csConsts_nCoeff_nonneg {n : Nat} {nCoeffHi etaN : BitVec 64}
    (h : CsConstsOk n nCoeffHi etaN) : 0 ≤ f64ValRat nCoeffHi := by
  rcases h with ⟨_, _, nuHi, denLo, _, _, hnu, _, hdenPos, hcoeff, _⟩
  have h1 : (0 : Rat) ≤ (n : Rat) * u64 :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  exact Rat.le_trans (rat_div_nonneg (Rat.le_trans h1 hnu) hdenPos) hcoeff
public theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
public theorem f64Ge_zero_of_cmp {x : BitVec 64}
    (hf : f64IsFinite x = true) (hge : fcmpLeaf .ge .d x 0#64 = true) :
    0 ≤ f64ValRat x := by
  have h := (fcmpLeaf_eq_rat_ge hf f64IsFinite_zero).mp hge
  rwa [f64ValRat_zero] at h
public theorem fcmp_gt_false_le {a b : BitVec 64}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hf : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  refine Classical.byContradiction fun h => ?_
  have hgt := (fcmpLeaf_eq_rat_gt haF hbF).mpr (Rat.not_le.mp h)
  rw [hgt] at hf; cases hf
public theorem finCount_fin64_step {g : Nat} (hg : g < 64) (q : Fin 64 → Bool) :
    finCount (fun k : Fin 64 => decide (k.val < g + 1) && q k) =
      finCount (fun k : Fin 64 => decide (k.val < g) && q k) + (if q ⟨g, hg⟩ then 1 else 0) := by
  have hrat : (finCount (fun k : Fin 64 => decide (k.val < g + 1) && q k) : Rat) =
      (finCount (fun k : Fin 64 => decide (k.val < g) && q k) : Rat) +
        (if q ⟨g, hg⟩ then (1 : Rat) else 0) := by
    rw [finCount_cast_rat, finCount_cast_rat,
      show (if q ⟨g, hg⟩ then (1 : Rat) else 0) =
        finSum (fun k : Fin 64 => if k = ⟨g, hg⟩ then
          (if q ⟨g, hg⟩ then (1 : Rat) else 0) else 0) from
        (finSum_ite_eq ⟨g, hg⟩ _).symm, ← finSum_add]
    refine finSum_congr fun k => ?_
    by_cases hk : k.val = g
    · have hkf : k = ⟨g, hg⟩ := Fin.ext hk; subst hkf
      cases hq : q ⟨g, hg⟩ <;> simp [Rat.add_zero, Rat.zero_add]
    · have hne : k ≠ ⟨g, hg⟩ := fun h => hk (congrArg Fin.val h)
      have hiff : (k.val < g + 1) ↔ (k.val < g) :=
        ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hk, Nat.lt_succ_of_lt⟩
      simp [hne, hiff, Rat.add_zero]
  have hcast : ((finCount (fun k : Fin 64 => decide (k.val < g) && q k) +
      (if q ⟨g, hg⟩ then 1 else 0) : Nat) : Rat) =
      (finCount (fun k : Fin 64 => decide (k.val < g) && q k) : Rat) +
        (if q ⟨g, hg⟩ then (1 : Rat) else 0) := by
    cases q ⟨g, hg⟩ <;> simp [Rat.natCast_add, Rat.add_zero]
  exact Rat.natCast_inj.mp (hrat.trans hcast.symm)
public theorem finCount_lt_full {n : Nat} (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < n) && q k) = finCount q := by
  congr 1; funext k; simp [k.isLt]
public theorem finCount_lt_zero {n : Nat} (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < 0) && q k) = 0 := by
  have h : (finCount (fun k : Fin n => decide (k.val < 0) && q k) : Rat) = 0 := by
    rw [finCount_cast_rat]
    have hz : (fun k : Fin n => if (decide (k.val < 0) && q k) = true then (1 : Rat) else 0) =
      fun _ => 0 :=
      funext fun _ => by simp
    rw [hz]; exact finSum_zero
  exact Rat.natCast_inj.mp h
public theorem finSum_lt_full_eq {n : Nat} (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < n then f k else 0) = finSum f :=
  finSum_congr fun k => by simp [k.isLt]
public theorem finSum_lt_zero_eq {n : Nat} (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < 0 then f k else 0) = 0 := by
  have hz : (fun k : Fin n => if k.val < 0 then f k else 0) = fun _ => 0 :=
    funext fun k => by simp
  rw [hz]; exact finSum_zero
public theorem i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]
public theorem list_row_take_len {α : Type} {xs : List α} {rows cols r : Nat}
    (hlen : xs.length = rows * cols) (hr : r < rows) :
    ((xs.drop (r * cols)).take cols).length = cols := by
  rw [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.succ_mul r cols ▸ Nat.mul_le_mul_right cols hr))
public theorem mc_mk_wf {n p M maxD : Nat} {sb0 : L0C1Bufs}
    {cnHi tf cj : List (BitVec 64)} {cnOk : List (BitVec 8)}
    (hsbWf : L0C1BufsWf n p M maxD sb0)
    (h1 : cnHi.length = p) (h2 : cnOk.length = bwenAlign8 p)
    (h3 : tf.length = 128) (h4 : cj.length = p) :
    L0C1BufsWf n p M maxD
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf, cjWs := cj } :=
  ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, h1, h2, hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, h3, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h4, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
public theorem n_add_lt128 {c t : Nat} (ht : t < 16) (hc : decide (c + 16 ≤ 128) = true) :
    c + t < 128 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht c) (of_decide_eq_true hc)
public theorem n_align8_le (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_right _ ((x + 7) % 8)) (Nat.le_of_eq (Nat.div_add_mod (x + 7) 8))
public theorem n_le_align8 (x : Nat) : x ≤ bwenAlign8 x := by
  have h1 := Nat.div_add_mod (x + 7) 8
  have h2 : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide : 0 < 8))
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)
public theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
public theorem n_mul_add_lt {a b c d : Nat} (ha : a < d) (hb : b < c) : a * c + b < d * c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (Nat.succ_mul a c ▸ Nat.mul_le_mul_right c ha)
public theorem n_sub1_add1 {a : Nat} (h : 0 < a) : a = (a - 1) + 1 := (Nat.sub_add_cancel h).symm
public theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
public theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
public theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
public theorem scr_stack_cons {p stride sp : Nat} {sa : List (BitVec 8)} {sm : List (BitVec 64)}
    (hsp : 0 < sp) :
    decodeL0C1Stack p stride sa sm sp =
      decodeL0C1Node p stride sa sm (sp - 1) :: decodeL0C1Stack p stride sa sm (sp - 1) := by
  cases sp with
  | zero => exact absurd hsp (Nat.lt_irrefl 0)
  | succ k => rfl
public theorem sep_swap_left (P Q R : Mem 64 → Prop) :
    (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]
public theorem wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' → wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry
public theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry
public theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : ∀ m' : Mem 64, m' = m → wp Γ Q X e m') :
    wp Γ Q X e m := h m rfl
public theorem bv8_w32_toNat (a : BitVec 8) : (BitVec.setWidth 32 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (d_true rfl : 2 ^ 8 < 2 ^ 32))]
public theorem n_add_lt {a b c d : Nat} (hb : b < c) (h : decide (a + c ≤ d) = true) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) (d_true h)
public theorem n_add_lt_16mul {j p : Nat} (hj : j < p) : p + j < 16 * p :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj p)
    (Nat.two_mul p ▸ Nat.mul_le_mul_right p (d_true rfl))
public theorem n_align8_le_16392 {p : Nat} (hp : p ≤ 16384) : bwenAlign8 p ≤ 16392 :=
  Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.div_le_div_right (c := 8) (Nat.add_le_add_right hp 7)))
    (d_true rfl)
public theorem n_lt_16mul {a p : Nat} (ha : a < p) : a < l0c1TileB * p :=
  Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_left p (d_true rfl : 0 < 16))
public theorem n_mul8_lt64 {x : Nat} (h : x < 2 ^ 58) : 8 * x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (d_true rfl)) (d_true rfl)
public theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride :=
  list_row_take_len hlen hr
public theorem sos1_prod_lt {p md : Nat} (hp : p ≤ 16384) (hmd : md ≤ p + 2) :
    md * bwenAlign8 p < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans hmd (Nat.add_le_add_right hp 2))
    (Nat.le_trans (n_align8_le p) (Nat.add_le_add_right hp 7))) (by decide)
public theorem n_lt_succ_iff_ne {k a : Nat} (hne : k ≠ a) : (k < a + 1) ↔ (k < a) :=
  ⟨fun h => n_lt_succ_ne h hne, fun h => Nat.lt_succ_of_lt h⟩
public theorem n_sub1_ne {a : Nat} (h : 0 < a) : a - 1 ≠ a := Nat.ne_of_lt (n_sub1_lt h)
public theorem lift_ro_from_R {P R Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) (hro : ∀ mR, R mR → ∃ Rx, (Q ⋆ Rx) mR) :
    ∃ Rx, (Q ⋆ Rx) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨Rx, hRx⟩ := hro m2 h2
  refine ⟨P ⋆ Rx, ?_⟩
  have h12 : (P ⋆ (Q ⋆ Rx)) (m1 ∪ m2) := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩
  rwa [sep_swap_left] at h12
public theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b :=
  BitVec.eq_of_toNat_eq (by
    have h1 := congrArg BitVec.toNat h; rwa [bv8_w32_toNat, bv8_w32_toNat] at h1)
public theorem array64_row_split_mc {base : BitVec 64} {ws : List (BitVec 64)}
    {rows cols : Nat} {rBV cBV : BitVec 64}
    (hlen : ws.length = rows * cols) (hr : rBV.toNat < rows) (hcEq : cBV.toNat = cols)
    (hprod : rows * cols < 2 ^ 40) :
    array64 base ws =
      (array64 (base + rBV * cBV * 8#64) ((ws.drop (rBV.toNat * cols)).take cols) ⋆
        (array64 base (ws.take (rBV.toNat * cols)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)))
           (ws.drop (rBV.toNat * cols + cols)))) := by
  have h1 : rBV.toNat * cols ≤ ws.length := hlen ▸ Nat.mul_le_mul_right cols (Nat.le_of_lt hr)
  have h2 : rBV.toNat * cols + cols ≤ ws.length :=
    hlen ▸ (Nat.succ_mul rBV.toNat cols).symm ▸ Nat.mul_le_mul_right cols hr
  have hlt : rBV.toNat * cols < 2 ^ 58 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (hlen ▸ h1) hprod) (by decide)
  have h2lt : rBV.toNat * cols + cols < 2 ^ 58 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (hlen ▸ h2) hprod) (by decide)
  have hclt : cols < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_left cols _) h2lt
  have haddr : base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)) = base + rBV * cBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hcEq]
    rw [Nat.mod_eq_of_lt (n_mul8_lt64 hlt), Nat.mod_eq_of_lt (Nat.lt_trans hlt (d_true rfl)),
      show 8 % 2 ^ 64 = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.mul_comm _ 8 ▸ n_mul8_lt64 hlt), Nat.mul_comm]
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)) + BitVec.ofNat 64 (8 * cols) =
        base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (n_mul8_lt64 hlt), Nat.mod_eq_of_lt (n_mul8_lt64 hclt),
      Nat.mod_eq_of_lt (n_mul8_lt64 h2lt), ← Nat.mul_add, Nat.mod_eq_of_lt (n_mul8_lt64 h2lt)]
  rw [array64_split_at base ws (rBV.toNat * cols) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)))
      (ws.drop (rBV.toNat * cols)) cols (List.length_drop ▸ Nat.le_sub_of_add_le' h2),
    List.drop_drop, haddr2, haddr, sep_swap_left]
public theorem scr_ptr2_eq {base aBV bBV : BitVec 64} {a b : Nat}
    (ha : aBV.toNat = a) (hb : bBV.toNat = b) (h58 : a + b < 2 ^ 58) :
    base + aBV * 8#64 + bBV * 8#64 = base + BitVec.ofNat 64 (8 * (a + b)) := by
  have ha58 : a < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h58
  have hb58 : b < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h58
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ha, hb]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  rw [h8, Nat.mul_comm a 8, Nat.mul_comm b 8,
    Nat.mod_eq_of_lt (n_mul8_lt64 ha58), Nat.mod_eq_of_lt (n_mul8_lt64 hb58),
    ← Nat.mul_add, Nat.mod_eq_of_lt (n_mul8_lt64 h58)]
public theorem scr_ptr_eq {base offBV : BitVec 64} {off : Nat}
    (hoff : offBV.toNat = off) (h58 : off < 2 ^ 58) :
    base + offBV * 8#64 = base + BitVec.ofNat 64 (8 * off) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hoff]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  rw [h8, Nat.mul_comm off 8, Nat.mod_eq_of_lt (n_mul8_lt64 h58)]
public theorem array64_row_rejoin_mc {base : BitVec 64} {ws rowNew : List (BitVec 64)}
    {rows cols : Nat} {rBV cBV : BitVec 64}
    (hlen : ws.length = rows * cols) (hrow : rowNew.length = cols)
    (hr : rBV.toNat < rows) (hcEq : cBV.toNat = cols) (hprod : rows * cols < 2 ^ 40) :
    let ws' := ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)
    ws'.length = rows * cols ∧
    (∀ k : Nat, k < rows → ∀ j : Nat, j < cols →
      ws'.getD (k * cols + j) 0#64 =
        if k = rBV.toNat then rowNew.getD j 0#64 else ws.getD (k * cols + j) 0#64) ∧
    (array64 (base + rBV * cBV * 8#64) rowNew ⋆
      (array64 base (ws.take (rBV.toNat * cols)) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)))
         (ws.drop (rBV.toNat * cols + cols)))) = array64 base ws' := by
  have h1 : rBV.toNat * cols ≤ ws.length := hlen ▸ Nat.mul_le_mul_right cols (Nat.le_of_lt hr)
  have h2 : rBV.toNat * cols + cols ≤ ws.length :=
    hlen ▸ (Nat.succ_mul rBV.toNat cols).symm ▸ Nat.mul_le_mul_right cols hr
  have hlt1 : (ws.take (rBV.toNat * cols)).length = rBV.toNat * cols := List.length_take_of_le h1
  have hlen12 : (ws.take (rBV.toNat * cols) ++ rowNew).length = rBV.toNat * cols + cols := by
    rw [List.length_append, hlt1, hrow]
  have hlen' :
      (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).length =
        rows * cols := by
    rw [List.length_append, hlen12, List.length_drop, Nat.add_sub_of_le h2, hlen]
  refine ⟨hlen', ?_, ?_⟩
  · intro k _ j hj
    by_cases hlt : k < rBV.toNat
    · have hidx : k * cols + j < rBV.toNat * cols :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (Nat.succ_mul k cols ▸ Nat.mul_le_mul_right cols hlt)
      have hne : k ≠ rBV.toNat := Nat.ne_of_lt hlt
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hlen12 ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)),
        List.getElem?_append_left (hlt1 ▸ hidx), List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : k = rBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen12 ▸ Nat.add_lt_add_left hj _),
          List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq hlt1) (Nat.le_add_right _ _)),
          hlt1, Nat.add_sub_cancel_left]
      · have hgt : rBV.toNat < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have hge : rBV.toNat * cols + cols ≤ k * cols + j :=
          Nat.le_trans (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right cols hgt) (Nat.le_add_right _ _)
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (hlen12 ▸ hge), hlen12, List.getElem?_drop,
          Nat.add_sub_of_le hge]
  · symm
    have hsp := array64_row_split_mc (base := base)
      (ws := ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols))
      hlen' hr hcEq hprod
    have htake : (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).take
        (rBV.toNat * cols) = ws.take (rBV.toNat * cols) := by
      rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.take_of_length_le (Nat.le_of_eq hlt1)]
    have hmid : ((ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).drop
        (rBV.toNat * cols)).take cols = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.drop_of_length_le (Nat.le_of_eq hlt1), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hrow.symm),
        List.take_of_length_le (Nat.le_of_eq hrow)]
    have hdrop : (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).drop
        (rBV.toNat * cols + cols) = ws.drop (rBV.toNat * cols + cols) := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlen12.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen12), List.nil_append]
    rw [htake, hmid, hdrop] at hsp; exact hsp

end Kit

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
