/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.FlatLemmas
import Init.Grind

/-!
# `NumOpt.Proofs.SolverHelpers`: Shared Pure Math, IEEE-754 Discharge & Work-Slab Framing

Zero-duplication shared helper library (`<= std3`, zero Mathlib) imported by all parallel
`Proofs/Solver/*` leaves:
1. **Sizing Arithmetic & Exact Work-Slab Framing (`VsolvStateMem` ↔ `bytes`):**
   `bwenVsolvWorkBytes_eq_of_valid`, `bwenVsolvWorkBytes_lt_2_60`, `bwenVsolvWorkBytes_mod8`,
   `array_i8_eq_bytes`, `bytes_eq_array_i8`, and bidirectional `vsolv_work_slab_split` carving
   `bytes workPtr (bytes64 wws)` into header, `BwenProbMem`, `BwenVsolvCfgMem`,
   `BwenVsolvStateMem`/`VsolvStateMem`, and `Rtail`, with lossless reverse rejoining preserving
   `wb'.take bwenOutHdrBytes` and `(wb'.drop bwenOutHdrBytes).take (8 * p)`.
2. **Zero-Clamp & Tier-1 Duality-to-Objective Helpers:**
   `bwenZeroClamp_boxFeas`, `ivClamp_finite_eq_ratClamp`, `ivClamp_zero_eq_bwenZeroClamp`,
   `ivClamp_zero_valid_bounds`, `tier1_obj_sub_le_of_cert`, `tier1_primal_lower_le_obj`,
   `tier1_obj_le_primal_upper`, and `tier1SolveConverges_congr`.
3. **IEEE-754 Scalar Proximal Step Rounding Bound:**
   `ratSoftAsym_lipschitz`, `ratSoftAsym_abs_le`, and `scalar_prox_step_ieee754_err`.
4. **`BwenBoxRegime` Closed-Form No-Overflow & Single-Coordinate CCD Step Discharge:**
   `regime_pow2_bounds`, `colSq_dot_bound_of_pow200`, `ccdDriftBound_*`,
   `regime_refresh_residual_drift`, `regime_dot_precond_corr`, and `regime_ccd_coord_step`.
5. **Full-Cycle Convergence Bridge (`Tier1CycleProgress` from Step List):**
   `approxCycle_boxFeas`, snoc step-extension helpers, and `regime_ccd_cycle_progress`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 1. Sizing Arithmetic & Exact Work-Slab Framing (`VsolvStateMem` ↔ `bytes`) -/

@[expose] public section

/-- Pointer-offset layout predicate (the 11 pointer fields of `VsolvInitLayout`, invariant across
`bwen_vsolv_solve_core` even as `st.iters` and `st.cert` change). -/
def VsolvPtrsAt (workPtr : BitVec 64) (n p ng : Nat) (st : BwenVsolvStateStruct) : Prop :=
  let effNg := if ng == 0 then 1 else ng
  let oBeta := bwenOutHdrBytes
  let oTheta := oBeta + p * 8
  let oScreen := oTheta + n * 8
  let oProb := oScreen + bwenAlign8 p
  let oCfg := oProb + bwenAlign8 104
  let oSt := oCfg + bwenAlign8 32
  let oCn2 := oSt + bwenAlign8 168
  let oCnh := oCn2 + p * 8
  let oGfrob := oCnh + p * 8
  let oR := oGfrob + effNg * 8
  let oW2n := oR + n * 8
  let oBPrev := oW2n + 2 * n * 8
  let oBTmp := oBPrev + p * 8
  let oRTmp := oBTmp + p * 8
  st.pBeta = workPtr + BitVec.ofNat 64 oBeta ∧
  st.pTheta = workPtr + BitVec.ofNat 64 oTheta ∧
  st.pScreen = workPtr + BitVec.ofNat 64 oScreen ∧
  st.pColNorm2 = workPtr + BitVec.ofNat 64 oCn2 ∧
  st.pColNormHi = workPtr + BitVec.ofNat 64 oCnh ∧
  st.pGrpFrob = workPtr + BitVec.ofNat 64 oGfrob ∧
  st.pR = workPtr + BitVec.ofNat 64 oR ∧
  st.pWork2n = workPtr + BitVec.ofNat 64 oW2n ∧
  st.pBetaPrev = workPtr + BitVec.ofNat 64 oBPrev ∧
  st.pBetaTmp = workPtr + BitVec.ofNat 64 oBTmp ∧
  st.pRTmp = workPtr + BitVec.ofNat 64 oRTmp

/-- All 11 backing arrays of `BwenVsolvState` at their canonical `workPtr` offsets. -/
def VsolvWorkArraysMem (workPtr : BitVec 64) (n p ng : Nat) (sb : VsolvBufs) : Mem 64 → Prop :=
  let effNg := if ng == 0 then 1 else ng
  let oBeta := bwenOutHdrBytes
  let oTheta := oBeta + p * 8
  let oScreen := oTheta + n * 8
  let oProb := oScreen + bwenAlign8 p
  let oCfg := oProb + bwenAlign8 104
  let oSt := oCfg + bwenAlign8 32
  let oCn2 := oSt + bwenAlign8 168
  let oCnh := oCn2 + p * 8
  let oGfrob := oCnh + p * 8
  let oR := oGfrob + effNg * 8
  let oW2n := oR + n * 8
  let oBPrev := oW2n + 2 * n * 8
  let oBTmp := oBPrev + p * 8
  let oRTmp := oBTmp + p * 8
  array64 (workPtr + BitVec.ofNat 64 oBeta) sb.betaWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oTheta) sb.thetaWs ⋆
  array (t := i8) (workPtr + BitVec.ofNat 64 oScreen) sb.scrBs ⋆
  array64 (workPtr + BitVec.ofNat 64 oCn2) sb.cn2Ws ⋆
  array64 (workPtr + BitVec.ofNat 64 oCnh) sb.cnhWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oGfrob) sb.gfrobWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oR) sb.rWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oW2n) sb.w2nWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oBPrev) sb.betaPrevWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oBTmp) sb.betaTmpWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oRTmp) sb.rTmpWs

/-- Per-coordinate residual drift bound after `j` CCD updates inside one covering cycle. -/
def ccdDriftBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) (j : Nat) : Rat :=
  ratPow (1 + u64) j * (R.δ_r0 + (j : Rat) * (4 * u64 * R.M_r + eta64))

/-- Exact pure IEEE-754 model of `bwen_vsolv_scalar_prox_step` (`bwen_verified_solver.h:51-63`)
on finite inputs. -/
def vsolvScalarProxStep (cJ aJ lpJ lnJ loJ hiJ : BitVec 64) : BitVec 64 :=
  let clamp (x : BitVec 64) : BitVec 64 :=
    if fcmpLeaf .lt .d x loJ then loJ
    else if fcmpLeaf .gt .d x hiJ then hiJ
    else x
  if !fcmpLeaf .gt .d aJ 0#64 then clamp 0#64
  else
    let xUnc :=
      if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
      else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then f64Div (f64Add cJ lnJ) aJ
      else 0#64
    clamp xUnc

end

public section

theorem bwenVsolvWorkBytes_eq_of_valid {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p) :
    bwenVsolvWorkBytes n p ng =
      let effNg := if ng == 0 then 1 else ng
      bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p +
      bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 +
      p * 8 + p * 8 + effNg * 8 + n * 8 + 2 * n * 8 + p * 8 + p * 8 + n * 8 := by
  unfold bwenMaxDim at hnM hpM
  unfold bwenVsolvWorkBytes bwenMaxDim
  have hfalse : (n == 0 || p == 0 || n > 1048576 || p > 1048576 || ng > p) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

theorem bwenVsolvWorkBytes_lt_2_60 (n p ng : Nat) :
    bwenVsolvWorkBytes n p ng < 2 ^ 60 := by
  unfold bwenVsolvWorkBytes bwenMaxDim bwenOutHdrBytes bwenAlign8
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    dsimp only
    split <;> omega

theorem bwenVsolvWorkBytes_mod8 (n p ng : Nat) :
    bwenVsolvWorkBytes n p ng % 8 = 0 := by
  unfold bwenVsolvWorkBytes bwenOutHdrBytes bwenAlign8
  split
  · rfl
  · dsimp only; omega

theorem valid_dims_of_bwenVsolvWorkBytes_ne_zero {n p ng : Nat}
    (h : bwenVsolvWorkBytes n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p := by
  unfold bwenVsolvWorkBytes at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    omega

theorem bwenVsolvWorkBytes_ne_zero_of_valid {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p) :
    bwenVsolvWorkBytes n p ng ≠ 0 := by
  rw [bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hng]
  dsimp only [bwenOutHdrBytes]; omega

theorem vsolvPtrsAt_of_initLayout {workPtr : BitVec 64} {ps : BwenProbStruct}
    {st : BwenVsolvStateStruct} (h : VsolvInitLayout workPtr ps st) :
    VsolvPtrsAt workPtr ps.n.toNat ps.p.toNat ps.nGroups.toNat st := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem vsolvStateMem_eq_of_ptrs {workPtr stPtr : BitVec 64} {n p ng : Nat}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    (hptrs : VsolvPtrsAt workPtr n p ng st) :
    VsolvStateMem stPtr st sb =
      (BwenVsolvStateMem stPtr st ⋆ VsolvWorkArraysMem workPtr n p ng sb) := by
  rcases hptrs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  unfold VsolvStateMem VsolvWorkArraysMem
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ac_rfl

private theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem toBytes1_u8_toBitVec (u : UInt8) :
    Int.toBytes 1 u.toBitVec.toInt = [u] := by
  have hu := u.toNat_lt
  have hmod : u.toBitVec.toInt % ((2 : Int) ^ (8 * 1)) = (u.toNat : Int) := by
    rw [BitVec.toInt_eq_msb_cond]
    have ha : 0 ≤ (u.toNat : Int) ∧ (u.toNat : Int) < (2 : Int) ^ (8 * 1) :=
      ⟨Int.natCast_nonneg _, by omega⟩
    have hnat : u.toBitVec.toNat = u.toNat := rfl
    rw [hnat]
    cases u.toBitVec.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.emod_eq_of_lt ha.1 ha.2
    · simp only [↓reduceIte]
      have hpow : (2 : Int) ^ (8 * 1) = (2 ^ 8 : Nat) := rfl
      rw [← hpow, Int.sub_emod_right]; exact Int.emod_eq_of_lt ha.1 ha.2
  rw [← Int.toBytes_emod 1 u.toBitVec.toInt]
  dsimp only [Int.take]
  rw [hmod]
  simp only [Int.toBytes, Int.take]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem bytesOf_i8_map_toBitVec (bs : List UInt8) :
    bytesOf (t := i8) (bs.map UInt8.toBitVec) = bs := by
  induction bs with
  | nil => rfl
  | cons u rest ih =>
    change Int.toBytes 1 ((u.toBitVec).setWidth 8).toInt ++
      bytesOf (t := i8) (rest.map UInt8.toBitVec) = u :: rest
    rw [BitVec.setWidth_eq, toBytes1_u8_toBitVec, ih]
    rfl

theorem array_i8_eq_bytes (a : BitVec 64) (xs : List (BitVec 8)) (h : xs.length ≤ 2 ^ 64) :
    array (t := i8) a xs = bytes a (bytesOf (t := i8) xs) := by
  have h1 : i8.bytes * xs.length ≤ 2 ^ 64 := by change 1 * xs.length ≤ 2 ^ 64; omega
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i8) a xs h1 hm).symm
  · rintro rfl; exact array_bytes (t := i8) a xs h1

theorem bytes_eq_array_i8 (a : BitVec 64) (bs : List UInt8) (h : bs.length ≤ 2 ^ 64) :
    bytes a bs = array (t := i8) a (bs.map UInt8.toBitVec) := by
  rw [array_i8_eq_bytes a (bs.map UInt8.toBitVec) (by simpa using h), bytesOf_i8_map_toBitVec]

private def bwenProbOfList (ws : List (BitVec 64)) : BwenProbStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64, ws.getD 12 0#64⟩

private theorem bwenProbOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 13) :
    (bwenProbOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenProbOfList, BwenProbStruct.toWords]

private def bwenVsolvCfgOfList (ws : List (BitVec 64)) : BwenVsolvCfgStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64,
   u64ToU32Lo (ws.getD 2 0#64), u64ToU32Hi (ws.getD 2 0#64),
   u64ToU32Lo (ws.getD 3 0#64), u64ToU32Hi (ws.getD 3 0#64)⟩

private theorem bwenVsolvCfgOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 4) :
    (bwenVsolvCfgOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp_all [bwenVsolvCfgOfList, BwenVsolvCfgStruct.toWords]

private def bwenVsolvStateOfList (ws : List (BitVec 64)) : BwenVsolvStateStruct :=
  ⟨⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
    ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64, ws.getD 8 0#64⟩,
   ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64, ws.getD 12 0#64, ws.getD 13 0#64,
   ws.getD 14 0#64, ws.getD 15 0#64, ws.getD 16 0#64, ws.getD 17 0#64, ws.getD 18 0#64,
   ws.getD 19 0#64, ws.getD 20 0#64⟩

private theorem bwenVsolvStateOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 21) :
    (bwenVsolvStateOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14,
    _ | ⟨w15, _ | ⟨w16, _ | ⟨w17, _ | ⟨w18, _ | ⟨w19, _ | ⟨w20,
    _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenVsolvStateOfList, BwenVsolvStateStruct.toWords, BwenCertOutStruct.toWords]

private theorem bytes_join2 (a : BitVec 64) (b1 b2 : List UInt8)
    (h : b1.length + b2.length ≤ 2 ^ 64) :
    (bytes a b1 ⋆ bytes (a + BitVec.ofNat 64 b1.length) b2) = bytes a (b1 ++ b2) :=
  (Mem.At_append_sep b1 b2 a h).symm

private theorem array64_split_chain (a : BitVec 64) (ws : List (BitVec 64)) :
    ∀ (off : Nat) (lens : List Nat), off + lens.sum ≤ ws.length →
      array64 (a + BitVec.ofNat 64 (8 * off)) (ws.drop off) =
        (lens.foldr
          (fun len acc => fun k =>
            array64 (a + BitVec.ofNat 64 (8 * k)) ((ws.drop k).take len) ⋆ acc (k + len))
          (fun k => array64 (a + BitVec.ofNat 64 (8 * k)) (ws.drop k))
          off)
  | _, [], _ => rfl
  | off, len :: rest, h => by
    simp only [List.sum_cons] at h
    rw [array64_split_at _ (ws.drop off) len (by simp; omega), List.drop_drop,
      BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * off + 8 * len = 8 * (off + len) by omega]
    rw [array64_split_chain a ws (off + len) rest (by omega)]
    rfl

private theorem sep_perm_slab_fwd
    {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ (A1 ⋆ (A2 ⋆ ((A3 ⋆ A4) ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (A11 ⋆ (A12 ⋆
      (A13 ⋆ (A14 ⋆ (A15 ⋆ A16))))))))))))))) m) :
    (A0 ⋆ A5 ⋆ A6 ⋆ A7 ⋆
      (A1 ⋆ A2 ⋆ A3 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15) ⋆ (A4 ⋆ A16)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_perm_slab_rev
    {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A5 ⋆ A6 ⋆ A7 ⋆
      (A1 ⋆ A2 ⋆ A3 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15) ⋆ (A4 ⋆ A16)) m) :
    ((A0 ⋆ A1 ⋆ A2) ⋆ (A3 ⋆ A4) ⋆
      (A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16)) m :=
  sep_cast h (by ac_rfl)

private theorem vsolv_slab_offs (n p ng : Nat) :
    let effNg := if ng == 0 then 1 else ng
    let wScr := bwenAlign8 p / 8
    let hdrAndOut := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
    let w0 := 8; let w1 := w0 + p; let w2 := w1 + n; let w3 := w2 + wScr
    let w4 := w3 + 13; let w5 := w4 + 4; let w6 := w5 + 21; let w7 := w6 + p
    let w8 := w7 + p; let w9 := w8 + effNg; let w10 := w9 + n; let w11 := w10 + 2 * n
    let w12 := w11 + p; let w13 := w12 + p
    8 * w0 = bwenOutHdrBytes ∧
    8 * w1 = bwenOutHdrBytes + p * 8 ∧
    8 * w2 = bwenOutHdrBytes + p * 8 + n * 8 ∧
    8 * w3 = hdrAndOut ∧
    8 * w4 = hdrAndOut + 104 ∧
    8 * w5 = hdrAndOut + 104 + 32 ∧
    8 * w6 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 ∧
    8 * w7 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 ∧
    8 * w8 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 ∧
    8 * w9 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 ∧
    8 * w10 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 + n * 8 ∧
    8 * w11 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 + n * 8 + 2 * n * 8 ∧
    8 * w12 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 + n * 8 + 2 * n * 8 + p * 8 ∧
    8 * w13 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 + n * 8 + 2 * n * 8 + p * 8 + p * 8 := by
  have hScrMul : (bwenAlign8 p / 8) * 8 = bwenAlign8 p := bwenAlign8_div8_mul8 p
  dsimp only [bwenOutHdrBytes, bwenAlign8] at hScrMul ⊢
  omega

private theorem vsolv_work_slab_rejoin_raw {workPtr : BitVec 64} {n p ng totalWords : Nat}
    {padBs : List UInt8} {tailWs : List (BitVec 64)}
    {hdrWs' : List (BitVec 64)} {ps' : BwenProbStruct} {cfg' : BwenVsolvCfgStruct}
    {st' : BwenVsolvStateStruct} {sb' : VsolvBufs} {m' : Mem 64}
    (hlen60 : totalWords * 8 < 2 ^ 60)
    (hw14Le : 8 + p + n + bwenAlign8 p / 8 + 13 + 4 + 21 + p + p +
      (if ng == 0 then 1 else ng) + n + 2 * n + p + p + n ≤ totalWords)
    (hPadLen : padBs.length = bwenAlign8 p - p)
    (hTailLen : tailWs.length = totalWords - (8 + p + n + bwenAlign8 p / 8 + 13 + 4 + 21 + p + p +
      (if ng == 0 then 1 else ng) + n + 2 * n + p + p + n))
    (hhdrL : hdrWs'.length = 8) (hwf : VsolvBufsWf n p ng st' sb')
    (hm' :
      let hdrAndOut := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
      let oScreen := bwenOutHdrBytes + p * 8 + n * 8
      let w14 := 8 + p + n + bwenAlign8 p / 8 + 13 + 4 + 21 + p + p +
        (if ng == 0 then 1 else ng) + n + 2 * n + p + p + n
      (array64 workPtr hdrWs' ⋆
        BwenProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps' ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg' ⋆
        BwenVsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' ⋆
        VsolvWorkArraysMem workPtr n p ng sb' ⋆
        (bytes (workPtr + BitVec.ofNat 64 (oScreen + p)) padBs ⋆
          array64 (workPtr + BitVec.ofNat 64 (8 * w14)) tailWs)) m') :
    ∃ wb' : List UInt8,
      wb'.length = totalWords * 8 ∧
      bytes workPtr wb' m' ∧
      wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
      (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs := by
  let effNg := if ng == 0 then 1 else ng
  let wScr := bwenAlign8 p / 8
  have hScrMul : wScr * 8 = bwenAlign8 p := bwenAlign8_div8_mul8 p
  have hpLeScr : p ≤ bwenAlign8 p := by unfold bwenAlign8; omega
  let w0 := 8; let w1 := w0 + p; let w2 := w1 + n; let w3 := w2 + wScr
  let w4 := w3 + 13; let w5 := w4 + 4; let w6 := w5 + 21; let w7 := w6 + p
  let w8 := w7 + p; let w9 := w8 + effNg; let w10 := w9 + n; let w11 := w10 + 2 * n
  let w12 := w11 + p; let w13 := w12 + p; let w14 := w13 + n
  have hOffs := vsolv_slab_offs n p ng
  rcases hwf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  let preWs := hdrWs' ++ sb'.betaWs ++ sb'.thetaWs
  let postWs := ps'.toWords ++ cfg'.toWords ++ st'.toWords ++
    sb'.cn2Ws ++ sb'.cnhWs ++ sb'.gfrobWs ++ sb'.rWs ++ sb'.w2nWs ++
    sb'.betaPrevWs ++ sb'.betaTmpWs ++ sb'.rTmpWs ++ tailWs
  let midBs := bytesOf (t := i8) sb'.scrBs ++ padBs
  let wb' := bytes64 preWs ++ midBs ++ bytes64 postWs
  have hPreLen : preWs.length = w2 := by
    dsimp only [preWs, w2, w1, w0]; simp [hhdrL, hbL, hthL]; omega
  have hMidLen : midBs.length = bwenAlign8 p := by
    dsimp only [midBs]; rw [List.length_append, bytesOf_length, hscL, hPadLen]
    change 1 * p + (bwenAlign8 p - p) = bwenAlign8 p; omega
  have hPostLen : postWs.length = totalWords - w3 := by
    dsimp only [postWs]
    simp only [List.length_append, bwenProbStruct_toWords_length,
      bwenVsolvCfgStruct_toWords_length, bwenVsolvStateStruct_toWords_length,
      hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL, hTailLen]
    dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, wScr, effNg] at *
    omega
  have hw3Le : w3 ≤ totalWords := by
    dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, wScr, effNg] at *
    omega
  have hWbLen : wb'.length = totalWords * 8 := by
    dsimp only [wb']
    rw [List.length_append, List.length_append, bytes64_length_eq, bytes64_length_eq,
      hPreLen, hMidLen, hPostLen]
    dsimp only [w3, w2] at hScrMul hw3Le ⊢
    omega
  have hPreArr : array64 workPtr preWs =
      (array64 workPtr hdrWs' ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w0)) sb'.betaWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w1)) sb'.thetaWs) := by
    dsimp only [preWs]
    rw [array64_append, array64_append]
    simp only [List.length_append, hhdrL, hbL, w0, w1, sep_assoc]
  have hPostArr : array64 (workPtr + BitVec.ofNat 64 (8 * w3)) postWs =
      (array64 (workPtr + BitVec.ofNat 64 (8 * w3)) ps'.toWords ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w4)) cfg'.toWords ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w5)) st'.toWords ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w6)) sb'.cn2Ws ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w7)) sb'.cnhWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w8)) sb'.gfrobWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w9)) sb'.rWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w10)) sb'.w2nWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w11)) sb'.betaPrevWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w12)) sb'.betaTmpWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w13)) sb'.rTmpWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w14)) tailWs) := by
    dsimp only [postWs]
    repeat rw [array64_append]
    simp only [List.length_append, bwenProbStruct_toWords_length,
      bwenVsolvCfgStruct_toWords_length, bwenVsolvStateStruct_toWords_length,
      hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL, BitVec.add_assoc, ← BitVec.ofNat_add,
      sep_assoc]
    have ha4 : 8 * w3 + 8 * 13 = 8 * w4 := by dsimp only [w4]; omega
    have ha5 : 8 * w3 + 8 * (13 + 4) = 8 * w5 := by dsimp only [w5, w4]; omega
    have ha6 : 8 * w3 + 8 * (13 + 4 + 21) = 8 * w6 := by dsimp only [w6, w5, w4]; omega
    have ha7 : 8 * w3 + 8 * (13 + 4 + 21 + p) = 8 * w7 := by dsimp only [w7, w6, w5, w4]; omega
    have ha8 : 8 * w3 + 8 * (13 + 4 + 21 + p + p) = 8 * w8 := by
      dsimp only [w8, w7, w6, w5, w4]; omega
    have ha9 : 8 * w3 + 8 * (13 + 4 + 21 + p + p + effNg) = 8 * w9 := by
      dsimp only [w9, w8, w7, w6, w5, w4]; omega
    have ha10 : 8 * w3 + 8 * (13 + 4 + 21 + p + p + effNg + n) = 8 * w10 := by
      dsimp only [w10, w9, w8, w7, w6, w5, w4]; omega
    have ha11 : 8 * w3 + 8 * (13 + 4 + 21 + p + p + effNg + n + 2 * n) = 8 * w11 := by
      dsimp only [w11, w10, w9, w8, w7, w6, w5, w4]; omega
    have ha12 : 8 * w3 + 8 * (13 + 4 + 21 + p + p + effNg + n + 2 * n + p) = 8 * w12 := by
      dsimp only [w12, w11, w10, w9, w8, w7, w6, w5, w4]; omega
    have ha13 : 8 * w3 + 8 * (13 + 4 + 21 + p + p + effNg + n + 2 * n + p + p) = 8 * w13 := by
      dsimp only [w13, w12, w11, w10, w9, w8, w7, w6, w5, w4]; omega
    have ha14 : 8 * w3 + 8 * (13 + 4 + 21 + p + p + effNg + n + 2 * n + p + p + n) = 8 * w14 := by
      dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4]; omega
    rw [ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14]
  have hMidSep :
      (array (t := i8) (workPtr + BitVec.ofNat 64 (8 * w2)) sb'.scrBs ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w2 + p)) padBs) =
      bytes (workPtr + BitVec.ofNat 64 (8 * w2)) midBs := by
    rw [array_i8_eq_bytes _ sb'.scrBs (by rw [hscL]; dsimp only [w3, w2, w1, w0] at hw3Le; omega)]
    have hboL : (bytesOf (t := i8) sb'.scrBs).length = p := by
      rw [bytesOf_length, hscL]; change 1 * p = p; omega
    have haddr : workPtr + BitVec.ofNat 64 (8 * w2 + p) =
        workPtr + BitVec.ofNat 64 (8 * w2) +
        BitVec.ofNat 64 (bytesOf (t := i8) sb'.scrBs).length := by
      rw [hboL, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [haddr]
    exact bytes_join2 _ _ _ (by rw [hboL, hPadLen]; dsimp only [w3, w2] at hScrMul hw3Le; omega)
  have hm1 : (array64 workPtr preWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (8 * w2)) midBs ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * w3)) postWs) m' := by
    unfold BwenProbMem BwenVsolvCfgMem BwenVsolvStateMem VsolvWorkArraysMem at hm'
    dsimp only at hm'
    rw [hPreArr, ← hMidSep, hPostArr]
    rw [hOffs.1, hOffs.2.1, hOffs.2.2.1, hOffs.2.2.2.1, hOffs.2.2.2.2.1,
      hOffs.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact sep_perm_slab_rev hm'
  have hPreBytesLen : (bytes64 preWs).length = 8 * w2 := by rw [bytes64_length_eq, hPreLen]
  have hPostBytesLen : (bytes64 postWs).length = 8 * (totalWords - w3) := by
    rw [bytes64_length_eq, hPostLen]
  have hJoinAll :
      (array64 workPtr preWs ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w2)) midBs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w3)) postWs) =
      bytes workPtr wb' := by
    rw [array64_eq_bytes workPtr preWs (by rw [hPreLen]; dsimp only [w3] at hw3Le; omega),
      array64_eq_bytes _ postWs (by rw [hPostLen]; omega)]
    have h1 : (bytes workPtr (bytes64 preWs) ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w2)) midBs) =
        bytes workPtr (bytes64 preWs ++ midBs) := by
      rw [← hPreBytesLen]
      exact bytes_join2 workPtr (bytes64 preWs) midBs
        (by rw [hPreBytesLen, hMidLen]; dsimp only [w3, w2] at hScrMul hw3Le; omega)
    have h2 : (bytes workPtr (bytes64 preWs ++ midBs) ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w3)) (bytes64 postWs)) =
        bytes workPtr wb' := by
      have hl12 : (bytes64 preWs ++ midBs).length = 8 * w3 := by
        rw [List.length_append, hPreBytesLen, hMidLen]; dsimp only [w3]; omega
      rw [← hl12]
      exact bytes_join2 workPtr _ _ (by rw [hl12, hPostBytesLen]; omega)
    rw [h1, h2]
  have hWbExpand : wb' = bytes64 hdrWs' ++ (bytes64 sb'.betaWs ++
      (bytes64 sb'.thetaWs ++ midBs ++ bytes64 postWs)) := by
    dsimp only [wb', preWs]
    rw [bytes64_append, bytes64_append]
    simp only [List.append_assoc]
  have hHdrBytesLen : (bytes64 hdrWs').length = bwenOutHdrBytes := by
    rw [bytes64_length_eq, hhdrL]; rfl
  have hBetaBytesLen : (bytes64 sb'.betaWs).length = 8 * p := by
    rw [bytes64_length_eq, hbL]
  refine ⟨wb', hWbLen, hJoinAll ▸ hm1, ?_, ?_⟩
  · rw [hWbExpand, ← hHdrBytesLen, List.take_left]
  · rw [hWbExpand, ← hHdrBytesLen, List.drop_left, ← hBetaBytesLen, List.take_left]

/-- Exact bidirectional work-slab framing for `bwen_vsolv_solve_and_check_bytes`:
carves `bytes workPtr (bytes64 wws)` into header, `BwenProbMem`, `BwenVsolvCfgMem`,
`BwenVsolvStateMem`, `VsolvWorkArraysMem` (with `VsolvBufsWf`, `screen` as `array (t := i8)`),
and `Rtail`; and provides BOTH raw-array and packed-`VsolvStateMem` reverse rejoining producing
`wb'` of length `wws.length * 8` with exact header and `beta` byte slices! -/
theorem vsolv_work_slab_split {workPtr : BitVec 64} {wws : List (BitVec 64)} {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hneed : bwenVsolvWorkBytes n p ng ≤ wws.length * 8) (hlen60 : wws.length * 8 < 2 ^ 60) :
    let hdrAndOut := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
    let probPtr := workPtr + BitVec.ofNat 64 hdrAndOut
    let cfgPtr := workPtr + BitVec.ofNat 64 (hdrAndOut + 104)
    let stPtr := workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)
    ∃ (hdrWs0 : List (BitVec 64)) (ps0 : BwenProbStruct) (cfg0 : BwenVsolvCfgStruct)
      (st0 : BwenVsolvStateStruct) (sb0 : VsolvBufs) (Rtail : Mem 64 → Prop),
      hdrWs0.length = 8 ∧
      (∀ st : BwenVsolvStateStruct, VsolvBufsWf n p ng st sb0) ∧
      (∀ m0, bytes workPtr (bytes64 wws) m0 →
        (array64 workPtr hdrWs0 ⋆
          BwenProbMem probPtr ps0 ⋆
          BwenVsolvCfgMem cfgPtr cfg0 ⋆
          BwenVsolvStateMem stPtr st0 ⋆
          VsolvWorkArraysMem workPtr n p ng sb0 ⋆ Rtail) m0) ∧
      (∀ (hdrWs' : List (BitVec 64)) (ps' : BwenProbStruct) (cfg' : BwenVsolvCfgStruct)
        (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        hdrWs'.length = 8 → VsolvBufsWf n p ng st' sb' →
        (array64 workPtr hdrWs' ⋆
          BwenProbMem probPtr ps' ⋆
          BwenVsolvCfgMem cfgPtr cfg' ⋆
          BwenVsolvStateMem stPtr st' ⋆
          VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail) m' →
        ∃ wb' : List UInt8,
          wb'.length = wws.length * 8 ∧
          bytes workPtr wb' m' ∧
          wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
          (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs) ∧
      (∀ (hdrWs' : List (BitVec 64)) (ps' : BwenProbStruct) (cfg' : BwenVsolvCfgStruct)
        (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        hdrWs'.length = 8 → VsolvBufsWf n p ng st' sb' → VsolvPtrsAt workPtr n p ng st' →
        (array64 workPtr hdrWs' ⋆
          BwenProbMem probPtr ps' ⋆
          BwenVsolvCfgMem cfgPtr cfg' ⋆
          VsolvStateMem stPtr st' sb' ⋆ Rtail) m' →
        ∃ wb' : List UInt8,
          wb'.length = wws.length * 8 ∧
          bytes workPtr wb' m' ∧
          wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
          (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs) := by
  intro hdrAndOut probPtr cfgPtr stPtr
  let effNg := if ng == 0 then 1 else ng
  let wScr := bwenAlign8 p / 8
  have hScrMul : wScr * 8 = bwenAlign8 p := bwenAlign8_div8_mul8 p
  have hpLeScr : p ≤ bwenAlign8 p := by unfold bwenAlign8; omega
  let w0 := 8; let w1 := w0 + p; let w2 := w1 + n; let w3 := w2 + wScr
  let w4 := w3 + 13; let w5 := w4 + 4; let w6 := w5 + 21; let w7 := w6 + p
  let w8 := w7 + p; let w9 := w8 + effNg; let w10 := w9 + n; let w11 := w10 + 2 * n
  let w12 := w11 + p; let w13 := w12 + p; let w14 := w13 + n
  have hWorkEq : bwenVsolvWorkBytes n p ng = 8 * w14 := by
    rw [bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hng]
    dsimp only [bwenOutHdrBytes, bwenAlign8, w14, w13, w12, w11, w10, w9, w8, w7, w6,
      w5, w4, w3, w2, w1, w0, wScr, effNg] at hScrMul ⊢
    omega
  have hw14Le : w14 ≤ wws.length := by omega
  let hdrWs0 := wws.take 8
  let betaWs0 := (wws.drop w0).take p
  let thetaWs0 := (wws.drop w1).take n
  let scrWs0 := (wws.drop w2).take wScr
  let scrAllBs := bytes64 scrWs0
  let scrBs0 := (scrAllBs.take p).map UInt8.toBitVec
  let padBs := scrAllBs.drop p
  let probWs0 := (wws.drop w3).take 13
  let cfgWs0 := (wws.drop w4).take 4
  let stWs0 := (wws.drop w5).take 21
  let cn2Ws0 := (wws.drop w6).take p
  let cnhWs0 := (wws.drop w7).take p
  let gfrobWs0 := (wws.drop w8).take effNg
  let rWs0 := (wws.drop w9).take n
  let w2nWs0 := (wws.drop w10).take (2 * n)
  let bPrevWs0 := (wws.drop w11).take p
  let bTmpWs0 := (wws.drop w12).take p
  let rTmpWs0 := (wws.drop w13).take n
  let tailWs := wws.drop w14
  have hw3Le : w2 + wScr ≤ wws.length := by
    dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3] at hw14Le; omega
  have hScrAllLen : scrAllBs.length = bwenAlign8 p := by
    dsimp only [scrAllBs, scrWs0]
    rw [bytes64_length_eq, List.length_take, List.length_drop]
    omega
  have hPadLen : padBs.length = bwenAlign8 p - p := by
    dsimp only [padBs]; rw [List.length_drop, hScrAllLen]
  have hTailLen : tailWs.length = wws.length - w14 := by
    dsimp only [tailWs]; rw [List.length_drop]
  let ps0 := bwenProbOfList probWs0
  let cfg0 := bwenVsolvCfgOfList cfgWs0
  let st0 := bwenVsolvStateOfList stWs0
  let sb0 : VsolvBufs :=
    ⟨betaWs0, thetaWs0, scrBs0, cn2Ws0, cnhWs0, gfrobWs0, rWs0, w2nWs0, bPrevWs0, bTmpWs0, rTmpWs0⟩
  let oScreen := bwenOutHdrBytes + p * 8 + n * 8
  let Rtail : Mem 64 → Prop :=
    bytes (workPtr + BitVec.ofNat 64 (oScreen + p)) padBs ⋆
    array64 (workPtr + BitVec.ofNat 64 (8 * w14)) tailWs
  have hlenEqs :
      hdrWs0.length = 8 ∧ probWs0.length = 13 ∧ cfgWs0.length = 4 ∧ stWs0.length = 21 ∧
      betaWs0.length = p ∧ thetaWs0.length = n ∧ scrBs0.length = p ∧
      cn2Ws0.length = p ∧ cnhWs0.length = p ∧ gfrobWs0.length = effNg ∧
      rWs0.length = n ∧ w2nWs0.length = 2 * n ∧
      bPrevWs0.length = p ∧ bTmpWs0.length = p ∧ rTmpWs0.length = n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (dsimp only [scrBs0]; rw [List.length_map, List.length_take, hScrAllLen]; omega)
      | (simp only [hdrWs0, probWs0, cfgWs0, stWs0, betaWs0, thetaWs0, cn2Ws0, cnhWs0, gfrobWs0,
          rWs0, w2nWs0, bPrevWs0, bTmpWs0, rTmpWs0, List.length_take, List.length_drop]
         dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0] at hw14Le ⊢
         omega)
  have hOffs := vsolv_slab_offs n p ng
  have hScrSplit : array64 (workPtr + BitVec.ofNat 64 (8 * w2)) scrWs0 =
      (array (t := i8) (workPtr + BitVec.ofNat 64 (8 * w2)) scrBs0 ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w2 + p)) padBs) := by
    have hscrFit : 8 * scrWs0.length ≤ 2 ^ 64 := by
      have : scrWs0.length ≤ wws.length := by dsimp only [scrWs0]; simp; omega
      omega
    rw [array64_eq_bytes _ scrWs0 hscrFit]
    have hsplit : scrAllBs = scrAllBs.take p ++ padBs := (List.take_append_drop p scrAllBs).symm
    have htkLen : (scrAllBs.take p).length = p := List.length_take_of_le (by omega)
    change bytes (workPtr + BitVec.ofNat 64 (8 * w2)) scrAllBs = _
    conv => lhs; rw [hsplit]
    rw [← bytes_join2 (workPtr + BitVec.ofNat 64 (8 * w2)) (scrAllBs.take p) padBs
      (by rw [htkLen, hPadLen]; omega)]
    rw [htkLen, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [bytes_eq_array_i8 _ (scrAllBs.take p) (by rw [htkLen]; omega)]
  have hFwd : ∀ m0, bytes workPtr (bytes64 wws) m0 →
      (array64 workPtr hdrWs0 ⋆
        BwenProbMem probPtr ps0 ⋆
        BwenVsolvCfgMem cfgPtr cfg0 ⋆
        BwenVsolvStateMem stPtr st0 ⋆
        VsolvWorkArraysMem workPtr n p ng sb0 ⋆ Rtail) m0 := by
    intro m0 hm0
    rw [← array64_eq_bytes workPtr wws (by omega)] at hm0
    have hSplit14 : array64 workPtr wws =
        (array64 workPtr hdrWs0 ⋆
          (array64 (workPtr + BitVec.ofNat 64 (8 * w0)) betaWs0 ⋆
            (array64 (workPtr + BitVec.ofNat 64 (8 * w1)) thetaWs0 ⋆
              (array64 (workPtr + BitVec.ofNat 64 (8 * w2)) scrWs0 ⋆
                (array64 (workPtr + BitVec.ofNat 64 (8 * w3)) probWs0 ⋆
                  (array64 (workPtr + BitVec.ofNat 64 (8 * w4)) cfgWs0 ⋆
                    (array64 (workPtr + BitVec.ofNat 64 (8 * w5)) stWs0 ⋆
                      (array64 (workPtr + BitVec.ofNat 64 (8 * w6)) cn2Ws0 ⋆
                        (array64 (workPtr + BitVec.ofNat 64 (8 * w7)) cnhWs0 ⋆
                          (array64 (workPtr + BitVec.ofNat 64 (8 * w8)) gfrobWs0 ⋆
                            (array64 (workPtr + BitVec.ofNat 64 (8 * w9)) rWs0 ⋆
                              (array64 (workPtr + BitVec.ofNat 64 (8 * w10)) w2nWs0 ⋆
                                (array64 (workPtr + BitVec.ofNat 64 (8 * w11)) bPrevWs0 ⋆
                                  (array64 (workPtr + BitVec.ofNat 64 (8 * w12)) bTmpWs0 ⋆
                                    (array64 (workPtr + BitVec.ofNat 64 (8 * w13)) rTmpWs0 ⋆
                                      array64 (workPtr + BitVec.ofNat 64 (8 * w14))
                                        tailWs))))))))))))))) := by
      have hsumLe : 0 + [8, p, n, wScr, 13, 4, 21, p, p, effNg, n, 2 * n, p, p, n].sum ≤
          wws.length := by
        simp only [List.sum_cons, List.sum_nil]
        dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0] at hw14Le
        omega
      have hc := array64_split_chain workPtr wws 0
        [8, p, n, wScr, 13, 4, 21, p, p, effNg, n, 2 * n, p, p, n] hsumLe
      simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, BitVec.add_zero,
        List.drop_zero, Nat.zero_add] at hc
      exact hc
    rw [hSplit14, hScrSplit] at hm0
    rw [hOffs.1, hOffs.2.1, hOffs.2.2.1, hOffs.2.2.2.1, hOffs.2.2.2.2.1,
      hOffs.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.2.2.2.2] at hm0
    unfold BwenProbMem BwenVsolvCfgMem BwenVsolvStateMem VsolvWorkArraysMem
    dsimp only [Rtail, oScreen, sb0, probPtr, cfgPtr, stPtr]
    rw [bwenProbOfList_toWords hlenEqs.2.1, bwenVsolvCfgOfList_toWords hlenEqs.2.2.1,
      bwenVsolvStateOfList_toWords hlenEqs.2.2.2.1]
    exact sep_perm_slab_fwd hm0
  have hRevRaw : ∀ (hdrWs' : List (BitVec 64)) (ps' : BwenProbStruct) (cfg' : BwenVsolvCfgStruct)
      (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      hdrWs'.length = 8 → VsolvBufsWf n p ng st' sb' →
      (array64 workPtr hdrWs' ⋆
        BwenProbMem probPtr ps' ⋆
        BwenVsolvCfgMem cfgPtr cfg' ⋆
        BwenVsolvStateMem stPtr st' ⋆
        VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail) m' →
      ∃ wb' : List UInt8,
        wb'.length = wws.length * 8 ∧
        bytes workPtr wb' m' ∧
        wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
        (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs :=
    fun _ _ _ _ _ _ hhdrL hwf hm' =>
      vsolv_work_slab_rejoin_raw hlen60 hw14Le hPadLen hTailLen hhdrL hwf hm'
  refine ⟨hdrWs0, ps0, cfg0, st0, sb0, Rtail, hlenEqs.1, ?_, hFwd, hRevRaw, ?_⟩
  · intro _
    exact ⟨hlenEqs.2.2.2.2.1, hlenEqs.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.1,
      hlenEqs.2.2.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.2.2.2.1,
      hlenEqs.2.2.2.2.2.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.2.2.2.2.2.1,
      hlenEqs.2.2.2.2.2.2.2.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hlenEqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro hdrWs' ps' cfg' st' sb' m' hhdrL hwf hptrs hm'
    rw [vsolvStateMem_eq_of_ptrs hptrs] at hm'
    exact hRevRaw hdrWs' ps' cfg' st' sb' m' hhdrL hwf (sep_cast hm' (by ac_rfl))

/-! ## 2. Zero-Clamp & Tier-1 Duality-to-Objective Helpers -/

theorem bwenZeroClamp_boxFeas {n p : Nat} (B : BwenProblem n p) :
    B.BoxFeas (bwenZeroClamp B) :=
  fun j => ratClamp_mem (B.hbox j)

theorem ivClamp_finite_eq_ratClamp {xW loW hiW : BitVec 64}
    (hx : f64IsFinite xW = true) (hlo : f64IsFinite loW = true) (hhi : f64IsFinite hiW = true) :
    let w := if fcmpLeaf .lt .d xW loW then loW
             else if fcmpLeaf .gt .d xW hiW then hiW
             else xW
    f64IsFinite w = true ∧
    f64ValRat w = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xW) := by
  dsimp only; unfold ratClamp
  by_cases h1 : fcmpLeaf .lt .d xW loW = true
  · have hlt : f64ValRat xW < f64ValRat loW := (fcmpLeaf_eq_rat_lt hx hlo).mp h1
    rw [ite_eq_left h1, ite_eq_left hlt]; exact ⟨hlo, rfl⟩
  · have hnlt : ¬(f64ValRat xW < f64ValRat loW) := fun h => h1 ((fcmpLeaf_eq_rat_lt hx hlo).mpr h)
    rw [ite_eq_right h1, ite_eq_right hnlt]
    by_cases h2 : fcmpLeaf .gt .d xW hiW = true
    · have hgt : f64ValRat hiW < f64ValRat xW := (fcmpLeaf_eq_rat_gt hx hhi).mp h2
      rw [ite_eq_left h2, ite_eq_left hgt]; exact ⟨hhi, rfl⟩
    · have hngt : ¬(f64ValRat hiW < f64ValRat xW) :=
        fun h => h2 ((fcmpLeaf_eq_rat_gt hx hhi).mpr h)
      rw [ite_eq_right h2, ite_eq_right hngt]; exact ⟨hx, rfl⟩

theorem ivClamp_zero_eq_bwenZeroClamp {loW hiW : BitVec 64}
    (hlo : f64IsFinite loW = true) (hhi : f64IsFinite hiW = true)
    (hle : f64ValRat loW ≤ f64ValRat hiW) :
    let w := if fcmpLeaf .lt .d 0#64 loW then loW
             else if fcmpLeaf .gt .d 0#64 hiW then hiW
             else 0#64
    f64IsFinite w = true ∧
    f64ValRat w = ratClamp (f64ValRat loW) (f64ValRat hiW) 0 ∧
    f64ValRat loW ≤ f64ValRat w ∧ f64ValRat w ≤ f64ValRat hiW := by
  have ⟨hf, hv⟩ := ivClamp_finite_eq_ratClamp f64IsFinite_zero hlo hhi
  rw [f64ValRat_zero] at hv
  have hmem := ratClamp_mem (x := 0) hle
  exact ⟨hf, hv, hv ▸ hmem.1, hv ▸ hmem.2⟩

theorem ivClamp_zero_valid_bounds {loW hiW : BitVec 64} {loOpt hiOpt : Option Rat}
    (hlo : decodeLoBound loW = some loOpt) (hhi : decodeHiBound hiW = some hiOpt)
    (hle : optBoundLe loOpt hiOpt = true) :
    let w := if fcmpLeaf .lt .d 0#64 loW then loW
             else if fcmpLeaf .gt .d 0#64 hiW then hiW
             else 0#64
    f64IsFinite w = true ∧ loSat loOpt (f64ValRat w) ∧ hiSat hiOpt (f64ValRat w) := by
  have hltNinf : fcmpLeaf .lt .d 0#64 0xFFF0000000000000#64 = false := by decide
  have hgtPinf : fcmpLeaf .gt .d 0#64 0x7FF0000000000000#64 = false := by decide
  unfold decodeLoBound at hlo; unfold decodeHiBound at hhi
  by_cases hloF : f64IsFinite loW = true <;> by_cases hhiF : f64IsFinite hiW = true
  · simp only [hloF, ↓reduceIte, Option.some.injEq] at hlo
    simp only [hhiF, ↓reduceIte, Option.some.injEq] at hhi
    subst hlo; subst hhi
    unfold optBoundLe at hle
    have hord : f64ValRat loW ≤ f64ValRat hiW := of_decide_eq_true hle
    have ⟨hf, _, h1, h2⟩ := ivClamp_zero_eq_bwenZeroClamp hloF hhiF hord
    exact ⟨hf, h1, h2⟩
  · simp only [hloF, ↓reduceIte, Option.some.injEq] at hlo
    simp only [hhiF, Bool.false_eq_true, ↓reduceIte] at hhi
    split at hhi
    · rename_i hpi
      have hpiEq : hiW = 0x7FF0000000000000#64 := beq_iff_eq.mp hpi
      simp only [Option.some.injEq] at hhi; subst hlo; subst hhi; subst hpiEq
      dsimp only
      by_cases h1 : fcmpLeaf .lt .d 0#64 loW = true
      · rw [ite_eq_left h1]; exact ⟨hloF, Rat.le_refl, trivial⟩
      · have hnlt : ¬(0 < f64ValRat loW) := by
          intro h
          exact h1 ((fcmpLeaf_eq_rat_lt f64IsFinite_zero hloF).mpr (by simpa [f64ValRat_zero]))
        rw [ite_eq_right h1, hgtPinf]; simp only [Bool.false_eq_true, ↓reduceIte, loSat, hiSat,
          f64ValRat_zero]
        exact ⟨f64IsFinite_zero, by grind, trivial⟩
    · cases hhi
  · simp only [hhiF, ↓reduceIte, Option.some.injEq] at hhi
    simp only [hloF, Bool.false_eq_true, ↓reduceIte] at hlo
    split at hlo
    · rename_i hni
      have hniEq : loW = 0xFFF0000000000000#64 := beq_iff_eq.mp hni
      simp only [Option.some.injEq] at hlo; subst hlo; subst hhi; subst hniEq
      dsimp only; rw [hltNinf]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : fcmpLeaf .gt .d 0#64 hiW = true
      · rw [ite_eq_left h2]; exact ⟨hhiF, trivial, Rat.le_refl⟩
      · have hngt : ¬(f64ValRat hiW < 0) := by
          intro h
          exact h2 ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hhiF).mpr (by simpa [f64ValRat_zero]))
        rw [ite_eq_right h2]; simp only [loSat, hiSat, f64ValRat_zero]
        exact ⟨f64IsFinite_zero, trivial, by grind⟩
    · cases hlo
  · simp only [hloF, Bool.false_eq_true, ↓reduceIte] at hlo
    simp only [hhiF, Bool.false_eq_true, ↓reduceIte] at hhi
    split at hlo
    · rename_i hni
      have hniEq : loW = 0xFFF0000000000000#64 := beq_iff_eq.mp hni
      split at hhi
      · rename_i hpi
        have hpiEq : hiW = 0x7FF0000000000000#64 := beq_iff_eq.mp hpi
        simp only [Option.some.injEq] at hlo hhi; subst hlo; subst hhi; subst hniEq; subst hpiEq
        dsimp only; simp only [hltNinf, hgtPinf, Bool.false_eq_true, ↓reduceIte, loSat, hiSat]
        exact ⟨f64IsFinite_zero, trivial, trivial⟩
      · cases hhi
    · cases hlo

theorem hbwen_of_validated_ng0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hval : ValidatedProb ps pb P) (hng0 : P.ng = 0) :
    ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 :=
  fun g => Or.inl ((hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hng0).2.2 g).1

theorem exists_normBounds (P : UnifiedProb) (β : RVec P.p) :
    ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ := by
  refine ⟨fun g => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1, fun g => ?_⟩
  have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
    (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
  refine ⟨by grind, ?_⟩
  let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
  have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
  change a ≤ ratSq (a + 1)
  unfold ratSq; grind

theorem tier1_obj_sub_le_of_cert {P : UnifiedProb} {betaWs : List (BitVec 64)}
    {tol Dlo Phi ghi : BitVec 64}
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    {βstar : RVec P.p}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    B.BoxFeas β ∧ B.obj β - B.obj βstar ≤ f64ValRat tol := by
  obtain ⟨_, hβ, hgap, _⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
  have ⟨h1, h2⟩ := hgap βstar hstar
  exact ⟨hw.2.2.2.2.2.2.2.2.2.1, hβ, Rat.le_trans h1 h2⟩

theorem tier1_obj_sub_le_of_cert_validated {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs : List (BitVec 64)} {tol Dlo Phi ghi : BitVec 64}
    (hval : ValidatedProb ps pb P) (hng0 : P.ng = 0)
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    {βstar : RVec P.p}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    B.BoxFeas β ∧ B.obj β - B.obj βstar ≤ f64ValRat tol :=
  tier1_obj_sub_le_of_cert hw loVal hiVal hlo hhi hcurv (hbwen_of_validated_ng0 hval hng0) hstar

theorem tier1_primal_lower_le_obj {P : UnifiedProb} {pLo : BitVec 64}
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (β : RVec P.p)
    (hPlo : ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ → f64ValRat pLo ≤ P.unifiedObj β sβ) :
    f64ValRat pLo ≤ (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj β := by
  obtain ⟨sβ, hsβ⟩ := exists_normBounds P β
  rw [P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ]
  exact hPlo sβ hsβ

theorem tier1_obj_le_primal_upper {P : UnifiedProb} {pHi : BitVec 64}
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (β : RVec P.p) (sβ : Fin P.effNg → Rat)
    (hPhi : P.unifiedObj β sβ ≤ f64ValRat pHi) :
    (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj β ≤ f64ValRat pHi := by
  rw [P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ]
  exact hPhi

theorem unifiedProb_eq_of_fields {P P' : UnifiedProb}
    (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng)
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (hY : ∀ i, P'.y i = P.y ⟨i.val, by omega⟩)
    (hC : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, by omega⟩ ∧
               P'.lamNeg j = P.lamNeg ⟨j.val, by omega⟩ ∧
               P'.rho j = P.rho ⟨j.val, by omega⟩ ∧
               P'.lo j = P.lo ⟨j.val, by omega⟩ ∧
               P'.hi j = P.hi ⟨j.val, by omega⟩)
    (hGp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hGk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
                P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) :
    P' = P := by
  cases P; cases P'
  dsimp only at hn hp hng hX hY hC hGp hGk
  subst hn; subst hp; subst hng
  have hX' : _ = _ := funext fun i => funext fun j => by simpa using hX i j
  have hY' : _ = _ := funext fun i => by simpa using hY i
  have hLp : _ = _ := funext fun j => by simpa using (hC j).1
  have hLn : _ = _ := funext fun j => by simpa using (hC j).2.1
  have hRh : _ = _ := funext fun j => by simpa using (hC j).2.2.1
  have hLo : _ = _ := funext fun j => by simpa using (hC j).2.2.2.1
  have hHi : _ = _ := funext fun j => by simpa using (hC j).2.2.2.2
  have hGp' : _ = _ := funext fun k => by simpa using hGp k
  have hGk' : _ = _ := funext fun g => by simpa using (hGk g).1
  have hGw' : _ = _ := funext fun g => by simpa using (hGk g).2
  subst hX'; subst hY'; subst hLp; subst hLn; subst hRh; subst hLo; subst hHi
  subst hGp'; subst hGk'; subst hGw'
  rfl

theorem tier1SolveConverges_congr {P P' : UnifiedProb} {tolBits : BitVec 64}
    {maxItersEff : Nat} {betaWs' : List (BitVec 64)}
    (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng)
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (hY : ∀ i, P'.y i = P.y ⟨i.val, by omega⟩)
    (hC : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, by omega⟩ ∧
               P'.lamNeg j = P.lamNeg ⟨j.val, by omega⟩ ∧
               P'.rho j = P.rho ⟨j.val, by omega⟩ ∧
               P'.lo j = P.lo ⟨j.val, by omega⟩ ∧
               P'.hi j = P.hi ⟨j.val, by omega⟩)
    (hGp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hGk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
                P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩)
    (hc : Tier1SolveConverges P tolBits maxItersEff betaWs') :
    Tier1SolveConverges P' tolBits maxItersEff betaWs' :=
  unifiedProb_eq_of_fields hn hp hng hX hY hC hGp hGk ▸ hc

/-! ## 3. IEEE-754 Scalar Proximal Step Rounding Bound -/

theorem ratSoftAsym_lipschitz {lp ln x y : Rat} (hlam : 0 ≤ lp + ln) :
    (ratSoftAsym lp ln x - ratSoftAsym lp ln y).abs ≤ (x - y).abs := by
  unfold ratSoftAsym
  by_cases hx1 : lp < x <;> by_cases hx2 : x < -ln <;>
    by_cases hy1 : lp < y <;> by_cases hy2 : y < -ln <;>
    simp only [hx1, hx2, hy1, hy2, ↓reduceIte, rat_abs_eq] <;>
    (split <;> try split) <;> grind

theorem ratSoftAsym_abs_le {lp ln x : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x).abs ≤ x.abs := by
  unfold ratSoftAsym
  by_cases h1 : lp < x
  · simp only [h1, ↓reduceIte, rat_abs_eq]; split <;> split <;> grind
  · by_cases h2 : x < -ln
    · simp only [h1, h2, ↓reduceIte, rat_abs_eq]; split <;> split <;> grind
    · simp only [h1, h2, ↓reduceIte, rat_abs_eq]; split <;> split <;> grind

theorem scalar_prox_step_ieee754_err
    {cJ aJ lp ln loJ hiJ numFl quotFl newB : BitVec 64}
    {gEx dEx δc δa : Rat}
    (_hcF : f64IsFinite cJ = true) (haF : f64IsFinite aJ = true)
    (_hlpF : f64IsFinite lp = true) (_hlnF : f64IsFinite ln = true)
    (_hloF : f64IsFinite loJ = true) (_hhiF : f64IsFinite hiJ = true)
    (hlam : 0 ≤ f64ValRat lp + f64ValRat ln) (hbox : f64ValRat loJ ≤ f64ValRat hiJ)
    (haPos : 0 < f64ValRat aJ) (hdPos : 0 < dEx)
    (hδc : (f64ValRat cJ - gEx).abs ≤ δc) (hδa : (f64ValRat aJ - dEx).abs ≤ δa)
    (hnumF : f64IsFinite numFl = true)
    (hnumErr : (f64ValRat numFl - ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)).abs ≤
      u64 * (ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)).abs)
    (hquotF : f64IsFinite quotFl = true)
    (hquotEq : quotFl = f64Div numFl aJ)
    (hnewEq : f64ValRat newB = ratClamp (f64ValRat loJ) (f64ValRat hiJ) (f64ValRat quotFl)) :
    let sC := ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)
    let sEx := ratSoftAsym (f64ValRat lp) (f64ValRat ln) gEx
    (f64ValRat loJ ≤ f64ValRat newB ∧ f64ValRat newB ≤ f64ValRat hiJ) ∧
    (f64ValRat newB - ratClamp (f64ValRat loJ) (f64ValRat hiJ) (sEx / dEx)).abs ≤
      (1 + u64) * u64 * sC.abs / f64ValRat aJ +
      u64 * sC.abs / f64ValRat aJ +
      δc / f64ValRat aJ + sEx.abs * δa / (f64ValRat aJ * dEx) + eta64 := by
  intro sC sEx
  refine ⟨hnewEq ▸ ratClamp_mem hbox, ?_⟩
  rw [hnewEq]
  have hcl := ratClamp_nonexpansive (x := f64ValRat quotFl) (y := sEx / dEx) hbox
  have hdivErr : MixedRnErr u64 eta64 (f64ValRat numFl / f64ValRat aJ) (f64ValRat quotFl) := by
    rw [hquotEq]
    exact fdiv_mixedRnErr hnumF haF (by grind) (hquotEq ▸ hquotF)
  unfold MixedRnErr at hdivErr
  have haAbs : (f64ValRat aJ).abs = f64ValRat aJ := by rw [rat_abs_eq]; simp [Rat.le_of_lt haPos]
  have hnumAbs : (f64ValRat numFl).abs ≤ (1 + u64) * sC.abs := by
    have h1 := rat_abs_add_le (f64ValRat numFl - sC) sC
    rw [show f64ValRat numFl - sC + sC = f64ValRat numFl by grind] at h1
    grind
  have hdiv1 : (f64ValRat numFl / f64ValRat aJ).abs ≤ (1 + u64) * sC.abs / f64ValRat aJ := by
    have h1 : (f64ValRat numFl / f64ValRat aJ).abs = (f64ValRat numFl).abs / f64ValRat aJ := by
      have hm := rat_abs_mul (f64ValRat numFl / f64ValRat aJ) (f64ValRat aJ)
      rw [haAbs,
        show f64ValRat numFl / f64ValRat aJ * f64ValRat aJ = f64ValRat numFl by grind] at hm
      have hne : f64ValRat aJ ≠ 0 := by grind
      grind
    rw [h1]; exact rat_div_le_div_of_nonneg_right hnumAbs haPos
  have hdiv2 : (f64ValRat numFl / f64ValRat aJ - sC / f64ValRat aJ).abs ≤
      u64 * sC.abs / f64ValRat aJ := by
    have heq : f64ValRat numFl / f64ValRat aJ - sC / f64ValRat aJ =
        (f64ValRat numFl - sC) / f64ValRat aJ := by grind
    rw [heq]
    have h1 : ((f64ValRat numFl - sC) / f64ValRat aJ).abs =
        (f64ValRat numFl - sC).abs / f64ValRat aJ := by
      have hm := rat_abs_mul ((f64ValRat numFl - sC) / f64ValRat aJ) (f64ValRat aJ)
      rw [haAbs, show (f64ValRat numFl - sC) / f64ValRat aJ * f64ValRat aJ =
        f64ValRat numFl - sC by grind] at hm
      have hne : f64ValRat aJ ≠ 0 := by grind
      grind
    rw [h1]; exact rat_div_le_div_of_nonneg_right hnumErr haPos
  have hlip := ratSoftAsym_lipschitz (x := f64ValRat cJ) (y := gEx) hlam
  have hdiv3 : (sC / f64ValRat aJ - sEx / f64ValRat aJ).abs ≤ δc / f64ValRat aJ := by
    have heq : sC / f64ValRat aJ - sEx / f64ValRat aJ = (sC - sEx) / f64ValRat aJ := by grind
    rw [heq]
    have h1 : ((sC - sEx) / f64ValRat aJ).abs = (sC - sEx).abs / f64ValRat aJ := by
      have hm := rat_abs_mul ((sC - sEx) / f64ValRat aJ) (f64ValRat aJ)
      rw [haAbs, show (sC - sEx) / f64ValRat aJ * f64ValRat aJ = sC - sEx by grind] at hm
      have hne : f64ValRat aJ ≠ 0 := by grind
      grind
    rw [h1]; exact rat_div_le_div_of_nonneg_right (Rat.le_trans hlip hδc) haPos
  have hdiv4 : (sEx / f64ValRat aJ - sEx / dEx).abs ≤ sEx.abs * δa / (f64ValRat aJ * dEx) := by
    have hposProd := rat_mul_pos haPos hdPos
    have heq : sEx / f64ValRat aJ - sEx / dEx =
        (sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx) := by
      have : f64ValRat aJ ≠ 0 := by grind
      have : dEx ≠ 0 := by grind
      grind
    rw [heq]
    have h1 : ((sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx)).abs =
        (sEx.abs * (f64ValRat aJ - dEx).abs) / (f64ValRat aJ * dEx) := by
      have hpa : (f64ValRat aJ * dEx).abs = f64ValRat aJ * dEx := by
        rw [rat_abs_eq]; simp [Rat.le_of_lt hposProd]
      have hm := rat_abs_mul ((sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx))
        (f64ValRat aJ * dEx)
      rw [hpa, show (sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx) * (f64ValRat aJ * dEx) =
        sEx * (dEx - f64ValRat aJ) by grind, rat_abs_mul,
        show (dEx - f64ValRat aJ).abs = (f64ValRat aJ - dEx).abs by
          rw [show dEx - f64ValRat aJ = -(f64ValRat aJ - dEx) by grind, rat_abs_neg]] at hm
      have hne : f64ValRat aJ * dEx ≠ 0 := by grind
      grind
    rw [h1]
    exact rat_div_le_div_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hδa (rat_abs_nonneg _)) hposProd
  have htri1 := rat_abs_add_le (f64ValRat quotFl - f64ValRat numFl / f64ValRat aJ)
    (f64ValRat numFl / f64ValRat aJ - sEx / dEx)
  have htri2 := rat_abs_add_le (f64ValRat numFl / f64ValRat aJ - sC / f64ValRat aJ)
    (sC / f64ValRat aJ - sEx / dEx)
  have htri3 := rat_abs_add_le (sC / f64ValRat aJ - sEx / f64ValRat aJ)
    (sEx / f64ValRat aJ - sEx / dEx)
  have hu := Rat.mul_le_mul_of_nonneg_left hdiv1 (Rat.le_of_lt u64_pos)
  have huEq : u64 * ((1 + u64) * sC.abs / f64ValRat aJ) =
      (1 + u64) * u64 * sC.abs / f64ValRat aJ := by grind
  rw [huEq] at hu
  grind

/-! ## 4. `BwenBoxRegime` Closed-Form No-Overflow & Single-Coordinate CCD Step Discharge -/

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind
private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

private theorem rat_mul_le_mul {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
    (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

private theorem pow2Z_lt_of_lt {a b : Int} (h : a < b) : pow2Z a < pow2Z b := by
  have hle : pow2Z (a + 1) ≤ pow2Z b := pow2Z_le_of_le (by omega)
  rw [pow2Z_add_one] at hle
  have hp := pow2Z_pos a
  grind

private theorem pow2Z_sum_le {x y : Rat} {a b k c : Int}
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (ha : a ≤ k) (hb : b ≤ k) (hc : k + 1 = c) :
    x + y ≤ pow2Z c := by
  have h1 := Rat.le_trans hx (pow2Z_le_of_le ha)
  have h2 := Rat.le_trans hy (pow2Z_le_of_le hb)
  rw [← hc, pow2Z_add_one]; grind

private theorem pow2Z_mul_le {x y : Rat} {a b c : Int}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hc : a + b = c) :
    x * y ≤ pow2Z c := by
  rw [← hc, pow2Z_add]; exact rat_mul_le_mul hx0 hy0 hx hy

private theorem pow2Z_two_mul_le {x : Rat} {a c : Int}
    (hx : x ≤ pow2Z a) (hc : a + 1 = c) : 2 * x ≤ pow2Z c := by
  rw [← hc, pow2Z_add_one]; grind

private theorem u64_le_pow2Z : u64 ≤ pow2Z (-53) := Rat.le_refl
private theorem eta64_le_pow2Z : eta64 ≤ pow2Z (-1075) := Rat.le_refl

private theorem bwenMaxDim_le_pow2Z20 {k : Nat} (hk : k ≤ bwenMaxDim) :
    (k : Rat) ≤ pow2Z 20 := by
  have h20 : pow2Z 20 = ((bwenMaxDim : Nat) : Rat) := by
    rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_ofNat_eq 20]; rfl
  rw [h20]; exact Rat.natCast_le_natCast.mpr hk

private theorem u64_le_half : u64 ≤ 1 / 2 := by
  unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)

theorem pow2Z_900_lt_maxFinP : pow2Z 900 < f64ValRat ivMaxFinP := by
  rw [f64ValRat_maxFinP]
  have h1 : (1 : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by decide : 1 ≤ 2 ^ 53 - 1)
  have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos 971))
  have hlt := pow2Z_lt_of_lt (show (900 : Int) < 971 by omega)
  grind

private theorem pow2Z_le_lt_maxFinP {x : Rat} {e : Int} (hx : x ≤ pow2Z e) (he : e ≤ 900) :
    x < f64ValRat ivMaxFinP :=
  rat_lt_of_le_of_lt (Rat.le_trans hx (pow2Z_le_of_le he)) pow2Z_900_lt_maxFinP

private theorem k_mul_u64_le_half {k : Nat} (hk : k ≤ 2 ^ 21) : (k : Rat) * u64 ≤ 1 / 2 := by
  have hkR : (k : Rat) ≤ pow2Z 21 := by
    rw [show (21 : Int) = ((21 : Nat) : Int) from rfl, pow2Z_ofNat_eq 21]
    exact Rat.natCast_le_natCast.mpr hk
  have hm := Rat.mul_le_mul_of_nonneg_right hkR (Rat.le_of_lt u64_pos)
  unfold u64 at hm ⊢; rw [← pow2Z_add] at hm
  have hle := pow2Z_le_of_le (show (21 : Int) + -53 ≤ -1 by omega)
  rw [pow2Z_neg_one] at hle
  exact Rat.le_trans hm hle

theorem ratPow_one_add_u64_sub_one_le {k : Nat} (hk : k ≤ 2 ^ 21) :
    ratPow (1 + u64) k - 1 ≤ 2 * (k : Rat) * u64 := by
  have hku := k_mul_u64_le_half hk
  have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) k (by grind)
  unfold highamGamma at hgam
  have hden : 0 < 1 - (k : Rat) * u64 := by grind
  have hdiv : ((k : Rat) * u64) / (1 - (k : Rat) * u64) ≤ 2 * (k : Rat) * u64 := by
    rw [rat_div_le_iff hden]
    have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt u64_pos)
    have h1 := Rat.mul_le_mul_of_nonneg_left (show (1 / 2 : Rat) ≤ 1 - (k : Rat) * u64 by grind)
      (by grind : 0 ≤ 2 * ((k : Rat) * u64))
    grind
  exact Rat.le_trans hgam hdiv

theorem ratPow_one_add_u64_le_two {k : Nat} (hk : k ≤ 2 ^ 21) :
    ratPow (1 + u64) k ≤ 2 := by
  have h1 := ratPow_one_add_u64_sub_one_le hk
  have h2 := k_mul_u64_le_half hk
  grind

theorem fmaEtaCoeff_u64_le_two_mul {k : Nat} (hk : k ≤ 2 ^ 21) :
    fmaEtaCoeff u64 k ≤ 2 * (k : Rat) := by
  have h1 := fmaEtaCoeff_le (Rat.le_of_lt u64_pos) k
  have h2 := Rat.mul_le_mul_of_nonneg_left (ratPow_one_add_u64_le_two hk)
    (Rat.natCast_nonneg (a := k))
  grind

theorem colSq_dot_bound_of_pow200 {n : Nat} (hn : n ≤ bwenMaxDim) {x : RVec n}
    (hx : ∀ i : Fin n, (x i).abs ≤ pow2Z 200) :
    2 * finSum (fun i : Fin n => (x i * x i).abs) + 2 * (n : Rat) * eta64 < pow2Z 900 := by
  have hsq : finSum (fun i : Fin n => (x i * x i).abs) ≤ (n : Rat) * pow2Z 400 := by
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact pow2Z_mul_le (rat_abs_nonneg _) (rat_abs_nonneg _) (hx i) (hx i) (by omega)
  have hn20 : (n : Rat) ≤ pow2Z 20 := bwenMaxDim_le_pow2Z20 hn
  have h1 : 2 * finSum (fun i : Fin n => (x i * x i).abs) ≤ pow2Z 421 := by
    have hm1 := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt (pow2Z_pos 400))
      hn20 Rat.le_refl (c := 420) (by omega)
    exact pow2Z_two_mul_le (Rat.le_trans hsq hm1) (c := 421) (by omega)
  have h2 : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
    have hm := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      hn20 eta64_le_pow2Z (c := -1055) (by omega)
    have h2m := pow2Z_two_mul_le hm (c := -1054) (by omega)
    grind
  have hsum := pow2Z_sum_le h1 h2 (k := 421) (c := 422) (by omega) (by omega) (by omega)
  exact rat_lt_of_le_of_lt hsum (pow2Z_lt_of_lt (by omega))

theorem ccdDriftBound_zero {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    ccdDriftBound R 0 = R.δ_r0 := by
  unfold ccdDriftBound; rw [ratPow_zero]; change 1 * (R.δ_r0 + (0 : Rat) * _) = R.δ_r0; grind

theorem ccdDriftBound_mono {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {j k : Nat} (hjk : j ≤ k) :
    ccdDriftBound R j ≤ ccdDriftBound R k := by
  unfold ccdDriftBound
  have hAr : 0 ≤ 4 * u64 * R.M_r + eta64 := by
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg
    have h2 := eta64_pos
    grind
  have hpow := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) hjk
  have hlin : R.δ_r0 + (j : Rat) * (4 * u64 * R.M_r + eta64) ≤
      R.δ_r0 + (k : Rat) * (4 * u64 * R.M_r + eta64) := by
    have hm := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hjk) hAr
    grind
  have hnn1 : 0 ≤ ratPow (1 + u64) j := ratPow_nonneg (by have := u64_pos; grind) j
  have hnn2 : 0 ≤ R.δ_r0 + (j : Rat) * (4 * u64 * R.M_r + eta64) := by
    have := R.δ_r0_nonneg; have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hAr; grind
  exact rat_mul_le_mul hnn1 hnn2 hpow hlin

theorem ccdDriftBound_le_δ_rMax {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {j : Nat} (hj : j ≤ p) :
    ccdDriftBound R j ≤ R.δ_rMax := by
  refine Rat.le_trans (ccdDriftBound_mono R hj) ?_
  unfold ccdDriftBound BwenBoxRegime.δ_r0 BwenBoxRegime.δ_rMax
  have hp21 : p ≤ 2 ^ 21 := by
    have := R.hDims.2.2.2; unfold bwenMaxDim at this; omega
  have hpow := ratPow_one_add_u64_le_two hp21
  have hinner : 0 ≤ (2 * (p : Rat) * u64 * R.M_r + 2 * (p : Rat) * eta64) +
      (p : Rat) * (4 * u64 * R.M_r + eta64) := by
    have h1 := R.δ_r0_nonneg
    unfold BwenBoxRegime.δ_r0 at h1
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
      (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_r_nonneg; have := eta64_pos; grind :
        0 ≤ 4 * u64 * R.M_r + eta64)
    grind
  have hm := Rat.mul_le_mul_of_nonneg_right hpow hinner
  grind

theorem regime_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_r ≤ pow2Z 421 ∧
    R.δ_rMax ≤ pow2Z 393 ∧
    R.M_rHat ≤ pow2Z 422 ∧
    2 * R.M_r + 2 * (p : Rat) * eta64 < pow2Z 900 ∧
    2 * (n : Rat) * ratSq R.M_X + 2 * (n : Rat) * eta64 < pow2Z 900 ∧
    2 * (n : Rat) * R.M_X * R.M_rHat + 2 * (n : Rat) * eta64 < pow2Z 900 ∧
    R.δ_r0 ≤ R.δ_rMax ∧
    pow2Z 900 < f64ValRat ivMaxFinP := by
  have ⟨hn1, hnM, hp1, hpM⟩ := R.hDims
  have ⟨hMXb, hMyb, hMβb, _, _, _, _⟩ := R.hNoOverflow
  have hn20 : (n : Rat) ≤ pow2Z 20 := bwenMaxDim_le_pow2Z20 hnM
  have hp20 : (p : Rat) ≤ pow2Z 20 := bwenMaxDim_le_pow2Z20 hpM
  have hMr : R.M_r ≤ pow2Z 421 := by
    unfold BwenBoxRegime.M_r
    have h1 := pow2Z_mul_le (Rat.natCast_nonneg (a := p)) R.hMX hp20 hMXb (c := 220) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) R.hMX) R.hMβ h1 hMβb
      (c := 420) (by omega)
    exact pow2Z_sum_le hMyb h2 (k := 420) (c := 421) (by omega) (by omega) (by omega)
  have hδrMax : R.δ_rMax ≤ pow2Z 393 := by
    unfold BwenBoxRegime.δ_rMax
    have h12 : (12 : Rat) ≤ pow2Z 4 := by
      rw [show (4 : Int) = ((4 : Nat) : Int) from rfl, pow2Z_ofNat_eq 4]; decide
    have h6 : (6 : Rat) ≤ pow2Z 3 := by
      rw [show (3 : Int) = ((3 : Nat) : Int) from rfl, pow2Z_ofNat_eq 3]; decide
    have ha := pow2Z_mul_le (by decide : (0 : Rat) ≤ 12) (Rat.natCast_nonneg (a := p)) h12 hp20
      (c := 24) (by omega)
    have hb := pow2Z_mul_le (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := p)))
      (Rat.le_of_lt u64_pos) ha u64_le_pow2Z (c := -29) (by omega)
    have hc := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
      (Rat.natCast_nonneg (a := p))) (Rat.le_of_lt u64_pos)) R.M_r_nonneg hb hMr
      (c := 392) (by omega)
    have hd1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 6) (Rat.natCast_nonneg (a := p)) h6 hp20
      (c := 23) (by omega)
    have hd2 := pow2Z_mul_le (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := p)))
      (Rat.le_of_lt eta64_pos) hd1 eta64_le_pow2Z (c := -1052) (by omega)
    exact pow2Z_sum_le hc hd2 (k := 392) (c := 393) (by omega) (by omega) (by omega)
  have hMrHat : R.M_rHat ≤ pow2Z 422 :=
    pow2Z_sum_le hMr hδrMax (k := 421) (c := 422) (by omega) (by omega) (by omega)
  have hEtaP : 2 * (p : Rat) * eta64 ≤ pow2Z (-1054) := by
    have hm := pow2Z_mul_le (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
      hp20 eta64_le_pow2Z (c := -1055) (by omega)
    have h2 := pow2Z_two_mul_le hm (c := -1054) (by omega)
    grind
  have hEtaN : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
    have hm := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      hn20 eta64_le_pow2Z (c := -1055) (by omega)
    have h2 := pow2Z_two_mul_le hm (c := -1054) (by omega)
    grind
  have hRef : 2 * R.M_r + 2 * (p : Rat) * eta64 < pow2Z 900 := by
    have h1 := pow2Z_two_mul_le hMr (c := 422) (by omega)
    exact rat_lt_of_le_of_lt
      (pow2Z_sum_le h1 hEtaP (k := 422) (c := 423) (by omega) (by omega) (by omega))
      (pow2Z_lt_of_lt (by omega))
  have hCol : 2 * (n : Rat) * ratSq R.M_X + 2 * (n : Rat) * eta64 < pow2Z 900 := by
    have hMX2 : ratSq R.M_X ≤ pow2Z 400 := pow2Z_mul_le R.hMX R.hMX hMXb hMXb (c := 400) (by omega)
    have hm := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X) hn20 hMX2
      (c := 420) (by omega)
    have h1 : 2 * (n : Rat) * ratSq R.M_X ≤ pow2Z 421 := by
      have h2 := pow2Z_two_mul_le hm (c := 421) (by omega); grind
    exact rat_lt_of_le_of_lt
      (pow2Z_sum_le h1 hEtaN (k := 421) (c := 422) (by omega) (by omega) (by omega))
      (pow2Z_lt_of_lt (by omega))
  have hCorr : 2 * (n : Rat) * R.M_X * R.M_rHat + 2 * (n : Rat) * eta64 < pow2Z 900 := by
    have h1 := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) R.hMX hn20 hMXb (c := 220) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
      R.M_rHat_nonneg h1 hMrHat (c := 642) (by omega)
    have h3 : 2 * (n : Rat) * R.M_X * R.M_rHat ≤ pow2Z 643 := by
      have hm := pow2Z_two_mul_le h2 (c := 643) (by omega); grind
    exact rat_lt_of_le_of_lt
      (pow2Z_sum_le h3 hEtaN (k := 643) (c := 644) (by omega) (by omega) (by omega))
      (pow2Z_lt_of_lt (by omega))
  have hδ0 : R.δ_r0 ≤ R.δ_rMax := by
    rw [← ccdDriftBound_zero R]; exact ccdDriftBound_le_δ_rMax R (Nat.zero_le p)
  exact ⟨hMr, hδrMax, hMrHat, hRef, hCol, hCorr, hδ0, pow2Z_900_lt_maxFinP⟩

theorem regime_res_abs_le {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (i : Fin n) :
    (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r ∧
    (B.res β i).abs ≤ R.M_r := by
  have hsum : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ (p : Rat) * R.M_X * R.M_β := by
    have hconst : (p : Rat) * R.M_X * R.M_β = (p : Rat) * (R.M_X * R.M_β) := by grind
    rw [hconst, ← finSum_const (n := p)]
    refine finSum_le fun j => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (R.boxFeas_abs_le hβ j)
  have h1 : (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r := by
    unfold BwenBoxRegime.M_r; have := R.hy i; grind
  refine ⟨h1, ?_⟩
  unfold BwenProblem.res vecSub BwenProblem.matVec
  have htri := rat_abs_add_le (B.y i) (-(finSum fun j => B.X i j * β j))
  have hsub : B.y i + -(finSum fun j => B.X i j * β j) =
      B.y i - finSum (fun j => B.X i j * β j) := by grind
  rw [hsub, rat_abs_neg] at htri
  have hl1 := finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j)
  unfold l1Norm at hl1
  grind

theorem regime_refresh_residual_drift {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) :
    0 ≤ R.M_r ∧
    (∀ i : Fin n, (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r) ∧
    2 * R.M_r + 2 * (p : Rat) * eta64 < pow2Z 900 ∧
    (∀ rWs : List (BitVec 64),
      (∀ i : Fin n, f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64) - B.res β i).abs ≤
          2 * (p : Rat) * u64 * R.M_r + 2 * (p : Rat) * eta64) →
      ∀ i : Fin n, f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64) - B.res β i).abs ≤ ccdDriftBound R 0) := by
  refine ⟨R.M_r_nonneg, fun i => (regime_res_abs_le R hβ i).1, (regime_pow2_bounds R).2.2.2.1,
    fun rWs hr i => ?_⟩
  rw [ccdDriftBound_zero R]
  exact hr i

theorem regime_dot_precond_corr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) {rVec : RVec n} {δr : Rat}
    (hδr : δr ≤ R.δ_rMax) (hrDrift : ∀ i : Fin n, (rVec i - B.res β i).abs ≤ δr) (j : Fin p) :
    finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤ (n : Rat) * R.M_X * R.M_rHat ∧
    2 * finSum (fun i : Fin n => (B.X i j * rVec i).abs) + 2 * (n : Rat) * eta64 < pow2Z 900 := by
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ R.M_rHat := fun i => by
    have htri := rat_abs_add_le (rVec i - B.res β i) (B.res β i)
    rw [show rVec i - B.res β i + B.res β i = rVec i by grind] at htri
    have hres := (regime_res_abs_le R hβ i).2
    have hd := hrDrift i
    unfold BwenBoxRegime.M_rHat; grind
  have habs :
      finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤ (n : Rat) * (R.M_X * R.M_rHat) := by
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrHat i)
  have habs' : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤ (n : Rat) * R.M_X * R.M_rHat := by
    grind
  refine ⟨habs', ?_⟩
  have hlt := (regime_pow2_bounds R).2.2.2.2.2.1
  grind

private theorem fdiv_zero_left_props {aJ : BitVec 64}
    (haF : f64IsFinite aJ = true) (haNe : f64ValRat aJ ≠ 0) :
    f64IsFinite (f64Div 0#64 aJ) = true ∧ f64ValRat (f64Div 0#64 aJ) = 0 := by
  have ⟨_, hno⟩ := fdiv_nearestOrOverflow f64IsFinite_zero haF haNe
  have hval0 : f64ValRat 0#64 / f64ValRat aJ = 0 := by rw [f64ValRat_zero]; grind
  rw [hval0] at hno
  have hlt : (0 : Rat).abs < f64ValRat ivMaxFinP := by
    have := pow2Z_pos 900; have := pow2Z_900_lt_maxFinP; rw [rat_abs_eq]; simp; grind
  have hfin : f64IsFinite (f64Div 0#64 aJ) = true := f64IsFinite_of_nearestOrOverflow_lt hno hlt
  have hnear := fdiv_isNearestF64 f64IsFinite_zero haF haNe hfin
  rw [hval0] at hnear
  have h0 := hnear.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero, show (0 : Rat) - 0 = 0 by grind, show (0 : Rat).abs = 0 by decide] at h0
  rw [show f64ValRat (f64Div 0#64 aJ) - 0 = f64ValRat (f64Div 0#64 aJ) by grind, rat_abs_eq] at h0
  split at h0 <;> exact ⟨hfin, by grind⟩

private theorem regime_extra_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    (n : Rat) * ratSq R.M_X ≤ pow2Z 420 ∧
    R.c_max ≤ pow2Z 421 ∧
    R.δ_col ≤ pow2Z 389 ∧
    R.M_g ≤ pow2Z 642 ∧
    R.δ_dot + R.δ_drift + R.δ_diag ≤ pow2Z 615 ∧
    R.δ_c ≤ pow2Z 617 ∧
    R.M_g + R.δ_c ≤ pow2Z 643 := by
  have ⟨_, hnM, _, _⟩ := R.hDims
  have ⟨hMXb, _, hMβb, _, hMρb, _, _⟩ := R.hNoOverflow
  have ⟨hMr421, hδrMax393, hMrHat422, _, _, _, _, _⟩ := regime_pow2_bounds R
  have hn20 : (n : Rat) ≤ pow2Z 20 := bwenMaxDim_le_pow2Z20 hnM
  have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 :=
    pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)) hn20 hn20
      (c := 40) (by omega)
  have hMX2 : ratSq R.M_X ≤ pow2Z 400 := pow2Z_mul_le R.hMX R.hMX hMXb hMXb (c := 400) (by omega)
  have hnMX2 : (n : Rat) * ratSq R.M_X ≤ pow2Z 420 :=
    pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X) hn20 hMX2 (c := 420) (by omega)
  have hcmax : R.c_max ≤ pow2Z 421 :=
    pow2Z_sum_le hnMX2 hMρb (k := 420) (c := 421) (by omega) (by omega) (by omega)
  have hEtaN : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
    have hm := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      hn20 eta64_le_pow2Z (c := -1055) (by omega)
    have h2 := pow2Z_two_mul_le hm (c := -1054) (by omega)
    grind
  have hδcol : R.δ_col ≤ pow2Z 389 := by
    unfold BwenBoxRegime.δ_col
    have ha := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos) hn2 u64_le_pow2Z (c := -13) (by omega)
    have hb := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)) (ratSq_nonneg R.M_X) ha hMX2
      (c := 387) (by omega)
    have h1 : 2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X ≤ pow2Z 388 := by
      have hm := pow2Z_two_mul_le hb (c := 388) (by omega); grind
    exact pow2Z_sum_le h1 hEtaN (k := 388) (c := 389) (by omega) (by omega) (by omega)
  have hMg : R.M_g ≤ pow2Z 642 := by
    unfold BwenBoxRegime.M_g
    have h1 := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X))
      R.hMβ hnMX2 hMβb (c := 620) (by omega)
    have h2a := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) R.hMX hn20 hMXb (c := 220) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
      R.M_r_nonneg h2a hMr421 (c := 641) (by omega)
    exact pow2Z_sum_le h1 h2 (k := 641) (c := 642) (by omega) (by omega) (by omega)
  have hδdot : R.δ_dot ≤ pow2Z 611 := by
    unfold BwenBoxRegime.δ_dot
    have ha := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos) hn2 u64_le_pow2Z (c := -13) (by omega)
    have hb := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)) R.hMX ha hMXb (c := 187) (by omega)
    have hc := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)) R.hMX)
      R.M_rHat_nonneg hb hMrHat422 (c := 609) (by omega)
    have h1 : 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat ≤ pow2Z 610 := by
      have hm := pow2Z_two_mul_le hc (c := 610) (by omega); grind
    exact pow2Z_sum_le h1 hEtaN (k := 610) (c := 611) (by omega) (by omega) (by omega)
  have hδdr : R.δ_drift ≤ pow2Z 613 := by
    unfold BwenBoxRegime.δ_drift
    have h1 := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) R.hMX hn20 hMXb (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
      R.δ_rMax_nonneg h1 hδrMax393 (c := 613) (by omega)
  have hδdg : R.δ_diag ≤ pow2Z 591 := by
    unfold BwenBoxRegime.δ_diag
    have h1u : 1 + u64 ≤ pow2Z 1 := by
      rw [show (1 : Int) = 0 + 1 by omega, pow2Z_add_one, pow2Z_zero]; have := u64_le_half; grind
    have ha := pow2Z_mul_le (by have := u64_pos; grind) R.δ_col_nonneg h1u hδcol (c := 390)
      (by omega)
    have h1 := pow2Z_mul_le (Rat.mul_nonneg (by have := u64_pos; grind) R.δ_col_nonneg)
      R.hMβ ha hMβb (c := 590) (by omega)
    have h2a := pow2Z_mul_le (Rat.le_of_lt u64_pos)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X))
      u64_le_pow2Z hnMX2 (c := 367) (by omega)
    have h2b := pow2Z_mul_le (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X))) R.hMβ h2a hMβb
      (c := 567) (by omega)
    have h2 : u64 * (n : Rat) * ratSq R.M_X * R.M_β ≤ pow2Z 567 := by grind
    have h23 := pow2Z_sum_le h2 eta64_le_pow2Z (k := 567) (c := 568)
      (by omega) (by omega) (by omega)
    have htot := pow2Z_sum_le h1 h23 (k := 590) (c := 591) (by omega) (by omega) (by omega)
    grind
  have hδsum : R.δ_dot + R.δ_drift + R.δ_diag ≤ pow2Z 615 := by
    have h12 := pow2Z_sum_le hδdot hδdr (k := 613) (c := 614) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le h12 hδdg (k := 614) (c := 615) (by omega) (by omega) (by omega)
  have hδc : R.δ_c ≤ pow2Z 617 := by
    unfold BwenBoxRegime.δ_c
    have h1u : 1 + u64 ≤ pow2Z 1 := by
      rw [show (1 : Int) = 0 + 1 by omega, pow2Z_add_one, pow2Z_zero]; have := u64_le_half; grind
    have hnn : 0 ≤ R.δ_dot + R.δ_drift + R.δ_diag := by
      have h1 : 0 ≤ R.δ_dot := by
        unfold BwenBoxRegime.δ_dot
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
          (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos))
          R.hMX) R.M_rHat_nonneg
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
        grind
      have h2 : 0 ≤ R.δ_drift :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX) R.δ_rMax_nonneg
      have h3 : 0 ≤ R.δ_diag := by
        unfold BwenBoxRegime.δ_diag
        have := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64)
          R.δ_col_nonneg) R.hMβ
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.natCast_nonneg (a := n))) (ratSq_nonneg R.M_X)) R.hMβ
        have := eta64_pos; grind
      grind
    have h1 := pow2Z_mul_le (by have := u64_pos; grind) hnn h1u hδsum (c := 616) (by omega)
    have h2 := pow2Z_mul_le (Rat.le_of_lt u64_pos) R.M_g_nonneg u64_le_pow2Z hMg (c := 589)
      (by omega)
    exact pow2Z_sum_le h1 h2 (k := 616) (c := 617) (by omega) (by omega) (by omega)
  have hMgδc : R.M_g + R.δ_c ≤ pow2Z 643 :=
    pow2Z_sum_le hMg hδc (k := 642) (c := 643) (by omega) (by omega) (by omega)
  exact ⟨hnMX2, hcmax, hδcol, hMg, hδsum, hδc, hMgδc⟩

private theorem regime_aJ_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {cn2Ws : List (BitVec 64)} {rhoJ : BitVec 64} (j : Fin p)
    (hcn2 : ColNorm2Ok B cn2Ws)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = B.rho j) :
    let cn2J := cn2Ws.getD j.val 0#64
    let aJ := f64Add cn2J rhoJ
    B.colSq j ≤ (n : Rat) * ratSq R.M_X ∧
    (f64ValRat cn2J - B.colSq j).abs ≤ R.δ_col ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d cn2J) (unpackFloat .d rhoJ)).isNaN = false ∧
    f64IsFinite aJ = true ∧
    R.aMin ≤ f64ValRat aJ ∧
    R.cMin / 4 ≤ f64ValRat aJ ∧
    0 < f64ValRat aJ ∧
    (f64ValRat aJ - B.curv j).abs ≤ R.δ_a := by
  intro cn2J aJ
  have ⟨hcn2F, hcn2NN, hcn2Err0⟩ := hcn2.2 j
  have ⟨_, hcmax421, hδcol389, _, _, _, _⟩ := regime_extra_pow2_bounds R
  have hδcolHalf := R.hNoOverflow.2.2.2.2.2.2
  have hcolSq_le : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.M_X]; simp [R.hMX, R.hX i j]
  have hcn2Err : (f64ValRat cn2J - B.colSq j).abs ≤ R.δ_col := by
    unfold BwenBoxRegime.δ_col
    have hm := Rat.mul_le_mul_of_nonneg_left hcolSq_le
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    grind
  have hcurv_le : B.curv j ≤ R.c_max := by
    unfold BwenProblem.curv BwenBoxRegime.c_max; have := R.hrhoHi j; grind
  have hcn2_le : f64ValRat cn2J ≤ B.colSq j + R.δ_col := by rw [rat_abs_le_iff] at hcn2Err; grind
  have haSum_nn : 0 ≤ f64ValRat cn2J + f64ValRat rhoJ := by
    rw [hrhoV]; have := B.hrho j; grind
  have haSum_le : f64ValRat cn2J + f64ValRat rhoJ ≤ R.c_max + R.δ_col := by
    rw [hrhoV]; unfold BwenProblem.curv at hcurv_le; grind
  have ⟨haNotNan, haNO⟩ := fadd_nearestOrOverflow hcn2F hrhoF
  have haFin : f64IsFinite aJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haNO ?_
    rw [rat_abs_eq, ite_eq_left haSum_nn]
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans haSum_le
        (pow2Z_sum_le hcmax421 hδcol389 (k := 421) (c := 422) (by omega) (by omega) (by omega)))
      (by omega)
  have haRelErr := fadd_exact_subnormal_relErr hcn2F hrhoF haFin
  rw [rat_abs_eq (f64ValRat cn2J + f64ValRat rhoJ), ite_eq_left haSum_nn] at haRelErr
  have haErr : (f64ValRat aJ - B.curv j).abs ≤ R.δ_a := by
    have htri := rat_abs_add_le (f64ValRat aJ - (f64ValRat cn2J + f64ValRat rhoJ))
      ((f64ValRat cn2J + f64ValRat rhoJ) - B.curv j)
    rw [show f64ValRat aJ - (f64ValRat cn2J + f64ValRat rhoJ) +
        (f64ValRat cn2J + f64ValRat rhoJ - B.curv j) = f64ValRat aJ - B.curv j by grind,
      hrhoV, show f64ValRat cn2J + B.rho j - B.curv j = f64ValRat cn2J - B.colSq j by
        unfold BwenProblem.curv; grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left haSum_le (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_a; grind
  have haLowerHalf : (1 / 2) * (f64ValRat cn2J + f64ValRat rhoJ) ≤ f64ValRat aJ := by
    rw [rat_abs_le_iff] at haRelErr
    have hm := Rat.mul_le_mul_of_nonneg_right u64_le_half haSum_nn
    grind
  have haGeCMin4 : R.cMin / 4 ≤ f64ValRat aJ := by
    have hcurvLo := R.hcurvLo j
    rw [rat_abs_le_iff] at hcn2Err
    have hge : R.cMin / 2 ≤ f64ValRat cn2J + f64ValRat rhoJ := by
      rw [hrhoV]; unfold BwenProblem.curv at hcurvLo
      unfold BwenBoxRegime.δ_col at hcn2Err; grind
    grind
  have haGeAMin : R.aMin ≤ f64ValRat aJ := by
    unfold BwenBoxRegime.aMin; split
    · have hρ := R.hrhoLo j
      have hge : R.ρMin ≤ f64ValRat cn2J + f64ValRat rhoJ := by rw [hrhoV]; grind
      grind
    · exact haGeCMin4
  exact ⟨hcolSq_le, hcn2Err, haNotNan, haFin, haGeAMin, haGeCMin4,
    rat_lt_of_lt_of_le R.aMin_pos haGeAMin, haErr⟩

private theorem regime_cJ_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {cn2Ws betaWs rWs : List (BitVec 64)} {dotJ : BitVec 64} (j : Fin p)
    (hcn2 : ColNorm2Ok B cn2Ws)
    (hcolSq_le : B.colSq j ≤ (n : Rat) * ratSq R.M_X)
    (hcn2Err : (f64ValRat (cn2Ws.getD j.val 0#64) - B.colSq j).abs ≤ R.δ_col)
    (hβFin : ∀ k : Fin p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hβBox : B.BoxFeas (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hrDrift : ∀ i : Fin n,
      (f64ValRat (rWs.getD i.val 0#64) -
        B.res (fun k => f64ValRat (betaWs.getD k.val 0#64)) i).abs ≤ ccdDriftBound R j.val)
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (n : Rat) * u64 * finSum (fun i : Fin n =>
          (B.X i j * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (n : Rat) * eta64) :
    let β : RVec p := fun k => f64ValRat (betaWs.getD k.val 0#64)
    let cn2J := cn2Ws.getD j.val 0#64
    let oldB := betaWs.getD j.val 0#64
    let lj2b := f64Mul cn2J oldB
    let cJ := f64Add dotJ lj2b
    let gEx := B.colSq j * β j + B.corr β j
    gEx.abs ≤ R.M_g ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d cn2J) (unpackFloat .d oldB)).isNaN = false ∧
    f64IsFinite lj2b = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
    f64IsFinite cJ = true ∧
    (f64ValRat cJ - gEx).abs ≤ R.δ_c ∧
    (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
  intro β cn2J oldB lj2b cJ gEx
  have ⟨hcn2F, hcn2NN, _⟩ := hcn2.2 j
  have holdBF := hβFin j
  have holdBAbs : (f64ValRat oldB).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have ⟨hnMX2, _, hδcol389, hMg642, hδsum615, _, _⟩ := regime_extra_pow2_bounds R
  have hMβb := R.hNoOverflow.2.2.1
  have hcolSq_nn : 0 ≤ B.colSq j := normSq_nonneg _
  have ⟨hljNotNan, hljNO⟩ := fmul_nearestOrOverflow hcn2F holdBF
  have hcn2_le : f64ValRat cn2J ≤ B.colSq j + R.δ_col := by rw [rat_abs_le_iff] at hcn2Err; grind
  have hcn2_abs_le : (f64ValRat cn2J).abs ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
    rw [rat_abs_eq, ite_eq_left hcn2NN]; grind
  have hljProdAbs : (f64ValRat cn2J * f64ValRat oldB).abs ≤
      ((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcn2_abs_le holdBAbs
  have hljFin : f64IsFinite lj2b = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hljNO ?_
    have h1 := pow2Z_sum_le hnMX2 hδcol389 (k := 420) (c := 421) (by omega) (by omega) (by omega)
    have hnn : 0 ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X)
      have := R.δ_col_nonneg; grind
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hljProdAbs (pow2Z_mul_le hnn R.hMβ h1 hMβb (c := 621) (by omega))) (by omega)
  have hljMix := fmul_mixedRnErr hcn2F holdBF hljFin
  unfold MixedRnErr at hljMix
  have hljErr : (f64ValRat lj2b - B.colSq j * β j).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat lj2b - f64ValRat cn2J * f64ValRat oldB)
      (f64ValRat cn2J * f64ValRat oldB - B.colSq j * β j)
    rw [show f64ValRat lj2b - f64ValRat cn2J * f64ValRat oldB +
        (f64ValRat cn2J * f64ValRat oldB - B.colSq j * β j) =
        f64ValRat lj2b - B.colSq j * β j by grind] at htri
    have hdiff2 : (f64ValRat cn2J * f64ValRat oldB - B.colSq j * β j).abs ≤ R.δ_col * R.M_β := by
      have heq : f64ValRat cn2J * f64ValRat oldB - B.colSq j * β j =
          (f64ValRat cn2J - B.colSq j) * f64ValRat oldB := by dsimp only [β, oldB]; grind
      rw [heq, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcn2Err holdBAbs
    have hm := Rat.mul_le_mul_of_nonneg_left hljProdAbs (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_diag; grind
  have hδjLe : ccdDriftBound R j.val ≤ R.δ_rMax := ccdDriftBound_le_δ_rMax R (Nat.le_of_lt j.isLt)
  have hdotAbs := (regime_dot_precond_corr R hβBox hδjLe hrDrift j).1
  have hdot1 : (f64ValRat dotJ - dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
      R.δ_dot := by
    unfold BwenBoxRegime.δ_dot
    have hm := Rat.mul_le_mul_of_nonneg_left hdotAbs
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    grind
  have hdriftErr : (dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64)) - B.corr β j).abs ≤
      R.δ_drift := by
    unfold BwenProblem.corr dot BwenProblem.col
    rw [← finSum_sub]
    have hc : finSum (fun i : Fin n =>
        B.X i j * f64ValRat (rWs.getD i.val 0#64) - B.X i j * B.res β i) =
        finSum (fun i : Fin n => B.X i j * (f64ValRat (rWs.getD i.val 0#64) - B.res β i)) :=
      finSum_congr fun i => by grind
    rw [hc]
    refine Rat.le_trans (finSum_abs_le_l1 _) ?_
    unfold BwenBoxRegime.δ_drift
    have hconst : (n : Rat) * R.M_X * R.δ_rMax = (n : Rat) * (R.M_X * R.δ_rMax) := by grind
    rw [hconst, ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
      (Rat.le_trans (hrDrift i) hδjLe)
  have hdotTotal : (f64ValRat dotJ - B.corr β j).abs ≤ R.δ_dot + R.δ_drift := by
    have htri := rat_abs_add_le
      (f64ValRat dotJ - dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64)))
      (dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64)) - B.corr β j)
    rw [show f64ValRat dotJ - dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64)) +
        (dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64)) - B.corr β j) =
        f64ValRat dotJ - B.corr β j by grind] at htri
    grind
  have hgExAbs : gEx.abs ≤ R.M_g := by
    dsimp only [gEx]; unfold BwenBoxRegime.M_g
    have htri := rat_abs_add_le (B.colSq j * β j) (B.corr β j)
    have h1 : (B.colSq j * β j).abs ≤ (n : Rat) * ratSq R.M_X * R.M_β := by
      rw [rat_abs_mul, rat_abs_eq (B.colSq j), ite_eq_left hcolSq_nn]
      exact rat_mul_le_mul hcolSq_nn (rat_abs_nonneg _) hcolSq_le holdBAbs
    have h2 : (B.corr β j).abs ≤ (n : Rat) * R.M_X * R.M_r := by
      unfold BwenProblem.corr dot BwenProblem.col
      refine Rat.le_trans (finSum_abs_le_l1 _) ?_
      have hconst : (n : Rat) * R.M_X * R.M_r = (n : Rat) * (R.M_X * R.M_r) := by grind
      rw [hconst, ← finSum_const (n := n)]
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (regime_res_abs_le R hβBox i).2
    grind
  have hcSumErr : (f64ValRat dotJ + f64ValRat lj2b - gEx).abs ≤
      R.δ_dot + R.δ_drift + R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat dotJ - B.corr β j) (f64ValRat lj2b - B.colSq j * β j)
    rw [show f64ValRat dotJ - B.corr β j + (f64ValRat lj2b - B.colSq j * β j) =
        f64ValRat dotJ + f64ValRat lj2b - gEx by dsimp only [gEx]; grind] at htri
    grind
  have hcSumAbs : (f64ValRat dotJ + f64ValRat lj2b).abs ≤
      R.M_g + (R.δ_dot + R.δ_drift + R.δ_diag) := by
    have htri := rat_abs_add_le (f64ValRat dotJ + f64ValRat lj2b - gEx) gEx
    rw [show f64ValRat dotJ + f64ValRat lj2b - gEx + gEx =
        f64ValRat dotJ + f64ValRat lj2b by grind] at htri
    grind
  have ⟨hcNotNan, hcNO⟩ := fadd_nearestOrOverflow hdotF hljFin
  have hcFin : f64IsFinite cJ = true :=
    f64IsFinite_of_nearestOrOverflow_lt hcNO (pow2Z_le_lt_maxFinP
      (Rat.le_trans hcSumAbs
        (pow2Z_sum_le hMg642 hδsum615 (k := 642) (c := 643) (by omega) (by omega) (by omega)))
      (by omega))
  have hcRelErr := fadd_exact_subnormal_relErr hdotF hljFin hcFin
  have hcErr : (f64ValRat cJ - gEx).abs ≤ R.δ_c := by
    have htri := rat_abs_add_le (f64ValRat cJ - (f64ValRat dotJ + f64ValRat lj2b))
      (f64ValRat dotJ + f64ValRat lj2b - gEx)
    rw [show f64ValRat cJ - (f64ValRat dotJ + f64ValRat lj2b) +
        (f64ValRat dotJ + f64ValRat lj2b - gEx) = f64ValRat cJ - gEx by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hcSumAbs (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_c; grind
  have hcAbsLe : (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
    have htri := rat_abs_add_le (f64ValRat cJ - gEx) gEx
    rw [show f64ValRat cJ - gEx + gEx = f64ValRat cJ by grind] at htri
    grind
  exact ⟨hgExAbs, hljNotNan, hljFin, hcNotNan, hcFin, hcErr, hcAbsLe⟩

private theorem regime_prox_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} {cJ aJ lpJ lnJ loJ hiJ : BitVec 64} (j : Fin p)
    (hcFin : f64IsFinite cJ = true) (haFin : f64IsFinite aJ = true)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = B.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = B.lamNeg j)
    (hloF : f64IsFinite loJ = true) (hloV : f64ValRat loJ = B.lo j)
    (hhiF : f64IsFinite hiJ = true) (hhiV : f64ValRat hiJ = B.hi j)
    (hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ R.M_g)
    (hcErr : (f64ValRat cJ - (B.colSq j * β j + B.corr β j)).abs ≤ R.δ_c)
    (hcAbsLe : (f64ValRat cJ).abs ≤ R.M_g + R.δ_c)
    (haGeAMin : R.aMin ≤ f64ValRat aJ) (haGeCMin4 : R.cMin / 4 ≤ f64ValRat aJ)
    (haPos : 0 < f64ValRat aJ) (haErr : (f64ValRat aJ - B.curv j).abs ≤ R.δ_a) :
    let newB := vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ
    ((f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true) ∧
     (f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true)) ∧
    (f64IsFinite newB = true ∧
      B.lo j ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi j ∧
      (f64ValRat newB - B.coordTarget β j).abs ≤ R.ε_coord) := by
  intro newB
  have hMgδc643 := (regime_extra_pow2_bounds R).2.2.2.2.2.2
  have hcMin200 := R.hNoOverflow.2.2.2.2.2.1
  have haGe202 : pow2Z (-202) ≤ f64ValRat aJ := by
    have h202 : pow2Z (-202) = pow2Z (-200) / 4 := by
      have h1 : pow2Z (-200) = 2 * pow2Z (-201) := by rw [← pow2Z_add_one]; rfl
      have h2 : pow2Z (-201) = 2 * pow2Z (-202) := by rw [← pow2Z_add_one]; rfl
      grind
    rw [h202]; grind
  have hdivNoOvf : ∀ numFl : BitVec 64, f64IsFinite numFl = true →
      (f64ValRat numFl).abs ≤ pow2Z 644 →
      (UnpackedFloat.div .binary64 (unpackFloat .d numFl) (unpackFloat .d aJ)).isNaN = false ∧
      f64IsFinite (f64Div numFl aJ) = true := by
    intro numFl hnf hnab
    have ⟨hdNotNan, hdNO⟩ := fdiv_nearestOrOverflow hnf haFin (by grind)
    refine ⟨hdNotNan, f64IsFinite_of_nearestOrOverflow_lt hdNO ?_⟩
    have haAbs : (f64ValRat aJ).abs = f64ValRat aJ := by
      rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt haPos)]
    have hqAbs : (f64ValRat numFl / f64ValRat aJ).abs = (f64ValRat numFl).abs / f64ValRat aJ := by
      have hm := rat_abs_mul (f64ValRat numFl / f64ValRat aJ) (f64ValRat aJ)
      rw [haAbs, show f64ValRat numFl / f64ValRat aJ * f64ValRat aJ = f64ValRat numFl by
        grind] at hm
      have hne : f64ValRat aJ ≠ 0 := by grind
      grind
    rw [hqAbs]
    have hqLe : (f64ValRat numFl).abs / f64ValRat aJ ≤ pow2Z 846 := by
      rw [rat_div_le_iff haPos]
      have h1 := Rat.mul_le_mul_of_nonneg_left haGe202 (Rat.le_of_lt (pow2Z_pos 846))
      rw [← pow2Z_add, show (846 : Int) + -202 = 644 by omega] at h1
      exact Rat.le_trans hnab h1
    exact pow2Z_le_lt_maxFinP hqLe (by omega)
  have hBrPos : f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true := by
    intro hgt
    have ⟨hsNotNan, hsNO⟩ := fsub_nearestOrOverflow hcFin hlpF
    have hdiffAbs : (f64ValRat cJ - f64ValRat lpJ).abs ≤ pow2Z 643 := by
      have hlpNN : 0 ≤ f64ValRat lpJ := hlpV ▸ (R.hlamNN j).1
      have hle : (f64ValRat cJ - f64ValRat lpJ).abs ≤ (f64ValRat cJ).abs := by
        rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      exact Rat.le_trans hle (Rat.le_trans hcAbsLe hMgδc643)
    have hsFin : f64IsFinite (f64Sub cJ lpJ) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hsNO (pow2Z_le_lt_maxFinP hdiffAbs (by omega))
    have hsRel := fsub_exact_subnormal_relErr hcFin hlpF hsFin
    have hsAbs : (f64ValRat (f64Sub cJ lpJ)).abs ≤ pow2Z 644 := by
      have htri := rat_abs_add_le (f64ValRat (f64Sub cJ lpJ) - (f64ValRat cJ - f64ValRat lpJ))
        (f64ValRat cJ - f64ValRat lpJ)
      rw [show f64ValRat (f64Sub cJ lpJ) - (f64ValRat cJ - f64ValRat lpJ) +
          (f64ValRat cJ - f64ValRat lpJ) = f64ValRat (f64Sub cJ lpJ) by grind] at htri
      have hm := rat_mul_le_mul (Rat.le_of_lt u64_pos) (rat_abs_nonneg _) u64_le_half hdiffAbs
      have h1 : (f64ValRat (f64Sub cJ lpJ) - (f64ValRat cJ - f64ValRat lpJ)).abs ≤ pow2Z 643 := by
        have := pow2Z_pos 643; grind
      have h2 := pow2Z_sum_le h1 hdiffAbs (k := 643) (c := 644) (by omega) (by omega) (by omega)
      exact Rat.le_trans htri h2
    have ⟨hdNotNan, hdFin⟩ := hdivNoOvf (f64Sub cJ lpJ) hsFin hsAbs
    exact ⟨hsNotNan, hsFin, hdNotNan, hdFin⟩
  have hBrNeg : f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true := by
    intro hlt
    have ⟨hsNotNan, hsNO⟩ := fadd_nearestOrOverflow hcFin hlnF
    have hsumAbs : (f64ValRat cJ + f64ValRat lnJ).abs ≤ pow2Z 643 := by
      have hlnNN : 0 ≤ f64ValRat lnJ := hlnV ▸ (R.hlamNN j).2
      have hle : (f64ValRat cJ + f64ValRat lnJ).abs ≤ (f64ValRat cJ).abs := by
        rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      exact Rat.le_trans hle (Rat.le_trans hcAbsLe hMgδc643)
    have hsFin : f64IsFinite (f64Add cJ lnJ) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hsNO (pow2Z_le_lt_maxFinP hsumAbs (by omega))
    have hsRel := fadd_exact_subnormal_relErr hcFin hlnF hsFin
    have hsAbs : (f64ValRat (f64Add cJ lnJ)).abs ≤ pow2Z 644 := by
      have htri := rat_abs_add_le (f64ValRat (f64Add cJ lnJ) - (f64ValRat cJ + f64ValRat lnJ))
        (f64ValRat cJ + f64ValRat lnJ)
      rw [show f64ValRat (f64Add cJ lnJ) - (f64ValRat cJ + f64ValRat lnJ) +
          (f64ValRat cJ + f64ValRat lnJ) = f64ValRat (f64Add cJ lnJ) by grind] at htri
      have hm := rat_mul_le_mul (Rat.le_of_lt u64_pos) (rat_abs_nonneg _) u64_le_half hsumAbs
      have h1 : (f64ValRat (f64Add cJ lnJ) - (f64ValRat cJ + f64ValRat lnJ)).abs ≤ pow2Z 643 := by
        have := pow2Z_pos 643; grind
      have h2 := pow2Z_sum_le h1 hsumAbs (k := 643) (c := 644) (by omega) (by omega) (by omega)
      exact Rat.le_trans htri h2
    have ⟨hdNotNan, hdFin⟩ := hdivNoOvf (f64Add cJ lnJ) hsFin hsAbs
    exact ⟨hsNotNan, hsFin, hdNotNan, hdFin⟩
  have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := (fcmpLeaf_gt_zero_iff haFin).mpr haPos
  have hnegLnF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
    rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
  have hnegLnV : f64ValRat (lnJ ^^^ ivSignMask) = -f64ValRat lnJ := by
    rw [ivSignMask, f64ValRat_neg]
  have hnewStep : f64IsFinite newB = true ∧
      ∃ numFl quotFl : BitVec 64,
        f64IsFinite numFl = true ∧
        (f64ValRat numFl - ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat cJ)).abs ≤
          u64 * (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat cJ)).abs ∧
        f64IsFinite quotFl = true ∧
        quotFl = f64Div numFl aJ ∧
        f64ValRat newB = ratClamp (f64ValRat loJ) (f64ValRat hiJ) (f64ValRat quotFl) := by
    dsimp only [newB]; unfold vsolvScalarProxStep
    simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : fcmpLeaf .gt .d cJ lpJ = true
    · have hgt : f64ValRat lpJ < f64ValRat cJ := (fcmpLeaf_eq_rat_gt hcFin hlpF).mp h1
      have ⟨_, hsFin, _, hdFin⟩ := hBrPos hgt
      have ⟨hcf, hcv⟩ := ivClamp_finite_eq_ratClamp hdFin hloF hhiF
      rw [ite_eq_left h1]
      refine ⟨hcf, f64Sub cJ lpJ, f64Div (f64Sub cJ lpJ) aJ, hsFin, ?_, hdFin, rfl, hcv⟩
      unfold ratSoftAsym; rw [ite_eq_left hgt]
      exact fsub_exact_subnormal_relErr hcFin hlpF hsFin
    · have hngt : ¬(f64ValRat lpJ < f64ValRat cJ) :=
        fun h => h1 ((fcmpLeaf_eq_rat_gt hcFin hlpF).mpr h)
      rw [ite_eq_right h1]
      by_cases h2 : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
      · have hlt : f64ValRat cJ < -f64ValRat lnJ := by
          have := (fcmpLeaf_eq_rat_lt hcFin hnegLnF).mp h2; rwa [hnegLnV] at this
        have ⟨_, hsFin, _, hdFin⟩ := hBrNeg hlt
        have ⟨hcf, hcv⟩ := ivClamp_finite_eq_ratClamp hdFin hloF hhiF
        rw [ite_eq_left h2]
        refine ⟨hcf, f64Add cJ lnJ, f64Div (f64Add cJ lnJ) aJ, hsFin, ?_, hdFin, rfl, hcv⟩
        unfold ratSoftAsym; rw [ite_eq_right hngt, ite_eq_left hlt]
        exact fadd_exact_subnormal_relErr hcFin hlnF hsFin
      · have hnlt : ¬(f64ValRat cJ < -f64ValRat lnJ) := fun h =>
          h2 ((fcmpLeaf_eq_rat_lt hcFin hnegLnF).mpr (by rwa [hnegLnV]))
        have ⟨hcf, hcv⟩ := ivClamp_finite_eq_ratClamp f64IsFinite_zero hloF hhiF
        have ⟨h0divF, h0divV⟩ := fdiv_zero_left_props haFin (by grind)
        rw [ite_eq_right h2]
        refine ⟨hcf, 0#64, f64Div 0#64 aJ, f64IsFinite_zero, ?_, h0divF, rfl, ?_⟩
        · unfold ratSoftAsym; rw [ite_eq_right hngt, ite_eq_right hnlt, f64ValRat_zero]
          rw [show (0 : Rat) - 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]; grind
        · rw [h0divV, ← f64ValRat_zero]; exact hcv
  obtain ⟨hnewF, numFl, quotFl, hnumF, hnumErr, hquotF, hquotEq, hnewClamp⟩ := hnewStep
  have ⟨hnewBox0, hnewErrRaw⟩ := scalar_prox_step_ieee754_err hcFin haFin hlpF hlnF hloF hhiF
    (by rw [hlpV, hlnV]; exact B.hlam j) (by rw [hloV, hhiV]; exact B.hbox j)
    haPos (B.curv_pos j) hcErr haErr hnumF hnumErr hquotF hquotEq hnewClamp
  have hnewBox : B.lo j ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi j := by
    rwa [hloV, hhiV] at hnewBox0
  have hnewErr : (f64ValRat newB - B.coordTarget β j).abs ≤ R.ε_coord := by
    rw [hloV, hhiV, hlpV, hlnV] at hnewErrRaw
    change (f64ValRat newB - B.coordTarget β j).abs ≤ _ at hnewErrRaw
    let sC := ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat cJ)
    let sEx := ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)
    have hsC_le : sC.abs ≤ R.M_g + R.δ_c :=
      Rat.le_trans (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hcAbsLe
    have hsEx_le : sEx.abs ≤ R.M_g :=
      Rat.le_trans (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgExAbs
    have h2uNN : 0 ≤ (2 + u64) * u64 :=
      Rat.mul_nonneg (by have := u64_pos; grind) (Rat.le_of_lt u64_pos)
    have hinvA := rat_one_div_le_one_div R.aMin_pos haGeAMin
    have hnum1 : (2 + u64) * u64 * sC.abs + R.δ_c ≤ (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c := by
      have := Rat.mul_le_mul_of_nonneg_left hsC_le h2uNN; grind
    have hnum1NN : 0 ≤ (2 + u64) * u64 * sC.abs + R.δ_c := by
      have := Rat.mul_nonneg h2uNN (rat_abs_nonneg sC); have := R.δ_c_nonneg; grind
    have hterm1 : ((2 + u64) * u64 * sC.abs + R.δ_c) / f64ValRat aJ ≤
        ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c) / R.aMin := by
      have hm := rat_mul_le_mul hnum1NN (rat_div_nonneg (by decide) haPos) hnum1 hinvA
      have he1 : ((2 + u64) * u64 * sC.abs + R.δ_c) * (1 / f64ValRat aJ) =
          ((2 + u64) * u64 * sC.abs + R.δ_c) / f64ValRat aJ := by grind
      have he2 : ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c) * (1 / R.aMin) =
          ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c) / R.aMin := by grind
      rwa [he1, he2] at hm
    have hdenProd : R.aMin * R.cMin ≤ f64ValRat aJ * B.curv j :=
      rat_mul_le_mul (Rat.le_of_lt R.aMin_pos) (Rat.le_of_lt R.hcMinPos) haGeAMin (R.hcurvLo j)
    have hinvAC := rat_one_div_le_one_div (rat_mul_pos R.aMin_pos R.hcMinPos) hdenProd
    have hnum2 : sEx.abs * R.δ_a ≤ R.M_g * R.δ_a :=
      Rat.mul_le_mul_of_nonneg_right hsEx_le R.δ_a_nonneg
    have hterm2 : sEx.abs * R.δ_a / (f64ValRat aJ * B.curv j) ≤
        R.M_g * R.δ_a / (R.aMin * R.cMin) := by
      have hm := rat_mul_le_mul (Rat.mul_nonneg (rat_abs_nonneg sEx) R.δ_a_nonneg)
        (rat_div_nonneg (by decide) (rat_mul_pos haPos (B.curv_pos j))) hnum2 hinvAC
      have he1 : sEx.abs * R.δ_a * (1 / (f64ValRat aJ * B.curv j)) =
          sEx.abs * R.δ_a / (f64ValRat aJ * B.curv j) := by grind
      have he2 : R.M_g * R.δ_a * (1 / (R.aMin * R.cMin)) =
          R.M_g * R.δ_a / (R.aMin * R.cMin) := by grind
      rwa [he1, he2] at hm
    have hcomb : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
        R.δ_c / f64ValRat aJ = ((2 + u64) * u64 * sC.abs + R.δ_c) / f64ValRat aJ := by
      have : f64ValRat aJ ≠ 0 := by grind
      grind
    unfold BwenBoxRegime.ε_coord; grind
  exact ⟨⟨hBrPos, hBrNeg⟩, ⟨hnewF, hnewBox.1, hnewBox.2, hnewErr⟩⟩

private theorem regime_res_update_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {betaWs rWs : List (BitVec 64)} {newB : BitVec 64} {xCol : Fin n → BitVec 64} (j : Fin p)
    (hβFin : ∀ k : Fin p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hβBox : B.BoxFeas (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hrFin : ∀ i : Fin n, f64IsFinite (rWs.getD i.val 0#64) = true)
    (hrDrift : ∀ i : Fin n,
      (f64ValRat (rWs.getD i.val 0#64) -
        B.res (fun k => f64ValRat (betaWs.getD k.val 0#64)) i).abs ≤ ccdDriftBound R j.val)
    (hxCol : ∀ i : Fin n, f64IsFinite (xCol i) = true ∧ f64ValRat (xCol i) = B.X i j)
    (hnewF : f64IsFinite newB = true)
    (hnewBox : B.lo j ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi j) :
    let β : RVec p := fun k => f64ValRat (betaWs.getD k.val 0#64)
    let oldB := betaWs.getD j.val 0#64
    let diff := f64Sub newB oldB
    let β' := setCoord β j (f64ValRat newB)
    ((UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false ∧
      f64IsFinite diff = true ∧ (f64ValRat diff = 0 ↔ f64ValRat newB = f64ValRat oldB)) ∧
    (∀ i : Fin n,
      let rNew := if f64ValRat diff = 0 then rWs.getD i.val 0#64
        else f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)
      f64IsFinite rNew = true ∧
      (f64ValRat rNew - B.res β' i).abs ≤ ccdDriftBound R (j.val + 1)) := by
  intro β oldB diff β'
  have hp1 := R.hDims.2.2.1
  have hMXb := R.hNoOverflow.1
  have hMβb := R.hNoOverflow.2.2.1
  have hMrHat422 := (regime_pow2_bounds R).2.2.1
  have holdBF := hβFin j
  have holdBAbs : (f64ValRat oldB).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hβ'Box : B.BoxFeas β' := B.setCoord_boxFeas hβBox j hnewBox
  have hnewBAbs : (f64ValRat newB).abs ≤ R.M_β := by
    have h := R.boxFeas_abs_le hβ'Box j
    dsimp only [β'] at h; unfold setCoord at h; simpa using h
  have hdiffExAbs : (f64ValRat newB - f64ValRat oldB).abs ≤ 2 * R.M_β := by
    have htri := rat_abs_add_le (f64ValRat newB) (-f64ValRat oldB)
    rw [rat_abs_neg, show f64ValRat newB + -f64ValRat oldB =
      f64ValRat newB - f64ValRat oldB by grind] at htri
    grind
  have ⟨hdiffNotNan, hdiffNO⟩ := fsub_nearestOrOverflow hnewF holdBF
  have hdiffFin : f64IsFinite diff = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hdiffNO ?_
    have h1 : 2 * R.M_β ≤ pow2Z 201 := by
      rw [show (201 : Int) = 200 + 1 by omega, pow2Z_add_one]; grind
    exact pow2Z_le_lt_maxFinP (Rat.le_trans hdiffExAbs h1) (by omega)
  have hdiffZeroIff := fsub_eq_zero_iff_valRat_eq hnewF holdBF hdiffFin
  have hdiffRel := fsub_exact_subnormal_relErr hnewF holdBF hdiffFin
  have hδjLe : ccdDriftBound R j.val ≤ R.δ_rMax := ccdDriftBound_le_δ_rMax R (Nat.le_of_lt j.isLt)
  refine ⟨⟨hdiffNotNan, hdiffFin, hdiffZeroIff⟩, fun i => ?_⟩
  by_cases hdz : f64ValRat diff = 0
  · simp only [hdz, ↓reduceIte]
    have hnewEqOld : f64ValRat newB = β j := hdiffZeroIff.mp hdz
    have hβ'Eq : β' = β := by
      funext k; dsimp only [β']; unfold setCoord
      by_cases hk : k = j
      · subst hk; simp [hnewEqOld]
      · simp [hk]
    rw [hβ'Eq]
    exact ⟨hrFin i, Rat.le_trans (hrDrift i) (ccdDriftBound_mono R (Nat.le_succ j.val))⟩
  · simp only [hdz, ↓reduceIte]
    have hndF : f64IsFinite (diff ^^^ ivSignMask) = true := by
      rw [ivSignMask, f64IsFinite_fneg]; exact hdiffFin
    have hndV : f64ValRat (diff ^^^ ivSignMask) = -f64ValRat diff := by
      rw [ivSignMask, f64ValRat_neg]
    have ⟨hxiF, hxiV⟩ := hxCol i
    have hriF := hrFin i
    have ⟨_, hfmaNO⟩ := ffma_nearestOrOverflow hndF hxiF hriF
    let zExact : Rat := f64ValRat (diff ^^^ ivSignMask) * f64ValRat (xCol i) +
      f64ValRat (rWs.getD i.val 0#64)
    have hdiffAbsLe : (f64ValRat diff).abs ≤ 4 * R.M_β := by
      have htri := rat_abs_add_le (f64ValRat diff - (f64ValRat newB - f64ValRat oldB))
        (f64ValRat newB - f64ValRat oldB)
      rw [show f64ValRat diff - (f64ValRat newB - f64ValRat oldB) +
          (f64ValRat newB - f64ValRat oldB) = f64ValRat diff by grind] at htri
      have hm := Rat.mul_le_mul_of_nonneg_right u64_le_half
        (rat_abs_nonneg (f64ValRat newB - f64ValRat oldB))
      have := R.hMβ
      dsimp only [diff, oldB] at htri hm hdiffExAbs ⊢
      grind
    have hriAbsLe : (f64ValRat (rWs.getD i.val 0#64)).abs ≤ R.M_rHat := by
      have htri := rat_abs_add_le (f64ValRat (rWs.getD i.val 0#64) - B.res β i) (B.res β i)
      rw [show f64ValRat (rWs.getD i.val 0#64) - B.res β i + B.res β i =
          f64ValRat (rWs.getD i.val 0#64) by grind] at htri
      have h1 := Rat.le_trans (hrDrift i) hδjLe
      have h2 := (regime_res_abs_le R hβBox i).2
      unfold BwenBoxRegime.M_rHat; grind
    have hzFin : f64IsFinite (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) =
        true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hfmaNO ?_
      have htri := rat_abs_add_le (f64ValRat (diff ^^^ ivSignMask) * f64ValRat (xCol i))
        (f64ValRat (rWs.getD i.val 0#64))
      rw [rat_abs_mul, hndV, rat_abs_neg, hxiV] at htri
      have h4Mb : 4 * R.M_β ≤ pow2Z 202 := by
        have h1 := pow2Z_two_mul_le hMβb (c := 201) (by omega)
        have h2 := pow2Z_two_mul_le h1 (c := 202) (by omega); grind
      have hprod : (f64ValRat diff).abs * (B.X i j).abs ≤ pow2Z 402 :=
        pow2Z_mul_le (rat_abs_nonneg _) (rat_abs_nonneg _)
          (Rat.le_trans hdiffAbsLe h4Mb) (Rat.le_trans (R.hX i j) hMXb) (c := 402) (by omega)
      have hsum := pow2Z_sum_le hprod (Rat.le_trans hriAbsLe hMrHat422) (k := 422) (c := 423)
        (by omega) (by omega) (by omega)
      rw [hndV, hxiV]
      exact pow2Z_le_lt_maxFinP (Rat.le_trans htri hsum) (by omega)
    refine ⟨hzFin, ?_⟩
    have hfmaMix := ffma_mixedRnErr hndF hxiF hriF hzFin
    unfold MixedRnErr at hfmaMix
    have hresId := B.res_setCoord β j (f64ValRat newB) i
    have hzDiff : (zExact - B.res β' i).abs ≤ ccdDriftBound R j.val + 2 * u64 * R.M_X * R.M_β := by
      have heq : zExact - B.res β' i =
          (f64ValRat (rWs.getD i.val 0#64) - B.res β i) -
          (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * B.X i j := by
        dsimp only [zExact, β', β, oldB]; rw [hndV, hxiV, hresId]; grind
      rw [heq]
      have htri := rat_abs_add_le (f64ValRat (rWs.getD i.val 0#64) - B.res β i)
        (-((f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * B.X i j))
      rw [rat_abs_neg, rat_abs_mul] at htri
      have h1 : (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)).abs ≤ 2 * u64 * R.M_β := by
        have hm := Rat.mul_le_mul_of_nonneg_left hdiffExAbs (Rat.le_of_lt u64_pos); grind
      have h2 : (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)).abs * (B.X i j).abs ≤
          2 * u64 * R.M_X * R.M_β := by
        have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) h1 (R.hX i j); grind
      have h3 := hrDrift i
      have hsub : f64ValRat (rWs.getD i.val 0#64) - B.res β i +
          -((f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * B.X i j) =
          f64ValRat (rWs.getD i.val 0#64) - B.res β i -
          (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * B.X i j := by grind
      rw [hsub] at htri; grind
    have hzAbs : zExact.abs ≤ R.M_r + ccdDriftBound R j.val + 2 * u64 * R.M_X * R.M_β := by
      have htri := rat_abs_add_le (zExact - B.res β' i) (B.res β' i)
      rw [show zExact - B.res β' i + B.res β' i = zExact by grind] at htri
      have hres' := (regime_res_abs_le R hβ'Box i).2
      grind
    have hstepTri :
        (f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) -
          B.res β' i).abs ≤
        (1 + u64) * ccdDriftBound R j.val +
          (u64 * R.M_r + (1 + u64) * (2 * u64 * R.M_X * R.M_β) + eta64) := by
      have htri := rat_abs_add_le
        (f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) - zExact)
        (zExact - B.res β' i)
      rw [show f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) - zExact +
          (zExact - B.res β' i) =
          f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) -
          B.res β' i by grind] at htri
      have hm := Rat.mul_le_mul_of_nonneg_left hzAbs (Rat.le_of_lt u64_pos)
      dsimp only [zExact] at hfmaMix hm htri; grind
    have hMxMbLe : R.M_X * R.M_β ≤ R.M_r := by
      unfold BwenBoxRegime.M_r
      have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
      have hm := Rat.mul_le_mul_of_nonneg_right hp1R (Rat.mul_nonneg R.hMX R.hMβ)
      have := R.hMy; grind
    have hArBd : u64 * R.M_r + (1 + u64) * (2 * u64 * R.M_X * R.M_β) + eta64 ≤
        4 * u64 * R.M_r + eta64 := by
      have h1u : (1 + u64) * 2 ≤ 3 := by have := u64_le_half; grind
      have hm1 := Rat.mul_le_mul_of_nonneg_left hMxMbLe (Rat.le_of_lt u64_pos)
      have hm2 := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ (1 + u64) * 2)
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg R.hMX R.hMβ)) h1u hm1
      grind
    have hArNN : 0 ≤ 4 * u64 * R.M_r + eta64 := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
        R.M_r_nonneg
      have := eta64_pos; grind
    have hpowGe1 : 1 ≤ ratPow (1 + u64) (j.val + 1) := by
      have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64)
        (Nat.zero_le (j.val + 1))
      rwa [ratPow_zero] at h
    have hArMul := Rat.mul_le_mul_of_nonneg_right hpowGe1 hArNN
    have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by simp [Rat.natCast_add]
    unfold ccdDriftBound at hstepTri ⊢
    rw [ratPow_succ, hcast]
    rw [ratPow_succ] at hArMul
    grind

/-- Master single-coordinate IEEE-754 CCD step discharge for `BwenBoxRegime`:
discharges NO-OVERFLOW (`isNaN = false`, `f64IsFinite = true`), curvature bounds, gradient bounds,
scalar proximal error `≤ R.ε_coord`, exact zero-difference detection, and residual drift propagation
`ccdDriftBound R j → ccdDriftBound R (j + 1)` across BOTH `diff == 0` and `diff != 0` branches! -/
theorem regime_ccd_coord_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {cn2Ws betaWs rWs : List (BitVec 64)} {rhoJ lpJ lnJ loJ hiJ dotJ : BitVec 64}
    {xCol : Fin n → BitVec 64} (j : Fin p)
    (hcn2 : ColNorm2Ok B cn2Ws)
    (hβFin : ∀ k : Fin p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hβBox : B.BoxFeas (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hrFin : ∀ i : Fin n, f64IsFinite (rWs.getD i.val 0#64) = true)
    (hrDrift : ∀ i : Fin n,
      (f64ValRat (rWs.getD i.val 0#64) -
        B.res (fun k => f64ValRat (betaWs.getD k.val 0#64)) i).abs ≤ ccdDriftBound R j.val)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = B.rho j)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = B.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = B.lamNeg j)
    (hloF : f64IsFinite loJ = true) (hloV : f64ValRat loJ = B.lo j)
    (hhiF : f64IsFinite hiJ = true) (hhiV : f64ValRat hiJ = B.hi j)
    (hxCol : ∀ i : Fin n, f64IsFinite (xCol i) = true ∧ f64ValRat (xCol i) = B.X i j)
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (n : Rat) * u64 * finSum (fun i : Fin n =>
          (B.X i j * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (n : Rat) * eta64) :
    let β : RVec p := fun k => f64ValRat (betaWs.getD k.val 0#64)
    let cn2J := cn2Ws.getD j.val 0#64
    let oldB := betaWs.getD j.val 0#64
    let aJ := f64Add cn2J rhoJ
    let lj2b := f64Mul cn2J oldB
    let cJ := f64Add dotJ lj2b
    let newB := vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ
    let diff := f64Sub newB oldB
    let β' := setCoord β j (f64ValRat newB)
    ((UnpackedFloat.add .binary64 (unpackFloat .d cn2J) (unpackFloat .d rhoJ)).isNaN = false ∧
      f64IsFinite aJ = true ∧ R.aMin ≤ f64ValRat aJ ∧ 0 < f64ValRat aJ ∧
      (f64ValRat aJ - B.curv j).abs ≤ R.δ_a) ∧
    ((UnpackedFloat.mul .binary64 (unpackFloat .d cn2J) (unpackFloat .d oldB)).isNaN = false ∧
      f64IsFinite lj2b = true) ∧
    ((UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
      f64IsFinite cJ = true ∧
      (f64ValRat cJ - (B.colSq j * β j + B.corr β j)).abs ≤ R.δ_c) ∧
    ((f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true) ∧
     (f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true)) ∧
    (f64IsFinite newB = true ∧
      B.lo j ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi j ∧
      (f64ValRat newB - B.coordTarget β j).abs ≤ R.ε_coord) ∧
    ((UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false ∧
      f64IsFinite diff = true ∧ (f64ValRat diff = 0 ↔ f64ValRat newB = f64ValRat oldB)) ∧
    (∀ i : Fin n,
      let rNew := if f64ValRat diff = 0 then rWs.getD i.val 0#64
        else f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)
      f64IsFinite rNew = true ∧
      (f64ValRat rNew - B.res β' i).abs ≤ ccdDriftBound R (j.val + 1)) := by
  intro β cn2J oldB aJ lj2b cJ newB diff β'
  have hA := regime_aJ_step R j hcn2 hrhoF hrhoV
  have hC := regime_cJ_step R j hcn2 hA.1 hA.2.1 hβFin hβBox hrDrift hdotF hdotErr
  have hP := regime_prox_step R (β := β) (cJ := cJ) (aJ := aJ) j
    hC.2.2.2.2.1 hA.2.2.2.1 hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV
    hC.1 hC.2.2.2.2.2.1 hC.2.2.2.2.2.2
    hA.2.2.2.2.1 hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2
  have hR := regime_res_update_step R (newB := newB) j hβFin hβBox hrFin hrDrift hxCol
    hP.2.1 ⟨hP.2.2.1, hP.2.2.2.1⟩
  exact ⟨⟨hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2⟩,
    ⟨hC.2.1, hC.2.2.1⟩, ⟨hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1⟩,
    hP.1, hP.2, hR.1, hR.2⟩

/-! ## 5. Full-Cycle Convergence Bridge (`Tier1CycleProgress` from Step List) -/

theorem approxCycle_boxFeas {n p : Nat} {B : BwenProblem n p}
    (steps : List (ApproxStep p)) {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, st.accepted = true →
      B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord) :
    B.BoxFeas (approxCycle steps β0) := by
  induction steps generalizing β0 with
  | nil => exact hβ0
  | cons st rest ih =>
    apply ih
    · unfold applyApproxStep; split
      · rename_i ha
        exact B.setCoord_boxFeas hβ0 st.coord (hstepBox st List.mem_cons_self ha)
      · exact hβ0
    · intro s hs ha; exact hstepBox s (List.mem_cons_of_mem st hs) ha

theorem approxCycle_snoc {p : Nat} (steps : List (ApproxStep p)) (st : ApproxStep p)
    (β0 : RVec p) :
    approxCycle (steps ++ [st]) β0 = applyApproxStep (approxCycle steps β0) st := by
  rw [approxCycle_append]; rfl

theorem approxCycle_snoc_accepted {p : Nat} (steps : List (ApproxStep p)) (j : Fin p)
    (v : Rat) (β0 : RVec p) :
    approxCycle (steps ++ [⟨j, v, true⟩]) β0 = setCoord (approxCycle steps β0) j v := by
  rw [approxCycle_snoc]; rfl

theorem finRange_take_succ {p j : Nat} (hj : j < p) :
    (List.finRange p).take (j + 1) = (List.finRange p).take j ++ [⟨j, hj⟩] := by
  have hjLen : j < (List.finRange p).length := by simp [hj]
  rw [List.take_succ_eq_append_getElem hjLen]
  simp only [List.getElem_finRange]
  rfl

theorem list_split_of_snoc {α : Type} :
    ∀ {xs pre suf : List α} {xNew x : α},
      xs ++ [xNew] = pre ++ x :: suf →
      (pre = xs ∧ x = xNew ∧ suf = []) ∨
      (∃ suf', suf = suf' ++ [xNew] ∧ xs = pre ++ x :: suf')
  | xs, [], suf, xNew, x, h => by
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
    | cons a rest =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      exact Or.inr ⟨rest, hrest.symm, rfl⟩
  | xs, a :: pre, suf, xNew, x, h => by
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hlen := congrArg List.length h.2
      simp at hlen
    | cons b rest =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      rcases list_split_of_snoc hrest with ⟨rfl, rfl, rfl⟩ | ⟨suf', rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨suf', rfl, rfl⟩

theorem setCoord_of_getD_update {p : Nat} (betaWs : List (BitVec 64)) (j : Fin p)
    (newB : BitVec 64) (hlen : betaWs.length = p) :
    (fun k : Fin p => f64ValRat ((betaWs.set j.val newB).getD k.val 0#64)) =
      setCoord (fun k : Fin p => f64ValRat (betaWs.getD k.val 0#64)) j (f64ValRat newB) := by
  funext k; unfold setCoord
  by_cases hkj : k = j
  · subst hkj; rw [ite_eq_left rfl, getD_set_self betaWs k.val newB 0#64 (by omega)]
  · have hne : k.val ≠ j.val := fun hv => hkj (Fin.ext hv)
    rw [ite_eq_right hkj, getD_set_ne betaWs j.val k.val newB 0#64 hne]

/-- **Full-Cycle Tier-1 Convergence Bridge (`<= std3`):**
Directly produces the complete conclusion of `Tier1CycleProgress` (BOTH `ρMin > 0` geometric
contraction AND `ρ = 0` reciprocal step) from a duplicate-free covering step list `steps` with
`steps.map ApproxStep.coord = List.finRange p`, all steps accepted, box-feasible, and within
`R.ε_coord` of `B.coordTarget`! -/
theorem regime_ccd_cycle_progress {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.ε_coord) :
    let β' := approxCycle steps β0
    B.BoxFeas β' ∧
    ∀ βstar : RVec p, B.BoxFeas βstar →
      (0 < R.ρMin → R.cMin = R.ρMin →
        B.obj β' - B.obj βstar ≤
          bwenCycleFactorQ p R.ρMin R.L * (B.obj β0 - B.obj βstar) + R.E_cyc) ∧
      (0 < finSum (fun j : Fin p => ratSq (B.hi j - B.lo j)) → 0 < R.L →
        let h0 := B.obj β0 - B.obj βstar
        let h1 := B.obj β' - B.obj βstar
        (R.E_w < h1 → h1 ≤ h0 - R.a_ccd * ratSq (h1 - R.E_w) + R.E_floor_rho0) ∧
        h1 ≤ h0 + R.E_floor_rho0) := by
  intro β'
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hfinalBox : B.BoxFeas β' :=
    approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  refine ⟨hfinalBox, fun βstar hstar => ?_⟩
  let before : Fin p → RVec p := fun j => approxCycle (steps.take j.val) β0
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(by omega) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(by omega)).coord = j := by
    intro j
    have hj : j.val < steps.length := by omega
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hbefore : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j =>
    ⟨steps.take j.val, steps.drop (j.val + 1), steps[j.val]'(by omega),
      (hsplit_j j).1, (hsplit_j j).2, rfl⟩
  have hcover : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j := fun j =>
    let ⟨pre, suf, st, hs, hc, _⟩ := hbefore j
    ⟨pre, suf, st, hs, hc⟩
  let w : RVec p := fun j => B.coordTarget (before j) j
  have hwBox : B.BoxFeas w := fun j => B.coordTarget_boxFeas (before j) j
  have hfinal_sub_w : ∀ j : Fin p, (β' j - w j).abs ≤ R.ε_coord := by
    intro j
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val
    let st := steps[j.val]'(by omega)
    let suf := steps.drop (j.val + 1)
    have hstC : st.coord = j := hcj
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup
      exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hstMem : st ∈ steps := List.getElem_mem (by omega)
    have hstAcc : st.accepted = true := hacc st hstMem
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep (before j) st) j = st.value
      rw [approxCycle_apply_of_not_mem (hstC ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left hstAcc]
      unfold setCoord; rw [hstC, ite_eq_left rfl]
    rw [hβ'j]
    have herr := hstepErr pre st suf hsp
    rw [hstC] at herr
    exact herr
  have hΔ2 : normSq (vecSub β' w) ≤ R.Δ2_bd := by
    unfold normSq vecSub BwenBoxRegime.Δ2_bd
    rw [← finSum_const (n := p)]
    refine finSum_le fun j => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.ε_coord]; simp [R.ε_coord_nonneg, hfinal_sub_w j]
  have hEw : B.obj β' - B.obj w ≤ R.E_w :=
    B.obj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.ε_coord_nonneg
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun j => R.boxFeas_abs_le hwBox j) hfinal_sub_w
  have hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord (B.coordTarget (approxCycle pre β0) st.coord)) ≤
        R.E_step := by
    intro pre st suf hsp _
    have hpreBox : B.BoxFeas (approxCycle pre β0) :=
      approxCycle_boxFeas pre hβ0 (fun s hs _ => hstepBox s (by rw [hsp]; simp [hs]))
    have htBox : (B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.M_β :=
      R.boxFeas_abs_le (fun k => B.coordTarget_boxFeas (approxCycle pre β0) k) st.coord
    exact B.coord_obj_lipschitz_excess R.hMX R.hMy R.hMβ R.hMρ R.ε_coord_nonneg
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun k => R.boxFeas_abs_le hpreBox k)
      st.coord htBox (hstepErr pre st suf hsp)
  have hPath : actualStepSq steps β0 ≤
      (4 / R.cMin) * (B.obj β0 - B.obj β') + R.E_path := by
    have hp := B.actualStepSq_le_of_step_slack R.hcMinPos R.hcurvLo R.E_step_nonneg steps β0 hβ0
      (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
    rwa [hlen] at hp
  constructor
  · intro hρPos hcMinEq
    have hPathρ : actualStepSq steps β0 ≤
        (4 / R.ρMin) * (B.obj β0 - B.obj β') + R.E_path := hcMinEq ▸ hPath
    have hcon := B.perturbed_ccd_cycle_contraction hρPos R.hrhoLo R.hLip hnodup hcover hstar
      before hbefore hEw hPathρ
    dsimp only at hcon
    let c := (4 * (p : Rat) * ratSq R.L) / ratSq R.ρMin
    have hcNN : 0 ≤ c := rat_div_nonneg
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos hρPos)
    have h1cPos : 0 < 1 + c := by grind
    have hcoefNN : 0 ≤ (p : Rat) * ratSq R.L / R.ρMin :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (ratSq_nonneg R.L)) hρPos
    have hnumLe :
        R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * normSq (vecSub β' w)) ≤
        R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * R.Δ2_bd) := by
      have hm := Rat.mul_le_mul_of_nonneg_left
        (by grind : R.E_path + 4 * normSq (vecSub β' w) ≤ R.E_path + 4 * R.Δ2_bd) hcoefNN
      grind
    have hEcycLe := rat_div_le_div_of_nonneg_right hnumLe h1cPos
    unfold bwenCycleFactorQ BwenBoxRegime.E_cyc bwenCycleRatioC
    dsimp only [β', w, c] at hcon hEcycLe ⊢
    grind
  · intro hDboxPos hLpos
    have hrec := B.perturbed_ccd_cycle_reciprocal R.hcMinPos hLpos R.hLip hnodup hstar hDboxPos
      before hbefore hEw hPath
    dsimp only at hrec
    have hflLe : (R.cMin / 4) * (R.E_path + 2 * normSq (vecSub β' w)) ≤ R.E_floor_rho0 := by
      unfold BwenBoxRegime.E_floor_rho0
      exact Rat.mul_le_mul_of_nonneg_left (by grind)
        (rat_div_nonneg (Rat.le_of_lt R.hcMinPos) (by decide : (0 : Rat) < 4))
    refine ⟨fun hgt => ?_, ?_⟩
    · have h1 := hrec.1 hgt
      unfold BwenBoxRegime.a_ccd BwenBoxRegime.D_box2
      dsimp only [β', w] at h1 hflLe ⊢
      grind
    · have h2 := hrec.2
      dsimp only [β', w] at h2 hflLe ⊢
      grind

end

end LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
