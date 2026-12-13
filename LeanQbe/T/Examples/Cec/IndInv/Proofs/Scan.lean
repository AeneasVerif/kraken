/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.IndInv.Src.Module
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.IndInv.Proofs.Common
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# WP Soundness Proofs for `ii_scan_clause`, `ii_scan_inv` & `ii_setup` (`IndInv/Proofs/Scan.lean`)

Proves `ii_scan_clause_wp`, `ii_scan_inv_wp`, and `ii_setup_wp`
(`set_option framecalc.check true`, `<= std3`), plus reusable `parseInvLitsAux` /
`parseInvClausesAux` composition lemmas used by `Proofs/Emit.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.C0Grind
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.Seq
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv

/-! ## 1. Pure `parseInvLitsAux` & `parseInvClausesAux` Lemmas -/

private theorem parseInvLitsAux_acc (bs : List UInt8) (L : Nat) :
    ∀ k pos acc,
      parseInvLitsAux bs L k pos acc =
        (parseInvLitsAux bs L k pos []).map fun (cl, p) => (acc.reverse ++ cl, p) := by
  intro k
  induction k with
  | zero => intro pos acc; simp [parseInvLitsAux]
  | succ k ih =>
    intro pos acc
    unfold parseInvLitsAux
    rcases hr : rd32LE bs pos with _ | ⟨lit, pos1⟩
    · simp
    · simp only
      split
      · rw [ih pos1 (lit :: acc), ih pos1 [lit]]
        cases parseInvLitsAux bs L k pos1 [] <;> simp [List.append_assoc]
      · simp

private theorem parseInvLitsAux_add {bs : List UInt8} {L : Nat} :
    ∀ k1 k2 p0 cl1 p1 cl2 p2,
      parseInvLitsAux bs L k1 p0 [] = some (cl1, p1) →
      parseInvLitsAux bs L k2 p1 [] = some (cl2, p2) →
      parseInvLitsAux bs L (k1 + k2) p0 [] = some (cl1 ++ cl2, p2) := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 p0 cl1 p1 cl2 p2 h1 h2
    simp only [parseInvLitsAux, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | succ k1 ih =>
    intro k2 p0 cl1 p1 cl2 p2 h1 h2
    rw [Nat.succ_add]
    unfold parseInvLitsAux at h1 ⊢
    rcases hr : rd32LE bs p0 with _ | ⟨lit, pos1⟩
    · simp [hr] at h1
    simp only [hr] at h1 ⊢
    split at h1
    · next hlt =>
      simp only [hlt, ↓reduceIte]
      rw [parseInvLitsAux_acc] at h1 ⊢
      rcases h1' : parseInvLitsAux bs L k1 pos1 [] with _ | ⟨rest1, p1'⟩
      · simp [h1'] at h1
      simp only [h1', Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      rw [ih k2 pos1 rest1 p1' cl2 p2 h1' h2]
      simp
    · cases h1

private theorem parseInvLitsAux_snoc {bs : List UInt8} {L k p0 : Nat} {cl : List UInt32}
    {lit : UInt32}
    (h1 : parseInvLitsAux bs L k p0 [] = some (cl, p0 + 4 * k))
    (h2 : rd32LE bs (p0 + 4 * k) = some (lit, p0 + 4 * k + 4))
    (hlt : (lit >>> 1).toNat < L) :
    parseInvLitsAux bs L (k + 1) p0 [] = some (cl ++ [lit], p0 + 4 * (k + 1)) := by
  have hOne : parseInvLitsAux bs L 1 (p0 + 4 * k) [] = some ([lit], p0 + 4 * (k + 1)) := by
    simp only [parseInvLitsAux, h2, hlt, ↓reduceIte, List.reverse_cons, List.reverse_nil,
      List.nil_append, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  exact parseInvLitsAux_add k 1 p0 cl (p0 + 4 * k) [lit] (p0 + 4 * (k + 1)) h1 hOne

public theorem parseInvLitsAux_getElem {bs : List UInt8} {L : Nat} :
    ∀ k pos cl pEnd,
      parseInvLitsAux bs L k pos [] = some (cl, pEnd) →
      cl.length = k ∧ pEnd = pos + 4 * k ∧
      ∀ j, j < k →
        pos + 4 * j + 4 ≤ bs.length ∧
        rd32Val bs (pos + 4 * j) = cl.getD j 0 ∧
        (cl.getD j 0 >>> 1).toNat < L := by
  intro k
  induction k with
  | zero =>
    intro pos cl pEnd h
    simp only [parseInvLitsAux, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, by omega, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro pos cl pEnd h
    unfold parseInvLitsAux at h
    rcases hr : rd32LE bs pos with _ | ⟨lit, pos1⟩
    · simp [hr] at h
    simp only [hr] at h
    split at h
    · next hlt =>
      have hpos4 : pos + 4 ≤ bs.length ∧ pos1 = pos + 4 ∧ rd32Val bs pos = lit := by
        unfold rd32Val; rw [hr]; unfold rd32LE at hr
        split at hr
        · injection hr with he; injection he with h1 h2; exact ⟨by assumption, h2.symm, rfl⟩
        · cases hr
      rw [parseInvLitsAux_acc] at h
      rcases h1 : parseInvLitsAux bs L k pos1 [] with _ | ⟨rest, p1⟩
      · simp [h1] at h
      simp only [h1, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hLen, hPend, hGet⟩ := ih pos1 rest p1 h1
      refine ⟨by simp [hLen], by omega, fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.getD, List.getElem?_cons_zero, Option.getD_some]
        exact ⟨hpos4.1, hpos4.2.2, hlt⟩
      | succ j =>
        have hG := hGet j (by omega)
        have hEqPos : pos1 + 4 * j = pos + 4 * (j + 1) := by omega
        rw [hEqPos] at hG
        simpa [List.getD, List.getElem?_cons_succ] using hG
    · cases h

private theorem parseInvClausesAux_acc (bs : List UInt8) (L : Nat) :
    ∀ k pos acc,
      parseInvClausesAux bs L k pos acc =
        (parseInvClausesAux bs L k pos []).map fun (cls, p) => (acc.reverse ++ cls, p) := by
  intro k
  induction k with
  | zero => intro pos acc; simp [parseInvClausesAux]
  | succ k ih =>
    intro pos acc
    unfold parseInvClausesAux
    rcases hr : rd32LE bs pos with _ | ⟨len32, pos1⟩
    · simp
    · simp only
      rcases hl : parseInvLitsAux bs L len32.toNat pos1 [] with _ | ⟨cl, pos2⟩
      · simp
      · simp only
        rw [ih pos2 (cl :: acc), ih pos2 [cl]]
        cases parseInvClausesAux bs L k pos2 [] <;> simp [List.append_assoc]

private theorem parseInvClausesAux_add {bs : List UInt8} {L : Nat} :
    ∀ k1 k2 p0 cls1 p1 cls2 p2,
      parseInvClausesAux bs L k1 p0 [] = some (cls1, p1) →
      parseInvClausesAux bs L k2 p1 [] = some (cls2, p2) →
      parseInvClausesAux bs L (k1 + k2) p0 [] = some (cls1 ++ cls2, p2) := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 p0 cls1 p1 cls2 p2 h1 h2
    simp only [parseInvClausesAux, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | succ k1 ih =>
    intro k2 p0 cls1 p1 cls2 p2 h1 h2
    rw [Nat.succ_add]
    unfold parseInvClausesAux at h1 ⊢
    rcases hr : rd32LE bs p0 with _ | ⟨len32, pos1⟩
    · simp [hr] at h1
    simp only [hr] at h1 ⊢
    rcases hl : parseInvLitsAux bs L len32.toNat pos1 [] with _ | ⟨cl, pos2⟩
    · simp [hl] at h1
    simp only [hl] at h1 ⊢
    rw [parseInvClausesAux_acc] at h1 ⊢
    rcases h1' : parseInvClausesAux bs L k1 pos2 [] with _ | ⟨rest1, p1'⟩
    · simp [h1'] at h1
    simp only [h1', Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    rw [ih k2 pos2 rest1 p1' cls2 p2 h1' h2]
    simp

private theorem parseInvClausesAux_snoc {bs : List UInt8} {L k p0 p1 : Nat}
    {cls : List (List UInt32)} {len32 : UInt32} {cl : List UInt32}
    (h1 : parseInvClausesAux bs L k p0 [] = some (cls, p1))
    (hLen : rd32LE bs p1 = some (len32, p1 + 4))
    (hCl : parseInvLitsAux bs L len32.toNat (p1 + 4) [] = some (cl, p1 + 4 + 4 * len32.toNat)) :
    parseInvClausesAux bs L (k + 1) p0 [] = some (cls ++ [cl], p1 + 4 + 4 * len32.toNat) := by
  have hOne : parseInvClausesAux bs L 1 p1 [] = some ([cl], p1 + 4 + 4 * len32.toNat) := by
    simp only [parseInvClausesAux, hLen, hCl, List.reverse_cons, List.reverse_nil, List.nil_append]
  exact parseInvClausesAux_add k 1 p0 cls p1 [cl] (p1 + 4 + 4 * len32.toNat) h1 hOne

public theorem parseInvClausesAux_cons_inv {bs : List UInt8} {L k pos pEnd : Nat}
    {cls : List (List UInt32)}
    (h : parseInvClausesAux bs L (k + 1) pos [] = some (cls, pEnd)) :
    ∃ (len32 : UInt32) (cl : List UInt32) (rest : List (List UInt32)),
      cls = cl :: rest ∧
      pos + 4 + 4 * len32.toNat ≤ bs.length ∧
      rd32Val bs pos = len32 ∧
      cl.length = len32.toNat ∧
      parseInvLitsAux bs L len32.toNat (pos + 4) [] = some (cl, pos + 4 + 4 * len32.toNat) ∧
      parseInvClausesAux bs L k (pos + 4 + 4 * len32.toNat) [] = some (rest, pEnd) := by
  unfold parseInvClausesAux at h
  rcases hr : rd32LE bs pos with _ | ⟨len32, pos1⟩
  · simp [hr] at h
  simp only [hr] at h
  have hpos1 : pos + 4 ≤ bs.length ∧ pos1 = pos + 4 ∧ rd32Val bs pos = len32 := by
    unfold rd32Val; rw [hr]; unfold rd32LE at hr
    split at hr
    · injection hr with he; injection he with h1 h2; exact ⟨by assumption, h2.symm, rfl⟩
    · cases hr
  obtain ⟨hP4Le, rfl, hValPos⟩ := hpos1
  rcases hl : parseInvLitsAux bs L len32.toNat (pos + 4) [] with _ | ⟨cl, pos2⟩
  · simp [hl] at h
  simp only [hl] at h
  obtain ⟨hClL, hPos2, hGet⟩ := parseInvLitsAux_getElem len32.toNat (pos + 4) cl pos2 hl
  subst hPos2
  rw [parseInvClausesAux_acc] at h
  rcases hrest : parseInvClausesAux bs L k (pos + 4 + 4 * len32.toNat) [] with _ | ⟨rest, pE⟩
  · simp [hrest] at h
  simp only [hrest, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have hBound : pos + 4 + 4 * len32.toNat ≤ bs.length := by
    cases hL0 : len32.toNat with
    | zero => omega
    | succ m =>
      have := (hGet m (by omega)).1
      omega
  exact ⟨len32, cl, rest, rfl, hBound, hValPos, hClL, hl, hrest⟩

public theorem parseInvClausesAux_length {bs : List UInt8} {L : Nat} :
    ∀ k pos cls pEnd,
      parseInvClausesAux bs L k pos [] = some (cls, pEnd) →
      cls.length = k := by
  intro k
  induction k with
  | zero =>
    intro pos cls pEnd h
    simp only [parseInvClausesAux, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | succ k ih =>
    intro pos cls pEnd h
    obtain ⟨_, _, rest, rfl, _, _, _, _, hrest⟩ := parseInvClausesAux_cons_inv h
    simp [ih _ _ _ hrest]

private theorem totalLitsList_append (xs ys : List (List UInt32)) :
    IndInv.totalLitsList (xs ++ ys) = IndInv.totalLitsList xs + IndInv.totalLitsList ys := by
  induction xs with
  | nil => simp [IndInv.totalLitsList]
  | cons x xs ih => simp [IndInv.totalLitsList, ih]; omega

private theorem rd32List4_eq {bs : List UInt8} (h16 : 16 ≤ bs.length) :
    rd32List bs 4 0 #[] =
      some (#[rd32Val bs 0, rd32Val bs 4, rd32Val bs 8, rd32Val bs 12], 16) := by
  simp only [rd32List, rd32LE_of_le (by omega : 0 + 4 ≤ bs.length),
    rd32LE_of_le (by omega : 4 + 4 ≤ bs.length),
    rd32LE_of_le (by omega : 8 + 4 ≤ bs.length),
    rd32LE_of_le (by omega : 12 + 4 ≤ bs.length)]
  rfl

/-! ## 2. `ii_scan_clause_wp` -/

private theorem ii_scan_clause_byte (invBs : List UInt8) {lrst : Array LatchReset}
    {L : Nat} {pos : BitVec 64} {j : BitVec 32}
    (hLrst : lrst.size = L)
    (hOff : (pos + 4#64 * BitVec.setWidth 64 j).toNat = pos.toNat + 4 * j.toNat)
    (hVLt : (rd32Val invBs (pos.toNat + 4 * j.toNat) >>> 1).toNat < L) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop
        ((rd32Val invBs (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec >>> 1).toNat
        (wcRstBytes lrst)))) =
      BitVec.ofNat 8 (wcRstByte (lrst[(rd32Val invBs (pos.toNat + 4 * j.toNat) >>> 1).toNat]'(
        hLrst ▸ hVLt))).toNat := by
  have hVIdx : ((rd32Val invBs (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec >>> 1).toNat =
      (rd32Val invBs (pos.toNat + 4 * j.toNat) >>> 1).toNat := by rw [hOff]; rfl
  have hVByteLt : (rd32Val invBs (pos.toNat + 4 * j.toNat) >>> 1).toNat <
      (wcRstBytes lrst).length := by
    rw [wcRstBytes_length, hLrst]; exact hVLt
  rw [hVIdx, ofInt8_ofBytes_take1 _ _ hVByteLt]
  simp [wcRstBytes]

private theorem ii_scan_clause_litSat {lrst : Array LatchReset} {lit : UInt32}
    (hLitLt : (lit >>> 1).toNat < lrst.size)
    (hNow : ((wcRstByte (lrst[(lit >>> 1).toNat]'hLitLt)).toNat = 0 ∧
        (lit.toBitVec &&& 1#32) = 1#32) ∨
      ((wcRstByte (lrst[(lit >>> 1).toNat]'hLitLt)).toNat = 1 ∧
        (lit.toBitVec &&& 1#32) = 0#32)) :
    litSatInit lrst lit = true := by
  simp only [litSatInit, AigGrind.aig_array_getD_eq_getElem hLitLt, AigGrind.u32_and1_bne0]
  cases hR : lrst[(lit >>> 1).toNat]'hLitLt <;> simp [wcRstByte] at hNow ⊢ <;> c0_grind

/-- FrameCalc V2 WP soundness for `ii_scan_clause`. -/
public theorem ii_scan_clause_wp (Γ : Env) (hRd : Γ.Has "ii_rd32" iiRd32Spec) :
    ∀ xs m Q X, iiScanClauseSpec xs m Q X → Func.wp Γ ii_scan_clause_body xs m Q X := by
  rintro ⟨cx, pos, len, ⟨⟩⟩ m Q X ⟨s, invBs, lrst, R, hInvLen, hInvFit, hPosLen, hLrst, hm, hQ⟩
  have hLrFit : (wcRstBytes lrst).length ≤ 2 ^ 64 := by
    have := s.L.isLt; simp only [wcRstBytes_length]; omega
  have hm0 := hm
  simp only [wcCtxMem_eq_At] at hm0
  rw [bytesMem_eq_bytes s.lrst _ hLrFit] at hm0
  clear hm
  have hFailF : Q (false, ()) m := hQ false (fun h => by cases h)
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32) (sat : Bool)
      at mL
      ghost (clPref : List UInt32)
      inv
        (hMeq : mL = m)
        (hJ : j.toNat ≤ len.toNat)
        (hClLen : clPref.length = j.toNat)
        (hParse : parseInvLitsAux invBs s.L.toNat j.toNat pos.toNat [] =
          some (clPref, pos.toNat + 4 * j.toNat))
        (hSat : sat = true → clauseSatInit lrst clPref = true)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.wit_ptr invBs ⋆
        bytes s.lrst (wcRstBytes lrst) ⋆ R)
      decreasing (len.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨[], rfl, Nat.zero_le _, rfl, by simp [parseInvLitsAux], (fun h => by cases h), hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hjLt : j.toNat < len.toNat := ‹_›
          have hOff : (pos + 4#64 * BitVec.setWidth 64 j).toNat = pos.toNat + 4 * j.toNat := by
            wnf_omega
          have hJAdd : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt hjLt
          sym =>
            fsteps_nogrp
            fcall hRd
            fsteps_nogrp
            · ftactic =>
                rw [hMeq]; exact hFailF
            · tactic =>
                have hVLt : (rd32Val invBs (pos.toNat + 4 * j.toNat) >>> 1).toNat < s.L.toNat := by
                  c0_grind
                have hVByteLt : ((rd32Val invBs
                    (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec >>> 1).toNat <
                    (wcRstBytes lrst).length := by
                  rw [wcRstBytes_length, hLrst, hOff]; exact hVLt
                have hByte := ii_scan_clause_byte invBs hLrst hOff hVLt
                have hParse1 : parseInvLitsAux invBs s.L.toNat (j + 1).toNat pos.toNat [] =
                    some (clPref ++ [rd32Val invBs (pos.toNat + 4 * j.toNat)],
                      pos.toNat + 4 * (j + 1).toNat) := by
                  rw [hJAdd]
                  exact parseInvLitsAux_snoc hParse (rd32LE_of_le (by omega)) hVLt
                have hLitSat := ii_scan_clause_litSat (hLrst ▸ hVLt)
                sym =>
                  fsteps
                  all_goals
                    ftactic =>
                      refine ⟨clPref ++ [rd32Val invBs (pos.toNat + 4 * j.toNat)],
                        ⟨hMeq, by rw [hJAdd]; omega, by rw [hJAdd]; simp [hClLen], hParse1,
                          fun hs => ?_, hm⟩,
                        by rw [hJAdd]; omega⟩
                      simp only [clauseSatInit, List.any_append, List.any_cons, List.any_nil,
                        Bool.or_false, Bool.or_eq_true] at hSat ⊢
                      c0_grind
      · ftactic =>
          have hJEq : j.toNat = len.toNat := by omega
          rw [hJEq] at hClLen hParse
          rw [hMeq]
          exact hQ sat (fun hs => ⟨clPref, hParse, hClLen, hSat hs⟩)

/-! ## 3. `ii_scan_inv_wp` -/

/-- FrameCalc V2 WP soundness for `ii_scan_inv`. -/
public theorem ii_scan_inv_wp (Γ : Env) (hRd : Γ.Has "ii_rd32" iiRd32Spec)
    (hClause : Γ.Has "ii_scan_clause" iiScanClauseSpec) :
    ∀ xs m Q X, iiScanInvSpec xs m Q X → Func.wp Γ ii_scan_inv_body xs m Q X := by
  rintro ⟨cx, nCl, ⟨⟩⟩ m Q X ⟨s, invBs, lrst, R, hInvLen, hGe16, hInvFit, hLrst, hm, hQ⟩
  have hm0 := hm
  simp only [wcCtxMem_eq_At] at hm0
  clear hm
  sym =>
    fsteps_nogrp
    floop (pos : BitVec 64) (tot : BitVec 64) (r : BitVec 32)
      at mL
      ghost (clsPref : List (List UInt32))
      inv
        (hMeq : mL = m)
        (hR : r.toNat ≤ nCl.toNat)
        (hPosLe : pos.toNat ≤ invBs.length)
        (hPosGe : 16 ≤ pos.toNat)
        (hTotBound : 4 * tot.toNat ≤ pos.toNat - 16)
        (hClsLen : clsPref.length = r.toNat)
        (hTotEq : tot.toNat = IndInv.totalLitsList clsPref)
        (hParse : parseInvClausesAux invBs s.L.toNat r.toNat 16 [] = some (clsPref, pos.toNat))
        (hAllSat : clsPref.all (clauseSatInit lrst) = true)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.wit_ptr invBs ⋆
        bytesMem s.lrst (wcRstBytes lrst) ⋆ R)
      decreasing (nCl.toNat - r.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨[], rfl, Nat.zero_le _, by simp [hGe16], by simp, by simp, rfl, rfl,
          by simp [parseInvClausesAux], rfl, hm0⟩
    · fsteps_nogrp
      · ftactic =>
          rw [hMeq]; exact hQ false 0#64 (fun h => by cases h)
      · tactic =>
          have hrLt : r.toNat < nCl.toNat := ‹_›
          have hPos4 : pos.toNat + 4 ≤ invBs.length := by c0_grind
          have hP4 : (pos + 4).toNat = pos.toNat + 4 := by wnf_omega
          sym =>
            fcall hRd
            fsteps_nogrp
            · ftactic =>
                rw [hMeq]; exact hQ false 0#64 (fun h => by cases h)
            · tactic =>
                let len32 := rd32Val invBs pos.toNat
                have hFits : pos.toNat + 4 + 4 * len32.toNat ≤ invBs.length := by
                  dsimp only [len32]; c0_grind
                rw [← wcCtxMem_eq_At] at hm
                sym =>
                  fcall hClause
                  rename_i okCl hClOk
                  fsteps_nogrp
                  · ftactic =>
                      have hRAdd : (r + 1).toNat = r.toNat + 1 := by wnf_omega
                      have hPNext : (pos + 4 + 4 * BitVec.setWidth 64 len32.toBitVec).toNat =
                          pos.toNat + 4 + 4 * len32.toNat := by dsimp only [len32]; c0_grind
                      have hTotNext : (tot + BitVec.setWidth 64 len32.toBitVec).toNat =
                          tot.toNat + len32.toNat := by dsimp only [len32]; c0_grind
                      obtain ⟨cl, hClParse, hClLen, hClSat⟩ := hClOk ‹okCl = true›
                      rw [hP4] at hClParse
                      rw [UInt32.toNat_toBitVec] at hClParse hClLen
                      have hParse1 : parseInvClausesAux invBs s.L.toNat (r + 1).toNat 16 [] =
                          some (clsPref ++ [cl],
                            (pos + 4 + 4 * BitVec.setWidth 64 len32.toBitVec).toNat) := by
                        rw [hRAdd, hPNext]
                        exact parseInvClausesAux_snoc hParse (rd32LE_of_le hPos4) hClParse
                      rw [wcCtxMem_eq_At] at hm
                      refine ⟨clsPref ++ [cl], ⟨hMeq, by rw [hRAdd]; omega,
                        by rw [hPNext]; omega, by rw [hPNext]; omega,
                        by rw [hPNext, hTotNext]; omega,
                        by rw [hRAdd]; simp [hClsLen],
                        by rw [hTotNext, totalLitsList_append, hTotEq]
                           simp [IndInv.totalLitsList, hClLen, len32],
                        hParse1, by simp [hAllSat, hClSat], hm⟩, by rw [hRAdd]; omega⟩
                  · ftactic =>
                      rw [hMeq]; exact hQ false 0#64 (fun h => by cases h)
      · ftactic =>
          rw [hMeq]; exact hQ false 0#64 (fun h => by cases h)
      · ftactic =>
          have hREq : r.toNat = nCl.toNat := by omega
          have hPosEq : pos.toNat = invBs.length := by
            have hEq : pos = s.wit_len := ‹_›
            rw [hEq, hInvLen]
          rw [hREq] at hClsLen hParse
          rw [hPosEq] at hParse
          rw [hMeq]
          exact hQ true tot (fun _ => ⟨clsPref, hParse, hClsLen, hTotEq, hAllSat⟩)

/-! ## 4. `ii_setup_wp` -/

private theorem ii_tail_eq {s : WcCtxState} (hPtrs : WcArenaPtrs s) :
    s.state + ((BitVec.setWidth 64 s.L + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) = iiTail s := by
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, _⟩
  have hL : s.L.toNat < 2 ^ 32 := s.L.isLt
  have hAl : ((BitVec.setWidth 64 s.L + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat s.L.toNat) := by
    rw [show BitVec.setWidth 64 s.L = BitVec.ofNat 64 s.L.toNat by
      apply BitVec.eq_of_toNat_eq; simp]
    exact bv64_align8_eq (by omega)
  rw [hAl, hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt]
  simp only [iiTail, wcArenaTail, wcNeedBytes, ptr_add_ofNat_assoc]

private theorem ii_tail_toNat {s : WcCtxState} (hPtrs : WcArenaPtrs s)
    (hNw : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64) :
    (iiTail s).toNat = s.work_ptr.toNat + wcNeedBytes s := by
  have hNeed := hPtrs.2.2.2.2.2.2.2
  unfold iiTail wcArenaTail
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := wcNeedBytes s) (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem ii_carve_unpack {T : BitVec 64} {n nG nO : Nat}
    (hLe : 40 + (20 + 8 * nG + 8 * nO) ≤ n) (hn : n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region T n ⋆ R) m) :
    ∃ (u0 u1 : BitVec 64) (w0 w1 w2 w3 w4 w5 h0 h1 h2 h3 h4 : BitVec 32)
      (gJ oJ : List (BitVec 32)),
      gJ.length = 2 * nG ∧ oJ.length = 2 * nO ∧
      (array64 T [u0, u1] ⋆ array (t := i32) (T + 16) [w0, w1, w2, w3, w4, w5] ⋆
        array (t := i32) (T + 40) [h0, h1, h2, h3, h4] ⋆
        array (t := i32) (T + 40 + 20) gJ ⋆
        array (t := i32) (T + 40 + 20 + BitVec.ofNat 64 (8 * nG)) oJ ⋆
        region (T + 40 + 20 + BitVec.ofNat 64 (8 * nG) + BitVec.ofNat 64 (8 * nO))
          (n - (40 + (20 + 8 * nG + 8 * nO))) ⋆ R) m := by
  obtain ⟨u, hlu, hm0'⟩ := RegionBytes.region_carve_array64_frame (cnt := 2) (by omega) hn hm
  obtain ⟨w, hlw, hm1'⟩ :=
    RegionBytes.region_carve_array32_frame (cnt := 6) (by omega) (by omega) hm0'
  obtain ⟨hdr, hl2, hm2'⟩ :=
    RegionBytes.region_carve_array32_frame (cnt := 5) (by omega) (by omega) hm1'
  obtain ⟨gJ, hl3, hm3'⟩ :=
    RegionBytes.region_carve_array32_frame (cnt := 2 * nG) (by omega) (by omega) hm2'
  obtain ⟨oJ, hl4, hm4'⟩ :=
    RegionBytes.region_carve_array32_frame (cnt := 2 * nO) (by omega) (by omega) hm3'
  rw [show 4 * (2 * nG) = 8 * nG by omega, show 4 * (2 * nO) = 8 * nO by omega,
    show n - 8 * 2 - 4 * 6 - 4 * 5 - 8 * nG - 8 * nO = n - (40 + (20 + 8 * nG + 8 * nO)) by omega,
    show T + 16#64 + 24#64 = T + 40#64 by rw [BitVec.add_assoc]; rfl] at hm4'
  rcases u with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at hlu
  rcases w with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlw
  rcases hdr with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | _⟩⟩⟩⟩⟩ <;> simp at hl2
  exact ⟨u0, u1, w0, w1, w2, w3, w4, w5, h0, h1, h2, h3, h4, gJ, oJ, hl3, hl4,
    by framecalc using hm4'⟩

private theorem ii_setup_post {s : WcCtxState} {invBs : List UInt8} {lrst : Array LatchReset}
    {T : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {prop nCl : UInt32} {nLits : BitVec 64} {cls : List (List UInt32)}
    {gJ oJ : List (BitVec 32)}
    (hT : T = iiTail s) (hPtrs : WcArenaPtrs s)
    (hNw : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hGe16 : 16 ≤ invBs.length)
    (hMag : rd32Val invBs 0 = indInvMagic) (hVer : rd32Val invBs 4 = indInvVersion)
    (hPropEq : rd32Val invBs 8 = prop) (hNclEq : rd32Val invBs 12 = nCl)
    (hPropLt : prop.toNat < s.n_bad.toNat)
    (hClParse : parseInvClausesAux invBs s.L.toNat nCl.toNat 16 [] = some (cls, invBs.length))
    (hClsLen : cls.length = nCl.toNat) (hTotEq : nLits.toNat = IndInv.totalLitsList cls)
    (hAllSat : cls.all (clauseSatInit lrst) = true)
    (hNoLe : 1 + nCl.toNat ≤ 1048576) (hNLitsLt : nLits.toNat < 67108864)
    (hNodesLt : s.I.toNat + s.L.toNat + 1 +
      (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat) < 67108864)
    (hFitN : 40 + (20 + 8 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat) +
      8 * (1 + nCl.toNat)) ≤ s.work_cap.toNat - wcNeedBytes s)
    (hl3 : gJ.length = 2 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat))
    (hl4 : oJ.length = 2 * (1 + nCl.toNat))
    (hm : (array64 T [T + 40#64 + 20#64,
        T + 40#64 + 20#64 + 8#64 * (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64 +
          BitVec.setWidth 64 nCl.toBitVec + 2#64 * nLits)] ⋆
      (array (t := i32) (T + 16) [prop.toBitVec, nCl.toBitVec, BitVec.setWidth 32 nLits,
        BitVec.setWidth 32 (BitVec.setWidth 64 s.I + BitVec.setWidth 64 s.L),
        BitVec.setWidth 32 (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64 +
          BitVec.setWidth 64 nCl.toBitVec + 2#64 * nLits),
        BitVec.setWidth 32 (1#64 + BitVec.setWidth 64 nCl.toBitVec)] ⋆
      (array (t := i32) (T + 40) [843269443#32, 2#32,
        BitVec.setWidth 32 (BitVec.setWidth 64 s.I + BitVec.setWidth 64 s.L),
        BitVec.setWidth 32 (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64 +
          BitVec.setWidth 64 nCl.toBitVec + 2#64 * nLits),
        BitVec.setWidth 32 (1#64 + BitVec.setWidth 64 nCl.toBitVec)] ⋆
      (array (t := i32) (T + 40 + 20) gJ ⋆
      (array (t := i32) (T + 40 + 20 +
        BitVec.ofNat 64 (8 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat))) oJ ⋆
      (region (T + 40 + 20 +
          BitVec.ofNat 64 (8 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat)) +
          BitVec.ofNat 64 (8 * (1 + nCl.toNat)))
        (s.work_cap.toNat - wcNeedBytes s -
          (40 + (20 + 8 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat) +
            8 * (1 + nCl.toNat)))) ⋆
      (Eq ((toWcCtx s).At s.work_ptr) ⋆ bytesMem s.wit_ptr invBs ⋆
        bytesMem s.lrst (wcRstBytes lrst) ⋆ R))))))) m) :
    T = iiTail s ∧
      ∃ (ci : IndInv) (ix : IndInvCtxState) (gJ oJ : List (BitVec 32)),
        parseIndInv invBs s.L.toNat = some ci ∧
        ci.prop < s.n_bad.toNat ∧
        ci.clauses.all (clauseSatInit lrst) = true ∧
        ix.prop.toNat = ci.prop ∧
        ix.n_clauses.toNat = ci.clauses.length ∧
        ix.n_lits.toNat = ci.totalLits ∧
        ix.n_pi.toNat = s.I.toNat + s.L.toNat ∧
        ix.n_gates.toNat = s.A.toNat + s.C.toNat + 1 + ci.clauses.length + 2 * ci.totalLits ∧
        ix.n_out.toNat = 1 + ci.clauses.length ∧
        ix.n_out.toNat ≤ cecMaxOut ∧
        ix.n_pi.toNat + 1 + ix.n_gates.toNat < cecMaxNodes ∧
        IndInvTailPtrs s ix ∧
        gJ.length = 2 * ix.n_gates.toNat ∧
        oJ.length = 2 * ix.n_out.toNat ∧
        (Eq ((toWcCtx s).At s.work_ptr) ⋆ bytesMem s.wit_ptr invBs ⋆
          bytesMem s.lrst (wcRstBytes lrst) ⋆
          indInvCtxMem (iiTail s) ix ⋆
          array (t := i32) (ix.gate0 - 20#64)
            (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
          array (t := i32) ix.gate0 gJ ⋆ array (t := i32) ix.out0 oJ ⋆
          region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (iiRestBytes s ix) ⋆
          R) m := by
  subst hT
  have hTN := ii_tail_toNat hPtrs hNw
  have hNeed := hPtrs.2.2.2.2.2.2.2
  have hParse : parseIndInv invBs s.L.toNat = some { prop := prop.toNat, clauses := cls } := by
    unfold parseIndInv
    rw [rd32List4_eq hGe16]
    have h0 : (#[rd32Val invBs 0, rd32Val invBs 4, rd32Val invBs 8, rd32Val invBs 12]).getD 0 0 =
        indInvMagic := hMag
    have h1 : (#[rd32Val invBs 0, rd32Val invBs 4, rd32Val invBs 8, rd32Val invBs 12]).getD 1 0 =
        indInvVersion := hVer
    have h2 : (#[rd32Val invBs 0, rd32Val invBs 4, rd32Val invBs 8, rd32Val invBs 12]).getD 2 0 =
        prop := hPropEq
    have h3 : (#[rd32Val invBs 0, rd32Val invBs 4, rd32Val invBs 8, rd32Val invBs 12]).getD 3 0 =
        nCl := hNclEq
    simp only [h0, h1, h2, h3, beq_self_eq_true, Bool.and_self, ↓reduceIte, hClParse]
  let nG64 : BitVec 64 := BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64 +
    BitVec.setWidth 64 nCl.toBitVec + 2#64 * nLits
  have hNG64 : nG64.toNat = s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat := by
    dsimp only [nG64]; wnf_omega
  have h8G : 8#64 * nG64 =
      BitVec.ofNat 64 (8 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat)) := by
    c0_grind
  have hNpi32 : (BitVec.setWidth 32 (BitVec.setWidth 64 s.I + BitVec.setWidth 64 s.L)).toNat =
      s.I.toNat + s.L.toNat := by wnf_omega
  have hNG32 : (BitVec.setWidth 32 nG64).toNat =
      s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat := by c0_grind
  have hNo32 : (BitVec.setWidth 32 (1#64 + BitVec.setWidth 64 nCl.toBitVec)).toNat =
      1 + nCl.toNat := by wnf_omega
  have hNL32 : (BitVec.setWidth 32 nLits).toNat = nLits.toNat := by c0_grind
  let ix : IndInvCtxState :=
    { gate0 := iiTail s + 40#64 + 20#64
    , out0 := iiTail s + 40#64 + 20#64 + 8#64 * nG64
    , prop := prop.toBitVec
    , n_clauses := nCl.toBitVec
    , n_lits := BitVec.setWidth 32 nLits
    , n_pi := BitVec.setWidth 32 (BitVec.setWidth 64 s.I + BitVec.setWidth 64 s.L)
    , n_gates := BitVec.setWidth 32 nG64
    , n_out := BitVec.setWidth 32 (1#64 + BitVec.setWidth 64 nCl.toBitVec) }
  have hOutN : ix.out0.toNat = s.work_ptr.toNat + wcNeedBytes s + 40 + 20 +
      8 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat) := by
    dsimp only [ix]; c0_grind
  refine ⟨rfl, { prop := prop.toNat, clauses := cls }, ix, gJ, oJ, hParse, hPropLt, hAllSat,
    rfl, by dsimp [ix]; exact hClsLen.symm, by dsimp [ix, IndInv.totalLits]; omega, hNpi32,
    by dsimp [ix, IndInv.totalLits]; omega, by dsimp [ix]; omega,
    by dsimp [ix, cecMaxOut]; omega, by dsimp [ix, cecMaxNodes]; omega, ?_,
    by dsimp [ix]; rw [hNG32]; exact hl3, by dsimp [ix]; rw [hNo32]; exact hl4, ?_⟩
  · refine ⟨by dsimp [ix, indInvCtxBytesNat]; rw [BitVec.add_assoc]; rfl,
      by dsimp [ix]; rw [h8G, hNG32],
      by dsimp [ix, indInvCtxBytesNat]; rw [hNG32, hNo32, hTN]; omega⟩
  · have hRest : iiRestBytes s ix = s.work_cap.toNat - wcNeedBytes s -
        (40 + (20 + 8 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat) +
          8 * (1 + nCl.toNat))) := by
      unfold iiRestBytes; rw [hOutN]; dsimp [ix]; rw [hNo32]; omega
    have hHdr : iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat =
        [843269443#32, 2#32, ix.n_pi, ix.n_gates, ix.n_out] := by
      simp only [iiHdrWords, wcCec2HdrWords, List.cons.injEq, and_true, true_and]
      refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
    rw [hRest, hHdr, show ix.gate0 - 20#64 = iiTail s + 40#64 from BitVec.add_sub_cancel _ _,
      show ix.out0 = iiTail s + 40#64 + 20#64 +
        BitVec.ofNat 64 (8 * (s.A.toNat + s.C.toNat + 1 + nCl.toNat + 2 * nLits.toNat)) by
        dsimp [ix]; rw [h8G],
      show ix.n_out.toNat = 1 + nCl.toNat from hNo32]
    unfold indInvCtxMem
    dsimp only [IndInvCtxState.u64s, IndInvCtxState.u32s, ix, nG64] at hm ⊢
    framecalc using hm

/-- FrameCalc V2 WP soundness for `ii_setup`. -/
public theorem ii_setup_wp (Γ : Env) (hRd : Γ.Has "ii_rd32" iiRd32Spec)
    (hScan : Γ.Has "ii_scan_inv" iiScanInvSpec) :
    ∀ xs m Q X, iiSetupSpec xs m Q X → Func.wp Γ ii_setup_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, invBs, lrst, R, hCx, hPtrs, hNw, hMBd, hMSum, hInvLen, hInvFit,
    hLrst, hm, hQ⟩
  subst hCx
  have hRej : ∀ m', (wcCtxMem s.work_ptr s ⋆ bytesMem s.wit_ptr invBs ⋆
      bytesMem s.lrst (wcRstBytes lrst) ⋆
      region (iiTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (fun _ => hm') (fun h => absurd rfl h)
  have hm0 := hm
  simp only [wcCtxMem_eq_At] at hm0
  clear hm
  have hFailM : Q (0#64, ()) m :=
    hRej m (by rw [wcCtxMem_eq_At]; exact hm0)
  sym =>
    fsteps_nogrp
    · ftactic => exact hFailM
    · tactic =>
        have hGe16 : 16 ≤ invBs.length := by c0_grind
        sym =>
          fcall hRd
          fcall hRd
          fcall hRd
          fcall hRd
          fsteps_nogrp
          all_goals
            try (ftactic => exact hFailM)
          tactic =>
            have hMag : rd32Val invBs 0 = indInvMagic := by c0_grind [indInvMagic]
            have hVer : rd32Val invBs 4 = indInvVersion := by c0_grind [indInvVersion]
            have hPropLt : (rd32Val invBs 8).toNat < s.n_bad.toNat := by c0_grind
            apply wp_call_of_spec; apply hScan
            dsimp only [vals, Arg.val]
            refine ⟨s, invBs, lrst, region (iiTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R,
              hInvLen, hGe16, hInvFit, hLrst, by rw [wcCtxMem_eq_At]; framecalc using hm0, ?_⟩
            intro okS nLits hScanOk
            cases okS
            · sym =>
                fsteps_nogrp
                ftactic => exact hFailM
            · obtain ⟨cls, hClParse, hClsLen, hTotEq, hAllSat⟩ := hScanOk rfl
              sym =>
                fsteps_nogrp
                all_goals
                  try (ftactic => exact hFailM)
                tactic =>
                  have hNoLe : 1 + (rd32Val invBs 12).toNat ≤ 1048576 := by c0_grind
                  have hNLitsLt : nLits.toNat < 67108864 := by c0_grind
                  have hNodesLt : s.I.toNat + s.L.toNat + 1 +
                      (s.A.toNat + s.C.toNat + 1 + (rd32Val invBs 12).toNat +
                        2 * nLits.toNat) < 67108864 := by wnf_omega
                  have hT := ii_tail_eq hPtrs
                  have hNeed := hPtrs.2.2.2.2.2.2.2
                  have hTn : (s.state.toNat +
                      (s.L.toNat + 7 - (s.L.toNat + 7) % 8)) % 2 ^ 64 =
                      s.work_ptr.toNat + wcNeedBytes s := by
                    have h := congrArg BitVec.toNat hT
                    rw [ii_tail_toNat hPtrs hNw] at h; wnf at h; exact h
                  have hFitN : 40 + (20 + 8 * (s.A.toNat + s.C.toNat + 1 +
                      (rd32Val invBs 12).toNat + 2 * nLits.toNat) +
                      8 * (1 + (rd32Val invBs 12).toNat)) ≤
                      s.work_cap.toNat - wcNeedBytes s := by
                    have hFit := hc; wnf at hFit; rw [hTn] at hFit; omega
                  have hm1 : (region (iiTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆
                      (Eq ((toWcCtx s).At s.work_ptr) ⋆ bytesMem s.wit_ptr invBs ⋆
                        bytesMem s.lrst (wcRstBytes lrst) ⋆ R)) m := by
                    framecalc using hm0
                  obtain ⟨u0, u1, w0, w1, w2, w3, w4, w5, h0, h1, h2, h3, h4, gJ, oJ,
                    hl3, hl4, hmC⟩ := ii_carve_unpack hFitN (by omega) hm1
                  have hTnz : iiTail s ≠ 0#64 := by
                    have := ii_tail_toNat hPtrs hNw; c0_grind [wcNeedBytes, wcCtxBytesNat]
                  rw [← hT] at hmC
                  clear hm0 hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hQ _ _ (fun h => absurd (hT.symm.trans h) hTnz) (fun _ => ?_)
                      simp only [wcCtxMem_eq_At]
                      exact ii_setup_post hT hPtrs hNw hGe16 hMag hVer rfl rfl
                        hPropLt hClParse hClsLen hTotEq hAllSat hNoLe hNLitsLt hNodesLt
                        hFitN hl3 hl4 (by framecalc)

end LeanQbe.T.Examples.Cec.IndInv.Proofs
