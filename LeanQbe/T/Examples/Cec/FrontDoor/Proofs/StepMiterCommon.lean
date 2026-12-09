/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure Helpers for `StepMiterA..D` & `StepMiter` (`Proofs/StepMiterCommon.lean`)

Holds the pure alignment, `RMAP1` parser, latch-pair, and CEC2 encoding lemmas shared across
`StepMiterA`, `StepMiterB`, `StepMiterC`, `StepMiterD`, and `StepMiter` so the four step-miter
WP slices elaborate in parallel (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem align8_bv64_mask (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFF8#64) = (x >>> 3) <<< 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hmask : ∀ k < 64, (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).getLsbD k = decide (3 ≤ k) := by
    decide
  rw [hmask i hi]
  by_cases h3 : i < 3
  · have hd : decide (3 ≤ i) = false := decide_eq_false (by omega)
    simp [hd, h3]
  · have hge : 3 ≤ i := by omega
    have hd : decide (3 ≤ i) = true := decide_eq_true hge
    have hlt : ¬ i < 3 := by omega
    have hi3 : 3 + (i - 3) = i := by omega
    simp [hd, hlt, hi, hi3]

public theorem align8_bv64 (k : Nat) (hk : k + 7 < 2 ^ 64) :
    (BitVec.ofNat 64 k + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (align8Nat k) := by
  rw [align8_bv64_mask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
    Nat.mod_eq_of_lt hk]
  have hDiv : (k + 7) >>> 3 = (k + 7) / 8 := Nat.shiftRight_eq_div_pow _ 3
  have hMul : ((k + 7) / 8) <<< 3 = ((k + 7) / 8) * 8 := by
    rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 by decide]
  rw [hDiv, hMul]
  have hLt : ((k + 7) / 8) * 8 < 2 ^ 64 := by omega
  have hLt2 : align8Nat k < 2 ^ 64 := by unfold align8Nat; omega
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hLt2]
  unfold align8Nat; rfl

public theorem align8Nat_le (n : Nat) : n ≤ align8Nat n := by
  unfold align8Nat; omega

public theorem align8Nat_le_add7 (n : Nat) : align8Nat n ≤ n + 7 := by
  unfold align8Nat; omega

public theorem fdRd32At_drop_zero (bs : List UInt8) (pos : Nat) (h : pos + 4 ≤ bs.length) :
    rd32LE bs pos = some (fdRd32At (bs.drop pos) 0, pos + 4) := by
  simp only [rd32LE, h, ↓reduceDIte, fdRd32At, Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp; omega : 0 < (bs.drop pos).length),
    List.getElem?_eq_getElem (by simp; omega : 1 < (bs.drop pos).length),
    List.getElem?_eq_getElem (by simp; omega : 2 < (bs.drop pos).length),
    List.getElem?_eq_getElem (by simp; omega : 3 < (bs.drop pos).length),
    Option.getD_some, List.getElem_drop, Nat.add_zero]


public theorem fdRd32At_take4 (bs : List UInt8) :
    fdRd32At (bs.take 4) 0 = fdRd32At bs 0 := by
  simp only [fdRd32At, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp


public theorem fd_rd32LE_pos {bs : List UInt8} {pos pos' : Nat} {v : UInt32}
    (h : rd32LE bs pos = some (v, pos')) : pos' = pos + 4 := by
  simp only [rd32LE] at h
  split at h <;> simp_all

private theorem rd32List4_pos {bs : List UInt8} {k pos pos1 : Nat} {acc res : Array UInt32}
    (h : rd32List bs k pos acc = some (res, pos1)) :
    res.size = acc.size + k ∧ pos1 = pos + 4 * k := by
  induction k generalizing pos acc with
  | zero =>
    unfold rd32List at h
    cases h
    exact ⟨rfl, by omega⟩
  | succ k ih =>
    unfold rd32List at h
    cases hrd : rd32LE bs pos with
    | none => simp [hrd] at h
    | some p =>
      rcases p with ⟨v, p'⟩
      have hp' := fd_rd32LE_pos hrd
      simp only [hrd] at h
      have ih' := ih h
      refine ⟨by have := ih'.1; simp [Array.size_push] at this; omega, by omega⟩

public theorem parseRMapEntriesAux_props {bs : List UInt8} {L0 k pos posEnd : Nat}
    {acc entries : Array RMapEntry}
    (h : parseRMapEntriesAux bs L0 k pos acc = some (entries, posEnd)) :
    entries.size = acc.size + k ∧
    posEnd = pos + 4 * k ∧
    ∀ t (ht : t < acc.size), entries.getD t .free = acc[t] := by
  induction k generalizing pos acc with
  | zero =>
    unfold parseRMapEntriesAux at h
    cases h
    exact ⟨rfl, by omega, fun t ht => by unfold Array.getD; simp [ht]⟩
  | succ k ih =>
    unfold parseRMapEntriesAux at h
    cases hrd : rd32LE bs pos with
    | none => simp [hrd] at h
    | some p =>
      rcases p with ⟨w, pos'⟩
      have hp' := fd_rd32LE_pos hrd
      simp only [hrd] at h
      split at h
      · have ih' := ih h
        have hSz : entries.size = acc.size + 1 + k := by
          have := ih'.1; simp [Array.size_push] at this; omega
        refine ⟨by omega, by omega, fun t ht => ?_⟩
        have hg := ih'.2.2 t (by simp; omega)
        rwa [Array.getElem_push_lt ht] at hg
      · split at h
        · have ih' := ih h
          have hSz : entries.size = acc.size + 1 + k := by
            have := ih'.1; simp [Array.size_push] at this; omega
          refine ⟨by omega, by omega, fun t ht => ?_⟩
          have hg := ih'.2.2 t (by simp; omega)
          rwa [Array.getElem_push_lt ht] at hg
        · split at h
          · have ih' := ih h
            have hSz : entries.size = acc.size + 1 + k := by
              have := ih'.1; simp [Array.size_push] at this; omega
            refine ⟨by omega, by omega, fun t ht => ?_⟩
            have hg := ih'.2.2 t (by simp; omega)
            rwa [Array.getElem_push_lt ht] at hg
          · split at h
            · cases h
            · have ih' := ih h
              have hSz : entries.size = acc.size + 1 + k := by
                have := ih'.1; simp [Array.size_push] at this; omega
              refine ⟨by omega, by omega, fun t ht => ?_⟩
              have hg := ih'.2.2 t (by simp; omega)
              rwa [Array.getElem_push_lt ht] at hg

private theorem parseRMapPiConstsAux_props {bs : List UInt8} {I0 k pos posEnd : Nat}
    {prev : Option Nat} {acc res : List (Nat × Bool)}
    (h : parseRMapPiConstsAux bs I0 k pos prev acc = some (res, posEnd)) :
    res.length = acc.length + k ∧ posEnd = pos + 8 * k := by
  induction k generalizing pos prev acc with
  | zero =>
    unfold parseRMapPiConstsAux at h
    cases h
    exact ⟨by simp, by omega⟩
  | succ k ih =>
    unfold parseRMapPiConstsAux at h
    cases hr1 : rd32LE bs pos with
    | none => simp [hr1] at h
    | some p1 =>
      rcases p1 with ⟨pi32, pos1⟩
      have hp1 := fd_rd32LE_pos hr1
      simp only [hr1] at h
      cases hr2 : rd32LE bs pos1 with
      | none => simp [hr2] at h
      | some p2 =>
        rcases p2 with ⟨val32, pos2⟩
        have hp2 := fd_rd32LE_pos hr2
        simp only [hr2] at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases prev with
            | none =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have ih' := ih h
              refine ⟨?_, by omega⟩
              have hL := ih'.1; simp [List.length_cons] at hL; omega
            | some p =>
              dsimp only at h
              split at h
              · cases h
              · have ih' := ih h
                refine ⟨?_, by omega⟩
                have hL := ih'.1; simp [List.length_cons] at hL; omega

public theorem parseRMap_destruct_some {bs : List UInt8} {I0 L0 L1 : Nat} {rm : RMap}
    (hne : bs.length ≠ 0) (h : parseRMap bs I0 L0 L1 = some rm) :
    bs.length = 16 + 4 * L1 + 8 * rm.piConsts.length ∧
    rm.entries.size = L1 ∧
    parseRMapEntriesAux bs L0 L1 16 #[] = some (rm.entries, 16 + 4 * L1) ∧
    parseRMapPiConstsAux bs I0 rm.piConsts.length (16 + 4 * L1) none [] =
      some (rm.piConsts, bs.length) := by
  have he : bs.isEmpty = false := by cases bs <;> simp_all
  unfold parseRMap at h
  simp only [he, Bool.false_eq_true, ↓reduceIte] at h
  cases hHdr : rd32List bs 4 0 #[] with
  | none => simp [hHdr] at h
  | some p =>
    rcases p with ⟨hdr, pos1⟩
    have hP1 := rd32List4_pos hHdr
    have hPos1Eq : pos1 = 16 := by omega
    simp only [hHdr] at h
    split at h
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨⟨_, _⟩, _⟩, hLenEq⟩
      cases hEnt : parseRMapEntriesAux bs L0 L1 pos1 #[] with
      | none => rw [hEnt] at h; cases h
      | some p2 =>
        rcases p2 with ⟨entries, pos2⟩
        have hEP := parseRMapEntriesAux_props hEnt
        have hPos2Eq : pos2 = 16 + 4 * L1 := by omega
        rw [hEnt] at h
        dsimp only at h
        cases hPc : parseRMapPiConstsAux bs I0 (hdr.getD 3 0).toNat pos2 none [] with
        | none => rw [hPc] at h; cases h
        | some p3 =>
          rcases p3 with ⟨piConsts, pos3⟩
          have hPP := parseRMapPiConstsAux_props hPc
          rw [hPc] at h
          dsimp only at h
          split at h
          · have hEq : ({ entries := entries, piConsts := piConsts } : RMap) = rm :=
              Option.some.inj h
            have hNPc : piConsts.length = (hdr.getD 3 0).toNat := by simpa using hPP.1
            have hLenFin : bs.length = 16 + 4 * L1 + 8 * piConsts.length := by omega
            have hEntFin : entries.size = L1 := by simpa using hEP.1
            rw [hPos1Eq, hPos2Eq] at hEnt
            rw [hPos2Eq] at hPc
            have hPc' : parseRMapPiConstsAux bs I0 piConsts.length (16 + 4 * L1) none [] =
                some (piConsts, bs.length) := by
              rw [hNPc, hPc]; congr 2; omega
            subst hEq
            exact ⟨hLenFin, hEntFin, by simpa using hEnt, by simpa using hPc'⟩
          · cases h
    · cases h


@[expose] public def decodeRMapWord (w : UInt32) : RMapEntry :=
  if w == rmapFree then .free
  else if w == rmapConst0 then .constVal false
  else if w == rmapConst1 then .constVal true
  else .goldBit (w >>> 1).toNat ((w &&& 1) != 0)

private theorem parseRMapEntriesAux_len_get {bs : List UInt8} {L0 k pos posEnd : Nat}
    {acc entries : Array RMapEntry}
    (h : parseRMapEntriesAux bs L0 k pos acc = some (entries, posEnd)) :
    entries.size = acc.size + k ∧
    ∀ t (ht : t < acc.size), entries.getD t .free = acc[t] := by
  induction k generalizing pos acc with
  | zero =>
    unfold parseRMapEntriesAux at h; cases h
    exact ⟨rfl, fun t ht => by unfold Array.getD; simp [ht]⟩
  | succ k ih =>
    unfold parseRMapEntriesAux at h
    cases hrd : rd32LE bs pos with
    | none => simp [hrd] at h
    | some p =>
      rcases p with ⟨w, pos'⟩
      simp only [hrd] at h
      have hStep : ∀ (e : RMapEntry),
          parseRMapEntriesAux bs L0 k pos' (acc.push e) = some (entries, posEnd) →
          entries.size = acc.size + (k + 1) ∧
          ∀ t (ht : t < acc.size), entries.getD t .free = acc[t] := by
        intro e hRec
        have ih' := ih hRec
        refine ⟨by have := ih'.1; simp [Array.size_push] at this; omega, fun t ht => ?_⟩
        have hg := ih'.2 t (by simp; omega)
        rwa [Array.getElem_push_lt ht] at hg
      by_cases hwF : w = rmapFree
      · simp only [beq_iff_eq.mpr hwF, ↓reduceIte] at h; exact hStep .free h
      · have hbF : (w == rmapFree) = false := beq_false_of_ne hwF
        by_cases hw0 : w = rmapConst0
        · simp only [hbF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hw0] at h
          exact hStep (.constVal false) h
        · have hb0 : (w == rmapConst0) = false := beq_false_of_ne hw0
          by_cases hw1 : w = rmapConst1
          · simp only [hbF, hb0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hw1] at h
            exact hStep (.constVal true) h
          · have hb1 : (w == rmapConst1) = false := beq_false_of_ne hw1
            simp only [hbF, hb0, hb1, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · exact hStep (.goldBit (w >>> 1).toNat ((w &&& 1) != 0)) h

private theorem parseRMapEntriesAux_at_idx {bs : List UInt8} {L0 k pos posEnd : Nat}
    {acc entries : Array RMapEntry}
    (h : parseRMapEntriesAux bs L0 k pos acc = some (entries, posEnd))
    {t : Nat} (ht0 : acc.size ≤ t) (ht1 : t < acc.size + k) :
    ∃ w : UInt32,
      rd32LE bs (pos + 4 * (t - acc.size)) = some (w, pos + 4 * (t - acc.size) + 4) ∧
      (w ≠ rmapFree → w ≠ rmapConst0 → w ≠ rmapConst1 → (w >>> 1).toNat < L0) ∧
      entries.getD t .free = decodeRMapWord w := by
  induction k generalizing pos acc with
  | zero => omega
  | succ k ih =>
    unfold parseRMapEntriesAux at h
    cases hrd : rd32LE bs pos with
    | none => simp [hrd] at h
    | some p =>
      rcases p with ⟨w, pos'⟩
      have hp' : pos' = pos + 4 := by
        simp only [rd32LE] at hrd; split at hrd <;> simp_all
      simp only [hrd] at h
      by_cases hwF : w = rmapFree
      · simp only [beq_iff_eq.mpr hwF, ↓reduceIte] at h
        by_cases hEq : t = acc.size
        · subst hEq
          have hm := parseRMapEntriesAux_len_get h
          have hGet := hm.2 acc.size (by simp)
          refine ⟨w, by simpa [hp'] using hrd, fun hF => absurd hwF hF, ?_⟩
          rw [show entries.getD acc.size .free = .free by simpa [Array.getElem_push_eq] using hGet]
          simp [decodeRMapWord, hwF]
        · have ih' := ih h (by simp; omega) (by simp; omega)
          rcases ih' with ⟨w0, hr0, hbd0, hdec0⟩
          have hOffEq : pos' + 4 * (t - (acc.push .free).size) = pos + 4 * (t - acc.size) := by
            simp only [Array.size_push]; omega
          rw [hOffEq] at hr0
          exact ⟨w0, hr0, hbd0, hdec0⟩
      · have hbF : (w == rmapFree) = false := beq_false_of_ne hwF
        by_cases hw0 : w = rmapConst0
        · simp only [hbF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hw0] at h
          by_cases hEq : t = acc.size
          · subst hEq
            have hm := parseRMapEntriesAux_len_get h
            have hGet := hm.2 acc.size (by simp)
            refine ⟨w, by simpa [hp'] using hrd, fun _ h0 => absurd hw0 h0, ?_⟩
            rw [show entries.getD acc.size .free = .constVal false by
              simpa [Array.getElem_push_eq] using hGet]
            rw [hw0]; rfl
          · have ih' := ih h (by simp; omega) (by simp; omega)
            rcases ih' with ⟨w0, hr0, hbd0, hdec0⟩
            have hOffEq :
                pos' + 4 * (t - (acc.push (.constVal false)).size) =
                  pos + 4 * (t - acc.size) := by
              simp only [Array.size_push]; omega
            rw [hOffEq] at hr0
            exact ⟨w0, hr0, hbd0, hdec0⟩
        · have hb0 : (w == rmapConst0) = false := beq_false_of_ne hw0
          by_cases hw1 : w = rmapConst1
          · simp only [hbF, hb0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hw1] at h
            by_cases hEq : t = acc.size
            · subst hEq
              have hm := parseRMapEntriesAux_len_get h
              have hGet := hm.2 acc.size (by simp)
              refine ⟨w, by simpa [hp'] using hrd, fun _ _ h1 => absurd hw1 h1, ?_⟩
              rw [show entries.getD acc.size .free = .constVal true by
                simpa [Array.getElem_push_eq] using hGet]
              rw [hw1]; rfl
            · have ih' := ih h (by simp; omega) (by simp; omega)
              rcases ih' with ⟨w0, hr0, hbd0, hdec0⟩
              have hOffEq :
                  pos' + 4 * (t - (acc.push (.constVal true)).size) =
                    pos + 4 * (t - acc.size) := by
                simp only [Array.size_push]; omega
              rw [hOffEq] at hr0
              exact ⟨w0, hr0, hbd0, hdec0⟩
          · have hb1 : (w == rmapConst1) = false := beq_false_of_ne hw1
            simp only [hbF, hb0, hb1, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · by_cases hEq : t = acc.size
              · subst hEq
                have hm := parseRMapEntriesAux_len_get h
                have hGet := hm.2 acc.size (by simp)
                refine ⟨w, by simpa [hp'] using hrd, fun _ _ _ => by omega, ?_⟩
                rw [show entries.getD acc.size .free =
                    .goldBit (w >>> 1).toNat ((w &&& 1) != 0) by
                  simpa [Array.getElem_push_eq] using hGet]
                simp [decodeRMapWord, hbF, hb0, hb1]
              · have ih' := ih h (by simp; omega) (by simp; omega)
                rcases ih' with ⟨w0, hr0, hbd0, hdec0⟩
                have hOffEq :
                    pos' + 4 * (t - (acc.push (.goldBit (w >>> 1).toNat
                      ((w &&& 1) != 0))).size) = pos + 4 * (t - acc.size) := by
                  simp only [Array.size_push]; omega
                rw [hOffEq] at hr0
                exact ⟨w0, hr0, hbd0, hdec0⟩

@[expose] public def fdCountMapped (entries : Array RMapEntry) (stop : Nat) : Nat :=
  (entries.toList.take stop).foldl
    (fun acc e => match e with | .free => acc | _ => acc + 1) 0

private theorem fdCountMapped_add_countFree (xs : List RMapEntry) (a b : Nat) :
    xs.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) a +
      xs.foldl (fun acc e => match e with | .free => acc | _ => acc + 1) b =
      a + b + xs.length := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    cases x <;> simpa [ih] using by omega

private theorem fdCountMapped_add_countFree_take (entries : Array RMapEntry) (k : Nat) :
    countFreeBefore entries k + fdCountMapped entries k = min k entries.size := by
  induction k with
  | zero => simp [countFreeBefore, fdCountMapped]
  | succ k ih =>
    by_cases hk : k < entries.size
    · unfold countFreeBefore fdCountMapped at ih ⊢
      have hk' : k < entries.toList.length := by simpa using hk
      rw [List.take_succ_eq_append_getElem hk', List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases entries.toList[k] <;> simp only [] <;> omega
    · have hEq : entries.toList.take (k + 1) = entries.toList.take k := by
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      unfold countFreeBefore fdCountMapped at ih ⊢
      rw [hEq]
      omega

public theorem fdCountMapped_full {rm : RMap} :
    fdCountMapped rm.entries rm.entries.size = fdNMapped rm := by
  unfold fdNMapped RMap.nFree
  have h := fdCountMapped_add_countFree_take rm.entries rm.entries.size
  simp only [Nat.min_self] at h
  omega

public theorem fdCountMapped_succ {entries : Array RMapEntry} {k : Nat}
    (hk : k < entries.size) :
    fdCountMapped entries (k + 1) =
      fdCountMapped entries k + (match entries.getD k .free with | .free => 0 | _ => 1) := by
  unfold fdCountMapped
  have hk' : k < entries.toList.length := by simpa using hk
  rw [List.take_succ_eq_append_getElem hk', List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hGet : entries.toList[k] = entries.getD k .free := by
    simp [Array.getD, hk]
  rw [hGet]
  cases entries.getD k .free <;> simp

public theorem fdCountMapped_mono (entries : Array RMapEntry) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ entries.size) :
    fdCountMapped entries a ≤ fdCountMapped entries b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases hEq : a = b + 1
    · rw [hEq]; exact Nat.le_refl _
    · have := ih (by omega) (by omega)
      rw [fdCountMapped_succ (by omega)]; omega

@[expose] public def fdLatchPairOf (g0 g1 : AigerSeq) (rm : RMap) (nPiM i : Nat) :
    Option (UInt32 × UInt32) :=
  match rm.entries.getD i .free with
  | .goldBit idx inv =>
    let gLit := remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.latchNext.getD idx 0)
    let lhs := if inv then gLit ^^^ 1 else gLit
    let rhs := remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i 0)
    some (lhs, rhs)
  | .constVal val =>
    let lhs : UInt32 := if val then 1 else 0
    let rhs := remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i 0)
    some (lhs, rhs)
  | .free => none

private theorem fd_latchPairs_eq_range (g0 g1 : AigerSeq) (rm : RMap) (nPiM : Nat) :
    (List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) =
      (List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM) := by
  have hFin : (List.finRange g1.L).map Fin.val = List.range g1.L := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp
  rw [← hFin, List.filterMap_map]
  rfl

private theorem fd_latchPairs_range_len (g0 g1 : AigerSeq) (rm : RMap) (nPiM k : Nat)
    (hk : k ≤ rm.entries.size) :
    ((List.range k).filterMap (fdLatchPairOf g0 g1 rm nPiM)).length =
      fdCountMapped rm.entries k := by
  induction k with
  | zero => simp [fdCountMapped]
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append, List.length_append, ih (by omega),
      fdCountMapped_succ (by omega)]
    simp only [List.filterMap_cons, List.filterMap_nil, fdLatchPairOf]
    cases rm.entries.getD k .free <;> simp

public theorem fd_latchPairs_range_succ (g0 g1 : AigerSeq) (rm : RMap) (nPiM k : Nat) :
    (List.range (k + 1)).filterMap (fdLatchPairOf g0 g1 rm nPiM) =
      (List.range k).filterMap (fdLatchPairOf g0 g1 rm nPiM) ++
        (match fdLatchPairOf g0 g1 rm nPiM k with | some q => [q] | none => []) := by
  rw [List.range_succ, List.filterMap_append]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases fdLatchPairOf g0 g1 rm nPiM k <;> rfl

public theorem u32sLE_len4 (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => simp [u32sLE]
  | cons x xs ih =>
    change (u32LE x ++ u32sLE xs).length = 4 * (xs.length + 1)
    rw [List.length_append, u32LE_len4, ih]; omega

private theorem encodeCecProbOf_shape (nPi : Nat) (nodes : Array (UInt32 × UInt32))
    (outs : List (UInt32 × UInt32)) :
    let p : CecProb := { orig := { A := nPi, nodes := nodes }, outs := outs }
    (encodeCecProbOf p).length = 20 + 8 * nodes.size + 8 * outs.length ∧
    (encodeCecProbOf p).drop (20 + 8 * nodes.size) =
      u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
  intro p
  dsimp only [p]
  have hPairLen : ∀ l : List (UInt32 × UInt32),
      (u32sLE ((l.map fun g => (g.1.toNat, g.2.toNat)).flatMap fun q => [q.1, q.2])).length =
        8 * l.length := by
    intro l
    rw [u32sLE_len4]
    have hfm : ((l.map fun g => (g.1.toNat, g.2.toNat)).flatMap fun q => [q.1, q.2]).length =
        2 * l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, ih]; omega
    omega
  have hMapEq : ∀ l : List (UInt32 × UInt32),
      ((l.map fun q => (q.1.toNat, q.2.toNat)).flatMap fun q => [q.1, q.2]) =
        (l.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]
  unfold encodeCecProbOf encodeCecProb
  dsimp only
  have hHdr : (u32sLE [cec2Magic.toNat, cec2Version.toNat, nPi,
      (nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).length,
      (outs.map fun q => (q.1.toNat, q.2.toNat)).length]).length = 20 := by
    rw [u32sLE_len4]; rfl
  have hGates : (u32sLE ((nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).flatMap
      fun q => [q.1, q.2])).length = 8 * nodes.size := by
    rw [hPairLen]; simp
  have hAB : (u32sLE [cec2Magic.toNat, cec2Version.toNat, nPi,
      (nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).length,
      (outs.map fun q => (q.1.toNat, q.2.toNat)).length] ++
      u32sLE ((nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).flatMap
        fun q => [q.1, q.2])).length = 20 + 8 * nodes.size := by
    rw [List.length_append, hHdr, hGates]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hAB, hPairLen]
  · rw [← hAB, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _),
      List.nil_append, Nat.sub_self, List.drop_zero, hMapEq]

public theorem buildStepMiterProb_encode_eq {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hG0A : g0.A = g0.ands.size) (hG1A : g1.A = g1.ands.size)
    (hRmSz : rm.entries.size = g1.L) :
    let nPiM := g0.I + g0.L + rm.nFree
    let baseOff := 20 + 8 * (g0.A + g1.A) + 8 * g0.O
    (encodeCecProbOf p).length =
      20 + 8 * (g0.A + g1.A) +
        8 * (if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm) ∧
    (g0.O + fdNMapped rm = 0 →
      (encodeCecProbOf p).drop (20 + 8 * (g0.A + g1.A)) = u32sLE [0, 0]) ∧
    (g0.O + fdNMapped rm ≠ 0 →
      (encodeCecProbOf p).drop baseOff =
        u32sLE (((List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM)).flatMap
          fun q => [q.1.toNat, q.2.toNat])) := by
  intro nPiM baseOff
  have hNodesSz : p.orig.nodes.size = g0.A + g1.A := by
    unfold buildStepMiterProb at hp
    split at hp
    · simp only [Option.some.injEq] at hp
      rw [← hp]
      simp [Array.size_append, hG0A, hG1A]
    · simp at hp
  have hPOuts : p.outs = buildStepMiterOuts g0 g1 rm := by
    unfold buildStepMiterProb at hp
    split at hp
    · simp only [Option.some.injEq] at hp
      rw [← hp]
    · simp at hp
  have hLPLen :
      ((List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM)).length = fdNMapped rm := by
    rw [fd_latchPairs_range_len g0 g1 rm nPiM g1.L (by omega), ← hRmSz]
    exact fdCountMapped_full
  let poPairs := List.ofFn fun j : Fin g0.O =>
    (remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0))
  let latchPairs := (List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM)
  have hOutsDef : buildStepMiterOuts g0 g1 rm =
      if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs := by
    have hL : (List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) =
        latchPairs := fd_latchPairs_eq_range g0 g1 rm nPiM
    have hEq : buildStepMiterOuts g0 g1 rm =
        if (poPairs ++ (List.finRange g1.L).filterMap
          (fun i => fdLatchPairOf g0 g1 rm nPiM i.val)).isEmpty
        then [(0, 0)]
        else poPairs ++ (List.finRange g1.L).filterMap
          (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) := by
      unfold buildStepMiterOuts fdLatchPairOf; rfl
    rw [hEq, hL]
  have hShape := encodeCecProbOf_shape p.orig.A p.orig.nodes p.outs
  dsimp only at hShape
  change (encodeCecProbOf p).length = 20 + 8 * p.orig.nodes.size + 8 * p.outs.length ∧
    (encodeCecProbOf p).drop (20 + 8 * p.orig.nodes.size) =
      u32sLE (p.outs.flatMap fun q => [q.1.toNat, q.2.toNat]) at hShape
  rw [hNodesSz, hPOuts] at hShape
  have hAllLen : (poPairs ++ latchPairs).length = g0.O + fdNMapped rm := by
    simp [poPairs, latchPairs, hLPLen]
  refine ⟨?_, ?_, ?_⟩
  · rw [hShape.1, hOutsDef]
    by_cases hz : g0.O + fdNMapped rm = 0
    · have hEmp : poPairs ++ latchPairs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hz, hEmp]
    · have hEmptyF : (poPairs ++ latchPairs).isEmpty = false := by
        cases h : (poPairs ++ latchPairs).isEmpty with
        | false => rfl
        | true =>
          rw [List.isEmpty_iff] at h
          rw [h] at hAllLen; simp at hAllLen; omega
      simp only [hEmptyF, Bool.false_eq_true, ↓reduceIte, hAllLen, hz]
  · intro hz
    have hO0 : g0.O = 0 := by omega
    have hNM0 : fdNMapped rm = 0 := by omega
    have hEmp : poPairs ++ latchPairs = [] :=
      List.eq_nil_of_length_eq_zero (by simp [poPairs, latchPairs, hLPLen, hO0, hNM0])
    rw [hShape.2, hOutsDef, hEmp]
    simp [u32sLE, List.flatMap_cons, List.flatMap_nil]
  · intro hNe
    have hEmptyF : (poPairs ++ latchPairs).isEmpty = false := by
      cases h : (poPairs ++ latchPairs).isEmpty with
      | false => rfl
      | true =>
        rw [List.isEmpty_iff] at h
        rw [h] at hAllLen; simp at hAllLen
        omega
    rw [show baseOff = (20 + 8 * (g0.A + g1.A)) + 8 * g0.O from rfl,
      ← List.drop_drop, hShape.2, hOutsDef, hEmptyF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.flatMap_append, u32sLE_append, List.drop_append]
    have hPoLen : (u32sLE (poPairs.flatMap fun q => [q.1.toNat, q.2.toNat])).length = 8 * g0.O := by
      rw [u32sLE_len4]
      have hfm : ∀ l : List (UInt32 × UInt32),
          (l.flatMap fun q => [q.1.toNat, q.2.toNat]).length = 2 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, ih]; omega
      rw [hfm]; simp [poPairs]; omega
    rw [List.drop_eq_nil_of_le (by rw [hPoLen]; exact Nat.le_refl _), List.nil_append, hPoLen,
      Nat.sub_self, List.drop_zero]

public theorem fd_emit_latch_rmap_word {s : FdCtxState} {rmapBs : List UInt8}
    {hdr0 hdr1 : AigerHdr} {rm : RMap} {i : Nat}
    (hRmLen : s.rmap_len.toNat = rmapBs.length)
    (hRmap : parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm)
    (hRmWf : rm.Wf hdr0.I hdr0.L hdr1.L)
    (hL1Max : hdr1.L ≤ fdAigerMaxMNat) (hiLt : i < hdr1.L) :
    ∃ w : UInt32,
      (s.rmap_len = 0#64 → w = UInt32.ofNat (2 * i)) ∧
      (s.rmap_len ≠ 0#64 →
        rd32LE rmapBs (16 + 4 * i) = some (w, 16 + 4 * i + 4)) ∧
      rm.entries.getD i .free = decodeRMapWord w := by
  by_cases hrZ : s.rmap_len = 0#64
  · have hZ : rmapBs.length = 0 := by rw [← hRmLen, hrZ]; rfl
    have hEmp := List.eq_nil_of_length_eq_zero hZ
    have hR0 : parseRMap [] hdr0.I hdr0.L hdr1.L = some rm := hEmp ▸ hRmap
    unfold parseRMap at hR0
    simp only [List.isEmpty_nil, ↓reduceIte] at hR0
    split at hR0
    · cases hR0
      refine ⟨UInt32.ofNat (2 * i), fun _ => rfl, fun hne => absurd hrZ hne, ?_⟩
      simp only [Array.getD, Array.size_ofFn, hiLt, ↓reduceDIte]
      unfold fdAigerMaxMNat at hL1Max
      have hiSmall : 2 * i < 0xFFFFFFFD := by omega
      have hbF : (UInt32.ofNat (2 * i) == rmapFree) = false := beq_false_of_ne (fun h => by
        have h1 := congrArg UInt32.toNat h
        have hRF : rmapFree.toNat = 0xFFFFFFFF := rfl
        rw [hRF, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32)] at h1
        omega)
      have hb0 : (UInt32.ofNat (2 * i) == rmapConst0) = false := beq_false_of_ne (fun h => by
        have h1 := congrArg UInt32.toNat h
        have hR0 : rmapConst0.toNat = 0xFFFFFFFE := rfl
        rw [hR0, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32)] at h1
        omega)
      have hb1 : (UInt32.ofNat (2 * i) == rmapConst1) = false := beq_false_of_ne (fun h => by
        have h1 := congrArg UInt32.toNat h
        have hR1 : rmapConst1.toNat = 0xFFFFFFFD := rfl
        rw [hR1, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32)] at h1
        omega)
      simp only [decodeRMapWord, hbF, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      have hShr : ((UInt32.ofNat (2 * i)) >>> 1).toNat = i := by
        rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32),
          show (1 : UInt32).toNat % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        omega
      have hAnd : ((UInt32.ofNat (2 * i)) &&& 1) = 0 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rw [UInt32.toNat_toBitVec, UInt32.toNat_and, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32)]
        change (2 * i) &&& 1 = 0; rw [Nat.and_one_is_mod]; omega
      rw [hShr, hAnd]; simp
    · cases hR0
  · have hNz : rmapBs.length ≠ 0 := by
      intro hZ; apply hrZ; apply BitVec.eq_of_toNat_eq; simp [hRmLen, hZ]
    obtain ⟨_, _, hEnt, _⟩ := parseRMap_destruct_some hNz hRmap
    obtain ⟨w, hrd, _, hdec⟩ :=
      parseRMapEntriesAux_at_idx hEnt (t := i) (Nat.zero_le _) (by simpa)
    exact ⟨w, fun h => absurd h hrZ, fun _ => hrd, hdec⟩

public theorem fd_emit_latch_rhs_eq {s : FdCtxState} {lnxt1 : List (BitVec 32)}
    {g0 g1 : AigerSeq} {rm : RMap} {pair : UInt32 × UInt32} {i : Nat}
    (hLn1Eq : lnxt1 = g1.latchNext.toList.map UInt32.toBitVec)
    (hG1Wf : g1.Wf) (hM1 : s.M1.toNat = g1.M)
    (hI0 : s.I0.toNat = g0.I) (hL0 : s.L0.toNat = g0.L) (hA0 : s.A0.toNat = g0.A)
    (hiLn1 : i < lnxt1.length)
    (hPair : fdLatchPairOf g0 g1 rm s.n_pi_m.toNat i = some pair) :
    (lnxt1[i] = (g1.latchNext.getD i 0).toBitVec ∧
      (lnxt1[i].toNat / 2) ≤ s.M1.toNat) ∧
    (remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
      (UInt32.ofBitVec lnxt1[i])).toBitVec = pair.2.toBitVec := by
  have hiG1 : i < g1.latchNext.size := by
    have hl := congrArg List.length hLn1Eq; simp at hl; exact hl ▸ hiLn1
  have hg1 : g1.latchNext.getD i 0 = g1.latchNext[i] := by
    simp only [Array.getD]; split; rfl; contradiction
  have hl1Eq : lnxt1[i] = (g1.latchNext.getD i 0).toBitVec := by
    rw [hg1]; cases hLn1Eq; simp
  have hl1Bd : (lnxt1[i].toNat / 2) ≤ s.M1.toNat := by
    rw [hl1Eq, hg1, hM1]
    have h := hG1Wf.latchNext_bd i hiG1
    simp only [UInt32.toNat_toBitVec]; omega
  refine ⟨⟨hl1Eq, hl1Bd⟩, ?_⟩
  rw [hl1Eq, hI0, hL0, hA0, UInt32.ofBitVec_toBitVec]
  unfold fdLatchPairOf at hPair
  cases hE : rm.entries.getD i .free with
  | free => simp [hE] at hPair
  | constVal val => simp only [hE, Option.some.injEq] at hPair; rw [← hPair]
  | goldBit idx inv => simp only [hE, Option.some.injEq] at hPair; rw [← hPair]

public theorem fd_emit_latch_gold_lhs {s : FdCtxState} {lnxt0 : List (BitVec 32)}
    {g0 g1 : AigerSeq} {rm : RMap} {pair : UInt32 × UInt32} {i : Nat} {w : UInt32}
    (hLn0Eq : lnxt0 = g0.latchNext.toList.map UInt32.toBitVec)
    (hG0Wf : g0.Wf) (hM0 : s.M0.toNat = g0.M)
    (hI0 : s.I0.toNat = g0.I) (hL0 : s.L0.toNat = g0.L)
    (hIdxBd : (w >>> 1).toNat < g0.L)
    (hE : rm.entries.getD i .free = .goldBit (w >>> 1).toNat ((w &&& 1) != 0))
    (hPair : fdLatchPairOf g0 g1 rm s.n_pi_m.toNat i = some pair) :
    ∃ hiLn0 : (w >>> 1).toNat < lnxt0.length,
      (lnxt0[(w >>> 1).toNat].toNat / 2) ≤ s.M0.toNat ∧
      pair.1.toBitVec =
        (remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
          (UInt32.ofBitVec lnxt0[(w >>> 1).toNat])).toBitVec ^^^
          (w.toBitVec &&& 1#32) := by
  have hiG0 : (w >>> 1).toNat < g0.latchNext.size := by rw [hG0Wf.latchNext_sz]; exact hIdxBd
  have hiLn0 : (w >>> 1).toNat < lnxt0.length := by
    have hl := congrArg List.length hLn0Eq; simp at hl; exact hl ▸ hiG0
  have hg0 : g0.latchNext.getD (w >>> 1).toNat 0 = g0.latchNext[(w >>> 1).toNat] := by
    simp only [Array.getD]; split; rfl; contradiction
  have hl0Eq : lnxt0[(w >>> 1).toNat] = (g0.latchNext.getD (w >>> 1).toNat 0).toBitVec := by
    rw [hg0]; cases hLn0Eq; simp
  have hl0Bd : (lnxt0[(w >>> 1).toNat].toNat / 2) ≤ s.M0.toNat := by
    rw [hl0Eq, hg0, hM0]
    have h := hG0Wf.latchNext_bd (w >>> 1).toNat hiG0
    simp only [UInt32.toNat_toBitVec]; omega
  refine ⟨hiLn0, hl0Bd, ?_⟩
  unfold fdLatchPairOf at hPair
  simp only [hE, Option.some.injEq] at hPair
  rw [← hPair, hl0Eq, hI0, hL0, UInt32.ofBitVec_toBitVec]
  cases hBit : ((w &&& 1) != 0)
  · have hEq0 : w &&& 1 = 0 := by cases h : (w &&& 1 == 0) <;> simp_all
    have hz : (w.toBitVec &&& 1#32) = 0#32 := congrArg UInt32.toBitVec hEq0
    simp [hz]
  · have ho : (w.toBitVec &&& 1#32) = 1#32 := by
      have h1 := bne_iff_ne.mp hBit
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      simp only [UInt32.toNat_toBitVec]
      have hMod : w.toNat % 2 = 1 := by
        have hb : w.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
        have hNe0 : w.toNat &&& 1 ≠ 0 := fun h => by
          apply h1; apply UInt32.eq_of_toBitVec_eq; exact BitVec.eq_of_toNat_eq h
        have := Nat.and_one_is_mod w.toNat; omega
      change w.toNat &&& 1 = 1; have := Nat.and_one_is_mod w.toNat; omega
    simp [ho, UInt32.toBitVec_xor]

@[expose] public def fdEmitLatchRtail (s : FdCtxState) (cx : BitVec 64)
    (cec2Bs : List UInt8) (out0 out1 : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
    (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
  region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
    (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
  region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
    (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
  region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
    (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
  array (t := i32) s.out0 out0 ⋆
  region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
    (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
  region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
    (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
  array (t := i32) s.out1 out1 ⋆
  region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat))
    (align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat) ⋆
  region (BitVec.ofNat 64 (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
    align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
    align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
    align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat)))
    (cx.toNat - (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
      align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
      align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat))) ⋆
  region (cx + BitVec.ofNat 64 fdCtxBytesNat)
    (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R

public theorem fd_emit_latch_zero_next_eq {cec2Bs : List UInt8} {p : CecProb}
    {baseOff : Nat} {g0 g1 : AigerSeq}
    (hLen : cec2Bs.length = baseOff + 8)
    (hBase : baseOff = 20 + 8 * (g0.A + g1.A))
    (hTake : cec2Bs.take baseOff = (encodeCecProbOf p).take baseOff)
    (hDropEnc : (encodeCecProbOf p).drop (20 + 8 * (g0.A + g1.A)) = u32sLE [0, 0]) :
    cec2Bs.take baseOff ++ (u32LE 0 ++ u32LE 0) ++ cec2Bs.drop (baseOff + 8) =
      encodeCecProbOf p := by
  have hDropEmpty : cec2Bs.drop (baseOff + 8) = [] :=
    List.drop_eq_nil_of_le (by omega)
  have hMid : u32LE 0 ++ u32LE 0 = u32sLE [0, 0] := by
    simp [u32sLE, List.flatMap_cons, List.flatMap_nil]
  rw [hDropEmpty, List.append_nil, hMid, hTake, ← hBase] at *
  rw [← hDropEnc]
  exact List.take_append_drop _ _


end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
