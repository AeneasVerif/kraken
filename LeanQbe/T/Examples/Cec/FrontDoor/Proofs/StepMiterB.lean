/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterCommon
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `fd_fill_tables` (`FrontDoor/Proofs/StepMiterB.lean`)

Proves `parseRMap_destruct_some` and `fd_fill_tables_wp`
(`set_option framecalc.check true`, `<= std3`).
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
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv32_add1_toNat' {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 :=
  bv32_add1_toNat h

private theorem bv32_two_mul_add1 (a b : BitVec 32) :
    2#32 * (a + 1#32 + b) = BitVec.ofNat 32 (2 * (a.toNat + 1 + b.toNat)) := by
  simp [BitVec.ofNat_mul, BitVec.ofNat_add]

private theorem bv64_setWidth32_eq_ofNat (j : BitVec 32) :
    BitVec.setWidth 64 j = BitVec.ofNat 64 j.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ptr_off_16_4 (p : BitVec 64) (j : BitVec 32) :
    p + 16#64 + 4#64 * BitVec.setWidth 64 j = p + BitVec.ofNat 64 (16 + 4 * j.toNat) := by
  rw [bv64_setWidth32_eq_ofNat]; simp [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]

private theorem bv64_ptr_off_16_4_8 (p : BitVec 64) (a b : BitVec 32) :
    p + (16#64 + 4#64 * BitVec.setWidth 64 a) + 8#64 * BitVec.setWidth 64 b =
      p + BitVec.ofNat 64 (16 + 4 * a.toNat + 8 * b.toNat) := by
  rw [bv64_setWidth32_eq_ofNat a, bv64_setWidth32_eq_ofNat b]
  simp [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]

private theorem bv64_ptr_off_16_4_8_4 (p : BitVec 64) (a b : BitVec 32) :
    p + (16#64 + 4#64 * BitVec.setWidth 64 a) + 8#64 * BitVec.setWidth 64 b + 4#64 =
      p + BitVec.ofNat 64 (16 + 4 * a.toNat + 8 * b.toNat + 4) := by
  rw [bv64_ptr_off_16_4_8]
  simp [BitVec.ofNat_add, BitVec.add_assoc]

private theorem parseRMapEntriesAux_step_some {bs : List UInt8} {L0 total j endPos : Nat}
    {acc entries : Array RMapEntry} (hj : j < total) (hAcc : acc.size = j)
    (hAux : parseRMapEntriesAux bs L0 (total - j) (16 + 4 * j) acc = some (entries, endPos)) :
    ∃ w : UInt32,
      let e :=
        if w == rmapFree then .free
        else if w == rmapConst0 then .constVal false
        else if w == rmapConst1 then .constVal true
        else .goldBit (w >>> 1).toNat ((w &&& 1) != 0)
      rd32LE bs (16 + 4 * j) = some (w, 16 + 4 * j + 4) ∧
      ((w ≠ rmapFree ∧ w ≠ rmapConst0 ∧ w ≠ rmapConst1) → (w >>> 1).toNat < L0) ∧
      entries.getD j .free = e ∧
      parseRMapEntriesAux bs L0 (total - (j + 1)) (16 + 4 * (j + 1)) (acc.push e) =
        some (entries, endPos) := by
  have hSub : total - j = (total - (j + 1)) + 1 := by omega
  rw [hSub] at hAux
  unfold parseRMapEntriesAux at hAux
  cases hrd : rd32LE bs (16 + 4 * j) with
  | none => simp [hrd] at hAux
  | some p =>
    rcases p with ⟨w, pos'⟩
    have hp' := fd_rd32LE_pos hrd
    have hPos' : pos' = 16 + 4 * j + 4 := by omega
    have hPos'' : pos' = 16 + 4 * (j + 1) := by omega
    simp only [hrd] at hAux
    refine ⟨w, ?_⟩
    dsimp only
    by_cases hwF : w = rmapFree
    · have hb : (w == rmapFree) = true := beq_iff_eq.mpr hwF
      simp only [hb, ↓reduceIte] at hAux ⊢
      have hProps := parseRMapEntriesAux_props hAux
      have hGet := hProps.2.2 j (by simp [hAcc])
      have hPushGet : (acc.push .free)[j]'(by simp [hAcc]) = .free := by simp [← hAcc]
      exact ⟨by rw [hPos'], fun h => absurd hwF h.1, hGet.trans hPushGet, hPos'' ▸ hAux⟩
    · have hbF : (w == rmapFree) = false := beq_false_of_ne hwF
      simp only [hbF, Bool.false_eq_true, ↓reduceIte] at hAux ⊢
      by_cases hw0 : w = rmapConst0
      · have hb0 : (w == rmapConst0) = true := beq_iff_eq.mpr hw0
        simp only [hb0, ↓reduceIte] at hAux ⊢
        have hProps := parseRMapEntriesAux_props hAux
        have hGet := hProps.2.2 j (by simp [hAcc])
        have hPushGet : (acc.push (.constVal false))[j]'(by simp [hAcc]) = .constVal false := by
          simp [← hAcc]
        exact ⟨by rw [hPos'], fun h => absurd hw0 h.2.1, hGet.trans hPushGet, hPos'' ▸ hAux⟩
      · have hb0 : (w == rmapConst0) = false := beq_false_of_ne hw0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hAux ⊢
        by_cases hw1 : w = rmapConst1
        · have hb1 : (w == rmapConst1) = true := beq_iff_eq.mpr hw1
          simp only [hb1, ↓reduceIte] at hAux ⊢
          have hProps := parseRMapEntriesAux_props hAux
          have hGet := hProps.2.2 j (by simp [hAcc])
          have hPushGet : (acc.push (.constVal true))[j]'(by simp [hAcc]) = .constVal true := by
            simp [← hAcc]
          exact ⟨by rw [hPos'], fun h => absurd hw1 h.2.2, hGet.trans hPushGet, hPos'' ▸ hAux⟩
        · have hb1 : (w == rmapConst1) = false := beq_false_of_ne hw1
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hAux ⊢
          by_cases hGe : L0 ≤ (w >>> 1).toNat
          · simp only [hGe, ↓reduceIte] at hAux; cases hAux
          · simp only [hGe, ↓reduceIte] at hAux
            have hProps := parseRMapEntriesAux_props hAux
            have hGet := hProps.2.2 j (by simp [hAcc])
            have hPushGet :
                (acc.push (.goldBit (w >>> 1).toNat ((w &&& 1) != 0)))[j]'(by simp [hAcc]) =
                  .goldBit (w >>> 1).toNat ((w &&& 1) != 0) := by
              simp [← hAcc]
            exact ⟨by rw [hPos'], fun _ => by omega, hGet.trans hPushGet, hPos'' ▸ hAux⟩

private theorem parseRMapPiConstsAux_step_some {bs : List UInt8} {I0 total k pcBase endPos : Nat}
    {prev : Option Nat} {acc res : List (Nat × Bool)} (hk : k < total)
    (hAux : parseRMapPiConstsAux bs I0 (total - k) (pcBase + 8 * k) prev acc =
      some (res, endPos)) :
    ∃ pi32 val32 : UInt32,
      rd32LE bs (pcBase + 8 * k) = some (pi32, pcBase + 8 * k + 4) ∧
      rd32LE bs (pcBase + 8 * k + 4) = some (val32, pcBase + 8 * k + 8) ∧
      pi32.toNat < I0 ∧ (val32 = 0 ∨ val32 = 1) ∧
      (∀ p, prev = some p → p < pi32.toNat) ∧
      parseRMapPiConstsAux bs I0 (total - (k + 1)) (pcBase + 8 * (k + 1))
        (some pi32.toNat) ((pi32.toNat, val32 == 1) :: acc) = some (res, endPos) := by
  have hSub : total - k = (total - (k + 1)) + 1 := by omega
  rw [hSub] at hAux
  unfold parseRMapPiConstsAux at hAux
  cases hr1 : rd32LE bs (pcBase + 8 * k) with
  | none => simp [hr1] at hAux
  | some p1 =>
    rcases p1 with ⟨pi32, pos1⟩
    have hp1 := fd_rd32LE_pos hr1
    have hP1 : pos1 = pcBase + 8 * k + 4 := by omega
    simp only [hr1] at hAux
    cases hr2 : rd32LE bs pos1 with
    | none => simp [hr2] at hAux
    | some p2 =>
      rcases p2 with ⟨val32, pos2⟩
      have hp2 := fd_rd32LE_pos hr2
      have hP2 : pos2 = pcBase + 8 * k + 8 := by omega
      have hP2' : pos2 = pcBase + 8 * (k + 1) := by omega
      simp only [hr2] at hAux
      by_cases hPi : I0 ≤ pi32.toNat
      · simp [hPi] at hAux
      · simp only [hPi, ↓reduceIte] at hAux
        by_cases hVal : val32 = 0 ∨ val32 = 1
        · have hVf : (val32 != 0 && val32 != 1) = false := by
            rcases hVal with rfl | rfl <;> decide
          simp only [hVf, Bool.false_eq_true, ↓reduceIte] at hAux
          have hMono : ∀ p, prev = some p → p < pi32.toNat := by
            intro p hp
            subst hp
            by_cases hLt : p < pi32.toNat
            · exact hLt
            · simp [hLt] at hAux
          have hAux' : parseRMapPiConstsAux bs I0 (total - (k + 1)) pos2
              (some pi32.toNat) ((pi32.toNat, val32 == 1) :: acc) = some (res, endPos) := by
            cases prev with
            | none =>
              simpa [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hAux
            | some p =>
              have hpLt := hMono p rfl
              simpa [decide_eq_true hpLt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hAux
          exact ⟨pi32, val32, by rw [hP1], by rw [← hP1, ← hP2]; exact hr2,
            by omega, hVal, hMono, hP2' ▸ hAux'⟩
        · have h1 : val32 ≠ 0 := fun h => hVal (Or.inl h)
          have h2 : val32 ≠ 1 := fun h => hVal (Or.inr h)
          have hVt : (val32 != 0 && val32 != 1) = true := by
            simp [bne_iff_ne, h1, h2]
          simp [hVt] at hAux

private theorem piConstLookup_append_fresh {xs : List (Nat × Bool)} {pi : Nat} {v : Bool}
    (hFresh : ∀ c ∈ xs, c.1 < pi) (t : Nat) :
    piConstLookup (xs ++ [(pi, v)]) t =
      if t == pi then some v else piConstLookup xs t := by
  unfold piConstLookup
  induction xs with
  | nil =>
    simp only [List.nil_append, List.find?_cons, List.find?_nil]
    by_cases htp : t = pi
    · subst htp; simp
    · have hne : (pi == t) = false := beq_false_of_ne (Ne.symm htp)
      have hne2 : (t == pi) = false := beq_false_of_ne htp
      simp [hne, hne2]
  | cons c cs ih =>
    have hcLt : c.1 < pi := hFresh c (by simp)
    have ih' := ih (fun x hx => hFresh x (by simp [hx]))
    simp only [List.cons_append, List.find?_cons]
    by_cases hct : c.1 = t
    · have hb1 : (c.1 == t) = true := beq_iff_eq.mpr hct
      have hb2 : (t == pi) = false := beq_false_of_ne (by omega)
      simp [hb1, hb2]
    · have hb1 : (c.1 == t) = false := beq_false_of_ne hct
      simp only [hb1]
      exact ih'

private theorem fd_piVal_set_next {curPv : List (BitVec 32)} {accPc : List (Nat × Bool)}
    {I0 : Nat} {pi32 val32 : UInt32}
    (hLen : curPv.length = I0) (hPi : pi32.toNat < I0) (hVal : val32 = 0 ∨ val32 = 1)
    (hFresh : ∀ c ∈ accPc, c.1 < pi32.toNat)
    (hPref : ∀ t < I0, curPv.getD t 0#32 =
      match piConstLookup accPc.reverse t with
      | some true => 1#32 | some false => 0#32 | none => fdNone32) :
    ∀ t < I0, (curPv.set pi32.toNat val32.toBitVec).getD t 0#32 =
      match piConstLookup ((pi32.toNat, val32 == 1) :: accPc).reverse t with
      | some true => 1#32 | some false => 0#32 | none => fdNone32 := by
  intro t ht
  rw [List.reverse_cons, piConstLookup_append_fresh
    (fun c hc => hFresh c (List.mem_reverse.mp hc)) t]
  have hPiL : pi32.toNat < curPv.length := by omega
  by_cases htp : t = pi32.toNat
  · subst htp
    have htL : pi32.toNat < (curPv.set pi32.toNat val32.toBitVec).length := by simp [hLen, hPi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htL, Option.getD_some,
      List.getElem_set_self (by simp [hLen, hPi])]
    simp only [beq_self_eq_true, ↓reduceIte]
    rcases hVal with rfl | rfl <;> simp
  · have hne : (t == pi32.toNat) = false := beq_false_of_ne htp
    have htL : t < (curPv.set pi32.toNat val32.toBitVec).length := by simp [hLen, ht]
    have htO : t < curPv.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htL, Option.getD_some,
      List.getElem_set_ne (by omega)]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hp := hPref t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htO, Option.getD_some] at hp
    exact hp

private theorem fd_piVal_eq_of_getD {curPv : List (BitVec 32)} {rm : RMap} {I0 : Nat}
    (hLen : curPv.length = I0)
    (hAll : ∀ t < I0, curPv.getD t 0#32 =
      match piConstLookup rm.piConsts t with
      | some true => 1#32 | some false => 0#32 | none => fdNone32) :
    curPv = fdPiValList rm I0 := by
  apply List.ext_getElem (by simp [fdPiValList, hLen])
  intro t ht1 ht2
  have ht : t < I0 := by omega
  have h := hAll t ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some] at h
  simp only [fdPiValList, List.getElem_ofFn]
  exact h

private theorem fd_r1_eq_of_getD {curR1 : List (BitVec 32)} {rm : RMap} {I0 L0 L1 : Nat}
    (hLen : curR1.length = L1) (hSz : rm.entries.size = L1)
    (hAll : ∀ t < L1, curR1.getD t 0#32 = (fdRemap1LatchList I0 L0 rm).getD t 0#32) :
    curR1 = fdRemap1LatchList I0 L0 rm := by
  apply List.ext_getElem (by simp [fdRemap1LatchList, hLen, hSz])
  intro t ht1 ht2
  have ht : t < L1 := by omega
  have h := hAll t ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some] at h
  exact h

private theorem fd_set_getD_eq {xs : List (BitVec 32)} {idx : Nat} {v : BitVec 32}
    {f : Nat → BitVec 32}
    (hIdx : idx < xs.length) (k : Nat) (hk : k < idx + 1)
    (hPrev : ∀ t < idx, xs.getD t 0#32 = f t) (hCur : v = f idx) :
    (xs.set idx v).getD k 0#32 = f k := by
  have hkL : k < (xs.set idx v).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some]
  by_cases hkt : k < idx
  · rw [List.getElem_set_ne (by omega)]
    have hPrev' := hPrev k hkt
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      at hPrev'
  · have hke : k = idx := by omega
    subst hke
    rw [List.getElem_set_self (by omega), hCur]

private theorem countFreeBefore_le_nFree (entries : Array RMapEntry) (j : Nat)
    (hj : j ≤ entries.size) :
    countFreeBefore entries j ≤ countFreeBefore entries entries.size := by
  unfold countFreeBefore
  have hTake : entries.toList.take entries.size =
      entries.toList.take j ++ (entries.toList.drop j).take (entries.size - j) := by
    rw [← List.take_append_drop j (entries.toList.take entries.size),
      List.take_take, Nat.min_eq_left hj, List.drop_take]
  have hFold : ∀ (l : List RMapEntry) (a : Nat),
      a ≤ l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) a := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons]
      cases x
      · exact ih a
      · exact ih a
      · exact Nat.le_trans (by omega) (ih (a + 1))
  rw [hTake, List.foldl_append]
  exact hFold _ _

private theorem nat_two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero => simp
  | succ k =>
    have h1tb : (1 : Nat).testBit (k + 1) = false := by simp [Nat.testBit_succ]
    rw [Nat.testBit_xor, h1tb, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
      show (2 * n + 1) / 2 = n by omega, show (2 * n) / 2 = n by omega]

private theorem u32_xor_one_of_even {x : Nat} (hx : 2 * x + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 (2 * x) ^^^ 1#32).toNat = 2 * x + 1 := by
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), nat_two_mul_xor_one]

private theorem fd_fill_tables_r1_target {s : FdCtxState} {rm : RMap} {hdr0 hdr1 : AigerHdr}
    {freeK j : BitVec 32} {w : UInt32}
    (hI0 : s.I0.toNat = hdr0.I) (hL0 : s.L0.toNat = hdr0.L)
    (hMaxN : hdr0.I + hdr0.L + rm.nFree + 1 + (hdr0.A + hdr1.A) < 67108864)
    (hRmSz : rm.entries.size = hdr1.L) (hjLt : j.toNat < hdr1.L)
    (hFreeK : freeK.toNat = countFreeBefore rm.entries j.toNat)
    (hOkW : (w ≠ rmapFree ∧ w ≠ rmapConst0 ∧ w ≠ rmapConst1) → (w >>> 1).toNat < hdr0.L)
    (hEntJ : rm.entries.getD j.toNat .free =
      if w == rmapFree then .free
      else if w == rmapConst0 then .constVal false
      else if w == rmapConst1 then .constVal true
      else .goldBit (w >>> 1).toNat ((w &&& 1) != 0)) :
    (fdRemap1LatchList hdr0.I hdr0.L rm).getD j.toNat 0#32 =
      if w == rmapFree then 2#32 * (s.I0 + s.L0 + 1#32 + freeK)
      else if w == rmapConst0 then 0#32
      else if w == rmapConst1 then 1#32
      else 2#32 * (s.I0 + 1#32 + (w.toBitVec >>> 1#32)) ^^^ (w.toBitVec &&& 1#32) := by
  have hjF : j.toNat < (fdRemap1LatchList hdr0.I hdr0.L rm).length := by
    simp [fdRemap1LatchList, hRmSz, hjLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjF, Option.getD_some]
  simp only [fdRemap1LatchList, List.getElem_ofFn]
  have hRmGet : rm.entries[j.toNat]'(by omega) = rm.entries.getD j.toNat .free := by
    simp [Array.getD, show j.toNat < rm.entries.size by omega]
  rw [hRmGet, hEntJ]
  by_cases hwF : w = rmapFree
  · have hbF : (w == rmapFree) = true := beq_iff_eq.mpr hwF
    simp only [hbF, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hBdFree : 2 * (hdr0.I + hdr0.L + 1 + freeK.toNat) < 2 ^ 32 := by
      have h1 : freeK.toNat ≤ rm.nFree := by
        rw [hFreeK]; exact countFreeBefore_le_nFree rm.entries j.toNat (by omega)
      omega
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
    wnf; omega
  · have hbF : (w == rmapFree) = false := beq_false_of_ne hwF
    simp only [hbF, Bool.false_eq_true, ↓reduceIte]
    by_cases hw0 : w = rmapConst0
    · simp [hw0]
    · have hb0 : (w == rmapConst0) = false := beq_false_of_ne hw0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      by_cases hw1 : w = rmapConst1
      · simp [hw1]
      · have hb1 : (w == rmapConst1) = false := beq_false_of_ne hw1
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        have hIdxLt : (w >>> 1).toNat < hdr0.L := hOkW ⟨hwF, hw0, hw1⟩
        have hBdGold : 2 * (hdr0.I + 1 + (w >>> 1).toNat) + 1 < 2 ^ 32 := by omega
        have hInv : ((w &&& 1) != 0) = ((w.toBitVec &&& 1#32) = 1#32) := by
          have h01 : (w.toBitVec &&& 1#32) = 0#32 ∨ (w.toBitVec &&& 1#32) = 1#32 := by
            have hlt : (w.toBitVec &&& 1#32).toNat < 2 := by
              rw [BitVec.toNat_and]; exact Nat.and_lt_two_pow (n := 1) _ (by decide)
            have h01' : (w.toBitVec &&& 1#32).toNat = 0 ∨
                (w.toBitVec &&& 1#32).toNat = 1 := by omega
            rcases h01' with h0 | h1
            · left; exact BitVec.eq_of_toNat_eq h0
            · right; exact BitVec.eq_of_toNat_eq h1
          rcases h01 with h0 | h1
          · have hU : w &&& 1 = 0 := UInt32.eq_of_toBitVec_eq h0; simp [hU, h0]
          · have hU : w &&& 1 = 1 := UInt32.eq_of_toBitVec_eq h1; simp [hU, h1]
        apply BitVec.eq_of_toNat_eq
        have hSr : (w.toBitVec >>> 1#32).toNat = (w >>> 1).toNat := rfl
        have hMul : (2#32 * (s.I0 + 1#32 + (w.toBitVec >>> 1#32))).toNat =
            2 * (hdr0.I + 1 + (w >>> 1).toNat) := by
          rw [bv32_two_mul_add1, hI0, hSr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self _) hBdGold)]
        rw [BitVec.toNat_xor, hMul]
        by_cases hb : (w &&& 1) != 0
        · simp only [hb, ↓reduceIte]
          have hBit1 : (w.toBitVec &&& 1#32) = 1#32 := hInv.mp hb
          rw [hBit1, UInt32.toNat_toBitVec, UInt32.toNat_xor,
            UInt32.toNat_ofNat', BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 * (hdr0.I + 1 + (w >>> 1).toNat) < 2 ^ 32)]
          rfl
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have hBit0 : (w.toBitVec &&& 1#32) = 0#32 := by
            have hlt : (w.toBitVec &&& 1#32).toNat < 2 := by
              rw [BitVec.toNat_and]; exact Nat.and_lt_two_pow (n := 1) _ (by decide)
            have h01' : (w.toBitVec &&& 1#32).toNat = 0 ∨
                (w.toBitVec &&& 1#32).toNat = 1 := by omega
            rcases h01' with h0 | h1
            · exact BitVec.eq_of_toNat_eq h0
            · exact absurd (hInv.mpr (BitVec.eq_of_toNat_eq h1)) hb
          rw [hBit0, UInt32.toNat_toBitVec, UInt32.toNat_xor, UInt32.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega : 2 * (hdr0.I + 1 + (w >>> 1).toNat) < 2 ^ 32)]
          simp

private theorem countFreeBefore_le_self (entries : Array RMapEntry) (j : Nat) :
    countFreeBefore entries j ≤ j := by
  unfold countFreeBefore
  have hFold : ∀ (l : List RMapEntry) (a : Nat),
      l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) a ≤ a + l.length := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, List.length_cons]
      cases x <;> exact Nat.le_trans (ih _) (by dsimp only; omega)
  exact Nat.le_trans (hFold _ 0) (by simpa using (List.length_take_le (i := j)
    (l := entries.toList)))

private theorem countFreeBefore_step_of_eq {entries : Array RMapEntry} {j : Nat} {w : UInt32}
    (hj : j < entries.size)
    (hEnt : entries.getD j .free =
      if w == rmapFree then .free else if w == rmapConst0 then .constVal false
      else if w == rmapConst1 then .constVal true
      else .goldBit (w >>> 1).toNat ((w &&& 1) != 0)) :
    countFreeBefore entries (j + 1) =
      countFreeBefore entries j + (if w == rmapFree then 1 else 0) := by
  unfold countFreeBefore
  have hjRm : j < entries.toList.length := by simpa using hj
  rw [List.take_succ_eq_append_getElem hjRm, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hg : entries.toList[j] = entries.getD j .free := by
    unfold Array.getD; simp only [hj, ↓reduceDIte]; rfl
  rw [hg, hEnt]
  by_cases hwF : w = rmapFree
  · have hbt : (w == rmapFree) = true := beq_iff_eq.mpr hwF
    simp [hbt]
  · have hbf : (w == rmapFree) = false := beq_false_of_ne hwF
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hw0 : w = rmapConst0 <;> by_cases hw1 : w = rmapConst1
    · have h0t : (w == rmapConst0) = true := beq_iff_eq.mpr hw0; simp [h0t]
    · have h0t : (w == rmapConst0) = true := beq_iff_eq.mpr hw0; simp [h0t]
    · have h0f : (w == rmapConst0) = false := beq_false_of_ne hw0
      have h1t : (w == rmapConst1) = true := beq_iff_eq.mpr hw1
      simp [h0f, h1t]
    · have h0f : (w == rmapConst0) = false := beq_false_of_ne hw0
      have h1f : (w == rmapConst1) = false := beq_false_of_ne hw1
      simp [h0f, h1f]

private theorem parseRMap_empty_destruct {I0 L0 L1 : Nat} {rm : RMap}
    (h : parseRMap [] I0 L0 L1 = some rm) :
    rm = { entries := Array.ofFn (n := L1) fun j => .goldBit j.val false, piConsts := [] } ∧
      L0 = L1 := by
  unfold parseRMap at h
  simp only [List.isEmpty_nil, ↓reduceIte] at h
  split at h
  · rename_i hLEq; cases h; exact ⟨rfl, beq_iff_eq.mp hLEq⟩
  · cases h

private def fdFillRtail (s : FdCtxState) (cx : BitVec 64)
    (cec2Bs : List UInt8) (lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
    (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
  region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
    (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
  region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
    (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
  array (t := i32) s.lnxt0 lnxt0 ⋆
  region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
    (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
  array (t := i32) s.out0 out0 ⋆
  region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
    (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
  array (t := i32) s.lnxt1 lnxt1 ⋆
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

private theorem nat_sub_add1_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by omega

private theorem sep_pull (Q P R : Mem 64 → Prop) : P ⋆ (Q ⋆ R) = Q ⋆ (P ⋆ R) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

private theorem fdArenaMem_frame_fill (s : FdCtxState) (cx : BitVec 64)
    (rmapBs cec2Bs : List UInt8) (lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (R : Mem 64 → Prop) :
    ∃ Rrem,
      ∀ (pi' r1' : List (BitVec 32)),
        (bytesMem s.rmap_ptr rmapBs ⋆
          fdArenaMem s cx cec2Bs pi' r1' lnxt0 out0 lnxt1 out1 ⋆ R) =
        (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val pi' ⋆
          array (t := i32) s.remap1_latch r1' ⋆ bytesMem s.rmap_ptr rmapBs ⋆
          bytesMem s.work_ptr cec2Bs ⋆ Rrem) := by
  refine ⟨fdFillRtail s cx cec2Bs lnxt0 out0 lnxt1 out1 R, fun pi' r1' => ?_⟩
  unfold fdArenaMem fdFillRtail; dsimp only
  rw [fdCtxMem_eq_At]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (bytesMem s.work_ptr cec2Bs)]
  simp only [sep_pull (bytesMem s.rmap_ptr rmapBs)]
  simp only [sep_pull (array (t := i32) s.remap1_latch r1')]
  simp only [sep_pull (array (t := i32) s.pi_val pi')]
  simp only [sep_pull (Eq ((toFdCtx s).At cx))]

private theorem fd_pc_off_bds {hdrL k pcLen rmLen : Nat}
    (hk : k < pcLen) (hRm : rmLen = 16 + 4 * hdrL + 8 * pcLen) :
    16 + 4 * hdrL + 8 * k + 4 ≤ rmLen ∧ 16 + 4 * hdrL + 8 * k + 8 ≤ rmLen := by
  exact ⟨by omega, by omega⟩

private theorem fd_r1_off_bd {hdrL j pcLen rmLen : Nat}
    (hj : j < hdrL) (hRm : rmLen = 16 + 4 * hdrL + 8 * pcLen) :
    16 + 4 * j + 4 ≤ rmLen := by omega

private theorem fd_hdr_part_le28 {m i l a : Nat}
    (hMax : m ≤ 0x03FFFFFE) (hSum : m = i + l + a) : i ≤ 2 ^ 28 ∧ l ≤ 2 ^ 28 :=
  ⟨by omega, by omega⟩

private theorem fd_fill_tables_pc_loop (Γ : Env) (hRd : Γ.Has "fd_rd32" fdRd32Spec)
    {cx : BitVec 64} {s : FdCtxState} {rmapBs cec2Bs : List UInt8}
    {curPv : List (BitVec 32)} {hdr0 hdr1 : AigerHdr} {rm : RMap} {Rrem : Mem 64 → Prop}
    {mL : Mem 64} {Q : Tup Val [] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hLen : curPv.length = hdr0.I)
    (hPvNone : ∀ t < hdr0.I, curPv.getD t 0#32 = fdNone32)
    (hNP : s.n_pi_const.toNat = rm.piConsts.length)
    (_hRmLen : s.rmap_len.toNat = rmapBs.length)
    (hRmLenEq : rmapBs.length = 16 + 4 * hdr1.L + 8 * rm.piConsts.length)
    (hL1 : s.L1.toNat = hdr1.L)
    (hPc : parseRMapPiConstsAux rmapBs hdr0.I rm.piConsts.length
      (16 + 4 * hdr1.L) none [] = some (rm.piConsts, rmapBs.length))
    (hQ' : ∀ m', (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
      bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆ Rrem) m' → Q () m')
    (hm : (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val curPv ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
      bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆ Rrem) mL) :
    wp Γ Q X
      (Expr.group (sig := [([i32] : List Ty)])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 184)) fun p_1 =>
                Expr.load i32 (Arg.var p_1.fst) fun ld =>
                  Expr.let_ (op2 (.cmp .ult i32 .bool (by rfl)) (Arg.var p.fst) (Arg.var ld))
                    fun p_2 =>
                    Expr.jnz (Arg.var p_2.fst)
                      (Expr.let_ (op2 (.add i64) (Arg.var s.rmap_ptr)
                        (Arg.var (16#64 + 4#64 * BitVec.setWidth 64 s.L1))) fun p_3 =>
                        Expr.let_ (op1 (.zext 32 64) (Arg.var p.fst)) fun p_4 =>
                          Expr.let_ (op2 (.mul i64) (Arg.imm 8) (Arg.var p_4.fst)) fun p_5 =>
                            Expr.let_ (op2 (.add i64) (Arg.var p_3.fst) (Arg.var p_5.fst))
                              fun p_6 =>
                              Expr.call "fd_rd32" (as := [i64]) (bs := [i32])
                                (Arg.var p_6.fst, PUnit.unit) fun p_7 =>
                                Expr.let_ (op2 (.add i64) (Arg.var s.rmap_ptr)
                                  (Arg.var (16#64 + 4#64 * BitVec.setWidth 64 s.L1))) fun p_8 =>
                                  Expr.let_ (op1 (.zext 32 64) (Arg.var p.fst)) fun p_9 =>
                                    Expr.let_ (op2 (.mul i64) (Arg.imm 8) (Arg.var p_9.fst))
                                      fun p_10 =>
                                      Expr.let_ (op2 (.add i64) (Arg.var p_8.fst)
                                        (Arg.var p_10.fst)) fun p_11 =>
                                        Expr.let_ (op2 (.add i64) (Arg.var p_11.fst) (Arg.imm 4))
                                          fun p_12 =>
                                          Expr.call "fd_rd32" (as := [i64]) (bs := [i32])
                                            (Arg.var p_12.fst, PUnit.unit) fun p_13 =>
                                            Expr.let_ (op1 (.zext 32 64) (Arg.var p_7.fst))
                                              fun p_14 =>
                                              Expr.let_ (op2 (.mul i64) (Arg.var p_14.fst)
                                                (Arg.imm 4)) fun p_15 =>
                                                Expr.let_ (op2 (.add i64) (Arg.var s.pi_val)
                                                  (Arg.var p_15.fst)) fun p_16 =>
                                                  Expr.store (Arg.var p_13.fst) (Arg.var p_16.fst)
                                                    (Expr.let_ (op2 (.add i32) (Arg.var p.fst)
                                                      (Arg.imm 1)) fun p =>
                                                      Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                      (Expr.ret PUnit.unit))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))) mL := by
  let pcBase := 16 + 4 * hdr1.L
  sym =>
    fsteps_nogrp
    floop (k : BitVec 32) ghost (curPv2 : List (BitVec 32))
        (accPc : List (Nat × Bool)) (prevOpt : Option Nat)
      inv
        (hK : k.toNat ≤ rm.piConsts.length)
        (hPvL : curPv2.length = hdr0.I)
        (hAccPc : accPc.length = k.toNat)
        (hPrevNone : prevOpt = none → accPc = [])
        (hMaxPrev : ∀ c ∈ accPc, ∀ p, prevOpt = some p → c.1 ≤ p)
        (hPcAux : parseRMapPiConstsAux rmapBs hdr0.I
          (rm.piConsts.length - k.toNat) (pcBase + 8 * k.toNat)
          prevOpt accPc = some (rm.piConsts, rmapBs.length))
        (hPvPref : ∀ t < hdr0.I, curPv2.getD t 0#32 =
          match piConstLookup accPc.reverse t with
          | some true => 1#32 | some false => 0#32 | none => fdNone32)
      mem (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val curPv2 ⋆
        array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
        bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆ Rrem)
      decreasing (rm.piConsts.length - k.toNat)
    · fsteps_nogrp
      ftactic =>
        refine ⟨(curPv, [], none), Nat.zero_le _, hLen, rfl, fun _ => rfl,
          fun _ hc => by simp at hc, ?_, ?_, by framecalc using hm⟩
        · simpa [pcBase] using hPc
        · intro t ht; rw [hPvNone t ht]; simp [piConstLookup]
    · fsteps_nogrp
      · tactic =>
          have hkLt : k.toNat < rm.piConsts.length :=
            hNP ▸ BitVec.lt_def.mp ‹k < s.n_pi_const›
          obtain ⟨pi32, val32, hr1, hr2, hPiLt, hVal01, hMono, hPcNext⟩ :=
            parseRMapPiConstsAux_step_some hkLt hPcAux
          obtain ⟨hOff1, hOff2⟩ := fd_pc_off_bds hkLt hRmLenEq
          have hr1' := fdRd32At_drop_zero rmapBs (pcBase + 8 * k.toNat) hOff1
          have hr2' := fdRd32At_drop_zero rmapBs (pcBase + 8 * k.toNat + 4) hOff2
          rw [hr1'] at hr1; rw [hr2'] at hr2
          have hPiEq : fdRd32At (rmapBs.drop (pcBase + 8 * k.toNat)) 0 = pi32 := by
            cases hr1; rfl
          have hValEq : fdRd32At (rmapBs.drop (pcBase + 8 * k.toNat + 4)) 0 = val32 := by
            cases hr2; rfl
          have hPtr1 :
              s.rmap_ptr + (16#64 + 4#64 * BitVec.setWidth 64 s.L1) +
                8#64 * BitVec.setWidth 64 k =
                s.rmap_ptr + BitVec.ofNat 64 (pcBase + 8 * k.toNat) := by
            dsimp only [pcBase]; rw [← hL1]; exact bv64_ptr_off_16_4_8 _ _ _
          have hPtr2 :
              s.rmap_ptr + (16#64 + 4#64 * BitVec.setWidth 64 s.L1) +
                8#64 * BitVec.setWidth 64 k + 4#64 =
                s.rmap_ptr + BitVec.ofNat 64 (pcBase + 8 * k.toNat + 4) := by
            dsimp only [pcBase]; rw [← hL1]; exact bv64_ptr_off_16_4_8_4 _ _ _
          rw [bytesMem_slice s.rmap_ptr rmapBs (off := pcBase + 8 * k.toNat)
            (len := 4) hOff1, ← hPtr1, ← hPtr2] at hm
          have hL1d : 4 ≤ ((rmapBs.drop (pcBase + 8 * k.toNat)).take 4).length := by
            rw [List.length_take, List.length_drop,
              Nat.min_eq_left (Nat.le_sub_of_add_le' hOff1)]
            exact Nat.le_refl 4
          have hL2d : 4 ≤ (rmapBs.drop (pcBase + 8 * k.toNat + 4)).length := by
            rw [List.length_drop]; exact Nat.le_sub_of_add_le' hOff2
          have hPiIdxEq :
              (fdRd32At ((rmapBs.drop (pcBase + 8 * k.toNat)).take 4) 0).toBitVec =
                pi32.toBitVec := by
            rw [fdRd32At_take4, hPiEq]
          have hPiBd :
              (fdRd32At ((rmapBs.drop (pcBase + 8 * k.toNat)).take 4)
                0).toBitVec.toNat < hdr0.I := by
            rw [hPiIdxEq]; exact hPiLt
          have hPiCur :
              (fdRd32At ((rmapBs.drop (pcBase + 8 * k.toNat)).take 4)
                0).toBitVec.toNat < curPv2.length := by
            rw [hPvL]; exact hPiBd
          sym =>
            fcall hRd
            fsteps_nogrp
            fcall hRd
            fsteps_nogrp
            ftactic =>
              rename_i curPv' hPvEq _ hmPost
              have hkLt32 : k.toNat + 1 < 2 ^ 32 :=
                Nat.lt_of_le_of_lt hkLt (hNP ▸ s.n_pi_const.isLt)
              have hkAdd : (k + 1).toNat = k.toNat + 1 := bv32_add1_toNat hkLt32
              have hFresh : ∀ c ∈ accPc, c.1 < pi32.toNat := by
                intro c hc
                cases hPrev : prevOpt with
                | none =>
                  have hEmp := hPrevNone hPrev
                  simp [hEmp] at hc
                | some p =>
                  exact Nat.lt_of_le_of_lt (hMaxPrev c hc p hPrev) (hMono p hPrev)
              refine ⟨(curPv', (pi32.toNat, val32 == 1) :: accPc, some pi32.toNat),
                ⟨by rw [hkAdd]; exact Nat.succ_le_of_lt hkLt, by rw [hPvEq]; simp [hPvL],
                 by rw [List.length_cons, hAccPc, hkAdd], (fun h => by cases h), ?_,
                 by rw [hkAdd]; exact hPcNext, ?_, ?_⟩,
                by rw [hkAdd]; exact nat_sub_add1_lt hkLt⟩
              · intro c hc p hp
                simp only [Option.some.injEq] at hp
                subst hp
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact Nat.le_refl _
                · exact Nat.le_of_lt (hFresh c hc')
              · have hValIdx :
                    (fdRd32At (rmapBs.drop (pcBase + 8 * k.toNat + 4)) 0).toBitVec =
                      val32.toBitVec := by
                  rw [hValEq]
                rw [hPvEq, show 16 + 4 * hdr1.L = pcBase from rfl, fdRd32At_take4, hPiEq, hValIdx]
                exact fd_piVal_set_next hPvL hPiLt hVal01 hFresh hPvPref
              · rw [bytesMem_slice s.rmap_ptr rmapBs (off := pcBase + 8 * k.toNat)
                  (len := 4) hOff1, ← hPtr1, ← hPtr2]
                framecalc using hmPost
      · tactic =>
          have hkEq : k.toNat = rm.piConsts.length :=
            Nat.le_antisymm hK (Nat.le_of_not_lt
              (hNP ▸ fun hlt => ‹¬ k < s.n_pi_const› (BitVec.lt_def.mpr hlt)))
          have hAccEq : accPc.reverse = rm.piConsts := by
            rw [hkEq, Nat.sub_self] at hPcAux
            unfold parseRMapPiConstsAux at hPcAux
            have hPair := Option.some.inj hPcAux
            simp only [Prod.mk.injEq] at hPair
            exact hPair.1
          have hPvFin : curPv2 = fdPiValList rm hdr0.I :=
            fd_piVal_eq_of_getD hPvL (by simpa [hAccEq] using hPvPref)
          rw [hPvFin] at hm
          exact hm

/-- FrameCalc V2 WP soundness for `fd_fill_tables`. -/
public theorem fd_fill_tables_wp (Γ : Env) (hRd : Γ.Has "fd_rd32" fdRd32Spec) :
    ∀ xs m Q X, fdFillTablesSpec xs m Q X → Func.wp Γ fd_fill_tables_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
      hdr0, hdr1, rm, aig0Bs, aig1Bs, R, hInit, hm, hQ⟩
  rcases hInit.1 with ⟨_, hHdr0⟩
  rcases hInit.2.1 with ⟨_, hHdr1⟩
  have t2 := hInit.2.2
  have hRmap := t2.1
  have t6 := t2.2.2.2.2
  have hI0 := t6.2.1
  have hL0 := t6.2.2.1
  have t11 := t6.2.2.2.2.2
  have hL1 := t11.2.2.1
  have t18 := t11.2.2.2.2.2.2.2
  have hNP := t18.1
  have hNPiM := t18.2.1
  have hNGM := t18.2.2.1
  have hMaxN := t18.2.2.2.2.2.1
  have t26 := t18.2.2.2.2.2.2.2.2
  have hPiLen := t26.1
  have hR1Len := t26.2.1
  have hLay := t26.2.2.2.2.2.2
  have hRmLen := hLay.2.2.1
  have hRmNw := hLay.2.2.2.2.2.2.2.1
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, hM1Sum⟩
  clear hInit t2 t6 t11 t18 t26 hLay hHdr0 hHdr1
  have hRmWf := parseRMap_wf hRmap
  have hRmSz : rm.entries.size = hdr1.L := hRmWf.entries_sz
  unfold aigerMaxM at hM0Max hM1Max
  obtain ⟨hI0Max, hL0Max'⟩ := fd_hdr_part_le28 hM0Max hM0Sum
  obtain ⟨_, hL1Max'⟩ := fd_hdr_part_le28 hM1Max hM1Sum
  have hMaxN' : hdr0.I + hdr0.L + rm.nFree + 1 + (hdr0.A + hdr1.A) < 67108864 := by
    rw [← hNPiM, ← hNGM]; exact hMaxN
  clear hNPiM hNGM hMaxN hM0Max hM0Sum hM1Max hM1Sum
  obtain ⟨Rrem, hFr⟩ := fdArenaMem_frame_fill s cx rmapBs cec2Bs lnxt0 out0 lnxt1 out1 R
  have hm0 : (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val piVal ⋆
      bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆ Rrem) m := by
    rw [hFr piVal r1Latch] at hm; framecalc using hm
  have hQ' : ∀ (m' : Mem 64),
      (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
        array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
        bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆ Rrem) m' →
      Q () m' := by
    intro m' hm'
    exact hQ m' ((hFr _ _).symm ▸ hm')
  clear hm hQ hFr lnxt0 out0 lnxt1 out1
  obtain ⟨Rloop, hRloop⟩ : ∃ rl, rl = (bytesMem s.rmap_ptr rmapBs ⋆
      bytesMem s.work_ptr cec2Bs ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rrem) :=
    ⟨_, rfl⟩
  sym =>
    fsteps_nogrp
    floop (i : BitVec 32) ghost (curPv : List (BitVec 32))
      inv
        (hI : i.toNat ≤ hdr0.I)
        (hLen : curPv.length = hdr0.I)
        (hPref : ∀ t < i.toNat, curPv.getD t 0#32 = fdNone32)
      mem (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val curPv ⋆ Rloop)
      decreasing (hdr0.I - i.toNat)
    · fsteps_nogrp
      ftactic =>
        refine ⟨piVal, Nat.zero_le _, hPiLen, fun _ ht => absurd ht (Nat.not_lt_zero _), ?_⟩
        rw [hRloop]; framecalc using hm0
    · fsteps_nogrp
      · ftactic =>
          rename_i curPv' hCurEq _ hmPost
          have hiLt : i.toNat < hdr0.I := hI0 ▸ BitVec.lt_def.mp ‹i < s.I0›
          have hIAdd : (i + 1).toNat = i.toNat + 1 :=
            bv32_add1_toNat (Nat.lt_of_le_of_lt (hI0 ▸ hiLt) s.I0.isLt)
          refine ⟨curPv', ⟨by rw [hIAdd]; exact Nat.succ_le_of_lt hiLt,
            by rw [hCurEq]; simp [hLen], ?_,
            by framecalc using hmPost⟩, by rw [hIAdd]; exact nat_sub_add1_lt hiLt⟩
          intro t ht
          rw [hIAdd] at ht
          rw [hCurEq]
          exact fd_set_getD_eq (hLen.symm ▸ hiLt) t ht hPref rfl
      · tactic =>
          have hiEq : i.toNat = hdr0.I :=
            Nat.le_antisymm hI (Nat.le_of_not_lt
              (hI0 ▸ fun hlt => ‹¬ i < s.I0› (BitVec.lt_def.mpr hlt)))
          have hPvNone : ∀ t < hdr0.I, curPv.getD t 0#32 = fdNone32 := by simpa [hiEq] using hPref
          have hrZ : rmapBs.length = 0 := by rw [← hRmLen, ‹s.rmap_len = 0#64›]; rfl
          have hEmpty : rmapBs = [] := List.eq_nil_of_length_eq_zero hrZ
          rcases parseRMap_empty_destruct (hEmpty ▸ hRmap) with ⟨hRmVal, hLEq⟩
          have hPvEq : curPv = fdPiValList rm hdr0.I :=
            fd_piVal_eq_of_getD hLen fun t ht => by
              rw [hPvNone t ht, hRmVal]; simp [piConstLookup]
          sym =>
            floop (j : BitVec 32) ghost (curR1 : List (BitVec 32))
              inv
                (hJ : j.toNat ≤ hdr1.L)
                (hR1L : curR1.length = hdr1.L)
                (hR1Pref : ∀ t < j.toNat, curR1.getD t 0#32 =
                  (BitVec.ofNat 32 (2 * (hdr0.I + 1 + t))))
              mem (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val curPv ⋆
                array (t := i32) s.remap1_latch curR1 ⋆
                bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆ Rrem)
              decreasing (hdr1.L - j.toNat)
            · fsteps_nogrp
              ftactic =>
                refine ⟨r1Latch, Nat.zero_le _, hR1Len,
                  fun _ ht => absurd ht (Nat.not_lt_zero _), ?_⟩
                rw [hRloop] at hm; framecalc using hm
            · fsteps_nogrp
              · ftactic =>
                  rename_i curR1' hR1Eq _ hmPost
                  have hjLt : j.toNat < hdr1.L := hL1 ▸ BitVec.lt_def.mp ‹j < s.L1›
                  have hJAdd : (j + 1).toNat = j.toNat + 1 :=
                    bv32_add1_toNat (Nat.lt_of_le_of_lt (hL1 ▸ hjLt) s.L1.isLt)
                  have hVal : 2#32 * (s.I0 + 1#32 + j) =
                      BitVec.ofNat 32 (2 * (hdr0.I + 1 + j.toNat)) := by
                    rw [← hI0]; exact bv32_two_mul_add1 _ _
                  refine ⟨curR1', ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hjLt,
                    by rw [hR1Eq]; simp [hR1L], ?_,
                    by framecalc using hmPost⟩, by rw [hJAdd]; exact nat_sub_add1_lt hjLt⟩
                  intro t ht; rw [hJAdd] at ht; rw [hR1Eq]
                  exact fd_set_getD_eq (hR1L.symm ▸ hjLt) t ht hR1Pref hVal
              · tactic =>
                  have hjEq : j.toNat = hdr1.L :=
                    Nat.le_antisymm hJ (Nat.le_of_not_lt
                      (hL1 ▸ fun hlt => ‹¬ j < s.L1› (BitVec.lt_def.mpr hlt)))
                  have hR1Eq : curR1 = fdRemap1LatchList hdr0.I hdr0.L rm :=
                    fd_r1_eq_of_getD hR1L hRmSz fun t ht => by
                      have hp := hR1Pref t (hjEq.symm ▸ ht)
                      rw [hp, hRmVal, fdRemap1LatchList, List.getD_eq_getElem?_getD,
                        List.getElem?_ofFn]
                      have htFn : t < (Array.ofFn (n := hdr1.L) fun j =>
                          RMapEntry.goldBit j.val false).size := by simpa using ht
                      simp only [htFn, ↓reduceDIte, Option.getD_some, Array.getElem_ofFn,
                        Bool.false_eq_true, ↓reduceIte, UInt32.xor_zero]
                      rfl
                  rw [hPvEq, hR1Eq] at hm
                  exact hm
      · tactic =>
          have hiEq : i.toNat = hdr0.I :=
            Nat.le_antisymm hI (Nat.le_of_not_lt
              (hI0 ▸ fun hlt => ‹¬ i < s.I0› (BitVec.lt_def.mpr hlt)))
          have hPvNone : ∀ t < hdr0.I, curPv.getD t 0#32 = fdNone32 := by simpa [hiEq] using hPref
          have hrNz : rmapBs.length ≠ 0 := fun hz =>
            ‹¬ s.rmap_len = 0#64› (BitVec.eq_of_toNat_eq (by simp [hRmLen, hz]))
          obtain ⟨hRmLenEq, _, hEnt, hPc⟩ := parseRMap_destruct_some hrNz hRmap
          have hRmNw' := hRmNw ‹s.rmap_len ≠ 0#64›
          sym =>
            floop (freeK : BitVec 32) (j : BitVec 32) ghost (curR1 : List (BitVec 32))
                (acc : Array RMapEntry)
              inv
                (hJ : j.toNat ≤ hdr1.L)
                (hFreeK : freeK.toNat = countFreeBefore rm.entries j.toNat)
                (hR1L : curR1.length = hdr1.L)
                (hR1Pref : ∀ t < j.toNat, curR1.getD t 0#32 =
                  (fdRemap1LatchList hdr0.I hdr0.L rm).getD t 0#32)
                (hAccSz : acc.size = j.toNat)
                (hAux : parseRMapEntriesAux rmapBs hdr0.L (hdr1.L - j.toNat)
                  (16 + 4 * j.toNat) acc = some (rm.entries, 16 + 4 * hdr1.L))
              mem (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val curPv ⋆
                array (t := i32) s.remap1_latch curR1 ⋆
                bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆ Rrem)
              decreasing (hdr1.L - j.toNat)
            · fsteps_nogrp
              ftactic =>
                refine ⟨(r1Latch, #[]), Nat.zero_le _, rfl, hR1Len,
                  fun _ ht => absurd ht (Nat.not_lt_zero _), rfl, hEnt, ?_⟩
                rw [hRloop] at hm; framecalc using hm
            · fsteps_nogrp
              · tactic =>
                  have hjLt : j.toNat < hdr1.L := hL1 ▸ BitVec.lt_def.mp ‹j < s.L1›
                  obtain ⟨w, hRdW, hOkW, hEntJ, hNextAux⟩ :=
                    parseRMapEntriesAux_step_some hjLt hAccSz hAux
                  have hOff : 16 + 4 * j.toNat + 4 ≤ rmapBs.length :=
                    fd_r1_off_bd hjLt hRmLenEq
                  have hOff0 : 16 + 4 * j.toNat ≤ rmapBs.length :=
                    Nat.le_trans (Nat.le_add_right _ 4) hOff
                  have hRdW' := fdRd32At_drop_zero rmapBs (16 + 4 * j.toNat) hOff
                  rw [hRdW'] at hRdW
                  have hwEq : fdRd32At (rmapBs.drop (16 + 4 * j.toNat)) 0 = w := by
                    cases hRdW; rfl
                  have hPtr : s.rmap_ptr + 16#64 + 4#64 * BitVec.setWidth 64 j =
                      s.rmap_ptr + BitVec.ofNat 64 (16 + 4 * j.toNat) :=
                    bv64_ptr_off_16_4 _ _
                  rw [bytesMem_split s.rmap_ptr rmapBs (off := 16 + 4 * j.toNat)
                    hOff0, ← hPtr] at hm
                  have hLenDrop : 4 ≤ (rmapBs.drop (16 + 4 * j.toNat)).length := by
                    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hOff
                  sym =>
                    fcall hRd
                    fsteps_nogrp
                    tactic =>
                      rw [hPtr, ← bytesMem_split s.rmap_ptr rmapBs
                        (off := 16 + 4 * j.toNat) hOff0] at hm
                      have hFreeLe : freeK.toNat ≤ j.toNat :=
                        hFreeK ▸ countFreeBefore_le_self rm.entries j.toNat
                      have hJAdd : (j + 1).toNat = j.toNat + 1 :=
                        bv32_add1_toNat (Nat.lt_of_le_of_lt (hL1 ▸ hjLt) s.L1.isLt)
                      have hFreeAdd : (freeK + 1#32).toNat = freeK.toNat + 1 :=
                        bv32_add1_toNat' (Nat.lt_of_le_of_lt (Nat.succ_le_succ hFreeLe)
                          (Nat.lt_of_le_of_lt (hL1 ▸ hjLt) s.L1.isLt))
                      have hCountStep : countFreeBefore rm.entries (j.toNat + 1) =
                          countFreeBefore rm.entries j.toNat +
                            (if w == rmapFree then 1 else 0) :=
                        countFreeBefore_step_of_eq (hRmSz ▸ hjLt) hEntJ
                      have hTarget :
                          (fdRemap1LatchList hdr0.I hdr0.L rm).getD j.toNat 0#32 =
                            if w == rmapFree then 2#32 * (s.I0 + s.L0 + 1#32 + freeK)
                            else if w == rmapConst0 then 0#32
                            else if w == rmapConst1 then 1#32
                            else 2#32 * (s.I0 + 1#32 + (w.toBitVec >>> 1#32)) ^^^
                              (w.toBitVec &&& 1#32) :=
                        fd_fill_tables_r1_target hI0 hL0 hMaxN' hRmSz hjLt hFreeK hOkW hEntJ
                      have hjR1L : j.toNat < curR1.length := hR1L.symm ▸ hjLt
                      refine wp_join_group (ts := [i32])
                        (fun (freeK', ()) m' =>
                          ∃ curR1' : List (BitVec 32),
                            freeK'.toNat = countFreeBefore rm.entries (j.toNat + 1) ∧
                            curR1'.length = hdr1.L ∧
                            (∀ t < j.toNat + 1, curR1'.getD t 0#32 =
                              (fdRemap1LatchList hdr0.I hdr0.L rm).getD t 0#32) ∧
                            (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val curPv ⋆
                              array (t := i32) s.remap1_latch curR1' ⋆
                              bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆
                              Rrem) m')
                        ?_ ?_
                      · rintro _ ⟨freeK', ⟨⟩⟩ m' ⟨curR1', hfk', hl', hp', hm'⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine ⟨(curR1', acc.push (if w == rmapFree then .free
                              else if w == rmapConst0 then .constVal false
                              else if w == rmapConst1 then .constVal true
                              else .goldBit (w >>> 1).toNat ((w &&& 1) != 0))),
                              ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hjLt,
                               by rw [hJAdd]; exact hfk', hl',
                               by rw [hJAdd]; exact hp',
                               by rw [Array.size_push, hAccSz, hJAdd],
                               by rw [hJAdd]; exact hNextAux, hm'⟩,
                              by rw [hJAdd]; exact nat_sub_add1_lt hjLt⟩
                      · intro Js hJs
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i curR1' hR1Eq _ hmPost
                              have hwF : w = rmapFree := UInt32.eq_of_toBitVec_eq (by
                                rw [← hwEq]
                                exact ‹(fdRd32At (rmapBs.drop (16 + 4 * j.toNat))
                                  0).toBitVec = 4294967295#32›)
                              refine ⟨curR1',
                                by rw [hCountStep, hwF]; simp [hFreeAdd, hFreeK],
                                by rw [hR1Eq]; simp [hR1L], fun t ht => ?_,
                                by framecalc using hmPost⟩
                              rw [hR1Eq]
                              exact fd_set_getD_eq hjR1L t ht hR1Pref
                                (by rw [hTarget, hwF]; simp)
                          · tactic =>
                              have hwNeF : w ≠ rmapFree := fun h => by
                                apply ‹¬ (fdRd32At (rmapBs.drop (16 + 4 * j.toNat))
                                  0).toBitVec = 4294967295#32›
                                exact hwEq.symm ▸ congrArg UInt32.toBitVec h
                              have hbf : (w == rmapFree) = false := beq_false_of_ne hwNeF
                              refine wp_join_group (ts := [])
                                (fun () m' =>
                                  ∃ curR1' : List (BitVec 32),
                                    curR1'.length = hdr1.L ∧
                                    (∀ t < j.toNat + 1, curR1'.getD t 0#32 =
                                      (fdRemap1LatchList hdr0.I hdr0.L rm).getD t 0#32) ∧
                                    (Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val curPv ⋆
                                      array (t := i32) s.remap1_latch curR1' ⋆
                                      bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆
                                      Rrem) m')
                                ?_ ?_
                              · rintro _ ⟨⟩ m' ⟨curR1', hl', hp', hm'⟩
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine ⟨curR1', by rw [hCountStep, hbf, hFreeK]; simp,
                                      hl', hp', by framecalc using hm'⟩
                              · intro Js2 hJs2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rename_i curR1' hR1Eq _ hmPost
                                      have hw0 : w = rmapConst0 := UInt32.eq_of_toBitVec_eq (by
                                        rw [← hwEq]
                                        exact ‹(fdRd32At (rmapBs.drop (16 + 4 * j.toNat))
                                          0).toBitVec = 4294967294#32›)
                                      refine ⟨curR1', by rw [hR1Eq]; simp [hR1L],
                                        fun t ht => ?_, by framecalc using hmPost⟩
                                      rw [hR1Eq]
                                      exact fd_set_getD_eq hjR1L t ht hR1Pref
                                        (by rw [hTarget, hbf, hw0]; simp)
                                  · tactic =>
                                      have hwNe0 : w ≠ rmapConst0 := fun h => by
                                        apply ‹¬ (fdRd32At (rmapBs.drop (16 + 4 * j.toNat))
                                          0).toBitVec = 4294967294#32›
                                        exact hwEq.symm ▸ congrArg UInt32.toBitVec h
                                      have hb0 : (w == rmapConst0) = false :=
                                        beq_false_of_ne hwNe0
                                      refine wp_join_group (ts := [])
                                        (fun () m' =>
                                          ∃ curR1' : List (BitVec 32),
                                            curR1'.length = hdr1.L ∧
                                            (∀ t < j.toNat + 1, curR1'.getD t 0#32 =
                                              (fdRemap1LatchList hdr0.I
                                                hdr0.L rm).getD t 0#32) ∧
                                            (Eq ((toFdCtx s).At cx) ⋆
                                              array (t := i32) s.pi_val curPv ⋆
                                              array (t := i32) s.remap1_latch curR1' ⋆
                                              bytesMem s.rmap_ptr rmapBs ⋆
                                              bytesMem s.work_ptr cec2Bs ⋆ Rrem) m')
                                        ?_ ?_
                                      · rintro _ ⟨⟩ m' ⟨curR1', hl', hp', hm'⟩
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact ⟨curR1', hl', hp',
                                            by framecalc using hm'⟩
                                      · intro Js3 hJs3
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              rename_i curR1' hR1Eq _ hmPost
                                              have hw1 : w = rmapConst1 :=
                                                UInt32.eq_of_toBitVec_eq (by
                                                  rw [← hwEq]
                                                  exact ‹(fdRd32At
                                                    (rmapBs.drop (16 + 4 * j.toNat))
                                                    0).toBitVec = 4294967293#32›)
                                              refine ⟨curR1', by rw [hR1Eq]; simp [hR1L],
                                                fun t ht => ?_, by framecalc using hmPost⟩
                                              rw [hR1Eq]
                                              exact fd_set_getD_eq hjR1L t ht hR1Pref
                                                (by rw [hTarget, hbf, hb0, hw1]; simp)
                                          · ftactic =>
                                              rename_i curR1' hR1Eq _ hmPost
                                              have hwNe1 : w ≠ rmapConst1 := fun h => by
                                                apply ‹¬ (fdRd32At (rmapBs.drop
                                                  (16 + 4 * j.toNat)) 0).toBitVec =
                                                  4294967293#32›
                                                exact hwEq.symm ▸ congrArg UInt32.toBitVec h
                                              have hb1 : (w == rmapConst1) = false :=
                                                beq_false_of_ne hwNe1
                                              refine ⟨curR1', by rw [hR1Eq]; simp [hR1L],
                                                fun t ht => ?_, by framecalc using hmPost⟩
                                              rw [hR1Eq]
                                              exact fd_set_getD_eq hjR1L t ht hR1Pref
                                                (by rw [hTarget, hbf, hb0, hb1]; simp [hwEq])
              · tactic =>
                  have hjEq : j.toNat = hdr1.L :=
                    Nat.le_antisymm hJ (Nat.le_of_not_lt
                      (hL1 ▸ fun hlt => ‹¬ j < s.L1› (BitVec.lt_def.mpr hlt)))
                  have hR1Eq : curR1 = fdRemap1LatchList hdr0.I hdr0.L rm :=
                    fd_r1_eq_of_getD hR1L hRmSz (by simpa [hjEq] using hR1Pref)
                  rw [hR1Eq] at hm
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact fd_fill_tables_pc_loop Γ hRd hLen hPvNone hNP hRmLen
                        hRmLenEq hL1 hPc hQ' hm

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
