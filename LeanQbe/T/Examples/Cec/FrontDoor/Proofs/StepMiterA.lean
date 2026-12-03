/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAigerEnd
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `RMAP1` Scanner & Layout (`Cec/FrontDoor/Proofs/StepMiterA.lean`)

Proves `fd_scan_rmap_wp` and `fd_setup_layout_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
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

public theorem fdRd32At_drop_zero (bs : List UInt8) (pos : Nat) (h : pos + 4 ≤ bs.length) :
    rd32LE bs pos = some (fdRd32At (bs.drop pos) 0, pos + 4) := by
  simp only [rd32LE, h, ↓reduceDIte, fdRd32At, Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp; omega : 0 < (bs.drop pos).length),
    List.getElem?_eq_getElem (by simp; omega : 1 < (bs.drop pos).length),
    List.getElem?_eq_getElem (by simp; omega : 2 < (bs.drop pos).length),
    List.getElem?_eq_getElem (by simp; omega : 3 < (bs.drop pos).length),
    Option.getD_some, List.getElem_drop, Nat.add_zero]

private theorem rd32LE_bv_at (bs : List UInt8) (pos : Nat) (h : pos + 4 ≤ bs.length) :
    rd32LE bs pos = some (UInt32.ofBitVec (fdRd32At (bs.drop pos) 0).toBitVec, pos + 4) := by
  rw [fdRd32At_drop_zero bs pos h]

public theorem fdRd32At_take4 (bs : List UInt8) :
    fdRd32At (bs.take 4) 0 = fdRd32At bs 0 := by
  simp only [fdRd32At, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp

public theorem parseRMap_empty_ok {bs : List UInt8} {I0 L0 L1 : Nat}
    (he : bs.length = 0) (hL : L0 = L1) :
    ∃ rm : RMap, parseRMap bs I0 L0 L1 = some rm ∧
      rm.nFree = 0 ∧ fdNMapped rm = L1 ∧ rm.piConsts.length = 0 := by
  have hEmpty : bs = [] := List.eq_nil_of_length_eq_zero he
  subst hEmpty hL
  let rm : RMap := { entries := Array.ofFn (n := L0) fun i => .goldBit i.val false, piConsts := [] }
  have hnf : rm.nFree = 0 := by
    dsimp only [RMap.nFree]
    unfold countFreeBefore
    simp only [rm, Array.size_ofFn, Array.toList_ofFn]
    have htake : (List.ofFn fun i : Fin L0 => RMapEntry.goldBit i.val false).take L0 =
        List.ofFn fun i : Fin L0 => RMapEntry.goldBit i.val false :=
      List.take_of_length_le (by simp)
    rw [htake]
    have hfold : ∀ (l : List RMapEntry),
        (∀ x ∈ l, ∃ idx inv, x = .goldBit idx inv) →
        l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) 0 = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨idx, inv, rfl⟩ := hl x (by simp)
        exact ih fun y hy => hl y (by simp [hy])
    exact hfold _ fun x hx => by
      simp only [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact ⟨i.val, false, rfl⟩
  exact ⟨rm, by simp [parseRMap, rm], hnf, by simp [fdNMapped, rm, hnf], rfl⟩

private theorem parseRMapEntriesAux_step {bs : List UInt8} {L0 L1 i pos : Nat}
    {acc : Array RMapEntry} {w : UInt32} (hi : i < L1)
    (hpos : pos = 16 + 4 * i)
    (hr : rd32LE bs pos = some (w, pos + 4))
    (hOk : (w ≠ rmapFree ∧ w ≠ rmapConst0 ∧ w ≠ rmapConst1) → (w >>> 1).toNat < L0) :
    let e :=
      if w == rmapFree then .free
      else if w == rmapConst0 then .constVal false
      else if w == rmapConst1 then .constVal true
      else .goldBit (w >>> 1).toNat ((w &&& 1) != 0)
    parseRMapEntriesAux bs L0 (L1 - i) pos acc =
      parseRMapEntriesAux bs L0 (L1 - (i + 1)) (16 + 4 * (i + 1)) (acc.push e) := by
  have hSub : L1 - i = (L1 - (i + 1)) + 1 := by omega
  have hP4 : pos + 4 = 16 + 4 * (i + 1) := by omega
  dsimp only
  rw [hSub]
  conv => lhs; unfold parseRMapEntriesAux
  rw [hr]
  dsimp only
  by_cases hw1 : w = rmapFree
  · subst hw1
    have hb : (rmapFree == rmapFree) = true := by decide
    simp only [hb, ↓reduceIte, hP4]
  · simp only [beq_false_of_ne hw1, Bool.false_eq_true, ↓reduceIte]
    by_cases hw2 : w = rmapConst0
    · subst hw2
      have hb2 : (rmapConst0 == rmapConst0) = true := by decide
      simp only [↓reduceIte, hb2, hP4]
    · simp only [beq_false_of_ne hw2, Bool.false_eq_true, ↓reduceIte]
      by_cases hw3 : w = rmapConst1
      · subst hw3
        have hb3 : (rmapConst1 == rmapConst1) = true := by decide
        simp only [hb3, ↓reduceIte, hP4]
      · have hlt := hOk ⟨hw1, hw2, hw3⟩
        have hge : ¬ L0 ≤ (w >>> 1).toNat := by omega
        simp only [beq_false_of_ne hw3, Bool.false_eq_true, ↓reduceIte, hge, hP4]

private theorem parseRMapPiConstsAux_step {bs : List UInt8} {I0 total k pos : Nat}
    {prev : Option Nat} {acc : List (Nat × Bool)} {pi32 val32 : UInt32}
    (hk : k < total)
    (hr1 : rd32LE bs pos = some (pi32, pos + 4))
    (hr2 : rd32LE bs (pos + 4) = some (val32, pos + 8))
    (hPi : pi32.toNat < I0) (hVal : val32 = 0 ∨ val32 = 1)
    (hMono : match prev with | none => True | some p => p < pi32.toNat) :
    parseRMapPiConstsAux bs I0 (total - k) pos prev acc =
      parseRMapPiConstsAux bs I0 (total - (k + 1)) (pos + 8)
        (some pi32.toNat) ((pi32.toNat, val32 == 1) :: acc) := by
  have hSub : total - k = (total - (k + 1)) + 1 := by omega
  rw [hSub]
  conv => lhs; unfold parseRMapPiConstsAux
  rw [hr1]; dsimp only
  rw [hr2]; dsimp only
  have hPi' : ¬ I0 ≤ pi32.toNat := by omega
  have hVal' : (val32 != 0 && val32 != 1) = false := by
    rcases hVal with rfl | rfl <;> simp
  simp only [hPi', ↓reduceIte, hVal', Bool.false_eq_true]
  cases prev with
  | none =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | some p =>
    have hd : decide (p < pi32.toNat) = true := decide_eq_true hMono
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem parseRMapPiConstsAux_step' {bs : List UInt8} {I0 total k pos : Nat}
    {prev : Option Nat} {acc : List (Nat × Bool)} {pi32 val32 : UInt32}
    (hk : k < total)
    (hr1 : rd32LE bs pos = some (pi32, pos + 4))
    (hr2 : rd32LE bs (pos + 4) = some (val32, pos + 8))
    (hPi : pi32.toNat < I0) (hVal : val32 = 0 ∨ val32 = 1)
    (hMono : ∀ p, prev = some p → p < pi32.toNat) :
    parseRMapPiConstsAux bs I0 (total - k) pos prev acc =
      parseRMapPiConstsAux bs I0 (total - (k + 1)) (pos + 8)
        (some pi32.toNat) ((pi32.toNat, val32 == 1) :: acc) :=
  parseRMapPiConstsAux_step hk hr1 hr2 hPi hVal
    (match prev with | none => trivial | some p => hMono p rfl)

public theorem countFreeBefore_le (acc : Array RMapEntry) :
    countFreeBefore acc acc.size ≤ acc.size := by
  unfold countFreeBefore
  have h : ∀ (l : List RMapEntry) (a : Nat),
      l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) a ≤ a + l.length := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, List.length_cons]
      cases x
      · exact Nat.le_trans (ih a) (by omega)
      · exact Nat.le_trans (ih a) (by omega)
      · exact Nat.le_trans (ih (a + 1)) (by omega)
  have hL := h (acc.toList.take acc.size) 0
  simp only [List.length_take, Array.length_toList, Nat.min_self, Nat.zero_add] at hL
  exact hL

public theorem countFreeBefore_push {acc : Array RMapEntry} {e : RMapEntry} :
    countFreeBefore (acc.push e) (acc.size + 1) =
      countFreeBefore acc acc.size + (match e with | .free => 1 | _ => 0) := by
  unfold countFreeBefore
  simp only [Array.toList_push]
  have h1 : (acc.toList ++ [e]).take (acc.size + 1) = acc.toList ++ [e] := by
    rw [List.take_of_length_le]; simp
  have h2 : acc.toList.take acc.size = acc.toList := by
    rw [List.take_of_length_le]; simp
  rw [h1, h2, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e <;> simp

private theorem parseRMap_hdr_check_succ {bs : List UInt8} {I0 L0 L1 nPc : Nat}
    {m32 v32 l32 n32 : UInt32}
    (h16 : 16 ≤ bs.length)
    (hm : rd32LE bs 0 = some (m32, 4)) (hv : rd32LE bs 4 = some (v32, 8))
    (hl : rd32LE bs 8 = some (l32, 12)) (hn : rd32LE bs 12 = some (n32, 16))
    (hmEq : m32 = rmapMagic) (hvEq : v32 = rmapVersion)
    (hlEq : l32.toNat = L1) (hnEq : n32.toNat = nPc)
    (hLen : bs.length = 16 + 4 * L1 + 8 * nPc)
    (entries : Array RMapEntry) (piConsts : List (Nat × Bool))
    (hEnt : parseRMapEntriesAux bs L0 L1 16 #[] = some (entries, 16 + 4 * L1))
    (hPc : parseRMapPiConstsAux bs I0 nPc (16 + 4 * L1) none [] =
      some (piConsts, 16 + 4 * L1 + 8 * nPc)) :
    parseRMap bs I0 L0 L1 = some { entries := entries, piConsts := piConsts } := by
  unfold parseRMap
  have hNotEmp : bs.isEmpty = false := by
    cases bs with
    | nil => simp at h16
    | cons => rfl
  have hrd4 : rd32List bs 4 0 #[] = some (#[m32, v32, l32, n32], 16) := by
    unfold rd32List; rw [hm]; dsimp only
    unfold rd32List; rw [hv]; dsimp only
    unfold rd32List; rw [hl]; dsimp only
    unfold rd32List; rw [hn]; rfl
  simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte, hrd4]
  have hget0 : (#[m32, v32, l32, n32] : Array UInt32).getD 0 0 = m32 := rfl
  have hget1 : (#[m32, v32, l32, n32] : Array UInt32).getD 1 0 = v32 := rfl
  have hget2 : (#[m32, v32, l32, n32] : Array UInt32).getD 2 0 = l32 := rfl
  have hget3 : (#[m32, v32, l32, n32] : Array UInt32).getD 3 0 = n32 := rfl
  rw [hget0, hget1, hget2, hget3, hmEq, hvEq, hlEq, hnEq, hLen]
  simp [hEnt, hPc]

private theorem bytesMem_split16 {rb : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h16 : 16 ≤ bs.length) (hm : (bytesMem rb bs ⋆ R) m) :
    4 ≤ (bs.take 4).length ∧ 4 ≤ ((bs.drop 4).take 4).length ∧
    4 ≤ ((bs.drop 8).take 4).length ∧ 4 ≤ ((bs.drop 12).take 4).length ∧
    (bytesMem rb (bs.take 4) ⋆
      bytesMem (rb + 4#64) ((bs.drop 4).take 4) ⋆
      bytesMem (rb + 8#64) ((bs.drop 8).take 4) ⋆
      bytesMem (rb + 12#64) ((bs.drop 12).take 4) ⋆
      bytesMem (rb + 16#64) (bs.drop 16) ⋆ R) m := by
  refine ⟨by simp [List.length_take]; omega, by simp [List.length_take]; omega,
    by simp [List.length_take]; omega, by simp [List.length_take]; omega, ?_⟩
  rw [bytesMem_split rb bs (off := 4) (by omega),
    bytesMem_split (rb + 4#64) (bs.drop 4) (off := 4) (by simp; omega)] at hm
  simp only [ptr_add_ofNat_assoc, List.drop_drop] at hm
  rw [show (4 + 4 : Nat) = 8 by rfl,
    bytesMem_split (rb + 8#64) (bs.drop 8) (off := 4) (by simp; omega)] at hm
  simp only [ptr_add_ofNat_assoc, List.drop_drop] at hm
  rw [show (8 + 4 : Nat) = 12 by rfl,
    bytesMem_split (rb + 12#64) (bs.drop 12) (off := 4) (by simp; omega)] at hm
  simp only [ptr_add_ofNat_assoc, List.drop_drop] at hm
  rw [show (12 + 4 : Nat) = 16 by rfl] at hm
  framecalc using hm

private theorem bytesMem_rejoin16 {rb : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h16 : 16 ≤ bs.length)
    (hm : (bytesMem rb (bs.take 4) ⋆
      bytesMem (rb + 4#64) ((bs.drop 4).take 4) ⋆
      bytesMem (rb + 8#64) ((bs.drop 8).take 4) ⋆
      bytesMem (rb + 12#64) ((bs.drop 12).take 4) ⋆
      bytesMem (rb + 16#64) (bs.drop 16) ⋆ R) m) :
    (bytesMem rb bs ⋆ R) m := by
  rw [bytesMem_split rb bs (off := 4) (by omega),
    bytesMem_split (rb + 4#64) (bs.drop 4) (off := 4) (by simp; omega)]
  simp only [ptr_add_ofNat_assoc, List.drop_drop]
  rw [show (4 + 4 : Nat) = 8 by rfl,
    bytesMem_split (rb + 8#64) (bs.drop 8) (off := 4) (by simp; omega)]
  simp only [ptr_add_ofNat_assoc, List.drop_drop]
  rw [show (8 + 4 : Nat) = 12 by rfl,
    bytesMem_split (rb + 12#64) (bs.drop 12) (off := 4) (by simp; omega)]
  simp only [ptr_add_ofNat_assoc, List.drop_drop]
  rw [show (12 + 4 : Nat) = 16 by rfl]
  framecalc using hm

private theorem fd_rejoin16_ctx {cx rb : BitVec 64} {s : FdCtxState} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h16 : 16 ≤ bs.length)
    (hm : (bytesMem rb (bs.take 4) ⋆
      bytesMem (rb + 4#64) ((bs.drop 4).take 4) ⋆
      bytesMem (rb + 8#64) ((bs.drop 8).take 4) ⋆
      bytesMem (rb + 12#64) ((bs.drop 12).take 4) ⋆
      bytesMem (rb + 16#64) (bs.drop 16) ⋆ (Eq ((toFdCtx s).At cx) ⋆ R)) m) :
    (fdCtxMem cx s ⋆ bytesMem rb bs ⋆ R) m := by
  have h := bytesMem_rejoin16 h16 hm
  rw [← fdCtxMem_eq_At] at h
  framecalc using h

private theorem fd_scan_rmap_finish {cx : BitVec 64} {s : FdCtxState}
    {rmapBs : List UInt8} {R : Mem 64 → Prop} {Q : Post [.bool]} {m : Mem 64}
    {nf nm : BitVec 32} {nPc32 : UInt32} {k : BitVec 32}
    {acc : Array RMapEntry} {accPc : List (Nat × Bool)} {prevOpt : Option Nat}
    (hQ : ∀ (ok : Bool) (s' : FdCtxState) (m' : Mem 64),
      (ok = true → ∃ rm : RMap,
        parseRMap rmapBs s.I0.toNat s.L0.toNat s.L1.toNat = some rm ∧
        s' = { s with
          n_free := BitVec.ofNat 32 rm.nFree
          n_mapped := BitVec.ofNat 32 (fdNMapped rm)
          n_pi_const := BitVec.ofNat 32 rm.piConsts.length }) →
      (fdCtxMem cx s' ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R) m' → Q (ok, ()) m')
    (h16 : 16 ≤ rmapBs.length)
    (hmMagic : fdRd32At rmapBs 0 = rmapMagic)
    (hvVer : fdRd32At (rmapBs.drop 4) 0 = rmapVersion)
    (hlL1 : (fdRd32At (rmapBs.drop 8) 0).toNat = s.L1.toNat)
    (hnPcEq : (fdRd32At (rmapBs.drop 12) 0).toNat = nPc32.toNat)
    (hRmapLen : rmapBs.length = 16 + 4 * s.L1.toNat + 8 * nPc32.toNat)
    (hEnt : parseRMapEntriesAux rmapBs s.L0.toNat s.L1.toNat 16 #[] =
      some (acc, 16 + 4 * s.L1.toNat))
    (hAccSz : acc.size = s.L1.toNat)
    (hNf : nf.toNat = countFreeBefore acc acc.size)
    (hNm : nm.toNat = acc.size - nf.toNat)
    (hkEq : k.toNat = nPc32.toNat) (hAccPc : accPc.length = k.toNat)
    (hParse2 : parseRMapPiConstsAux rmapBs s.I0.toNat nPc32.toNat (16 + 4 * s.L1.toNat)
      none [] = parseRMapPiConstsAux rmapBs s.I0.toNat (nPc32.toNat - k.toNat)
      (16 + 4 * s.L1.toNat + 8 * k.toNat) prevOpt accPc)
    (hm : (Eq ((toFdCtx { s with
        n_free := nf, n_mapped := nm, n_pi_const := nPc32.toBitVec }).At cx) ⋆
      bytesMem s.rmap_ptr rmapBs ⋆ R) m) :
    Q (true, ()) m := by
  have hPc : parseRMapPiConstsAux rmapBs s.I0.toNat nPc32.toNat
      (16 + 4 * s.L1.toNat) none [] =
      some (accPc.reverse, 16 + 4 * s.L1.toNat + 8 * nPc32.toNat) := by
    rw [hParse2, hkEq, Nat.sub_self]; rfl
  have hm0 := fdRd32At_drop_zero rmapBs 0 (by omega)
  have hm4 := fdRd32At_drop_zero rmapBs 4 (by omega)
  have hm8 := fdRd32At_drop_zero rmapBs 8 (by omega)
  have hm12 := fdRd32At_drop_zero rmapBs 12 (by omega)
  have hParse : parseRMap rmapBs s.I0.toNat s.L0.toNat s.L1.toNat =
      some { entries := acc, piConsts := accPc.reverse } :=
    parseRMap_hdr_check_succ h16 hm0 hm4 hm8 hm12 hmMagic hvVer
      hlL1 hnPcEq hRmapLen acc accPc.reverse hEnt hPc
  have hNmEq : nm.toNat = fdNMapped { entries := acc, piConsts := accPc.reverse } := by
    dsimp only [fdNMapped, RMap.nFree]; rw [← hNf]; omega
  refine hQ true { s with n_free := nf, n_mapped := nm, n_pi_const := nPc32.toBitVec }
    _ (fun _ => ⟨_, hParse, ?_⟩) (by rw [fdCtxMem_eq_At]; exact hm)
  congr 1
  · apply BitVec.eq_of_toNat_eq
    have hLt : countFreeBefore acc acc.size < 2 ^ 32 := by
      have := nf.isLt; rw [hNf] at this; exact this
    dsimp only [RMap.nFree]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, hNf]
  · apply BitVec.eq_of_toNat_eq
    have hLt : fdNMapped { entries := acc, piConsts := accPc.reverse } < 2 ^ 32 := by
      have := nm.isLt; rw [hNmEq] at this; exact this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, hNmEq]
  · apply BitVec.eq_of_toNat_eq
    simp [List.length_reverse, hAccPc, hkEq]

/-- WP soundness proof for `fd_scan_rmap` against `fdScanRmapSpec`. -/
public theorem fd_scan_rmap_wp (Γ : Env) (hRd : Γ.Has "fd_rd32" fdRd32Spec) :
    ∀ xs m Q X, fdScanRmapSpec xs m Q X → Func.wp Γ fd_scan_rmap_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, rmapBs, R, hLen, hNw, hm, hQ⟩
  rw [fdCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [← fdCtxMem_eq_At] at hm
        exact hQ false s m (fun h => by cases h) hm
    · ftactic =>
        have hemp : rmapBs.length = 0 := by rw [← hLen, ‹s.rmap_len = 0#64›]; rfl
        have hEq : s.L0.toNat = s.L1.toNat := by simp [‹s.L0 = s.L1›]
        obtain ⟨rm, hParse, hnf, hnm, hnp⟩ := parseRMap_empty_ok (I0 := s.I0.toNat) hemp hEq
        refine hQ true { s with n_free := 0#32, n_mapped := s.L1, n_pi_const := 0#32 } _
          (fun _ => ⟨rm, hParse, ?_⟩) (by rw [fdCtxMem_eq_At]; framecalc)
        rw [hnf, hnm, hnp]
        simp [BitVec.ofNat_toNat]
    · ftactic =>
        rw [← fdCtxMem_eq_At] at hm
        exact hQ false s m (fun h => by cases h) hm
    · tactic =>
        have h16 : 16 ≤ rmapBs.length := by
          have : ¬ s.rmap_len < 16#64 := ‹¬ s.rmap_len < 16#64›
          rw [BitVec.lt_def] at this
          have h16bv : (16#64 : BitVec 64).toNat = 16 := rfl
          omega
        obtain ⟨hl0, hl1, hl2, hl3, hm16⟩ :=
          bytesMem_split16 h16 (by framecalc using hm :
            (bytesMem s.rmap_ptr rmapBs ⋆ (Eq ((toFdCtx s).At cx) ⋆ R)) m)
        clear hm
        sym =>
          fcall hRd
          fsteps_nogrp
          · ftactic => exact hQ false s _ (fun h => by cases h) (fd_rejoin16_ctx h16 (by framecalc))
          · fcall hRd
            fsteps_nogrp
            · ftactic =>
                exact hQ false s _ (fun h => by cases h) (fd_rejoin16_ctx h16 (by framecalc))
            · fcall hRd
              fsteps_nogrp
              · ftactic =>
                  exact hQ false s _ (fun h => by cases h) (fd_rejoin16_ctx h16 (by framecalc))
              · fcall hRd
                fsteps_nogrp
                · ftactic =>
                    exact hQ false s _ (fun h => by cases h) (fd_rejoin16_ctx h16 (by framecalc))
                · tactic =>
                    rename_i hrNz hrGe16 hmEq hvEq hlEq
                    let m32 := fdRd32At (rmapBs.take 4) 0
                    let v32 := fdRd32At ((rmapBs.drop 4).take 4) 0
                    let l32 := fdRd32At ((rmapBs.drop 8).take 4) 0
                    let nPc32 := fdRd32At ((rmapBs.drop 12).take 4) 0
                    have hmMagic : fdRd32At rmapBs 0 = rmapMagic := by
                      apply UInt32.eq_of_toBitVec_eq
                      rw [← fdRd32At_take4 rmapBs]
                      simpa [rmapMagic] using hmEq
                    have hvVer : fdRd32At (rmapBs.drop 4) 0 = rmapVersion := by
                      apply UInt32.eq_of_toBitVec_eq
                      rw [← fdRd32At_take4 (rmapBs.drop 4)]
                      simpa [rmapVersion] using hvEq
                    have hlL1 : (fdRd32At (rmapBs.drop 8) 0).toNat = s.L1.toNat := by
                      have := congrArg BitVec.toNat hlEq
                      rw [fdRd32At_take4 (rmapBs.drop 8)] at this
                      exact this
                    have hnPcEq : (fdRd32At (rmapBs.drop 12) 0).toNat = nPc32.toNat := by
                      dsimp only [nPc32]; rw [fdRd32At_take4]
                    have hRmapLen : rmapBs.length = 16 + 4 * s.L1.toNat + 8 * nPc32.toNat := by
                      have hToNat := congrArg BitVec.toNat hc
                      have hL1Lt := s.L1.isLt
                      have hNPcLt := nPc32.toBitVec.isLt
                      have hB1 : BitVec.toNat (16 : BitVec 64) = 16 := rfl
                      have hB4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl
                      have hB8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl
                      have h5 : (fdRd32At ((rmapBs.drop 12).take 4) 0).toBitVec.toNat % 2 ^ 64 =
                          nPc32.toNat := Nat.mod_eq_of_lt (by omega)
                      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (by omega : s.L1.toNat < 2 ^ 64), h5, hB1, hB4,
                        hB8] at hToNat
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hToNat
                      rw [← hLen]; exact hToNat
                    have hmFull : (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R) m := by
                      have h := fd_rejoin16_ctx h16 hm16
                      rw [fdCtxMem_eq_At] at h
                      exact h
                    sym =>
                      floop (nf : BitVec 32) (nm : BitVec 32) (i : BitVec 32)
                        ghost (acc : Array RMapEntry)
                        inv
                          (hI : i.toNat ≤ s.L1.toNat)
                          (hAcc : acc.size = i.toNat)
                          (hNf : nf.toNat = countFreeBefore acc acc.size)
                          (hNm : nm.toNat = acc.size - nf.toNat)
                          (hBd : ∀ t (ht : t < acc.size),
                            match acc[t] with | .goldBit idx _ => idx < s.L0.toNat | _ => True)
                          (hParse1 :
                            parseRMapEntriesAux rmapBs s.L0.toNat s.L1.toNat 16 #[] =
                              parseRMapEntriesAux rmapBs s.L0.toNat (s.L1.toNat - i.toNat)
                                (16 + 4 * i.toNat) acc)
                        mem (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R)
                        decreasing (s.L1.toNat - i.toNat)
                      · fsteps_nogrp
                        ftactic =>
                          refine ⟨#[], Nat.zero_le _, rfl, by simp [countFreeBefore], rfl,
                            fun _ ht => by simp at ht, rfl, ?_⟩
                          framecalc using hmFull
                      · fsteps_nogrp
                        · tactic =>
                            have hiLt : i.toNat < s.L1.toNat := BitVec.lt_def.mp hc
                            have hOff : 16 + 4 * i.toNat + 4 ≤ rmapBs.length := by omega
                            have hPtrEq :
                                s.rmap_ptr + 16#64 + 4#64 * BitVec.setWidth 64 i =
                                  s.rmap_ptr + BitVec.ofNat 64 (16 + 4 * i.toNat) := by
                              have := i.isLt; have := s.L1.isLt
                              have hNw' := hNw hrNz
                              c0_bv_omega [hLen, hRmapLen, hiLt]
                            rw [bytesMem_split s.rmap_ptr rmapBs (off := 16 + 4 * i.toNat)
                              (by omega), ← hPtrEq] at hm
                            have hLenDrop : 4 ≤ (rmapBs.drop (16 + 4 * i.toNat)).length := by
                              simp; omega
                            sym =>
                              fcall hRd
                              fsteps_nogrp
                              tactic =>
                                rw [hPtrEq, ← bytesMem_split s.rmap_ptr rmapBs
                                  (off := 16 + 4 * i.toNat) (by omega)] at hm
                                let w := fdRd32At (rmapBs.drop (16 + 4 * i.toNat)) 0
                                have hNfBd : nf.toNat ≤ acc.size := by
                                  rw [hNf]; exact countFreeBefore_le acc
                                have hNfLt : nf.toNat + 1 < 2 ^ 32 := by
                                  have := s.L1.isLt; omega
                                have hNmLt : nm.toNat + 1 < 2 ^ 32 := by
                                  have := s.L1.isLt; omega
                                have hNfAdd : (nf + 1#32).toNat = nf.toNat + 1 := by
                                  c0_bv_omega [hNfLt]
                                have hNmAdd : (nm + 1#32).toNat = nm.toNat + 1 := by
                                  c0_bv_omega [hNmLt]
                                refine wp_join_group (ts := [i32, i32])
                                  (fun (nf', nm', ()) m' =>
                                    nf'.toNat = nf.toNat + (if w == rmapFree then 1 else 0) ∧
                                    nm'.toNat = nm.toNat + (if w == rmapFree then 0 else 1) ∧
                                    ((w ≠ rmapFree ∧ w ≠ rmapConst0 ∧ w ≠ rmapConst1) →
                                      (w >>> 1).toNat < s.L0.toNat) ∧
                                    (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R) m')
                                  ?_ ?_
                                · rintro _ ⟨nf', nm', ⟨⟩⟩ m' ⟨hnf', hnm', hOkW, hm'⟩
                                  have hIAdd : (i + 1).toNat = i.toNat + 1 := by
                                    have := s.L1.isLt; c0_bv_omega [hiLt]
                                  have hrW : rd32LE rmapBs (16 + 4 * i.toNat) =
                                      some (w, 16 + 4 * i.toNat + 4) :=
                                    fdRd32At_drop_zero rmapBs (16 + 4 * i.toNat) hOff
                                  have hP1Next :=
                                    parseRMapEntriesAux_step (acc := acc) hiLt rfl hrW hOkW
                                  let e : RMapEntry :=
                                    if w == rmapFree then .free
                                    else if w == rmapConst0 then .constVal false
                                    else if w == rmapConst1 then .constVal true
                                    else .goldBit (w >>> 1).toNat ((w &&& 1) != 0)
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine ⟨acc.push e, ⟨by rw [hIAdd]; omega,
                                        by simp [hAcc], ?_, ?_, ?_, ?_, by framecalc⟩,
                                        by rw [hIAdd]; omega⟩
                                      · rw [hnf', Array.size_push, countFreeBefore_push, hNf]
                                        dsimp only [e]
                                        by_cases hwF : w = rmapFree
                                        · simp [hwF]
                                        · simp only [beq_false_of_ne hwF, Bool.false_eq_true,
                                            ↓reduceIte]
                                          by_cases hw0 : w = rmapConst0
                                          · simp [hw0]
                                          · simp only [beq_false_of_ne hw0, Bool.false_eq_true,
                                              ↓reduceIte]
                                            by_cases hw1 : w = rmapConst1
                                            · simp [hw1]
                                            · simp [beq_false_of_ne hw1]
                                      · rw [hnm', hnf']
                                        by_cases hwF : w = rmapFree <;> simp [hwF] <;> omega
                                      · intro t ht
                                        simp only [Array.size_push] at ht
                                        by_cases ht' : t < acc.size
                                        · simp only [Array.getElem_push, ht', ↓reduceDIte]
                                          exact hBd t ht'
                                        · have htEq : t = acc.size := by omega
                                          subst htEq
                                          simp only [Array.getElem_push, ht', ↓reduceDIte]
                                          dsimp only [e]
                                          by_cases hwF : w = rmapFree
                                          · simp [hwF]
                                          · simp only [beq_false_of_ne hwF, Bool.false_eq_true,
                                              ↓reduceIte]
                                            by_cases hw0 : w = rmapConst0
                                            · simp [hw0]
                                            · simp only [beq_false_of_ne hw0, Bool.false_eq_true,
                                                ↓reduceIte]
                                              by_cases hw1 : w = rmapConst1
                                              · simp [hw1]
                                              · simp only [beq_false_of_ne hw1,
                                                  Bool.false_eq_true, ↓reduceIte]
                                                exact hOkW ⟨hwF, hw0, hw1⟩
                                      · rw [hIAdd, hParse1]
                                        exact hP1Next
                                · intro Js hJs
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hwF : w = rmapFree := UInt32.eq_of_toBitVec_eq (by
                                          exact ‹(fdRd32At (rmapBs.drop (16 + 4 * i.toNat))
                                            0).toBitVec = 4294967295#32›)
                                        simp [hwF, hNfAdd]; framecalc
                                    · tactic =>
                                        have hwNeF : w ≠ rmapFree := fun h => by
                                          apply ‹w.toBitVec ≠ 4294967295#32›
                                          exact congrArg UInt32.toBitVec h
                                        refine wp_join_group (ts := [i32])
                                          (fun (nm', ()) m' =>
                                            nm' = nm + 1#32 ∧
                                            ((w ≠ rmapConst0 ∧ w ≠ rmapConst1) →
                                              (w >>> 1).toNat < s.L0.toNat) ∧
                                            (Eq ((toFdCtx s).At cx) ⋆
                                              bytesMem s.rmap_ptr rmapBs ⋆ R) m')
                                          ?_ ?_
                                        · rintro _ ⟨nm', ⟨⟩⟩ m'' ⟨hnm'', hOk2, hm''⟩
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine ⟨?_, ?_, ?_, hm''⟩
                                              · simp [hwNeF]
                                              · simp [hwNeF, hnm'', hNmAdd]
                                              · intro ⟨_, h0, h1⟩; exact hOk2 ⟨h0, h1⟩
                                        · intro Js1 hJs1
                                          sym =>
                                            tactic =>
                                              refine wp_join_group (ts := [])
                                                (fun () m' =>
                                                  (w = rmapConst0 ∨ w = rmapConst1) ∧
                                                  (Eq ((toFdCtx s).At cx) ⋆
                                                    bytesMem s.rmap_ptr rmapBs ⋆ R) m')
                                                ?_ ?_
                                              · rintro _ ⟨⟩ mC ⟨hC01, hmC⟩
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine ⟨rfl, ?_, by framecalc using hmC⟩
                                                    intro ⟨hBad0, hBad1⟩
                                                    rcases hC01 with hW0 | hW1
                                                    · exact absurd hW0 hBad0
                                                    · exact absurd hW1 hBad1
                                              · intro Js2 hJs2
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hw0 : w = rmapConst0 :=
                                                        UInt32.eq_of_toBitVec_eq (by
                                                          exact ‹(fdRd32At (rmapBs.drop
                                                            (16 + 4 * i.toNat)) 0).toBitVec =
                                                            4294967294#32›)
                                                      exact ⟨Or.inl hw0, by framecalc⟩
                                                  · ftactic =>
                                                      have hw1 : w = rmapConst1 :=
                                                        UInt32.eq_of_toBitVec_eq (by
                                                          exact ‹(fdRd32At (rmapBs.drop
                                                            (16 + 4 * i.toNat)) 0).toBitVec =
                                                            4294967293#32›)
                                                      exact ⟨Or.inr hw1, by framecalc⟩
                                                  · ftactic =>
                                                      refine hQ false s _ (fun h => by cases h) ?_
                                                      rw [fdCtxMem_eq_At]; framecalc
                                                  · ftactic =>
                                                      have hL0Lt :
                                                          (w >>> 1).toNat < s.L0.toNat := by
                                                        rw [u32_lsr1_toNat]
                                                        exact Nat.lt_of_not_le
                                                          (by simpa [w] using hc)
                                                      refine ⟨rfl, fun _ => hL0Lt, by framecalc⟩
                        · tactic =>
                            have hIEq : i.toNat = s.L1.toNat := by
                              have : ¬ i.toNat < s.L1.toNat := by
                                intro hlt; apply ‹¬ i < s.L1›; exact BitVec.lt_def.mpr hlt
                              omega
                            have hEnt :
                                parseRMapEntriesAux rmapBs s.L0.toNat s.L1.toNat 16 #[] =
                                  some (acc, 16 + 4 * s.L1.toNat) := by
                              rw [hParse1, hIEq, Nat.sub_self]; rfl
                            let pcBase := 16 + 4 * s.L1.toNat
                            sym =>
                              fsteps_nogrp
                              floop (k : BitVec 32) (prev : BitVec 32) (hasPrev : BitVec 32)
                                ghost (accPc : List (Nat × Bool)) (prevOpt : Option Nat)
                                inv
                                  (hK : k.toNat ≤ nPc32.toNat)
                                  (hAccPc : accPc.length = k.toNat)
                                  (hHasPrev0 : hasPrev = 0#32 → prevOpt = none)
                                  (hHasPrev1 :
                                    hasPrev ≠ 0#32 → ∃ p, prevOpt = some p ∧ prev.toNat = p)
                                  (hParse2 :
                                    parseRMapPiConstsAux rmapBs s.I0.toNat nPc32.toNat pcBase
                                      none [] =
                                      parseRMapPiConstsAux rmapBs s.I0.toNat
                                        (nPc32.toNat - k.toNat) (pcBase + 8 * k.toNat)
                                        prevOpt accPc)
                                mem (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R)
                                decreasing (nPc32.toNat - k.toNat)
                              · fsteps_nogrp
                                ftactic =>
                                  refine ⟨([], none), Nat.zero_le _, rfl, fun _ => rfl,
                                    fun h => absurd rfl h, rfl, by framecalc⟩
                              · fsteps_nogrp
                                · tactic =>
                                    have hkLt : k.toNat < nPc32.toNat := by
                                      have hlt : k < nPc32.toBitVec := by
                                        simpa [nPc32] using
                                          ‹k < (fdRd32At ((rmapBs.drop 12).take 4) 0).toBitVec›
                                      exact BitVec.lt_def.mp hlt
                                    have hOff1 : pcBase + 8 * k.toNat + 4 ≤ rmapBs.length := by
                                      dsimp only [pcBase]; omega
                                    have hOff2 : pcBase + 8 * k.toNat + 8 ≤ rmapBs.length := by
                                      dsimp only [pcBase]; omega
                                    have hNw' := hNw hrNz
                                    have hPtr1 :
                                        s.rmap_ptr + (16#64 + 4#64 * BitVec.setWidth 64 s.L1) +
                                          8#64 * BitVec.setWidth 64 k =
                                          s.rmap_ptr + BitVec.ofNat 64 (pcBase + 8 * k.toNat) := by
                                      have := s.L1.isLt; have := k.isLt; have := nPc32.toBitVec.isLt
                                      dsimp only [pcBase]; c0_bv_omega [hLen, hRmapLen, hkLt]
                                    have hPtr2 :
                                        s.rmap_ptr + (16#64 + 4#64 * BitVec.setWidth 64 s.L1) +
                                          8#64 * BitVec.setWidth 64 k + 4#64 =
                                          s.rmap_ptr +
                                            BitVec.ofNat 64 (pcBase + 8 * k.toNat + 4) := by
                                      have := s.L1.isLt; have := k.isLt; have := nPc32.toBitVec.isLt
                                      dsimp only [pcBase]; c0_bv_omega [hLen, hRmapLen, hkLt]
                                    rw [bytesMem_slice s.rmap_ptr rmapBs
                                      (off := pcBase + 8 * k.toNat) (len := 4) hOff1,
                                      ← hPtr1, ← hPtr2] at hm
                                    have hL1 : 4 ≤
                                        ((rmapBs.drop (pcBase + 8 * k.toNat)).take 4).length := by
                                      simp [List.length_take]; omega
                                    have hL2 :
                                        4 ≤ (rmapBs.drop (pcBase + 8 * k.toNat + 4)).length := by
                                      simp; omega
                                    sym =>
                                      fcall hRd
                                      fsteps_nogrp
                                      fcall hRd
                                      fsteps_nogrp
                                      · ftactic =>
                                          rw [hPtr2, hPtr1, ← bytesMem_slice s.rmap_ptr rmapBs
                                            (off := pcBase + 8 * k.toNat) (len := 4) hOff1] at hm
                                          refine hQ false s _ (fun h => by cases h) ?_
                                          rw [fdCtxMem_eq_At]; framecalc
                                      · ftactic =>
                                          rw [hPtr2, hPtr1, ← bytesMem_slice s.rmap_ptr rmapBs
                                            (off := pcBase + 8 * k.toNat) (len := 4) hOff1] at hm
                                          refine hQ false s _ (fun h => by cases h) ?_
                                          rw [fdCtxMem_eq_At]; framecalc
                                      · tactic =>
                                          rw [hPtr2, hPtr1, ← bytesMem_slice s.rmap_ptr rmapBs
                                            (off := pcBase + 8 * k.toNat) (len := 4) hOff1] at hm
                                          let pi32 :=
                                            fdRd32At ((rmapBs.drop (pcBase + 8 * k.toNat)).take 4) 0
                                          let val32 :=
                                            fdRd32At (rmapBs.drop (pcBase + 8 * k.toNat + 4)) 0
                                          have hPiLt : pi32.toNat < s.I0.toNat := by
                                            have hNle : ¬ s.I0.toNat ≤ pi32.toNat := by assumption
                                            omega
                                          have hVal01 : val32 = 0 ∨ val32 = 1 := by
                                            have hNgt : ¬ (1 : BitVec 32).toNat < val32.toNat := by
                                              simpa [val32] using hc
                                            rcases Nat.lt_trichotomy val32.toNat 1 with
                                                h0 | h1 | h2
                                            · left; exact UInt32.eq_of_toBitVec_eq
                                                (BitVec.eq_of_toNat_eq
                                                  (by change val32.toNat = 0; omega))
                                            · right; exact UInt32.eq_of_toBitVec_eq
                                                (BitVec.eq_of_toNat_eq
                                                  (by change val32.toNat = 1; exact h1))
                                            · exact absurd h2 hNgt
                                          refine wp_join_group (ts := [])
                                            (fun () m' =>
                                              (∀ p, prevOpt = some p → p < pi32.toNat) ∧
                                              (Eq ((toFdCtx s).At cx) ⋆
                                                bytesMem s.rmap_ptr rmapBs ⋆ R) m')
                                            ?_ ?_
                                          · rintro _ ⟨⟩ mOk ⟨hMono, hmOk⟩
                                            have hkLt32 : k.toNat + 1 < 2 ^ 32 :=
                                              Nat.lt_of_lt_of_le (Nat.succ_lt_succ hkLt)
                                                nPc32.toBitVec.isLt
                                            have hkAdd : (k + 1).toNat = k.toNat + 1 := by
                                              c0_bv_omega [hkLt32]
                                            have hr1' :=
                                              fdRd32At_drop_zero rmapBs (pcBase + 8 * k.toNat) hOff1
                                            have hr1 : rd32LE rmapBs (pcBase + 8 * k.toNat) =
                                                some (pi32, pcBase + 8 * k.toNat + 4) := by
                                              dsimp only [pi32]; rw [fdRd32At_take4]; exact hr1'
                                            have hr2 : rd32LE rmapBs (pcBase + 8 * k.toNat + 4) =
                                                some (val32, pcBase + 8 * k.toNat + 8) :=
                                              fdRd32At_drop_zero rmapBs (pcBase + 8 * k.toNat + 4)
                                                hOff2
                                            have hP2Next :=
                                              parseRMapPiConstsAux_step' (acc := accPc)
                                                (prev := prevOpt) hkLt hr1 hr2 hPiLt hVal01 hMono
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine ⟨((pi32.toNat, val32 == 1) :: accPc,
                                                  some pi32.toNat),
                                                  ⟨by rw [hkAdd]; omega,
                                                   by simp [hAccPc],
                                                   fun h => absurd h (by decide),
                                                   fun _ => ⟨pi32.toNat, rfl, rfl⟩,
                                                   by rw [hkAdd, hParse2]; exact hP2Next,
                                                   hmOk⟩,
                                                  by rw [hkAdd]; omega⟩
                                          · intro Js hJs
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine hQ false s _ (fun h => by cases h) ?_
                                                  rw [fdCtxMem_eq_At]; framecalc
                                              · ftactic =>
                                                  obtain ⟨p, hpOpt, hpEq⟩ := hHasPrev1 ‹_›
                                                  have hNotLeBv : ¬ pi32.toBitVec ≤ prev := by
                                                    assumption
                                                  have hNotLe : ¬ pi32.toNat ≤ prev.toNat :=
                                                    fun h => hNotLeBv (BitVec.le_def.mpr h)
                                                  refine ⟨fun q hq => ?_, by framecalc⟩
                                                  rw [hpOpt] at hq; cases hq; omega
                                              · ftactic =>
                                                  have hNone := hHasPrev0 ‹_›
                                                  refine ⟨fun q hq => ?_, by framecalc⟩
                                                  rw [hNone] at hq; cases hq
                                · ftactic =>
                                    have hkEq : k.toNat = nPc32.toNat := by
                                      have : ¬ k.toNat < nPc32.toNat := by
                                        intro hlt
                                        apply ‹¬ k < (fdRd32At ((rmapBs.drop 12).take 4)
                                          0).toBitVec›
                                        exact BitVec.lt_def.mpr hlt
                                      omega
                                    exact fd_scan_rmap_finish hQ h16 hmMagic hvVer hlL1 hnPcEq
                                      hRmapLen hEnt (by rw [hAcc, hIEq]) hNf hNm hkEq hAccPc
                                      hParse2 (by
                                        show (Eq (((((toFdCtx s).set_n_free nf).set_n_mapped
                                          nm).set_n_pi_const nPc32.toBitVec).At cx) ⋆
                                          bytesMem s.rmap_ptr rmapBs ⋆ R) _
                                        dsimp only [nPc32]; framecalc)

public theorem align8Nat_le (n : Nat) : n ≤ align8Nat n := by
  unfold align8Nat; omega

public theorem align8Nat_le_add7 (n : Nat) : align8Nat n ≤ n + 7 := by
  unfold align8Nat; omega

private theorem split_region_head {a : BitVec 64} {n m1 : Nat}
    (hle : m1 ≤ n) (hn : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) :
    (region a m1 ⋆ (region (a + BitVec.ofNat 64 m1) (n - m1) ⋆ R)) m := by
  have hSplit : region a n =
      (region a m1 ⋆ region (a + BitVec.ofNat 64 m1) (n - m1)) := by
    have hEq : n = m1 + (n - m1) := by omega
    conv => lhs; rw [hEq]
    exact region_split (a := a) (n1 := m1) (n2 := n - m1) (by omega)
  rw [hSplit] at hm
  framecalc using hm

private theorem split_aligned_i32 {p next : BitVec 64} {rem k : Nat}
    (hSz : align8Nat (4 * k) ≤ rem) (hBd : rem ≤ 2 ^ 64)
    (hNext : next = p + BitVec.ofNat 64 (align8Nat (4 * k)))
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧
      (region next (rem - align8Nat (4 * k)) ⋆
        (array (t := i32) p xs ⋆
          (region (p + BitVec.ofNat 64 (4 * k)) (align8Nat (4 * k) - 4 * k) ⋆ R))) m := by
  have hkLe : 4 * k ≤ rem := Nat.le_trans (align8Nat_le _) hSz
  have h1 := split_region_head hkLe hBd hm
  clear hm
  rcases sep_iff.mp h1 with ⟨mArr, mMidR, hun1, hd1, hRegA, hmMidR⟩
  clear h1
  obtain ⟨xs, hxs, hArr⟩ := region_to_array_i32 k (by omega) hRegA
  clear hRegA
  have hmA : (region (p + BitVec.ofNat 64 (4 * k)) (rem - 4 * k) ⋆
      (array (t := i32) p xs ⋆ R)) m := by
    have hJoin := sep_iff.mpr ⟨mArr, mMidR, hun1, hd1, hArr, hmMidR⟩
    clear hArr hmMidR hun1 hd1
    framecalc using hJoin
  clear hArr hmMidR hun1 hd1
  have hPadLe : align8Nat (4 * k) - 4 * k ≤ rem - 4 * k := by
    have := align8Nat_le (4 * k); omega
  have h2 := split_region_head hPadLe (by omega) hmA
  clear hmA
  have hSub : rem - 4 * k - (align8Nat (4 * k) - 4 * k) = rem - align8Nat (4 * k) := by
    have := align8Nat_le (4 * k); omega
  have hPtr : p + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (align8Nat (4 * k) - 4 * k) =
      next := by
    have := align8Nat_le (4 * k); c0_bv_omega [hNext]
  rw [hSub, hPtr] at h2
  exact ⟨xs, hxs, by framecalc using h2⟩

private theorem bytesMem_to_region_frame {a : BitVec 64} {xs : List UInt8} {n : Nat}
    (hlen : xs.length = n) (hn : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytesMem a xs ⋆ R) m) : (region a n ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  exact sep_iff.mpr ⟨ml, mr, hun, hdisj, bytesMem_to_region_len hlen hn hl, hr⟩

private theorem bytesMem_to_fdArenaMem {s : FdCtxState} {cxPtr : BitVec 64}
    {workBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hWle : s.work_ptr.toNat ≤ cxPtr.toNat)
    (hCtxLe : cxPtr.toNat + fdCtxBytesNat ≤ s.work_ptr.toNat + s.work_cap.toNat)
    (hNoWrap : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hWorkLen : workBs.length = cxPtr.toNat - s.work_ptr.toNat)
    (hOEq : s.O1 = s.O0)
    (hPtrPi : s.pi_val = s.work_ptr + BitVec.ofNat 64 (align8Nat s.cec2_len.toNat))
    (hPtrR1 : s.remap1_latch = s.pi_val + BitVec.ofNat 64 (align8Nat (4 * s.I0.toNat)))
    (hPtrL0 : s.lnxt0 = s.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)))
    (hPtrO0 : s.out0 = s.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * s.L0.toNat)))
    (hPtrL1 : s.lnxt1 = s.out0 + BitVec.ofNat 64 (align8Nat (4 * s.O0.toNat)))
    (hPtrO1 : s.out1 = s.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)))
    (hScrLe : s.work_ptr.toNat + align8Nat s.cec2_len.toNat + align8Nat (4 * s.I0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat) ≤ cxPtr.toNat)
    (hm : (bytesMem s.work_ptr workBs ⋆ fdCtxMem cxPtr s ⋆
      region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m) :
    ∃ (cec2Bs : List UInt8) (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)),
      cec2Bs.length = s.cec2_len.toNat ∧
      piVal.length = s.I0.toNat ∧ r1Latch.length = s.L1.toNat ∧
      lnxt0.length = s.L0.toNat ∧ out0.length = s.O0.toNat ∧
      lnxt1.length = s.L1.toNat ∧ out1.length = s.O1.toNat ∧
      (fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  have hCecLe : s.cec2_len.toNat ≤ workBs.length := by
    have := align8Nat_le s.cec2_len.toNat; omega
  rw [bytesMem_split s.work_ptr workBs (off := s.cec2_len.toNat) hCecLe] at hm
  let cec2Bs := workBs.take s.cec2_len.toNat
  have hCecLen : cec2Bs.length = s.cec2_len.toNat := by simp [cec2Bs, hCecLe]
  have hDropLen : (workBs.drop s.cec2_len.toNat).length =
      cxPtr.toNat - (s.work_ptr.toNat + s.cec2_len.toNat) := by
    simp; omega
  have h0 : (bytesMem (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
      (workBs.drop s.cec2_len.toNat) ⋆
      (bytesMem s.work_ptr cec2Bs ⋆ fdCtxMem cxPtr s ⋆
        region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
          (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R)) m := by
    rw [hCecLen]; framecalc using hm
  clear hm
  have h1 := bytesMem_to_region_frame hDropLen (by omega) h0
  clear h0
  have h2 := split_region_head (m1 := off - cec2Bs.length)
    (by have := align8Nat_le s.cec2_len.toNat; omega) (by omega) h1
  clear h1
  have hp1 : s.work_ptr + BitVec.ofNat 64 cec2Bs.length +
      BitVec.ofNat 64 (off - cec2Bs.length) = s.pi_val := by
    have := align8Nat_le s.cec2_len.toNat; c0_bv_omega [hPtrPi, hCecLen]
  have hl1 : cxPtr.toNat - (s.work_ptr.toNat + s.cec2_len.toNat) - (off - cec2Bs.length) =
      cxPtr.toNat - (s.work_ptr.toNat + off) := by
    have := align8Nat_le s.cec2_len.toNat; omega
  rw [hp1, hl1] at h2
  have h3 : (region s.pi_val (cxPtr.toNat - (s.work_ptr.toNat + off)) ⋆
      (region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
        (bytesMem s.work_ptr cec2Bs ⋆ fdCtxMem cxPtr s ⋆
          region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
            (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
          R))) m := by
    framecalc using h2
  clear h2
  obtain ⟨piVal, hPiL, h4⟩ := split_aligned_i32 (next := s.remap1_latch)
    (by omega) (by omega) hPtrR1 h3
  clear h3
  have hl2 : cxPtr.toNat - (s.work_ptr.toNat + off) - szPi =
      cxPtr.toNat - (s.work_ptr.toNat + off + szPi) := by omega
  rw [hl2] at h4
  obtain ⟨r1Latch, hR1L, h5⟩ := split_aligned_i32 (next := s.lnxt0)
    (by omega) (by omega) hPtrL0 h4
  clear h4
  have hl3 : cxPtr.toNat - (s.work_ptr.toNat + off + szPi) - szR1 =
      cxPtr.toNat - (s.work_ptr.toNat + off + szPi + szR1) := by omega
  rw [hl3] at h5
  obtain ⟨lnxt0, hL0L, h6⟩ := split_aligned_i32 (next := s.out0)
    (by omega) (by omega) hPtrO0 h5
  clear h5
  have hl4 : cxPtr.toNat - (s.work_ptr.toNat + off + szPi + szR1) - szL0 =
      cxPtr.toNat - (s.work_ptr.toNat + off + szPi + szR1 + szL0) := by omega
  rw [hl4] at h6
  obtain ⟨out0, hO0L, h7⟩ := split_aligned_i32 (next := s.lnxt1)
    (by omega) (by omega) hPtrL1 h6
  clear h6
  have hl5 : cxPtr.toNat - (s.work_ptr.toNat + off + szPi + szR1 + szL0) - szO0 =
      cxPtr.toNat - (s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0) := by omega
  rw [hl5] at h7
  obtain ⟨lnxt1, hL1L, h8⟩ := split_aligned_i32 (next := s.out1)
    (by omega) (by omega) hPtrO1 h7
  clear h7
  have hl6 : cxPtr.toNat - (s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0) - szR1 =
      cxPtr.toNat - (s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1) := by omega
  rw [hl6] at h8
  obtain ⟨out1, hO1L, h9⟩ := split_aligned_i32
    (next := s.out1 + BitVec.ofNat 64 (align8Nat (4 * s.O1.toNat)))
    (by rw [hOEq]; omega) (by omega) rfl h8
  clear h8
  have hPtrEnd : s.out1 + BitVec.ofNat 64 (align8Nat (4 * s.O1.toNat)) =
      BitVec.ofNat 64 scrEnd := by
    rw [hOEq]; dsimp only [scrEnd]
    c0_bv_omega [hOEq, hPtrO1, hPtrL1, hPtrO0, hPtrL0, hPtrR1, hPtrPi]
  have hl7 : cxPtr.toNat - (s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1) -
      align8Nat (4 * s.O1.toNat) = cxPtr.toNat - scrEnd := by
    dsimp only [scrEnd]; rw [hOEq]; omega
  have hlPadO1 : align8Nat (4 * s.O1.toNat) - 4 * s.O1.toNat =
      szO0 - 4 * s.O1.toNat := by
    rw [hOEq]
  rw [hPtrEnd, hl7, hlPadO1] at h9
  refine ⟨cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
    hCecLen, hPiL, hR1L, hL0L, hO0L, hL1L, hO1L, ?_⟩
  unfold fdArenaMem
  dsimp only
  framecalc using h9

/-- FrameCalc V2 WP soundness for `fd_setup_layout`. -/
public theorem fd_setup_layout_wp (Γ : Env) :
    ∀ xs m Q X, fdSetupLayoutSpec xs m Q X → Func.wp Γ fd_setup_layout_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, workBs, R, hWle, hCtxLe, hNoWrap, hWorkLen, hOEq, hOMax,
    hI0Max, hL0Max, hA0Max, hL1Max, hA1Max, hFreeLe, hMapLe, hm, hQ⟩
  rw [fdCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    tactic =>
      let nPiNat := s.I0.toNat + s.L0.toNat + s.n_free.toNat
      let nGNat := s.A0.toNat + s.A1.toNat
      let rawONat := s.O0.toNat + s.n_mapped.toNat
      have hI0B : s.I0.toNat ≤ fdAigerMaxMNat := hI0Max
      have hL0B : s.L0.toNat ≤ fdAigerMaxMNat := hL0Max
      have hA0B : s.A0.toNat ≤ fdAigerMaxMNat := hA0Max
      have hL1B : s.L1.toNat ≤ fdAigerMaxMNat := hL1Max
      have hA1B : s.A1.toNat ≤ fdAigerMaxMNat := hA1Max
      unfold fdAigerMaxMNat fdCecMaxOutNat fdCecMaxNodesNat at *
      refine wp_join_group (ts := [i64])
        (fun (nO64, ()) m' =>
          nO64.toNat = (if rawONat = 0 then 1 else rawONat) ∧
          (bytesMem s.work_ptr workBs ⋆ Eq ((toFdCtx s).At cx) ⋆
            region (cx + BitVec.ofNat 64 fdCtxBytesNat)
              (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R) m')
        ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hZ : rawONat = 0 := by
                  have h0 : (BitVec.setWidth 64 s.O0 + BitVec.setWidth 64 s.n_mapped).toNat = 0 :=
                    congrArg BitVec.toNat ‹_›
                  c0_bv_omega [h0, hOMax, hMapLe, hL1B]
                simp [hZ]; framecalc using hm
            · ftactic =>
                have hNz : rawONat ≠ 0 := by
                  intro hz
                  apply ‹¬ BitVec.setWidth 64 s.O0 + BitVec.setWidth 64 s.n_mapped = 0#64›
                  apply BitVec.eq_of_toNat_eq
                  c0_bv_omega [hz]
                simp only [hNz, ↓reduceIte]
                refine ⟨by c0_bv_omega [hOMax, hMapLe, hL1B], by framecalc using hm⟩)
      rintro _ ⟨nO64, ⟨⟩⟩ m1 ⟨hnO, hm1⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            rw [← fdCtxMem_eq_At] at hm1
            exact hQ false s [] [] [] [] [] [] [] m1 (fun h => by cases h) (fun _ => hm1)
        · ftactic =>
            rw [← fdCtxMem_eq_At] at hm1
            exact hQ false s [] [] [] [] [] [] [] m1 (fun h => by cases h) (fun _ => hm1)
        · ftactic =>
            rw [← fdCtxMem_eq_At] at hm1
            exact hQ false s [] [] [] [] [] [] [] m1 (fun h => by cases h) (fun _ => hm1)
        · ftactic =>
            rename_i mEnd hmEnd
            have hOLe : nO64.toNat ≤ fdCecMaxOutNat := by
              have hNlt : ¬ OfNat.ofNat 65536 % 2 ^ 64 < nO64.toNat := by assumption
              have h6 : (OfNat.ofNat 65536 : Nat) % 2 ^ 64 = 65536 := by decide
              rw [h6] at hNlt
              unfold fdCecMaxOutNat; omega
            have hNodesLt : nPiNat + 1 + nGNat < fdCecMaxNodesNat := by
              have hNle : ¬ OfNat.ofNat 67108864 % 2 ^ 64 ≤
                  (s.I0.toNat + s.L0.toNat + s.n_free.toNat + (1#64).toNat +
                    (s.A0.toNat + s.A1.toNat)) % 2 ^ 64 := by
                assumption
              have h6 : (OfNat.ofNat 67108864 : Nat) % 2 ^ 64 = 67108864 := by decide
              have hSumLt : nPiNat + 1 + nGNat < 2 ^ 64 := by
                dsimp only [nPiNat, nGNat]; omega
              have hMod : (s.I0.toNat + s.L0.toNat + s.n_free.toNat + (1#64).toNat +
                  (s.A0.toNat + s.A1.toNat)) % 2 ^ 64 = nPiNat + 1 + nGNat := by
                change (nPiNat + 1 + nGNat) % 2 ^ 64 = nPiNat + 1 + nGNat
                exact Nat.mod_eq_of_lt hSumLt
              rw [h6, hMod] at hNle
              unfold fdCecMaxNodesNat; omega
            let cec2LenNat := 20 + 8 * nGNat + 8 * nO64.toNat
            let offNat := align8Nat cec2LenNat
            let szPiNat := align8Nat (4 * s.I0.toNat)
            let szR1Nat := align8Nat (4 * s.L1.toNat)
            let szL0Nat := align8Nat (4 * s.L0.toNat)
            let szO0Nat := align8Nat (4 * s.O0.toNat)
            let needNat := offNat + szPiNat + szR1Nat + szL0Nat + szO0Nat + szR1Nat + szO0Nat
            have hCecBd : cec2LenNat + 7 < 2 ^ 64 := by unfold fdCecMaxOutNat at hOLe; omega
            have hOffBd : offNat ≤ cec2LenNat + 7 := align8Nat_le_add7 _
            have hPiBd : 4 * s.I0.toNat + 7 < 2 ^ 64 := by omega
            have hR1Bd : 4 * s.L1.toNat + 7 < 2 ^ 64 := by omega
            have hL0Bd : 4 * s.L0.toNat + 7 < 2 ^ 64 := by omega
            have hO0Bd : 4 * s.O0.toNat + 7 < 2 ^ 64 := by omega
            have hNeedBd : needNat < 2 ^ 64 := by
              have h1 := align8Nat_le_add7 (4 * s.I0.toNat)
              have h2 := align8Nat_le_add7 (4 * s.L1.toNat)
              have h3 := align8Nat_le_add7 (4 * s.L0.toNat)
              have h4 := align8Nat_le_add7 (4 * s.O0.toNat)
              unfold fdCecMaxOutNat at hOLe; omega
            have hCecBv : 20 + 8 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                8 * nO64 = BitVec.ofNat 64 cec2LenNat := by
              apply BitVec.eq_of_toNat_eq; c0_bv_omega [hCecBd]
            have hOffToNat :
                (20 + 8 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                  8 * nO64 + 7 &&& 18446744073709551608).toNat = offNat := by
              rw [hCecBv, show (7 : BitVec 64) = 7#64 from rfl,
                show (18446744073709551608 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
                align8_bv64 cec2LenNat hCecBd, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            have hPiToNat :
                (4 * BitVec.setWidth 64 s.I0 + 7 &&& 18446744073709551608).toNat = szPiNat := by
              rw [show 4 * BitVec.setWidth 64 s.I0 = BitVec.ofNat 64 (4 * s.I0.toNat) by
                  apply BitVec.eq_of_toNat_eq; c0_bv_omega [hPiBd],
                show (7 : BitVec 64) = 7#64 from rfl,
                show (18446744073709551608 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
                align8_bv64 (4 * s.I0.toNat) hPiBd, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by have := align8Nat_le_add7 (4 * s.I0.toNat); omega)]
            have hR1ToNat :
                (4 * BitVec.setWidth 64 s.L1 + 7 &&& 18446744073709551608).toNat = szR1Nat := by
              rw [show 4 * BitVec.setWidth 64 s.L1 = BitVec.ofNat 64 (4 * s.L1.toNat) by
                  apply BitVec.eq_of_toNat_eq; c0_bv_omega [hR1Bd],
                show (7 : BitVec 64) = 7#64 from rfl,
                show (18446744073709551608 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
                align8_bv64 (4 * s.L1.toNat) hR1Bd, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by have := align8Nat_le_add7 (4 * s.L1.toNat); omega)]
            have hL0ToNat :
                (4 * BitVec.setWidth 64 s.L0 + 7 &&& 18446744073709551608).toNat = szL0Nat := by
              rw [show 4 * BitVec.setWidth 64 s.L0 = BitVec.ofNat 64 (4 * s.L0.toNat) by
                  apply BitVec.eq_of_toNat_eq; c0_bv_omega [hL0Bd],
                show (7 : BitVec 64) = 7#64 from rfl,
                show (18446744073709551608 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
                align8_bv64 (4 * s.L0.toNat) hL0Bd, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by have := align8Nat_le_add7 (4 * s.L0.toNat); omega)]
            have hO0ToNat :
                (4 * BitVec.setWidth 64 s.O0 + 7 &&& 18446744073709551608).toNat = szO0Nat := by
              rw [show 4 * BitVec.setWidth 64 s.O0 = BitVec.ofNat 64 (4 * s.O0.toNat) by
                  apply BitVec.eq_of_toNat_eq; c0_bv_omega [hO0Bd],
                show (7 : BitVec 64) = 7#64 from rfl,
                show (18446744073709551608 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
                align8_bv64 (4 * s.O0.toNat) hO0Bd, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by have := align8Nat_le_add7 (4 * s.O0.toNat); omega)]
            have hNlt : ¬ (2 ^ 64 - s.work_ptr.toNat + cx.toNat) % 2 ^ 64 <
                ((20 + 8 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                    8 * nO64 + 7 &&& 18446744073709551608).toNat +
                  (4 * BitVec.setWidth 64 s.I0 + 7 &&& 18446744073709551608).toNat +
                  (4 * BitVec.setWidth 64 s.L1 + 7 &&& 18446744073709551608).toNat +
                  (4 * BitVec.setWidth 64 s.L0 + 7 &&& 18446744073709551608).toNat +
                  (4 * BitVec.setWidth 64 s.O0 + 7 &&& 18446744073709551608).toNat +
                  (4 * BitVec.setWidth 64 s.L1 + 7 &&& 18446744073709551608).toNat +
                  (4 * BitVec.setWidth 64 s.O0 + 7 &&& 18446744073709551608).toNat) %
                  2 ^ 64 := by
              assumption
            rw [hOffToNat, hPiToNat, hR1ToNat, hL0ToNat, hO0ToNat] at hNlt
            change ¬ (2 ^ 64 - s.work_ptr.toNat + cx.toNat) % 2 ^ 64 <
                needNat % 2 ^ 64 at hNlt
            rw [Nat.mod_eq_of_lt hNeedBd] at hNlt
            have hCxLt : cx.toNat < 2 ^ 64 := cx.isLt
            have hDiff : (2 ^ 64 - s.work_ptr.toNat + cx.toNat) % 2 ^ 64 =
                cx.toNat - s.work_ptr.toNat := by
              have hMod : (2 ^ 64 + (cx.toNat - s.work_ptr.toNat)) % 2 ^ 64 =
                  cx.toNat - s.work_ptr.toNat := by
                rw [Nat.add_mod, Nat.mod_self, Nat.zero_add,
                  Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
              rwa [show 2 ^ 64 - s.work_ptr.toNat + cx.toNat =
                  2 ^ 64 + (cx.toNat - s.work_ptr.toNat) by omega]
            rw [hDiff] at hNlt
            have hFits : s.work_ptr.toNat + needNat ≤ cx.toNat := by omega
            let s' : FdCtxState := {
              s with
              n_pi_m := BitVec.setWidth 32
                (BitVec.setWidth 64 s.I0 + BitVec.setWidth 64 s.L0 +
                  BitVec.setWidth 64 s.n_free)
              n_gates_m := BitVec.setWidth 32
                (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1)
              n_out_m := BitVec.setWidth 32 nO64
              cec2_len := 20#64 +
                8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) + 8#64 * nO64
              pi_val := s.work_ptr +
                ((20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                  8#64 * nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64)
              remap1_latch := s.work_ptr +
                ((20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                  8#64 * nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.I0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64)
              lnxt0 := s.work_ptr +
                ((20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                  8#64 * nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.I0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.L1 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64)
              out0 := s.work_ptr +
                ((20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                  8#64 * nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.I0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.L1 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.L0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64)
              lnxt1 := s.work_ptr +
                ((20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                  8#64 * nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.I0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.L1 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.L0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.O0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64)
              out1 := s.work_ptr +
                ((20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                  8#64 * nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.I0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.L1 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.L0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.O0 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                ((4#64 * BitVec.setWidth 64 s.L1 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) }
            have hsCecLen : s'.cec2_len.toNat = cec2LenNat := by
              dsimp only [s', cec2LenNat]; c0_bv_omega [hCecBd]
            have hsPi : s'.n_pi_m.toNat = nPiNat := by
              dsimp only [s', nPiNat]; unfold fdCecMaxNodesNat at hNodesLt
              c0_bv_omega [hI0B, hL0B, hFreeLe, hL1B, hNodesLt]
            have hsG : s'.n_gates_m.toNat = nGNat := by
              dsimp only [s', nGNat]; unfold fdCecMaxNodesNat at hNodesLt
              c0_bv_omega [hA0B, hA1B, hNodesLt]
            have hsO : s'.n_out_m.toNat = nO64.toNat := by
              dsimp only [s']; unfold fdCecMaxOutNat at hOLe
              c0_bv_omega [hOLe]
            have hsPtrPi : s'.pi_val =
                s'.work_ptr + BitVec.ofNat 64 (align8Nat s'.cec2_len.toNat) := by
              rw [hsCecLen]; dsimp only [s']
              have h20 : 20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
                  8#64 * nO64 = BitVec.ofNat 64 cec2LenNat := hCecBv
              rw [h20]
              exact congrArg (s.work_ptr + ·) (align8_bv64 cec2LenNat hCecBd)
            have hsPtrR1 : s'.remap1_latch =
                s'.pi_val + BitVec.ofNat 64 (align8Nat (4 * s'.I0.toNat)) := by
              dsimp only [s']; rw [show 4#64 * BitVec.setWidth 64 s.I0 =
                  BitVec.ofNat 64 (4 * s.I0.toNat) by
                apply BitVec.eq_of_toNat_eq; c0_bv_omega [hPiBd]]
              exact congrArg _ (align8_bv64 (4 * s.I0.toNat) hPiBd)
            have hsPtrL0 : s'.lnxt0 =
                s'.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * s'.L1.toNat)) := by
              dsimp only [s']; rw [show 4#64 * BitVec.setWidth 64 s.L1 =
                  BitVec.ofNat 64 (4 * s.L1.toNat) by
                apply BitVec.eq_of_toNat_eq; c0_bv_omega [hR1Bd]]
              exact congrArg _ (align8_bv64 (4 * s.L1.toNat) hR1Bd)
            have hsPtrO0 : s'.out0 =
                s'.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * s'.L0.toNat)) := by
              dsimp only [s']; rw [show 4#64 * BitVec.setWidth 64 s.L0 =
                  BitVec.ofNat 64 (4 * s.L0.toNat) by
                apply BitVec.eq_of_toNat_eq; c0_bv_omega [hL0Bd]]
              exact congrArg _ (align8_bv64 (4 * s.L0.toNat) hL0Bd)
            have hsPtrL1 : s'.lnxt1 =
                s'.out0 + BitVec.ofNat 64 (align8Nat (4 * s'.O0.toNat)) := by
              dsimp only [s']; rw [show 4#64 * BitVec.setWidth 64 s.O0 =
                  BitVec.ofNat 64 (4 * s.O0.toNat) by
                apply BitVec.eq_of_toNat_eq; c0_bv_omega [hO0Bd]]
              exact congrArg _ (align8_bv64 (4 * s.O0.toNat) hO0Bd)
            have hsPtrO1 : s'.out1 =
                s'.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * s'.L1.toNat)) := by
              dsimp only [s']; rw [show 4#64 * BitVec.setWidth 64 s.L1 =
                  BitVec.ofNat 64 (4 * s.L1.toNat) by
                apply BitVec.eq_of_toNat_eq; c0_bv_omega [hR1Bd]]
              exact congrArg _ (align8_bv64 (4 * s.L1.toNat) hR1Bd)
            have hmEnd' : (bytesMem s'.work_ptr workBs ⋆ fdCtxMem cx s' ⋆
                region (cx + BitVec.ofNat 64 fdCtxBytesNat)
                  (s'.work_ptr.toNat + s'.work_cap.toNat -
                    (cx.toNat + fdCtxBytesNat)) ⋆ R) mEnd := by
              rw [fdCtxMem_eq_At]
              have hEqFd : toFdCtx s' =
                  ((((((((((toFdCtx s).set_n_pi_m s'.n_pi_m).set_n_gates_m s'.n_gates_m).set_n_out_m
                    s'.n_out_m).set_cec2_len s'.cec2_len).set_pi_val s'.pi_val).set_remap1_latch
                      s'.remap1_latch).set_lnxt0 s'.lnxt0).set_out0 s'.out0).set_lnxt1
                        s'.lnxt1).set_out1 s'.out1 := rfl
              rw [hEqFd]
              dsimp only [s']
              framecalc using hmEnd
            obtain ⟨cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
                hC, hP, hR1, hL0, hO0, hL1, hO1, hArena⟩ :=
              bytesMem_to_fdArenaMem (s := s') (cxPtr := cx) (workBs := workBs)
                (R := R) hWle hCtxLe hNoWrap hWorkLen hOEq hsPtrPi hsPtrR1 hsPtrL0
                hsPtrO0 hsPtrL1 hsPtrO1
                (by dsimp only [s']; rw [hsCecLen]; dsimp only [needNat, offNat, szPiNat,
                    szR1Nat, szL0Nat, szO0Nat] at hFits; omega)
                hmEnd'
            exact hQ true s' cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 mEnd
              (fun _ => ⟨hsPi, hsG, by rw [hsO, hnO], by rw [hsO]; exact hOLe,
                by rw [hsPi, hsG]; exact hNodesLt,
                by rw [hsCecLen, hsG, hsO],
                hC, hP, hR1, hL0, hO0, hL1, hO1, hArena,
                ⟨by dsimp only [FdSetupPreserves, s']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                 hsPtrPi, hsPtrR1, hsPtrL0, hsPtrO0, hsPtrL1, hsPtrO1,
                 by dsimp only [s']; rw [hsCecLen]; dsimp only [needNat, offNat, szPiNat,
                   szR1Nat, szL0Nat, szO0Nat] at hFits; omega⟩⟩)
              (fun h => by cases h)

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs