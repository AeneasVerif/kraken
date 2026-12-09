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
# WP Soundness Proofs for `RMAP1` Scanner & Layout (`Cec/FrontDoor/Proofs/StepMiterA.lean`)

Proves `fd_scan_rmap_wp` and `fd_setup_layout_wp` (`set_option framecalc.check true`, `<= std3`).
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

local instance : @Std.Associative (Mem 64 → Prop) Std.ExtHashMap.sep :=
  ⟨Std.ExtHashMap.sep_assoc⟩
local instance : @Std.Commutative (Mem 64 → Prop) Std.ExtHashMap.sep :=
  ⟨Std.ExtHashMap.sep_comm⟩

private theorem sep_perm {P Q : Mem 64 → Prop} (hEq : P = Q) {m : Mem 64} (hm : P m) : Q m :=
  hEq ▸ hm

private theorem rd32LE_bv_at (bs : List UInt8) (pos : Nat) (h : pos + 4 ≤ bs.length) :
    rd32LE bs pos = some (UInt32.ofBitVec (fdRd32At (bs.drop pos) 0).toBitVec, pos + 4) := by
  rw [fdRd32At_drop_zero bs pos h]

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

private def rmapDecodeEntry (w : UInt32) : RMapEntry :=
  if w == rmapFree then .free
  else if w == rmapConst0 then .constVal false
  else if w == rmapConst1 then .constVal true
  else .goldBit (w >>> 1).toNat ((w &&& 1) != 0)

private theorem rmap_ge16 {rl : BitVec 64} {len : Nat}
    (hLen : rl.toNat = len) (hNlt : ¬ rl < 16#64) : 16 ≤ len := by
  rw [BitVec.lt_def, show (16#64 : BitVec 64).toNat = 16 from rfl, hLen] at hNlt
  exact Nat.le_of_not_lt hNlt

private theorem rmap_len_eq {rl : BitVec 64} {l1 : BitVec 32} {nPc32 : UInt32} {len : Nat}
    (hLen : rl.toNat = len)
    (hc : rl = 16#64 + 4#64 * BitVec.setWidth 64 l1 + 8#64 * BitVec.setWidth 64 nPc32.toBitVec) :
    len = 16 + 4 * l1.toNat + 8 * nPc32.toNat := by
  have hToNat := congrArg BitVec.toNat hc
  have hL1Lt := l1.isLt
  have hNPcLt := nPc32.toBitVec.isLt
  rw [hLen] at hToNat
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans hL1Lt (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_trans hNPcLt (by decide : 2 ^ 32 < 2 ^ 64))] at hToNat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hToNat
  exact hToNat

private theorem rmap_entry_off_ptr {rb : BitVec 64} {l1 i : BitVec 32} {nPc len : Nat}
    (hi : i.toNat < l1.toNat) (hLen : len = 16 + 4 * l1.toNat + 8 * nPc)
    (hNw : rb.toNat + len < 2 ^ 64) :
    16 + 4 * i.toNat ≤ len ∧ 16 + 4 * i.toNat + 4 ≤ len ∧
      4 ≤ len - (16 + 4 * i.toNat) ∧
      rb + 16#64 + 4#64 * BitVec.setWidth 64 i = rb + BitVec.ofNat 64 (16 + 4 * i.toNat) := by
  have hi32 := i.isLt
  refine ⟨by omega, by omega, by omega, ?_⟩
  wnf; omega

private theorem rmap_nf_nm_inc {nf nm i l1 : BitVec 32} {accSz : Nat}
    (hi : i.toNat < l1.toNat) (hAcc : accSz = i.toNat)
    (hNfBd : nf.toNat ≤ accSz) (hNm : nm.toNat = accSz - nf.toNat) :
    (nf + 1#32).toNat = nf.toNat + 1 ∧ (nm + 1#32).toNat = nm.toNat + 1 ∧
      (i + 1).toNat = i.toNat + 1 := by
  have hl1 := l1.isLt
  exact ⟨by wnf; omega, by wnf; omega, by wnf; omega⟩

private theorem fd_scan_rmap_entry_push {rmapBs : List UInt8} {L0 L1 : Nat}
    {i nf' nm' : BitVec 32} {nfNat nmNat : Nat} {acc : Array RMapEntry} {w : UInt32}
    (hiLt : i.toNat < L1) (hOff : 16 + 4 * i.toNat + 4 ≤ rmapBs.length)
    (hwEq : w = fdRd32At (rmapBs.drop (16 + 4 * i.toNat)) 0)
    (hIAdd : (i + 1).toNat = i.toNat + 1)
    (hAcc : acc.size = i.toNat)
    (hNf : nfNat = countFreeBefore acc acc.size)
    (hNm : nmNat = acc.size - nfNat)
    (hBd : ∀ t (ht : t < acc.size),
      match acc[t] with | .goldBit idx _ => idx < L0 | _ => True)
    (hParse1 : parseRMapEntriesAux rmapBs L0 L1 16 #[] =
      parseRMapEntriesAux rmapBs L0 (L1 - i.toNat) (16 + 4 * i.toNat) acc)
    (hnf' : nf'.toNat = nfNat + (if w == rmapFree then 1 else 0))
    (hnm' : nm'.toNat = nmNat + (if w == rmapFree then 0 else 1))
    (hOkW : (w ≠ rmapFree ∧ w ≠ rmapConst0 ∧ w ≠ rmapConst1) → (w >>> 1).toNat < L0) :
    let acc' := acc.push (rmapDecodeEntry w)
    (i + 1).toNat ≤ L1 ∧
    acc'.size = (i + 1).toNat ∧
    nf'.toNat = countFreeBefore acc' acc'.size ∧
    nm'.toNat = acc'.size - nf'.toNat ∧
    (∀ t (ht : t < acc'.size),
      match acc'[t] with | .goldBit idx _ => idx < L0 | _ => True) ∧
    (parseRMapEntriesAux rmapBs L0 L1 16 #[] =
      parseRMapEntriesAux rmapBs L0 (L1 - (i + 1).toNat)
        (16 + 4 * (i + 1).toNat) acc') ∧
    L1 - (i + 1).toNat < L1 - i.toNat := by
  have hNfBd : nfNat ≤ acc.size := hNf ▸ countFreeBefore_le acc
  have hrW : rd32LE rmapBs (16 + 4 * i.toNat) = some (w, 16 + 4 * i.toNat + 4) := by
    rw [hwEq]; exact fdRd32At_drop_zero rmapBs (16 + 4 * i.toNat) hOff
  have hP1Next := parseRMapEntriesAux_step (acc := acc) hiLt rfl hrW hOkW
  dsimp only at hP1Next ⊢
  refine ⟨by rw [hIAdd]; exact Nat.succ_le_of_lt hiLt,
    by rw [Array.size_push, hAcc, hIAdd], ?_, ?_, ?_,
    by rw [hIAdd, hParse1]; exact hP1Next,
    by rw [hIAdd]; omega⟩
  · rw [hnf', Array.size_push, countFreeBefore_push, hNf]
    unfold rmapDecodeEntry
    by_cases hwF : w = rmapFree
    · simp [hwF]
    · simp only [beq_false_of_ne hwF, Bool.false_eq_true, ↓reduceIte]
      by_cases hw0 : w = rmapConst0
      · simp [hw0]
      · simp only [beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte]
        by_cases hw1 : w = rmapConst1
        · simp [hw1]
        · simp [beq_false_of_ne hw1]
  · rw [Array.size_push, hnm', hnf', hNm]
    by_cases hwF : w = rmapFree <;> simp [hwF] <;> omega
  · intro t ht
    rw [Array.size_push] at ht
    by_cases ht' : t < acc.size
    · simp only [Array.getElem_push, ht', ↓reduceDIte]
      exact hBd t ht'
    · have htEq : t = acc.size := Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.ge_of_not_lt ht')
      subst htEq
      simp only [Array.getElem_push, ht', ↓reduceDIte]
      unfold rmapDecodeEntry
      by_cases hwF : w = rmapFree
      · simp [hwF]
      · simp only [beq_false_of_ne hwF, Bool.false_eq_true, ↓reduceIte]
        by_cases hw0 : w = rmapConst0
        · simp [hw0]
        · simp only [beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte]
          by_cases hw1 : w = rmapConst1
          · simp [hw1]
          · simp only [beq_false_of_ne hw1, Bool.false_eq_true, ↓reduceIte]
            exact hOkW ⟨hwF, hw0, hw1⟩

private theorem rmap_loop_end {x y : BitVec 32} (hLe : x.toNat ≤ y.toNat) (hNlt : ¬ x < y) :
    x.toNat = y.toNat :=
  Nat.le_antisymm hLe (Nat.ge_of_not_lt fun h => hNlt (BitVec.lt_def.mpr h))

private theorem rmap_pc_off_ptrs {rb : BitVec 64} {l1 k : BitVec 32} {nPc32 : UInt32}
    {pcBase len : Nat}
    (hk : k.toNat < nPc32.toNat) (hPcBase : pcBase = 16 + 4 * l1.toNat)
    (hLen : len = 16 + 4 * l1.toNat + 8 * nPc32.toNat)
    (hNw : rb.toNat + len < 2 ^ 64) :
    pcBase + 8 * k.toNat + 4 ≤ len ∧ pcBase + 8 * k.toNat + 8 ≤ len ∧
      4 ≤ Nat.min 4 (len - (pcBase + 8 * k.toNat)) ∧
      4 ≤ len - (pcBase + 8 * k.toNat + 4) ∧
      rb + (16#64 + 4#64 * BitVec.setWidth 64 l1) + 8#64 * BitVec.setWidth 64 k =
        rb + BitVec.ofNat 64 (pcBase + 8 * k.toNat) ∧
      rb + (16#64 + 4#64 * BitVec.setWidth 64 l1) + 8#64 * BitVec.setWidth 64 k + 4#64 =
        rb + BitVec.ofNat 64 (pcBase + 8 * k.toNat + 4) := by
  have hl1 := l1.isLt; have hk32 := k.isLt
  have hGe4 : 4 ≤ len - (pcBase + 8 * k.toNat) := by omega
  refine ⟨by omega, by omega, Nat.le_min.mpr ⟨Nat.le_refl 4, hGe4⟩, by omega, ?_, ?_⟩
  · subst hPcBase; wnf; omega
  · subst hPcBase; wnf; omega

private theorem rmap_u32_val01 {v : UInt32} (h : ¬ (1 : BitVec 32).toNat < v.toNat) :
    v = 0 ∨ v = 1 := by
  rcases Nat.lt_trichotomy v.toNat 1 with h0 | h1 | h2
  · left; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ h0)))
  · right; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
  · exact absurd h2 h

private theorem rmap_pc_step_arith {k : BitVec 32} {nPc32 : UInt32} {accLen : Nat}
    (hk : k.toNat < nPc32.toNat) (hAcc : accLen = k.toNat) :
    (k + 1).toNat = k.toNat + 1 ∧ k.toNat + 1 ≤ nPc32.toNat ∧
      accLen + 1 = k.toNat + 1 ∧ nPc32.toNat - (k.toNat + 1) < nPc32.toNat - k.toNat := by
  have hNPc := nPc32.toBitVec.isLt
  exact ⟨by wnf; omega, Nat.succ_le_of_lt hk, by rw [hAcc], by omega⟩

/-- WP soundness proof for `fd_scan_rmap` against `fdScanRmapSpec`. -/
public theorem fd_scan_rmap_wp (Γ : Env) (hRd : Γ.Has "fd_rd32" fdRd32Spec) :
    ∀ xs m Q X, fdScanRmapSpec xs m Q X → Func.wp Γ fd_scan_rmap_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, rmapBs, R, hLen, hNw, hm, hQ⟩
  have hFail0 : Q (false, ()) m := hQ false s m (fun h => by cases h) hm
  rw [fdCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic =>
        have hemp : rmapBs.length = 0 := by rw [← hLen, ‹s.rmap_len = 0#64›]; rfl
        have hEq : s.L0.toNat = s.L1.toNat := by simp [‹s.L0 = s.L1›]
        obtain ⟨rm, hParse, hnf, hnm, hnp⟩ := parseRMap_empty_ok (I0 := s.I0.toNat) hemp hEq
        refine hQ true { s with n_free := 0#32, n_mapped := s.L1, n_pi_const := 0#32 } _
          (fun _ => ⟨rm, hParse, ?_⟩) (by rw [fdCtxMem_eq_At]; framecalc)
        rw [hnf, hnm, hnp]
        simp [BitVec.ofNat_toNat]
    · ftactic => exact hFail0
    · tactic =>
        have h16 : 16 ≤ rmapBs.length := rmap_ge16 hLen ‹¬ s.rmap_len < 16#64›
        obtain ⟨Rrm, hRrm⟩ : ∃ Rrm, Rrm = (Eq ((toFdCtx s).At cx) ⋆ R) := ⟨_, rfl⟩
        obtain ⟨hl0, hl1, hl2, hl3, hm16⟩ :=
          bytesMem_split16 h16 (by rw [hRrm]; exact sep_perm (by ac_rfl) hm :
            (bytesMem s.rmap_ptr rmapBs ⋆ Rrm) m)
        have hmFull : (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R) m := hm
        clear hm hRrm
        sym =>
          fcall hRd using hm16
          fsteps_nogrp
          · ftactic => exact hFail0
          · fcall hRd using hm16
            fsteps_nogrp
            · ftactic => exact hFail0
            · fcall hRd using hm16
              fsteps_nogrp
              · ftactic => exact hFail0
              · fcall hRd using hm16
                fsteps_nogrp
                · ftactic => exact hFail0
                · tactic =>
                    rename_i hrNz hrGe16 hmEq hvEq hlEq
                    obtain ⟨nPc32, hnPc32⟩ :
                      ∃ nPc32, nPc32 = fdRd32At ((rmapBs.drop 12).take 4) 0 := ⟨_, rfl⟩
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
                      rw [hnPc32, fdRd32At_take4]
                    have hRmapLen : rmapBs.length = 16 + 4 * s.L1.toNat + 8 * nPc32.toNat :=
                      rmap_len_eq hLen (hnPc32 ▸ hc)
                    have hNwLen : s.rmap_ptr.toNat + rmapBs.length < 2 ^ 64 :=
                      hLen ▸ (hNw hrNz).2
                    clear hm16 Rrm hl0 hl1 hl2 hl3 hrGe16 hmEq hvEq hlEq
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
                            obtain ⟨hOffLe, hOff, hDropGe4, hPtrEq⟩ :=
                              rmap_entry_off_ptr hiLt hRmapLen hNwLen
                            rw [bytesMem_split s.rmap_ptr rmapBs (off := 16 + 4 * i.toNat)
                              hOffLe, ← hPtrEq] at hm
                            have hLenDrop : 4 ≤ (rmapBs.drop (16 + 4 * i.toNat)).length := by
                              rwa [List.length_drop]
                            sym =>
                              fcall hRd
                              fsteps_nogrp
                              tactic =>
                                rw [hPtrEq, ← bytesMem_split s.rmap_ptr rmapBs
                                  (off := 16 + 4 * i.toNat) hOffLe] at hm
                                obtain ⟨w, hwEq⟩ :
                                  ∃ w, w = fdRd32At (rmapBs.drop (16 + 4 * i.toNat)) 0 := ⟨_, rfl⟩
                                obtain ⟨hNfAdd, hNmAdd, hIAdd⟩ :=
                                  rmap_nf_nm_inc hiLt hAcc (hNf ▸ countFreeBefore_le acc) hNm
                                refine wp_join_group (ts := [i32, i32])
                                  (fun (nf', nm', ()) m' =>
                                    nf'.toNat = nf.toNat + (if w == rmapFree then 1 else 0) ∧
                                    nm'.toNat = nm.toNat + (if w == rmapFree then 0 else 1) ∧
                                    ((w ≠ rmapFree ∧ w ≠ rmapConst0 ∧ w ≠ rmapConst1) →
                                      (w >>> 1).toNat < s.L0.toNat) ∧
                                    (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R) m')
                                  ?_ ?_
                                · rintro _ ⟨nf', nm', ⟨⟩⟩ m' ⟨hnf', hnm', hOkW, hm'⟩
                                  have hPush := fd_scan_rmap_entry_push (L0 := s.L0.toNat)
                                    hiLt hOff hwEq hIAdd hAcc hNf hNm hBd hParse1
                                    hnf' hnm' hOkW
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact ⟨acc.push (rmapDecodeEntry w),
                                        ⟨hPush.1, hPush.2.1, hPush.2.2.1, hPush.2.2.2.1,
                                         hPush.2.2.2.2.1, hPush.2.2.2.2.2.1, by framecalc⟩,
                                        hPush.2.2.2.2.2.2⟩
                                · intro Js hJs
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hwF : w = rmapFree := UInt32.eq_of_toBitVec_eq (by
                                          rw [hwEq]
                                          exact ‹(fdRd32At (rmapBs.drop (16 + 4 * i.toNat))
                                            0).toBitVec = 4294967295#32›)
                                        simp [hwF, hNfAdd]; framecalc
                                    · tactic =>
                                        have hwNeF : w ≠ rmapFree := fun h => by
                                          apply ‹(fdRd32At (rmapBs.drop (16 + 4 * i.toNat))
                                            0).toBitVec ≠ 4294967295#32›
                                          exact hwEq ▸ congrArg UInt32.toBitVec h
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
                                              refine ⟨by simp [hwNeF],
                                                by simp [hwNeF, hnm'', hNmAdd],
                                                fun ⟨_, h0, h1⟩ => hOk2 ⟨h0, h1⟩, hm''⟩
                                        · intro Js1 hJs1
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
                                                      rw [hwEq]
                                                      exact ‹(fdRd32At (rmapBs.drop
                                                        (16 + 4 * i.toNat)) 0).toBitVec =
                                                        4294967294#32›)
                                                  exact ⟨Or.inl hw0, by framecalc⟩
                                              · ftactic =>
                                                  have hw1 : w = rmapConst1 :=
                                                    UInt32.eq_of_toBitVec_eq (by
                                                      rw [hwEq]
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
                                                      (by simpa [hwEq, BitVec.toNat_ushiftRight,
                                                        Nat.shiftRight_eq_div_pow,
                                                        Nat.pow_one] using hc)
                                                  refine ⟨rfl, fun _ => hL0Lt, by framecalc⟩
                        · tactic =>
                            have hIEq : i.toNat = s.L1.toNat := rmap_loop_end hI ‹¬ i < s.L1›
                            have hEnt :
                                parseRMapEntriesAux rmapBs s.L0.toNat s.L1.toNat 16 #[] =
                                  some (acc, 16 + 4 * s.L1.toNat) := by
                              rw [hParse1, hIEq, Nat.sub_self]; rfl
                            obtain ⟨pcBase, hPcBase⟩ :
                              ∃ pcBase, pcBase = 16 + 4 * s.L1.toNat := ⟨_, rfl⟩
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
                                        rw [hnPc32]
                                        exact ‹k < (fdRd32At ((rmapBs.drop 12).take 4) 0).toBitVec›
                                      exact BitVec.lt_def.mp hlt
                                    obtain ⟨hOff1, hOff2, hMin1, hMin2, hPtr1, hPtr2⟩ :=
                                      rmap_pc_off_ptrs hkLt hPcBase hRmapLen hNwLen
                                    rw [bytesMem_slice s.rmap_ptr rmapBs
                                      (off := pcBase + 8 * k.toNat) (len := 4) hOff1,
                                      ← hPtr1, ← hPtr2] at hm
                                    have hL1 : 4 ≤
                                        ((rmapBs.drop (pcBase + 8 * k.toNat)).take 4).length := by
                                      simpa [List.length_take, List.length_drop] using hMin1
                                    have hL2 :
                                        4 ≤ (rmapBs.drop (pcBase + 8 * k.toNat + 4)).length := by
                                      rwa [List.length_drop]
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
                                          obtain ⟨pi32, hPiEq⟩ : ∃ pi32, pi32 = fdRd32At
                                            ((rmapBs.drop (pcBase + 8 * k.toNat)).take 4) 0 :=
                                            ⟨_, rfl⟩
                                          obtain ⟨val32, hValEq⟩ : ∃ val32, val32 =
                                            fdRd32At (rmapBs.drop (pcBase + 8 * k.toNat + 4)) 0 :=
                                            ⟨_, rfl⟩
                                          have hPiLt : pi32.toNat < s.I0.toNat :=
                                            Nat.lt_of_not_le (hPiEq ▸ ‹_›)
                                          have hVal01 : val32 = 0 ∨ val32 = 1 :=
                                            rmap_u32_val01 (by simpa [hValEq] using hc)
                                          refine wp_join_group (ts := [])
                                            (fun () m' =>
                                              (∀ p, prevOpt = some p → p < pi32.toNat) ∧
                                              (Eq ((toFdCtx s).At cx) ⋆
                                                bytesMem s.rmap_ptr rmapBs ⋆ R) m')
                                            ?_ ?_
                                          · rintro _ ⟨⟩ mOk ⟨hMono, hmOk⟩
                                            obtain ⟨hkAdd, hkNextLe, hAccNext, hkDec⟩ :=
                                              rmap_pc_step_arith hkLt hAccPc
                                            have hr1' :=
                                              fdRd32At_drop_zero rmapBs (pcBase + 8 * k.toNat) hOff1
                                            have hr1 : rd32LE rmapBs (pcBase + 8 * k.toNat) =
                                                some (pi32, pcBase + 8 * k.toNat + 4) := by
                                              rw [hPiEq, fdRd32At_take4]; exact hr1'
                                            have hr2 : rd32LE rmapBs (pcBase + 8 * k.toNat + 4) =
                                                some (val32, pcBase + 8 * k.toNat + 8) := by
                                              rw [hValEq]
                                              exact fdRd32At_drop_zero rmapBs
                                                (pcBase + 8 * k.toNat + 4) hOff2
                                            have hP2Next :=
                                              parseRMapPiConstsAux_step' (acc := accPc)
                                                (prev := prevOpt) hkLt hr1 hr2 hPiLt hVal01 hMono
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine ⟨((pi32.toNat, val32 == 1) :: accPc,
                                                  some pi32.toNat),
                                                  ⟨by rw [hkAdd]; exact hkNextLe,
                                                   by rw [List.length_cons, hkAdd, hAccNext],
                                                   fun h => absurd h (by decide),
                                                   fun _ => ⟨pi32.toNat, rfl,
                                                     by rw [← hPiEq]; rfl⟩,
                                                   by rw [hkAdd, hParse2]; exact hP2Next,
                                                   hmOk⟩,
                                                  by rw [hkAdd]; exact hkDec⟩
                                          · intro Js hJs
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine hQ false s _ (fun h => by cases h) ?_
                                                  rw [fdCtxMem_eq_At]; framecalc
                                              · ftactic =>
                                                  obtain ⟨p, hpOpt, hpEq⟩ := hHasPrev1 ‹_›
                                                  have hNotLeBv : ¬ pi32.toBitVec ≤ prev :=
                                                    hPiEq ▸ ‹_›
                                                  have hNotLe : ¬ pi32.toNat ≤ prev.toNat :=
                                                    fun h => hNotLeBv (BitVec.le_def.mpr h)
                                                  refine ⟨fun q hq => ?_, by framecalc⟩
                                                  rw [hpOpt] at hq; cases hq
                                                  exact hpEq ▸ Nat.lt_of_not_le hNotLe
                                              · ftactic =>
                                                  have hNone := hHasPrev0 ‹_›
                                                  refine ⟨fun q hq => ?_, by framecalc⟩
                                                  rw [hNone] at hq; cases hq
                                · ftactic =>
                                    have hkEq : k.toNat = nPc32.toNat :=
                                      rmap_loop_end hK (hnPc32 ▸
                                        ‹¬ k < (fdRd32At ((rmapBs.drop 12).take 4) 0).toBitVec›)
                                    rw [hPcBase] at hParse2
                                    exact fd_scan_rmap_finish hQ h16 hmMagic hvVer hlL1 hnPcEq
                                      hRmapLen hEnt (by rw [hAcc, hIEq]) hNf hNm hkEq hAccPc
                                      hParse2 (by
                                        show (Eq (((((toFdCtx s).set_n_free nf).set_n_mapped
                                          nm).set_n_pi_const nPc32.toBitVec).At cx) ⋆
                                          bytesMem s.rmap_ptr rmapBs ⋆ R) _
                                        rw [hnPc32]; framecalc)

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
    rw [ptr_add_ofNat_assoc, Nat.add_sub_of_le (align8Nat_le (4 * k)), hNext]
  rw [hSub, hPtr] at h2
  exact ⟨xs, hxs, by framecalc using h2⟩

private theorem bytesMem_to_region_frame {a : BitVec 64} {xs : List UInt8} {n : Nat}
    (hlen : xs.length = n) (hn : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytesMem a xs ⋆ R) m) : (region a n ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  exact sep_iff.mpr ⟨ml, mr, hun, hdisj, bytesMem_to_region_len hlen hn hl, hr⟩

private theorem arena_carve_arith
    {w cx cap wLen c2 off szPi szR1 szL0 szO0 szO1 scrEnd : Nat}
    (hCtxLe : cx + fdCtxBytesNat ≤ w + cap)
    (hNw : w + cap < 2 ^ 64) (hWLen : wLen = cx - w)
    (hOff : off = align8Nat c2) (hScr : scrEnd = w + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0)
    (hOEq : szO1 = szO0) (hScrLe : scrEnd ≤ cx) :
    c2 ≤ wLen ∧
    wLen - c2 = cx - (w + c2) ∧
    cx - (w + c2) ≤ 2 ^ 64 ∧
    off - c2 ≤ cx - (w + c2) ∧
    cx - (w + c2) - (off - c2) = cx - (w + off) ∧
    szPi ≤ cx - (w + off) ∧ cx - (w + off) ≤ 2 ^ 64 ∧
    cx - (w + off) - szPi = cx - (w + off + szPi) ∧
    szR1 ≤ cx - (w + off + szPi) ∧ cx - (w + off + szPi) ≤ 2 ^ 64 ∧
    cx - (w + off + szPi) - szR1 = cx - (w + off + szPi + szR1) ∧
    szL0 ≤ cx - (w + off + szPi + szR1) ∧ cx - (w + off + szPi + szR1) ≤ 2 ^ 64 ∧
    cx - (w + off + szPi + szR1) - szL0 = cx - (w + off + szPi + szR1 + szL0) ∧
    szO0 ≤ cx - (w + off + szPi + szR1 + szL0) ∧
    cx - (w + off + szPi + szR1 + szL0) ≤ 2 ^ 64 ∧
    cx - (w + off + szPi + szR1 + szL0) - szO0 = cx - (w + off + szPi + szR1 + szL0 + szO0) ∧
    szR1 ≤ cx - (w + off + szPi + szR1 + szL0 + szO0) ∧
    cx - (w + off + szPi + szR1 + szL0 + szO0) ≤ 2 ^ 64 ∧
    cx - (w + off + szPi + szR1 + szL0 + szO0) - szR1 =
      cx - (w + off + szPi + szR1 + szL0 + szO0 + szR1) ∧
    szO1 ≤ cx - (w + off + szPi + szR1 + szL0 + szO0 + szR1) ∧
    cx - (w + off + szPi + szR1 + szL0 + szO0 + szR1) ≤ 2 ^ 64 ∧
    cx - (w + off + szPi + szR1 + szL0 + szO0 + szR1) - szO1 = cx - scrEnd ∧
    scrEnd < 2 ^ 64 := by
  have hAl := align8Nat_le c2
  subst hWLen hOff hScr hOEq
  unfold fdCtxBytesNat at hCtxLe
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem arena_ptr_end {wp : BitVec 64} {off szPi szR1 szL0 szO0 scrEnd : Nat}
    (hScr : scrEnd = wp.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0)
    (hLt : scrEnd < 2 ^ 64) :
    wp + BitVec.ofNat 64 off + BitVec.ofNat 64 szPi + BitVec.ofNat 64 szR1 +
      BitVec.ofNat 64 szL0 + BitVec.ofNat 64 szO0 + BitVec.ofNat 64 szR1 +
      BitVec.ofNat 64 szO0 = BitVec.ofNat 64 scrEnd := by
  simp only [ptr_add_ofNat_assoc]
  apply BitVec.eq_of_toNat_eq
  subst hScr; wnf; omega

private theorem bytesMem_to_fdArenaMem {s : FdCtxState} {cxPtr : BitVec 64}
    {workBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (_hWle : s.work_ptr.toNat ≤ cxPtr.toNat)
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
  obtain ⟨off, hOff⟩ : ∃ off, off = align8Nat s.cec2_len.toNat := ⟨_, rfl⟩
  obtain ⟨szPi, hSzPi⟩ : ∃ szPi, szPi = align8Nat (4 * s.I0.toNat) := ⟨_, rfl⟩
  obtain ⟨szR1, hSzR1⟩ : ∃ szR1, szR1 = align8Nat (4 * s.L1.toNat) := ⟨_, rfl⟩
  obtain ⟨szL0, hSzL0⟩ : ∃ szL0, szL0 = align8Nat (4 * s.L0.toNat) := ⟨_, rfl⟩
  obtain ⟨szO0, hSzO0⟩ : ∃ szO0, szO0 = align8Nat (4 * s.O0.toNat) := ⟨_, rfl⟩
  obtain ⟨scrEnd, hScr⟩ :
    ∃ scrEnd, scrEnd = s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0 :=
    ⟨_, rfl⟩
  have hScrLe' : scrEnd ≤ cxPtr.toNat := by
    simpa only [hScr, hOff, hSzPi, hSzR1, hSzL0, hSzO0] using hScrLe
  obtain ⟨hCecLe, hSub0, hBd0, hOffLe, hl1,
      hPiLe, hPiBd, hl2, hR1Le, hR1Bd, hl3, hL0Le, hL0Bd, hl4,
      hO0Le, hO0Bd, hl5, hL1Le, hL1Bd, hl6, hO1Le, hO1Bd, hl7, hScrLt⟩ :=
    arena_carve_arith (szO1 := align8Nat (4 * s.O1.toNat))
      hCtxLe hNoWrap hWorkLen hOff hScr (by rw [hOEq, hSzO0]) hScrLe'
  rw [bytesMem_split s.work_ptr workBs (off := s.cec2_len.toNat) hCecLe] at hm
  obtain ⟨cec2Bs, hCecDef⟩ : ∃ cec2Bs, cec2Bs = workBs.take s.cec2_len.toNat := ⟨_, rfl⟩
  have hCecLen : cec2Bs.length = s.cec2_len.toNat := by
    rw [hCecDef, List.length_take]; exact Nat.min_eq_left hCecLe
  have hDropLen : (workBs.drop s.cec2_len.toNat).length =
      cxPtr.toNat - (s.work_ptr.toNat + s.cec2_len.toNat) := by
    rw [List.length_drop]; exact hSub0
  have h0 : (bytesMem (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
      (workBs.drop s.cec2_len.toNat) ⋆
      (bytesMem s.work_ptr cec2Bs ⋆ fdCtxMem cxPtr s ⋆
        region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
          (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R)) m := by
    rw [hCecLen, hCecDef]; framecalc using hm
  clear hm
  have h1 := bytesMem_to_region_frame hDropLen hBd0 h0
  clear h0
  have h2 := split_region_head (m1 := off - cec2Bs.length) (hCecLen ▸ hOffLe) hBd0 h1
  clear h1
  have hp1 : s.work_ptr + BitVec.ofNat 64 cec2Bs.length +
      BitVec.ofNat 64 (off - cec2Bs.length) = s.pi_val := by
    rw [ptr_add_ofNat_assoc,
      Nat.add_sub_of_le (by rw [hCecLen, hOff]; exact align8Nat_le s.cec2_len.toNat),
      hOff, hPtrPi]
  have hl1' : cxPtr.toNat - (s.work_ptr.toNat + s.cec2_len.toNat) - (off - cec2Bs.length) =
      cxPtr.toNat - (s.work_ptr.toNat + off) := hCecLen ▸ hl1
  rw [hp1, hl1'] at h2
  have h3 : (region s.pi_val (cxPtr.toNat - (s.work_ptr.toNat + off)) ⋆
      (region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
        (bytesMem s.work_ptr cec2Bs ⋆ fdCtxMem cxPtr s ⋆
          region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
            (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
          R))) m := by
    framecalc using h2
  clear h2
  obtain ⟨piVal, hPiL, h4⟩ := split_aligned_i32 (next := s.remap1_latch)
    (hSzPi ▸ hPiLe) hPiBd hPtrR1 h3
  clear h3
  rw [← hSzPi, hl2] at h4
  obtain ⟨r1Latch, hR1L, h5⟩ := split_aligned_i32 (next := s.lnxt0)
    (hSzR1 ▸ hR1Le) hR1Bd hPtrL0 h4
  clear h4
  rw [← hSzR1, hl3] at h5
  obtain ⟨lnxt0, hL0L, h6⟩ := split_aligned_i32 (next := s.out0)
    (hSzL0 ▸ hL0Le) hL0Bd hPtrO0 h5
  clear h5
  rw [← hSzL0, hl4] at h6
  obtain ⟨out0, hO0L, h7⟩ := split_aligned_i32 (next := s.lnxt1)
    (hSzO0 ▸ hO0Le) hO0Bd hPtrL1 h6
  clear h6
  rw [← hSzO0, hl5] at h7
  obtain ⟨lnxt1, hL1L, h8⟩ := split_aligned_i32 (next := s.out1)
    (hSzR1 ▸ hL1Le) hL1Bd hPtrO1 h7
  clear h7
  rw [← hSzR1, hl6] at h8
  obtain ⟨out1, hO1L, h9⟩ := split_aligned_i32
    (next := s.out1 + BitVec.ofNat 64 (align8Nat (4 * s.O1.toNat)))
    hO1Le hO1Bd rfl h8
  clear h8
  have hPtrEnd : s.out1 + BitVec.ofNat 64 (align8Nat (4 * s.O1.toNat)) =
      BitVec.ofNat 64 scrEnd := by
    rw [hOEq, hPtrO1, hPtrL1, hPtrO0, hPtrL0, hPtrR1, hPtrPi,
      ← hOff, ← hSzPi, ← hSzR1, ← hSzL0, ← hSzO0]
    exact arena_ptr_end hScr hScrLt
  have hlPadO1 : align8Nat (4 * s.O1.toNat) - 4 * s.O1.toNat =
      szO0 - 4 * s.O1.toNat := by
    rw [hOEq, ← hSzO0]
  rw [hPtrEnd, hl7, hlPadO1] at h9
  refine ⟨cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
    hCecLen, hPiL, hR1L, hL0L, hO0L, hL1L, hO1L, ?_⟩
  unfold fdArenaMem
  dsimp only
  rw [← hOff, ← hSzPi, ← hSzR1, ← hSzL0, ← hSzO0, ← hScr]
  exact sep_perm (by ac_rfl) h9

private def fdSetupCec2Bv (s : FdCtxState) (nO64 : BitVec 64) : BitVec 64 :=
  20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) + 8#64 * nO64

private def fdSetupAlign32 (x : BitVec 32) : BitVec 64 :=
  (4#64 * BitVec.setWidth 64 x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64

private def fdSetupNextState (s : FdCtxState) (nO64 : BitVec 64) : FdCtxState :=
  let c2 := fdSetupCec2Bv s nO64
  let off := (c2 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
  let pPi := s.work_ptr + off
  let pR1 := pPi + fdSetupAlign32 s.I0
  let pL0 := pR1 + fdSetupAlign32 s.L1
  let pO0 := pL0 + fdSetupAlign32 s.L0
  let pL1 := pO0 + fdSetupAlign32 s.O0
  let pO1 := pL1 + fdSetupAlign32 s.L1
  { s with
    n_pi_m := BitVec.setWidth 32
      (BitVec.setWidth 64 s.I0 + BitVec.setWidth 64 s.L0 + BitVec.setWidth 64 s.n_free)
    n_gates_m := BitVec.setWidth 32 (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1)
    n_out_m := BitVec.setWidth 32 nO64
    cec2_len := c2
    pi_val := pPi
    remap1_latch := pR1
    lnxt0 := pL0
    out0 := pO0
    lnxt1 := pL1
    out1 := pO1 }

private theorem fd_setup_align32_eq (x : BitVec 32) (hx : x.toNat ≤ fdAigerMaxMNat) :
    4 * x.toNat + 7 < 2 ^ 40 ∧
    fdSetupAlign32 x = BitVec.ofNat 64 (align8Nat (4 * x.toNat)) ∧
    (4 * BitVec.setWidth 64 x + 7 &&& 18446744073709551608).toNat =
      align8Nat (4 * x.toNat) := by
  unfold fdAigerMaxMNat at hx
  have hBd40 : 4 * x.toNat + 7 < 2 ^ 40 := by omega
  have hBd : 4 * x.toNat + 7 < 2 ^ 64 := Nat.lt_trans hBd40 (by decide)
  have h4 : 4#64 * BitVec.setWidth 64 x = BitVec.ofNat 64 (4 * x.toNat) := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have hEq : fdSetupAlign32 x = BitVec.ofNat 64 (align8Nat (4 * x.toNat)) := by
    unfold fdSetupAlign32; rw [h4]; exact align8_bv64 (4 * x.toNat) hBd
  have hAlLt : align8Nat (4 * x.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (align8Nat_le_add7 _) hBd
  refine ⟨hBd40, hEq, ?_⟩
  change (fdSetupAlign32 x).toNat = align8Nat (4 * x.toNat)
  rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]

private theorem toFdCtx_fdSetupNextState (s : FdCtxState) (nO64 : BitVec 64) :
    ((((((((((toFdCtx s).set_n_pi_m
      (BitVec.setWidth 32
        (BitVec.setWidth 64 s.I0 + BitVec.setWidth 64 s.L0 + BitVec.setWidth 64 s.n_free))
      ).set_n_gates_m
        (BitVec.setWidth 32 (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1))
      ).set_n_out_m (BitVec.setWidth 32 nO64)
      ).set_cec2_len (fdSetupCec2Bv s nO64)
      ).set_pi_val (s.work_ptr + ((fdSetupCec2Bv s nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64))
      ).set_remap1_latch
        (s.work_ptr + ((fdSetupCec2Bv s nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
          fdSetupAlign32 s.I0)
      ).set_lnxt0
        (s.work_ptr + ((fdSetupCec2Bv s nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
          fdSetupAlign32 s.I0 + fdSetupAlign32 s.L1)
      ).set_out0
        (s.work_ptr + ((fdSetupCec2Bv s nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
          fdSetupAlign32 s.I0 + fdSetupAlign32 s.L1 + fdSetupAlign32 s.L0)
      ).set_lnxt1
        (s.work_ptr + ((fdSetupCec2Bv s nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
          fdSetupAlign32 s.I0 + fdSetupAlign32 s.L1 + fdSetupAlign32 s.L0 + fdSetupAlign32 s.O0)
      ).set_out1
        (s.work_ptr + ((fdSetupCec2Bv s nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
          fdSetupAlign32 s.I0 + fdSetupAlign32 s.L1 + fdSetupAlign32 s.L0 + fdSetupAlign32 s.O0 +
          fdSetupAlign32 s.L1) =
      toFdCtx (fdSetupNextState s nO64) := rfl

private theorem fd_setup_sum_nodes_lt
    {i0 l0 nf a0 a1 l1 : Nat}
    (hI0 : i0 ≤ fdAigerMaxMNat) (hL0 : l0 ≤ fdAigerMaxMNat) (hA0 : a0 ≤ fdAigerMaxMNat)
    (hL1 : l1 ≤ fdAigerMaxMNat) (hA1 : a1 ≤ fdAigerMaxMNat) (hFree : nf ≤ l1) :
    i0 + l0 + nf + 1 + (a0 + a1) < 2 ^ 64 := by
  unfold fdAigerMaxMNat at *; omega

private theorem fd_setup_cec2_bd {a0 a1 nO : Nat}
    (hA0 : a0 ≤ fdAigerMaxMNat) (hA1 : a1 ≤ fdAigerMaxMNat) (hO : nO ≤ fdCecMaxOutNat) :
    20 + 8 * (a0 + a1) + 8 * nO + 7 < 2 ^ 40 := by
  unfold fdAigerMaxMNat fdCecMaxOutNat at *; omega

private theorem fd_setup_cec2_bv_eq (s : FdCtxState) (nO64 : BitVec 64)
    (hBd40 : 20 + 8 * (s.A0.toNat + s.A1.toNat) + 8 * nO64.toNat + 7 < 2 ^ 40) :
    fdSetupCec2Bv s nO64 =
      BitVec.ofNat 64 (20 + 8 * (s.A0.toNat + s.A1.toNat) + 8 * nO64.toNat) := by
  have hBd : 20 + 8 * (s.A0.toNat + s.A1.toNat) + 8 * nO64.toNat + 7 < 2 ^ 64 :=
    Nat.lt_trans hBd40 (by decide)
  unfold fdSetupCec2Bv; apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem fd_setup_need_lt {c2 i0 l1 l0 o0 : Nat}
    (hC : c2 + 7 < 2 ^ 40) (hI : 4 * i0 + 7 < 2 ^ 40) (hR : 4 * l1 + 7 < 2 ^ 40)
    (hL : 4 * l0 + 7 < 2 ^ 40) (hOu : 4 * o0 + 7 < 2 ^ 40) :
    align8Nat c2 + align8Nat (4 * i0) + align8Nat (4 * l1) + align8Nat (4 * l0) +
      align8Nat (4 * o0) + align8Nat (4 * l1) + align8Nat (4 * o0) < 2 ^ 64 := by
  have h0 := align8Nat_le_add7 c2; have h1 := align8Nat_le_add7 (4 * i0)
  have h2 := align8Nat_le_add7 (4 * l1); have h3 := align8Nat_le_add7 (4 * l0)
  have h4 := align8Nat_le_add7 (4 * o0)
  omega

private theorem fd_setup_fits_le {w cx o p r1 l0 o0 : Nat}
    (hWle : w ≤ cx) (hCxLt : cx < 2 ^ 64)
    (hNeedLt : o + p + r1 + l0 + o0 + r1 + o0 < 2 ^ 64)
    (hNlt : ¬ (2 ^ 64 - w + cx) % 2 ^ 64 < (o + p + r1 + l0 + o0 + r1 + o0) % 2 ^ 64) :
    w + (o + p + r1 + l0 + o0 + r1 + o0) ≤ cx := by
  have hDiff : (2 ^ 64 - w + cx) % 2 ^ 64 = cx - w := by
    rw [show 2 ^ 64 - w + cx = 2 ^ 64 + (cx - w) by omega,
      Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hDiff, Nat.mod_eq_of_lt hNeedLt] at hNlt
  omega

private theorem fd_setup_u32_sum3 (a b c : BitVec 32)
    (hLt : a.toNat + b.toNat + c.toNat < 2 ^ 32) :
    (BitVec.setWidth 32
      (BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c)).toNat =
      a.toNat + b.toNat + c.toNat := by
  wnf; omega

private theorem fd_setup_u32_sum2 (a b : BitVec 32)
    (hLt : a.toNat + b.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 a + BitVec.setWidth 64 b)).toNat =
      a.toNat + b.toNat := by
  wnf; omega

private theorem fd_setup_u64_sum2_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  wnf; omega

private theorem fd_setup_layout_finish
    (s : FdCtxState) (cx nO64 : BitVec 64) (workBs : List UInt8)
    (R : Mem 64 → Prop) (Q : Post [.bool]) (mEnd : Mem 64)
    (hWle : s.work_ptr.toNat ≤ cx.toNat)
    (hCtxLe : cx.toNat + fdCtxBytesNat ≤ s.work_ptr.toNat + s.work_cap.toNat)
    (hNoWrap : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hWorkLen : workBs.length = cx.toNat - s.work_ptr.toNat)
    (hOEq : s.O1 = s.O0)
    (hOMax : s.O0.toNat ≤ fdCecMaxOutNat)
    (hI0Max : s.I0.toNat ≤ fdAigerMaxMNat)
    (hL0Max : s.L0.toNat ≤ fdAigerMaxMNat)
    (hA0Max : s.A0.toNat ≤ fdAigerMaxMNat)
    (hL1Max : s.L1.toNat ≤ fdAigerMaxMNat)
    (hA1Max : s.A1.toNat ≤ fdAigerMaxMNat)
    (hFreeLe : s.n_free.toNat ≤ s.L1.toNat)
    (hnO : nO64.toNat = if s.O0.toNat + s.n_mapped.toNat = 0 then 1
                        else s.O0.toNat + s.n_mapped.toNat)
    (hNltOut : ¬ OfNat.ofNat 65536 % 2 ^ 64 < nO64.toNat)
    (hNleNodes : ¬ OfNat.ofNat 67108864 % 2 ^ 64 ≤
      (s.I0.toNat + s.L0.toNat + s.n_free.toNat + (1#64).toNat +
        (s.A0.toNat + s.A1.toNat)) % 2 ^ 64)
    (hNltNeed : ¬ (2 ^ 64 - s.work_ptr.toNat + cx.toNat) % 2 ^ 64 <
      ((20 + 8 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
          8 * nO64 + 7 &&& 18446744073709551608).toNat +
        (4 * BitVec.setWidth 64 s.I0 + 7 &&& 18446744073709551608).toNat +
        (4 * BitVec.setWidth 64 s.L1 + 7 &&& 18446744073709551608).toNat +
        (4 * BitVec.setWidth 64 s.L0 + 7 &&& 18446744073709551608).toNat +
        (4 * BitVec.setWidth 64 s.O0 + 7 &&& 18446744073709551608).toNat +
        (4 * BitVec.setWidth 64 s.L1 + 7 &&& 18446744073709551608).toNat +
        (4 * BitVec.setWidth 64 s.O0 + 7 &&& 18446744073709551608).toNat) % 2 ^ 64)
    (hmEnd : (bytesMem s.work_ptr workBs ⋆
      Eq ((toFdCtx (fdSetupNextState s nO64)).At cx) ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R) mEnd)
    (hQ : ∀ (ok : Bool) (s' : FdCtxState) (cec2Bs : List UInt8)
      (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (m' : Mem 64),
      (ok = true →
        s'.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + s.n_free.toNat ∧
        s'.n_gates_m.toNat = s.A0.toNat + s.A1.toNat ∧
        s'.n_out_m.toNat = (if s.O0.toNat + s.n_mapped.toNat = 0 then 1
                            else s.O0.toNat + s.n_mapped.toNat) ∧
        s'.n_out_m.toNat ≤ fdCecMaxOutNat ∧
        s'.n_pi_m.toNat + 1 + s'.n_gates_m.toNat < fdCecMaxNodesNat ∧
        s'.cec2_len.toNat = 20 + 8 * s'.n_gates_m.toNat + 8 * s'.n_out_m.toNat ∧
        cec2Bs.length = s'.cec2_len.toNat ∧
        piVal.length = s.I0.toNat ∧ r1Latch.length = s.L1.toNat ∧
        lnxt0.length = s.L0.toNat ∧ out0.length = s.O0.toNat ∧
        lnxt1.length = s.L1.toNat ∧ out1.length = s.O1.toNat ∧
        (fdArenaMem s' cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' ∧
        FdSetupPreserves s' s ∧ FdArenaPtrs s' cx) →
      (ok = false →
        (bytesMem s.work_ptr workBs ⋆ fdCtxMem cx s' ⋆
          region (cx + BitVec.ofNat 64 fdCtxBytesNat)
            (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R) m') →
      Q (ok, ()) m') :
    Q (true, ()) mEnd := by
  have hOLe : nO64.toNat ≤ fdCecMaxOutNat := by
    have h6 : (OfNat.ofNat 65536 : Nat) % 2 ^ 64 = 65536 := by decide
    rw [h6] at hNltOut; exact Nat.le_of_not_lt hNltOut
  have hNodesLt :
      s.I0.toNat + s.L0.toNat + s.n_free.toNat + 1 + (s.A0.toNat + s.A1.toNat) <
        fdCecMaxNodesNat := by
    have h6 : (OfNat.ofNat 67108864 : Nat) % 2 ^ 64 = 67108864 := by decide
    have hSumLt := fd_setup_sum_nodes_lt hI0Max hL0Max hA0Max hL1Max hA1Max hFreeLe
    rw [h6, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hSumLt] at hNleNodes
    exact Nat.lt_of_not_le hNleNodes
  have hCecBd40 := fd_setup_cec2_bd hA0Max hA1Max hOLe
  have hCecBd : 20 + 8 * (s.A0.toNat + s.A1.toNat) + 8 * nO64.toNat + 7 < 2 ^ 64 :=
    Nat.lt_trans hCecBd40 (by decide)
  have hCecBv := fd_setup_cec2_bv_eq s nO64 hCecBd40
  have hOffEq : ((fdSetupCec2Bv s nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat (20 + 8 * (s.A0.toNat + s.A1.toNat) + 8 * nO64.toNat)) := by
    rw [hCecBv]; exact align8_bv64 _ hCecBd
  have hOffToNat :
      (20 + 8 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) +
        8 * nO64 + 7 &&& 18446744073709551608).toNat =
        align8Nat (20 + 8 * (s.A0.toNat + s.A1.toNat) + 8 * nO64.toNat) := by
    have hAlLt := Nat.lt_of_le_of_lt (align8Nat_le_add7 _) hCecBd
    change ((fdSetupCec2Bv s nO64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = _
    rw [hOffEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]
  have hPiA := fd_setup_align32_eq s.I0 hI0Max
  have hR1A := fd_setup_align32_eq s.L1 hL1Max
  have hL0A := fd_setup_align32_eq s.L0 hL0Max
  have hO0A := fd_setup_align32_eq s.O0 (Nat.le_trans hOMax (by decide))
  rw [hOffToNat, hPiA.2.2, hR1A.2.2, hL0A.2.2, hO0A.2.2] at hNltNeed
  have hNeedLt := fd_setup_need_lt hCecBd40 hPiA.1 hR1A.1 hL0A.1 hO0A.1
  have hFits := fd_setup_fits_le hWle cx.isLt hNeedLt hNltNeed
  obtain ⟨s', hs'⟩ : ∃ s', s' = fdSetupNextState s nO64 := ⟨_, rfl⟩
  rw [← hs', ← fdCtxMem_eq_At] at hmEnd
  have hsCecLen : s'.cec2_len.toNat =
      20 + 8 * (s.A0.toNat + s.A1.toNat) + 8 * nO64.toNat := by
    rw [hs']; dsimp only [fdSetupNextState]; rw [hCecBv, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) hCecBd)
  have hNodesLt32 :
      s.I0.toNat + s.L0.toNat + s.n_free.toNat + 1 + (s.A0.toNat + s.A1.toNat) < 2 ^ 32 :=
    Nat.lt_trans hNodesLt (by decide : fdCecMaxNodesNat < 2 ^ 32)
  have hsPi : s'.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + s.n_free.toNat := by
    rw [hs']; dsimp only [fdSetupNextState]
    exact fd_setup_u32_sum3 s.I0 s.L0 s.n_free
      (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)) hNodesLt32)
  have hsG : s'.n_gates_m.toNat = s.A0.toNat + s.A1.toNat := by
    rw [hs']; dsimp only [fdSetupNextState]
    exact fd_setup_u32_sum2 s.A0 s.A1
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hNodesLt32)
  have hsO : s'.n_out_m.toNat = nO64.toNat := by
    rw [hs']; dsimp only [fdSetupNextState, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hOLe (by decide : fdCecMaxOutNat < 2 ^ 32))
  have hsPtrPi : s'.pi_val = s'.work_ptr + BitVec.ofNat 64 (align8Nat s'.cec2_len.toNat) := by
    rw [hsCecLen, hs']; dsimp only [fdSetupNextState]; rw [hOffEq]
  have hsPtrR1 : s'.remap1_latch = s'.pi_val + BitVec.ofNat 64 (align8Nat (4 * s'.I0.toNat)) := by
    rw [hs']; dsimp only [fdSetupNextState]; rw [hPiA.2.1]
  have hsPtrL0 : s'.lnxt0 = s'.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * s'.L1.toNat)) := by
    rw [hs']; dsimp only [fdSetupNextState]; rw [hR1A.2.1]
  have hsPtrO0 : s'.out0 = s'.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * s'.L0.toNat)) := by
    rw [hs']; dsimp only [fdSetupNextState]; rw [hL0A.2.1]
  have hsPtrL1 : s'.lnxt1 = s'.out0 + BitVec.ofNat 64 (align8Nat (4 * s'.O0.toNat)) := by
    rw [hs']; dsimp only [fdSetupNextState]; rw [hO0A.2.1]
  have hsPtrO1 : s'.out1 = s'.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * s'.L1.toNat)) := by
    rw [hs']; dsimp only [fdSetupNextState]; rw [hR1A.2.1]
  have hsW : s'.work_ptr = s.work_ptr ∧ s'.work_cap = s.work_cap ∧
      s'.I0 = s.I0 ∧ s'.L0 = s.L0 ∧ s'.O0 = s.O0 ∧ s'.L1 = s.L1 ∧ s'.O1 = s.O1 := by
    rw [hs']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFits' : s'.work_ptr.toNat + align8Nat s'.cec2_len.toNat +
      align8Nat (4 * s'.I0.toNat) + align8Nat (4 * s'.L1.toNat) +
      align8Nat (4 * s'.L0.toNat) + align8Nat (4 * s'.O0.toNat) +
      align8Nat (4 * s'.L1.toNat) + align8Nat (4 * s'.O0.toNat) ≤ cx.toNat := by
    rw [hsW.1, hsCecLen, hsW.2.2.1, hsW.2.2.2.1, hsW.2.2.2.2.1, hsW.2.2.2.2.2.1]
    simpa only [Nat.add_assoc] using hFits
  have hmEnd' : (bytesMem s'.work_ptr workBs ⋆ fdCtxMem cx s' ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (s'.work_ptr.toNat + s'.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R) mEnd := by
    rwa [hsW.1, hsW.2.1]
  obtain ⟨cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
      hC, hP, hR1, hL0, hO0, hL1, hO1, hArena⟩ :=
    bytesMem_to_fdArenaMem (s := s') (cxPtr := cx) (workBs := workBs)
      (R := R) (hsW.1 ▸ hWle) (hsW.1 ▸ hsW.2.1 ▸ hCtxLe) (hsW.1 ▸ hsW.2.1 ▸ hNoWrap)
      (hsW.1 ▸ hWorkLen) (hsW.2.2.2.2.2.2 ▸ hsW.2.2.2.2.1 ▸ hOEq)
      hsPtrPi hsPtrR1 hsPtrL0 hsPtrO0 hsPtrL1 hsPtrO1 hFits' hmEnd'
  have hPres : FdSetupPreserves s' s := by
    rw [hs']; dsimp only [FdSetupPreserves, fdSetupNextState]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hQ true s' cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 mEnd
    (fun _ => ⟨hsPi, hsG, hsO.trans hnO, hsO ▸ hOLe,
      by rw [hsPi, hsG]; exact hNodesLt,
      by rw [hsCecLen, hsG, hsO],
      hC, hsW.2.2.1 ▸ hP, hsW.2.2.2.2.2.1 ▸ hR1, hsW.2.2.2.1 ▸ hL0,
      hsW.2.2.2.2.1 ▸ hO0, hsW.2.2.2.2.2.1 ▸ hL1, hsW.2.2.2.2.2.2 ▸ hO1, hArena,
      hPres, hsPtrPi, hsPtrR1, hsPtrL0, hsPtrO0, hsPtrL1, hsPtrO1, hFits'⟩)
    (fun h => by cases h)

/-- FrameCalc V2 WP soundness for `fd_setup_layout`. -/
public theorem fd_setup_layout_wp (Γ : Env) :
    ∀ xs m Q X, fdSetupLayoutSpec xs m Q X → Func.wp Γ fd_setup_layout_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, workBs, R, hWle, hCtxLe, hNoWrap, hWorkLen, hOEq, hOMax,
    hI0Max, hL0Max, hA0Max, hL1Max, hA1Max, hFreeLe, hMapLe, hm, hQ⟩
  obtain ⟨Rrest, hRrest⟩ : ∃ Rrest, Rrest =
      (bytesMem s.work_ptr workBs ⋆
        region (cx + BitVec.ofNat 64 fdCtxBytesNat)
          (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R) :=
    ⟨_, rfl⟩
  have hmR : (Eq ((toFdCtx s).At cx) ⋆ Rrest) m := by
    rw [fdCtxMem_eq_At] at hm
    rw [hRrest]; exact sep_perm (by ac_rfl) hm
  clear hm
  have hFail1 : ∀ m1, (Eq ((toFdCtx s).At cx) ⋆ Rrest) m1 → Q (false, ()) m1 := by
    intro m1 hm1
    rw [← fdCtxMem_eq_At, hRrest] at hm1
    exact hQ false s [] [] [] [] [] [] [] m1 (fun h => by cases h)
      (fun _ => sep_perm (by ac_rfl) hm1)
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (nO64, ()) m' =>
          nO64.toNat = (if s.O0.toNat + s.n_mapped.toNat = 0 then 1
                        else s.O0.toNat + s.n_mapped.toNat) ∧
          (Eq ((toFdCtx s).At cx) ⋆ Rrest) m')
        ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hZ : s.O0.toNat + s.n_mapped.toNat = 0 := by
                  have h0 := congrArg BitVec.toNat ‹_›
                  rwa [fd_setup_u64_sum2_toNat] at h0
                simp only [hZ, ↓reduceIte]
                exact ⟨rfl, hmR⟩
            · ftactic =>
                have hNz : s.O0.toNat + s.n_mapped.toNat ≠ 0 := fun hz =>
                  ‹¬ BitVec.setWidth 64 s.O0 + BitVec.setWidth 64 s.n_mapped = 0#64›
                    (BitVec.eq_of_toNat_eq ((fd_setup_u64_sum2_toNat _ _).trans hz))
                simp only [hNz, ↓reduceIte]
                exact ⟨fd_setup_u64_sum2_toNat _ _, hmR⟩)
      rintro _ ⟨nO64, ⟨⟩⟩ m1 ⟨hnO, hm1⟩
      clear hmR
      sym =>
        fsteps_nogrp
        · ftactic => exact hFail1 m1 hm1
        · ftactic => exact hFail1 m1 hm1
        · ftactic => exact hFail1 m1 hm1
        · ftactic =>
            rename_i mEnd hmEnd
            exact fd_setup_layout_finish s cx nO64 workBs R Q mEnd
              hWle hCtxLe hNoWrap hWorkLen hOEq hOMax hI0Max hL0Max hA0Max hL1Max hA1Max
              hFreeLe hnO ‹_› ‹_› ‹_›
              (by
                rw [← toFdCtx_fdSetupNextState]
                dsimp only [fdSetupCec2Bv, fdSetupAlign32]
                rw [hRrest] at hmEnd
                framecalc using hmEnd)
              hQ

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs